"""Durable custody of an issued generative frame and one selected incoming reply."""
from calculus.notation import fields, nat, sequence
from . import ground_specialization, generative_cursor_store, generative_grants as grants, generative_publication as publication, generative_trace, scoped_store
from .capsule_store import digest, packed
from .environment_queries import LeafAnswer
from .environment_witness import insert
from .language import decimal_text
from .vat import AvailableRead, ExpiredCut, Refused


KIND = "generative-offer/1"
ARCHIVE = "generative-seal/1"
COMPONENTS = {"key": 1, "destination": 2, "incoming": 3, "returned": 4, "callback": 5, "clock": 6}
SIGNATURES = dict.fromkeys(COMPONENTS, ("Nat", "Nat")) | generative_trace.SIGNATURES
OPS = ground_specialization.OPS | generative_cursor_store.OPS | frozenset({"publish-generative-source", "issue-generative", "select-generative", "reissue-generative",
                 "generative-info", "explain-generative", "question-generative", "answer-generative", "recall-generative",
                 "deliver-generative", "seal-generative", "install-generative", "compare-generative-traces"})


def _existing(store, branch):
    state = store.one("SELECT state FROM branches WHERE id=?", decimal_text(branch))
    if state is not None and state.get("kind") != KIND:
        raise Refused("branch belongs to another kind of resident")
    return state


def _state(store, branch):
    state = _existing(store, branch)
    if state is None:
        raise Refused("unknown generative branch")
    return state


def _owner_current(store, owner):
    if not isinstance(owner, dict) or owner.get("world") != store.world:
        return False
    key = decimal_text(nat(owner["branch"]))
    state = store.one("SELECT state FROM branches WHERE id=?", key)
    return (state is not None and state.get("kind") == "scoped"
            and packed(scoped_store.ticket(store, key, state)) == packed(owner))


def _selection(store, branch, state):
    return {"world": store.world, "branch": branch, "generation": state["generation"],
            "publication": state["publication"]["root"], "origin": state["parent"], "reply": state["reply"]}


def _ticket(store, branch, state):
    return {"kind": KIND, **_selection(store, branch, state), "offer": digest(state["offer"]),
            "owner": digest(state["owner"]), "execution": digest(state["execution"]), "payments": digest(state["payments"])}


def _match(left, right, message, error=Refused):
    if packed(left) != packed(right):
        raise error(message)


def _live(store, state):
    if not _owner_current(store, state["owner"]):
        raise ExpiredCut("the receiving scoped owner changed cut")


def _issue(item, facts):
    words = publication.native("issue", item["image"], facts, profile=item["manifest"])
    if words[:1] != [1]:
        raise Refused("receiving grants do not pay the issue" if words == [2]
                      else "CakeML refused the checked source image")
    return words


def _debt_rows(words):
    if len(words) < 2 or words[0] != 4 or len(words) != 2 + 3 * words[1]:
        raise Refused("CakeML refused the selected callback inquiry")
    return [words[i:i + 3] for i in range(2, len(words), 3)]


def _observe(store, branch, state, *, replay_proofs=True, already_issued=False):
    """Repeat native issue and the selected continuation at the receiving owner."""
    _match(state["execution"], publication.native_identity(), "the receiving executable changed since this offer was issued")
    facts = grants.standing_facts(store, state["owner"])
    item = state["publication"]
    if not already_issued and _issue(item, facts) != state["offer"]:
        raise Refused("current issue differs from the saved native offer")
    reply = state["reply"]
    if reply is None:
        return {"status": "offered", "debts": [], "result": None}
    selection = _selection(store, branch, state)
    for receipt in state["payments"]:
        if replay_proofs:
            facts.append(grants.recheck(store, state["owner"], state["offer"], selection, receipt))
        else:
            # Only used while committing a newly replayed proof under the writer
            # lock. Prior receipts can have entered this selection only via _receive.
            q = grants.make_question(store, state["owner"], state["offer"], selection, receipt["fact"])
            _match(q, receipt["question"], "prior payment is outside the receiving rule")
            facts.append(receipt["fact"])
    def worker(op):
        return publication.native(op, state["offer"], facts, reply, profile=item["manifest"])
    missing = _debt_rows(worker("debts"))
    if missing:
        return {"status": "pending", "debts": missing, "result": None}
    words = worker("deliver")
    if len(words) != 7 or words[0] != 3 or words[3] != reply:
        raise Refused("CakeML refused delivery of the selected callback")
    return {"status": "done", "debts": [], "result": words}


def _result(store, branch, state, *, duplicate=False):
    return {**state["observed"], "ticket": _ticket(store, branch, state), "selection": _selection(store, branch, state),
            "offer": state["offer"], "parent": state["parent"], "owner": state["owner"],
            "execution": state["execution"], "duplicate": duplicate}


def _new(item, offer, owner, parent, reply, generation=0):
    return {"kind": KIND, "publication": item, "offer": offer, "owner": owner, "parent": parent,
            "reply": reply, "generation": generation, "execution": publication.native_identity(),
            "payments": [], "questions": []}


def _admit(store, req, branch, state):
    """A retry may reuse exactly the original registration while it is still the live cut."""
    address = decimal_text(branch)
    key = digest(req)
    prior = _existing(store, branch)
    if prior is not None:
        if prior["registration"] != key:
            raise Refused("branch already has a different generative registration")
        _live(store, prior)
        return _result(store, branch, prior, duplicate=True)
    state["registration"] = key
    state["observed"] = _observe(store, branch, state, already_issued=True)
    store.new_branch(address, state)
    store.event(address, op=req["op"], publication=state["publication"]["root"],
                parent=state["parent"], ticket=_ticket(store, branch, state))
    return _result(store, branch, state)


def _change(store, req, branch, state):
    if state.get("last_change") == digest(req):
        _live(store, state)
        return _result(store, branch, state, duplicate=True)
    _match(req["ticket"], _ticket(store, branch, state), "stale or foreign generative state ticket")
    generation = state["generation"] + 1
    if req["op"] == "select-generative":
        _live(store, state)
        next_state = _new(state["publication"], state["offer"], state["owner"], state["parent"], nat(req["reply"]), generation)
    else:
        root = nat(req["root"])
        old = state["publication"]
        item = old if root == old["root"] else publication.at_root(store, root)
        if packed(old["source"]) != packed(item["source"]) or item["clock"][:len(old["clock"])] != old["clock"]:
            raise Refused("reissue requires the original source and a chronological extension of its clock")
        owner = req["owner"]
        offer = _issue(item, grants.standing_facts(store, owner))
        next_state = _new(item, offer, owner, state["parent"], None, generation)
    next_state.update(registration=state["registration"], last_change=digest(req))
    next_state["observed"] = _observe(store, branch, next_state, already_issued=req["op"] == "reissue-generative")
    store.save(decimal_text(branch), next_state)
    store.event(decimal_text(branch), op=req["op"], previous=req["ticket"], ticket=_ticket(store, branch, next_state))
    return _result(store, branch, next_state)


def _question(store, branch, state, req):
    fact = [nat(n) for n in sequence(req["fact"], "physical fact", 3)]
    _match(req["ticket"], _ticket(store, branch, state), "stale or foreign generative state ticket")
    _live(store, state)
    if fact not in state["observed"]["debts"]:
        raise Refused("the selected native callback does not currently owe this fact")
    q = grants.make_question(store, state["owner"], state["offer"], _selection(store, branch, state), fact)
    if q not in state["questions"]:
        state["questions"].append(q)
        store.save(decimal_text(branch), state)
        store.event(decimal_text(branch), op=req["op"], question=q)
    return q


def _receive(store, branch, reply):
    # Candle can be slow. Check the certificate against a read snapshot, then commit only
    # against the same selection/authority. Payments for other facts may have arrived.
    fields(reply, ["question", "witness", "proof"])
    q = fields(reply["question"], ["caller", "branch", "slot", "world", "root", "candidate", "claim", "fact"])
    fact = [nat(n) for n in sequence(q["fact"], "physical fact", 3)]
    def current():
        state = _state(store, branch)
        _live(store, state)
        if not any(packed(q) == packed(saved) for saved in state["questions"]):
            raise Refused("reply differs from every question issued for this selection and owner")
        return state
    with store.transaction(read=True):
        state = current()
        selection = _selection(store, branch, state)
        if reply.get("witness") is None:
            if any(paid["fact"] == fact for paid in state["payments"]):
                raise Refused("a realized physical fact already settled this question")
            if reply["proof"] is not None:
                raise Refused("unavailable witness cannot carry a certificate")
            return dict(_result(store, branch, state), answer="unavailable")
        receipt = grants.realize(store, state["owner"], state["offer"], selection, fact, reply)
    with store.transaction():
        state = current()
        _match(selection, _selection(store, branch, state), "callback selection changed during proof replay")
        _match(q, grants.make_question(store, state["owner"], state["offer"], selection, fact),
               "receiving proof rule changed during donor replay")
        for paid in state["payments"]:
            if fact == paid["fact"]:
                _match(receipt, paid, "a different certificate already settled this callback debt")
                return _result(store, branch, state, duplicate=True)
        if fact not in state["observed"]["debts"]:
            raise Refused("the live callback no longer requires this fact")
        state["payments"] = sorted([*state["payments"], receipt], key=lambda row: row["fact"])
        state["observed"] = _observe(store, branch, state, replay_proofs=False)
        store.save(decimal_text(branch), state)
        store.event(decimal_text(branch), op="deliver-generative", receipt=receipt, ticket=_ticket(store, branch, state))
        return _result(store, branch, state)


def _seal(store, branch, root):
    prior = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
    if prior is not None:
        if prior.get("kind") != ARCHIVE or prior.get("branch") != branch or prior.get("world") != store.world:
            raise Refused("a different publication already owns this root")
        if not _owner_current(store, prior["cut"]["owner"]):
            raise Refused("the owner of this sealed export changed cut")
        return prior
    state = _state(store, branch)
    _live(store, state)
    item = {"kind": ARCHIVE, "world": store.world, "branch": branch, "root": root,
            "publication": state["publication"], "offer": state["offer"], "reply": state["reply"],
            "cut": {"owner": state["owner"], "ticket": _ticket(store, branch, state)}, "parent": state["parent"]}
    item["sha256"] = digest(item)
    insert(store, item)
    store.event(decimal_text(branch), op="seal-generative", root=root, cut=item["cut"])
    return item


def _install(store, branch, req):
    item = fields(req["archive"], ["kind", "world", "branch", "root", "publication", "offer", "reply", "cut", "parent", "sha256"])
    pin = {k: nat(item[k]) for k in ("world", "branch", "root")}
    pin["sha256"] = digest({k: v for k, v in item.items() if k != "sha256"})
    if item["kind"] != ARCHIVE or item["sha256"] != pin["sha256"]:
        raise Refused("archive differs from the sealed generative offer")
    if pin["world"] == store.world:
        if pin["branch"] == branch:
            raise Refused("a fork needs a distinct receiving branch")
        original = store.one("SELECT content FROM roots WHERE id=?", decimal_text(pin["root"]))
        _match(item, original, "local fork does not originate at the cited sealed root")
    checked = publication.validate_publication(item["publication"])
    offer = _issue(checked, grants.standing_facts(store, req["owner"]))
    _match(offer, item["offer"], "issuer's offer differs from fresh issue against the receiving cut")
    cut = fields(item["cut"], ["owner", "ticket"])
    source_ticket = fields(cut["ticket"], ["kind", "world", "branch", "generation", "publication", "origin",
                                         "reply", "offer", "owner", "execution", "payments"])
    expected = {"kind": KIND, "world": pin["world"], "branch": pin["branch"], "offer": digest(offer),
                "owner": digest(cut["owner"]), "publication": checked["root"], "origin": item["parent"],
                "reply": item["reply"]}
    _match({k: source_ticket[k] for k in expected}, expected, "sealed selection differs from the addressed issuing cut")
    reply = None if item["reply"] is None else nat(item["reply"])
    return _admit(store, req, branch, _new(checked, offer, req["owner"], pin, reply))


def _explain(store, branch, state, ticket):
    _match(ticket, _ticket(store, branch, state), "stale or foreign generative state ticket")
    _live(store, state)
    if state["reply"] is None:
        raise Refused("select an incoming reply before asking about its evidence")
    observed = _observe(store, branch, state)
    item = state["publication"]
    required = _debt_rows(publication.native("debts", state["offer"], [], state["reply"], profile=item["manifest"]))
    standing = set(map(tuple, grants.standing_facts(store, state["owner"])))
    paid = {tuple(receipt["fact"]): receipt for receipt in state["payments"]}
    premises = []
    for fact in required:
        key = tuple(fact)
        if key in standing:
            evidence = {"via": "standing"}
        elif key in paid:
            evidence = {"via": "candle", "receipt": paid[key]}
        else:
            evidence = {"via": "outstanding"}
        premises.append({"fact": fact, **evidence})
    if [p["fact"] for p in premises if p["via"] == "outstanding"] != observed["debts"]:
        raise Refused("receiving evidence differs from the native debt quotation")
    return {"kind": "generative-explanation/1", "publication": item, "owner": state["owner"],
            "execution": state["execution"], "ticket": ticket, "offer": state["offer"],
            "selection": _selection(store, branch, state), "premises": premises, **observed}


def admit_resumption(store, branch, owner, item, origin, registration):
    """Issue an attached source derivation after the private cursor service has revalidated its request.

    The caller holds the receiving writer transaction, and authenticates the issuer and saved cursor.
    Its parent link records the exact checked request. This branch issues against its own current scope.
    """
    checked = publication.validate_publication(item)
    offer = _issue(checked, grants.standing_facts(store, owner))
    return _admit(store, registration, nat(branch), _new(checked, offer, owner, origin, None))


def handle(store, req):
    op = req["op"]
    if op in ground_specialization.OPS:
        return ground_specialization.handle(store, req)
    if op in generative_cursor_store.OPS:
        return generative_cursor_store.handle(store, req)
    if op == "compare-generative-traces":
        from .generative_trace_comparison import compare
        fields(req, ["op", "left", "right"])
        return compare(store, req["left"], req["right"])
    if op == "publish-generative-source":
        fields(req, ["op", "presentation"])
        return publication.publish(store, req["presentation"])
    if op in ("answer-generative", "recall-generative"):
        fields(req, ["op", "question"])
        if op == "answer-generative":
            return grants.answer(store, req["question"])
        with store.transaction(read=True):
            return grants.recall(store, req["question"])
    branch = nat(req.get("branch"))
    if op == "deliver-generative":
        fields(req, ["op", "branch", "reply"])
        return _receive(store, branch, req["reply"])
    with store.transaction(read=op in ("generative-info", "explain-generative")):
        if op == "issue-generative":
            fields(req, ["op", "branch", "root", "owner"])
            item = publication.at_root(store, nat(req["root"]))
            offer = _issue(item, grants.standing_facts(store, req["owner"]))
            return _admit(store, req, branch, _new(item, offer, req["owner"], None, None))
        if op == "install-generative":
            fields(req, ["op", "branch", "archive", "owner"])
            return _install(store, branch, req)
        if op == "seal-generative":
            fields(req, ["op", "branch", "root"])
            return _seal(store, branch, nat(req["root"]))
        state = _state(store, branch)
        if op in ("select-generative", "reissue-generative"):
            fields(req, ["op", "branch", "ticket", *(["reply"] if op == "select-generative" else ["root", "owner"])])
            return _change(store, req, branch, state)
        if op == "question-generative":
            fields(req, ["op", "branch", "ticket", "fact"])
            return _question(store, branch, state, req)
        if op == "explain-generative":
            fields(req, ["op", "branch", "ticket"])
            return _explain(store, branch, state, req["ticket"])
        if op == "generative-info":
            fields(req, ["op", "branch"])
            result = _result(store, branch, state)
            if not _owner_current(store, state["owner"]):
                return dict(result, status="authority-changed", debts=[], result=None)
            return dict(result, **_observe(store, branch, state))
        raise Refused("unknown generative operation")


def _bound(store, spec):
    fields(spec, ["world", "branch", "component"], ["ticket", "selection"])
    if ("ticket" in spec) == ("selection" in spec):
        raise Refused("a generative query requires one receiving ticket or callback selection")
    if nat(spec["world"]) != store.world or not isinstance(spec["component"], str) or spec["component"] not in SIGNATURES:
        raise Refused("expected a generative receipt component at this vat")
    branch = nat(spec["branch"])
    state = _state(store, branch)
    _live(store, state)
    if "ticket" in spec:
        _match(spec["ticket"], _ticket(store, branch, state), "the generative observation ticket has expired", ExpiredCut)
    else:
        _match(spec["selection"], _selection(store, branch, state), "the selected callback belongs to another cut", ExpiredCut)
    return branch, state


def _leaf(store, branch, state, observed, argument, component):
    if state["reply"] is None or nat(argument) != state["reply"]:
        raise Refused("a generative observation is addressed by the selected incoming reply")
    if observed["result"] is None:
        return None
    field = COMPONENTS[component]
    # Include all issuing and receiving evidence identities even when two clocks
    # produce the same value. An observer can request the ordinary 'clock' component.
    origin = (int.from_bytes(b"liml/generative/1", "big"), store.world, branch,
              int(digest(_ticket(store, branch, state)), 16), int(digest(observed["result"]), 16), field)
    return LeafAnswer(observed["result"][field], origin)


def bind(store, graph, row, cache):
    fields(row, ["query", "generative"])
    name, spec = row["query"], row["generative"]
    component = spec.get("component") if isinstance(spec, dict) else None
    if (not isinstance(name, str) or name not in graph.leaves or not isinstance(component, str)
            or graph.signatures[name] != SIGNATURES.get(component)):
        raise Refused("the generative query signature differs from its declared projection")
    def read(argument):
        branch, state = _bound(store, spec)
        if component in generative_trace.SIGNATURES:
            return generative_trace.read(state, _selection(store, branch, state), component, argument)
        pin = digest(_ticket(store, branch, state))
        if pin not in cache:
            # This is a fresh read from the owner, original program and realized claims.
            # The last SQLite return value is not authority for the query derivation.
            cache[pin] = _observe(store, branch, state)
        return _leaf(store, branch, state, cache[pin], argument, spec["component"])
    return name, read


def confirm_cut(store, image):
    """Match paid and waiting reads under the query committer's writer lock."""
    bindings = {row["query"]: row["generative"] for row in image["cut"]
                if isinstance(row, dict) and "generative" in row}
    if not bindings:
        return
    prefix = "p:" if "recursive_source" in image else ""
    nodes = {(row["name"], packed(row["input"])): row for row in image["archive"]["nodes"]}
    for name, arg in image["result"]["reads"]:
        if name not in bindings:
            continue
        spec = bindings[name]
        branch, state = _bound(store, spec)
        component = spec["component"]
        if component in generative_trace.SIGNATURES:
            leaf = generative_trace.read(state, _selection(store, branch, state), component, arg)
        else:
            leaf = _leaf(store, branch, state, state["observed"], arg, component)
        node = nodes[(prefix + name, packed(arg))]
        now = None if leaf is None else [leaf.value, list(leaf.origin)]
        then = None if node["value"] is None else [node["value"], node.get("origin")]
        if then is None and now is not None:
            raise AvailableRead(image["ticket"])
        _match(now, then, "the native callback changed while the environment query was running", ExpiredCut)
