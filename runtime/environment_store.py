"""Durable current-cut reacquisition of typed query images in a trusted vat."""
from calculus.notation import fields, nat, sequence
from . import environment_witness
from .capsule_store import digest, packed
from .environment_cut import TableQueryCut
from .environment_queries import QueryNetwork
from .language import decimal_text
from .recursive_environment import RecursiveEnvironment
from .vat import Refused


def _state(store, branch):
    state = store.one("SELECT state FROM branches WHERE id=?", branch)
    if state is not None and state.get("kind") != "environment-query":
        raise Refused("branch already belongs to another resident")
    return state


def witness_guard(store, row):
    from . import clock_port, clock_section, section_repair, section_strategy
    if "strategy_question" in row:
        section_strategy.require(store, row)
    if "shared_route" in row:
        section_repair.require(store, row)
    if "clock_choice" in row:
        clock_port.require_obligation(store, row)
    if "section_route" in row:
        clock_section.require_route(store, row)


def _cut_reader(store, graph, rows, prepared):
    from functools import partial
    from . import clock_port, clock_section, environment_fiber_store, environment_history, environment_knowledge
    from . import environment_observation, environment_questions, generative_vat, observation_arena
    from . import section_repair, section_strategy, section_view
    # Each method family shares its replay cache across aliases in this evaluation.
    bindings = {
        "clock_port": partial(clock_port.bind, store, graph, cache={}),
        "clock_section": partial(clock_section.bind, store, graph, cache={}),
        "section_view": partial(section_view.bind, store, graph, cache={}),
        "section_repair": partial(section_repair.bind, store, graph, cache={}),
        "section_strategy": partial(section_strategy.bind, store, graph, cache={}),
        "generative": partial(generative_vat.bind, store, graph, cache={}),
        "family": partial(environment_fiber_store.bind, store, graph, cut_reader=_cut_reader, cache={}),
        "historical": partial(environment_history.bind, store, graph, cache={}),
        "knowledge": partial(environment_knowledge.bind, store, graph),
        "observation": partial(environment_observation.bind, store, graph, cache={}),
        "survey_game": partial(observation_arena.bind, store, graph, cache={}),
    }
    pins, witnesses, offers, debts = {}, {}, {}, {}
    methods, exact_names = {}, set()
    signals, signal_cache = {}, {}
    for row in sequence(rows, "receiving query cut"):
        kinds = bindings.keys() & row.keys() if isinstance(row, dict) else set()
        if kinds:
            if len(kinds) != 1:
                raise Refused("a receiving method has more than one interpretation")
            name, method = bindings[kinds.pop()](row)
            if name in methods or name in exact_names:
                raise Refused("duplicate receiving query method")
            methods[name] = method
            continue
        if isinstance(row, dict) and "signal" in row:
            from . import environment_signal
            address, destination = environment_signal.bind_exact(store, graph, row, signal_cache)
            selected = signals
        elif isinstance(row, dict):
            fields(row, ["query", "argument", "root", "claim"],
                   ["ask", "carry", "row_maps", "clock_choice", "section_route", "shared_route", "strategy_question"])
            address = graph.address(row["query"], row["argument"])
            if address[0] not in graph.leaves or graph.signatures[address[0]][1] != "Nat":
                raise Refused("a Candle primitive query must return the chosen natural witness")
            if "strategy_question" in row:
                spec = fields(row["strategy_question"], ["world", "root", "method"])
                if spec["method"] != address[0] or graph.signatures[address[0]][0] != clock_port.PAIR:
                    raise Refused("the strategy question must match the named payment method")
                debts[address] = row
            if "shared_route" in row:
                fields(row["shared_route"], ["world", "root"])
                if graph.signatures[address[0]][0] != clock_port.PAIR:
                    raise Refused("a shared route requires a quoted receiving class")
                debts[address] = row
            if "clock_choice" in row:
                fields(row["clock_choice"], ["world", "root"])
                if graph.signatures[address[0]][0] != clock_port.PAIR:
                    raise Refused("a clock choice requires a stamped class address")
                debts[address] = row
            if "section_route" in row:
                fields(row["section_route"], ["world", "root", "previous", "position"])
                if graph.signatures[address[0]][0] != ("Pair", "Nat", clock_port.PAIR):
                    raise Refused("a route choice requires a position and a saved proof handle")
                debts[address] = row
            destination = nat(row["root"]), environment_witness.claim(row["claim"])
            selected = witnesses
            if "ask" in row:
                environment_questions.check_route(store.world, row)
                selected = offers
            elif "carry" in row or "row_maps" in row:
                raise Refused("a carried proof needs a receiving witness route")
        else:
            name, arg, root, method = sequence(row, "receiving query observation", 4)
            address = graph.address(name, arg)
            destination = store.world, nat(root), nat(method)
            selected = pins
        exact_names.add(address[0])
        if address[0] in methods or address in pins or address in witnesses or address in offers or address in signals:
            raise Refused("duplicate receiving query observation")
        selected[address] = destination

    def publication(world, root):
        return store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))

    cut = TableQueryCut(graph, pins, publication)
    def read(name, argument):
        address = name, argument
        if name in methods:
            cut.reads.append(address)
            return methods[name](argument)
        if address in signals:
            cut.reads.append(address)
            return signals[address](argument)
        if address in debts:
            witness_guard(store, debts[address])
        if address in witnesses:
            cut.reads.append(address)
            root, expected = witnesses[address]
            if prepared is not None and root == prepared[0] and packed(expected) == packed(prepared[1]):
                return prepared[2]
            return environment_witness.read(store, root, expected)
        return cut(name, argument)

    return read, cut.reads


def _reopen(kernel, state):
    if "recursive_source" in state:
        graph = RecursiveEnvironment(kernel, state["recursive_source"])
    else:
        graph = QueryNetwork.from_source(kernel, state["archive"]["source"])
    return graph, graph.open(state["archive"])


def _descriptor(graph, key, generation):
    return {"source": graph.source_id, "call": list(key), "result_type": graph.signatures[key[0]][1],
            "binding_generation": generation}


def descriptor(store, state):
    if "descriptor" in state:
        return state["descriptor"]
    graph, original = _reopen(store.kernel, state)
    return _descriptor(graph, original.root, 0)


def _candidate(store, req, old, *, prepared=None):
    if old is None:
        graph = (RecursiveEnvironment(store.kernel, req["source"]) if "stage" in req else
                 QueryNetwork.from_source(store.kernel, req["source"]))
        key = graph.address(req["query"], req["argument"])
        base = None
        if "archive" in req:
            archive = req["archive"]
            if not isinstance(archive, dict):
                raise Refused("an offered environment query image must be an object")
            if isinstance(graph, RecursiveEnvironment) and archive.get("format") == "finite-query-derivation/1":
                base = graph.open_certificate(archive, max_stage=nat(req["stage"]))
            else:
                if (isinstance(graph, RecursiveEnvironment)
                        and nat(archive.get("stage")) > nat(req["stage"])):
                    raise Refused("offered unfolding exceeds the admitted stage")
                base = graph.open(archive)
            if base.root != key:
                raise Refused("offered query image has a different root")
    else:
        graph, base = _reopen(store.kernel, old)
        key = base.root

    read, reads = _cut_reader(store, graph, req["cut"], prepared)
    extra, installation = {}, {}
    if isinstance(graph, RecursiveEnvironment):
        stage = nat(req["stage"] if "stage" in req else base.stage)
        if base is None:
            image = graph.start(*key, stage, read)
        elif stage == base.stage:
            image = base.repair(read)
        else:
            image = base.deepen(stage, read)
        extra.update(stage=stage, frontier=None if image.frontier is None else image.frontier.kind)
        installation["recursive_source"] = graph.source()
    else:
        if "stage" in req:
            raise Refused("a finite query branch has no recursive unfolding stage")
        image = graph.start(*key, read) if base is None else base.repair(read)
    archive = image.archive()
    ticket = {"world": store.world, "branch": req["branch"], "revision": 0 if old is None else old["ticket"]["revision"] + 1,
              "image": digest(archive), "cut": digest(req["cut"])}
    statement, proof = image.root_citations
    result = {"status": "pending" if image.pending else "done", "ticket": ticket, "value": image.value,
              "pending": image.pending, "reads": reads, "statement": statement, "proof": proof,
              "reused": image.reuse_rows, **extra}
    generation = 0
    if old is not None:
        generation = old.get("descriptor", {}).get("binding_generation", 0)
        # A checked donor delivery fills an already selected slot. An explicit
        # change of interpretation retires subscribers, even if later undone.
        if prepared is None and sorted(map(packed, old["cut"])) != sorted(map(packed, req["cut"])):
            generation += 1
    return {"kind": "environment-query", "attempt": digest(req), "cut": req["cut"], "ticket": ticket,
            "descriptor": _descriptor(graph, key, generation), "result": result, "archive": archive, **installation}


def confirm_cut(store, state):
    if any(isinstance(row, dict) and "signal" in row for row in state["cut"]):
        from . import environment_signal
        environment_signal.confirm_cut(store, state, _confirm_local)
    else:
        _confirm_local(store, state)


def _confirm_local(store, state):
    # Most evidence names immutable roots. Survey game methods also cite a
    # mutable owner ticket, which must survive until this result is committed.
    from . import clock_port, clock_section, generative_vat, observation_arena, section_repair, section_strategy, section_view
    observation_arena.check_consumed(store, state, {"survey_game": observation_arena.KIND,
                                                   "clock_port": clock_port.KIND, "clock_choice": clock_port.KIND,
                                                   "clock_section": clock_section.KIND, "section_route": clock_section.KIND,
                                                   "shared_route": section_repair.KIND, "section_repair": section_repair.KIND})
    section_strategy.check_consumed(store, state)
    section_view.check_consumed(store, state)
    generative_vat.confirm_cut(store, state)


def seal(store, state, root):
    """Seal the observed derivation under the caller’s write transaction."""
    ticket = state["ticket"]
    image = {"kind": "environment-query", "world": store.world, "root": root, "branch": ticket["branch"],
             "ticket": ticket, "archive": state["archive"]}
    if "recursive_source" in state:
        image["source"] = state["recursive_source"]
    prior = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
    if prior is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (decimal_text(root), packed(image)))
        store.event(decimal_text(ticket["branch"]), op="seal-environment-query", root=root, ticket=ticket)
    elif packed(prior) != packed(image):
        raise Refused("immutable root already has different contents")
    return image


def _previous(req, state):
    if state is not None and state["attempt"] == digest(req):
        return dict(state["result"], duplicate=True)
    if req["op"] == "start-environment-query":
        if state is not None:
            raise Refused("query branch already registered")
    elif state is None or packed(req["ticket"]) != packed(state["ticket"]):
        raise Refused("stale or foreign environment query ticket")
    return None


def handle(store, req):
    op = req["op"]
    if op == "publish-environment-witness":
        return environment_witness.publish(store, req)
    if op == "publish-family-environment-query":
        from . import environment_fiber_store
        return environment_fiber_store.publish(store, req, _cut_reader)
    if op in ("question-environment-query", "deliver-environment-query", "reuse-environment-query"):
        from . import environment_questions
        return environment_questions.handle(store, req)
    branch = decimal_text(nat(req.get("branch")))
    if op == "demand-environment-query":
        from . import environment_demand
        return environment_demand.plan(store, req)
    if op == "pin-environment-query":
        from . import environment_signal
        fields(req, ["op", "branch"])
        with store.transaction(read=True):
            return environment_signal.pin(store, req["branch"])
    if op == "refresh-environment-query":
        fields(req, ["op", "branch", "ticket"])
        with store.transaction(read=True):
            prior = _state(store, branch)
            if prior is None:
                raise Refused("unknown query branch")
        return handle(store, {"op": "renew-environment-query", "branch": req["branch"],
                              "ticket": req["ticket"], "cut": prior["cut"]})
    if op in ("start-environment-query", "renew-environment-query"):
        if op == "start-environment-query":
            fields(req, ["op", "branch", "source", "query", "argument", "cut"], ["archive", "stage"])
        else:
            fields(req, ["op", "branch", "ticket", "cut"], ["stage"])
        with store.transaction(read=True):
            before = _state(store, branch)
            cached = _previous(req, before)
            if cached is not None:
                return cached
        # Existing roots are immutable. Their reads and native evaluation can
        # run outside the writer lock. The receiving cut is compared again at commit.
        state = _candidate(store, req, before)
        with store.transaction():
            current = _state(store, branch)
            cached = _previous(req, current)
            if cached is not None:
                return cached
            confirm_cut(store, state)
            if before is None:
                store.new_branch(branch, state)
            else:
                store.save(branch, state)
            store.event(branch, op=op, ticket=state["ticket"], previous=None if before is None else before["ticket"])
        return dict(state["result"], duplicate=False)

    if op == "seal-environment-query":
        fields(req, ["op", "branch", "ticket", "root"])
        root = nat(req["root"])
        with store.transaction():
            state = _state(store, branch)
            if state is None or packed(req["ticket"]) != packed(state["ticket"]):
                raise Refused("stale or foreign environment query ticket")
            return seal(store, state, root)

    with store.transaction(read=True):
        state = _state(store, branch)
        if state is None:
            raise Refused("unknown environment query branch")
        if op == "inspect-environment-query":
            fields(req, ["op", "branch"])
            return state["result"]
        if op in ("resolve-environment-query", "certificate-environment-query"):
            fields(req, ["op", "branch", "ticket"] + (["reference"] if op == "resolve-environment-query" else []))
            if packed(req["ticket"]) != packed(state["ticket"]):
                raise Refused("stale or foreign environment query ticket")
        else:
            raise Refused("unknown environment query operation")
    graph, image = _reopen(store.kernel, state)
    if op == "certificate-environment-query":
        if not isinstance(graph, RecursiveEnvironment):
            raise Refused("a finite-unfolding certificate requires a recursive query branch")
        result = image.certificate()
    else:
        result = image.resolve(req["reference"])
    with store.transaction(read=True):
        if packed(_state(store, branch)["ticket"]) != packed(req["ticket"]):
            raise Refused("environment query cut changed while reopening its evidence")
    return result
