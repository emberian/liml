"""Durable current-cut reacquisition of typed query images in a trusted vat."""
from calculus.notation import fields, nat, sequence
from . import environment_witness
from .capsule_store import digest, packed
from .environment_cut import TableQueryCut
from .environment_queries import QueryNetwork
from .language import decimal_text
from .vat import Refused


def _state(store, branch):
    state = store.one("SELECT state FROM branches WHERE id=?", branch)
    if state is not None and state.get("kind") != "environment-query":
        raise Refused("branch already belongs to another resident")
    return state


def _candidate(store, req, old):
    if req["op"] == "start-environment-query":
        graph = QueryNetwork.from_source(store.kernel, req["source"])
        key = graph.address(req["query"], req["argument"])
        base = graph.open(req["archive"]) if "archive" in req else None
        if base is not None and base.root != key:
            raise Refused("offered query image has a different root")
    else:
        graph = QueryNetwork.from_source(store.kernel, old["archive"]["source"])
        base = graph.open(old["archive"])
        key = base.root

    pins, witnesses = {}, {}
    for row in sequence(req["cut"], "receiving query cut"):
        if isinstance(row, dict):
            fields(row, ["query", "argument", "root", "claim"])
            address = graph.address(row["query"], row["argument"])
            if address[0] not in graph.leaves or graph.signatures[address[0]][1] != "Nat":
                raise Refused("a Candle primitive query must return the chosen natural witness")
            destination = nat(row["root"]), environment_witness.claim(row["claim"])
            selected = witnesses
        else:
            name, arg, root, method = sequence(row, "receiving query observation", 4)
            address = graph.address(name, arg)
            destination = store.world, nat(root), nat(method)
            selected = pins
        if address in pins or address in witnesses:
            raise Refused("duplicate receiving query observation")
        selected[address] = destination

    def publication(world, root):
        return store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))

    cut = TableQueryCut(graph, pins, publication)
    def read(name, argument):
        address = name, argument
        if address in witnesses:
            cut.reads.append(address)
            root, expected = witnesses[address]
            return environment_witness.read(store, root, expected)
        return cut(name, argument)

    image = graph.start(*key, read) if base is None else base.repair(read)
    archive = image.archive()
    ticket = {"world": store.world, "branch": req["branch"], "revision": 0 if old is None else old["ticket"]["revision"] + 1,
              "image": digest(archive), "cut": digest(req["cut"])}
    node = image.nodes[image.root]
    result = {"status": "pending" if image.pending else "done", "ticket": ticket, "value": image.value,
              "pending": image.pending, "reads": cut.reads, "statement": node.statement, "proof": node.proof,
              "reused": [[name, arg, count] for (name, arg), count in image.reused.items()]}
    return {"kind": "environment-query", "attempt": digest(req), "cut": req["cut"], "ticket": ticket,
            "result": result, "archive": archive}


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
    branch = decimal_text(nat(req.get("branch")))
    if op in ("start-environment-query", "renew-environment-query"):
        if op == "start-environment-query":
            fields(req, ["op", "branch", "source", "query", "argument", "cut"], ["archive"])
        else:
            fields(req, ["op", "branch", "ticket", "cut"])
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
            image = {"kind": "environment-query", "world": store.world, "root": root, "branch": req["branch"],
                     "ticket": state["ticket"], "archive": state["archive"]}
            prior = store.one("SELECT content FROM roots WHERE id=?", decimal_text(root))
            if prior is None:
                store.db.execute("INSERT INTO roots VALUES (?,?)", (decimal_text(root), packed(image)))
                store.event(branch, op=op, root=root, ticket=state["ticket"])
            elif packed(prior) != packed(image):
                raise Refused("immutable root already has different contents")
            return image

    with store.transaction(read=True):
        state = _state(store, branch)
        if state is None:
            raise Refused("unknown environment query branch")
        if op == "inspect-environment-query":
            fields(req, ["op", "branch"])
            return state["result"]
        if op == "resolve-environment-query":
            fields(req, ["op", "branch", "ticket", "reference"])
            if packed(req["ticket"]) != packed(state["ticket"]):
                raise Refused("stale or foreign environment query ticket")
            archive = state["archive"]
        else:
            raise Refused("unknown environment query operation")
    graph = QueryNetwork.from_source(store.kernel, archive["source"])
    result = graph.open(archive).resolve(req["reference"])
    with store.transaction(read=True):
        if packed(_state(store, branch)["ticket"]) != packed(req["ticket"]):
            raise Refused("environment query cut changed while reopening its evidence")
    return result
