"""Bind a query's waiting read to an addressed common-witness reply at its current cut."""
from candle import rowmap, transport
from calculus.notation import fields, nat
from . import environment_witness as witness
from .capsule_store import digest, packed
from .language import decimal_text
from .scoped_ground_candle import validate_maps
from .vat import Refused


def check_route(owner, row):
    donor = fields(row["ask"], ["world", "root"])
    if nat(donor["world"]) == owner:
        raise Refused("an environment witness donor must be another vat")
    nat(donor["root"])
    if "carry" in row:
        nat(row["carry"])
    if "row_maps" in row:
        if "carry" not in row:
            raise Refused("a row map must name a carried witness publication")
        validate_maps(row["row_maps"], row["claim"]["cases"])


def _projections(row, carried):
    """Select the declared occurrence map or the exact matching row at the old root."""
    old = {label: (index, options) for index, (label, options) in enumerate(carried["claim"]["cases"])}
    declared = validate_maps(row.get("row_maps", []), row["claim"]["cases"])
    edges = []
    for label, options in row["claim"]["cases"]:
        if label in declared:
            edge = declared[label]
            if (not isinstance(carried["certificate"], dict)
                    or edge["origin"] != carried["certificate"].get("event_sha256")
                    or edge["source"] not in old):
                raise Refused("row map does not name a case of the selected witness proof")
            index, prior = old[edge["source"]]
            edges.append([0, index, rowmap.positions(prior, options, edge["positions"])])
        elif label in old and old[label][1] == options:
            edges.append([0, old[label][0], list(range(len(options)))])
        else:
            edges.append(None)
    return edges


def _plan(store, state):
    pending = state["result"]["pending"]
    if not pending:
        raise Refused("environment query is not waiting for a witness")
    address = packed(pending[-1])
    row = next((r for r in state["cut"] if isinstance(r, dict) and "ask" in r
                and packed([r["query"], r["argument"]]) == address), None)
    if row is None:
        raise Refused("the waiting primitive has no selected witness donor")
    from .environment_store import witness_guard
    witness_guard(store, row)
    ticket = state["ticket"]
    target = row["claim"]
    question = {"caller": store.world, "branch": ticket["branch"], "slot": ticket["revision"],
                **row["ask"], "claim": target}
    carried, edges = None, []
    if "carry" in row:
        carried = witness.at_root(store, row["carry"])
        edges = _projections(row, carried)
        residual = [case for case, edge in zip(target["cases"], edges) if edge is None]
        question.update(candidate=carried["witness"], claim={"scope": target["scope"], "cases": residual})
    return row, question, carried, edges


def _checked_content(store, row, question, carried, edges, reply):
    # A positive remote answer and its certificate always travel together.
    target = row["claim"]
    sources = []
    if carried is not None and len(question["claim"]["cases"]) < len(target["cases"]):
        sources.append({"claim": carried["claim"], "proof": carried["certificate"]})
    if reply is None:
        if question["claim"]["cases"] or not sources:
            raise Refused("the query still needs a residual witness proof")
        value = carried["witness"]
    else:
        value = nat(reply["witness"])
        if "candidate" in question and value != question["candidate"]:
            raise Refused("the residual witness differs from the carried candidate")
        if not question["claim"]["cases"]:
            raise Refused("a locally covered target has no remote premise")
        sources.append({"claim": question["claim"], "proof": reply["proof"]})
    if row.get("row_maps"):
        residual = iter(enumerate(question["claim"]["cases"]))
        for i, edge in enumerate(edges):
            if edge is None:
                index, (_, options) = next(residual)
                edges[i] = [1, index, list(range(len(options)))]
        proof = transport.compose(target, value, sources, row_maps=edges)
    elif len(sources) == 1 and packed(sources[0]["claim"]) == packed(target):
        proof = sources[0]["proof"]
    else:
        proof = transport.compose(target, value, sources)
    content = witness.record(store, row["root"], target, value, proof)
    return content, witness.replay(content, target)


def handle(store, req):
    from . import environment_store
    op = req["op"]
    if op == "deliver-environment-query":
        fields(req, ["op", "branch", "reply"])
        reply = fields(req["reply"], ["question", "witness", "proof"])
        if (reply["witness"] is None) != (reply["proof"] is None):
            raise Refused("an offered witness and its proof must travel together")
    else:
        fields(req, ["op", "branch", "ticket"])
        reply = None
    branch = decimal_text(nat(req["branch"]))
    token = digest(req)

    def current():
        state = environment_store._state(store, branch)
        if state is None:
            raise Refused("unknown environment query branch")
        if state.get("last_offer") == token:
            return state, True
        if reply is None and packed(req["ticket"]) != packed(state["ticket"]):
            raise Refused("stale or foreign environment query ticket")
        return state, False

    with store.transaction(read=True):
        before, duplicate = current()
        if duplicate:
            return dict(before["result"], duplicate=True)
        row, question, carried, edges = _plan(store, before)
        if op == "question-environment-query":
            return {"question": question, "local": not question["claim"]["cases"]}
        if reply is not None and packed(reply["question"]) != packed(question):
            raise Refused("witness reply differs from the addressed current query")
        if reply is not None and reply["witness"] is None:
            return dict(before["result"], offer="unavailable", duplicate=False)

    content, answer = _checked_content(store, row, question, carried, edges, reply)
    installed = {key: row[key] for key in ("query", "argument", "root", "claim", "clock_choice", "section_route",
                                            "shared_route", "strategy_question") if key in row}
    cut = [installed if r is row else r for r in before["cut"]]
    renew = {"op": "renew-environment-query", "branch": req["branch"], "ticket": before["ticket"], "cut": cut}
    new = environment_store._candidate(store, renew, before, prepared=(row["root"], row["claim"], answer))
    new["last_offer"] = token

    with store.transaction():
        active, duplicate = current()
        if duplicate:
            return dict(active["result"], duplicate=True)
        if packed(active["ticket"]) != packed(before["ticket"]):
            raise Refused("environment query cut changed during witness admission")
        environment_store.confirm_cut(store, new)
        witness.insert(store, content)
        store.save(branch, new)
        store.event(branch, op=op, previous=before["ticket"], ticket=new["ticket"],
                    question=question, event_sha256=content["certificate"]["event_sha256"])
    return dict(new["result"], duplicate=False)
