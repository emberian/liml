"""Resolve one demanded dependency of a local live query, using its installed protocols."""
from calculus.notation import fields, nat
from . import environment_signal, environment_store, generative_grants, generative_vat
from .capsule_store import packed
from .language import decimal_text
from .vat import AvailableRead, Refused


def _operation(kind, ticket, **data):
    return {"next": kind, "ticket": ticket, **data}


def _read_plan(store, state):
    try:
        environment_store.confirm_cut(store, state)
    except AvailableRead as ready:
        return _operation("refresh", ready.ticket)
    path = []
    while True:
        ticket, result = state["ticket"], state["result"]
        path.append(ticket["branch"])
        if result["status"] != "pending":
            return _operation("done", ticket, result=result, path=path)
        if not result["pending"]:
            return _operation("suspended", ticket, frontier=result.get("frontier"), path=path)
        name, arg = result["pending"][-1]
        address = [name, arg]
        rows = [row for row in state["cut"] if isinstance(row, dict) and row["query"] == name and
                ("argument" not in row or packed(row["argument"]) == packed(arg))]
        if len(rows) != 1:
            return _operation("suspended", ticket, address=address, frontier=result.get("frontier"), path=path)
        row = rows[0]
        if "signal" in row:
            # The graph and every reached pin were checked in this same read transaction.
            state = environment_signal._load(store, row["signal"]["branch"])
            continue
        if "ask" in row:
            return _operation("witness", ticket, address=address, donor=row["ask"], path=path)
        if "generative" in row:
            branch, frame = generative_vat._bound(store, row["generative"])
            facts = frame["observed"]["debts"]
            for fact in facts:
                rule = generative_grants._rule(store, frame["owner"], fact)
                if rule is not None:
                    return _operation("generative", generative_vat._ticket(store, branch, frame),
                                      fact=fact, donor=rule["provider"], address=address, path=path)
            return _operation("suspended", ticket, address=address, debts=facts, path=path)
        return _operation("suspended", ticket, address=address, path=path)


def plan(store, req):
    fields(req, ["op", "branch", "ticket"])
    with store.transaction(read=True):
        state = environment_store._state(store, decimal_text(nat(req["branch"])))
        if state is None or packed(req["ticket"]) != packed(state["ticket"]):
            raise Refused("the demanded query no longer has that ticket")
        return _read_plan(store, state)


def advance(mesh, world, branch, ticket):
    """One resumable turn. The selected receiving branch owns every contacted donor request."""
    step = mesh.invoke(world, {"op": "demand-environment-query", "branch": branch, "ticket": ticket})
    target = step["ticket"]
    if step["next"] == "refresh":
        progress = mesh.invoke(world, {"op": "refresh-environment-query", "branch": target["branch"], "ticket": target})
    elif step["next"] == "witness":
        mail = mesh.send_environment_witness(world, target["branch"], target)
        progress = mesh.receive_environment_witness(mail)
    elif step["next"] == "generative":
        progress = mesh.route_generative(world, target["branch"], target, step["fact"])
    else:
        return step
    # The query may live above the operation just serviced. Return its current
    # ticket for the next turn, without conflating a descendant's grant or result with it.
    head = mesh.invoke(world, {"op": "inspect-environment-query", "branch": branch})
    return {"next": step["next"], "performed": step, "result": progress, "consumer": head["ticket"]}
