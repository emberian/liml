"""Move sealed generative callbacks and route their addressed Candle questions."""

from calculus.notation import fields, nat, sequence
from candle.common import validate_claim
from .capsule_store import digest, packed


GENERATIVE_PRIVATE = frozenset({
    "seal-generative", "install-generative", "answer-generative",
    "recall-generative", "deliver-generative",
})
GENERATIVE_ROUTES = frozenset({
    "carry-generative", "send-generative", "receive-generative", "route-generative",
})


def _fact(row):
    port, key, ticket = map(nat, sequence(row, "generative fact", 3))
    if port > 1:
        raise ValueError("generative fact needs a Boolean port")
    return [port, key, ticket]


def _question(q):
    fields(q, ["caller", "branch", "slot", "world", "root", "candidate", "claim", "fact"])
    for name in ("caller", "branch", "slot", "world", "root", "candidate"):
        nat(q[name])
    if _fact(q["fact"])[2] != q["candidate"]:
        raise ValueError("generative question names another candidate for its fact")
    validate_claim(**fields(q["claim"], ["scope", "cases"]))
    if q["caller"] == q["world"]:
        raise ValueError("generative donor must be addressed at another vat")


def _check_reply(reply, question):
    if not isinstance(reply, dict) or packed(reply.get("question")) != packed(question):
        raise ValueError("generative donor has no matching reply for this full question")


class GenerativeRoutes:
    def carry_generative(self, world, branch, root, target, child, owner):
        """Install a frozen offer or selected callback with its exact source pin."""
        for address in (world, branch, root, target, child):
            nat(address)
        if world not in self.members or target not in self.members:
            raise ValueError("generative custody requires configured members")
        if (world, branch) == (target, child):
            raise ValueError("generative custody requires a distinct receiving branch")
        archive = self._send(world, {"op": "seal-generative", "branch": branch, "root": root})
        origin = {"world": world, "branch": branch, "root": root}
        if not isinstance(archive, dict) or any(
                type(archive.get(k)) is not int or archive[k] != v for k, v in origin.items()):
            raise ValueError("generative archive names another source publication")
        signed = {key: value for key, value in archive.items() if key != "sha256"}
        if archive.get("sha256") != digest(signed):
            raise ValueError("generative archive digest does not match the sealed publication")
        result = self._send(target, {"op": "install-generative", "branch": child,
                                     "owner": owner, "archive": archive})
        pin = {**origin, "sha256": archive["sha256"]}
        if not isinstance(result, dict) or packed(result.get("parent")) != packed(pin):
            raise ValueError("receiving generative branch did not retain its source pin")
        return result

    def send_generative(self, world, branch, ticket, fact):
        """Have the recipient name its pending fact, then obtain a durable donor reply."""
        nat(world)
        nat(branch)
        requested = _fact(fact)
        q = self._send(world, {"op": "question-generative", "branch": branch,
                               "ticket": ticket, "fact": requested})
        _question(q)
        if q["fact"] != requested:
            raise ValueError("generative question names another physical fact")
        reply = self._obtain(world, branch, "generative", q)
        _check_reply(reply, q)
        return q

    def receive_generative(self, question):
        """Reopen the issuing donor's mailbox and deliver to the named recipient."""
        _question(question)
        if question["caller"] not in self.members:
            raise ValueError("generative question has no configured receiving vat")
        reply = self._send(question["world"], {"op": "recall-generative", "question": question})
        _check_reply(reply, question)
        return self._send(question["caller"], {"op": "deliver-generative",
                                               "branch": question["branch"], "reply": reply})

    def route_generative(self, world, branch, ticket, fact):
        return self.receive_generative(self.send_generative(world, branch, ticket, fact))

    def generative_route(self, request):
        op = request["op"]
        if op == "carry-generative":
            names = ["world", "branch", "root", "target", "child", "owner"]
            route = self.carry_generative
        elif op in ("send-generative", "route-generative"):
            names = ["world", "branch", "ticket", "fact"]
            route = self.send_generative if op == "send-generative" else self.route_generative
        elif op == "receive-generative":
            names, route = ["question"], self.receive_generative
        else:
            raise ValueError("unknown generative mesh operation")
        fields(request, ["op", *names])
        return route(*(request[key] for key in names))
