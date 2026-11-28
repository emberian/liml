"""Route only the uncovered premises of a scoped common-witness theorem."""

from calculus.notation import fields, nat


class ScopedTransportRoutes:
    def send_scoped_transport(self, owner, branch, ticket, fact, *, bank=None):
        command = {"op": "prepare-scoped-transport", "branch": branch, "ticket": ticket, "fact": fact}
        if bank is not None:
            command["bank"] = bank
        question = self._send(owner, command)
        remote = bool(question["claim"]["cases"])
        if remote:
            self._obtain(owner, branch, "witness", question)
        return {**{key: question[key] for key in ("caller", "branch", "slot", "world")}, "remote": remote}

    def receive_scoped_transport(self, token):
        fields(token, ["caller", "branch", "slot", "world", "remote"])
        caller, branch, slot, world = (nat(token[key]) for key in ("caller", "branch", "slot", "world"))
        if type(token["remote"]) is not bool:
            raise ValueError("invalid scoped transport route")
        reply = None
        if token["remote"]:
            reply = self._send(world, {"op": "recall-witness", "caller": caller, "branch": branch, "slot": slot})
            if reply is None:
                raise ValueError("the scoped donor has no retained reply for this request")
        return self._send(caller, {"op": "settle-scoped-transport", "branch": branch, "world": world,
                                   "slot": slot, "reply": reply})
