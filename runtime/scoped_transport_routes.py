"""Route only the uncovered premises of a scoped common-witness theorem."""

from calculus.notation import fields, nat


class ScopedTransportRoutes:
    def send_scoped_transport(self, owner, branch, ticket, fact, *, bank=None):
        command = {"op": "prepare-scoped-transport", "branch": branch, "ticket": ticket, "fact": fact}
        if bank is not None:
            command["bank"] = bank
        return self._route_scoped_transport(owner, branch, self._send(owner, command))

    @staticmethod
    def _strategy_command(op, branch, ticket, fact, source, resume):
        command = dict(op=op, branch=branch, ticket=ticket, fact=fact)
        if source is not None:
            command["source"] = source
        if resume is not None:
            command["resume"] = resume
        return command

    def scoped_strategy(self, owner, branch, ticket, fact, source=None, *, resume=None, fuel=None):
        """Advance the resident through at most fuel new queries and save its checked prefix."""
        command = self._strategy_command("scoped-strategy", branch, ticket, fact, source, resume)
        if fuel is not None:
            command["fuel"] = fuel
        return self._send(owner, command)

    def rebase_scoped_strategy(self, owner, branch, ticket, fact, prior):
        """Recover the longest still-justified strategy prefix under a fresh receiving ticket."""
        return self._send(owner, self._strategy_command("rebase-scoped-strategy", branch, ticket, fact, None, prior))

    def send_scoped_strategy(self, owner, branch, ticket, fact, source=None, *, resume=None):
        """Finish the decision and issue its actual scoped proof transport."""
        command = self._strategy_command("prepare-scoped-strategy", branch, ticket, fact, source, resume)
        return self._route_scoped_transport(owner, branch, self._send(owner, command))

    def _route_scoped_transport(self, owner, branch, question):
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
