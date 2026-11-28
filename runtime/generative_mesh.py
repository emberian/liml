"""Route pre-issue cursor forks, sealed callbacks and addressed Candle questions."""

from calculus.notation import fields, nat, sequence
from candle.common import validate_claim
from .capsule_store import digest, packed


GENERATIVE_PRIVATE = frozenset({
    "export-ground-template", "install-ground-template",
    "seal-generative", "install-generative", "answer-generative",
    "recall-generative", "deliver-generative",
    "export-generative-cursor", "install-generative-cursor", "request-generative-resume",
    "derive-generative-resume", "issue-generative-resume",
})
GENERATIVE_ROUTES = frozenset({
    "carry-ground-template", "carry-generative", "send-generative", "receive-generative", "route-generative",
    "carry-generative-cursor", "resume-generative-cursor",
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


def _cursor_origin(record):
    origin = fields(record["origin"], ["world", "root"])
    nat(origin["world"])
    nat(origin["root"])
    return origin


class GenerativeRoutes:
    def carry_ground_template(self, world, root, target, as_root):
        """Transfer an audited pre-issue template while its source custodian is online."""
        for address in (world, root, target, as_root):
            nat(address)
        envelope = self._send(world, {"op": "export-ground-template", "root": root})
        fields(envelope, ["world", "root", "template"])
        template = envelope["template"]
        if (envelope["world"], envelope["root"]) != (world, root):
            raise ValueError("ground template was exported at a different address")
        origin = {k: nat(template[k]) for k in ("world", "root")}
        result = self._send(target, {"op": "install-ground-template", "root": as_root, "envelope": envelope})
        if packed(result) != packed({"world": target, "root": as_root, "origin": origin}):
            raise ValueError("receiving vat installed a different ground template")
        return result

    def carry_generative_cursor(self, world, root, target, as_root):
        """Copy the pre-issue checkpoint while retaining its original author address."""
        for address in (world, root, target, as_root):
            nat(address)
        if world not in self.members or target not in self.members:
            raise ValueError("generative cursor custody requires configured members")
        envelope = self._send(world, {"op": "export-generative-cursor", "root": root})
        fields(envelope, ["world", "root", "origin", "checkpoint", "digest"])
        if (nat(envelope["world"]), nat(envelope["root"])) != (world, root):
            raise ValueError("checkpoint was exported from a different cursor root")
        origin = _cursor_origin(envelope)
        checkpoint = envelope["checkpoint"]
        if not isinstance(checkpoint, dict) or any(
                nat(checkpoint.get(k)) != origin[k] for k in ("world", "root")):
            raise ValueError("exported cursor checkpoint differs from its original author or root")
        if envelope["digest"] != digest({k: v for k, v in envelope.items() if k != "digest"}):
            raise ValueError("cursor envelope differs from the exporting vat's digest")
        installed = self._send(target, {"op": "install-generative-cursor", "root": as_root,
                                        "envelope": envelope})
        expected = {"world": target, "root": as_root, "origin": origin,
                    "checkpoint_digest": digest(checkpoint)}
        if packed(installed) != packed(expected):
            raise ValueError("receiving cursor root does not retain the exported checkpoint")
        return installed

    def resume_generative_cursor(self, world, root, branch, owner, extension, regraft=None, further=None):
        """Have the original author reopen the cursor, then issue at the receiving cut."""
        for address in (world, root, branch):
            nat(address)
        if world not in self.members:
            raise ValueError("generative cursor has no configured receiving vat")
        request = {"op": "request-generative-resume", "root": root,
                   "branch": branch, "owner": owner, "extension": extension}
        if regraft is not None:
            request["regraft"] = regraft
        if further is not None:
            request["further"] = further
        q = self._send(world, request)
        fields(q, ["world", "root", "branch", "origin", "checkpoint_digest", "owner_digest",
                   "extension", "regraft", "further"])
        origin = _cursor_origin(q)
        expected = {"world": world, "root": root, "branch": branch, "owner_digest": digest(owner),
                    "extension": extension, "regraft": regraft, "further": [] if further is None else further}
        if packed({k: q[k] for k in expected}) != packed(expected):
            raise ValueError("receiving vat requested a different cursor continuation or owner")
        author = origin["world"]
        if author not in self.members:
            raise ValueError("the original cursor author has no configured vat")
        derived = self._send(author, {"op": "derive-generative-resume", "question": q})
        fields(derived, ["question", "publication"])
        if packed(derived["question"]) != packed(q):
            raise ValueError("author's cursor publication answers a different resume request")
        publication = derived["publication"]
        if not isinstance(publication, dict) or nat(publication.get("world")) != author:
            raise ValueError("resumed publication came from another cursor author")
        issued = self._send(world, {"op": "issue-generative-resume", "owner": owner,
                                    "question": q, "publication": publication})
        parent = {"kind": "generative-cursor-resume/1", "world": world, "root": root,
                  "origin": origin, "checkpoint_digest": q["checkpoint_digest"], "question_digest": digest(q)}
        if not isinstance(issued, dict) or packed(issued.get("parent")) != packed(parent):
            raise ValueError("receiving branch lost the addressed cursor continuation")
        return issued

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
        if op == "resume-generative-cursor":
            required = ["world", "root", "branch", "owner", "extension"]
            fields(request, ["op", *required], ["regraft", "further"])
            return self.resume_generative_cursor(*(request[key] for key in required),
                                                 regraft=request.get("regraft"), further=request.get("further"))
        if op == "carry-ground-template":
            names, route = ["world", "root", "target", "as_root"], self.carry_ground_template
        elif op == "carry-generative-cursor":
            names, route = ["world", "root", "target", "as_root"], self.carry_generative_cursor
        elif op == "carry-generative":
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
