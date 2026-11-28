"""Route addressed requests and transport suspended residents through a trusted cluster."""

import argparse
from pathlib import Path
import sys
from threading import Lock

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cluster.host import Worker
from runtime import json_words, scoped_checkpoint
from runtime.generative_mesh import GENERATIVE_PRIVATE, GENERATIVE_ROUTES, GenerativeRoutes
from runtime.membrane_router import MembraneRoutes
from runtime.scoped_transport_routes import ScopedTransportRoutes
from runtime.language import decimal_integer, decimal_text

_INHERIT_SELECTION = object()


def local_member(world, database):
    vat = Path(__file__).with_name("vat.py")
    return {"argv": [sys.executable, str(vat), "--store", str(database), "--world", decimal_text(world)]}


class Mesh(GenerativeRoutes, MembraneRoutes, ScopedTransportRoutes):
    """Member journals own pending calls and outcomes. The router can be restarted."""

    def __init__(self, members):
        if any(type(world) is not int or world < 0 for world in members):
            raise ValueError("member names must be natural world IDs")
        self.members = dict(members)
        self.workers = {}
        self.locks = {world: Lock() for world in members}
        self.closed = False

    def _send(self, world, request):
        if type(world) is not int or world not in self.members:
            raise ValueError("world has no configured member")
        # A member pipe has ordered replies without request IDs. Keep the
        # request paired with its reply while other worlds make progress.
        with self.locks[world]:
            if self.closed:
                raise ValueError("mesh is closed")
            if world not in self.workers:
                self.workers[world] = Worker(self.members[world])
            try:
                return self.workers[world].turn(request)
            except (OSError, RuntimeError):
                # The target may have committed. An explicit retry consults its journal.
                self.workers.pop(world).close()
                raise

    def invoke(self, world, request):
        if (isinstance(request, dict) and request.get("op") == "accept-membrane-return"
                and ("generation" in request or "delegate" in request)):
            raise ValueError("route a membrane writer turn from its addressed custodian")
        if not isinstance(request, dict) or request.get("op") in GENERATIVE_PRIVATE or request.get("op") in (
                "deliver-scoped-ground", "settle-scoped-transport", "install-circle-warrant", "install-membrane", "seal-membrane",
                "export-clock-section", "install-clock-section", "seal-section-interface", "install-section-interface",
                "import-membrane-proposal", "membrane-question",
                "deliver-membrane", "read-channel", "recall-channel",
                "deliver", "answer", "deliver-witness", "answer-witness", "recall-witness", "deliver-environment-query",
                "deliver-callback", "answer-callback", "recall-callback",
                "deliver-capsule", "answer-capsule", "recall-capsule",
                "seal-capsule", "install-capsule", "seal-conversion", "install-conversion",
                "seal-script", "install-script", "seal-fields", "install-fields",
                "seal-function", "install-function", "seal-scoped", "install-scoped",
                "deliver-flight", "answer-flight", "recall-flight",
                "deliver-measurement", "answer-measurement", "recall-measurement",
                "deliver-field-forecast", "answer-field-forecast", "recall-field-forecast",
                "deliver-fact", "answer-fact", "recall-fact"):
            raise ValueError("use the mesh to route private member operations")
        return self._send(world, request)

    def copy_section_interface(self, world, root, target, as_root, sponsor):
        from runtime import section_interface
        return section_interface.copy(self, world, root, target, as_root, sponsor)

    def copy_clock_section(self, world, root, target, as_root):
        """Deliver an admitted section from its custodian into an immutable receiving root."""
        if any(type(n) is not int or n < 0 for n in (world, root, target, as_root)):
            raise ValueError("clock section custody requires natural world and root addresses")
        envelope = self._send(world, {"op": "export-clock-section", "root": root})
        if envelope["image"]["donor"] != [world, root]:
            raise ValueError("section did not come from its addressed donor")
        return self._send(target, {"op": "install-clock-section", "root": as_root,
                                   "donor": [world, root], "envelope": envelope})

    def copy_circle_warrant(self, world, root, target, as_root):
        """Bind an immutable source judgment to a destination-local evidence root."""
        image = self.invoke(world, {"op": "root-info", "root": root})
        if (not isinstance(image, dict) or image.get("kind") != "circle-warrant"
                or image.get("origin") != {"world": world, "root": root}):
            raise ValueError("circle warrant must be obtained at its originating root")
        return self._send(target, {"op": "install-circle-warrant", "root": as_root, "image": image})

    def _obtain(self, world, branch, kind, question):
        if (not isinstance(question, dict)
                or (question.get("caller"), question.get("branch")) != (world, branch)):
            raise ValueError(f"owner emitted a {kind} question for another branch")
        offer = self._send(question["world"], {"op": f"answer-{kind}", "question": question})
        if not isinstance(offer, dict) or offer.get("question") != question:
            raise ValueError(f"producer returned a {kind} offer for another question")
        return offer

    def _send_offer(self, world, branch, kind):
        step = self._send(world, {"op": f"{kind}-question", "branch": branch})
        if step["op"] != f"ask-{kind}":
            raise ValueError(f"branch did not issue a {kind} question")
        question = step["question"]
        self._obtain(world, branch, kind, question)
        return {key: question[key] for key in ("caller", "branch", "slot", "world")}

    def _receive_offer(self, ticket, kind, *, delivery=None):
        if not isinstance(ticket, dict) or set(ticket) != {"caller", "branch", "slot", "world"}:
            raise ValueError(f"expected a {kind} ticket")
        if not all(type(n) is int and n >= 0 for n in ticket.values()):
            raise ValueError(f"invalid {kind} ticket")
        caller, branch = ticket["caller"], ticket["branch"]
        offer = self._send(ticket["world"], {"op": f"recall-{kind}", "caller": caller,
                                             "branch": branch, "slot": ticket["slot"]})
        if offer is None:
            raise ValueError(f"producer has no reply for this {kind} ticket")
        question = offer.get("question") if isinstance(offer, dict) else None
        if not isinstance(question, dict) or any(question.get(k) != v for k, v in ticket.items()):
            raise ValueError(f"producer returned a reply for another {kind} ticket")
        return self._send(caller, {"op": delivery or f"deliver-{kind}", "branch": branch, "reply": offer})

    def send_scoped_ground(self, owner, branch, ticket, fact):
        """Ask the donor pinned by the receiving vat at this parked family return."""
        q = self._send(owner, {"op": "scoped-ground-question", "branch": branch, "ticket": ticket, "fact": fact})
        self._obtain(owner, branch, "witness", q)
        return {key: q[key] for key in ("caller", "branch", "slot", "world")}

    def receive_scoped_ground(self, ticket):
        """Fetch the durable donor offer and replay its Candle theorem at the owner."""
        return self._receive_offer(ticket, "witness", delivery="deliver-scoped-ground")

    def advance_environment_query(self, world, branch, ticket):
        from runtime import environment_demand
        return environment_demand.advance(self, world, branch, ticket)

    def send_environment_witness(self, owner, branch, ticket):
        """Issue only the rows still needed for the current primitive observation."""
        route = self._send(owner, {"op": "question-environment-query", "branch": branch, "ticket": ticket})
        q = route["question"]
        if route["local"]:
            return {"local": ticket}
        self._obtain(owner, branch, "witness", q)
        return {key: q[key] for key in ("caller", "branch", "slot", "world")}

    def receive_environment_witness(self, ticket):
        """Reopen the donor mailbox or discharge a fully covered fiber at the owner."""
        if isinstance(ticket, dict) and set(ticket) == {"local"}:
            cut = ticket["local"]
            if not isinstance(cut, dict) or "world" not in cut or "branch" not in cut:
                raise ValueError("expected the receiving environment query ticket")
            return self._send(cut["world"], {"op": "reuse-environment-query", "branch": cut["branch"], "ticket": cut})
        return self._receive_offer(ticket, "witness", delivery="deliver-environment-query")

    def send_witness(self, world, branch):
        """Start the call and retain its reply at the producer for later delivery."""
        return self._send_offer(world, branch, "witness")

    def receive_witness(self, ticket):
        """A ticket addresses an issued reply, even after a router restart."""
        return self._receive_offer(ticket, "witness")

    def send_callback(self, world, branch):
        """Park the owner's missing case and issue a reply at its pinned donor."""
        return self._send_offer(world, branch, "callback")

    def receive_callback(self, ticket):
        """Deliver the pinned callback to its owner for a current-cut decision."""
        return self._receive_offer(ticket, "callback")

    def send_capsule_query(self, world, branch):
        """Issue the parked capsule read to the owner of its pinned reply."""
        return self._send_offer(world, branch, "capsule")

    def receive_capsule_query(self, ticket):
        """Deliver the issued reply against the capsule owner's current cut."""
        return self._receive_offer(ticket, "capsule")

    def send_conversion_fact(self, world, branch):
        """Request a Candle proof for a live conversion obligation."""
        return self._send_offer(world, branch, "fact")

    def receive_conversion_fact(self, ticket):
        """Recheck the donor's issued proof at the custodian's current cut."""
        return self._receive_offer(ticket, "fact")

    def send_field_forecast(self, world, branch):
        """Address a forecast proof request to the donor pinned by the field branch."""
        return self._send_offer(world, branch, "field-forecast")

    def receive_field_forecast(self, ticket):
        """Persist the donor's proof with its requesting branch for local rechecking."""
        return self._receive_offer(ticket, "field-forecast")

    def send_measurement(self, world, branch):
        """Ask the next pinned instrument for a reading of the archived coordinate image."""
        return self._send_offer(world, branch, "measurement")

    def receive_measurement(self, ticket):
        """Recover the addressed reading from its producer and run the owner's current-cut check."""
        return self._receive_offer(ticket, "measurement")

    def send_conversion_reply(self, world, branch):
        """Obtain the concrete reply to a request issued by a conversion resident."""
        return self._send_offer(world, branch, "flight")

    def receive_conversion_reply(self, ticket):
        """Deliver the pinned answer to the custodian of the issued request."""
        return self._receive_offer(ticket, "flight")

    def _carry(self, kind, world, branch, root, target, child, fields, options):
        if any(type(n) is not int or n < 0 for n in (world, branch, root, target, child)):
            raise ValueError(f"{kind} addresses must be natural numbers")
        if world == target or world not in self.members or target not in self.members:
            raise ValueError(f"{kind} transport requires two distinct configured members")
        archive = self._send(world, {"op": f"seal-{kind}", "branch": branch, "root": root})
        if (not isinstance(archive, dict) or not {"world", "branch", "root", *fields} <= archive.keys()
                or any(type(archive[k]) is not int for k in ("world", "branch", "root"))
                or (archive["world"], archive["branch"], archive["root"]) != (world, branch, root)):
            raise ValueError(f"source returned a {kind} for another publication")
        request = {"op": f"install-{kind}", "branch": child, "archive": archive, **options}
        return self._send(target, request)

    def carry_capsule(self, world, branch, root, target, child, program=None):
        """Seal one publication and install its captured prefix at another member."""
        options = {} if program is None else {"program": program}
        return self._carry("capsule", world, branch, root, target, child,
                           ("program", "entry", "prefix", "evidence"), options)

    def carry_fields(self, world, branch, root, target, child, *, chart=None):
        """Move an open reply, optionally selecting new coordinates for its guarded input."""
        options = {} if chart is None else {"chart": chart}
        return self._carry("fields", world, branch, root, target, child, ("archive", "base", "revision"), options)

    def carry_scoped(self, world, branch, root, target, child, *, replay_policy, live_policy):
        """Replay a sealed lexical call at the receiving vat, then use its live grants."""
        for policy in (replay_policy, live_policy):
            scoped_checkpoint.validate_policy(policy)
        return self._carry("scoped", world, branch, root, target, child, ("image", "revision"),
                           {"replay_policy": replay_policy, "live_policy": live_policy})

    def carry_script(self, world, branch, root, target, child):
        """Replay a sealed conversion script at its historical cuts and install its residual."""
        return self._carry("script", world, branch, root, target, child,
                           ("program", "request", "quanta", "checkpoint"), {})

    def carry_function(self, world, branch, root, target, child):
        """Carry the typed value, lexical environment and publications for its captured frames."""
        return self._carry("function", world, branch, root, target, child, ("closure",), {})

    def carry_conversion(self, world, branch, root, target, child, *, select=_INHERIT_SELECTION,
                         extension=None, providers=None, reply_provider=None):
        """Carry a partially checked conversion with an optional receiving fiber extension."""
        options = {}
        if select is not _INHERIT_SELECTION:
            options["select"] = select
        if extension is not None:
            options["extension"] = extension
        if providers is not None:
            options["providers"] = providers
        if reply_provider is not None:
            options["reply_provider"] = reply_provider
        return self._carry("conversion", world, branch, root, target, child,
                           ("frame", "request", "count", "checked", "source_cut"), options)

    def advance(self, world, branch, budget=None):
        request = {"op": "tick", "branch": branch}
        if budget is not None:
            if type(budget) is not int or budget < 0:
                raise ValueError("capsule query budget must be a natural number")
            request["budget"] = budget
        step = self._send(world, request)
        if step["op"] in ("ask-witness", "ask-callback", "ask-capsule", "ask-flight", "ask-measurement",
                           "ask-field-forecast"):
            kind = step["op"].removeprefix("ask-")
            offer = self._obtain(world, branch, kind, step["question"])
            return self._send(world, {"op": f"deliver-{kind}", "branch": branch, "reply": offer})
        if step["op"] != "ask":
            return step
        question = step["question"]
        if len(question) != 7 or question[:2] != [world, branch]:
            raise ValueError("owner emitted a question for another branch")
        statement = self._send(question[3], {"op": "answer", "question": question})
        delivery = self._send(world, {"op": "deliver", "branch": branch, "statement": statement})
        return {"op": "answered", "question": question, "statement": statement,
                "duplicate": delivery["duplicate"]}

    def close(self):
        self.closed = True
        for world, lock in self.locks.items():
            with lock:
                worker = self.workers.pop(world, None)
                if worker is not None:
                    worker.close()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("members", type=Path, help="JSON mapping world IDs to member process specs")
    args = parser.parse_args()
    with Mesh({decimal_integer(k): v for k, v in json_words.loads(args.members.read_text()).items()}) as mesh:
        for line in sys.stdin:
            try:
                request = json_words.loads(line)
                op = request["op"]
                if op == "advance":
                    value = mesh.advance(request["world"], request["branch"], request.get("budget"))
                elif op == "invoke":
                    value = mesh.invoke(request["world"], request["request"])
                elif op in GENERATIVE_ROUTES:
                    value = mesh.generative_route(request)
                elif op == "copy-clock-section":
                    value = mesh.copy_clock_section(request["world"], request["root"], request["target"], request["as_root"])
                elif op == "copy-section-interface":
                    value = mesh.copy_section_interface(request["world"], request["root"], request["target"],
                                                        request["as_root"], request["sponsor"])
                elif op == "advance-environment-query":
                    value = mesh.advance_environment_query(request["world"], request["branch"], request["ticket"])
                elif op == "send-capsule-query":
                    value = mesh.send_capsule_query(request["world"], request["branch"])
                elif op == "receive-capsule-query":
                    value = mesh.receive_capsule_query(request["ticket"])
                elif op == "send-conversion-fact":
                    value = mesh.send_conversion_fact(request["world"], request["branch"])
                elif op == "receive-conversion-fact":
                    value = mesh.receive_conversion_fact(request["ticket"])
                elif op == "send-field-forecast":
                    value = mesh.send_field_forecast(request["world"], request["branch"])
                elif op == "receive-field-forecast":
                    value = mesh.receive_field_forecast(request["ticket"])
                elif op == "send-measurement":
                    value = mesh.send_measurement(request["world"], request["branch"])
                elif op == "receive-measurement":
                    value = mesh.receive_measurement(request["ticket"])
                elif op == "send-conversion-reply":
                    value = mesh.send_conversion_reply(request["world"], request["branch"])
                elif op == "receive-conversion-reply":
                    value = mesh.receive_conversion_reply(request["ticket"])
                elif op in ("open-membrane", "carry-membrane"):
                    move = mesh.open_membrane if op == "open-membrane" else mesh.carry_membrane
                    value = move(request["world"], request["branch"], request["root"],
                                 request["target"], request["child"])
                elif op == "send-membrane":
                    value = mesh.send_membrane(request["world"], request["branch"], request["index"])
                elif op == "receive-membrane":
                    value = mesh.receive_membrane(request["ticket"])
                elif op == "poll-membrane":
                    value = mesh.poll_membrane(request["world"], request["branch"], request["index"])
                elif op == "return-membrane":
                    value = mesh.return_membrane(request["world"], request["branch"], request["root"],
                                                 request["target"], request["owner"], request["source_root"])
                elif op == "carry-fields":
                    value = mesh.carry_fields(request["world"], request["branch"], request["root"],
                                              request["target"], request["child"], chart=request.get("chart"))
                elif op == "carry-scoped":
                    value = mesh.carry_scoped(request["world"], request["branch"], request["root"],
                                              request["target"], request["child"],
                                              replay_policy=request["replay_policy"],
                                              live_policy=request["live_policy"])
                elif op == "carry-script":
                    value = mesh.carry_script(request["world"], request["branch"], request["root"],
                                              request["target"], request["child"])
                elif op == "carry-function":
                    value = mesh.carry_function(request["world"], request["branch"], request["root"],
                                                request["target"], request["child"])
                elif op == "carry-conversion":
                    options = {key: request[key] for key in ("select", "extension", "providers", "reply_provider")
                               if key in request}
                    value = mesh.carry_conversion(request["world"], request["branch"], request["root"],
                                                  request["target"], request["child"], **options)
                elif op == "carry-capsule":
                    value = mesh.carry_capsule(request["world"], request["branch"], request["root"],
                                               request["target"], request["child"], request.get("program"))
                elif op == "send-callback":
                    value = mesh.send_callback(request["world"], request["branch"])
                elif op == "receive-callback":
                    value = mesh.receive_callback(request["ticket"])
                elif op == "send-witness":
                    value = mesh.send_witness(request["world"], request["branch"])
                elif op == "receive-witness":
                    value = mesh.receive_witness(request["ticket"])
                else:
                    raise ValueError("unknown router operation")
                response = {"ok": True, "value": value}
            except (ValueError, TypeError, KeyError, OSError, RuntimeError) as error:
                response = {"ok": False, "error": str(error)}
            print(json_words.dumps(response), flush=True)


if __name__ == "__main__":
    main()
