"""Drive a parked lexical return from a subscribed offer while its author is offline."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cake.interactionNetBackend import CheckedRouting
from cake.replay import native_worker
from examples.scoped_family import EXTRA_FACT, GROWN, WEST_FACT, policy, set_cut, step, survey_return
from runtime import json_words
from runtime.interaction_net import InteractionNet
from runtime.language import NativeKernel
from runtime.mesh import Mesh, local_member
from runtime.scoped_interaction import ScopedInteraction
from runtime.scoped_interaction_observer import ScopedSubscriber, control_policy
from runtime.scoped_interaction_protocol import AdoptEdition, RequestSite, Resume, capture, decode_offer, edit_words

AUTHOR, OWNER, DONOR = 71, 72, 73
PARENT, CHILD, SOURCE_ROOT = 1, 3, 61
EDITION, SITE, CATALOG = 7, 52, 12
REPLAY = policy(WEST_FACT, EXTRA_FACT)
LIVE = dict(policy(WEST_FACT), proof_rules=[
    {"ground": EXTRA_FACT[:2], "provider": {"world": DONOR, "root": CATALOG}, "cases": [[SITE, [1, 89]]]}
])


def flight_control():
    """Prefer the published chart, request its proof, then accept the complete return."""
    def equal(name, value):
        return {"eq": [{"param": name}, value]}

    choosing_edition = equal("kind", 1)
    eligible = {"if": [choosing_edition, equal("name", EDITION),
                       {"if": [equal("kind", 0), equal("name", SITE), equal("edition", GROWN[2])]}]}
    return control_policy(eligible, priority={"if": [choosing_edition, 0, 1]})


class Screen:
    """The control packet always originates at a graph port, including malformed input."""
    def __init__(self, mesh, routing, world, branch, allow, *, snapshot=None):
        if snapshot is None:
            self.net = InteractionNet(lambda route: True, origin=f"cockpit-{world}-{branch}", admission=routing)
        else:
            self.net = InteractionNet.resume(snapshot, lambda route: True, admission=routing)
        self.adapter = ScopedInteraction(mesh, self.net, world, branch, name="survey",
                                         editions=[(EDITION, GROWN)], authorize=allow, restored=snapshot is not None)
        if snapshot is None:
            self.net.node("display", "hold", kind="words")
            self.net.connect(self.adapter.view, "display")

    def view(self):
        self.adapter.refresh()
        self.adapter.advance()
        words = self.net.value("display")
        return None if words is None else decode_offer(words)

    def submit(self, words):
        self.net.publish(self.adapter.controls, words)
        (result,) = self.adapter.advance()
        assert result["route"] == self.adapter.route
        return result

    def click(self, view, action, expected):
        result = self.submit(edit_words(view, action))
        assert result["status"] == expected, result
        return result

    def run_control(self, observer, kernel, action, expected):
        assert observer.react(kernel) == action
        (result,) = self.adapter.advance()
        assert result["status"] == expected and result["route"] == self.adapter.route, result
        return result


def run(directory):
    worlds = {w: local_member(w, directory / f"{w}.sqlite") for w in (AUTHOR, OWNER, DONOR)}
    worker = str(native_worker())
    client_kernel = NativeKernel(worker)
    for member in worlds.values():
        member["argv"].extend(["--kernel", worker])
    with CheckedRouting() as routing, Mesh({w: worlds[w] for w in (AUTHOR, OWNER)}) as mesh:
        parent = survey_return(mesh, AUTHOR, PARENT, 0, policy())
        parent_display = mesh.invoke(AUTHOR, {"op": "reopen-scoped", "branch": PARENT, "residual": True})
        carried = mesh.carry_scoped(AUTHOR, PARENT, SOURCE_ROOT, OWNER, CHILD,
                                    replay_policy=REPLAY, live_policy=policy())
        original = Screen(mesh, routing, AUTHOR, PARENT, lambda *args: False).view()
        child = Screen(mesh, routing, OWNER, CHILD, lambda action, *_: action == "resume")
        copy = child.view()
        assert (original.row, original.journal, original.claims, original.missing) == (
            copy.row, copy.journal, copy.claims, copy.missing)
        assert original.ticket != copy.ticket
        child.click(original, Resume(), "refused")
        child.click(copy, AdoptEdition(EDITION), "refused")
        assert mesh.invoke(OWNER, {"op": "inspect-scoped", "branch": CHILD})["ticket"] == carried["ticket"]
        set_cut(mesh, OWNER, CHILD, carried, REPLAY, LIVE)

        # Both copies displayed 88. The author can independently spend the original return.
        head = set_cut(mesh, AUTHOR, PARENT, parent, REPLAY, policy(WEST_FACT))
        for expected in ("answered", "asked", "answered", "done"):
            head = step(mesh, AUTHOR, PARENT, head)
            assert head["status"] == expected
        assert head["event"]["value"] == 89

    # Only the receiver and the proof donor are online. Their journals survive the cockpit.
    with CheckedRouting() as routing, Mesh({w: worlds[w] for w in (OWNER, DONOR)}) as mesh:
        mesh.invoke(DONOR, {"op": "publish-witnesses", "root": CATALOG, "candidates": [89]})
        allowed = {Resume(), AdoptEdition(EDITION)}
        child = Screen(mesh, routing, OWNER, CHILD, lambda action, route, offer, selected: selected in allowed)
        observer = ScopedSubscriber.attach(child.net, "proof-clerk", child.adapter.view, flight_control())
        child.adapter.bind(observer.output)
        initial = child.view()
        adoption = child.run_control(observer, client_kernel, AdoptEdition(EDITION), "stepped")
        grew = adoption["result"]
        child.adapter.bind(child.adapter.controls)
        waiting = child.view()
        assert waiting.missing == (tuple(EXTRA_FACT),)
        child.click(initial, Resume(), "refused")
        # Splice two genuine observations: the parent's wait into the child's new ticket.
        torn = capture(dict(parent_display, ticket=grew["ticket"], revision=grew["revision"]), [(EDITION, GROWN)])
        assert torn.row == waiting.row and torn.ticket == waiting.ticket and torn.claims != waiting.claims
        child.click(torn, Resume(), "refused")

        child.click(waiting, RequestSite(SITE), "refused")
        allowed.add(RequestSite(SITE))
        obsolete = child.click(waiting, RequestSite(SITE), "requested")["ticket"]
        assert obsolete["caller"] == OWNER and obsolete["world"] == DONOR
        changed = set_cut(mesh, OWNER, CHILD, grew, REPLAY, policy(WEST_FACT))
        try:
            mesh.receive_scoped_ground(obsolete)
        except (RuntimeError, ValueError) as error:
            assert "authority changed" in str(error), str(error)
        else:
            raise AssertionError("a revoked proof site delivered a live grant")
        assert mesh.invoke(OWNER, {"op": "inspect-scoped", "branch": CHILD})["ticket"] == changed["ticket"]
        live = set_cut(mesh, OWNER, CHILD, changed, REPLAY, LIVE)

        # The same program now sees one unpaid case in the edition it selected.
        route = child.adapter.bind(observer.output)
        ready = child.view()
        assert ready.ticket == live["ticket"]
        issued = child.run_control(observer, client_kernel, RequestSite(SITE), "requested")
        assert observer.react(client_kernel) is None and child.adapter.advance() == ()
        child.net.reply(route, issued["cursor"], edit_words(ready, RequestSite(SITE)))
        assert child.adapter.advance() == ()
        ticket = issued["ticket"]
        screenshot = json_words.dumps({"graph": child.net.snapshot(), "resident": observer.snapshot()})

    with Mesh({w: worlds[w] for w in (OWNER, DONOR)}) as mesh:
        funded = mesh.receive_scoped_ground(ticket)
        assert funded["status"] == "ground-admitted" and funded["fact"] == EXTRA_FACT
        assert funded["claim"]["cases"] == [[SITE, [1, 89]]]
        assert mesh.receive_scoped_ground(ticket) == dict(funded, duplicate=True)

    with CheckedRouting() as routing, Mesh({OWNER: worlds[OWNER]}) as mesh:
        saved = json_words.loads(screenshot)
        final = Screen(mesh, routing, OWNER, CHILD, lambda action, *_: action == "resume", snapshot=saved["graph"])
        restored = ScopedSubscriber.restore(final.net, saved["resident"])
        final.adapter.bind(restored.output)
        offer = final.view()
        assert offer.ticket == funded["ticket"] and not offer.missing
        resumed = final.run_control(restored, client_kernel, Resume(), "stepped")
        receipt = resumed["result"]
        assert receipt["event"]["proof"]["claims"] == [[41, *WEST_FACT], [SITE, *EXTRA_FACT]]
        # Even a new publisher cursor cannot spend the obsolete owner ticket.
        final.net.publish(restored.output, edit_words(offer, Resume()))
        (stale,) = final.adapter.advance()
        assert stale["status"] == "refused"
        assert final.view() is None
        next_call = step(mesh, OWNER, CHILD, receipt)
        answer = step(mesh, OWNER, CHILD, next_call)
        done = step(mesh, OWNER, CHILD, answer)
        assert next_call["event"]["question"][-1] == 88 and done["event"]["value"] == 89
    return {"parent_receipt": list(original.row), "parent_value": head["event"]["value"],
            "edition": EDITION, "additional_obligation": list(waiting.missing[0]),
            "resident_events": [{"action": result["action"], "route": result["route"].provider,
                                 "cursor": result["cursor"]} for result in (adoption, issued, resumed)],
            "proof_ticket": ticket,
            "ground": funded["fact"], "candle_event": funded["event_sha256"],
            "participating_cases": receipt["event"]["proof"]["claims"], "offline_value": done["event"]["value"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
