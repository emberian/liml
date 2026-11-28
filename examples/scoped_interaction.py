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
from runtime.scoped_interaction_observer import ScopedSubscriber, request_policy
from runtime.scoped_interaction_protocol import AdoptEdition, RequestSite, Resume, capture, decode_offer, edit_words

AUTHOR, OWNER, DONOR = 71, 72, 73
PARENT, CHILD, SOURCE_ROOT = 1, 3, 61
EDITION, SITE, CATALOG = 7, 52, 12
REPLAY = policy(WEST_FACT, EXTRA_FACT)
LIVE = dict(policy(WEST_FACT), proof_rules=[
    {"ground": EXTRA_FACT[:2], "provider": {"world": DONOR, "root": CATALOG}, "cases": [[SITE, [1, 89]]]}
])


class Screen:
    """The control packet always originates at a graph port, including malformed input."""
    def __init__(self, mesh, routing, world, branch, allow):
        self.net = InteractionNet(lambda route: True, origin=f"cockpit-{world}-{branch}", admission=routing)
        self.adapter = ScopedInteraction(mesh, self.net, world, branch, name="survey",
                                         editions=[(EDITION, GROWN)], authorize=allow)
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


def run(directory):
    worlds = {w: local_member(w, directory / f"{w}.sqlite") for w in (AUTHOR, OWNER, DONOR)}
    worker = str(native_worker())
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
        initial = child.view()
        adoption = child.click(initial, AdoptEdition(EDITION), "stepped")
        grew = adoption["result"]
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

        # A separately authored resident now chooses which proof to request by reading
        # the actual signal at its own subscription. Rebinding invalidates the old controls.
        program = request_policy({"eq": [{"param": "site"}, SITE]}, priority={"param": "index"})
        observer = ScopedSubscriber.attach(child.net, "proof-clerk", child.adapter.view, program)
        route = child.adapter.bind(observer.output)
        ready = child.view()
        assert ready.ticket == live["ticket"]
        client_kernel = NativeKernel(worker)
        assert observer.react(client_kernel) == RequestSite(SITE)
        (issued,) = child.adapter.advance()
        assert issued["status"] == "requested" and issued["route"] == route
        assert observer.react(client_kernel) is None and child.adapter.advance() == ()
        child.net.reply(route, issued["cursor"], edit_words(ready, RequestSite(SITE)))
        assert child.adapter.advance() == ()
        ticket = issued["ticket"]

    with Mesh({w: worlds[w] for w in (OWNER, DONOR)}) as mesh:
        funded = mesh.receive_scoped_ground(ticket)
        assert funded["status"] == "ground-admitted" and funded["fact"] == EXTRA_FACT
        assert funded["claim"]["cases"] == [[SITE, [1, 89]]]
        assert mesh.receive_scoped_ground(ticket) == dict(funded, duplicate=True)

    with CheckedRouting() as routing, Mesh({OWNER: worlds[OWNER]}) as mesh:
        final = Screen(mesh, routing, OWNER, CHILD, lambda action, *_: action == "resume")
        offer = final.view()
        assert offer.ticket == funded["ticket"] and not offer.missing
        receipt = final.click(offer, Resume(), "stepped")["result"]
        assert receipt["event"]["proof"]["claims"] == [[41, *WEST_FACT], [SITE, *EXTRA_FACT]]
        final.click(offer, Resume(), "refused")
        assert final.view() is None
        next_call = step(mesh, OWNER, CHILD, receipt)
        answer = step(mesh, OWNER, CHILD, next_call)
        done = step(mesh, OWNER, CHILD, answer)
        assert next_call["event"]["question"][-1] == 88 and done["event"]["value"] == 89
    return {"parent_receipt": list(original.row), "parent_value": head["event"]["value"],
            "edition": EDITION, "additional_obligation": list(waiting.missing[0]),
            "proof_event": {"route": issued["route"].provider, "cursor": issued["cursor"], "ticket": ticket},
            "ground": funded["fact"], "candle_event": funded["event_sha256"],
            "participating_cases": receipt["event"]["proof"]["claims"], "offline_value": done["event"]["value"]}


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        print(json_words.dumps(run(Path(directory)), indent=2))
