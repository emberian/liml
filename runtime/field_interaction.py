"""A trusted vat pairs one typed resident event with one dependent field.

Both workers are side-effect free. The SQLite transaction commits the field
receipt, the compiled resident's new package and the paired request together.
The route and replay grants are supplied by the receiving application.
"""
from copy import copy

from calculus.reply import field_packet, field_verdict
from . import field_store, growing_requests, json_words
from .capsule_store import digest, packed
from .interaction_machine import reply_words
from .interaction_net import InteractionNet
from .interaction_package import ResidentPackage
from .language import decimal_integer, decimal_text
from .resident import nat
from .vat import Refused


class _Hold(Exception):
    """Return a domain response after rolling back a staged field operation."""


class _FieldTrace:
    def __init__(self, kernel, packet):
        self.kernel, self.expected, self.answer = kernel, packet, None

    def packet(self, words, **options):
        answer = self.kernel.packet(words, **options)
        if words == self.expected:
            self.answer = list(answer)
        return answer

    def __getattr__(self, name):
        return getattr(self.kernel, name)


def _words(xs):
    if not isinstance(xs, (tuple, list)):
        raise Refused("expected a flat sequence of word tokens")
    return [nat(x) for x in xs]


def _mode(net):
    return "event" if net.value("callback")[1] else "signal"


class FieldInteraction:
    def __init__(self, store, *, admission, machine, permit):
        self.store = store
        self.admission, self.machine, self.permit = admission, machine, permit

    def capture(self, branch, root, resident=None, *, allowed=None):
        """Seal the current pair. A previously bound field uses its own resident and replay cut."""
        branch, root = decimal_text(nat(branch)), nat(root)
        with self.store.transaction():
            state = self.store.state(branch)
            binding = state.get("field_resident")
            if binding is not None:
                if resident is not None and binding["package"] != list(resident.words()):
                    raise Refused("capture must use the resident attached to this field revision")
                resident = ResidentPackage.from_words(binding["package"])
                self._graph(branch, resident, allowed)
            elif resident is None:
                raise Refused("supply the originating field's live resident")
            image = field_store.seal(self.store, branch, state, root)
            if image["revision"] != state["revision"]:
                raise Refused("the root belongs to a different field revision")
            return packed({"version": 1, "image": image, "resident": resident.words()}).encode("utf-8")

    def _graph(self, branch, package, allowed, *, trace=None):
        def exchange(words):
            answer = self.machine(words)
            if trace is not None and words[0] == 3:
                trace.append(list(answer))
            return answer
        net = InteractionNet(self.permit, origin=f"vat/{decimal_text(self.store.world)}/fields/{branch}",
                             admission=self.admission, machine=exchange)
        _, commit = net.prepare_resident("callback", package, allowed=allowed)
        commit()
        mode = _mode(net)
        net.source("answer", "words", mode=mode)
        net.connect("answer", "callback", mode)
        return net

    def install(self, branch, parcel_bytes, *, authorize, allowed):
        """Authenticate the pairing and readmit the two archives locally."""
        branch = decimal_text(nat(branch))
        parcel = json_words.loads(parcel_bytes)
        if (not isinstance(parcel, dict) or set(parcel) != {"version", "image", "resident"}
                or type(parcel["version"]) is not int or parcel["version"] != 1):
            raise Refused("unsupported field and resident package")
        image = parcel["image"]
        package = ResidentPackage.from_words(parcel["resident"])
        with self.store.transaction():
            if authorize(image, package) is not True:
                raise Refused("field and resident pairing denied by the recipient")
            self._graph(branch, package, allowed)
            out = field_store.install(self.store, branch, {"op": "install-fields",
                                      "branch": decimal_integer(branch), "archive": image})
            state = self.store.state(branch)
            pin = digest(parcel)
            if "field_resident" in state:
                if state["field_resident"]["source"] != pin:
                    raise Refused("another resident is already bound to this field")
                return out
            if state["revision"] != image["revision"] or state["completed"] is not None:
                raise Refused("an existing field advanced beyond the incoming resident")
            state["field_resident"] = {"package": list(package.words()), "source": pin}
            self.store.save(branch, state)
            self.store.event(branch, op="bind-field-resident", source=pin, revision=state["revision"])
            return out

    def _open(self, branch, allowed, trace=None):
        state = self.store.state(branch)
        binding = state.get("field_resident")
        if binding is None:
            raise Refused("this field branch has no resident callback")
        package = ResidentPackage.from_words(binding["package"])
        return state, self._graph(branch, package, allowed, trace=trace)

    @staticmethod
    def _view(out, net, words, *, duplicate=False):
        return dict(out, field_ticket=words, resident_ticket=list(net.value("callback")),
                    pc=net.machine_state("callback")["pc"], duplicate=duplicate)

    def _poll(self, state, net):
        if state["completed"] is not None:
            return self._view(state["completed"], net, state["field_resident"]["terminal"])
        cut = growing_requests.current_cut(self.store)
        query = dict(op="receive-fields", facts=cut["facts"], archive=state["archive"], extra=[])
        raw = self.store.kernel.packet(field_packet(query))
        decision = field_verdict(query, raw)
        if decision["status"] == "awaiting-field":
            field_store.check_receipt(state["base"], decision)
        out = field_store.result(decision, cut, state["revision"])
        return self._view(out, net, raw)

    def poll(self, branch, *, allowed):
        """Read the open native ticket against the receiver's current evidence."""
        with self.store.transaction(read=True):
            return self._poll(*self._open(decimal_text(nat(branch)), allowed))

    def submit(self, branch, *, field_ticket, resident_ticket, tag, value, allowed):
        branch = decimal_text(nat(branch))
        request = {"field": _words(field_ticket), "resident": _words(resident_ticket),
                   "tag": nat(tag), "value": nat(value)}
        intent = digest(request)
        try:
            with self.store.transaction():
                side = []
                state, net = self._open(branch, allowed, trace=side)
                prior = self.store.one(
                    """SELECT event FROM journal WHERE branch=?
                       AND json_extract(event,'$.op')='field-resident-step'
                       AND json_extract(event,'$.intent')=?""", branch, intent)
                if prior is not None:
                    if prior["request"] != request:
                        raise Refused("resident request digest collision")
                    return dict(prior["result"], duplicate=True)
                here = self._poll(state, net)
                if here["status"] != "awaiting-field":
                    return dict(here, status="closed" if state["completed"] else here["status"])
                if request["field"] != here["field_ticket"]:
                    return dict(here, status="stale-field")
                if request["resident"] != here["resident_ticket"]:
                    return dict(here, status="stale-resident")
                net.publish("answer", reply_words(resident_ticket, tag, [value]))
                net.advance()
                if not side or not side[0]:
                    return dict(here, status="resident-refused" if side else "not-permitted",
                                resident_answer=side[0] if side else None)
                cut = growing_requests.current_cut(self.store)
                packet = field_packet(dict(op="receive-fields", facts=cut["facts"],
                                           archive=state["archive"], extra=[value]))
                view = copy(self.store)
                view.kernel = _FieldTrace(self.store.kernel, packet)
                out = field_store.advance(view, branch, state, dict(op="supply-field",
                                          revision=state["revision"], branch=decimal_integer(branch), value=value))
                raw = view.kernel.answer
                if out["status"] not in ("awaiting-field", "returned"):
                    raise _Hold(dict(here, **{k: v for k, v in out.items() if k != "duplicate"},
                                     resident_answer=side[0], field_answer=raw))
                if raw is None or raw[0] != (9 if out["status"] == "returned" else 8):
                    raise Refused("field receipt is missing its matching native answer")
                state["field_resident"]["package"] = list(net.capture_resident("callback").words())
                if out["status"] == "returned":
                    state["field_resident"]["terminal"] = raw
                self.store.save(branch, state)
                result = dict(self._view(out, net, raw), resident_answer=side[0], field_answer=raw)
                self.store.event(branch, op="field-resident-step", intent=intent, request=request,
                                 result=result, revision=out["revision"])
                return result
        except _Hold as refused:
            return refused.args[0]
