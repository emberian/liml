"""Pulse a checked resident observer with a capture delivered by an InteractionNet."""

from dataclasses import dataclass

from .interaction_net import identifier, natural, payload
from .vat import Refused


@dataclass(frozen=True)
class ObserverPort:
    """A held input and three ordinary sources; all four survive net.snapshot()."""

    name: str

    def install(self, net):
        if not identifier(self.name):
            raise Refused("observer needs a port name")
        outputs = [f"{self.name}.{suffix}" for suffix in ("capture", "report", "result")]
        for address in (self.name, *outputs):
            try:
                net.value(address)
            except Refused:
                continue
            raise Refused(f"observer port already exists: {address}")
        net.node(self.name, "hold", kind="words")
        for address in outputs:
            net.source(address, "words")

    def pulse(self, net, run_words, *, fuel, frame, facts=(), fields=()):
        """Read delivered state, run at this local cut, and publish to the next turn.

        run_words accepts the version-one observer packet and returns its words.
        A result port contains a returned ground triple. The report preserves
        full screens, local prefix, facts, capture and retry status.
        """
        checkpoint = net.value(self.name)
        if checkpoint is None:
            raise Refused("observer has no delivered capture")
        checkpoint = _words(checkpoint)
        if not natural(fuel):
            raise Refused("observer fuel must be a natural number")
        archive, fields = _words(frame), _words(fields)
        facts = tuple(_words(fact) for fact in facts)
        if any(len(fact) != 3 for fact in facts):
            raise Refused("observer facts require a root, key and value")
        request = [1, fuel, len(checkpoint), len(fields), len(facts), *checkpoint, *fields]
        request.extend(word for fact in facts for word in fact)
        response = _words(run_words([*request, *archive]))
        capture, result = _outputs(response)
        # The worker checks the capture before inspecting the destination.
        if response[:2] in ((0, 6), (0, 7), (0, 8)):
            capture = checkpoint
        net.publish(f"{self.name}.report", response)
        net.publish(f"{self.name}.capture", capture)
        net.publish(f"{self.name}.result", result)
        return response


def _words(value):
    if not isinstance(value, (tuple, list)):
        raise Refused("observer expects a natural-word sequence")
    return payload("words", value)


def _outputs(words):
    if words[:1] == (0,):
        if (words in ((0, 2), (0, 6), (0, 8)) or
                len(words) >= 3 and words[1] == 7 and len(words) == 3 + 3 * words[2]):
            return None, None
        raise Refused("invalid observer admission report")
    if len(words) < 6 or words[0] != 1:
        raise Refused("invalid observer response header")
    _, ns, nc, nx, nf, nh = words[:6]
    start = 6 + ns
    status = words[6:start]
    if status not in ((0,), (1,), (3,), (5,)) and not (len(status) == 4 and status[0] == 4):
        raise Refused("invalid observer status")
    capture = words[start:start + nc]
    cursor = start + nc + nx + 3 * nf
    if len(capture) < 6 or capture[0] != 1 or not nh or nh > len(words) - cursor:
        raise Refused("truncated observer state")
    widths = {1: 1, 3: 1, 4: 3, 5: 2, 6: 4}
    result = None
    for _ in range(nh):
        if cursor >= len(words):
            raise Refused("missing observer screen")
        tag = words[cursor]
        width = widths.get(tag)
        if tag == 2 and cursor + 1 < len(words):
            width = 2 + 3 * words[cursor + 1]
        if width is None or width > len(words) - cursor:
            raise Refused("malformed observer screen")
        result = words[cursor + 1:cursor + 4] if tag == 6 else None
        cursor += width
    if cursor != len(words):
        raise Refused("trailing observer screen words")
    return capture, result if status in ((0,), (1,)) else None
