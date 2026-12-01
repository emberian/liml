"""Receiving grant decisions, including a source-authored stateful policy."""
from . import json_words
from .operation_program import OperationProgram, OperationReturn
from .vat import Refused

ACTIONS = ("declare", "install", "export", "call", "return", "evidence", "strengthen")
FIELDS = ("action", "binding_epoch", "has_binding", "issuer_branch", "issuer_vat", "operation",
          "receiver_branch", "receiver_vat", "sender_branch", "sender_vat", "state")
INPUTS = dict.fromkeys(FIELDS, "Nat")


def _word(n):
    return type(n) is int and n >= 0


def _vector(v, length=None):
    return isinstance(v, list) and (length is None or len(v) == length) and all(_word(n) for n in v)


def typed_address(words):
    """Inject an entire nonnegative word list into Nat, retaining the export's ABI."""
    data = bytearray([1])
    for n in words:
        while n >= 128:
            data.append(128 | (n & 127))
            n >>= 7
        data.append(n)
    return int.from_bytes(data, "big")


def grant(action, sender, receiver, op, binding):
    return [action, [sender.vat, sender.branch], [receiver.vat, receiver.branch],
            list(op.words()), list(binding.words()) if binding is not None else None]


def _reads_evidence(node):
    if isinstance(node, list):
        return any(_reads_evidence(v) for v in node)
    if isinstance(node, dict):
        return ("field" in node or "evidence" in node or any(_reads_evidence(v) for v in node.values()))
    return False


class Policy:
    def __init__(self, spec):
        if not isinstance(spec, dict):
            raise Refused("expected a scoped receiving policy")
        fields = spec.keys() - {"grounds", "proof_rules"}
        if "proof_rules" in spec:
            from .scoped_ground import validate_rules
            validate_rules(spec["proof_rules"])
        self.spec = spec
        self.program = None
        self.moves = []
        facts = spec.get("grounds", [])
        if not isinstance(facts, list) or not all(_vector(row, 3) for row in facts):
            raise Refused("scoped policy grounds must be triples of natural numbers")
        self.grounds = {tuple(row) for row in facts}
        if fields == {"default", "exceptions"}:
            if type(spec["default"]) is not bool or not isinstance(spec["exceptions"], list):
                raise Refused("invalid receiving policy")
            self.keys = set()
            for g in spec["exceptions"]:
                if (not isinstance(g, list) or len(g) != 5 or not isinstance(g[0], str)
                        or not _vector(g[1], 2) or not _vector(g[2], 2) or not _vector(g[3]) or not g[3]
                        or (g[4] is not None and (not _vector(g[4]) or not g[4]))):
                    raise Refused("invalid scoped grant exception")
                self.keys.add(json_words.dumps(g))
        elif fields == {"program", "state"}:
            if not _word(spec["state"]):
                raise Refused("a scoped policy requires a natural initial state")
            self.state = spec["state"]
            self.program = OperationProgram.from_source(spec["program"])
            if (self.program.input_types != INPUTS or self.program.operation_types
                    or self.program.result_type != ("Pair", "Bool", "Nat") or _reads_evidence(spec["program"]["body"])):
                raise Refused("a local policy must decide from its grant fields and incoming state")
        else:
            raise Refused("unknown receiving policy form")

    def allow(self, kernel, entry, action, sender, receiver, op, binding):
        if self.program is None:
            return self.spec["default"] != (json_words.dumps(entry) in self.keys)
        if action not in ACTIONS:
            raise Refused("unknown action for the receiving grant program")
        before = self.state
        values = dict(action=ACTIONS.index(action), binding_epoch=binding.epoch if binding else 0,
                      has_binding=int(binding is not None), issuer_branch=op.issuer.branch, issuer_vat=op.issuer.vat,
                      operation=typed_address(entry[3]), receiver_branch=receiver.branch, receiver_vat=receiver.vat,
                      sender_branch=sender.branch, sender_vat=sender.vat, state=before)
        returned = self.program.run(kernel, values)
        if not isinstance(returned, OperationReturn):
            raise Refused("unresolved request in local grant policy")
        allowed, after = returned.value
        if allowed:
            self.state = after
            self.moves.append({"grant": entry, "inputs": [values[k] for k in FIELDS], "after": after})
        return allowed

    def settlement(self):
        if self.program is None:
            return self.spec, None
        receipt = {"initial": self.spec["state"], "moves": self.moves, "final": self.state}
        return dict(self.spec, state=self.state), receipt
