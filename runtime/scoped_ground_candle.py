"""Project fixed-witness memberships from eligible scoped ground receipts.

Candle derives membership in each exact ordered case and its conditional
acceptance at the new scope. The caller selects origins by run, custody
and provider, and rechecks authority before depositing the ground.
"""
from candle import common, transport
from calculus.notation import fields, nat, sequence
from .capsule_store import packed


def _ground(claim):
    fields(claim, ["scope", "cases"])
    scope, cases = claim["scope"], claim["cases"]
    common.validate_claim(scope, cases)
    if len(scope) != 18 or scope[:2] != [54, 1] or not cases:
        raise ValueError("expected a complete scoped ground claim")
    return scope[7:10]


def plan(target, sources):
    """Choose the first eligible supplier per case, keeping supplier order."""
    claim = target["claim"]
    scope = claim["scope"]
    witness = nat(target["candidate"])
    fact = _ground(claim)
    if (witness != fact[2] or [nat(target["world"]), nat(target["root"])] != scope[5:7]
            or [nat(target["caller"]), nat(target["branch"])] != scope[2:4]):
        raise ValueError("ground question disagrees with its bound address or witness")

    wanted = {(label, tuple(options)) for label, options in claim["cases"]}
    covered = set()
    selected = []
    for source in sequence(sources, "scoped ground origins"):
        original = source["claim"]
        if _ground(original) != fact or original["scope"][5:7] != scope[5:7]:
            raise ValueError("ground proof origin has a different triple or provider")
        rows = {(label, tuple(options)) for label, options in original["cases"]}
        newly_covered = (wanted - covered) & rows
        if newly_covered:
            covered.update(newly_covered)
            selected.append(source)

    reuse, delta = [], []
    for row in claim["cases"]:
        label, options = row
        if (label, tuple(options)) in covered:
            reuse.append(label)
        else:
            delta.append(row)
    return selected, reuse, delta


def delta_scope(target, selected):
    """Bind the residual request to the complete edition and chosen sequents."""
    from .scoped_ground import _digest_words

    claim = target["claim"]
    _ground(claim)
    events = [source["proof"]["event_sha256"] for source in selected]
    suffix = _digest_words([claim["cases"], events])
    return [54, 2, *claim["scope"][2:], *suffix]


def compose(target, sources, delta_reply=None):
    """Replay the selected Candle graphs and construct the full target proof."""
    selected, _, delta = plan(target, sources)
    claim, witness = target["claim"], target["candidate"]
    premises = [dict(claim=s["claim"], proof=s["proof"]) for s in selected]

    if delta:
        if delta_reply is None:
            raise ValueError("missing addressed scoped ground residual")
        fields(delta_reply, ["question", "witness", "proof"])
        question = delta_reply["question"]
        fields(question, ["caller", "branch", "slot", "world", "root", "candidate", "claim"])
        slot = nat(question["slot"])
        expected_claim = dict(scope=delta_scope(target, selected), cases=delta)
        expected = dict(target, slot=target.get("slot", slot), claim=expected_claim)
        if packed(expected) != packed(question) or nat(delta_reply["witness"]) != witness:
            raise ValueError("residual proof has a different scoped question or witness")
        premises.append(dict(claim=expected_claim, proof=delta_reply["proof"]))
    elif delta_reply is not None:
        raise ValueError("unrequested scoped ground residual")

    return transport.compose(claim, witness, premises)
