"""Regraft a checked prefix of dependent fields onto another issued callback."""
from calculus.coordinates import readout_words
from calculus.notation import fields, nat, sequence
from calculus.reply import field_verdict, new_field_archive
from calculus.requests import profile


def regraft_packet(doc):
    fields(doc, ["op", "archive", "historical_facts", "facts", "target", "transport"])
    old = [nat(x) for x in sequence(doc["archive"], "archive")]
    target = fields(doc["target"], ["issued", "reply", "schema"])
    new = new_field_archive(target["issued"], target["reply"], target["schema"])
    code = readout_words(doc["transport"])
    history = sequence(doc["historical_facts"], "historical_facts")
    current = sequence(doc["facts"], "facts")
    return [36, len(history), len(current), len(code), len(old),
            *profile(history), *profile(current), *code, *old, *new]


def regraft_verdict(doc, reply):
    if reply == [2]:
        return dict(accepted=False, status="malformed")
    if len(reply) == 2 and reply[0] == 41:
        stages = ("historical-flight", "historical-checkpoint", "target-flight",
                  "source-anchor", "target-schema")
        if reply[1] in range(len(stages)):
            return dict(accepted=False, status="invalid-regraft", stage=stages[reply[1]])
    if len(reply) == 3 and reply[0] == 42:
        reasons = ("historical-terminal", "target-terminal", "undefined-transport")
        if reply[2] in range(len(reasons)):
            return dict(accepted=False, status="transport-blocked", index=reply[1], reason=reasons[reply[2]])
    if len(reply) >= 3 and reply[0] == 43 and reply[1] in (0, 1) and len(reply) == 3 + 3 * reply[2]:
        return dict(accepted=False, status="missing-facts", shore=("historical", "target")[reply[1]],
                    missing_facts=[reply[i:i + 3] for i in range(3, len(reply), 3)])
    if len(reply) >= 3 and reply[0] == 40:
        end = 2 + reply[1]
        if end < len(reply) and reply[end] in (8, 9):
            mapped = reply[2:end]
            result = field_verdict(dict(doc["target"], extra=mapped), reply[end:])
            return dict(result, mapped_fields=mapped)
    raise RuntimeError("unexpected field regraft result from the worker")
