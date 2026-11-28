"""Pinned witness inventories and durable replies at their issuing vat."""

if __package__:
    from . import json_words
    from .foliation_store import natural
    from .language import decimal_text
else:
    from pathlib import Path
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from runtime import json_words
    from runtime.foliation_store import natural
    from runtime.language import decimal_text


SCHEMA = """
CREATE TABLE IF NOT EXISTS witness_answers (
  caller TEXT NOT NULL, branch TEXT NOT NULL, slot TEXT NOT NULL, reply TEXT NOT NULL,
  PRIMARY KEY(caller,branch,slot)
);
"""


def publish(store, root, candidates):
    """The publisher chooses its search order when sealing the inventory."""
    root = decimal_text(natural(root))
    if not isinstance(candidates, list):
        raise ValueError("witness candidates must be a list of naturals")
    candidates = [natural(n) for n in candidates]
    if len(set(candidates)) != len(candidates):
        raise ValueError("duplicate witness candidate")
    content = {"kind": "witnesses", "candidates": candidates}
    previous = store.one("SELECT content FROM roots WHERE id=?", root)
    if previous is None:
        store.db.execute("INSERT INTO roots VALUES (?,?)", (root, json_words.dumps(content)))
    elif previous != content:
        raise ValueError("immutable root already has different contents")
    return True


def recall(store, caller, branch, slot):
    return store.one("SELECT reply FROM witness_answers WHERE caller=? AND branch=? AND slot=?",
                     decimal_text(natural(caller)), decimal_text(natural(branch)), decimal_text(natural(slot)))


def answer(store, question, *, conversion=False):
    """Search a sealed inventory, produce a proof, and persist the addressed reply.

    The proof computation runs outside SQLite's writer transaction. A fresh
    lookup at commit arbitrates concurrent callers reusing the same slot.
    """
    from candle.common import prove, validate_claim

    fields = {"caller", "branch", "slot", "world", "root", "claim"}
    if not isinstance(question, dict) or set(question) not in (fields, fields | {"candidate"}):
        raise ValueError("malformed witness question")
    for key in question.keys() - {"claim"}:
        natural(question[key])
    if question["world"] != store.world or question["caller"] == store.world:
        raise ValueError("witness question must be addressed to another vat")
    claim = question["claim"]
    if not isinstance(claim, dict) or set(claim) != {"scope", "cases"}:
        raise ValueError("malformed witness claim")
    scope, cases = claim["scope"], claim["cases"]
    validate_claim(scope, cases)
    intent = (question["caller"], question["branch"], question["slot"])
    intent_key = json_words.dumps(intent)

    def prior():
        if store.one("SELECT statement FROM answers WHERE intent=?", intent_key) is not None:
            raise ValueError("witness intent already names an ordinary question")
        reply = recall(store, *intent)
        if reply is not None and reply["question"] != question:
            raise ValueError("witness intent already names a different question")
        return reply

    with store.transaction(read=True):
        cached = prior()
        if cached is not None:
            return cached
        inventory = store.one("SELECT content FROM roots WHERE id=?", decimal_text(question["root"]))
        if inventory is None or (inventory["kind"] != "witnesses" and
                                 not (conversion and inventory["kind"] == "conversion-proofs")):
            raise ValueError("unknown pinned witness inventory")

    if inventory["kind"] == "conversion-proofs":
        if __package__:
            from .conversion_evidence import derive
        else:
            from runtime.conversion_evidence import derive
        witness, proof = derive(inventory, question)
    else:
        candidates = inventory["candidates"]
        if "candidate" in question:
            # A residual ticket asks for evidence about the already bound value.
            # Changing the witness here would invalidate all the carried proof steps.
            w = question["candidate"]
            candidates = [w] if w in candidates else []
        witness = next((w for w in candidates
                        if cases and all(w in allowed for _, allowed in cases)), None)
        proof = None if witness is None else prove(scope, cases, witness)
    reply = {"question": question, "witness": witness, "proof": proof}
    with store.transaction():
        cached = prior()
        if cached is not None:
            return cached
        store.db.execute("INSERT INTO witness_answers VALUES (?,?,?,?)",
                         (*map(decimal_text, intent), json_words.dumps(reply)))
    return reply
