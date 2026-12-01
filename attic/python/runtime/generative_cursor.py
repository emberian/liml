"""Custody of a checked key reduction suspended before native issue."""
import re

from calculus import generative_source
from calculus.generative_cursor import checkpoint
from calculus.notation import fields, nat, sequence
from . import generative_publication as publication
from .capsule_store import digest
from .environment_witness import insert
from .language import decimal_text
from .vat import Refused


KIND = "generative-key-checkpoint/1"


def park(store, document):
    """Open the original environment and check the trace through its last residual."""
    fields(document, ["source"], ["occurrence", "steps"])
    source = document["source"]
    if not isinstance(source, dict):
        raise ValueError("a parked key requires authored frame source")
    if "occurrence" in document and "steps" in document:
        raise ValueError("supply one occurrence or an ordered key trace")
    stops = (sequence(document["steps"], "key contractions") if "steps" in document
             else [{"occurrence": document.get("occurrence", [])}])
    if not stops:
        raise ValueError("a parked key needs at least one contraction")

    agda = publication._agda()
    manifest = publication._source_manifest(agda)
    # Reading the last occurrence in Agda replays and checks every preceding
    # claimed term. Its own alleged intermediate must also equal the new result.
    prefix = publication._steps({"steps": stops[:-1]}, source, agda)
    last = fields(stops[-1], ["occurrence"], ["intermediate"])
    occurrence = publication._words(last["occurrence"], "key occurrence")
    words = generative_source.advance_frame(source, prefix, occurrence, agda=str(agda))
    if "intermediate" in last and publication._words(last["intermediate"], "intermediate term") != words:
        raise Refused("the last claimed key residual differs from its checked contraction")
    if publication._source_manifest(agda) != manifest:
        raise Refused("generative decoder changed while checking the checkpoint")
    item = {"kind": KIND, "world": store.world, "source": source,
            "steps": [*prefix, checkpoint(occurrence, words)], "manifest": manifest}
    item["root"] = int(digest(item), 16)
    with store.transaction():
        insert(store, item)
    return item


def validate(item):
    """Validate a sealed issuer assertion during authenticated transfer.

    Local source tools and a native worker are unnecessary at this boundary.
    The producer replays the addressed terms before it can derive an image.
    """
    fields(item, ["kind", "world", "root", "source", "steps", "manifest"])
    nat(item["world"])
    expected = int(digest({k: v for k, v in item.items() if k != "root"}), 16)
    if item["kind"] != KIND or nat(item["root"]) != expected:
        raise Refused("generative checkpoint differs from its content address")
    manifest = fields(item["manifest"], ["decoder_sha256", "agda_command_sha256", "library"])
    if manifest["library"] != "cubical-0.9" or any(
            not isinstance(manifest[k], str) or re.fullmatch("[0-9a-f]{64}", manifest[k]) is None
            for k in ("decoder_sha256", "agda_command_sha256")):
        raise Refused("invalid generative checkpoint source profile")
    steps = sequence(item["steps"], "key trace")
    if not steps:
        raise Refused("generative checkpoint has no intermediate")
    for stop in steps:
        fields(stop, ["occurrence", "intermediate"])
        row = checkpoint(stop["occurrence"], stop["intermediate"])
        if not row["intermediate"]:
            raise Refused("generative checkpoint contains an empty key residual")
    # Traverse the real constructor grammar, including an open capture, without
    # invoking its evaluator. Dependent type checking belongs to the producer.
    generative_source._source(item["source"], checkpoints=steps)
    return item


def at_root(store, root):
    """Require the sealed record registered at this producer's own world/root."""
    item = store.one("SELECT content FROM roots WHERE id=?", decimal_text(nat(root)))
    if (not isinstance(item, dict) or item.get("kind") != KIND or item.get("world") != store.world
            or item.get("root") != root):
        raise Refused("expected a generative checkpoint sealed at this producing vat")
    return validate(item)


def derive(store, root, extension, regraft=None, further=()):
    """Replay the sealed prefix and check a requested continuation at the producer."""
    item = at_root(store, root)
    later = sequence(list(further) if isinstance(further, tuple) else further, "further key contractions")
    document = {"source": item["source"], "steps": [*item["steps"], *later],
                "extension": publication._extend(extension), "regraft": regraft}
    return publication.publish(store, document, expected_source_profile=item["manifest"])
