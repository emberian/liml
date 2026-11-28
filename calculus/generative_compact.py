"""Compact a checked living cursor to its ordered addresses, or reconstruct every stop."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

from calculus import generative_cursor, generative_frame, generative_source
from calculus.notation import fields, sequence
from runtime import json_words


FORMAT = "liml-key-addresses-v1"


def expand_requests(source, proposals, **options):
    """Check one authored source and compute its entire trace, auditing optional residual words."""
    rows = []
    for row in sequence(proposals, "key contraction proposals"):
        fields(row, ["occurrence"], ["intermediate"])
        site = generative_source._terms(row["occurrence"], "nat", "occurrence")
        claimed = "nothing"
        if "intermediate" in row:
            words = generative_source._terms(row["intermediate"], "nat", "claimed intermediate words")
            claimed = f"(just {words})"
        rows.append(f"(C.at {site} {claimed})")

    with TemporaryDirectory(prefix="liml-compact-") as directory:
        folder = Path(directory)
        (folder / "IncomingFrame.agda").write_text(generative_source._source(source), encoding="utf-8")
        module = folder / "ExpandedFrame.agda"
        module.write_text(f"""{{-# OPTIONS --cubical --safe --guardedness #-}}
module ExpandedFrame where
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Maybe.Base using (just; nothing)
open import Cubical.Data.Nat.Base using (ℕ)
import IncomingFrame as Source
import GenerativeCompactHistory as C

-- The original captured world is independently opened before its key is replayed.
ready : List ℕ → List ℕ
ready [] = []
ready (_ ∷ _) = C.expand-words Source.incoming {generative_source._list(rows)}

words = ready Source.words
""", encoding="utf-8")
        wire = generative_frame.compute_words(module, "words", **options)
    if not wire:
        raise ValueError("Agda rejected the source, a contraction address, or a claimed intermediate")
    if wire[0] != 1:
        raise ValueError("unexpected compact history response")
    stops = []
    offset = 1
    for row in proposals:
        if offset >= len(wire):
            raise ValueError("missing reconstructed stop")
        width = wire[offset]
        offset += 1
        end = offset + width
        if not width or end > len(wire):
            raise ValueError("invalid reconstructed stop length")
        stops.append({"occurrence": row["occurrence"], "intermediate": wire[offset:end]})
        offset = end
    if offset != len(wire):
        raise ValueError("unexpected words after reconstructed history")
    return stops


def pack(source, steps, **options):
    # Auditing all supplied residuals prevents a stale or edited cursor from
    # becoming admissible merely because compacting it would erase the edit.
    if not steps:
        raise ValueError("a parked cursor requires at least one contraction")
    checked = expand_requests(source, steps, **options)
    return {"format": FORMAT, "source": source, "occurrences": [row["occurrence"] for row in checked]}


def unpack(compact, **options):
    fields(compact, ["format", "source", "occurrences"])
    if compact["format"] != FORMAT:
        raise ValueError("unknown compact cursor format")
    sites = sequence(compact["occurrences"], "ordered contraction addresses")
    if not sites:
        raise ValueError("a parked cursor requires at least one contraction")
    proposals = [{"occurrence": site} for site in sites]
    stops = expand_requests(compact["source"], proposals, **options)
    return {"format": generative_cursor.TRACE, "source": compact["source"], "steps": stops}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=("pack", "unpack"))
    parser.add_argument("input", type=Path)
    parser.add_argument("-o", "--output", type=Path)
    parser.add_argument("--agda")
    parser.add_argument("--cubical-dir", type=Path)
    args = parser.parse_args(argv)
    options = {"agda": args.agda, "cubical_dir": args.cubical_dir}
    try:
        if args.operation == "pack":
            source, steps = generative_cursor.parked(args.input)
            result = pack(source, steps, **options)
        else:
            compact = json_words.loads(args.input.read_text(encoding="utf-8"))
            result = unpack(compact, **options)
        generative_frame.write_text(json_words.dumps(result, indent=2) + "\n", args.output)
    except (OSError, RuntimeError, ValueError) as exc:
        parser.exit(2, f"{parser.prog}: {exc}\n")


if __name__ == "__main__":
    main()
