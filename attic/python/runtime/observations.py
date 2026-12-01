"""Pinned readings of the chronological cuts in a settled vat image."""

import json
import os
from pathlib import Path

if __package__:
    from .vat import Kernel, ROOT, SEPARATOR, SLOTS, Vat
else:
    from vat import Kernel, ROOT, SEPARATOR, SLOTS, Vat


TRACE_ADDRESS = 0


def trace_index(snapshot, kernel_path=None):
    """Return [method, cut, address] facts for one kernel-validated settlement.

    Cut zero observes the departure. Cut k observes the address immediately
    after event k. A pending image has no selected trail to index.
    """
    executable = kernel_path or os.environ.get("VAT_KERNEL") or ROOT / "cake/vat-worker"
    vat = Vat(Kernel(Path(executable).resolve()))
    vat.turn({"op": "install", "image": snapshot})
    image = vat.image
    if image.settled is None:
        raise ValueError("an address trace needs a settled image")
    # Install validated both the entire receipt and the claimed result. Its
    # prefix is the event history and its suffix is the newest-first trail.
    receipt = image.settled.receipt
    trail = receipt[receipt.index(SEPARATOR) + 1:]
    addresses = [SLOTS.index(image.slot), *reversed(trail)]
    return [[TRACE_ADDRESS, cut, address] for cut, address in enumerate(addresses)]


def _encode_slice(entries):
    return json.dumps({"version": 1, "entries": entries}, sort_keys=True, separators=(",", ":"))


def trace_slice(entries, cuts):
    """Export exactly the selected cuts from an already admitted trace root."""
    if not isinstance(cuts, list) or any(type(cut) is not int or cut < 0 for cut in cuts):
        raise ValueError("cuts must be a list of natural numbers")
    selected = sorted(set(cuts))
    # A sealed trace enumerates every cut from zero in chronological order.
    if selected and selected[-1] >= len(entries):
        raise ValueError("selected cut outside the source trace")
    return _encode_slice([entries[cut] for cut in selected])


def read_slice(body):
    """Read the complete portable body. Trust in its origin belongs to its sender."""
    if not isinstance(body, str):
        raise ValueError("expected a serialized trace slice")
    capsule = json.loads(body)
    if not isinstance(capsule, dict):
        raise ValueError("expected a trace slice object")
    entries = capsule.get("entries")
    if not isinstance(entries, list):
        raise ValueError("expected trace slice entries")
    previous = -1
    for entry in entries:
        if (not isinstance(entry, list) or len(entry) != 3
                or any(type(n) is not int for n in entry)):
            raise ValueError("expected a trace address entry")
        method, cut, address = entry
        if method != TRACE_ADDRESS or cut <= previous or address not in (0, 1, 2):
            raise ValueError("invalid trace slice entry")
        previous = cut
    if body != _encode_slice(entries):
        raise ValueError("expected canonical version 1 trace slice")
    return entries
