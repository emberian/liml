"""Custodial publication of checked generative source and its native image.

Remote validation requires an authenticated issuer and immutable-root custody.
A content hash identifies an assertion; admission without Agda trusts the
issuer's assertion that the recorded source check took place.
"""
from functools import lru_cache
import hashlib
import os
from pathlib import Path
import platform
import re
import shutil
import sys

from cake.replay import TARGETS, native_worker
from calculus import generative_compact, generative_frame, generative_source
from calculus.notation import fields, nat, sequence
from .capsule_store import digest
from .environment_witness import insert
from .language import decimal_text
from .vat import Refused


KIND = "generative-source-publication/1"
ROOT = generative_frame.ROOT
WORKER = "generativeFrameWorker"
AGDA_IMPORT = re.compile(r"^\s*(?:open\s+)?import\s+([\w.]+)", re.MULTILINE)
ANCESTORS = re.compile(r"^Ancestors[ \t]+([^\n]*(?:\n[ \t]+[^\n]*)*)", re.MULTILINE)
PINNED_OUTPUTS = ("cake/generativeFrame.sexp", "cake/interactionNetHarness.cml",
                  "cake/generated/generativeFrame-arm8.S.gz", "cake/generated/generativeFrame-x64.S.gz",
                  "cake/generated/basis_ffi.c", "cake/compile-native.sh", "cake/replay.py")


@lru_cache(maxsize=512)
def _hash_at(path, stamp):
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(block)
    return value.hexdigest()


def _sha(path):
    stat = path.stat()
    return _hash_at(path, (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns))


def _files(paths):
    return digest({p.relative_to(ROOT).as_posix(): _sha(p) for p in paths})


def _local_dependencies(entries, dependencies):
    seen = set()
    pending = list(entries)
    while pending:
        path = pending.pop()
        if path not in seen:
            seen.add(path)
            pending.extend(child for child in dependencies(path.read_text("utf-8"))
                           if child.is_file() and child not in seen)
    return seen


def _decoder_profile():
    directory = ROOT / "cubical"
    def modules(text):
        return [directory / (name.replace(".", "/") + ".agda") for name in AGDA_IMPORT.findall(text)]
    # These are the public Agda entry points of the source/park/reopen adapter.
    names = ("GenerativeNativeImage", "GenerativeNativeClosureImage",
             "GenerativeKeyTrace", "GenerativeNativeClosureTrace")
    paths = _local_dependencies([directory / (name + ".agda") for name in names], modules)
    paths.update(ROOT / name for name in ("calculus/generative_source.py", "calculus/generative_frame.py",
                                         "calculus/notation.py"))
    return _files(paths)


def _native_profile():
    # The shipped executable named generativeFrameWorker is a Python launcher.
    # Run and pin the linked executable selected by the same launcher.
    executable = Path(native_worker(WORKER))
    export = ROOT / "cake/generativeFrameExport.sml"
    names = re.findall(r'load "([\w]+)Theory"', export.read_text("utf-8"))
    if len(names) != 1:
        raise Refused("cannot identify the HOL theory that exports the generative worker")
    def theories(text):
        match = ANCESTORS.search(text)
        return [ROOT / directory / (name + "Script.sml") for name in match.group(1).split()
                for directory in ("hol", "cake")] if match else []
    entry = ROOT / "cake" / (names[0] + "Script.sml")
    sources = _local_dependencies([entry], theories)
    target = TARGETS[platform.machine().lower()]
    result = {"worker": WORKER, "executable_sha256": _sha(executable),
              "system": sys.platform, "target": target, "assembly_sha256": _assembly(target),
              "artifacts_sha256": _files(ROOT / n for n in PINNED_OUTPUTS),
              "theory": names[0], "theorem_sources_sha256": _files(sources | {export})}
    if Path(native_worker(WORKER)) != executable:
        raise Refused("generative worker inputs changed while identifying the local executable")
    return executable, result


def _assembly(target):
    return _sha(ROOT / "cake" / "generated" / f"generativeFrame-{target}.S.gz")


def native_identity():
    """Identify this vat's actual linked program and the shared portable release."""
    return _native_profile()[1]


def _compatible(published, local):
    fields(published, local.keys())
    for name in ("worker", "artifacts_sha256", "theorem_sources_sha256", "theory"):
        if published[name] != local[name]:
            raise Refused("generative publication requires a different native release")
    # Each Linux/macOS and ARM/x64 recipient launches its own trusted link.
    # Only the issuing vat attests the hash of its platform-specific link.
    if (published["system"] not in ("darwin", "linux") or published["target"] not in ("arm8", "x64")
            or published["assembly_sha256"] != _assembly(published["target"])
            or not isinstance(published["executable_sha256"], str)
            or re.fullmatch("[0-9a-f]{64}", published["executable_sha256"]) is None):
        raise Refused("generative issuer recorded an invalid native target or executable identity")


def _agda():
    name = os.environ.get("AGDA") or "agda"
    path = shutil.which(name)
    if not path:
        raise Refused("publishing generative source requires an Agda compiler and cubical-0.9")
    return Path(path).resolve(strict=True)


def _source_manifest(agda):
    return {"decoder_sha256": _decoder_profile(), "agda_command_sha256": _sha(agda), "library": "cubical-0.9"}


def _words(value, label):
    return [nat(i) for i in sequence(value, label)]


def _extend(value):
    path = sequence(value, "clock extension")
    if any(type(bit) is not bool for bit in path):
        raise ValueError("clock steps must be booleans")
    return path


def _steps(document, source, agda):
    if "occurrence" in document and "steps" in document:
        raise ValueError("supply one key occurrence or an ordered trace")
    if "steps" not in document:
        submitted = [{"occurrence": document["occurrence"]}] if "occurrence" in document else []
    else:
        submitted = sequence(document["steps"], "key contractions")
    proposals = []
    for row in submitted:
        fields(row, ["occurrence"], ["intermediate"])
        proposal = {"occurrence": _words(row["occurrence"], "key occurrence")}
        if "intermediate" in row:
            proposal["intermediate"] = _words(row["intermediate"], "claimed intermediate term words")
        proposals.append(proposal)
    # Fully stated histories already go through the stamped _lower verifier.
    # Expand a mixed or address-only proposal once, then subject the resulting
    # full preimage to exactly the same independent admission before sealing.
    if any("intermediate" not in row for row in proposals):
        return generative_compact.expand_requests(source, proposals, agda=str(agda))
    return proposals


def _lower(source, steps, extension, regraft, agda):
    options = {"agda": str(agda)}
    if len(steps) == 1:
        stop = steps[0]
        return generative_source.resume_frame(source, stop["occurrence"], stop["intermediate"],
                                              extension=extension, regraft=regraft, **options)
    if steps or extension or regraft is not None:
        # Even the empty contraction trace checks the historical opening before
        # applying a new substitution into its enlarged or replaced telescope.
        return generative_source.resume_trace_frame(source, steps, extension=extension, regraft=regraft, **options)
    return generative_source.compile_frame(source, **options)


def publish(store, document, *, expected_source_profile=None):
    fields(document, ["source"], ["occurrence", "steps", "extension", "regraft"])
    source = document["source"]
    if not isinstance(source, dict):
        raise ValueError("a generative publication requires authored frame source")
    extension = _extend(document.get("extension", []))
    regraft = document.get("regraft")
    agda = _agda()
    checked_by = _source_manifest(agda)
    if expected_source_profile is not None and checked_by != expected_source_profile:
        raise Refused("generative checkpoint requires its original source checker")
    steps = _steps(document, source, agda)
    image = _lower(source, steps, extension, regraft, agda)
    if _source_manifest(agda) != checked_by:
        raise Refused("generative decoder changed while checking the publication")
    one_stop = steps[0] if len(steps) == 1 else {"occurrence": None, "intermediate": None}
    item = {"kind": KIND, "world": store.world, "source": source, "steps": steps, **one_stop,
            "extension": extension, "clock": source["clock"] + extension, "regraft": regraft,
            "image": image, "manifest": {"source": checked_by, "native": native_identity()}}
    item["root"] = int(digest(item), 16)
    with store.transaction():
        insert(store, item)
    return item


def validate_publication(item):
    """Open an issuer's sealed assertion without installing an Agda compiler."""
    from . import ground_specialization
    if isinstance(item, dict) and item.get("kind") == ground_specialization.SPECIALIZED:
        return ground_specialization.validate_publication(item)
    fields(item, ["kind", "world", "root", "source", "steps", "occurrence", "intermediate",
                  "extension", "clock", "regraft", "image", "manifest"])
    nat(item["world"])
    if item["kind"] != KIND or nat(item["root"]) != int(digest({k: v for k, v in item.items() if k != "root"}), 16):
        raise Refused("generative publication differs from its content address")
    manifest = fields(item["manifest"], ["source", "native"])
    local = fields(manifest["source"], ["decoder_sha256", "agda_command_sha256", "library"])
    if (local["decoder_sha256"] != _decoder_profile() or local["library"] != "cubical-0.9"
            or not isinstance(local["agda_command_sha256"], str)
            or re.fullmatch("[0-9a-f]{64}", local["agda_command_sha256"]) is None):
        raise Refused("generative publication uses a different source profile")
    _compatible(manifest["native"], native_identity())
    source = fields(item["source"], ["spine", "declarations", "frame", "values", "home", "clock"], ["capture"])
    if _extend(item["clock"]) != _extend(source["clock"]) + _extend(item["extension"]):
        raise Refused("generative publication clock differs from its source and extension")
    steps = sequence(item["steps"], "key trace")
    for step in steps:
        fields(step, ["occurrence", "intermediate"])
        _words(step["occurrence"], "key occurrence")
        if not _words(step["intermediate"], "intermediate term words"):
            raise Refused("empty intermediate in generative publication")
    one_stop = steps[0] if len(steps) == 1 else {"occurrence": None, "intermediate": None}
    if any(digest(item[k]) != digest(v) for k, v in one_stop.items()):
        raise Refused("generative one-step cursor differs from its ordered trace")
    if not _words(item["image"], "generative image"):
        raise Refused("empty native image in generative publication")
    return item


def at_root(store, root):
    item = store.one("SELECT content FROM roots WHERE id=?", decimal_text(nat(root)))
    if not isinstance(item, dict) or item.get("world") != store.world or item.get("root") != root:
        raise Refused("expected a sealed local generative source publication")
    return validate_publication(item)


def replay(item, *, extension=(), regraft=None):
    """Author-side replay with an additional clock suffix or replacement substitution."""
    from . import ground_specialization
    validate_publication(item)
    if item["kind"] == ground_specialization.SPECIALIZED:
        return ground_specialization.replay(item, extension, regraft)
    agda = _agda()
    if _sha(agda) != item["manifest"]["source"]["agda_command_sha256"]:
        raise Refused("source replay requires the recorded Agda command")
    suffix = _extend(list(extension))
    target = regraft if regraft is not None else item["regraft"]
    original = _lower(item["source"], item["steps"], item["extension"], item["regraft"], agda)
    if original != item["image"]:
        raise Refused("stored native image differs from the checked source replay")
    if not suffix and target == item["regraft"]:
        return original
    return _lower(item["source"], item["steps"], item["extension"] + suffix, target, agda)


def native(operation, image, facts, reply=0, *, profile=None):
    """Run a custodian's derived image/offer under the published worker profile."""
    if operation not in ("issue", "resume", "deliver", "debts", "quote-roster"):
        raise ValueError("unknown generative service operation")
    executable, backend = _native_profile()
    if profile is not None:
        _compatible(fields(profile, ["source", "native"])["native"], backend)
    rows = []
    for row in facts:
        if not isinstance(row, (list, tuple)) or len(row) != 3:
            raise ValueError("a current grant requires a (port, key, ticket) triple")
        port, key, ticket = map(nat, row)
        if port > 1:
            raise ValueError("a grant port must be 0 or 1")
        rows.append([port, key, ticket])
    if operation == "quote-roster":
        replies = _words(reply, "candidate replies")
    else:
        replies = [nat(reply)] if operation in ("debts", "deliver") else []
    return generative_frame.run_native(operation, _words(image, "saved generative words"), rows, replies, executable)
