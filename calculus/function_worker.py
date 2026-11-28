"""Apply two canonical package word lists through the standalone CakeML executable."""
import os
from pathlib import Path
import platform
import sys

from cake.replay import TARGETS
from calculus.function_codec import read_package
from calculus.notation import nat
from calculus.script import _batch
from runtime.language import NativeKernel


def native_available():
    """A configured executable or a platform with shipped code can run the service."""
    return bool(os.environ.get("FUNCTION_WORKER")) or (
        sys.platform in ("darwin", "linux") and platform.machine().lower() in TARGETS)


def apply_native(function_words, argument_words, fuel):
    default = Path(__file__).resolve().parents[1] / "cake" / "function-worker"
    executable = os.environ.get("FUNCTION_WORKER") or default
    request = [nat(fuel), *_batch([function_words, argument_words])]
    reply = NativeKernel(executable).packet(request, allow_empty=True)
    if not reply:
        return None
    if reply[0] != 1:
        raise RuntimeError(f"unexpected function-worker reply {reply!r}")
    try:
        return read_package(reply[1:])
    except ValueError as exc:
        raise RuntimeError("function-worker returned malformed package words") from exc
