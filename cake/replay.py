"""Link the shipped CakeML worker, or regenerate its machine code with CAKE_DIR."""

import argparse
import gzip
import hashlib
import os
from pathlib import Path
import platform
import shlex
import shutil
import subprocess
import sys
import tempfile

CAKE = Path(__file__).resolve().parent
GENERATED = CAKE / "generated"
TARGETS = {"arm64": "arm8", "aarch64": "arm8", "x86_64": "x64", "amd64": "x64"}


# Exported AST, assembly stem, stdio driver and optional driver entry alias.
PROGRAMS = {
    "vat-worker": ("kernel.sexp", "worker", "harness.cml", None),
    "function-worker": ("function.sexp", "function", "harness.cml", "val vat_wire = fct_service;"),
    "interactionResidentWorker": ("interactionResident.sexp", "interactionResident",
                                  "interactionNetHarness.cml", "val inet_wire = rrx_wire;"),
    "observationPlanWorker": ("observationPlan.sexp", "observationPlan",
                              "interactionNetHarness.cml", "val inet_wire = opp_wire;"),
    "generativeFrameWorker": ("generativeFrame.sexp", "generativeFrame",
                              "interactionNetHarness.cml", "val inet_wire = gpg_service;"),
    "chartSafetyWorker": ("chartSafety.sexp", "chartSafety", "interactionNetHarness.cml", "val inet_wire = csw_wire;"),
    "clockPartitionWorker": ("clockPartition.sexp", "clockPartition",
                             "interactionNetHarness.cml", "val inet_wire = pcp_wire;"),
    "clockMergeWorker": ("clockMerge.sexp", "clockMerge",
                         "interactionNetHarness.cml", "val inet_wire = pcm_wire;"),
    "clockProofTransformerWorker": ("clockProofTransformer.sexp", "clockProofTransformer",
                                    "interactionNetHarness.cml", "val inet_wire = cpe_execute;"),
    "sectionViewWorker": ("sectionView.sexp", "sectionView",
                          "interactionNetHarness.cml", "val inet_wire = saq_service;"),
    "circleTransportWorker": ("circleTransport.sexp", "circleTransport",
                              "interactionNetHarness.cml", "val inet_wire = ct_wire;"),
    # The state worker is a vat (deep/hol/wstate): a whole program compiled inside the logic.
    # Its assembly comes from the proof build in deep/hol/wstatec, not from compile-native.sh,
    # so there is no exported AST or driver, and it links with its own four-call FFI.
    "liveStateWorker": (None, "wsvat", None, None),
    "liveStateLaxWorker": (None, "wsvatLax", None, None),
}
VAT_FFI = CAKE.parent / "deep" / "wstate" / "ws_ffi.c"


def compile_archives(check, program="vat-worker"):
    kernel, prefix, driver_name, entry = PROGRAMS[program]
    if kernel is None:
        raise SystemExit(f"{prefix}-*.S.gz is the output of CakeML's in-logic compiler. "
                         "Rebuild it with the Holmakefile in deep/hol/wstatec.")
    toolchain = os.environ.get("CAKE_DIR")
    if not toolchain:
        raise SystemExit("Set CAKE_DIR to the bootstrapped CakeML v3400 directory")
    ffi = Path(toolchain) / "basis_ffi.c"
    if ffi.read_bytes() != (GENERATED / "basis_ffi.c").read_bytes():
        raise SystemExit("CAKE_DIR has a different FFI implementation")
    with tempfile.TemporaryDirectory(dir=GENERATED) as temp:
        temp = Path(temp)
        driver = CAKE / driver_name
        if entry is not None:
            original = driver.read_text()
            driver = temp / "stdio.cml"
            driver.write_text(entry + "\n" + original)
        for target in ("arm8", "x64"):
            assembly = temp / f"{prefix}-{target}.S"
            subprocess.run([CAKE / "compile-native.sh", "--assembly", target,
                            CAKE / kernel, driver, assembly],
                           check=True)
            archive = GENERATED / (assembly.name + ".gz")
            if check:
                if gzip.decompress(archive.read_bytes()) != assembly.read_bytes():
                    raise SystemExit(f"{archive.name} differs from compiler output")
            else:
                with (temp / archive.name).open("wb") as packed:
                    with gzip.GzipFile(filename="", mode="wb", fileobj=packed, mtime=0) as out:
                        out.write(assembly.read_bytes())
        if not check:
            for packed in temp.glob("*.gz"):
                os.replace(packed, GENERATED / packed.name)


def native_worker(program="vat-worker"):
    _, prefix, _, _ = PROGRAMS[program]
    target = TARGETS.get(platform.machine().lower())
    if target is None or sys.platform not in ("darwin", "linux"):
        raise SystemExit("Bundled worker targets Linux and macOS on arm64 or x86_64")
    cc = shlex.split(os.environ.get("CC", "cc"))
    archive = GENERATED / f"{prefix}-{target}.S.gz"
    if not archive.is_file():
        if PROGRAMS[program][0] is None:
            raise SystemExit(f"Missing {archive.name}. Restore the shipped archive, "
                             "or rebuild it in deep/hol/wstatec.")
        raise SystemExit(f"Missing {archive.name}. Restore the shipped archive, or set CAKE_DIR "
                         f"to CakeML v3400 and run cake/{program} --regenerate.")
    vat = PROGRAMS[program][0] is None
    ffi = VAT_FFI if vat else GENERATED / "basis_ffi.c"
    # Select the cache by input bytes, including the compiler command and linker
    # arguments, so switching checkouts or compilers cannot reuse a stale worker.
    # The upstream FFI needs the timeval declaration explicitly on musl.
    c_flags = ["-O2"] if vat else ["-O2", "-include", "sys/time.h"]
    link_flags = [] if vat else ["-lm"]
    if sys.platform == "linux":
        link_flags += ["-Wl,-z,noexecstack"]
    inputs = (sys.platform.encode(), target.encode(), os.fsencode(repr((cc, c_flags, link_flags))),
              archive.read_bytes(), ffi.read_bytes())
    tag = hashlib.sha256(b"\0".join(inputs)).hexdigest()[:20]
    cache = CAKE.parent / "build" / "native"
    binary = cache / f"{program}-{tag}"
    if not binary.is_file():
        if not cc or shutil.which(cc[0]) is None:
            raise SystemExit(f"Linking {program} requires a C compiler. Set CC to its command.")
        cache.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=cache) as temp:
            temp = Path(temp)
            assembly = temp / "worker.S"
            with gzip.open(archive, "rb") as src, assembly.open("wb") as out:
                shutil.copyfileobj(src, out)
            obj = temp / "ffi.o"
            subprocess.run([*cc, *c_flags, "-c", ffi, "-o", obj], check=True)
            subprocess.run([*cc, assembly, obj, *link_flags, "-o", temp / "worker"], check=True)
            os.replace(temp / "worker", binary)
    if os.environ.get("LIML_WORKER_SHIM"):
        # scripts/accept_mutation.py interposes on every native call this way.
        shim = cache / f"{program}-{tag}.shim"
        if not shim.is_file():
            staged = cache / f"{program}-{tag}.shim.{os.getpid()}"
            staged.write_text(f"#!/bin/sh\nexec {shlex.quote(sys.executable)} "
                              f"{shlex.quote(str(CAKE.parent / 'scripts' / 'worker_shim.py'))} "
                              f"{shlex.quote(program)} {shlex.quote(str(binary))}\n")
            staged.chmod(0o755)
            os.replace(staged, shim)
        return shim
    return binary


def main(program="vat-worker"):
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--build", action="store_true", help="build locally and print the executable path")
    group.add_argument("--regenerate", action="store_true", help="regenerate both architecture archives")
    group.add_argument("--check", action="store_true", help="compare both archives with compiler output")
    args = parser.parse_args()
    if args.check or args.regenerate:
        compile_archives(args.check, program)
    elif args.build:
        print(native_worker(program))
    else:
        binary = native_worker(program)
        os.execv(binary, [str(binary)])


if __name__ == "__main__":
    main()
