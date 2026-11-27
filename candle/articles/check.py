"""Regenerate the article, replay it, and test a substituted conclusion."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def run(argv, cwd, env, *, expect_error=None):
    result = subprocess.run(
        argv, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if expect_error is None:
        if result.returncode != 0:
            raise SystemExit(result.stdout or f"failed: {argv}")
    elif result.returncode == 0 or expect_error not in result.stdout:
        raise SystemExit(f"expected failure containing {expect_error!r}\n{result.stdout}")
    return result.stdout


def check_lean(breadstuffs, work, env):
    importer = breadstuffs / "docs/opentheory-importer-poc"
    source = work / "OTPoC.lean"
    shutil.copyfile(importer / source.name, source)
    toolchain = (breadstuffs / "metatheory/lean-toolchain").read_text().strip()
    lean = ["elan", "run", toolchain, "lean"]
    env = dict(env, OT_ARTICLE_DIR=str(importer), LEAN_PATH=str(work))
    env.pop("OT_PAIR_CLOSED", None)
    good = work / "reindex.art"
    log = run([*lean, "-o", "OTPoC.olean", source.name], work, dict(env, OT_ARTICLE=str(good)))
    marker = f"=== importing article: file:{good} ==="
    if marker not in log:
        raise SystemExit(f"Breadstuffs did not read {good}\n{log}")
    exports = re.findall(r"imported \(kernel-checked,[^\n]*?\): (OTImport\.imported\w*) :",
                         log.split(marker)[1])
    if len(exports) != 1:
        raise SystemExit(f"expected exactly one new checked theorem\n{log}")
    # Pin the target proposition independently of the article and the importer.
    signature = """∀ (A B C : Type),
        (fun (P : A → Prop) (r : B → A) (s : C → B) (x : C) =>
          (fun y => P (r y)) (s x)) = fun P r s x => P (r (s x))"""
    (work / "Check.lean").write_text(
        f"import OTPoC\nexample : {signature} := {exports[0]}\n#print axioms {exports[0]}\n"
    )
    print(run([*lean, "Check.lean"], work, env).strip())
    bad = work / "forged.art"
    negative = run([*lean, source.name], work, dict(env, OT_ARTICLE=str(bad)),
                   expect_error="(kernel) application type mismatch")
    rejected_claim = negative.partition(f"=== importing article: file:{bad} ===")[2]
    if "(kernel) application type mismatch" not in rejected_claim or " = forged" not in rejected_claim:
        raise SystemExit(f"Lean did not reject the substituted right-hand side\n{negative}")
    print("Lean checked the target proposition and rejected the forged conclusion.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--breadstuffs", type=Path, help="also replay in the Breadstuffs Lean importer")
    args = parser.parse_args()
    env = os.environ.copy()
    hol = str(Path(env["HOLDIR"]).resolve() / "bin/hol") if "HOLDIR" in env else "hol"
    with tempfile.TemporaryDirectory(prefix="reindex-") as scratch:
        work = Path(scratch).resolve()
        run([hol, "run", "-q", str(HERE / "export.sml")], work, env)
        article = work / "reindex.art"
        if article.read_bytes() != (HERE / "reindex.art").read_bytes():
            raise SystemExit("generated article differs from the committed fixture")
        replay = [hol, "run", "-q", str(HERE / "replay.sml")]
        log = run(replay, work, dict(env, REINDEX_ARTICLE=str(article)))
        print(log.strip())
        run(replay, work, dict(env, REINDEX_ARTICLE=str(work / "forged.art")),
            expect_error="desired conclusion not alpha-equivalent")
        print("HOL4 rejected the forged conclusion.")
        if args.breadstuffs:
            check_lean(args.breadstuffs.resolve(), work, env)


if __name__ == "__main__":
    main()
