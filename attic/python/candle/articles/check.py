"""Regenerate the articles, verify both sequents and replay an archived fiber repair."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ARTICLES = {"reindex": "forged", "residual": "residual-old-only"}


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


def fixture():
    data = json.loads((HERE.parent / "repair-example.json").read_text())
    fields = (("targetRows", "targets", 5), ("statementRows", "statements", 8),
              ("missingRows", "missing", 5))
    rows = {}
    for name, key, arity in fields:
        raw = data[key]
        if not isinstance(raw, list) or any(
            not isinstance(row, list) or len(row) != arity or
            any(type(n) is not int or n < 0 for n in row) for row in raw
        ):
            raise ValueError(f"expected {arity}-word natural rows at {key}")
        rows[name] = raw
    if len(rows["targetRows"]) != 2:
        raise ValueError("the archive has one carried and one fresh target")
    return rows


def check_hol(hol, work, env, rows):
    run([hol, "run", "-q", str(HERE / "export.sml")], work, env)
    replay = (HERE / "replay.sml").read_text()
    # Both HOL quoting and Lean list notation accept only natural words here.
    declarations = "".join(
        f"val {name} = ``{str(raw).replace(',', ';')}:num list list``;\n"
        for name, raw in rows.items()
    )
    archive = work / "Archived.sml"
    archive.write_text(replay + declarations + (HERE / "Archive.sml").read_text())
    for name, wrong in ARTICLES.items():
        good = work / f"{name}.art"
        if good.read_bytes() != (HERE / good.name).read_bytes():
            raise SystemExit(f"generated {good.name} differs from the committed article")
        cmd = [hol, "run", "-q", str(archive if name == "residual" else HERE / "replay.sml")]
        print(run(cmd, work, dict(env, REINDEX_ARTICLE=str(good), ARTICLE_CLAIM=name)).strip())
        run(cmd, work, dict(env, REINDEX_ARTICLE=str(work / f"{wrong}.art"), ARTICLE_CLAIM=name),
            expect_error="desired conclusion not alpha-equivalent")
    print("HOL4 rejected both forged conclusions.")


def check_lean(breadstuffs, work, env, rows):
    importer = breadstuffs / "docs/opentheory-importer-poc"
    source = work / "OTPoC.lean"
    shutil.copyfile(importer / source.name, source)
    toolchain = (breadstuffs / "metatheory/lean-toolchain").read_text().strip()
    lean = ["elan", "run", toolchain, "lean"]
    env = dict(env, OT_ARTICLE_DIR=str(importer), LEAN_PATH=str(work))
    for key in ("OT_ARTICLE", "OT_PAIR_CLOSED"):
        env.pop(key, None)
    run([*lean, "-o", "OTPoC.olean", source.name], work, env)
    imports = "import OTPoC\nopen Lean Elab Command\n"

    def replay(name):
        return f'run_cmd OTImport.importArticle "file:{name}.art" (← IO.FS.readFile "{name}.art")\n'

    (work / "Replay.lean").write_text(imports + "".join(replay(name) for name in ARTICLES))
    log = run([*lean, "-o", "Replay.olean", "Replay.lean"], work, env)
    exports = {}
    for name, wrong in ARTICLES.items():
        marker = f"=== importing article: file:{name}.art ==="
        part = log.partition(marker)[2].partition("=== importing article:")[0]
        found = re.findall(r"imported \(kernel-checked,[^\n]*?\): (OTImport\.imported\w*) :", part)
        if len(found) != 1:
            raise SystemExit(f"expected one checked theorem from {name}\n{log}")
        exports[name] = found[0]
        (work / "Wrong.lean").write_text(imports + replay(wrong))
        negative = run([*lean, "Wrong.lean"], work, env,
                       expect_error="(kernel) application type mismatch")
        claim = " = forged" if name == "reindex" else "(u = v) = (old u = old v)"
        if claim not in negative.partition(f"=== importing article: file:{wrong}.art ===")[2]:
            raise SystemExit(f"Lean did not reject the substituted conclusion\n{negative}")

    # Author the expected types separately from both proof serialization and import.
    signature = """∀ (A B C : Type),
      (fun (P : A → Prop) (r : B → A) (s : C → B) (x : C) =>
        (fun y => P (r y)) (s x)) = fun P r s x => P (r (s x))"""
    (work / "ArticleInputs.lean").write_text(
        f"import Replay\nexample : {signature} := {exports['reindex']}\n"
        f"abbrev receivedResidual := {exports['residual']}\n"
        + "".join(f"def {name} : List (List Nat) := {raw}\n" for name, raw in rows.items())
        + "".join(f"#print axioms {name}\n" for name in exports.values())
    )
    print(run([*lean, "-o", "ArticleInputs.olean", "ArticleInputs.lean"], work, env).strip())
    shutil.copyfile(HERE / "Residual.lean", work / "Residual.lean")
    print(run([*lean, "Residual.lean"], work, env).strip())
    print("Lean checked both target propositions, the archived repair, and both negative controls.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--breadstuffs", type=Path, help="also replay in the Breadstuffs Lean importer")
    args = parser.parse_args()
    env = os.environ.copy()
    hol = str(Path(env["HOLDIR"]).resolve() / "bin/hol") if "HOLDIR" in env else "hol"
    rows = fixture()
    with tempfile.TemporaryDirectory(prefix="liml-articles-") as scratch:
        work = Path(scratch).resolve()
        check_hol(hol, work, env, rows)
        if args.breadstuffs:
            check_lean(args.breadstuffs.resolve(), work, env, rows)


if __name__ == "__main__":
    main()
