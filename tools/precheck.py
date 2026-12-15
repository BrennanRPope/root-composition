#!/usr/bin/env python3
"""One command to run before you push: rebuild every generated file, then run what CI runs.

Borrowed from the Equational Theories Project's `run_before_push` script (Brennan, Dec 1, 2026: one of
the six Polymath patterns). The repo has several generated files that must be committed with a change
(the tree map, CLAIMS.md, the cached-values list, the claims map and open tasks, the coverage map, the theorem list and the
assumptions ledger), and forgetting one turns CI red. This runs them all in the right order.

    python3 tools/precheck.py           # regenerate, then the framework checks (no Lean needed)
    python3 tools/precheck.py --lean    # also build the Lean library and refresh the theorem list
    python3 tools/precheck.py --check   # change nothing; fail on anything stale, like CI does

The framework checks need the check libraries first (docs/SETUP.md):
    python3 -m pip install -r tools/requirements-checks.txt

It adds nothing to CI: CI already runs each of these steps on its own. Nothing here is slow apart from
the Lean build, which only runs with --lean.
"""
import os
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PY = sys.executable


def run(label, cmd, cwd=ROOT):
    print(f"\n== {label}\n   $ {' '.join(cmd)}", flush=True)
    r = subprocess.run(cmd, cwd=cwd)
    if r.returncode:
        print(f"!! {label} failed (exit {r.returncode})")
    return r.returncode == 0


def main():
    check = "--check" in sys.argv
    lean = "--lean" in sys.argv
    flag = ["--check"] if check else []
    ok = True
    if lean:
        ok &= run("Lean library build (axioms checked)", ["bash", "lean-library/build.sh"])
        built = os.path.join(ROOT, "lean-library", "build", "theorems.tsv")
        kept = os.path.join(ROOT, "lean-library", "theorems.tsv")
        if ok and os.path.exists(built) and not check:
            shutil.copyfile(built, kept)
            ok &= run("Theorem list (THEOREMS.md)", [PY, "tools/theorems_md.py"], cwd=os.path.join(ROOT, "lean-library"))
        if os.path.exists(built):
            ok &= run("Assumptions ledger", [PY, "tools/assumptions.py"] + flag)
    if check:
        ok &= run("Theorem list page (THEOREMS.md) matches theorems.tsv and the doc comments",
                  [PY, "tools/theorems_md.py", "--check"], cwd=os.path.join(ROOT, "lean-library"))
    ok &= run("Tree codes", [PY, "tools/tree.py"])
    ok &= run("Claims table (CLAIMS.md, headlines.csv)", [PY, "tools/claims.py"] + flag)
    ok &= run("Claims map and open tasks", [PY, "tools/claims_map.py"] + flag)
    ok &= run("Coverage map", [PY, "tools/law_coverage.py"] + flag)
    ok &= run("Proof-move use counts (9.2.5)", [PY, "tools/move_counts.py"] + flag)
    ok &= run("Proof index (PROOF-INDEX.md)", [PY, "tools/proof_index.py"] + flag)
    ok &= run("Data model (docs/data-model)", [PY, "tools/data_model.py", "--check"])
    ok &= run("Cached values (CACHED-VALUES.md)", [PY, "tools/cached_values.py"] + flag)
    ok &= run("Hand-run checks' saved outputs (saved_outputs.tsv)", [PY, "tools/saved_outputs.py"] + flag)
    ok &= run("Figures saved small (figures_full_colour.txt)", [PY, "tools/shrink_figures.py"] + flag)
    ok &= run("Framework checks", [PY, "tools/run_checks.py", "--framework", "--jobs", "4"])
    if not check:
        r = subprocess.run(["git", "status", "--short"], cwd=ROOT, capture_output=True, text=True)
        if r.stdout.strip():
            print("\nFiles changed or added (commit the generated ones with your change):\n" + r.stdout)
    print("\nAll steps passed." if ok else "\nSome steps failed; see the !! lines above.")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
