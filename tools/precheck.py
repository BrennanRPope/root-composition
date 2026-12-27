#!/usr/bin/env python3
"""One command to run before you push: rebuild every generated file, then run what CI runs.

Borrowed from the Equational Theories Project's `run_before_push` script (one of the six
Polymath patterns taken up on Dec 1, 2026). The repo has several generated files that must be committed with a change
(the tree map, CLAIMS.md, the cached-values list, the claims map and open tasks, the coverage map, the theorem list and the
assumptions ledger), and forgetting one turns CI red. This runs them all in the right order.

    python3 tools/precheck.py           # regenerate, then the framework checks (no Lean needed)
    python3 tools/precheck.py --lean    # also build both Lean packages, run their unit tests and refresh their theorem lists
    python3 tools/precheck.py --check   # change nothing; fail on anything stale, like CI does
    python3 tools/precheck.py --fast    # without the framework checks: the generated files and figures (seconds)

Run it after your last change and before every push to a pull request (docs/REVIEW.md), and push only when it ends
"All steps passed". It catches in seconds what CI would report later: on Dec 15 and 16, 2026 main went red six times because new
figures were pushed in full colour after the last precheck run (the figure step here would have shrunk them).

If the framework checks fail only because a Python library is missing on this machine (a fresh session often
lacks scipy, sympy or mpmath), that is reported as skipped, not as a failure: CI installs the libraries and runs
them. Any other failure still fails.

The framework checks need the check libraries first (docs/SETUP.md):
    python3 -m pip install -r tools/requirements-checks.txt

It adds nothing to CI: CI already runs each of these steps on its own. Nothing here is slow apart from
the Lean build, which only runs with --lean.
"""
import os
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
    fast = "--fast" in sys.argv
    flag = ["--check"] if check else []
    ok = True
    if lean:
        ok &= run("Math library build (axioms checked)", ["bash", "lean-library/build.sh"])
        ok &= run("Physics library build, on top of it (axioms checked)", ["bash", "lean-causal-composition/build.sh"])
        ok &= run("Unit tests of the math library's definitions (docs/TESTS.md)", ["lake", "test"], cwd=os.path.join(ROOT, "lean-library"))
        ok &= run("Unit tests of the physics library's definitions (docs/TESTS.md)", ["lake", "test"], cwd=os.path.join(ROOT, "lean-causal-composition"))
        if ok:
            ok &= run("Theorem lists (both packages)", [PY, "tools/theorem_lists.py"] + (["--check", "--built"] if check else []))
            ok &= run("Assumptions ledger", [PY, "tools/assumptions.py"] + flag)
    elif check:
        ok &= run("Theorem list pages (THEOREMS.md) match theorems.tsv and the doc comments",
                  [PY, "tools/theorem_lists.py", "--check"])
    ok &= run("Unit tests of the repo's tools (docs/TESTS.md)", [PY, "-m", "unittest", "discover", "-s", "tools/tests"])
    ok &= run("Names follow the naming rule (NAMING-RULE.md)", [PY, "tools/names.py"] + flag)
    ok &= run("Tree codes", [PY, "tools/tree.py"])
    ok &= run("The mathematics never rests on the physics (MATH-AND-PHYSICS.md)", [PY, "tools/sides.py"] + flag)
    ok &= run("Claims table (CLAIMS.md, headlines.csv)", [PY, "tools/claims.py"] + flag)
    ok &= run("Claims map and open tasks", [PY, "tools/claims_map.py"] + flag)
    ok &= run("Coverage map", [PY, "tools/law_coverage.py"] + flag)
    ok &= run("Proof-move use counts (9.2.5)", [PY, "tools/move_counts.py"] + flag)
    ok &= run("Proof index (PROOF-INDEX.md)", [PY, "tools/proof_index.py", "--base", "origin/main"] + flag)
    ok &= run("Theorems that ask for a number that doesn't exist (report only)", [PY, "tools/empty_theorems.py"])
    ok &= run("Data model (docs/data-model)", [PY, "tools/data_model.py", "--check"])
    ok &= run("Cached values (CACHED-VALUES.md)", [PY, "tools/cached_values.py"] + flag)
    ok &= run("Hand-run checks' saved outputs (saved_outputs.tsv)", [PY, "tools/saved_outputs.py"] + flag)
    ok &= run("Figures saved small (figures_full_colour.txt)", [PY, "tools/shrink_figures.py"] + flag)
    skipped = ""
    if not fast:
        print("\n== Framework checks\n   $ " + " ".join([PY, "tools/run_checks.py", "--framework", "--jobs", "4"]), flush=True)
        r = subprocess.run([PY, "tools/run_checks.py", "--framework", "--jobs", "4"], cwd=ROOT)
        if r.returncode == 3:
            skipped = ("\nSkipped here: the framework checks that need a Python library this machine lacks "
                       "(listed above). CI installs them and runs them.")
        elif r.returncode:
            print(f"!! Framework checks failed (exit {r.returncode})")
            ok = False
    if not check:
        r = subprocess.run(["git", "status", "--short"], cwd=ROOT, capture_output=True, text=True)
        if r.stdout.strip():
            print("\nFiles changed or added (commit the generated ones with your change):\n" + r.stdout)
    if skipped:
        print(skipped)
    print("\nAll steps passed." if ok else "\nSome steps failed; see the !! lines above.")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
