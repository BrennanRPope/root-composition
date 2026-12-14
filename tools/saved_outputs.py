#!/usr/bin/env python3
"""Flag a hand-run check whose code changed after its saved output was written.

CI runs only the framework checks on every push (tools/checks_framework.txt). The research checks and the
slow checks (tools/checks_slow.txt) are run by hand, and each keeps its last result in a saved
`<script>_output.txt`. If the script, or a helper module it imports from its own folder, changes and nobody
reruns it, the saved output (and any pass count a page quotes from it) describes old code while every check
still passes. Brennan, Dec 14, 2026, on closing that gap: "those are the kind of gaps I want to close
immediately".

tools/saved_outputs.tsv records, for each hand-run script with a saved output, a hash of its code (the script
plus the same-folder modules it imports) and a hash of its saved output, as they stood when the output was
last brought up to date.

    python3 tools/saved_outputs.py            # record new scripts and reruns (a row whose output changed)
    python3 tools/saved_outputs.py --check    # fail if code changed while its saved output did not
    python3 tools/saved_outputs.py --accept PATH...
                                              # the code changed in a way that can't change the output
                                              # (a comment, a rename); record it as current without a rerun

So after changing a hand-run check: rerun it (python3 tools/run_checks.py PATH), commit the new output, and
run this script; or, if the change can't affect what it prints, run it with --accept PATH. The first ledger
(Dec 14, 2026) takes every saved output as it stood that day; drift from before then can't be seen here.
"""
import hashlib
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEDGER = ROOT / "tools" / "saved_outputs.tsv"
HEADER = "# script\tcode_sha256\toutput_sha256  (written by tools/saved_outputs.py; see its docstring)"


def hand_run_scripts():
    out = []
    for flag in ("--research", "--slow-only"):
        r = subprocess.run([sys.executable, "tools/run_checks.py", flag, "--list"], cwd=ROOT,
                           capture_output=True, text=True)
        if r.returncode:
            sys.exit(f"saved_outputs: run_checks.py {flag} --list failed:\n{r.stderr}")
        out += [ROOT / line.strip() for line in r.stdout.splitlines() if line.strip()]
    return sorted(set(out))


def local_modules(script, seen=None):
    """The script and every module it imports from its own folder, followed through those modules too."""
    seen = seen if seen is not None else set()
    if script in seen or not script.exists():
        return seen
    seen.add(script)
    text = script.read_text(errors="replace")
    for m in re.finditer(r"^\s*(?:from\s+([A-Za-z_]\w*)\s+import|import\s+([A-Za-z_][\w, ]*))", text, re.M):
        names = [m.group(1)] if m.group(1) else [n.strip().split(" ")[0] for n in m.group(2).split(",")]
        for n in names:
            local_modules(script.parent / f"{n}.py", seen)
    return seen


def sha(paths):
    h = hashlib.sha256()
    for p in sorted(paths):
        h.update(p.relative_to(ROOT).as_posix().encode() + b"\0" + p.read_bytes() + b"\0")
    return h.hexdigest()


def current():
    rows = {}
    for s in hand_run_scripts():
        o = s.with_name(s.stem + "_output.txt")
        if o.exists():
            rows[s.relative_to(ROOT).as_posix()] = (sha(local_modules(s)), sha([o]))
    return rows


def read_ledger():
    rows = {}
    if LEDGER.exists():
        for line in LEDGER.read_text().splitlines():
            if line.strip() and not line.startswith("#"):
                p, c, o = line.split("\t")
                rows[p] = (c, o)
    return rows


def write_ledger(rows):
    LEDGER.write_text(HEADER + "\n" + "".join(f"{p}\t{c}\t{o}\n" for p, (c, o) in sorted(rows.items())))


def main():
    args = sys.argv[1:]
    check = "--check" in args
    accept = {Path(a).resolve().relative_to(ROOT).as_posix() for a in args if not a.startswith("--")}
    now, old = current(), read_ledger()
    stale = [p for p in now if p in old and now[p][0] != old[p][0] and now[p][1] == old[p][1]
             and p not in accept]
    missing = [p for p in now if p not in old]
    gone = [p for p in old if p not in now]
    if check:
        bad = False
        for p in stale:
            print(f"saved_outputs: {p} changed since its saved output was written; rerun it "
                  f"(python3 tools/run_checks.py {p}) and commit the output, or, if the change can't affect "
                  f"what it prints, run python3 tools/saved_outputs.py --accept {p}")
            bad = True
        for p in missing:
            print(f"saved_outputs: {p} has a saved output but no ledger row; run python3 tools/saved_outputs.py")
            bad = True
        for p in gone:
            print(f"saved_outputs: the ledger lists {p}, which is no longer a hand-run check with a saved output; "
                  "run python3 tools/saved_outputs.py")
            bad = True
        if not bad:
            print(f"saved_outputs: {len(now)} hand-run checks, every saved output is newer than its code")
        sys.exit(1 if bad else 0)
    new = {p: (old[p] if p in stale else now[p]) for p in now}
    write_ledger(new)
    for p in stale:
        print(f"saved_outputs: {p} changed but its output did not; left as it was (rerun it, or --accept it)")
    print(f"saved_outputs: {len(new)} rows written to tools/saved_outputs.tsv")
    sys.exit(1 if stale else 0)


if __name__ == "__main__":
    main()
