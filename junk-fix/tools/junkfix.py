#!/usr/bin/env python3
"""Find and fix junk values in Lean files with the JunkFix linter.

Each JunkFix warning ends with one line `junkfix:{...}` holding the fix as JSON: the file, and for
each edit a line (1-based), a column (0-based, in characters) and the exact text to insert. This
script reads those lines from `lean --json`, and with --apply inserts every edit and checks the
file again, so nothing is left to judgment: the same input always gives the same output.

Usage (run from the Lean project the files belong to):

  python3 junkfix.py FILE.lean ...            # report, change nothing
  python3 junkfix.py --apply FILE.lean ...    # insert every fix, then check again
  python3 junkfix.py --inject FILE.lean ...   # check files that don't import JunkFix
                                              # (on a temporary copy; the file is not touched)
  python3 junkfix.py --jsonl out.jsonl ...    # also save every finding, one JSON per line
  python3 junkfix.py --style plain ...        # (h : 0 < x) instead of (h : 0 < x := by positivity)
  python3 junkfix.py --apply --build ...      # then rebuild the whole project, callers included

The script adds JunkFix's own build folder to LEAN_PATH, so the project needs no change: build
JunkFix once (`lake build` in the junk-fix folder) with the same Lean version as the project.
Exit code: 0 when no fixable junk value is left and nothing new failed, 1 otherwise.
"""
import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent          # the junk-fix package
JUNKFIX_LIB = HERE / ".lake" / "build" / "lib" / "lean"
TAG = "junkfix:"


def lean_path(project):
    """The project's LEAN_PATH plus JunkFix's build folder."""
    out = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=project,
                         capture_output=True, text=True)
    base = out.stdout.strip()
    return f"{JUNKFIX_LIB}{os.pathsep}{base}" if base else str(JUNKFIX_LIB)


def injected(text):
    """The file with `import JunkFix` added without moving any later line or column.

    Returns (new_text, line_shift). The import goes at the end of the last import line; a file
    with no imports gets it on a new first line (line_shift 1)."""
    lines = text.split("\n")
    last = None
    for i, ln in enumerate(lines):
        s = ln.strip()
        if s.startswith(("import ", "public import ", "meta import ", "public meta import ")):
            last = i
        elif s == "module" or s == "" or s.startswith("--"):
            continue
        elif last is not None or not s.startswith("/-"):
            break
    if last is not None:
        lines[last] += " import JunkFix"
        return "\n".join(lines), 0
    if lines and lines[0].strip() == "module":
        lines[0] += " import JunkFix"
        return "\n".join(lines), 0
    return "import JunkFix\n" + text, 1


def check(path, project, env, style, inject, extra=()):
    """Run the linter on one file. Returns (findings, errors)."""
    path = Path(path).resolve()
    target, shift, tmp = path, 0, None
    if inject and "import JunkFix" not in path.read_text(encoding="utf-8"):
        text, shift = injected(path.read_text(encoding="utf-8"))
        tmp = path.with_name(f"JunkFixTmp_{path.stem}.lean")
        tmp.write_text(text, encoding="utf-8")
        target = tmp
    cmd = ["lake", "env", "lean", "--json", "-Dweak.linter.junkFix=true"]
    if style:
        cmd.append(f"-Dweak.linter.junkFix.style={style}")
    cmd += [f"-D{o}" for o in extra]
    cmd.append(str(target))
    try:
        out = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
    finally:
        if tmp is not None:
            tmp.unlink()
    findings, errors = [], []
    for raw in out.stdout.splitlines():
        try:
            msg = json.loads(raw)
        except json.JSONDecodeError:
            continue
        data = msg.get("data", "")
        if msg.get("severity") == "error":
            errors.append(f"{msg['pos']['line'] - shift}:{msg['pos']['column']}: {data.splitlines()[0]}")
        for ln in data.splitlines():
            if ln.startswith(TAG):
                f = json.loads(ln[len(TAG):])
                f["file"] = str(path)
                for e in f["edits"]:
                    e["line"] -= shift
                if "at" in f:
                    f["at"]["line"] -= shift
                findings.append(f)
    if out.returncode != 0 and not errors:
        errors.append((out.stderr or out.stdout).strip()[:300])
    return findings, errors


def apply_edits(path, findings):
    """Insert every edit, last position first, each identical edit once. Returns the number made."""
    edits = sorted({(e["line"], e["col"], e["insert"]) for f in findings for e in f["edits"]},
                   reverse=True)
    if not edits:
        return 0
    lines = Path(path).read_text(encoding="utf-8").split("\n")
    for line, col, text in edits:
        ln = lines[line - 1]
        lines[line - 1] = ln[:col] + text + ln[col:]
    Path(path).write_text("\n".join(lines), encoding="utf-8")
    return len(edits)


def summary(findings):
    thms = len(findings)
    uses = sum(f["count"] for f in findings)
    hyps = sum(f["hypotheses"] for f in findings)
    inner = sum(len(f["inner"]) for f in findings)
    manual = sum(1 for f in findings for s in f["sites"] if s["manual"])
    chars = sum(f["chars"] for f in findings)
    sig = sum(f.get("sigChars", 0) for f in findings)
    by_code = {}
    for f in findings:
        for s in f["sites"]:
            by_code[s["code"]] = by_code.get(s["code"], 0) + 1
    return {"theorems": thms, "uses": uses, "hypotheses": hyps, "inner": inner,
            "manual": manual, "chars": chars, "sigChars": sig, "byCode": dict(sorted(by_code.items()))}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("files", nargs="+")
    ap.add_argument("--project", default=".", help="the Lean project the files belong to")
    ap.add_argument("--apply", action="store_true", help="insert every fix, then check again")
    ap.add_argument("--inject", action="store_true", help="check files that don't import JunkFix")
    ap.add_argument("--style", choices=["auto", "plain"], help="how new hypotheses are written")
    ap.add_argument("--jsonl", help="save every finding here, one JSON object per line")
    ap.add_argument("-D", dest="opts", action="append", default=[], metavar="NAME=VALUE",
                    help="pass a Lean option, as the project's lakefile would (repeatable)")
    ap.add_argument("--build", action="store_true",
                    help="after --apply, run `lake build` in the project, so proofs elsewhere that use "
                         "a changed theorem are checked too")
    args = ap.parse_args()

    project = Path(args.project).resolve()
    env = dict(os.environ, LEAN_PATH=lean_path(project))
    allf, ok = [], True
    for file in args.files:
        findings, errors = check(file, project, env, args.style, args.inject, args.opts)
        if errors:
            print(f"{file}: does not compile before fixing: {errors[0]}")
            ok = False
            continue
        allf += findings
        for f in findings:
            where = f"{file}:{f['at']['line']}" if "at" in f else file
            codes = ",".join(s["code"] for s in f["sites"])
            print(f"{where}: {f['decl']}: {f['count']} junk value(s) [{codes}]"
                  + (f", fix adds {f['hypotheses']} hypothesis(es)" if f["hypotheses"] else ""))
        if args.apply and findings:
            n = apply_edits(file, findings)
            if args.inject:
                # The file never imported JunkFix, so check the fixed file on a fresh copy again.
                pass
            after, errs = check(file, project, env, args.style, args.inject, args.opts)
            left = [f for f in after if f["edits"]]
            print(f"{file}: inserted {n} edit(s); after: {len(left)} fixable warning(s) left, "
                  f"{len(after)} warning(s) in all, {len(errs)} error(s)")
            for e in errs:
                print(f"  error {e}")
            ok = ok and not left and not errs
        elif any(f["edits"] for f in findings):
            ok = False
    if args.apply and args.build:
        out = subprocess.run(["lake", "build"], cwd=project, capture_output=True, text=True)
        errs = [ln for ln in out.stdout.splitlines() if ln.startswith("error:") and ".lean:" in ln]
        print(f"lake build: {'ok' if out.returncode == 0 else 'failed'}, {len(errs)} error(s)")
        for e in errs[:20]:
            print("  " + e)
        ok = ok and out.returncode == 0
    if args.jsonl:
        with open(args.jsonl, "w", encoding="utf-8") as fh:
            for f in allf:
                fh.write(json.dumps(f, ensure_ascii=False) + "\n")
    print("summary:", json.dumps(summary(allf), ensure_ascii=False))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
