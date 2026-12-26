#!/usr/bin/env python3
"""Check the repo's tree codes (docs/TREE.md says how they work). Standard library only.

docs/TREE.tsv is the registry: one row per page with its code, status mark, folder, title and
"also at" branches. This script checks that
  - every code is well formed (digits and dots), used once, with a mark W, O, S or X;
  - every code's parent exists (a page row, or a branch line listed in docs/TREE.md);
  - every row's folder exists, and a folder under topics/ is named after its code
    (3.3.1 lives in a folder named 3_3_1__<name>);
  - every folder under topics/ that starts with a code is in the registry;
  - each page README that has a tree header (**Tree [3.3.1-O](...)**) agrees with the registry,
    and every README of a registered page has one;
  - every Lean file named Lean_<code>__<Name>.lean carries a code that exists;
  - a page marked F in the "fit" column (a forced fit, the rule of Dec 1, 2026) says "**forced fit**" in its
    tree header and has a "## Forced fit" section (what was tuned, against what, where it broke), and a page
    whose header says forced fit is marked F.
Usage: python3 tools/tree.py
"""
import csv, os, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import lean_packages as lp

CODE = re.compile(r"^\d(\.\d+)*$")
FOLDER = re.compile(r"^(\d+(?:_\d+)*)__(.+)$")
HDR = re.compile(r"^\*\*Tree \[([\d.]+)-([WOSX])\]\(", re.M)
LEAN = re.compile(r"^Lean_(\d+(?:_\d+)*)__\w[\w.]*\.lean$")


def main():
    errs = []
    rows = list(csv.DictReader(open(ROOT / "docs" / "TREE.tsv", encoding="utf-8"), delimiter="\t"))
    lines = set(re.findall(r"^\| \*\*(\d\.\d+)\*\* \|", (ROOT / "docs" / "TREE.md").read_text(encoding="utf-8"), re.M))
    lines |= {str(b) for b in range(10)}
    codes, paths = {}, {}
    for r in rows:
        c, s, p = r["code"], r["status"], r["path"]
        if not CODE.match(c):
            errs.append(f"bad code {c!r}")
        if s not in ("W", "O", "S", "X"):
            errs.append(f"{c}: bad mark {s!r}")
        if c in codes:
            errs.append(f"{c}: used twice ({codes[c]} and {p})")
        codes[c] = p
        paths[p] = r
        if not (ROOT / p).is_dir():
            errs.append(f"{c}: folder {p} is missing")
        if p.startswith("topics/"):
            m = FOLDER.match(os.path.basename(p))
            if not m or m.group(1).replace("_", ".") != c:
                errs.append(f"{c}: folder name {os.path.basename(p)} does not start with {c.replace('.', '_')}__")
    for c in codes:
        parent = c.rsplit(".", 1)[0] if "." in c else None
        if parent and parent not in codes and parent not in lines:
            errs.append(f"{c}: parent {parent} is neither a page nor a branch line in docs/TREE.md")
    topics = ROOT / "topics"
    for d in sorted(topics.rglob("*")):
        if d.is_dir() and FOLDER.match(d.name) and ".lake" not in d.parts:
            rel = str(d.relative_to(ROOT))
            if d.parent == topics:
                continue                       # a main branch folder (3__quantum)
            if rel not in paths:
                errs.append(f"{rel}: folder has a code but no row in docs/TREE.tsv")
    for p, r in paths.items():
        readme = ROOT / p / "README.md"
        if not readme.exists():
            continue
        m = HDR.search(readme.read_text(encoding="utf-8", errors="replace")[:4000])
        if not m:
            errs.append(f"{p}/README.md: no tree header (**Tree [{r['code']}-{r['status']}](...)**)")
        elif (m.group(1), m.group(2)) != (r["code"], r["status"]):
            errs.append(f"{p}/README.md: header says {m.group(1)}-{m.group(2)}, registry says {r['code']}-{r['status']}")
        text = readme.read_text(encoding="utf-8", errors="replace")
        hline = next((l for l in text[:4000].splitlines() if l.startswith("**Tree [")), "")
        forced = (r.get("fit") or "").strip()
        if forced not in ("", "F"):
            errs.append(f"{r['code']}: fit must be F or empty, not {forced!r}")
        if forced == "F":
            if "**forced fit**" not in hline:
                errs.append(f"{p}/README.md: marked F (forced fit) but its tree header doesn't say **forced fit**")
            if not re.search(r"^## Forced fit\b", text, re.M):
                errs.append(f"{p}/README.md: marked F (forced fit) but has no '## Forced fit' section")
        elif "**forced fit**" in hline:
            errs.append(f"{p}/README.md: header says forced fit, but docs/TREE.tsv doesn't mark it F")
    for base in ("topics", *lp.FOLDERS):
        for f in sorted((ROOT / base).rglob("Lean_*.lean")):
            m = LEAN.match(f.name)
            if not m:
                errs.append(f"{f.relative_to(ROOT)}: Lean file name is not Lean_<code>__<Name>.lean")
                continue
            c = m.group(1).replace("_", ".")
            if c not in codes and c not in lines:
                errs.append(f"{f.relative_to(ROOT)}: code {c} is not in the tree")
    marks = {k: sum(1 for r in rows if r["status"] == k) for k in "WOSX"}
    nf = sum(1 for r in rows if (r.get("fit") or "").strip() == "F")
    print(f"{len(rows)} pages in the tree: " + ", ".join(f"{v} {k}" for k, v in marks.items()) + f"; {nf} forced fits (F)")
    for e in errs:
        print("ERROR", e)
    sys.exit(1 if errs else 0)


if __name__ == "__main__":
    main()
