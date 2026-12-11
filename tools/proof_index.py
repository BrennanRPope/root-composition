#!/usr/bin/env python3
"""Proof index: docs/proof-index.tsv -> docs/PROOF-INDEX.md.

Every known theorem proved in the repo (in Lean or on a page) has one row per place it is proved.
Columns: name, statement, form (lean/paper/both), file ("; "-separated), lean (comma-separated
theorem names), moves (showcase entry and line counts when written in moves), copy ("port" for a
Mathlib port of a core file), duplicate (a group name when the same result is proved in more than
one place), keep (on one row of each group: "keep: <reason>", or "keep both: <reason>" on every row
of a group whose copies differ in strength).

    python3 tools/proof_index.py          # check paths and Lean names, write docs/PROOF-INDEX.md
    python3 tools/proof_index.py --check  # change nothing; fail if a path or name is missing or the page is stale

The check: every file exists, and every Lean name appears as `theorem`/`lemma` (with or without a
namespace prefix) in one of the row's .lean files.
"""
import collections
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TSV = os.path.join(ROOT, "docs", "proof-index.tsv")
OUT = os.path.join(ROOT, "docs", "PROOF-INDEX.md")

BRANCHES = {
    "0": "0 Trunk", "1": "1 Dials", "2": "2 Shapes", "3": "3 Quantum", "4": "4 Gravity",
    "5": "5 Fields", "6": "6 Big problems", "7": "7 Pure math", "8": "8 Applied",
    "9": "9 Reviews and the proof language", "M": "Mathlib builds (lean-library-mathlib)",
}


def read_rows():
    with open(TSV, encoding="utf-8") as f:
        lines = f.read().splitlines()
    cols = lines[0].split("\t")
    rows = []
    for n, line in enumerate(lines[1:], start=2):
        parts = line.split("\t")
        parts += [""] * (len(cols) - len(parts))
        r = dict(zip(cols, parts))
        r["line"] = n
        rows.append(r)
    return rows


def files(r):
    return [p.strip() for p in r["file"].split(";") if p.strip()]


def branch(r):
    f = files(r)[0]
    if f.startswith("lean-library-mathlib/"):
        return "M"
    m = re.search(r"topics/(\d)__", f) or re.search(r"Lean_(\d)_", f)
    return m.group(1) if m else "0"


_cache = {}


def text(path):
    if path not in _cache:
        with open(os.path.join(ROOT, path), encoding="utf-8", errors="replace") as f:
            _cache[path] = f.read()
    return _cache[path]


def check(rows):
    errors = []
    for r in rows:
        fs = files(r)
        for p in fs:
            if not os.path.exists(os.path.join(ROOT, p)):
                errors.append(f"line {r['line']}: missing file {p}")
        leans = [p for p in fs if p.endswith(".lean") and os.path.exists(os.path.join(ROOT, p))]
        for name in [x.strip() for x in r["lean"].split(",") if x.strip()]:
            pat = re.compile(r"\b(theorem|lemma)\s+([\w.'₀-₉]*\.)?" + re.escape(name) + r"(?![\w'])")
            if not any(pat.search(text(p)) for p in leans):
                errors.append(f"line {r['line']}: {name} not found as a theorem in {', '.join(leans) or '(no .lean file)'}")
    return errors


def link(p):
    return f"[{os.path.basename(p.rstrip('/'))}](../{p})" if not p.endswith("README.md") else \
        f"[{p.split('/')[-2]}](../{p})"


def cell(s):
    return s.replace("|", "\\|")


def render(rows):
    groups = collections.OrderedDict()
    for r in rows:
        if r["duplicate"]:
            groups.setdefault(r["duplicate"], []).append(r)
    moves = [r for r in rows if r["moves"]]
    n_core = sum(1 for r in rows if not r["copy"])
    out = []
    out.append("# Proof index: every known theorem proved in the repo\n")
    out.append("**What this is.** One list of the known theorems (results from the literature) that the repo proves, "
               "in Lean or on a page, with where each is proved, whether it is written in moves yet "
               "([proof moves](../topics/9__reviews/9_2_5__proof-moves/README.md), "
               "[showcase](../topics/9__reviews/9_2_5__proof-moves/9_2_5_2__showcase/README.md)), and which results are "
               "proved more than once. Started Dec 11, 2026 at Brennan's ask (\"let's create the index\"; "
               "\"we can find duplicate proofs, 'cause I bet we've duplicated 1 or 2\"). Our own new results are listed "
               "in [CLAIMS.md](CLAIMS.md), not here. Generated from [proof-index.tsv](proof-index.tsv) by "
               "`python3 tools/proof_index.py`; edit the TSV, never this page.\n")
    out.append("**Rule.** Check this index before suggesting or starting a proof, and add a row (or update one) in the "
               "same push whenever a proof lands. When a proof is rewritten in moves, fill its `moves` column.\n")
    out.append(f"**Counts.** {len(rows)} rows: {n_core} places in core Lean or on pages, "
               f"{len(rows) - n_core} Mathlib ports; {len(moves)} rows written in moves; "
               f"{len(groups)} results proved in more than one place. Rows were gathered by a search of every branch "
               "(Dec 11, 2026) and every Lean name is checked against its file; a result with no literature name "
               "in its file may still be missing, so add it when you find it.\n")
    out.append("## Written in moves\n")
    out.append("| Theorem | Where | Moves |\n|---|---|---|")
    for r in moves:
        out.append(f"| {cell(r['name'])} | {link(files(r)[0])} | {cell(r['moves'])} |")
    out.append("")
    out.append("## Proved more than once\n")
    out.append("Each group lists every place. **Keep** marks the copy we suggest keeping and why: the copy written in "
               "moves first, then the most general, then the page where the result is the subject. Mathlib ports of a "
               "core file are not counted as duplicates.\n")
    out.append("**Review (Dec 11, 2026, on Brennan's yes to remove the extra copies).** Every copy below was checked. "
               "Two were true extra copies and are gone: Pap's distributive rule restated in the hyper-ladder file "
               "(0.2.1) on a local copy of the rung-one sum, and the integer redshift rule on the dark-sector page "
               "(5.5.3), which the general-relativity page's rule over every rational already covers. The copies "
               "left stay on purpose, for one of these reasons: the page proves the fact again on its own numbers "
               "because each page's Lean file stands alone, and later steps on that page use it; it is a special "
               "case, a converse or a stronger form; or it carries the page's own reading (a field's formula, a picture, "
               "a bound). Removing those would break pages or lose what they show.\n")
    out.append("| Result | Places (Lean names) | Suggested keep |\n|---|---|---|")
    for g, rs in sorted(groups.items(), key=lambda kv: kv[0].lower()):
        places = "<br>".join(
            f"{link(files(r)[0])}{' (port)' if r['copy'] else ''}{': `' + r['lean'] + '`' if r['lean'] else ''}"
            for r in rs)
        keeps = [r for r in rs if r["keep"]]
        if keeps and keeps[0]["keep"].startswith("keep both"):
            k = "keep all: " + keeps[0]["keep"].split(":", 1)[1].strip()
        elif keeps:
            k = f"{os.path.basename(files(keeps[0])[0].rstrip('/'))}: {keeps[0]['keep'].split(':', 1)[1].strip()}"
        else:
            k = ""
        out.append(f"| {cell(g)} | {cell(places)} | {cell(k)} |")
    out.append("")
    out.append("## Every theorem, by branch\n")
    by = collections.OrderedDict((b, []) for b in BRANCHES)
    for r in rows:
        by[branch(r)].append(r)
    for b, rs in by.items():
        if not rs:
            continue
        out.append(f"### {BRANCHES[b]}\n")
        out.append("| Theorem | Statement | Where | Lean | Moves | Dup |\n|---|---|---|---|---|---|")
        for r in rs:
            where = "<br>".join(link(p) for p in files(r))
            lean = ", ".join(f"`{x.strip()}`" for x in r["lean"].split(",") if x.strip())
            dup = "port" if r["copy"] else ("yes" if r["duplicate"] else "")
            out.append(f"| {cell(r['name'])} | {cell(r['statement'])} | {where} | {cell(lean)} | "
                       f"{cell(r['moves'])} | {dup} |")
        out.append("")
    return "\n".join(out)


def main():
    rows = read_rows()
    errors = check(rows)
    for e in errors:
        print("!!", e)
    page = render(rows)
    if "--check" in sys.argv:
        with open(OUT, encoding="utf-8") as f:
            stale = f.read() != page
        if stale:
            print("!! docs/PROOF-INDEX.md is stale; run python3 tools/proof_index.py")
        sys.exit(1 if errors or stale else 0)
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(page)
    print(f"Wrote docs/PROOF-INDEX.md ({len(rows)} rows).")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
