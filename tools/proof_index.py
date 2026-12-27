#!/usr/bin/env python3
"""Proof index: docs/proof-index.tsv -> docs/PROOF-INDEX.md.

Every known theorem proved in the repo (in Lean or on a page) has one row per place it is proved.
Columns: id (the proof's permanent id, P0001, ...; new rows take the next free number), claim (the claim it
proves: a supporting claim K... from docs/supporting-claims.tsv, which names the core claims it backs), name, statement, form (lean/paper/both), file ("; "-separated), lean (comma-separated
theorem names), moves (showcase entry and line counts when written in moves), moves version (the
rules version in force when it was written in moves, from docs/moves-versions.tsv, then " + " and any
candidate moves it also leans on), copy ("port" for a
Mathlib port of a core file), duplicate (a group name when the same result is proved in more than
one place), keep (on one row of each group: "keep: <reason>", or "keep both: <reason>" on every row
of a group whose copies differ in strength), proof novelty (the route: known, reframing, new after a literature search,
or unsure) and scope (general, special case or value). The meaning of every column is in docs/terms.tsv; the data
model that joins this file to the claims is docs/data-model/README.md (tools/data_model.py checks the links).

    python3 tools/proof_index.py          # check paths and Lean names, write docs/PROOF-INDEX.md
    python3 tools/proof_index.py --check  # change nothing; fail if a path or name is missing or the page is stale
    python3 tools/proof_index.py --base origin/main   # either of these, and name the rows to read again since main

The page also carries the rules versions (docs/moves-versions.tsv): the move set has its own version,
separate from the repo's release version.

The check: every row written in moves names a rules version that exists, every candidate after " + " is
in the move register, every file exists, and every Lean name appears as `theorem`/`lemma` (with or without a
namespace prefix) in one of the row's .lean files.

Rows to read again (--base, a warning and never a failure; tools/precheck.py asks for it): a row whose statement is word
for word what it was where this branch left the base, though a fact has left its `lean` column and no rename in
docs/naming/renames.tsv accounts for it. The statement may then claim more than the facts still named prove. Cut the
statement to what they prove, or name the fact that proves the rest; if the statement still holds, leave it. What it can't
catch: a row that claimed too much from the day it was written, since nothing left it. Only a reader catches that.
"""
import collections
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TSV = os.path.join(ROOT, "docs", "proof-index.tsv")
OUT = os.path.join(ROOT, "docs", "PROOF-INDEX.md")
VERSIONS = os.path.join(ROOT, "docs", "moves-versions.tsv")
RENAMES = os.path.join(ROOT, "docs", "naming", "renames.tsv")
REGISTER = os.path.join(ROOT, "lean-library", "FusedAlgebra", "Foundations", "Lean_9_2_5__MoveExamples.lean")

BRANCHES = {
    "0": "0 Trunk", "1": "1 Dials", "2": "2 Shapes", "3": "3 Quantum", "4": "4 Gravity",
    "5": "5 Fields", "6": "6 Big problems", "7": "7 Pure math", "8": "8 Applied",
    "9": "9 Reviews and Root Composition Language", "M": "Mathlib builds (lean-library-mathlib)",
}


def read_rows():
    with open(TSV, encoding="utf-8") as f:
        return parse(f.read())


def parse(table):
    lines = table.splitlines()
    cols = lines[0].split("\t")
    rows = []
    for n, line in enumerate(lines[1:], start=2):
        parts = line.split("\t")
        parts += [""] * (len(cols) - len(parts))
        r = dict(zip(cols, parts))
        r["line"] = n
        rows.append(r)
    return rows


def read_versions():
    with open(VERSIONS, encoding="utf-8") as f:
        lines = f.read().splitlines()
    cols = lines[0].split("\t")
    return [dict(zip(cols, l.split("\t") + [""] * len(cols))) for l in lines[1:] if l.strip()]


def register_names():
    with open(REGISTER, encoding="utf-8") as f:
        return {l[len("-- move:"):].split("|")[0].strip() for l in f if l.startswith("-- move:")}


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


NOVELTY = ("known", "reframing", "new", "unsure")
SCOPE = ("general", "special case", "value")
FORM = ("lean", "paper", "both")


def check(rows, versions=()):
    errors = []
    seen = set()
    for r in rows:
        if not re.fullmatch(r"P\d{4,5}", r["id"]):
            errors.append(f"line {r['line']}: id '{r['id']}' is not P followed by a number (take the next free one)")
        elif r["id"] in seen:
            errors.append(f"line {r['line']}: id {r['id']} is used twice")
        seen.add(r["id"])
        if not re.fullmatch(r"[CK]\d{2,4}", r["claim"]):
            errors.append(f"line {r['line']}: claim '{r['claim']}' should be a K id from docs/supporting-claims.tsv")
        if r["proof novelty"] not in NOVELTY:
            errors.append(f"line {r['line']}: proof novelty '{r['proof novelty']}' is not one of {', '.join(NOVELTY)}")
        if r["scope"] not in SCOPE:
            errors.append(f"line {r['line']}: scope '{r['scope']}' is not one of {', '.join(SCOPE)}")
        if r["form"] not in FORM:
            errors.append(f"line {r['line']}: form '{r['form']}' is not one of {', '.join(FORM)}")
    known = {v["version"] for v in versions}
    names = register_names() if versions else set()
    for r in rows:
        mv = r.get("moves version", "")
        if r["moves"] and not mv:
            errors.append(f"line {r['line']}: written in moves but no moves version")
        if mv:
            head, _, extra = mv.partition(" + ")
            if head.strip() not in known:
                errors.append(f"line {r['line']}: moves version {head.strip()} is not in docs/moves-versions.tsv")
            for c in [x.strip() for x in extra.split(",") if x.strip()]:
                if c not in names:
                    errors.append(f"line {r['line']}: candidate {c} is not in the move register")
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


def names(r):
    """The facts a row names, without their namespaces."""
    return [x.strip().split(".")[-1] for x in r["lean"].split(",") if x.strip()]


def read_renames():
    """Every new name an old one got, both without their namespaces."""
    found = collections.defaultdict(set)
    with open(RENAMES, encoding="utf-8") as f:
        for line in f.read().splitlines()[1:]:
            old, new = line.split("\t")[1:3]
            found[old.split(".")[-1]].add(new.split(".")[-1])
    return found


def renamed_to(name, renames):
    """What a fact is called now: its new names, and theirs."""
    found, todo = set(), [name]
    while todo:
        fresh = renames.get(todo.pop(), set()) - found
        found |= fresh
        todo += fresh
    return found


def read_again(before, now, renames):
    """The rows that keep their statement though a fact has left them: (row, the facts that left)."""
    old = {r["id"]: r for r in before}
    found = []
    for r in now:
        was = old.get(r["id"])
        if was and was["statement"] == r["statement"]:
            here = set(names(r))
            left = [n for n in names(was) if n not in here and not renamed_to(n, renames) & here]
            if left:
                found.append((r, left))
    return found


def rows_where_the_branch_left(ref):
    """The rows in the commit where this branch left ref, or None when git can't say."""
    def git(*args):
        r = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
        return r.stdout if r.returncode == 0 else None
    start = git("merge-base", ref, "HEAD")
    table = start and git("show", f"{start.strip()}:{os.path.relpath(TSV, ROOT).replace(os.sep, '/')}")
    return parse(table) if table else None


def warn(rows, ref):
    before = rows_where_the_branch_left(ref)
    if before is None:
        print(f"Rows to read again: not compared, since git can't tell where this branch left {ref or '(no commit given)'}.")
        return
    for r, left in read_again(before, rows, read_renames()):
        print(f"Read {r['id']} again (line {r['line']}): {', '.join(left)} left the row, and it still says \"{r['statement']}\". "
              "Do the facts it names now prove all of that?")


def link(p):
    return f"[{os.path.basename(p.rstrip('/'))}](../{p})" if not p.endswith("README.md") else \
        f"[{p.split('/')[-2]}](../{p})"


def cell(s):
    return s.replace("|", "\\|")


def by_label(rows, col, values):
    c = collections.Counter(r[col] for r in rows)
    return ", ".join(f"{c[v]} {v}" for v in values if c[v])


def totals(rows):
    """The running totals, for the terminal only: on the page they would clash in any two changes that add a row."""
    n_core = sum(1 for r in rows if not r["copy"])
    repeated = {r["duplicate"] for r in rows if r["duplicate"]}
    return (f"{len(rows)} rows: {n_core} places in core Lean or on pages, {len(rows) - n_core} Mathlib ports; "
            f"{sum(1 for r in rows if r['moves'])} rows written in moves; "
            f"{len(repeated)} results proved in more than one place. "
            f"By route: {by_label(rows, 'proof novelty', NOVELTY)}. By scope: {by_label(rows, 'scope', SCOPE)}.")


def render(rows, versions=()):
    groups = collections.OrderedDict()
    for r in rows:
        if r["duplicate"]:
            groups.setdefault(r["duplicate"], []).append(r)
    moves = [r for r in rows if r["moves"]]
    out = []
    out.append("# Proof index: every known theorem proved in the repo\n")
    out.append("**What this is.** One list of the known theorems (results from the literature) that the repo proves, "
               "in Lean or on a page, with where each is proved, whether it is written in moves yet "
               "([proof moves](../topics/9__reviews/9_2_5__proof-moves/README.md), "
               "[showcase](../topics/9__reviews/9_2_5__proof-moves/9_2_5_2__showcase/README.md)), and which results are "
               "proved more than once. Started Dec 11, 2026. Our own new results are listed "
               "in [CLAIMS.md](CLAIMS.md), not here. Generated from [proof-index.tsv](proof-index.tsv) by "
               "`python3 tools/proof_index.py`; edit the TSV, never this page.\n")
    out.append("**Rule.** Check this index before suggesting or starting a proof, and add a row (or update one) in the "
               "same push whenever a proof lands: the next free id, the claim it proves (a K row of "
               "[supporting-claims.tsv](supporting-claims.tsv), new or existing), its route and its scope. When a proof is "
               "rewritten in moves, fill its `moves` column and its `moves version` (the rules version below).\n")
    out.append("**Labels (Dec 15, 2026), the same kind the claims carry.** Each row is a "
               "proof of one claim, in the [data model](data-model/README.md). **Route**: *known*, the textbook proof; "
               "*reframing*, the proof runs through the operation (the dial, the lift, the cube, lines y = mx + b) or is "
               "written in moves; *unsure*, only a literature search could say; *new* is given only after one. **Scope**: "
               "*general*, a whole family; *special case*, one case of a bigger theorem; *value*, one number or finite check. "
               "Labels were first set by reading each row's statement and Lean names (Dec 15, 2026), not by a literature "
               "search. Every word is defined in [terms.tsv](terms.tsv).\n")
    out.append("**Coverage.** Rows were gathered by a search of every branch (Dec 11, 2026) and every Lean name is checked against its file; a result with no literature name "
               "in its file may still be missing, so add it when you find it. The script prints how many rows there "
               "are, by route and by scope.\n")
    out.append("## Rules versions\n")
    out.append("The move set of Root Composition Language (RCL, working name), the rules a proof in moves may use, has its own version, separate from the repo's "
               "release version, so each proof below can say which rules it was written under. Started Dec 11, 2026. "
               "Version 1.0 is the promotion of ten candidates on Dec 10, the first time the set was settled on "
               "purpose; 0.1 and 0.2 are the sets before it. A proof's version is the set in force when it was written "
               "or last rewritten in moves; after a + come the candidate moves it also leans on, which are not yet in "
               "any version. \"next\" holds the candidates added since the last version. Generated from "
               "[moves-versions.tsv](moves-versions.tsv); the register itself is in "
               "[9.2.5](../topics/9__reviews/9_2_5__proof-moves/README.md).\n")
    out.append("| Version | Date | Commit | Register | What it added |\n|---|---|---|---|---|")
    for v in versions:
        out.append(f"| {cell(v['version'])} | {cell(v['date'])} | {cell(v['commit'])} | {cell(v['register'])} | "
                   f"{cell(v['added'])} |")
    out.append("")
    out.append("## Written in moves\n")
    out.append("| Theorem | Where | Moves | Rules version |\n|---|---|---|---|")
    for r in moves:
        out.append(f"| {cell(r['name'])} | {link(files(r)[0])} | {cell(r['moves'])} | {cell(r['moves version'])} |")
    out.append("")
    out.append("## Proved more than once\n")
    out.append("Each group lists every place. **Keep** marks the copy we suggest keeping and why: the copy written in "
               "moves first, then the most general, then the page where the result is the subject. Mathlib ports of a "
               "core file are not counted as duplicates.\n")
    out.append("**Review (Dec 11, 2026, extra copies removed with the maintainer's approval).** Every copy below was checked. "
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
        out.append("| Id | Theorem | Statement | Route | Scope | Where | Lean | Moves | Dup |\n|---|---|---|---|---|---|---|---|---|")
        for r in rs:
            where = "<br>".join(link(p) for p in files(r))
            lean = ", ".join(f"`{x.strip()}`" for x in r["lean"].split(",") if x.strip())
            dup = "port" if r["copy"] else ("yes" if r["duplicate"] else "")
            out.append(f"| {r['id']} | {cell(r['name'])} | {cell(r['statement'])} | {r['proof novelty']} | {r['scope']} | "
                       f"{where} | {cell(lean)} | "
                       f"{cell(r['moves'])} | {dup} |")
        out.append("")
    return "\n".join(out)


def main():
    rows = read_rows()
    versions = read_versions()
    errors = check(rows, versions)
    for e in errors:
        print("!!", e)
    page = render(rows, versions)
    print(totals(rows))
    if "--base" in sys.argv:
        warn(rows, "".join(sys.argv[sys.argv.index("--base") + 1:][:1]))
    if "--check" in sys.argv:
        with open(OUT, encoding="utf-8") as f:
            stale = f.read() != page
        if stale:
            print("!! docs/PROOF-INDEX.md is stale; run python3 tools/proof_index.py")
        sys.exit(1 if errors or stale else 0)
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(page)
    print("Wrote docs/PROOF-INDEX.md.")
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
