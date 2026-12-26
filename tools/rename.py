#!/usr/bin/env python3
"""Rename a Lean name everywhere it is used, and show that nothing else changed (docs/NAMING-RULE.md, "Renaming an old name").

    python3 tools/rename.py PACKAGE OLD NEW "what it is"   # full names; PACKAGE is math, physics or mathlib
    python3 tools/rename.py --verify REF                   # compare every Lean file with the git commit REF

The first form rewrites the name in the Lean files, in the live pages and tables, and adds a row to
docs/naming/renames.tsv. It goes by the last part of the name, so a file that declares its own fact with the same last
part is left alone, apart from uses that spell out the namespace, and is reported. Dated history keeps the old name. The Lean build is what proves
that every use was found.

The second form splits each changed Lean file into words and symbols and walks the old and the new side by side: the same
number of them, and every one that differs is a row of renames.tsv. So a statement or a proof can't have changed.
The files of old names (the Deprecated ones) are left out, since a rename adds a line there.
"""
import csv
import os
import re
import subprocess
import sys

import names

ROOT = names.ROOT
TABLE = os.path.join(names.NAMING, "renames.tsv")
# Pages and tables that record the past, or that a script writes.
HISTORY = re.compile(r"CHANGELOG|IN-PROGRESS|RENAMES\.md|PORT-NOTES|PORTING-GUIDE|MOVES-REVIEW|original-theorems|mathlib-port-check|"
                     r"docs/naming/|old_names\.txt|THEOREMS\.md|theorems\.tsv|ASSUMPTIONS|assumptions\.csv|CLAIMS\.md|headlines\.csv|"
                     r"PROOF-INDEX\.md|moves-versions|_output\.txt|RENAME-PLAN")
WORD = r"[\w'!?₀-₉]"


def tracked(*patterns):
    return subprocess.run(["git", "ls-files", "-z", *patterns], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split("\0")[:-1]


def text_of(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


def in_reach(rel, text, package):
    """Whether a Lean file sees this package's names. The Mathlib edition and the core packages have the same module names, so no
    file imports both. A folder with a lakefile of its own says which it is built on; elsewhere a file that imports Mathlib
    belongs with the edition."""
    mathlib = rel.startswith("lean-library-mathlib/") or bool(re.search(r"^import Mathlib\b", text, re.M))
    folder = os.path.dirname(rel)
    while folder:
        lakefile = os.path.join(ROOT, folder, "lakefile.toml")
        if os.path.exists(lakefile):
            built_on = re.findall(r'^path = ".*?([\w-]+)/?"', text_of(lakefile), re.M)
            if "lean-library" in built_on or "lean-causal-composition" in built_on:
                mathlib = False
            break
        folder = os.path.dirname(folder)
    return mathlib == (package == "mathlib")


def rename(package, old, new, what):
    space, short = old.rpartition(".")[::2]
    fresh = new.rpartition(".")[2]
    bare = re.compile(rf"(?<!{WORD}){re.escape(short)}(?!{WORD})")
    spelled = re.compile(rf"(?<={re.escape(space.rpartition('.')[2])}\.){re.escape(short)}(?!{WORD})")
    own = re.compile(rf"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:\w+[ \t]+)*(?:theorem|lemma|def|abbrev|structure)[ \t]+(?:{WORD}+\.)*{re.escape(short)}(?!{WORD})", re.M)
    declared = {d["file"] for d in names.declarations() if d["full"] == old and d["side"] == package}
    if not declared:
        sys.exit(f"{old} is not in the {package} package")
    changed, alone, pages = [], [], []
    for rel in tracked("*.lean"):
        t = text_of(rel)
        if short not in t or not in_reach(rel, t, package) and not rel.endswith("Deprecated.lean"):
            continue
        mine = rel in declared or not own.search(t)
        after = (bare if mine else spelled).sub(fresh, t)
        if not mine:
            alone.append(rel)
        if after != t:
            changed.append((rel, after))
    for rel in tracked("*.md", "*.tsv", "*.csv", "*.py"):
        if not HISTORY.search(rel) and not (package != "mathlib" and rel.startswith("lean-library-mathlib/")):
            t = text_of(rel)
            after = bare.sub(fresh, t)
            if after != t:
                pages.append((rel, after))
    for rel, after in changed + pages:
        with open(os.path.join(ROOT, rel), "w", encoding="utf-8", newline="") as f:
            f.write(after)
    with open(TABLE, "a", encoding="utf-8") as f:
        f.write(f"{package}\t{old}\t{new}\t{what}\n")
    print(f"{old} -> {new}: {len(changed)} Lean files, {len(pages)} pages and tables")
    for rel in alone:
        print(f"  declares its own {short}: {rel}")
    for rel, _ in pages:
        print(f"  page: {rel}")


def verify(ref):
    with open(TABLE, encoding="utf-8", newline="") as f:
        pairs = {(r["old"].rpartition(".")[2], r["new"].rpartition(".")[2]) for r in csv.DictReader(f, delimiter="\t")}
    token = re.compile(rf"{WORD}+|[^\w\s]")
    lean = subprocess.run(["git", "diff", "--name-only", "-z", ref, "--", "*.lean"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split("\0")[:-1]
    bad = total = swaps = 0
    for rel in lean:
        if rel.endswith("Deprecated.lean"):
            continue
        was = subprocess.run(["git", "show", f"{ref}:{rel}"], cwd=ROOT, capture_output=True, text=True)
        old = token.findall(was.stdout)
        new = token.findall(text_of(rel)) if os.path.exists(os.path.join(ROOT, rel)) else []
        other = [(a, b) for a, b in zip(old, new) if a != b and (a, b) not in pairs]
        total += len(new)
        swaps += sum(a != b for a, b in zip(old, new))
        if len(old) != len(new) or other:
            bad += 1
            print(f"{rel}: {len(old)} words and symbols before, {len(new)} after; first other change: {other[:1]}")
    print(f"{len(lean)} Lean files differ from {ref}; {total} words and symbols compared, {swaps} of them renamed"
          + (f"; {bad} files changed in some other way" if bad else ", and nothing else changed"))
    return 1 if bad else 0


if __name__ == "__main__":
    if sys.argv[1:2] == ["--verify"] and len(sys.argv) == 3:
        sys.exit(verify(sys.argv[2]))
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    rename(*sys.argv[1:])
