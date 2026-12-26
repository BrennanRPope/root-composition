#!/usr/bin/env python3
"""Rename a Lean name everywhere it is used, and show that nothing else changed (docs/NAMING-RULE.md, "Renaming an old name").

    python3 tools/rename.py PACKAGE OLD NEW "what it is"   # full names; PACKAGE is math, physics or mathlib
    python3 tools/rename.py --verify REF                   # compare every Lean file with the git commit REF

The first form rewrites the name in the Lean files, in the live pages and tables, and adds a row to
docs/naming/renames.tsv. It goes by the last part of the name. So a file that declares its own fact with the same last
part is left alone, apart from uses that spell out the namespace, and a use that spells out another namespace is left alone
everywhere. Dated history, and pages and data saved from an earlier run, keep the old name. It prints every file that still
holds the old name and why. The Lean build is what proves that every use was found.

The second form splits each changed Lean file into words and symbols and walks the old and the new side by side: the same
number of them, and every one that differs is a row of renames.tsv. So a statement or a proof can't have changed. A file
with a reworded comment is named, and its code compared without comments. In the files of old names (the Deprecated ones) it
compares the alias lines: every old name that was there still is, for the same fact, and a new line is a row of renames.tsv.
"""
import csv
import os
import re
import subprocess
import sys
import time

import names

ROOT = names.ROOT
TABLE = os.path.join(names.NAMING, "renames.tsv")
# Pages and tables that record the past, or that a script writes.
HISTORY = re.compile(r"CHANGELOG|IN-PROGRESS|RENAMES\.md|PORT-NOTES|PORTING-GUIDE|MOVES-REVIEW|original-theorems|mathlib-port-check|"
                     r"docs/naming/|old_names\.txt|THEOREMS\.md|theorems\.tsv|ASSUMPTIONS|assumptions\.csv|CLAIMS\.md|headlines\.csv|"
                     r"PROOF-INDEX\.md|moves-versions|_output\.txt|RENAME-PLAN|"
                     # drawn from the library as it stood on the day they were made
                     r"0_4_1__landscape/index\.html|2_2_8__shape-dependencies/|9_2_1__proof-engine/|9_2_2__proof-gallery/")
WORD = r"[\w'!?₀-₉]"
ALIAS = re.compile(r"^(deprecated_alias[ \t]+)(\S+)([ \t]*:=[ \t]*)(\S+)", re.M)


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
    if not re.fullmatch(names.NAME, new):
        sys.exit(f"{new} is not a Lean name")
    home = space.rpartition(".")[2]
    use = re.compile(rf"(?<!{WORD})(?:({WORD}+)\.)?{re.escape(short)}(?!{WORD})")

    def swap(text, only_spelled=False):
        """The text with the uses of the name rewritten: spelled out with its own namespace, or bare, or after a dot on a value."""
        def one(m):
            before = m.group(1)
            if before != home and (only_spelled or before and before[0].isupper()):
                return m.group()
            return (before + "." if before else "") + fresh
        return use.sub(one, text)

    own = re.compile(rf"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:\w+[ \t]+)*(?:theorem|lemma|def|abbrev|structure)[ \t]+(?:{WORD}+\.)*{re.escape(short)}(?!{WORD})", re.M)
    here = [d for d in names.declarations() if d["side"] == package]
    declared = {d["file"] for d in here if d["full"] == old}
    if not declared:
        sys.exit(f"{old} is not in the {package} package")
    if any(d["full"] == new for d in here):
        sys.exit(f"{new} is already a name in the {package} package")
    changed, kept, pages = [], [], []
    for rel in tracked("*.lean"):
        t = text_of(rel)
        if not use.search(t):
            continue
        mine = rel in declared or not own.search(t)
        if rel.endswith("Deprecated.lean"):         # an old name stays; the name it stands for moves on
            after, why = ALIAS.sub(lambda m: m[1] + m[2] + m[3] + (new if m[4] == old else m[4]), t), "keeps old names working"
        elif not in_reach(rel, t, package):
            after, why = t, f"not built on the {package} package"
        else:
            after, why = swap(t, only_spelled=not mine), "another namespace's" if mine else "declares its own"
        if after != t:
            changed.append((rel, after))
        if use.search(after):
            kept.append((rel, why))
    for rel in tracked("*.md", "*.tsv", "*.csv", "*.py", "*.html", "*.json", "*.txt"):
        t = text_of(rel)
        if not use.search(t):
            continue
        past = HISTORY.search(rel) or package != "mathlib" and rel.startswith("lean-library-mathlib/")
        after = t if past else swap(t)
        if after != t:
            pages.append((rel, after))
        if use.search(after):
            kept.append((rel, "history, or written by a script" if past else "another namespace's"))
    for rel, after in changed + pages:
        with open(os.path.join(ROOT, rel), "w", encoding="utf-8", newline="") as f:
            f.write(after)
    with open(TABLE, "a", encoding="utf-8") as f:
        f.write(f"{package}\t{old}\t{new}\t{time.strftime('%b %-d, %Y', time.gmtime())}\t{what}\n")
    print(f"{old} -> {new}: {len(changed)} Lean files, {len(pages)} pages and tables")
    for rel, _ in pages:
        print(f"  page: {rel}")
    for rel, why in kept:
        print(f"  still holds {short} ({why}): {rel}")


def aliases_kept(rel, was, now, table):
    """What is wrong with the alias lines of a file of old names, compared with the same file at the earlier commit."""
    before, after = ({m[2]: m[4] for m in ALIAS.finditer(t)} for t in (was, now))
    moved = {r["old"]: r["new"] for r in table if r["package"] != "mathlib"}
    bad = [f"{rel}: the old name {old} is gone" for old in before if old not in after]
    bad += [f"{rel}: {old} stands for {after[old]} now, not {new}" for old, new in before.items()
            if old in after and after[old] not in (new, moved.get(new))]
    return bad + [f"{rel}: {old} := {new} is not a row of the table of renames" for old, new in after.items()
                  if old not in before and moved.get(old) != new]


def verify(ref):
    with open(TABLE, encoding="utf-8", newline="") as f:
        table = list(csv.DictReader(f, delimiter="\t"))
    pairs = {(r["old"].rpartition(".")[2], r["new"].rpartition(".")[2]) for r in table}
    token = re.compile(rf"{WORD}+|[^\w\s]")
    lean = subprocess.run(["git", "diff", "--name-only", "-z", ref, "--", "*.lean"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split("\0")[:-1]
    bad = total = swaps = 0
    for rel in lean:
        was = subprocess.run(["git", "show", f"{ref}:{rel}"], cwd=ROOT, capture_output=True, text=True).stdout
        now = text_of(rel) if os.path.exists(os.path.join(ROOT, rel)) else ""
        if rel.endswith("Deprecated.lean"):
            wrong = aliases_kept(rel, was, now, table)
            bad += bool(wrong)
            print("\n".join(wrong) or f"{rel}: every old name is kept; only its alias lines were compared")
            continue
        old, new = token.findall(was), token.findall(now)
        other = [(a, b) for a, b in zip(old, new) if a != b and (a, b) not in pairs]
        if len(old) != len(new) or other:           # perhaps only in a comment: then the code by itself has to agree
            code = [token.findall(names.plain(t, strings=True)) for t in (was, now)]
            if len(code[0]) == len(code[1]) and all(a == b or (a, b) in pairs for a, b in zip(*code)):
                print(f"{rel}: a comment is reworded; the code was compared without comments")
                (old, new), other = code, []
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
