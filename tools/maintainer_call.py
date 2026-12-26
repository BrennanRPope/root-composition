"""Says what in a change is the maintainer's to decide (docs/REVIEW.md, "What waits for the maintainer").

It reads the change between a base and a head commit and runs nothing from it. A change waits when it
  - changes docs/AXIOMS.md by more than names that the change itself renames (an axiom or a core result added, retired or
    reworded, or what one rests on);
  - changes VERSION;
  - loses a result: a Lean fact, a claim, a proof-index row or a page. A fact that got a new name in docs/naming/renames.tsv
    isn't lost, if the row is true. Nor is a repeat, when docs/naming/repeats.tsv names the fact that stays and the review
    says of it, in the words of confirmed() below, that it says the same or more. Its proof-index row may go with it;
  - touches how changes are reviewed or merged.
It goes by names: a weaker statement under a kept name, a fact made private, or a claim's row that says something else gets
past it, and so does a decision that is only in words. The review reads for those.

    python3 tools/maintainer_call.py                          # this branch against origin/main
    python3 tools/maintainer_call.py --base A --head B
    python3 tools/maintainer_call.py --review review.json     # with what that review confirms
"""
import argparse
import csv
import io
import json
import os
import re
import subprocess
import sys
from collections import Counter, namedtuple

import lean_packages
import names

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AXIOMS = "docs/AXIOMS.md"
# The path to main. .github/ holds every workflow, the ones that run the checks included.
# names.py and lean_packages.py are here because this script reads the facts through them.
MERGE_PATH = (".github/", "docs/REVIEW.md", "docs/GOVERNANCE.md", "tools/auto_merge.py", "tools/maintainer_call.py",
              "tools/names.py", "tools/lean_packages.py", "tools/tests/test_auto_merge.py", "tools/tests/test_maintainer_call.py", "tools/tests/small_repo.py")
# Tables whose ids are permanent: (file, column, separator, what a row is).
TABLES = (("docs/claims.csv", "id", ",", "claim"), ("docs/supporting-claims.tsv", "id", "\t", "supporting claim"),
          ("docs/proof-index.tsv", "id", "\t", "proof"), ("docs/TREE.tsv", "code", "\t", "page"))
RENAMES = "docs/naming/renames.tsv"
REPEATS = "docs/naming/repeats.tsv"
PROOFS = "docs/proof-index.tsv"
# Where the fact that stays may be, for each side the dropped one can come from: a place that can be cited from there and that
# holds the same bar. Not every topic file is built, and the Mathlib edition uses real numbers and choice.
KEEPERS = {"math": ("math",), "physics": ("math", "physics"), "topics": ("math", "physics"), "mathlib": ("math", "physics", "mathlib")}
Repeat = namedtuple("Repeat", "dropped file stays stays_in")        # two facts by full name, each with its Lean file
SENTENCE = "Repeat: `{0.dropped}` in `{0.file}` is covered by `{0.stays}` in `{0.stays_in}`, assumptions included."
CONFIRMED = re.compile("(?:[-*] )?" + re.sub(r"\\\{0\\\.\w+\\\}", "([^`]+)", re.escape(SENTENCE)))


def on_merge_path(path):
    """Whether a file is on the path to main, or would be loaded there in place of a module: Python looks in tools/ first, so a
    tools/json.py, a folder tools/names/ or a compiled file would run with the right to merge."""
    if path.startswith(MERGE_PATH):
        return True
    folder, _, rest = path.partition("/")
    module = rest.split("/")[0].split(".")[0]
    loaded = {os.path.basename(p)[:-3] for p in MERGE_PATH if p.endswith(".py")}
    return folder == "tools" and (module == "__pycache__" or module in loaded or module in sys.stdlib_module_names)


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, check=True).stdout.decode("utf-8")


def text_at(ref, path):
    """A file's text in the commit ref, or "" if it isn't there."""
    if not git("ls-tree", "--name-only", ref, "--", path).strip():
        return ""
    return git("show", f"{ref}:{path}")


def rows_at(ref, path, separator):
    text = text_at(ref, path).lstrip("\ufeff")
    quoting = csv.QUOTE_MINIMAL if separator == "," else csv.QUOTE_NONE
    return list(csv.DictReader(io.StringIO(text, newline=""), delimiter=separator, quoting=quoting))


def side_of(path):
    """The package a file is in, or "topics" for one outside the packages."""
    return {folder: side for side, (folder, _) in names.LISTS.items()}.get(path.split("/")[0], "topics")


def facts_at(ref, paths):
    """How often each (side, full name) is a theorem in these Lean files."""
    return Counter((side_of(path), d["full"]) for path in paths
                   for d in names.read(names.plain(text_at(ref, path)), side_of(path), path) if d["kind"] == "fact")


def renamed_facts(base, head, lost, gained):
    """{(side, old name): new name} for the rows this change adds to the table of renames, where a row is true: the old name
    was a fact and is gone, and the new one is a new fact. One new fact answers for one lost fact."""
    there = [tuple(r.values()) for r in rows_at(base, RENAMES, "\t")]
    lost, gained, renamed = Counter(lost), Counter(gained), {}
    for r in rows_at(head, RENAMES, "\t"):
        old, new = (r["package"], r["old"]), (r["package"], r["new"])
        if tuple(r.values()) not in there and old not in renamed and lost[old] and gained[new]:
            renamed[old] = r["new"]
            gained[new] -= 1
    return renamed


def lost_for_good(lost, gained, renamed):
    """The facts that are neither renamed nor in another file now, under the same name."""
    lost, gained = Counter(lost), Counter(gained)
    for (side, old), new in renamed.items():
        lost[side, old] -= 1
        gained[side, new] -= 1
    elsewhere = Counter()
    for (_, name), times in gained.items():
        elsewhere[name] += times
    out = []
    for _, name in sorted(lost.elements()):
        if elsewhere[name] > 0:
            elsewhere[name] -= 1
        else:
            out.append(name)
    return out


def statements_at(ref, path):
    """{full name: what it says} for the facts in a Lean file that other files can cite. What it says is its statement and the
    file's `variable` lines, which can hold a part of it."""
    text = names.plain(text_at(ref, path))
    lines, given = text.split("\n"), re.findall(r"^[ \t]*variable\b[^\n]*(?:\n[ \t]+[^\n]*)*", text, re.M)
    return {d["full"]: (" ".join(d["sig"].split()), *given) for d in names.read(text, side_of(path), path) if d["kind"] == "fact"
            and not re.search(r"\bprivate\b", "\n".join(lines[d["line"] - 1:d["line"] + 9]).split(d["name"], 1)[0])}


def in_library(path):
    """Whether a file is one of a package's own modules, not a test or a tool beside them."""
    packages = (*lean_packages.PACKAGES.values(), ("lean-library-mathlib", "FusedAlgebra"))
    return path.startswith(tuple(f"{folder}/{root}/" for folder, root in packages))


def repeats_named(main, base, head):
    """The repeats that this change takes out, from the rows it adds to docs/naming/repeats.tsv, where a row is true: the
    dropped fact was in its file and is gone from it, and the one that stays is in its own file, in a library that KEEPERS
    allows, before and after. It is on main now too, with the statement it had when the branch began, since main may have
    dropped or reworded it meanwhile and the review read the branch."""
    older, found = rows_at(base, REPEATS, "\t"), []
    for r in rows_at(head, REPEATS, "\t"):
        if r in older:
            continue
        row = Repeat(r["dropped"], r["from"], r["stays"], r["in"])
        side = side_of(row.file)
        if side_of(row.stays_in) not in KEEPERS[side] or not in_library(row.stays_in):
            continue
        if not facts_at(base, [row.file])[side, row.dropped] or facts_at(head, [row.file])[side, row.dropped]:
            continue
        said = statements_at(base, row.stays_in).get(row.stays)
        if said and said == statements_at(main, row.stays_in).get(row.stays) and row.stays in statements_at(head, row.stays_in):
            found.append(row)
    return found


def confirmed(review):
    """The repeats that a review's text confirms, each in a line of its own that is exactly SENTENCE. What is in a code block or
    in a comment, which GitHub doesn't show, doesn't count."""
    shown = re.sub(r"^[ \t]*(`{3,}|~{3,}).*?(?:^[ \t]*\1|\Z)|<!--.*?(?:-->|\Z)", "", review, flags=re.M | re.S)
    return {Repeat(*m.groups()) for line in shown.split("\n") if (m := CONFIRMED.fullmatch(line.rstrip(" \r")))}


def went_with_repeats(row, repeats, main, base, head):
    """Whether a proof-index row that is gone went with its proof: every fact it names was dropped from its file as one of
    these repeats, and the index has, for the same claim, a row for the fact that stays, here and on main."""
    def named(r):
        return [n.strip() for n in (r.get("lean") or "").split(",") if n.strip()]

    def says(name, full):       # the index gives a fact's name without its namespace, or with a part of it
        return full == name or full.endswith("." + name)

    def listed(ref, fact):      # a row may name several files, with ; between them
        return any(r["claim"] == row["claim"] and fact.stays_in in re.split(r"\s*;\s*", r["file"])
                   and any(says(n, fact.stays) for n in named(r)) for r in rows_at(ref, PROOFS, "\t"))

    gone = {r.dropped: r for r in repeats if r.file == row.get("file")}
    if not gone or not named(row) or row.get("form") != "lean":       # a row for a proof on a page too would lose that one
        return False
    here = [full for _, full in facts_at(base, [row["file"]])]
    for name in named(row):
        facts = [full for full in here if says(name, full)]
        if not facts or not all(full in gone and listed(head, gone[full]) and listed(main, gone[full]) for full in facts):
            return False
    return True


def rewords_axioms(base, head, renamed):
    """Whether the axioms' page says something else, beyond the new names of renamed facts where it quotes them as code."""
    text = text_at(base, AXIOMS)
    for (_, old), new in renamed.items():
        for was, now in ((old, new), (old.split(".")[-1], new.split(".")[-1])):
            text = re.sub(r"`[^`\n]*`", lambda code: re.sub(rf"(?<![\w'.]){re.escape(was)}(?![\w'])", now, code.group()), text)
    return text != text_at(head, AXIOMS)


def first_three(items):
    """The first three, and how many more."""
    return ", ".join(items[:3]) + (f" and {len(items) - 3} more" if len(items) > 3 else "")


def reasons(main, head, said=frozenset()):
    """Why the change that head makes to main waits for the maintainer, one line each. An empty list: it doesn't.
    said: the repeats that its review confirms."""
    base = git("merge-base", main, head).strip()
    paths = git("diff", "--name-only", "--no-renames", "-z", base, head).split("\0")[:-1]
    lean = [p for p in paths if p.endswith(".lean")]
    before, after = facts_at(base, lean), facts_at(head, lean)
    lost, gained = before - after, after - before
    renamed = renamed_facts(base, head, lost, gained)
    repeats, unsaid = [], []
    for r in sorted(dict.fromkeys(repeats_named(main, base, head)), key=lambda r: r not in said):     # one row for one lost fact
        if lost[side_of(r.file), r.dropped] > 0:
            lost[side_of(r.file), r.dropped] -= 1
            (repeats if r in said else unsaid).append(r)
    out = []
    if AXIOMS in paths and rewords_axioms(base, head, renamed):
        out.append(f"it changes what the axioms' page says ({AXIOMS})")
    if "VERSION" in paths:
        out.append("it changes VERSION")
    if gone := lost_for_good(lost, gained, renamed):
        out.append(f"it takes away Lean facts ({first_three(gone)})")
    if unsaid:
        out.append(f"it takes away repeats that the review doesn't confirm ({first_three([r.dropped for r in unsaid])})")
    for path, column, separator, what in TABLES:
        if path in paths:
            left = {r[column] for r in rows_at(head, path, separator)}
            if gone := [r[column] for r in rows_at(base, path, separator) if r[column] not in left
                        and not (path == PROOFS and went_with_repeats(r, repeats, main, base, head))]:
                out.append(f"it takes a {what} out of {path} ({first_three(gone)})")
    if touched := [p for p in paths if on_merge_path(p)]:
        out.append(f"it changes how changes are reviewed or merged ({first_three(touched)})")
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--base", default="origin/main")
    ap.add_argument("--head", default="HEAD")
    ap.add_argument("--review", help="a review as JSON, with its text in `body`")
    a = ap.parse_args()
    said = set()
    if a.review:
        with open(a.review, encoding="utf-8") as f:
            said = confirmed(json.load(f)["body"])
    found = reasons(a.base, a.head, said)
    if found:
        print("This change waits for the maintainer:")
        for why in found:
            print("  - " + why)
    else:
        print("Nothing here waits for the maintainer.")
    if unsaid := [r for r in repeats_named(a.base, git("merge-base", a.base, a.head).strip(), a.head) if r not in said]:
        print("A review confirms a repeat, once both statements have been compared, with this line:")
        for r in unsaid:
            print("  " + SENTENCE.format(r))


if __name__ == "__main__":
    main()
