"""Says what in a change is the maintainer's to decide (docs/REVIEW.md, "What waits for the maintainer").

It reads the change between a base and a head commit and runs nothing from it. A change waits when it
  - changes docs/AXIOMS.md by more than names that the change itself renames (an axiom or a core result added, retired or
    reworded, or what one rests on);
  - changes VERSION;
  - loses a result: a Lean fact, a claim, a proof-index row or a page. A fact that got a new name in docs/naming/renames.tsv
    isn't lost. One whose repeat stays is, since which proof to keep is a choice;
  - touches how changes are reviewed or merged.
It can't see a weaker statement under a kept name, or a decision that is only in words. The review reads for those.

    python3 tools/maintainer_call.py                          # this branch against origin/main
    python3 tools/maintainer_call.py --base A --head B
"""
import argparse
import csv
import io
import os
import re
import subprocess
from collections import Counter

import names

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
AXIOMS = "docs/AXIOMS.md"
# The path to main. .github/ holds every workflow, the ones that run the checks included.
MERGE_PATH = (".github/", "docs/REVIEW.md", "docs/GOVERNANCE.md", "tools/auto_merge.py", "tools/maintainer_call.py",
              "tools/tests/test_auto_merge.py", "tools/tests/test_maintainer_call.py")
# Tables whose ids are permanent: (file, column, separator, what a row is).
TABLES = (("docs/claims.csv", "id", ",", "claim"), ("docs/supporting-claims.tsv", "id", "\t", "supporting claim"),
          ("docs/proof-index.tsv", "id", "\t", "proof"), ("docs/TREE.tsv", "code", "\t", "page"))
RENAMES = "docs/naming/renames.tsv"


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


def facts_at(ref, paths):
    """How often each (side, full name) is a theorem in these Lean files. A file outside the packages has the side "topics"."""
    folders = {folder: side for side, (folder, _) in names.LISTS.items()}
    found = Counter()
    for path in paths:
        side = folders.get(path.split("/")[0], "topics")
        for d in names.read(names.plain(text_at(ref, path)), side, path):
            if d["kind"] == "fact":
                found[side, d["full"]] += 1
    return found


def new_renames(base, head):
    """{(package, old full name): new full name} for the rows this change adds to the table of renames."""
    there = {tuple(r.values()) for r in rows_at(base, RENAMES, "\t")}
    return {(r["package"], r["old"]): r["new"] for r in rows_at(head, RENAMES, "\t") if tuple(r.values()) not in there}


def rewords_axioms(base, head, renamed):
    """Whether the axioms' page says something else, beyond the new names of renamed facts."""
    text = text_at(base, AXIOMS)
    for (_, old), new in renamed.items():
        for was, now in ((old, new), (old.split(".")[-1], new.split(".")[-1])):
            text = re.sub(rf"(?<![\w'.]){re.escape(was)}(?![\w'])", now, text)
    return text != text_at(head, AXIOMS)


def lost_facts(base, head, paths, renamed):
    """The facts the change takes away: not moved to another file, and not renamed with a row in the table of renames."""
    lean = [p for p in paths if p.endswith(".lean")]
    before, after = facts_at(base, lean), facts_at(head, lean)
    gained = after - before
    arrived = {name for _, name in gained}
    return sorted(name for side, name in before - after
                  if name not in arrived and (side, renamed.get((side, name))) not in gained)


def some(items):
    """The first three, and how many more."""
    return ", ".join(items[:3]) + (f" and {len(items) - 3} more" if len(items) > 3 else "")


def reasons(base, head):
    """Why the change from base to head waits for the maintainer, one line each. An empty list: it doesn't."""
    base = git("merge-base", base, head).strip()
    paths = git("diff", "--name-only", "--no-renames", "-z", base, head).split("\0")[:-1]
    renamed = new_renames(base, head)
    out = []
    if AXIOMS in paths and rewords_axioms(base, head, renamed):
        out.append(f"it changes what the axioms' page says ({AXIOMS})")
    if "VERSION" in paths:
        out.append("it changes VERSION")
    if lost := lost_facts(base, head, paths, renamed):
        out.append(f"it takes away Lean facts ({some(lost)})")
    for path, column, separator, what in TABLES:
        if path in paths:
            left = {r[column] for r in rows_at(head, path, separator)}
            if gone := [r[column] for r in rows_at(base, path, separator) if r[column] not in left]:
                out.append(f"it takes a {what} out of {path} ({some(gone)})")
    if touched := [p for p in paths if p.startswith(MERGE_PATH)]:
        out.append(f"it changes how changes are reviewed or merged ({some(touched)})")
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--base", default="origin/main")
    ap.add_argument("--head", default="HEAD")
    a = ap.parse_args()
    found = reasons(a.base, a.head)
    if found:
        print("This change waits for the maintainer:")
        for why in found:
            print("  - " + why)
    else:
        print("Nothing here waits for the maintainer.")


if __name__ == "__main__":
    main()
