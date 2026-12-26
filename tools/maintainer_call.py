"""Says what in a change is the maintainer's to decide (docs/REVIEW.md, "What waits for the maintainer").

It reads the change between a base and a head commit and runs nothing from it. A change waits when it
  - changes docs/AXIOMS.md by more than names that the change itself renames (an axiom or a core result added, retired or
    reworded, or what one rests on);
  - changes VERSION;
  - loses a result: a Lean fact, a claim, a proof-index row or a page. A fact that got a new name in docs/naming/renames.tsv
    isn't lost, if the row is true. One whose repeat stays is, since which proof to keep is a choice;
  - touches how changes are reviewed or merged.
It goes by names: a weaker statement under a kept name, a fact made private, or a claim's row that says something else gets
past it, and so does a decision that is only in words. The review reads for those.

    python3 tools/maintainer_call.py                          # this branch against origin/main
    python3 tools/maintainer_call.py --base A --head B
"""
import argparse
import csv
import io
import os
import re
import subprocess
import sys
from collections import Counter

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


def reasons(base, head):
    """Why the change from base to head waits for the maintainer, one line each. An empty list: it doesn't."""
    base = git("merge-base", base, head).strip()
    paths = git("diff", "--name-only", "--no-renames", "-z", base, head).split("\0")[:-1]
    lean = [p for p in paths if p.endswith(".lean")]
    before, after = facts_at(base, lean), facts_at(head, lean)
    lost, gained = before - after, after - before
    renamed = renamed_facts(base, head, lost, gained)
    out = []
    if AXIOMS in paths and rewords_axioms(base, head, renamed):
        out.append(f"it changes what the axioms' page says ({AXIOMS})")
    if "VERSION" in paths:
        out.append("it changes VERSION")
    if gone := lost_for_good(lost, gained, renamed):
        out.append(f"it takes away Lean facts ({first_three(gone)})")
    for path, column, separator, what in TABLES:
        if path in paths:
            left = {r[column] for r in rows_at(head, path, separator)}
            if gone := [r[column] for r in rows_at(base, path, separator) if r[column] not in left]:
                out.append(f"it takes a {what} out of {path} ({first_three(gone)})")
    if touched := [p for p in paths if on_merge_path(p)]:
        out.append(f"it changes how changes are reviewed or merged ({first_three(touched)})")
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
