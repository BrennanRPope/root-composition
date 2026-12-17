"""Shrink the choice to-do list after a build (docs/CHOICE-FREE.md).

Keeps only the names in lean-library/tools/choice_known.txt that the last build still reports as reaching
Classical.choice (lean-library/build/choice-uses.txt). It never adds a name: a new use of choice has to be proved
without it. After renaming a declaration that is on the list, swap the name in the list by hand.

    python3 tools/choice_known.py           # rewrite the list
    python3 tools/choice_known.py --check   # fail if the list would shrink
"""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
KNOWN = ROOT / "lean-library/tools/choice_known.txt"
USES = ROOT / "lean-library/build/choice-uses.txt"


def names(path):
    return [l.strip() for l in path.read_text(encoding="utf-8").splitlines() if l.strip() and not l.startswith("#")]


def main():
    known = names(KNOWN)
    if not USES.exists():
        print(f"{USES.relative_to(ROOT)} is missing: run lean-library/build.sh first")
        return 1
    uses = set(names(USES))
    kept = [n for n in known if n in uses]
    gone = len(known) - len(kept)
    new = sorted(uses - set(known))
    if new:
        print(f"{len(new)} declarations reach Classical.choice and are not on the list (not added): {new[:20]}")
    if "--check" in sys.argv:
        if gone:
            print(f"{gone} names on the list no longer reach choice: run python3 tools/choice_known.py")
            return 1
        print(f"Choice to-do list current: {len(known)} names.")
        return 0
    header = [l for l in KNOWN.read_text(encoding="utf-8").splitlines() if l.startswith("#")]
    KNOWN.write_text("".join(l + "\n" for l in header + kept), encoding="utf-8")
    print(f"Choice to-do list: {len(kept)} names ({gone} taken off).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
