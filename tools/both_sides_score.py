#!/usr/bin/env python3
"""Which Reality Check targets each shared piece helps to meet: a score, never a gate (docs/BOTH-SIDES.md).

    git clone --depth 1 https://github.com/BrennanRPope/reality-check /tmp/reality-check
    bash lean-causal-composition/build.sh
    python3 tools/both_sides_score.py --reality-check /tmp/reality-check

The build walks the proofs and leaves lean-causal-composition/build/shared-pieces.tsv, every theorem that rests on a piece. This
reads it beside the answer sheet (lean-causal-composition/RootCompositionRealityCheck.lean) and Reality Check's own target list. A
piece helps with a target when a theorem that the target's answer names rests on the piece, or is it. Quantum targets are those
tagged .quantum, relativity targets those tagged .motion or .gravity. On each side a piece has

    met       it helps to meet a target that counts as met
    started   it helps with a target whose answer isn't met yet
    none      no answer rests on it

The higher mark is `met` on both sides. An empty score is an honest one, so this ends well whenever its inputs can be read. It fails
when it finds no targets or no answers with proofs, so that a list it can't read isn't taken for an empty score.
"""
import argparse
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SHEET = "lean-causal-composition/RootCompositionRealityCheck.lean"
SIDES = {"quantum": {"quantum"}, "relativity": {"motion", "gravity"}}


def answers(sheet):
    """{target: the theorems its answer names}, and the targets that count as met, from the answer sheet's text."""
    named = {}
    for part in re.split(r"(?=\{ id := \")", sheet)[1:]:
        target = re.match(r"\{ id := \"(\w+)\"", part).group(1)
        proofs = re.search(r"proofs := \[(.*?)\]", part, re.S)
        named[target] = set(re.findall(r"``([\w.']+)", proofs.group(1))) if proofs else set()
    met = re.search(r"\bmet := \[(.*?)\]", sheet, re.S)
    return named, set(re.findall(r"⟨\.(\w+),", met.group(1))) if met else set()


def tags(targets):
    """{target: its domain tags}, from the text of Reality Check's target lists."""
    return {t: set(re.findall(r"\.(\w+)", listed)) for t, listed in re.findall(r"\b[to] \"(\w+)\" (?:\.\w+ )?\[([^\]]*)\]", targets)}


def score(pieces, resting, named, met, tagged):
    """[(piece, {side: (mark, [targets])})]."""
    rows = []
    for piece in pieces:
        helps = {t for t, theorems in named.items() if theorems & (resting.get(piece, set()) | {piece})}
        sides = {}
        for side, wanted in SIDES.items():
            mine = sorted(t for t in helps if tagged.get(t, set()) & wanted)
            done = [t for t in mine if t in met]
            sides[side] = ("met", done) if done else ("started", mine) if mine else ("none", [])
        rows.append((piece, sides))
    return rows


def show(rows):
    def cell(mark, targets):
        return mark + (f" ({', '.join(targets)})" if targets else "")
    out = ["| Shared piece | Quantum targets | Relativity targets | Higher mark |", "|---|---|---|---|"]
    for piece, sides in rows:
        both = all(mark == "met" for mark, _ in sides.values())
        out.append(f"| `{piece}` | {cell(*sides['quantum'])} | {cell(*sides['relativity'])} | {'yes' if both else 'not yet'} |")
    return "\n".join(out)


def read(*path):
    with open(os.path.join(ROOT, *path), encoding="utf-8") as f:
        return f.read()


def main():
    a = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    a.add_argument("--reality-check", required=True, help="a checkout of the Reality Check repo")
    where = a.parse_args().reality_check
    built = os.path.join("lean-causal-composition", "build", "shared-pieces.tsv")
    if not os.path.exists(os.path.join(ROOT, built)):
        sys.exit(f"{built} is missing: build the physics library first (bash lean-causal-composition/build.sh)")
    resting = {}
    for line in read(built).splitlines():
        piece, theorem = line.split("\t")
        resting.setdefault(piece, set()).add(theorem)
    listed = [line for line in read("docs", "shared-pieces.tsv").splitlines() if line.strip() and not line.startswith("#")]
    pieces = [line.split("\t")[0] for line in listed[1:]]
    named, met = answers(read(SHEET))
    tagged = {}
    for name in ("Targets.lean", "Overlap.lean"):
        with open(os.path.join(where, "RealityCheck", name), encoding="utf-8") as f:
            tagged.update(tags(f.read()))
    if not (tagged and any(named.values())):
        sys.exit(f"read {len(tagged)} targets and {len(named)} answers, {sum(map(bool, named.values()))} with proofs: the lists are written in a way this doesn't know, so there is no score")
    print("Reality Check targets that each shared piece helps to meet. A score that may stay empty; it blocks nothing.\n")
    print(show(score(pieces, resting, named, met, tagged)))
    print(f"\nRead: {len(tagged)} targets and {len(named)} answers, {sum(map(bool, named.values()))} of them with proofs.")


if __name__ == "__main__":
    main()
