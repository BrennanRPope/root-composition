# Both sides: a shared piece has to serve quantum theory and gravity

**What this is.** The rule for pieces that quantum theory and gravity are meant to share, the check that enforces it on every
build, and the score that sits beside it. Status: on since Dec 26, 2026. Parent: [CONTRIBUTING.md](../CONTRIBUTING.md). The check is
`#check_both_sides` in [LibraryChecks.lean](../lean-library/LibraryChecks.lean), called by the physics package's
[Check.lean](../lean-causal-composition/Check.lean).

## Why

The goal is one theory, not two that sit side by side. It is easy to drift: a piece is split, one half goes on serving clocks and
curvature, the other half arrows and odds, and nothing says so. A label on a page wouldn't notice. So the proofs are asked.

*Picture:* a bridge pier. It is a pier only if a road rests on it from each bank.

## The rule

**A shared piece needs one proved quantum result and one proved relativity result that rest on it.**

- **Quantum:** odds, ties, arrows that add, or what a reading can and can't show.
- **Relativity:** no order between far-apart events, each frame's own zero and motion, how clocks and places pull on each other, or
  curvature.

The table is [shared-pieces.tsv](shared-pieces.tsv): the piece, its page, one result for each side, and in plain words what each result does.

## What fails the build

1. **A side is missing.**
2. **A named result doesn't rest on the piece.** The check follows what the result's statement and proof use, and what those use, all the
   way down. A name in the table or a mention in a comment counts for nothing. The piece doesn't rest on itself, and one result can't stand for both sides.
3. **A Lean file of the joint work isn't accounted for.** [shared-pieces-files.tsv](shared-pieces-files.tsv) names the page groups where shared
   pieces are made and says for each Lean file in them what it is: a **piece**, one side by design (**quantum** or **relativity**), or a **link**,
   which takes something from each side and isn't offered as a piece, though later files may build on it. A new file fails until it has a line.

**Known misses.** Some pieces had a side missing on the day the check began. They are on
[one_sided_known.txt](../lean-causal-composition/tools/one_sided_known.txt), the table says what each would take, and the build reports them as
a MISS without failing. The list only shrinks: once both sides are filled, the build fails until the name comes off.
That no new piece goes on it is a rule the build can't check, nor can it see a filled side of a listed piece being emptied again: the reviewer holds both.

## How a piece gets on the list

- **You prove something both sides are meant to stand on:** add its row, with both results. If you have only one side, it isn't a shared piece yet:
  list the file under the side it serves and say on the page what the other side would take.
- **You split a shared piece:** each half needs both sides of its own. If a half has only one, that is a finding. Look for the piece under both halves
  before you keep the cut.
- **You add a Lean file to one of the page groups:** give it a line. **You start joint work on other pages:** add the group.
- Pure mathematics, and results that belong to one side by design, aren't pieces.

## What the check can't see

It sees that a result rests on a piece. It can't see whether the result is a real job. The reviewer judges that ([REVIEW.md](REVIEW.md)): would the
result say less without the piece, and is it about the side it is listed under? Nor does it know a file outside the page groups, or a Lean file under
`topics/` that isn't in the libraries.

**A step that is never used counts too.** An idle line in a proof, or a condition that the result doesn't need, is enough to pass, and so is a helper
that could easily do without the piece. So a pass says that the proof mentions the piece, not that it needs it.

## The score beside it: Reality Check

A stronger question is whether a piece helps to meet targets that observation sets. `tools/both_sides_score.py` reads
[Reality Check](REALITY-CHECK.md)'s list and this repo's answers to it, and shows for each shared piece which quantum targets and which relativity targets (tagged
motion or gravity) have an answer that rests on it. **The higher mark is a target met on both sides.** It is a score, not a gate: CI prints it, it may stay
empty for a long time, and it never holds up a change.

## Try it

```
bash lean-causal-composition/build.sh         # runs the check; the last lines say "Both sides: …"
cd lean-library && lake test                  # shows it fail: LibraryChecksBothSides.lean
git clone --depth 1 https://github.com/BrennanRPope/reality-check /tmp/reality-check
python3 tools/both_sides_score.py --reality-check /tmp/reality-check
```

The tests run the whole check on a small made-up library: a side missing, a badly written row, an idle step that passes, a named result that only looks as if it used the piece, a file left out, and a
piece that should have come off the list of known misses.

## Known vs new

*Known:* following a proof's dependencies is what `#print axioms` does, and the repo's checks for real numbers and choice walk the same way
([REAL-FREE.md](REAL-FREE.md), [CHOICE-FREE.md](CHOICE-FREE.md)). *New here:* asking the walk for a job on each of two sides.
