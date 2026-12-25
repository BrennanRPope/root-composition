# No real numbers in Root Composition Language

**What this is.** The rule that Root Composition Language (both parts, the expression language and the proof language) never depends on a real-number type (no Mathlib ℝ or ℂ, no Float), and the check that enforces it on every build. Limits are built as nested intervals of fractions, so real numbers appear only as those brackets; and since the core library cannot import Mathlib at all, the check mainly guards against Float and against Mathlib arriving later. Status: on, every push. Parent: [Root Composition Language, page 9.2.5](../topics/9__reviews/9_2_5__proof-moves/README.md); the check lives in [lean-library/Check.lean](../lean-library/Check.lean) and its to-do list in [lean-library/tools/real_free_known.txt](../lean-library/tools/real_free_known.txt).

## The rule (Dec 14, 2026)

Root Composition Language has no real-number dependencies, and this is checked on every single build, not once.

## What is checked

`#check_real_free` (written in `lean-library/LibraryChecks.lean`, called by `lean-library/Check.lean`) runs as the last step of `lean-library/build.sh`, which CI runs on every push and pull request.

- **Roots:** every declaration in the Root Composition Language modules (`FusedAlgebra.Foundations.Lean_9_2_5*`) and in the slope-intercept module that holds the fields (`Lean_0_7__SlopeIntercept`).
- **Walk:** from each root, through everything its statement and its proof use, and everything those use, down to Lean's core. Indirect use counts: a move that uses a lemma that uses a real number fails.
- **Fails on:** any name with a part `Real`, `NNReal`, `ENNReal`, `EReal`, `Complex`, `Float` or `Float32`, and anything from outside Lean's core and this library (so any Mathlib name fails too).
- **Set apart:** tactic code (the pieces whose type is Lean's elaborator or `IO`, such as `try_moves` and the reflection behind it). It runs while Lean checks a proof and is never part of what a proof states or uses; it touches `Float` only inside Lean's own elaborator. It is counted in the check's output.
- **Known list:** a declaration that still reaches real numbers goes on `lean-library/tools/real_free_known.txt`, one Lean name a line, as a to-do. Anything else that reaches them fails the build, and a listed name that no longer reaches them fails too, so the list can only shrink.

## Audit (Dec 14, 2026)

2400 proof-language declarations checked; none reaches real numbers, `Float` or Mathlib. The known list is empty. 46 pieces of tactic code are set apart. The limits, areas, Γ and π moves are built on fractions and on numbers as shrinking fraction brackets, never on ℝ. Doc comments that name ℝ or a Mathlib lemma are documentation, not dependencies.

## Assumptions

The check sees what Lean records as used (`getUsedConstants` of each declaration's type and value). A name that only appears in a comment is not a dependency. The name test is by name parts and module, so a real-number type defined under some other name inside this library would not be caught; none exists today.

## Known vs new

Known: walking a declaration's dependencies to its axioms is what `#print axioms` does. New here: the same walk aimed at a type (real numbers) instead of at axioms, with a known list that can only shrink.

See also [CHOICE-FREE.md](CHOICE-FREE.md): the same kind of walk, run over the whole library, keeps new declarations free of `Classical.choice`.
