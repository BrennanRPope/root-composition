# Linters on the core Lean library

**What this is.** The extra checks that run on the core library (both packages, `lean-library/` and `lean-causal-composition/`, core Lean, no Mathlib) beyond Lean's default warnings. One of them, repeated facts, fails the build; the rest are warnings only. Each one ties to a standing project rule ([DECISIONS.md](DECISIONS.md)). Status: on, every push (Dec 17, 2026). Parent: [What CI checks](CI-COVERAGE.md); the checks live in [tools/build_package.sh](../tools/build_package.sh), [lean-library/LibraryChecks.lean](../lean-library/LibraryChecks.lean), each package's Check.lean and [lean-library/tools/batteries_lint.sh](../lean-library/tools/batteries_lint.sh).

## Why they are on (Dec 17, 2026)

Four linters were recommended for the core library after a survey of what it could use, and all four were switched on (Dec 17, 2026). They came on as warnings only. One of them, identical statements, became the check for repeated facts below on Dec 25, 2026.

## Repeated facts: the one check that fails the build (Dec 25, 2026)

`#check_no_repeated_facts` in each package's Check.lean fails when a theorem says what an earlier one already says: the
same statement with its variables renamed or put in another order. Most were short proofs that only pointed to the earlier
fact. It serves the rule of one proof per fact (Dec 14), and it replaces the older identical-statements warning, which saw
only statements that were the same term and never failed.

- **When it fails,** it names both theorems. Drop the new one and cite the earlier fact in its place.
- **Older repeats** are listed in each package's `tools/repeated_facts_known.txt`, so they don't fail. The lists only
  shrink: once a repeat is dropped, its line has to go too. What each one repeats is in `build/repeated-facts.tsv`.
- **Dropping one:** cite the fact that stays wherever the repeat was used, and add a row to
  [repeats.tsv](naming/repeats.tsv) that names both. With that row and the review's word the change needs no second yes
  ([REVIEW.md](REVIEW.md#a-repeat-that-is-taken-out)).
- **Not repeats:** a special case, and the same equation turned round. A special case fixes a variable (dial 2 where the
  earlier fact has any dial, or the whole numbers alone where it has any ring) or makes two variables one.
- **Still repeats:** the same sentence with only more asked of it: a hypothesis added, or a narrower kind of number (any
  field where the earlier fact has any ring). Nothing is fixed, so the earlier fact can be cited just as it is.
- **Which one is earlier,** when neither cites the other: the one in the other package, in an imported file or higher up in
  the same file. Between files that don't import each other, the one whose file name comes first.
- **Not caught:** two proofs of one fact where neither cites the other and the statements are not the same term.

Its own tests are in `lean-library/FusedAlgebraTest/LibraryChecks.lean`.

## What is checked, as warnings

| Check | Where | Rule it serves | Flagged on Dec 17, 2026 |
|---|---|---|---|
| Proof tidiness: a proof step that never runs, a decidability input the statement never uses, a namespace repeated in a name | Core Lean's extra linters `linter.extra.unreachableTactic`, `unusedDecidableInType`, `dupNamespace`, switched on in lean-library/lakefile.toml | Elegance (Dec 9); unique, precise names (Dec 11) | 34, 13 and 1 |
| Unused inputs: a theorem or definition that takes an argument it never uses | Batteries' `unusedArguments`, run by `tools/batteries_lint.sh` after the build | Clean move interfaces: name, inputs, return value (Dec 11) | 26 (3 in Root Composition Language) |
| Move and field docs: each move in [move-labels.tsv](move-labels.tsv) and each field in [fields.tsv](fields.tsv) has a doc comment with a plain-words part ("Plain words:", "In plain words:" or "Layman's:") and a formal part ("Formal:" or "Formally:"); a field passes on its own doc comment or its structure's | `#check_move_docs` in Check.lean | A layman's and a formal explanation for every move (Dec 11) | 0 moves; 11 fields |
| Recipes read their core move: each recipe in [move-labels.tsv](move-labels.tsv) names the core move it comes from, and its proof should use it, directly or through its lemmas | `#check_recipes` in Check.lean | The proof language rests on the expression language (Dec 23) | added Dec 23, 2026 |
| Empty theorems: a theorem that asks for a fraction or whole number with a stated one-variable equation that none satisfies (t² = 1 − t, say), so it is true and says nothing | `tools/empty_theorems.py`, run by `tools/precheck.py`; not yet a CI step | A result must say something; honest claims | added Dec 22, 2026: 7 found, all fixed |

The counts are the first run's and will change as the library does; the build log has the current ones.

On Dec 17, 2026, the proof-tidiness, unused-input and doc warnings were cleared: every step that never ran was removed, unused inputs were dropped (or the instance marked `omit` where a section supplies it), `MultAdd.Toric.P2.P2` became `CircleOp.Toric.P2.Point` (the old name stays as a deprecated alias), and the eleven fields got plain-words and formal docs. Later the same day the identical-statement groups were merged: 135 of the 136 now have one proof each (185 copies removed, each leaving a one-line note naming the copy kept, and every reference moved to it). The last group, `NoSharedZero.rezero_is_mult` (C119) and `OwnZeroTick.tick_from_rest` (C121), was then merged: C121 now cites C119's proof (logged in [AXIOM-CHANGELOG.md](AXIOM-CHANGELOG.md)). All four checks now report nothing on the core library.

On Dec 22, 2026, a review found seven theorems over the fractions whose starting number is no fraction (√5, √2, i and the root of t³ + t² + t = 1). They now hold over any field or commutative ring, each with a witness theorem beside it, and `empty_theorems.py` reports any new one. The test is exact, so it gives no false alarms, but it reads one-variable equations only: hypotheses in two or more variables, or that clash only with each other, still need a reader.

## Why these and not others

Measured on a full build on Dec 17, 2026 before turning anything on. Left off:

- **Lean's doc linter on everything** (`linter.missingDocs`, Batteries' `docBlame`): 1,041 and about 4,300 warnings, nearly all on helper lemmas and examples. Every move was already documented, so the move-doc check above covers the rule without the noise.
- **Unused names inside tactic proofs** (`linter.unusedVariables.analyzeTactics`): 277 warnings, all cosmetic.
- **Redundant `<;>`** (`linter.extra.unnecessarySeqFocus`): 80 warnings, cosmetic.
- **Mathlib's style linters** (line length, file headers and so on): they live in Mathlib, which the core library may not use.
- Batteries' other environment linters (simp normal form, instance checks, tautologies) found nothing.

No standard linter checks names for precision or collisions; the repo's own name checks stay as they are.

## No real numbers, no Mathlib

The Lean linters are part of core Lean. Batteries needs only core Lean (no Mathlib, no real numbers), and the library never imports it: `batteries_lint.sh` builds it into `lean-library/build/batteries` and imports it only from a throwaway lint file, so the [no-real-numbers check](REAL-FREE.md) on Root Composition Language is unaffected. If Batteries has no release for the pinned Lean version yet, the script says so and skips.

## Running them

`bash lean-causal-composition/build.sh` builds both packages and prints the first three kinds of warning as it goes; then `bash lean-library/tools/batteries_lint.sh` lists the unused arguments. Both exit 0 on warnings; the build fails on a new repeated fact.
