# Lean wrappers: Lean's most-called facts in RCL's words (Dec 13, 2026)

**Tree [9.2.5.5-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · Lean: `Lean_9_2_5_5__LeanWrappers.lean`

## What this is

Six moves that give the Lean facts the proof language calls most often names in Root Composition Language's own
family (yield, view as), so a proof reads in one voice. Brennan, Dec 13, 2026: "we got rid of a lot of the functions
that were thin veneers, but I think we should consider wrapping some of the lean functions so our language is
consistent". Status: working. Parent: [9.2.5 Proof moves](../README.md). Lean:
[`Lean_9_2_5_5__LeanWrappers.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_5__LeanWrappers.lean),
core Lean only, no `sorry`.

## The picture

Picture every proof in the language as a list of steps, and count how often each Lean name turns up as a step. A
handful of facts that any maths student knows (a product of positives is positive, multiplying by something positive
keeps an order, a number times its inverse is 1) came up more than 300 times under Lean's own names, like
`Rat.mul_le_mul_of_nonneg_left`. Those are the ones wrapped here. Names that only Lean uses (list bookkeeping, proof
by contradiction, the tactics `grind`, `simp`, `omega`) stay Lean's, because they aren't maths a reader names.

## How the names were picked

By use, not by going back over the 39 moves dropped on Dec 12 (Brennan's "Yes" to that plan). A count of the Lean
names called in the 51 proof-language files (Dec 13, 2026, comments left out) gave the list; the most-called maths
facts were proposed with RCL names and reviewed with him one at a time, a plain picture first (12:21 to 12:29 AM CT):

| Move | Settings | Covers (with the setting for each) | His word |
|---|---|---|---|
| yield product keeps sign above zero | strictness: weak (≥ 0) or strict (> 0); power form `_power` | `Rat.mul_nonneg` (weak), `Rat.mul_pos` (strict), `Rat.pow_nonneg` (weak, power), `Rat.pow_pos` (strict, power) | "These seem like a very similar job", "Maybe one function for both?", then "Sounds good" |
| yield product monotone in one input | strictness; which input (first or second) | `Rat.mul_le_mul_of_nonneg_left` (weak, second), `_right` (weak, first), `Rat.mul_lt_mul_of_pos_left` (strict, second), `_right` (strict, first) | "Approve" |
| yield weak bound from strict bound | none | `Rat.le_of_lt`, `Int.le_of_lt` (any order) | "Approve" |
| view as power with one factor split off | none | `Rat.pow_succ`, `Nat.pow_succ`, `Lean.Grind.Semiring.pow_succ` | "Approve" (`pow_zero` stays Lean's) |
| yield equal one from product with inverse | which input holds the inverse | `Rat.inv_mul_cancel` (first), `Rat.mul_inv_cancel` and `Lean.Grind.Field.mul_inv_cancel` (second) | "Approve" |
| yield inverse keeps sign above zero | strictness | `Lean.Grind.Field.IsOrdered.inv_nonneg_iff` (weak), `Rat.inv_pos` (strict) | "Own move" (kept apart from the product move) |

Each merge is the same action on a different setting, which his Mathlib rule allows (Dec 11: "if it's the same action
just with a different object, that's okay. That's actually probably preferred"); no move does two actions. A sum keeps
its sign too, but adding is a different action, so it is not folded into the product move. Every move's doc comment
gives a plain-words explanation and a formal one, and names the Lean lemmas it covers with their settings and the
Mathlib names.

## What changed in the proofs

337 call sites in 31 proof-language files now use the six moves instead of Lean's names (the switch was mechanical:
the same proof, a new name for the step). A few spots needed one line saying which form the setting stands for, where
Lean's rewriting can't see through a setting on its own. The live use counts are in the register on
[9.2.5](../README.md). Lean's names stay in files outside the proof language, and `Int.mul_le_mul_of_nonneg_left` (two
uses, on whole numbers) stays Lean's.

## Assumptions

None beyond core Lean 4's own lemmas: each move is proved by the lemma it wraps. The moves are on fractions (`Rat`),
except view as power with one factor split off (any semiring), yield weak bound from strict bound (any lawful order)
and yield equal one from product with inverse (any field Lean's `grind` knows). Nothing here is checked only
numerically.

## Known vs new

All known math, under new names. Each move is a thin veneer over the Lean lemmas listed above, kept because its name
fits Root Composition Language's family and reads better in a proof (the Dec 11 rule on Mathlib). Mathlib's names:
`mul_nonneg`, `mul_pos`, `pow_nonneg`, `pow_pos`, `mul_le_mul_of_nonneg_left`/`_right`,
`mul_lt_mul_of_pos_left`/`_right`, `le_of_lt`, `pow_succ`, `mul_inv_cancel₀`, `inv_mul_cancel₀`, `inv_nonneg`,
`inv_pos`. Nothing new.

## Files

- [`Lean_9_2_5_5__LeanWrappers.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_5__LeanWrappers.lean): the six moves and their settings.
- The register entries and checked examples are in `Lean_9_2_5__MoveExamples.lean`, at the end.
