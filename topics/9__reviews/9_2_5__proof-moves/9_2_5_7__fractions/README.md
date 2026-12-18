# Fractions without choice (Dec 18, 2026)

**Tree [9.2.5.7-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · Lean: `Lean_9_2_5_7__Fraction.lean`

## What this is

Fractions built so that no proof about them leans on `Classical.choice`, as step 3 of the plan on
[docs/CHOICE-FREE.md](../../../../docs/CHOICE-FREE.md). Brennan, Dec 17, 2026: "I want everything in root composition
to be constructive, and not reliant on choice. That needs to be the new bar." Status: working; the fractions are
built and checked, and the brackets of page [9.2.5.4](../9_2_5_4__limits/README.md) have not moved onto them yet.
Parent: [9.2.5 Proof moves](../README.md). Lean:
[`Lean_9_2_5_7__Fraction.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_7__Fraction.lean), core
Lean only.

## The picture

A fraction is a top over a positive bottom. Many pairs name the same fraction: 1/2, 2/4 and 3/6 all do, because they
cross-multiply alike (1·4 = 2·2). Core Lean's fractions keep one pair per fraction, the one in lowest terms, and the
proofs that addition and multiplication land back in lowest terms use the greatest common divisor, whose lemmas reach
`Classical.choice`. So every page that adds two core fractions reaches choice.

Here every pair is allowed, and pairs that cross-multiply alike are glued into one fraction (Lean's quotient). Lowest
terms are never needed for anything to be true; reducing can come back later as a speed step proved on its own. Every
law then comes down to a law of whole numbers, and core Lean's whole-number laws use only `propext`. The ring
identities after cross-multiplying are done by the choice-free ring prover `constructive_ring` (page 9.2.5).

## What is proved

- `Fraction` with addition, multiplication, negation, subtraction, inverse (0 goes to 0, as in core Lean), division
  and whole-number powers; ≤, < and = are all decidable, so `decide` and `#eval` work.
- The commutative ring laws, given as a `Lean.Grind.CommRing` instance, so `constructive_ring` proves ring identities
  of fractions directly; `fraction_ring` proves a fraction identity from pairs.
- Order: reflexive, transitive, total, antisymmetric; < as ≤ and not ≥; adding keeps the order; products of
  nonnegatives are nonnegative.
- A field and an ordered field in core Lean's own terms (Dec 18, 2026): the inverse undoes multiplication away from 0,
  undoing the inverse gives the fraction back, powers by integers of either sign, and the instances
  `Lean.Grind.Field`, `Std.IsLinearOrder`, `Std.LawfulOrderLT`, `Lean.Grind.OrderedAdd` and `Lean.Grind.OrderedRing`.
- So the choice-free linear-arithmetic prover `constructive_linarith` (page 9.2.5, section 7 of its prover) works on
  fractions: from `x ≤ ε / 2` and `0 < ε` it proves `x < ε`, clearing the number denominators itself.
- The everyday facts the number pages use about core fractions (`Rat.le_trans`, `Rat.mul_nonneg`, `Rat.inv_pos`, and
  about forty more) hold on these fractions under the same names, from
  [`OrderedFieldFacts`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__OrderedFieldFacts.lean), which
  proves them once for any ordered field in core Lean's classes, without choice.
- Whole numbers unbounded, the Archimedean property (Dec 18, 2026): `ceilNat` gives a whole number at or above each fraction (the top divided by the bottom,
  rounded up; 7/2 goes to 4, every negative fraction to 0), so the limit pages' generic facts apply to these fractions.
  The worked values of the limit pages (e to seven places, exp, log, cos and sin to four or six places, the areas 1/2
  under x and 1/3 under x² on [0, 1]) are now stated on these fractions and checked by `decide +kernel`.
- Every declaration of the page is free of `Classical.choice` (checked on every build by `#check_choice_free`).

## Next

The brackets and the constructive reals moved onto these fractions, page by page, with `constructive_linarith` and
`constructive_ring` taking the steps `grind` does now; the few facts about core `Rat` itself (`Rat.num`, `mkRat`) get
fraction versions as the pages need them (`Rat.ceil`'s is `ceilNat`).

## Assumptions

None beyond core Lean's whole numbers. The inverse of 0 is set to 0, a convention (as in core Lean and Mathlib), not a
claim; it is also what core Lean's field class asks for.

## Known vs new

Known: the fractions as pairs of integers modulo cross-multiplication is the standard construction of ℚ (the field of
fractions of ℤ); constructive mathematics works with fractions this way (Bishop 1967). New here: only that the whole
layer is checked free of choice on every build.
