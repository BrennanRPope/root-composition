# Negative powers t^(−p/q) (Dec 14, 2026)

**Tree [9.2.5.4.25-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_25__NegativePowers.lean`

## What this is

One over a number, and powers t^(−p/q) for a fraction t > 0: the second part of the bridge from Γ at fractions to its
usual form ∫₀^∞ t^(s−1) e^(−t) dt (Brennan, Dec 14, 2026: "Yes, build those"). The t-form needs t^(s−1), which for
s < 1 is a negative power. Status: working. Parent: [9.2.5.4 Limits](../README.md); follows
[9.2.5.4.24 Powers at fractions](../9_2_5_4_24__fraction-powers/README.md). Lean:
[`Lean_9_2_5_4_25__NegativePowers.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_25__NegativePowers.lean),
core Lean only, no `sorry`.

## The picture

If a number x sits between two fractions lo and hi, then 1/x sits between 1/hi and 1/lo: the cuts swap places. The
only danger is dividing by something near 0, so the bottom cut is held up to at least half of a known floor c > 0.
As x's cuts close, the cuts of 1/x close too, at most 2/c² times as slowly.

Every rule then comes from one fact: a number has only one inverse. If x·y = 1, then y = 1/x.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| One over a number | `invNum`, `mul_invNum` | for x ≥ c > 0, a number 1/x with x · (1/x) = 1 |
| One over a fraction (the shared facts in [OrderedFieldFacts](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__OrderedFieldFacts.lean), cited here since Dec 18, 2026) | `OrderedFieldFacts.inv_pos_of_pos`, `OrderedFieldFacts.mul_inv_cancel` | p > 0 gives 1/p > 0 and p · (1/p) = 1, the facts each cut of 1/x rests on. Picture: the rectangle of width p and height 1/p has area 1, and its height is above 0 |
| Only one inverse | `inv_unique`, `invNum_congr` | x · y = 1 gives y = 1/x; equal numbers, equal inverses |
| Products | `invNum_mul`, `ofRat_mul_le` | 1/(xy) = (1/x)(1/y) |
| Order | `invNum_anti`, `invNum_nonneg` | a bigger number has a smaller inverse |
| Powers rise | `powNum_le_powNum`, `rootNum_le_rootNum`, `fracPow_le_fracPow` | t^(p/q) rises with t |
| A floor | `powFloor`, `powFloor_le_fracPow` | t^(p/q) ≥ (t/(1+t))^p > 0 for t > 0 |
| t^(−p/q) | `fracPowNeg`, `fracPowNeg_mul_fracPow` | one over t^(p/q); t^(−p/q) · t^(p/q) = 1 |
| Rules | `fracPowNeg_depends_only_on_fraction`, `fracPowNeg_mul`, `fracPow_mul_fracPowNeg` | t^(−kp/kq) = t^(−p/q); t^(−a) t^(−b) = t^(−(a+b)); t^(a+b) t^(−b) = t^a |
| Falls | `fracPowNeg_anti` | t^(−p/q) falls as t rises |
| Exact at powers | `fracPow_of_power`, `fracPowNeg_of_power` | (u^q)^(p/q) = u^p and (u^q)^(−p/q) = 1/u^p for a fraction u |
| Check | `fracPowNeg_four_half_equal_half` | 4^(−1/2) = 1/2 |

## What is still open

- The t-form of Γ itself, which needs an area for heights that are numbers rising or falling (next pages).
- t^s = exp(s log t), which needs exp(log t) = t.

## Assumptions

- t is a fraction > 0 for negative powers (≥ 0 for positive ones); p ≥ 0 and q ≥ 1 are whole numbers.
- `invNum` takes a floor c > 0 with c ≤ x; any floor gives the same number (`invNum_congr`).

## Known vs new

- **Known:** all of it (inverses in an ordered field; rational exponents). Mathlib: `Real.rpow_neg`, `mul_inv`,
  `inv_le_inv_of_le`, `NNReal.rpow`.
- **Reframed (ours):** on brackets of fractions in core Lean. Not new math.

## Files

- [`Lean_9_2_5_4_25__NegativePowers.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_25__NegativePowers.lean): the theorems.
