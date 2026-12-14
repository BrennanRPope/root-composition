# Curves whose values are numbers (Dec 13, 2026)

**Tree [9.2.5.4.16-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_16__NumberCurves.lean`

## What this is

Step 3 of the five steps toward integrals and Gamma in Root Composition Language (Brennan, Dec 13, 2026: "Yes build
those 5 steps"): the area under a curve whose heights are numbers, like e^(−t), not just fractions. First check:
∫₀^X e^(−t) dt = 1 − e^(−X) for every fraction X ≥ 0. Status: working. Parent: [9.2.5.4 Limits](../README.md);
builds on [9.2.5.4.14 The integral](../9_2_5_4_14__integral/README.md) and
[9.2.5.4.15 The rules](../9_2_5_4_15__integral-rules/README.md). Lean:
[`Lean_9_2_5_4_16__NumberCurves.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_16__NumberCurves.lean),
core Lean only, no `sorry`.

## The picture

A curve with number heights is held as a run of fraction curves that close in on it: one slope bound for all of
them, and a gap that at least halves at every step. At each point the heights close in on a number (the value); the
areas close in on a number too (the area). Curve k's left sum is off from its own area by the error bar, and its
area is off from the true area by at most the gap times the length. Both halve, so the area's cuts close.

To find the area, give each fraction curve an antiderivative. If the antiderivatives' rises from a to b close in on
a number Y, the area is Y. For e^(−t), curve k is a partial sum of the series, a polynomial, and its antiderivative
is minus the next partial sum. The rises are 1 − (partial sum at −X), which close in on 1 − e^(−X). One argument
for every curve and every X, no case split.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| A number curve | `NumberCurve`, `NumberCurve.value`, `NumberCurve.value_holds` | fraction curves with one slope bound and a halving gap; the number at each point |
| Its area | `NumberCurve.area`, `NumberCurve.area_cut`, `NumberCurve.area_holds`, `leftSum_close` | the number the left sums close in on, with the gap carried along |
| **yield area equal by antiderivative** (candidate; was yield area of number curve equal by antiderivatives, merged with the fraction-curve form in Brennan's move review, Dec 14, 2026) | `yield_area_equal_by_antiderivative` | antiderivatives for each fraction curve whose rises close in on Y give area = Y |
| e^(−t) as a number curve | `expNegCurve`, `expSumCeiling`, `expSum_succ_close`, `expSum_close_by_ceiling`, `expSum_gap_within` | the partial sums of e^(−t)'s series, no steeper than e^X's sums, settled past the start |
| Its value is e^(−t) | `expNegCurve_value_equal_exp` | at each t in [0, X] the curve's number is e^(−t) |
| Terms and sums bend slowly | `secondCoef`, `expTerm_second_close`, `expSum_second_close` | the second-order bound that makes −(next partial sum) an antiderivative |
| **∫₀^X e^(−t) dt = 1 − e^(−X)** | `area_under_exp_neg_from_zero` | for every fraction X ≥ 0 |

Moved here for reuse (no change in content): the number from cuts that never cross (`runMax`, `runMin`,
`ofConsistentCuts`) now sits on [9.2.5.4.3 Equality](../9_2_5_4_3__equality/README.md), and the window and term
bounds (`mul_within`, `sign_within`, `expTerm_le_of_le`, `expTerm_within`, `expTerm_succ_close`) on
[9.2.5.4.4 Series product](../9_2_5_4_4__series-product/README.md); both came from
[9.2.5.4.10 cos of a number](../9_2_5_4_10__cos-of-a-number/README.md).

## What is still open (the next two steps)

- ~~**Step 4, out to infinity**, with a tail that shrinks like e^(−t).~~ Done Dec 13, 2026 on [9.2.5.4.17](../9_2_5_4_17__to-infinity/README.md): ∫₀^∞ e^(−t) dt = 1.
- **Step 5, Gamma:** done for whole numbers Dec 13, 2026 on [9.2.5.4.18](../9_2_5_4_18__gamma/README.md): Γ(n + 1) = n! and Γ(n + 2) = (n + 1) Γ(n + 1). Fractional s, with the blow-up of t^(s−1) near 0, is open there.
  number curve; the blow-up of t^(s−1) near 0 for s < 1 is its own later step.

## Assumptions

- The interval's ends are fractions; X ≥ 0. A number curve comes with its rate (one slope bound, a gap that halves);
  the move needs, for each fraction curve, an antiderivative with a second-order bound. Nothing here is checked only
  numerically.

## Known vs new

- **Known:** the integral of a uniform limit of Lipschitz functions is the limit of the integrals, and
  ∫₀^X e^(−t) dt = 1 − e^(−X). Mathlib: `intervalIntegral.integral_exp`, `integral_exp_neg_Ioi` (on ℝ).
- **Reframed (ours):** the route on brackets of fractions in core Lean, with every rate written down. Not new math.

## Files

- [`Lean_9_2_5_4_16__NumberCurves.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_16__NumberCurves.lean): the theorems.
