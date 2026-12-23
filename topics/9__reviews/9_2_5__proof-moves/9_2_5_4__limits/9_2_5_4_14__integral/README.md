# The integral: area under a curve (Dec 13, 2026)

**Tree [9.2.5.4.14-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_14__Integral.lean`

## What this is

The area under a curve, built as a number from fractions: step 1 of the five steps toward integrals and Gamma in
Root Composition Language (plan set Dec 13, 2026: put integrals and Gamma in the language, in five steps).
It serves the Lee–Yang bounds (stretch
bounds, Watson's lemma, Stirling, Beta moments). Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_14__Integral.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_14__Integral.lean),
core Lean only, no `sorry`.

## The picture

Cut [a, b] into 1, 2, 4, 8, … equal boxes. Add up width times the curve's height at each box's left edge: the left
sum. If the curve's slope is at most L, the curve can drift at most L times a box width inside a box, so the true
area is within L·(b − a)·w/2 of the left sum, w the box width. Halving the boxes halves that bar, so the brackets
close in on one number, the area.

To get its exact value, find a curve F that climbs like f: over a short stretch, F's rise is f's height times the
length, up to a square of the length. Then the boxes' rises add up to F(b) − F(a) (they telescope), and the left sum
is within M·(b − a)·w of it, which shrinks to nothing. So the area is F(b) − F(a).

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The area | `areaUnder` | for f with slope bound L on [a, b], the bracket whose step-n ends are the left sum over 2ⁿ boxes minus and plus L(b − a)w/2 |
| Halving moves the sum a little | `leftSum_succ_close` | the left sum at 2ⁿ⁺¹ boxes is within L(b − a)w/4 of the one at 2ⁿ boxes |
| Later sums stay inside | `leftSum_holds` | every left sum from step n on lies inside the area's step-n bracket |
| **yield area equal by antiderivative** (candidate move) | `yield_area_equal_by_antiderivative_of_fraction_curve` | if \|F y − F x − f x·(y − x)\| ≤ M(y − x)² on [a, b], the area under f is F(b) − F(a) |
| Area under x from 0 to 1 | `area_under_x_from_zero_to_one` | equals 1/2 (a staircase up the diagonal fills half the square, `two_leftSum_x_add_boxWidth`; no antiderivative, [page 9.2.5.9.1](../../9_2_5_9__core/9_2_5_9_1__area/README.md)) |
| Area under x² from 0 to 1 | `area_under_sq_from_zero_to_one` | equals 1/3 (F = x³/3) |

One argument for every curve with a slope bound, no case split. The boxes always halve, so the error bars shrink by
the same halving move that built e and π (`halving_to_zero`).

## What is still open (the next four steps)

- ~~**Step 2, the rules:** areas add, scale, keep order, and split at a point.~~ Done on [9.2.5.4.15](../9_2_5_4_15__integral-rules/README.md).
- ~~**Step 3, curves whose values are numbers** (e^(−t), powers t^(s−1)), not just fractions.~~ Done for e^(−t) on [9.2.5.4.16](../9_2_5_4_16__number-curves/README.md); powers come with Gamma.
- ~~**Step 4, out to infinity**, with a tail that shrinks like e^(−t).~~ Done Dec 13, 2026 on [9.2.5.4.17](../9_2_5_4_17__to-infinity/README.md).
- **Step 5, Gamma:** done for whole numbers Dec 13, 2026 on [9.2.5.4.18](../9_2_5_4_18__gamma/README.md): Γ(n + 1) = n! and Γ(n + 2) = (n + 1) Γ(n + 1). Fractional s, with the blow-up of t^(s−1) near 0, is open there.
  near 0 for s < 1 is a nameable shape change and gets its own step.

## Assumptions

- The curve f takes fractions to fractions and has a slope bound L on [a, b] (Lipschitz). Curves with no slope
  bound, such as t^(s−1) near 0 for s < 1, are not covered yet.
- Numbers are page 9.2.5.4's brackets of fractions; equality is page 9.2.5.4.3's. Nothing here is checked only
  numerically.

## Known vs new

- **Known:** the Riemann integral and Riemann sums; the fundamental theorem of calculus (Newton and Leibniz).
  Mathlib: `intervalIntegral`, `intervalIntegral.integral_eq_sub_of_hasDerivAt` (on the reals).
- **Reframed (ours):** the area built as a number by brackets of fractions in core Lean with no real-number type, slope
  bounds in place of continuity, and the fundamental theorem as a move that asks for a square-sized error. The
  discrete fundamental theorem by the operation is on [7.2.1](../../../../7__pure-math/7_2_1__calculus/). Not new
  math.

## Files

- [`Lean_9_2_5_4_14__Integral.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_14__Integral.lean): the theorems.
