# log as the area under 1/x (Dec 14, 2026)

**Tree [9.2.5.4.31-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_31__AreaLog.lean`

## What this is

log t read as the area under the curve 1/x, and shown equal to the series log of
[9.2.5.4.6](../9_2_5_4_6__log/README.md), so there is still one log. Brennan, Dec 14, 2026: "Build area log". Step 2
of his ask for t^s at every number s ([9.2.5.4.30](../9_2_5_4_30__power-of-a-number/README.md)). Status: working.
Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_31__AreaLog.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_31__AreaLog.lean),
core Lean only, no `sorry`.

## The picture

Draw 1/x. The area under it from 1 to t is log t. Two pictures carry everything:

- **Area equals series.** The series for log, read along z = (x − 1)/(x + 1), climbs at a rate just under 1/x, and the
  gap shrinks to nothing as more terms are kept. So the area and the series are the same number, for every pair of
  ends at once, with no cases.
- **Scaling.** Multiply the x-axis by c: each box under 1/x gets c times wider and c times shorter, so its area
  stays put. The area from c·a to c·b is the area from a to b, and that is log(xy) = log x + log y.

Brennan, Dec 14, 2026, on this route: "The more geometric proofs, the better." Where a choice comes up in this
line of work (e^(log t) = t, then Γ's integral for any s), the geometric route is the one to take.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The area under 1/x | `areaUnderReciprocal` | left sums of 1/x on [a, b], 0 < a ≤ b, as a number |
| Area equals series log | `yield_area_under_reciprocal_equal_log_rise` (candidate move) | area from a to b ≈ log b − log a |
| Scaling | `yield_equal_area_under_reciprocal_by_scaling_both_ends` (candidate move) | area from c·a to c·b ≈ area from a to b, c > 0 |
| log of a product | `yield_log_of_product_equal_sum_of_logs` (candidate move) | log(x·y) ≈ log x + log y, x, y > 0 |

## Assumptions

- a, b, c, x, y are fractions above 0 with a ≤ b; the area is the left-sum number of
  [9.2.5.4.14](../9_2_5_4_14__integral/README.md), and the chain rule is
  [9.2.5.4.20](../9_2_5_4_20__chain-rule/README.md).
- Open, the next step: e^(log t) = t, so t^1 = t. Then Γ's integral for any s.

## Known vs new

- **Known:** ln t = ∫₁ᵗ dx/x is the textbook definition of the natural log, and ln(xy) = ln x + ln y follows from
  the substitution x ↦ cx. Mathlib: `integral_inv_of_pos`, `integral_one_div_of_pos`,
  `intervalIntegral.integral_comp_mul_left`, `Real.log_mul`.
- **Reframed (ours):** on brackets of fractions in core Lean, with the series log and the area log proved equal
  rather than one taken as the definition. Not new math.

## Files

- [`Lean_9_2_5_4_31__AreaLog.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_31__AreaLog.lean): the theorems.
