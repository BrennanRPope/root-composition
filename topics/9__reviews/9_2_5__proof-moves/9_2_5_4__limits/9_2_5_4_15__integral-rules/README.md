# The rules of the integral (Dec 13, 2026)

**Tree [9.2.5.4.15-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_15__IntegralRules.lean`

## What this is

Step 2 of the five steps toward integrals and Gamma in Root Composition Language
(plan set Dec 13, 2026): areas add, scale, keep order, and split at any point. Status: working. Parent:
[9.2.5.4 Limits](../README.md); builds on [9.2.5.4.14 The integral](../9_2_5_4_14__integral/README.md). Lean:
[`Lean_9_2_5_4_15__IntegralRules.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_15__IntegralRules.lean),
core Lean only, no `sorry`.

## The picture

Adding, scaling and order are immediate: the left sum of f + g is the left sum of f plus that of g, so at every
step one fraction sits inside both brackets.

Splitting at b is composition. The area under a curve is a field of the curve's record
([9.2.5.9.1.1](../../9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_1__curved-edges/README.md)), and the record from a to c is the
record from a to b composed with the record from b to c. Composing makes one rectangle, the rise up to b by the width after
b, and that is the floor the second area stands on. One argument for every b, no case split and no estimate.

Until Dec 23, 2026 the split had an estimate of its own: a fine even grid with an edge near b, and bounds for cutting its
boxes smaller and for moving an end. Those lemmas are still in the file, marked in the table; nothing uses them now. The page
holds in any ordered field with whole numbers above every element (our fractions of page 9.2.5.7, or core's `Rat`) and is
proved without `Classical.choice` (docs/CHOICE-FREE.md).

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| **yield equal area of sum and sum of areas** (candidate) | `yield_equal_area_of_sum_and_sum_of_areas_of_fraction_curves` | area under f + g = area under f + area under g |
| **yield equal area of scaled curve and scaled area** (candidate) | `yield_equal_area_of_scaled_curve_and_scaled_area_of_fraction_curve` | area under c·f = c × area under f, for any fraction c |
| **yield area monotone in curve** (candidate) | `yield_area_monotone_in_curve_of_fraction_curves` | f ≤ g on [a, b] gives area under f ≤ area under g |
| **yield equal area and sum of areas split at point** (candidate) | `yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve` | area from a to c = area from a to b + area from b to c |
| The slope bound doesn't matter | `area_independent_of_slope_bound` | two slope bounds give the same area |
| Finer boxes move a sum a little (no longer used) | `boxSum_refine_close` | cutting each of K boxes of width w into J moves the sum by at most L·K·w² |
| Any even grid is near the left sums (no longer used) | `leftSum_near_boxSum` | K boxes of width w filling [a, b] are within L(b − a)(width at step n + w) of the left sum |
| Moving the ends moves the sums a little (no longer used) | `leftSum_move_ends` | ends moved by at most d move the left sums by at most d·(2B + 3L(length)) |
| A grid edge near any point (no longer used) | `exists_grid_edge_near` | some edge of the 2ʲ boxes on [a, c] is at most b and within one box of it |

## What is still open (the next three steps)

- ~~**Step 3, curves whose values are numbers** (e^(−t), powers t^(s−1)), not just fractions.~~ Done for e^(−t) on [9.2.5.4.16](../9_2_5_4_16__number-curves/README.md); powers come with Gamma.
- ~~**Step 4, out to infinity**, with a tail that shrinks like e^(−t).~~ Done Dec 13, 2026 on [9.2.5.4.17](../9_2_5_4_17__to-infinity/README.md).
- **Step 5, Gamma:** done for whole numbers Dec 13, 2026 on [9.2.5.4.18](../9_2_5_4_18__gamma/README.md): Γ(n + 1) = n! and Γ(n + 2) = (n + 1) Γ(n + 1). Fractional s, with the blow-up of t^(s−1) near 0, is open there.

## Assumptions

- Curves take fractions to fractions (in any ordered field with whole numbers above every element) and have a slope
  bound on the interval, as on page 9.2.5.4.14. Nothing here is
  checked only numerically.

## Known vs new

- **Known:** the Riemann integral is linear, keeps order and adds over adjacent intervals. Mathlib:
  `intervalIntegral.integral_add`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on`,
  `intervalIntegral.integral_add_adjacent_intervals`.
- **Reframed (ours):** the route on brackets in core Lean, and the split read off the composition of two records. Not new math.

## Files

- [`Lean_9_2_5_4_15__IntegralRules.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_15__IntegralRules.lean): the theorems.
