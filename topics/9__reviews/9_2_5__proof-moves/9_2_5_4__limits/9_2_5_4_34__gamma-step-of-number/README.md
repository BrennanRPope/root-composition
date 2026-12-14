# Γ(s + 1) = s·Γ(s) for every number s > 0 (Dec 14, 2026)

**Tree [9.2.5.4.34-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_34__GammaStepOfNumber.lean`

## What this is

Γ one step up is s times Γ, for every number s above 0, with Γ the area out to infinity built on
[9.2.5.4.33](../9_2_5_4_33__gamma-of-number/README.md). Brennan's ask, Dec 14, 2026: "Prove Γ(s+1) = sΓ(s)".
Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_34__GammaStepOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_34__GammaStepOfNumber.lean),
core Lean only, no `sorry`.

## The picture

One region, cut two ways. Take the curve through the points (u, v) = (t^s, e^(−t)) as t runs from a to b.

- **Cut across** (along t) and you add up t^s·e^(−t): Γ(s + 1)'s height.
- **Cut down** (along u) and you add up s·t^(s−1)·e^(−t): s times Γ(s)'s height.
- **The difference** is only the two corner rectangles a^s·e^(−a) and b^s·e^(−b).
- **On one small piece [x, y]** the rise of t^s is between s·x^s·(y − x)/y and s·y^s·(y − x)/x (log as area under
  1/t, [9.2.5.4.31](../9_2_5_4_31__area-log/README.md)), and the drop of e^(−t) is between e^(−y)·(y − x) and
  e^(−x)·(y − x) (e above its tangent line). So the two cuts differ by at most a thin strip.
- **The strips stack** along an even grid into one box of width w. Since w can be as small as we like, the two cuts
  agree exactly on every [a, b].
- **Out to both ends** the corners vanish: near 0 the corner is at most 32/σ² · 1/(j + 1), far out at most
  (K + 1)!/(j + 1). So Γ(s + 1) = s·Γ(s).

One argument for every s > 0, with no split at s = 1 and no case by case.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Strips stack | `yield_successive_cross_product_sum_at_most_twice_end_product` (candidate move) | Σ (r(i+1)f(i) − r(i)f(i+1)) ≤ 2·r(k)·f(0) for rising r, falling f |
| By parts, any curves | `ByPartsCurves.yield_area_by_parts` (candidate move; was yield power times exp area by parts, generalized in Brennan's move review, Dec 14, 2026: "Generalize it") | for U rising, V falling with rates c·R₁F₁ and R₂F₂ (rising × falling, the fields of `ByPartsCurves`): ∫ U·(−V') = c·∫ R₁F₁·V + U(a)V(a) − U(b)V(b) |
| By parts for Γ | `yield_area_by_parts_of_power_times_exp` (setting, built from `powerTimesExp`) | ∫ t^s e^(−t) = s·∫ t^(s−1) e^(−t) + a^s e^(−a) − b^s e^(−b) |
| Two boxes | `rising_falling_area_between_corner_boxes` | the two-sided form of the corner box, a helper |
| One piece | `ByPartsCurves.piece_gap`; for Γ the rate fields come from `pow_rise_ge`, `pow_rise_le`, `exp_drop_ge`, `exp_drop_le` | the two cuts differ by at most one strip |
| Gap is 0 | `ByPartsCurves.gapOn_whole_equal_zero` | the gap on [a, b] is within (b − a)/(N + 1) times one box, for every N |
| Step on [a, b] | `gammaPiece_succ_equal` | Γ(s + 1)'s piece ≈ s·Γ(s)'s piece + the two corners |
| Corners vanish | `inner_corner_le`, `outer_corner_le` | corner at 2^(−(j+1)) ≤ 32/σ²/(j+1); at j + 1 ≤ (K+1)!/(j+1) |
| Γ(s + 1) = s·Γ(s) | `gamma_of_number_add_one_equal_mul` | the step out to infinity, for every s ≥ σ > 0 |

## Assumptions

- s is a number (a bracket) at or above a fraction σ > 0; K is a whole number at or above s. Γ is
  [9.2.5.4.33](../9_2_5_4_33__gamma-of-number/README.md)'s `gammaOfNumber`, which does not depend on σ.
- t^s is [9.2.5.4.30](../9_2_5_4_30__power-of-a-number/README.md)'s e^(s·log t); log is the area under 1/t.
- Nothing is checked only numerically.

## Known vs new

- **Known:** Γ(s + 1) = s·Γ(s) by integration by parts is textbook (Euler). Mathlib: `Real.Gamma_add_one`,
  `intervalIntegral.integral_mul_deriv_eq_deriv_mul`; summation by parts `Finset.sum_range_by_parts`.
- **Earlier here:** [9.2.5.4.22](../9_2_5_4_22__gamma-step/README.md) proves the same step for fractions s = p/q,
  through antiderivatives. This page covers every number s and needs no antiderivative.
- **Reframed (ours):** proved on brackets of fractions in core Lean as one region cut two ways, with the strips
  between the cuts stacked into one box, and no derivative taken. Not new math.

## Files

- [`Lean_9_2_5_4_34__GammaStepOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_34__GammaStepOfNumber.lean): the theorems.
