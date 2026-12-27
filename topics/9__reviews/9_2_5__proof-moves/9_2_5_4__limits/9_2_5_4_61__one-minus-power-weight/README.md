# The weight (1 − xᵖ)ᵃ has a cosine area with zeros only on the line (Dec 27, 2026)

**Tree [9.2.5.4.61-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_61__OneMinusPowerWeight.lean`

## What this is

For every constructive real p ≥ 1 and every a from 0 to 1, the area under (1 − xᵖ)ᵃ·cos(zx) on [0, 1] is zero only at real z. This is
the weight of one coordinate of a point spread evenly over the ball |x₁|ᵖ + … + |xₙ|ᵖ ≤ 1, with a = (n − 1)/p, so it is the part a ≤ 1
of the Lee–Yang question on [2.2.5](../../../../2__shapes/2_2_5__shape-dial-survey/README.md), whose Mathlib file still takes a cited theorem for it. Joining the two is future work. Status: working; proved in Lean. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_61__OneMinusPowerWeight.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_61__OneMinusPowerWeight.lean), core Lean only, no `sorry`, no choice, no real-number type.

## The picture

![Left: five weights falling and bending down. Right: twice the area over the floor, at its smallest](figures/one-minus-power-weight.png)

Each weight starts at 1, falls to 0 and bends down (left), which is all [9.2.5.4.60](../9_2_5_4_60__cosine-area-off-the-line/README.md) asks for. Twice the area of each shares one floor, v(1 − e^(−v))/|z|²,
and the straight line p = a = 1 comes closest to it (right).

One fact does the bending twice, the weighted mean of page [9.2.5.4.57](../9_2_5_4_57__exp-of-complex/README.md):

| Step | Equation | Shape |
|---|---|---|
| xᵖ bends up | xᵖ + (p − 1)·mᵖ ≥ p·mᵖ⁻¹·x | the curve is above its tangent line at m, because p ≥ 1 |
| Tᵃ bends down | Tᵃ ≤ (1 − a)·Mᵃ + a·Mᵃ⁻¹·T | the curve is below its tangent line at M, because a ≤ 1 |
| put T = 1 − xᵖ | 2W(m) ≥ W(m − d) + W(m + d) | both outer heights are under the tangent, and their mean under the middle |

There is one argument for the whole range of p and a. At the end points x = 0 and x = 1, where a height is 0 and has no log, each
tangent line is checked directly.

**What it would take for a above 1.** With p > 1 the weight then bends up near x = 1 (the printout has p = a = 2), so page 9.2.5.4.60
doesn't apply. The zeros need not leave the line there; page 2.2.5 has a hand proof for part of that range.

## What is proved

| Piece | Lean | What it says |
|---|---|---|
| xᵖ above its tangent | `power_lies_above_its_tangent_line` | the first row, for x ≥ 0 and m > 0 |
| xᵖ bends up | `power_bends_up` | xᵖ + (x + 2d)ᵖ ≥ 2(x + d)ᵖ |
| The weight under its tangent | `weight_lies_below_its_tangent_line` | the second row |
| The weight bends down | `one_minus_power_to_a_power_bends_down` | the third row |
| The floor | `cosine_area_of_one_minus_power_weight_off_the_line_at_least_a_margin` | \|z\|⁴·\|2·area\|² ≥ (v(1 − e^(−v)))² |
| Zeros only on the line | `cosine_area_of_one_minus_power_weight_is_zero_only_on_the_line` | area = 0 at z = u − iv with v ≥ 0 gives v = 0 |

## Assumptions

- p and a are constructive reals with p ≥ 1 and 0 ≤ a ≤ 1; x runs over the fractions in [0, 1], which is enough for box areas.
- At a = 0 the height at x = 1 is set to 0, which changes no area.
- v ≥ 0 in Lean. The cosine is even, so the area is the same at z and −z; that last step is not stated in Lean.
- That a coordinate of a point in the ball has this weight is a separate, known fact, and is not proved here.

## Known vs new

- **Known:** the zeros of this family are real for a ≤ 1 by Pólya's theorem of 1918 (page
  [9.2.5.4.60](../9_2_5_4_60__cosine-area-off-the-line/README.md) says which form). Proposition 7.1 of
  [arXiv 2110.01885](https://arxiv.org/abs/2110.01885) applies it to this family for a > 0, the straight line p = a = 1 left out,
  and finds one zero strictly between kπ and (k + 1)π for each k ≥ 1. Also known: Bernoulli's
  inequality for real powers.
- **Reframed:** proved from the library's own pieces, for constructive reals p and a, with no cited theorem and no choice.
- **Unsure:** the shared floor, as on page [9.2.5.4.60](../9_2_5_4_60__cosine-area-off-the-line/README.md).

## Files

- [`Lean_9_2_5_4_61__OneMinusPowerWeight.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_61__OneMinusPowerWeight.lean): the theorems; worked values in
  [`FusedAlgebraTest`](../../../../../lean-library/FusedAlgebraTest/Lean_9_2_5_4_61__OneMinusPowerWeight.lean).
- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt): the picture and the checks on a grid.
