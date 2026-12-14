# Area by substitution, and the angle area from 0 to 1 is π/4 (Dec 14, 2026)

**Tree [9.2.5.4.36-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_36__AreaBySubstitution.lean`

## What this is

Step 2 of 5 toward Γ(1/2)² = π (Brennan's ask, Dec 14, 2026: "Start Γ(1/2)² = π"). A new candidate move, yield
equal area by substitution, and with it: turning keeps the angle area, and the area under 1/(1 + s²) from 0 to 1
is π/4, with π the number from Machin's brackets ([9.2.5.4.7](../9_2_5_4_7__pi/README.md)). Builds on step 1,
[9.2.5.4.35](../9_2_5_4_35__angle-area/README.md). Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_36__AreaBySubstitution.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_36__AreaBySubstitution.lean), core Lean only, no `sorry`.

## The picture

![Each turn carries a stretch onto one of equal area; the rays add up to π/4](figures/turned-areas.png)

- **Bend the line.** A rising map g carries a short piece [u, u + w] onto [g u, g(u + w)], about g'(u)·w long.
  The area under f over the bent pieces, height f(g u) times length g'(u)·w, adds up to the area under
  f(g u)·g'(u) over the straight pieces. The small slips, one per piece, add up to a box that shrinks to 0.
- **Turn the slope.** The map u ↦ (u + c)/(1 − c·u) turns the ray to (1, u) by the angle of the ray to (1, c)
  (it is what multiplying 1 + iu by 1 + ic does to the slope). Taken through it, the height 1/(1 + s²) times the
  map's rate is exactly 1/(1 + u²) again. So the angle area between two rays does not change when both turn.
- **Three turns.** Turning by 1/5 carries [0, 1/5] onto [1/5, 5/12], so A(5/12) = 2·A(1/5). Turning by 5/12 carries
  [0, 5/12] onto [5/12, 120/119], so A(120/119) = 4·A(1/5). Turning by 1 carries [0, 1/239] onto [1, 120/119], so
  A(120/119) = A(1) + A(1/239). Together: A(1) = 4·A(1/5) − A(1/239), Machin's identity as areas.
- **π/4.** Step 1 makes A(1/5) and A(1/239) Gregory's sums, and 4·Gregory(1/5) − Gregory(1/239) is a quarter of
  Machin's brackets for π. So A(1) = π/4.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| One box | `area_near_one_box` | the area over [x, y] is f(x)(y − x) up to L(y − x)²/2 |
| Uneven boxes | `area_near_uneven_sum` | the area over [v₀, v_K] is Σ f(v_j)(v_{j+1} − v_j) up to Σ L(v_{j+1} − v_j)²/2 |
| Substitution | `yield_equal_area_by_substitution` (candidate move) | area of f over [g a, g b] ≈ area of f(g u)·g'(u) over [a, b] |
| Turned slope | `turnedSlope`, `turnedSlopeRate` | (u + c)/(1 − c·u) and its rate (1 + c²)/(1 − c·u)² |
| Exact match | `angleRate_turn_mul_turnedSlopeRate` | 1/(1 + g(u)²) · g'(u) = 1/(1 + u²) |
| Turning keeps area | `angle_area_keeps_by_turning` | area over [g a, g b] ≈ area over [a, b], for c ≥ 0, 0 ≤ a ≤ b, c·b < 1 |
| Machin on areas | `angle_area_machin` | A(1) + A(1/239) ≈ 4·A(1/5) |
| π/4 | `angle_area_to_one_equal_quarter_pi` | A(1) ≈ π/4 |

## What is still open

Steps 3 to 5 toward Γ(1/2)² = π: the bell e^(−x²−y²) over a square has volume (1D area)²; the same bell over the
wedge 0 ≤ y ≤ x, cut along rays y = s·x, has volume A(1)/2 = π/8, and by the x ↔ y mirror the quarter plane has
twice that; squeeze the square between quarter discs. The mirror means the area out to infinity is not needed.

The move yield equal area by power substitution ([9.2.5.4.28](../9_2_5_4_28__gamma-t-form/README.md)) does the
same for the map u ↦ u^q; it is a candidate to merge into this one as a named setting at the next review.

## Assumptions

- f has a slope bound on [g a, g b] and |f(g u)| ≤ B on [a, b]; g rises on [a, b] with |g y − g x| ≤ G(y − x) and
  |g y − g x − g'(x)(y − x)| ≤ M(y − x)²; f(g u)·g'(u) has a slope bound on [a, b].
- For the turn: c ≥ 0, 0 ≤ a ≤ b and c·b < 1, so the map has no pole on [a, b].
- Nothing is checked only numerically; the figure is an illustration.

## Known vs new

- **Known:** integration by substitution (Leibniz); the tangent addition formula and arctan x + arctan y =
  arctan((x + y)/(1 − xy)); Machin's identity π/4 = 4 arctan(1/5) − arctan(1/239) (Machin 1706). Mathlib:
  `intervalIntegral.integral_comp_mul_deriv`, `Real.arctan_add`, `Real.four_mul_arctan_inv_5_sub_arctan_inv_239`.
- **Reframed (ours):** proved on brackets of fractions in core Lean, with no derivative taken: the substitution as
  uneven boxes, and Machin's identity as three turns of an area. Not new math.

## Files

- [`Lean_9_2_5_4_36__AreaBySubstitution.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_36__AreaBySubstitution.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/turned-areas.png`](figures/turned-areas.png); its printout is
  [`figures_output.txt`](figures_output.txt).
