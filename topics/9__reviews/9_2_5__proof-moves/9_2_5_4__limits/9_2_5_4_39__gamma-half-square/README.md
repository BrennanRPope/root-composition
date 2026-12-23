# Γ(1/2)² = π (Dec 14, 2026)

**Tree [9.2.5.4.39-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_39__GammaHalfSquare.lean`

## What this is

Step 5 of 5 toward Γ(1/2)² = π (started Dec 14, 2026): Γ(1/2) · Γ(1/2) ≈ π, proved on brackets of fractions
with no square root and no real-number type. The square of a limit is the square recipe of the candidate move yield limit of
composition equal composition of limits (dial 1, both families shifted down by 1; page 9.2.5.1), and the shortcut
yield square of area to infinity equal by shrinking bound uses it. Builds on [9.2.5.4.38](../9_2_5_4_38__swap-order/README.md) (A(R)² between (1 − e^(−R²))·π/4 and
π/4) and [9.2.5.4.21](../9_2_5_4_21__gamma-at-fractions/README.md) (Γ at fractions as an area to infinity). Status: working. Parent:
[9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_39__GammaHalfSquare.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_39__GammaHalfSquare.lean), core Lean only, no `sorry`.

## The picture

![A(R)² climbing between (1 − e^(−R²))·π/4 and π/4](figures/gamma-half-square.png)

- **Γ(1/2) is twice the bell's area.** Page 21 builds Γ(1/2) as 2 times the area under e^(−u²) out to infinity
  (substitute t = u² in Γ's integral). The area out to each end 1, 2, 3, … is the bell's area A(1 + j).
- **The square is pinned.** Page 38: A(R)² sits between (1 − e^(−R²))·π/4 and π/4. The gap is π/4 · e^(−R²), at most
  2/(1 + R²), so it closes as R grows.
- **Squares follow the areas.** The areas out to each end close in on the area to infinity, within a tail that
  shrinks like 1/(1 + j). Squaring adds at most tail·(2·top + tail), which shrinks too. So the square of the area to
  infinity is π/4, and Γ(1/2)² = 4 · π/4 = π.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The square of a limit | `yield_limit_of_composition_equal_composition_of_limits` (candidate, page 9.2.5.1), square recipe | with a = area j − 1 and L = (area to infinity) − 1, both of size at most M + 1, a ∘₁ a − L ∘₁ L = area j² − (area to infinity)², within 2·(M + 2)·tail j; read on bracket numbers through the constructive reals (`NonnegPart.sizeAtMost_of_le_add`, `NonnegPart.equal_of_sizeAtMost_small`) |
| The chain | `yield_square_of_area_to_infinity_equal_by_shrinking_bound` (shortcut) | the square of a limit, then the area move: squares closing in on Y give (area to infinity)² ≈ Y |
| The bridge | `fracArea_equal_bellArea` | the area under u⁰·e^(−u²) out to 1 + j is the bell's area A(1 + j) |
| Near π/4 | `bell_square_near_quarter_pi` | π/4 ≤ A(1 + j)² + 2/(1 + j) and A(1 + j)² ≤ π/4 |
| Bell to infinity | `bell_area_to_infinity_squared_equal_quarter_pi` | (∫₀^∞ e^(−u²) du)² ≈ π/4 |
| Γ(1/2)² = π | `gamma_half_squared_equal_pi` | Γ(1/2) · Γ(1/2) ≈ π |

The figure's printout checks the gap and the value numerically ([`figures_output.txt`](figures_output.txt)).

## What is still open

The five steps are done. On Dec 14, 2026 the square move was split, since it did two jobs (squaring a limit and
finding the limit). The first job was the move yield limit of squares equal square of limit until the review of
Dec 23, 2026, which made it the square recipe of the general move yield limit of composition equal composition of
limits; the shortcut keeps its name (decided on review, Dec 15, 2026). Γ(1/2) = √π itself is on
[9.2.5.4.40](../9_2_5_4_40__root-of-number/README.md), which adds the root of a number.

## Assumptions

- The square of a limit: A is a family of outward areas with 0 ≤ A.area j ≤ M for every j.
- The chain: A is a family of outward areas with a tail that shrinks; 0 ≤ A.area j ≤ M for every j; the squares are
  within b j of Y; b j + tail j·(2M + tail j) gets as small as you like.
- Γ(1/2): built on page 21 as 2 · ∫₀^∞ e^(−u²) du; π is Machin's bracket (page 9.2.5.4.7).
- Nothing is checked only numerically; the figure is an illustration.

## Known vs new

- **Known:** Γ(1/2) = √π and the Gaussian integral ∫₀^∞ e^(−x²) dx = √π/2 (Laplace, via the substitution y = x·s);
  the limit of a square is the square of the limit. Mathlib: `Real.Gamma_one_half_eq`, `integral_gaussian`,
  `Filter.Tendsto.mul`.
- **Reframed (ours):** the whole chain from Machin's π to the Gaussian integral runs on brackets of fractions in core
  Lean, with box sums and telescopes, no real-number type, no measure theory and no polar coordinates. Not new math.

## Files

- [`Lean_9_2_5_4_39__GammaHalfSquare.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_39__GammaHalfSquare.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/gamma-half-square.png`](figures/gamma-half-square.png); its printout is
  [`figures_output.txt`](figures_output.txt).
