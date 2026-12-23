# Rung 4 through Gamma: Γ at the half steps (Dec 15, 2026)

**Tree [9.2.5.4.44-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_44__GammaHalfSteps.lean`

## What this is

Rung 4 of the bound ladder toward Lee–Yang, through Gamma: C = log √(2π). This route was built on Dec 15, 2026,
beside a Wallis route, to see which reads better at the end. This page pins π between Wallis ratios from
Γ at the half steps; [9.2.5.4.43](../9_2_5_4_43__stirling-constant/README.md) turns the pin into the constant. One
candidate move, **yield cross moment bound by completed square** (any two curves and a weight at or above 0; this
page's bell moments are its recipe, and the page first built them as the move yield middle moment bound by completed
square, made general on review, Dec 23, 2026). Both routes were built and both were kept, each as the source of its own rules, so this page proves
the constant and [9.2.5.4.45](../9_2_5_4_45__wallis-sine-powers/README.md) keeps Wallis' integrals as the source of
the reciprocal rule's recipe. Status: working. Parent:
[9.2.5.4 Limits](../README.md); the ladder is on [docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md). Lean:
[`Lean_9_2_5_4_44__GammaHalfSteps.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_44__GammaHalfSteps.lean), core Lean only, no `sorry`.

## The picture

![The bell weighed by powers, the completed square, and the squeeze](figures/half-gamma-steps.png)

- **The bell weighed by powers.** Mₘ is the area under uᵐ·e^(−u²) from 0 out to infinity, half of Γ((m + 1)/2)
  (page 9.2.5.4.21). Left panel.
- **A square is never below 0.** Under the bell, uⁿ·e^(−u²)·(λ − u)² ≥ 0, so its area is too. Opened up, that area is
  λ²·Mₙ − 2λ·Mₙ₊₁ + Mₙ₊₂, so 2λ·Mₙ₊₁ ≤ λ²·Mₙ + Mₙ₊₂ for every fraction λ ≥ 0 (middle panel). This is the new move.
- **Γ at the half steps.** The step Γ(s + 1) = s·Γ(s) (page 9.2.5.4.22), Γ(1) = 1 and Γ(1/2)² = π (page 9.2.5.4.39)
  give Γ(N + 1) = N! and Γ(n + ½) = cₙ·n!·Γ(1/2), with cₙ = (2n)!/(4ⁿ(n!)²).
- **The squeeze.** At n = κ², the bound with λ = κ centred on Γ(n + ½) gives π ≤ w(n), and centred on Γ(n + 1) gives
  w(n) ≤ (1 + 1/κ)·π (right panel). Choosing n = κ² makes λ = √n a fraction, so no square root is ever taken.
  Page 43 then gives C = log √(2π).

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The square, out to an end | `midpoint_at_end` | 2λ·A(n + 1) ≤ λ²·A(n) + A(n + 2) for the areas out to 1 + j |
| Out to infinity | `le_to_infinity_of_le_at_ends`, `fracOutward_tail` | a bound at every end, with shrinking tails, holds for the areas out to infinity |
| The move | `yield_cross_moment_bound_by_completed_square` (candidate) | 2λ·∫f·g·W ≤ λ²·∫f²·W + ∫g²·W for curves f, g, a weight W ≥ 0 and every fraction λ |
| The bell's recipe | `midpoint_at_end`, then `le_to_infinity_of_le_at_ends` in `gamma_half_midpoint` | f = 1, g = u, W = uⁿ·e^(−u²): 2λ·Mₙ₊₁ ≤ λ²·Mₙ + Mₙ₊₂ for every fraction λ ≥ 0 |
| In Γ's terms | `gamma_half_midpoint`, `gamma_half_at_one`, `frac_half` | the same bound on Γ at half steps; Γ(1) = 1 |
| Closed forms | `gamma_half_odd`, `gamma_half_even` | Γ(N + 1) = N!, Γ(n + ½) = cₙ·n!·Γ(1/2); cₙ is page 43's `middleShare` |
| The squeeze | `pi_le_centralBinomialRatio`, `centralBinomialRatio_le` | at κ² = N + 1: π ≤ w(N + 1) ≤ (1 + 1/κ)·π |
| **The constant** | `exp_of_twice_stirling_constant_equal_two_pi_through_half_gamma` | e^(2C) ≈ 2π, through page 43 at N(k) = (k + 1)² |

The figure's printout checks the square, the closed forms and the squeeze numerically
([`figures_output.txt`](figures_output.txt)).

## Assumptions

- The areas are page 9.2.5.4.21's Γ at fractions (areas out to infinity built by page 9.2.5.4.17); Γ(1/2)² = π is page
  9.2.5.4.39's, and Γ(1/2) ≥ 0 page 9.2.5.4.40's. π is page 9.2.5.4.7's. No real-number type and no square roots.
- The squeeze is proved only at square n = κ²; page 43 needs it along some n ≥ k + 1 for every k, which (k + 1)² meets.

## Known vs new

- **Known:** the Cauchy–Schwarz inequality for moments, which gives the log-convexity of Γ (Bohr–Mollerup);
  Γ(n + ½) = (2n)!·√π/(4ⁿ·n!); Wallis' squeeze through Γ at half-integers. Mathlib: `Real.Gamma`,
  `Real.convexOn_log_Gamma`, `Real.Gamma_one_half_eq`, `Real.tendsto_prod_pi_div_two`.
- **Reframed (ours):** the squeeze from the bell's moments and one completed square, at square n so no root is taken;
  core Lean, no real-number type. Not new math.

## Files

- [`Lean_9_2_5_4_44__GammaHalfSteps.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_44__GammaHalfSteps.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/half-gamma-steps.png`](figures/half-gamma-steps.png); its printout is
  [`figures_output.txt`](figures_output.txt).
