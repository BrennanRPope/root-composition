# Wallis' integrals: sine powers over a quarter turn (Dec 15, 2026)

**Tree [9.2.5.4.45-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_45__WallisSinePowers.lean`

## What this is

Wallis' integrals over a quarter turn, built as the Wallis route to rung 4 of the bound ladder toward Lee–Yang. On
Dec 15, 2026 this route was built beside the Gamma route, to see which reads better at the end; both were kept, each as
the source of its own rules. So this page stays as the source of the reciprocal rule's
recipe (1/u read along a rising curve, a setting of the chain rule move **yield close antiderivative along rising
curve**; it was the move yield close antiderivative of reciprocal until the review of Dec 22, 2026), and stops at Wallis' integrals: the squeeze on π and C = log √(2π)
are proved once, through Gamma on [9.2.5.4.44](../9_2_5_4_44__half-gamma-steps/README.md) with
[9.2.5.4.43](../9_2_5_4_43__stirling-constant/README.md). Status: working. Parent: [9.2.5.4 Limits](../README.md);
the ladder is on [docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md). Lean:
[`Lean_9_2_5_4_45__WallisSinePowers.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_45__WallisSinePowers.lean), core Lean only, no `sorry`.

## The picture

![The quarter circle walked by fractions, and the sine power areas](figures/wallis-sine-powers.png)

- **Walk the quarter circle by fractions.** Take the slope s of the half-angle ray, from 0 to 1. The point on the
  circle is (κ, σ) = ((1 − s²)/(1 + s²), 2s/(1 + s²)), a fraction for every fraction s, and κ² + σ² = 1 exactly
  (left panel). The angle grows at the rate ρ = 2/(1 + s²).
- **So sine power areas are fraction curve areas.** Iₘ, the area under σᵐ·ρ for s from 0 to 1, is the area under
  sinᵐ over the quarter turn, with no square root and no sine of a number.
- **Three facts** (right panel): I₀ = π/2 (twice the angle area to 1), I₁ = 1, and Iₘ falls with m because σ ≤ 1.
- **The reduction.** σ^(m+1)·κ is 0 at both ends, and its rate is ((m + 1)σᵐ − (m + 2)σ^(m+2))·ρ, so
  (m + 1)·Iₘ = (m + 2)·I_(m+2). The rates come from the product and chain rules; the reciprocal rule is the chain rule
  with the outer curve 1/u, whose rate −1/u² is close to second order wherever u ≥ 1 (`close_reciprocal`).
- **Closed forms.** The reduction gives I₂ₙ = cₙ·π/2 and I₂ₙ₊₁ = oₙ with cₙ = (2n)!/(4ⁿ(n!)²) and
  oₙ·(2n + 1)·cₙ = 1. With I₂ₙ₊₁ ≤ I₂ₙ these would give Wallis' squeeze on π in a few lines; to keep one proof per fact,
  the squeeze is proved only on page 44.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The circle | `halfAngleSine`, `halfAngleCosine`, `halfAngleRate`, `halfAngle_circle`, `halfAngle_ranges` | the walk by fractions, κ² + σ² = 1, σ and κ in [0, 1] |
| The reciprocal rule (recipe) | `close_reciprocal` (page 9.2.5.4.18), then `yield_close_antiderivative_along_rising_curve` (page 9.2.5.4.20) | if G ≥ 1 rises at rate g, 1/G grows at rate −g/G²; 1/y − 1/x + (y − x)/x² = (y − x)²/(x²·y), at most (y − x)² |
| The rates | `close_halfAngleRate`, `close_halfAngleSine`, `close_halfAngleCosine`, `close_sine_pow`, `close_sine_pow_cos` | ρ' = −σρ, σ' = κρ, κ' = −σρ, and the rate of σ^(m+1)·κ |
| The areas | `sinePowerArea`, `sinePowerArea_zero`, `sinePowerArea_one`, `sinePowerArea_anti` | Iₘ, I₀ = π/2, I₁ = 1, I_(m+1) ≤ Iₘ |
| The reduction | `sine_power_reduction`, `sinePowerArea_step` | (m + 1)·Iₘ − (m + 2)·I_(m+2) = 0 |
| Closed forms | `sinePowerArea_even`, `sinePowerArea_odd`, `oddShare_mul_middle` | I₂ₙ = cₙ·π/2 and I₂ₙ₊₁ = oₙ with oₙ·(2n + 1)·cₙ = 1; cₙ and w(n) = 1/(n·cₙ²) are page 43's |

The figure's printout checks I₀, I₁, the reduction, the fall and the circle numerically
([`figures_output.txt`](figures_output.txt)).

## Assumptions

- The areas are page 9.2.5.4.14's areas of fraction curves on [0, 1] with a slope bound; the rates are the close
  antiderivatives of pages 9.2.5.4.18 and 9.2.5.4.20. π is page 9.2.5.4.7's, met here through page 9.2.5.4.36's angle
  area. No real-number type.
- The reciprocal rule asks G ≥ 1 and rising on the interval, which 1 + s² meets on [0, 1]; it is stated in that form,
  not for any G ≠ 0. The rising condition comes from the chain rule move, which the old move did not need.

## Known vs new

- **Known:** J. Wallis, *Arithmetica Infinitorum* (1656); the reduction formula for ∫ sinᵐ by parts; the tangent
  half-angle (Weierstrass) substitution; the reciprocal rule. Mathlib: `integral_sin_pow`, `Real.Wallis.W`,
  `Real.tendsto_prod_pi_div_two`, `HasDerivAt.inv`.
- **Reframed (ours):** the whole route on fraction curves, with the circle walked by fractions so no root or sine of a
  number appears; core Lean, no real-number type. Not new math.

## Files

- [`Lean_9_2_5_4_45__WallisSinePowers.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_45__WallisSinePowers.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/wallis-sine-powers.png`](figures/wallis-sine-powers.png); its printout is
  [`figures_output.txt`](figures_output.txt).
