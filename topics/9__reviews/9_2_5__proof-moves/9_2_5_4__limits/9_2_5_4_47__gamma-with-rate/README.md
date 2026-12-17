# Γ with a rate (Dec 17, 2026)

**Tree [9.2.5.4.47-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_47__GammaWithRate.lean`

## What this is

Stage 6a of rung 6 on the bound ladder toward Lee–Yang ([docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md)):
the area under t^(s−1) e^(−ct) out to infinity is c^(−s) Γ(s), for every rate c > 0. Rung 6 is the Beta moments,
B(a, b) = Γ(a)Γ(b)/Γ(a + b); this is the inner area of its double integral. No new move: three general settings of
moves the library already has (a number taken out of an area, a linear change of variable, a number taken out of an
area to infinity), then Γ with a rate from them. Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_47__GammaWithRate.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_47__GammaWithRate.lean),
core Lean only, no `sorry`, no real-number type.

## The picture

![t^(s−1) e^(−ct) for three rates, and the same curves stretched back onto the rate-one curve](figures/gamma-with-rate.png)

- **A faster rate squeezes the curve** (left). At rate c the hump sits c times closer to 0 and is lower.
- **Stretch the ruler and the curves agree** (right). Put t = u/c: the ruler gets c times longer, and the height
  needs c^(s−1) to match the rate-one curve u^(s−1) e^(−u). So the area under the rate-c curve is c^(−s) times the
  area under the rate-one curve, which is Γ(s).
- **The Lean proof is those two steps.** A linear substitution turns the box sums at rate c into c times the box
  sums at rate one, and the constant c^(s−1) comes out of the area because the box heights are scaled by it. Both
  are squeezes between the same floors and ceilings, so no limit is taken twice.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Number out of an area | `yield_equal_area_of_scaled_curve_and_scaled_area_of_rising_falling`, `scaledHeights` | a setting of yield equal area of scaled curve and scaled area: K ≥ 0 times a rising-times-falling curve has K times its area |
| Linear substitution | `yield_equal_area_by_substitution_of_rising_falling_linear_map`, `linearPullback` | a setting of yield equal area by substitution: the area of f on [cα, cβ] is c times the area of f(c·) on [α, β] |
| Number out of an area to infinity | `yield_equal_area_of_scaled_curve_and_scaled_area_of_outward_areas`, `scaledOutward` | the same setting for areas built outward, with the tails scaled too |
| One piece | `gamma_piece_equal_scaled_rate_piece` | the Γ piece on [α, β] is c^s times the rate-c piece on [α/c, β/c] |
| Γ with a rate | `gammaRateOfNumber`, `gamma_with_rate_equal_scaled_gamma` | ∫₀^∞ t^(s−1) e^(−ct) dt = c^(−s) Γ(s), as brackets of fractions |

The figure's printout checks the area against c^(−s) Γ(s) with midpoint sums for six (s, c) pairs
([`figures_output.txt`](figures_output.txt)).

## Assumptions

- Γ(s) is page 9.2.5.4.33's number (rising t^(s−1) times falling e^(−t), built outward), for s a bracket number at
  or above a fraction σ > 0; the power c^(−s) is `powOfNumber` from the same pages. Areas are the box-height squeezes
  of page 9.2.5.4.26.
- The rate c is a fraction, c > 0. That is all stage 6c needs, where the rate is 1 + w at the grid points w. A rate
  that is itself a bracket number would need the substitution with bracket ends, which the library does not have
  yet. No real-number type.

## Known vs new

- **Known:** ∫₀^∞ t^(s−1) e^(−ct) dt = c^(−s) Γ(s) is classical (Euler); the two steps are the textbook change of
  variable and linearity of the integral. Mathlib's change of variable is
  `intervalIntegral.integral_comp_mul_left`, and it has Γ as an integral; we did not borrow them, since they bring
  real numbers.
- **Reframed (ours):** the same proof with numbers as brackets of fractions, areas as squeezes of box sums, and the
  steps as general settings of existing moves; core Lean. Not new math.
- **Other settings:** `AreaLog.yield_equal_area_under_reciprocal_by_scaling_both_ends` (log as an area) is the
  linear substitution for 1/x; it stays where it is, since it is proved for its own curve.

## Files

- [`Lean_9_2_5_4_47__GammaWithRate.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_47__GammaWithRate.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/gamma-with-rate.png`](figures/gamma-with-rate.png) (256 colours); its
  printout is [`figures_output.txt`](figures_output.txt).
