# Γ's t-form out to infinity, with the blow-up near t = 0 (Dec 14, 2026)

**Tree [9.2.5.4.29-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_29__GammaTFormToInfinity.lean`

## What this is

Γ at a fraction s = (n + 1)/q written the usual way, Γ(s) = ∫₀^∞ t^(s−1) e^(−t) dt, as a number: the areas of
t^(s−1)·e^(−t) from (1 + j)^(−q) to (1 + j)^q settle on Γ at fractions
([9.2.5.4.21](../9_2_5_4_21__gamma-at-fractions/README.md)). The last part of the bridge Brennan asked for (Dec 14,
2026: "Yes, build those": negative powers, then Γ's t-form integral). Status: working. Parent:
[9.2.5.4 Limits](../README.md). Lean: [`Lean_9_2_5_4_29__GammaTFormToInfinity.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_29__GammaTFormToInfinity.lean), core Lean only, no `sorry`.

## The picture

Both ends move at once: the inner end 1/(1 + j) toward 0 and the outer end 1 + j outward. Two pieces are left out.
Far out, the leftover past 1 + j is the tail Γ at fractions already bounds. Near 0, t^(s−1) has no top when
s < 1: this is the blow-up. On the u-ruler, though, the same piece is the area of u^n·e^(−u^q) on [0, α], whose
height stays between 0 and 1, so the piece is at most α, and at most q·α on the t-ruler. Both leftovers shrink like
1/(1 + j), so the areas settle on one number, Γ(s). At q = 1 it gives ∫₀^∞ tⁿ e^(−t) dt = n!.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Γ as ∫₀^∞ t^(s−1) e^(−t) dt | `yield_gamma_at_fraction_equal_t_form_area_to_infinity` | the t-form areas settle on Γ((n + 1)/q) |
| The blow-up near 0 | `yield_gamma_height_area_near_zero_at_most_width` | the piece next to 0 is between 0 and α (u-ruler) |
| Height bounds times width | `yield_number_curve_area_between_floor_and_ceiling_box_sums_with_one_box` (candidate move) | m ≤ height ≤ M gives m·(b − a) ≤ area ≤ M·(b − a) |
| Area within its tail | `yield_area_to_end_within_tail_bound_of_area_to_infinity` (candidate move) | each area out to an end is within that end's tail of the whole |
| Both ends at once | `tFormOutward`, `tOutArea_near_gamma` | the areas from (1 + j)^(−q) to (1 + j)^q, within q·(1 + 2D)/(1 + j) of Γ |
| Check | `t_form_at_whole_numbers_equal_factorial` | at q = 1, ∫₀^∞ tⁿ e^(−t) dt = n! |

## Assumptions

- s = (n + 1)/q is a positive fraction, q = Q + 1.
- The ends are (1 + j)^(−q) and (1 + j)^q. Other ends, and t^s for s not a fraction, are open.

## Known vs new

- **Known:** Euler's integral Γ(s) = ∫₀^∞ t^(s−1) e^(−t) dt, improper at both ends for 0 < s < 1. Mathlib:
  `Real.Gamma_eq_integral`, `Real.GammaIntegral`.
- **Reframed (ours):** as brackets of fractions in core Lean, with the blow-up at 0 bounded on the u-ruler instead of
  by a limit of real numbers. Not new math.

## Files

- [`Lean_9_2_5_4_29__GammaTFormToInfinity.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_29__GammaTFormToInfinity.lean): the theorems.
