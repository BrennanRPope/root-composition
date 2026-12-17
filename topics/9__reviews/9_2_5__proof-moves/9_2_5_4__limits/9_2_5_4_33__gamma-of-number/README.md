# Γ(s) for every number s > 0 (Dec 14, 2026)

**Tree [9.2.5.4.33-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_33__GammaOfNumber.lean`

## What this is

Euler's integral Γ(s), the area under t^(s−1)·e^(−t) from 0 out to infinity, for every number s above 0, not just
whole numbers or fractions. Brennan's ask, Dec 14, 2026: "Start Γ for any s". Status: working. Parent:
[9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_33__GammaOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_33__GammaOfNumber.lean),
core Lean only, no `sorry`.

## The picture

Brennan, Dec 14, 2026: "The more geometric proofs, the better." The proof is one shape, boxes, and two chains of
pieces that shrink.

- **One shape for every s.** The height t^(s−1)·e^(−t) is t^s (rising, from
  [9.2.5.4.30](../9_2_5_4_30__power-of-a-number/README.md)) times e^(−t)/t (falling). Rising times falling is a
  shape whose area comes from boxes ([9.2.5.4.27](../9_2_5_4_27__curve-boxes/README.md)). No split at s = 1, where
  the height turns from blowing up at 0 to starting at 0.
- **Areas join.** The area from a to c is the area from a to b plus the area from b to c.
- **Near 0, halving shells.** On [2^(−(k+1)), 2^(−k)] the hill fits under one corner box, and that box is at most
  32/σ² · (1/k − 1/(k+1)), where σ is any fraction with 0 < σ ≤ s.
- **Far out, unit pieces.** On [u, u + 1] the corner box is at most 2^(K+1)(K+2)! · (1/u − 1/(u+1)), where K is a
  whole number at or above s.
- **Telescope.** Both chains add up to a tail (32/σ² + 2^(K+1)(K+2)!)/(j + 1), so the area from 2^(−(j+1)) to
  j + 1 settles on one number: Γ(s).
- **Checks.** The number does not depend on the σ chosen, and Γ(1) = 1 agrees with the t-form of
  [9.2.5.4.29](../9_2_5_4_29__gamma-t-form-to-infinity/README.md).

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Joining areas | `yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights` (candidate move) | area on [a, c] ≈ area on [a, b] + area on [b, c] |
| Corner box | `rising_falling_area_at_most_corner_box` (candidate move) | rising × falling area ≤ (rising at b)(falling at a)(b − a) |
| The shape | `gammaShape`, `gammaPiece`, `gammaPiece_join` | t^s · e^(−t)/t on [a, b], 0 < a |
| Near 0 | `inner_shell_le` | shells ≤ 32/σ² · (1/k − 1/(k+1)) |
| Far out | `far_piece_le` | pieces ≤ 2^(K+1)(K+2)! · (1/u − 1/(u+1)) |
| Shells to infinity | `ShellBounds`, `ShellBounds.near_band`, `ShellBounds.far_band`, `ShellBounds.step_settle`, `ShellBounds.outward` | any pieces that join, with shells near 0 and far out each bounded by a constant times 1/(k + 1) − 1/(k + 2), settle out to both ends (Dec 17, 2026: shared with B(a, b), page 9.2.5.4.48) |
| Γ(s) | `gammaShells`, `gammaOutward`, `gammaOfNumber` | the areas out to both ends and the number they settle on |
| No dependence on σ | `gammaOfNumber_independent` | any two σ give equal Γ(s) |
| Γ(1) = 1 | `gamma_of_number_at_one_equal_one` | matches 0! = 1 from the t-form |

## Assumptions

- s is a number (a bracket) at or above a fraction σ > 0. t^s is
  [9.2.5.4.30](../9_2_5_4_30__power-of-a-number/README.md)'s e^(s·log t); areas are
  [9.2.5.4.26](../9_2_5_4_26__box-areas/README.md)'s boxes; the limit out to both ends is
  [9.2.5.4.17](../9_2_5_4_17__to-infinity/README.md)'s outward areas.
- Γ(s + 1) = s·Γ(s) for every s is proved on [9.2.5.4.34](../9_2_5_4_34__gamma-step-of-number/README.md). Open:
  Γ(1/2)² = π.

## Known vs new

- **Known:** Euler's integral and its convergence for s > 0 are textbook. Mathlib: `Real.Gamma_eq_integral`,
  `Real.GammaIntegral_convergent`, `intervalIntegral.integral_add_adjacent_intervals`.
- **Reframed (ours):** built on brackets of fractions in core Lean as one rising-times-falling shape, with halving
  shells near 0 and unit pieces far out, and no case split at s = 1. Not new math.

## Files

- [`Lean_9_2_5_4_33__GammaOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_33__GammaOfNumber.lean): the theorems.
