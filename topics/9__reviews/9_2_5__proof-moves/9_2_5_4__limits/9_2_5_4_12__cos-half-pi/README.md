# cos (π/2) = 0 (Dec 13, 2026)

**Tree [9.2.5.4.12-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_12__CosHalfPi.lean`

## What this is

cos (π/2) = 0 and sin (π/2) = 1 for π the number built from Gregory's sums, and so cos π = −1 and sin π = 0: π is
where cos reaches its lowest value and turns. It is step 4 of 4 of a plan set on Dec 13, 2026 to
prove that π is the turning point of cos. Status: working. Parent:
[9.2.5.4 Limits](../README.md); builds on [9.2.5.4.7 π](../9_2_5_4_7__pi/README.md),
[9.2.5.4.10 cos and sin of a number](../9_2_5_4_10__cos-of-a-number/README.md) and
[9.2.5.4.11 Gregory's sum is the angle of 1 + ix](../9_2_5_4_11__arctan-angle/README.md). Lean:
[`Lean_9_2_5_4_12__CosHalfPi.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_12__CosHalfPi.lean),
core Lean only, no `sorry`.

## The picture

Turn by the angle of (5 + i)² four times, then turn back by the angle of (239 + i)². On the circle that lands exactly
on i, a quarter turn: (5 + i)⁸ (239 − i)² = 28561² · i, a whole-number identity. The two angles are twice Gregory's
sums at 1/5 and 1/239 (page 9.2.5.4.11), so the quarter turn is 8·G(1/5) − 2·G(1/239), which is exactly half of how
π was built (Machin's formula, page 9.2.5.4.7). At a quarter turn cos is 0 and sin is 1; two quarter turns make a
half turn, where cos is −1 and sin is 0.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| an angle | `HasAngle` | cos X = c and sin X = s, for a number X |
| angles add | `hasAngle_add` | X + Y has angle (cc′ − ss′, sc′ + cs′), from angle addition for numbers (9.2.5.4.10) |
| turning back | `cp_neg`, `hasAngle_neg` | −X has angle (c, −s): cos is even and sin is odd, term by term |
| equal numbers | `hasAngle_congr` | equal numbers have the same angle |
| the two angles | `angleFifth_angle`, `angleSmall_angle` | twice Gregory's sum at 1/5 has angle (12/13, 5/13); at 1/239, (28560/28561, 239/28561) |
| Machin's angle | `machinAngle`, `machinAngle_angle` | four of the first less one of the second has angle (0, 1) |
| π/2 | `halfPi`, `halfPi_equal_machinAngle` | half of π is Machin's angle: at every step both hold 8·G(1/5) − 2·G(1/239) |
| the turning point | `cos_halfPi_equal_zero`, `sin_halfPi_equal_one`, `cos_pi_equal_neg_one` | cos (π/2) = 0, sin (π/2) = 1, cos π = −1, sin π = 0 |
| falling all the way | `cosine_falls_from_zero_to_half_turn` | for a fraction q ≥ 0 and numbers 0 ≤ A, A + q ≤ B ≤ π, cos B is at least q³/64 below cos A |
| the first zero | `cosine_stays_above_zero_before_quarter_turn` | for a fraction q ≥ 0 and numbers 0 ≤ A, A + q ≤ π/2, cos A is at least q³/64 |

## What is still open

- ~~**π/2 is the first zero of cos.**~~ Done Dec 27, 2026: the cosine falls all the way from 0 to π, by an amount that is written
  down. cos A − cos B = 4·sin M·sin Q·sin V with M = (A + B)/4, Q = π/2 − M and V = (B − A)/2, and each of those sines is at
  least half its angle. One argument, no cases.
- ~~**e^(iπ) = −1.**~~ Done Dec 13, 2026 on [9.2.5.4.13](../9_2_5_4_13__euler-identity/README.md).

## Assumptions

- π is page 9.2.5.4.7's bracket number (Machin's even and odd Gregory sums); cos and sin of a number are page
  9.2.5.4.10's. The four angle values are exact fraction arithmetic checked by Lean's kernel. Nothing here is checked
  only numerically.

## Known vs new

- **Known:** Machin's formula π/4 = 4 arctan (1/5) − arctan (1/239) (Machin 1706), cos (π/2) = 0 and cos π = −1.
  That cos falls strictly from 0 to π and is above 0 before π/2 is known too (Mathlib `Real.strictAntiOn_cos`,
  `Real.cos_pos_of_mem_Ioo`).
  Mathlib defines `Real.pi` as twice the first zero of cos (`Real.cos_pi_div_two`, `Real.cos_pi`).
- **Reframed (ours):** π comes first, as the number Machin's brackets close on, and the zero of cos is proved for it
  on brackets of fractions in core Lean. The fall comes with a gap that is written down, q³/64. Not new math.

## Files

- [`Lean_9_2_5_4_12__CosHalfPi.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_12__CosHalfPi.lean): the theorems.
- [`Lean_9_2_5_4_12__CosineFalls.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_12__CosineFalls.lean): the cosine falls from 0 to π.
