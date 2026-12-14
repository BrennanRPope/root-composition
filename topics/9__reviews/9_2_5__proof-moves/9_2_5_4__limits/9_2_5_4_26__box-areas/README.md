# Box areas: the area under number heights (Dec 14, 2026)

**Tree [9.2.5.4.26-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_26__BoxAreas.lean`

## What this is

An area for heights that are numbers, not fractions: the third part of the bridge from Γ at fractions to its usual
form ∫₀^∞ t^(s−1) e^(−t) dt (Brennan, Dec 14, 2026: "Yes, build those"). The t-height t^(s−1)·e^(−t) is a number at
each t, so the left sums of [9.2.5.4.14](../9_2_5_4_14__integral/README.md) can't use it. Status: working. Parent:
[9.2.5.4 Limits](../README.md); follows [9.2.5.4.25 Negative powers](../9_2_5_4_25__negative-powers/README.md). Lean:
[`Lean_9_2_5_4_26__BoxAreas.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_26__BoxAreas.lean), core Lean only, no `sorry`.

## The picture

Cut [a, b] into pieces. On each piece, a **floor** is a fraction at or below every height there, and a **ceiling** is
one at or above. Boxes standing on floors sit under the curve; boxes hanging from ceilings cover it. However you cut,
the floor boxes never add up to more than the ceiling boxes. When the halving grids' floors and ceilings close in on
each other, they trap one number between them: the area.

Heights that rise, times heights that fall, always close in. Γ's t-height is one: t^(s−1) falls and e^(−t) falls,
t^n rises.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Floors below ceilings | `yield_floor_box_sum_at_most_ceiling_box_sum` (candidate move) | any floor sum ≤ any ceiling sum, for any two cuttings of [a, b] |
| The area | `BoxHeights`, `BoxHeights.area` | halving-grid floors and ceilings that close in give one number |
| Squeeze | `yield_equal_area_of_box_heights_by_squeeze` (candidate move) | a number between every grid floor sum and ceiling sum is the area |
| Any cutting | `floor_sum_le_area`, `area_le_ceiling_sum` | floor sums from any cutting sit below the area, ceiling sums above |
| Heights decide | `area_equal_of_same_heights` | equal heights, equal area, whatever floors and ceilings were chosen |
| Number products | `bracket_mul_le_mul_of_nonneg` | 0 ≤ x ≤ x', 0 ≤ y ≤ y' give xy ≤ x'y' for numbers |
| Rising times falling | `RisingFalling`, `RisingFalling.closes`, `toBoxHeights` | rise × fall (both ≥ 0) always closes in, so it has an area |
| Check | `flatOne_area_equal_one` | the flat height 1 on [0, 1] has area 1 |

## What is still open

- Number curves (page 9.2.5.4.14) and box areas agree where both apply (next page).
- Γ's t-form from this, with the blow-up near t = 0 as its own step (after that).

## Assumptions

- a ≤ b are fractions; heights are numbers (brackets of fractions) at each point of [a, b].
- For `RisingFalling`, both factors are at or above 0 and the rising one never falls, the falling one never rises.
- Floors and ceilings are fractions; a floor must lie below every height on its piece, a ceiling above.

## Known vs new

- **Known:** the Darboux integral (lower and upper sums, common refinement) and the fact that a product of monotone
  functions is integrable. Mathlib: `MonotoneOn.intervalIntegrable`, `intervalIntegral`; Mathlib builds its
  integral through measure theory instead.
- **Reframed (ours):** heights and areas as brackets of fractions in core Lean. Not new math.

## Files

- [`Lean_9_2_5_4_26__BoxAreas.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_26__BoxAreas.lean): the theorems.
