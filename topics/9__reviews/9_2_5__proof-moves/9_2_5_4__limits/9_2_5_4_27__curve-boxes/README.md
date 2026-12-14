# Number curves and box areas agree (Dec 14, 2026)

**Tree [9.2.5.4.27-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_27__CurveBoxes.lean`

## What this is

The link between the two kinds of area: a number curve's area ([9.2.5.4.16](../9_2_5_4_16__number-curves/README.md),
from left sums) and a box area ([9.2.5.4.26](../9_2_5_4_26__box-areas/README.md), from floors and ceilings). The
fourth part of the bridge to Γ written as ∫₀^∞ t^(s−1) e^(−t) dt (Brennan, Dec 14, 2026: "Yes, build those"), whose
u-side is a number curve and whose t-side is box heights. Status: working. Parent: [9.2.5.4 Limits](../README.md).
Lean: [`Lean_9_2_5_4_27__CurveBoxes.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_27__CurveBoxes.lean), core Lean only, no `sorry`.

## The picture

Boxes standing under a curve never add up to more than the area under it; boxes covering it never add up to less.
For a number curve that holds for any cutting of [a, b]: curve m, raised by its slope times a box and by its gap, is
a cover on the m-th grid; lowered, it stands under. The merge of page 9.2.5.4.26 does the rest, and the raise and the
lower shrink to nothing as m grows. So when a curve and some box heights give the same height everywhere, the two
areas are one number.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Between box sums | `yield_number_curve_area_between_floor_and_ceiling_box_sums` (candidate move) | floor sum ≤ curve area ≤ ceiling sum, any cutting |
| The two areas agree | `yield_equal_area_of_number_curve_and_box_heights_by_pointwise_equal_heights` (candidate move) | same heights everywhere, same area |
| Grid covers | `curve_ceiling_ok`, `curve_floor_ok`, `gridSum_shift` | curve m raised (lowered) is a cover (stands under); its box sum is the left sum ± the nudge |
| Check | `oneCurve_area_equal_one` | the flat curve 1 on [0, 1] has the flat boxes' area, 1 |

## Assumptions

- a ≤ b are fractions; floors and ceilings are fractions, honest for the curve's values on their piece.
- The cuttings run from a to b (pieces may overlap or leave no gaps; the merge handles any order of cuts).

## Known vs new

- **Known:** the Riemann integral of an integrable function lies between its lower and upper Darboux sums, and the
  Riemann and Darboux integrals agree. Mathlib: `intervalIntegral`, `MeasureTheory.integral_mono`.
- **Reframed (ours):** for number curves and box heights as brackets of fractions in core Lean. Not new math.

## Files

- [`Lean_9_2_5_4_27__CurveBoxes.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_27__CurveBoxes.lean): the theorems.
