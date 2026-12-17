# Swap the order: A(R)² sits between (1 − e^(−R²))·π/4 and π/4 (Dec 14, 2026)

**Tree [9.2.5.4.38-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_38__SwapOrder.lean`

## What this is

Step 4 of 5 toward Γ(1/2)² = π (Brennan's ask, Dec 14, 2026: "Start Γ(1/2)² = π"). A(R) is the area under the
bell e^(−t²) from 0 to R. Proved here: (1 − e^(−R²))·π/4 ≤ A(R)² ≤ π/4. Two new candidate moves: yield equal
iterated areas by swapping order, and yield area of box heights monotone in heights. Builds on
[9.2.5.4.37](../9_2_5_4_37__half-square/README.md) and [9.2.5.4.35](../9_2_5_4_35__angle-area/README.md). Status:
working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_38__SwapOrder.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_38__SwapOrder.lean), core Lean only, no `sorry`.

## The picture

![The wedge cut into rows and columns; column areas between two angle heights](figures/swap-order.png)

- **One grid, two ways.** Cut the wedge 0 ≤ y ≤ x ≤ R along the rays y = x·s and along the lines x = constant.
  Every cell has a lowest and a highest height of x·e^(−x²(1 + s²)). Adding the cells row by row or column by column
  gives the same sums, so the area of the row areas equals the area of the column areas.
- **Rows.** Page 37: the rows add up to half the square, A(R)²/2.
- **Columns.** For one slope s the column is the area under x·e^(−x²(1 + s²)) for x from 0 to R, which is
  exactly (1 − e^(−R²(1 + s²)))/(2(1 + s²)).
- **Between two angle heights.** That column is at most ½·1/(1 + s²) and at least (1 − e^(−R²))/2·1/(1 + s²). The
  area of 1/(1 + s²) from 0 to 1 is π/4 (page 35). So A(R)²/2 sits between (1 − e^(−R²))·π/8 and π/8.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Swap move | `yield_equal_iterated_areas_by_swapping_order` (candidate) | rows and columns pinned between one grid's cell sums have equal areas |
| Monotone move | `yield_area_monotone_in_curve_of_box_heights` (candidate) | a curve never above another has no more area |
| Columns | `col_area_equal_rule` | area under x·e^(−x²(1 + s²)) on [0, R] ≈ (1 − e^(−R²(1 + s²)))/(2(1 + s²)) |
| Rows equal columns | `wedge_rows_equal_columns` | the wedge added by rows equals it added by columns |
| Angle heights | `angle_box_area` | area under C·1/(1 + s²) on [0, 1] ≈ C times the angle area |
| Step 4 | `bell_area_square_between` | (1 − e^(−R²))·π/4 ≤ A(R)² ≤ π/4 |

The figure's printout checks the rows and columns totals and the bounds numerically
([`figures_output.txt`](figures_output.txt)).

## What is still open

Step 5 is done on [9.2.5.4.39](../9_2_5_4_39__gamma-half-square/README.md): Γ(1/2)² = π. Step 5: let R grow. The lower bound climbs to π/4 because e^(−R²) shrinks to 0, so A(R)² → π/4. Link A to the Γ
integral at 1/2 (substitute t = u²), so Γ(1/2) = 2·A(∞) and Γ(1/2)² = π.

The monotone move is the box-heights version of yield area monotone in curve
([9.2.5.4.19](../9_2_5_4_19__number-curve-rules/README.md)); a candidate to merge at the next review.

## Assumptions

- The swap move: X and S are box heights on [a, b] and [c, d]; each row (column) height is pinned between the cell
  floor and ceiling sums of one grid, and the grid's ceiling and floor totals come within any ε.
- The wedge: 0 ≤ R; the cell floors and ceilings come from x·e^(−x²(1 + s²)) rising then falling in x and falling
  in s, both proved here.
- Nothing is checked only numerically; the figure is an illustration.

## Known vs new

- **Known:** Fubini's theorem for Darboux integrals on a rectangle; the classical proof of ∫₀^∞ e^(−x²) dx = √π/2
  by the substitution y = x·s (Laplace's route, without polar coordinates). Mathlib: `MeasureTheory.integral_prod`,
  `intervalIntegral_intervalIntegral_swap`, `integral_gaussian`.
- **Reframed (ours):** proved on brackets of fractions in core Lean with box sums, no real-number type and no measure
  theory. Not new math.

## Files

- [`Lean_9_2_5_4_38__SwapOrder.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_38__SwapOrder.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/swap-order.png`](figures/swap-order.png); its printout is
  [`figures_output.txt`](figures_output.txt).
