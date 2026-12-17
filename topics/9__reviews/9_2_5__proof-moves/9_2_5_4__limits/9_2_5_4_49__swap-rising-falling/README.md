# Rows and columns of a rising-times-falling surface (Dec 17, 2026)

**Tree [9.2.5.4.49-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_49__SwapRisingFalling.lean`

## What this is

Stage 6c, part 1, of rung 6 on the bound ladder toward Lee–Yang ([docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md)):
on a rectangle, a surface whose height is a rising part times a falling part has the same area whether you add up its
rows or its columns. This is the swap that B(a, b) Γ(a + b) = Γ(a) Γ(b) needs; part 2 ([9.2.5.4.50](../9_2_5_4_50__beta-times-gamma/README.md)) pushes
the rectangle out to the whole quarter-plane. It is a setting of the candidate move `yield_equal_iterated_areas_by_swapping_order`
([9.2.5.4.38](../9_2_5_4_38__swap-order/README.md)), now for every such surface instead of one. No new move. Status:
working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_49__SwapRisingFalling.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_49__SwapRisingFalling.lean),
core Lean only, no `sorry`, no real-number type.

## The picture

![A rising-times-falling surface cut into cells, and the ceiling-minus-floor sum halving as the grid halves](figures/swap-rising-falling.png)

- **Each cell has a floor and a ceiling from its corners** (left). The rising part is smallest at the cell's low
  corner and the falling part at its high corner, so their product there is a floor; swap the corners for a ceiling.
  No point of the cell needs to be looked at but the two corners.
- **The gaps telescope in two directions.** Going one cell up or one cell right moves the rising part's corner value
  up and the falling part's down. Measured through one number per grid point, βA − αB, each cell's gap is a step of
  that number in the y-direction plus a step in the x-direction, plus a bit for the precision. Adding up, the steps
  cancel along each row and each column, leaving at most 2αβ(N + M) for N × M cells.
- **So the gap halves with the grid** (right): times the cell area, 2αβ(N + M) becomes 2αβ times the two cell
  widths times the sides, which halves with each halving. Rows and columns are both squeezed between the same floor
  and ceiling sums, so they give the same area.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| One cell's step | `potential_gap_le` | (βA − αB) changes by at most 2αβ when A is in [0, α] and B in [0, β] |
| Two-direction telescope | `grid_telescope` | over N × M cells, the ceiling-minus-floor sum is at most 2αβ(N + M) + NMδ(α + β) |
| The surface | `RisingFallingSurface`, `lineAtX`, `lineAtY` | rising part times falling part on [a, b] × [c, d]; each line x = const or y = const is a `RisingFalling` curve |
| A cell's floor and ceiling | `cellFloor`, `cellCeiling`, `cell_floor_le`, `le_cell_ceiling` | corner values that bound the height everywhere in the cell |
| Cells close in | `nested_gridSum`, `cell_sums_gap`, `cells_close` | on fine grids at high precision the ceiling and floor sums are within any ε > 0 |
| Rows equal columns | `rowAreas`, `colAreas`, `row_areas_equiv_column_areas` | adding up rows and adding up columns give the same area |

The figure's printout ([`figures_output.txt`](figures_output.txt)) shows, for (x·y)·e^(−(x+y)) on [0, 3]², the floor
and ceiling sums adding by rows and by columns, closing on the exact area (1 − 4e^(−3))² ≈ 0.641363.

## Assumptions

- a ≤ b and c ≤ d are fractions. The rising and falling parts are bracket numbers at or above 0 at every point of the
  rectangle, and rise (or fall) when x and y both grow. Nothing else is assumed about them.
- Areas are the box-height squeezes of page 9.2.5.4.26; the swap is page 9.2.5.4.38's move. No real-number type.

## Known vs new

- **Known:** Fubini's theorem (Tonelli's, for nonnegative heights) on a rectangle; for a product of a rising and a
  falling part it is the Riemann-sum version, where corner values bound each cell. The two-direction telescope is the
  standard bound on Riemann sums of a function of bounded variation in each variable (a monotone function's upper and
  lower sums differ by at most its range times the mesh).
- **Reframing:** written on brackets of fractions, with the cell bounds read off the corners, so the proof is one
  telescope and needs no continuity.

## Files

- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt), [`figures/swap-rising-falling.png`](figures/swap-rising-falling.png)
