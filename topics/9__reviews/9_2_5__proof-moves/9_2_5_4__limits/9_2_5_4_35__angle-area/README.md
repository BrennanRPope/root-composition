# The area under 1/(1 + s²) is Gregory's sum (Dec 14, 2026)

**Tree [9.2.5.4.35-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_35__AngleArea.lean`

## What this is

Step 1 of 5 toward Γ(1/2)² = π (Brennan's ask, Dec 14, 2026: "Start Γ(1/2)² = π"). The area under the curve
1/(1 + s²) from 0 to x is Gregory's sum x − x³/3 + x⁵/5 − …, for every fraction 0 ≤ x ≤ 1. That area is the angle
of the ray to (1, x) ("arctan x"), so this ties angle as area to π: the next step turns the angle area and adds
it up to a quarter turn. Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_35__AngleArea.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_35__AngleArea.lean), core Lean only, no `sorry`.

## The picture

![1/(1 + s²) between Gregory's polynomials, and their areas closing in on π/4](figures/angle-area.png)

- **The curve 1/(1 + s²)** is the rate at which the angle of (1, s) grows as s climbs.
- **Gregory's polynomials** 1 − s² + s⁴ − … with an even number of terms sit just below the curve, and with an
  odd number just above. The gap is the next term, (s²)ⁿ/(1 + s²), which never changes sign.
- **The area under each polynomial** is Gregory's partial sum: no limits needed, the polynomial has an exact
  antiderivative.
- **So the area under the curve** is squeezed between the even and odd partial sums, which close in on each
  other. That squeeze is the number `gregory x`, and the area equals it.

One argument for every x in [0, 1], no case by case.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The curve | `angleRate` | 1/(1 + s²) |
| Slope bound | `angleRate_slope` | 1/(1 + s²) changes by at most \|y − x\| on any piece right of 0 |
| Polynomial area | `area_under_geoAlt` | the area under 1 − s² + … (n terms) from 0 to x is Gregory's n-term sum |
| Next-term gap | `angleRate_sub_geoAlt` | 1/(1 + s²) − (n terms) = (−1)ⁿ s²ⁿ/(1 + s²) |
| Below and above | `geoAlt_even_le`, `angleRate_le_geoAlt_odd` | even counts below the curve, odd counts above |
| Gregory's number | `gregory` | the bracket between Gregory's even and odd sums |
| Angle area = Gregory | `area_under_angle_rate_equal_gregory_sum` | area under 1/(1 + s²) from 0 to x ≈ `gregory x` |

## What is still open

Step 2 is done on [9.2.5.4.36](../9_2_5_4_36__area-by-substitution/README.md): turning keeps the angle area, and
the area from 0 to 1 is π/4. Still open, steps 3 to 5 toward Γ(1/2)² = π: the bell e^(−x²−y²) over a square has
volume (1D area)²; over the wedge 0 ≤ y ≤ x, cut along rays, it has volume π/8; squeeze the square between quarter
discs.

## Assumptions

- x is a fraction with 0 ≤ x ≤ 1. The area is [9.2.5.4.14](../9_2_5_4_14__integral/README.md)'s `areaUnder`.
- Nothing is checked only numerically; the figure is an illustration.

## Known vs new

- **Known:** arctan x = ∫₀ˣ ds/(1 + s²) = x − x³/3 + x⁵/5 − … for \|x\| ≤ 1 (Gregory 1671, Leibniz). Mathlib:
  `Real.arctan`, `integral_one_div_one_add_sq`, `Real.tendsto_sum_pi_div_four`.
- **Earlier here:** [9.2.5.4.11](../9_2_5_4_11__gregory-angle/README.md) ties Gregory's sum to the angle of
  (1 + ix)² by walking; this page ties it to an area.
- **Reframed (ours):** proved on brackets of fractions in core Lean by squeezing between polynomial areas, with
  no derivative taken. Not new math.

## Files

- [`Lean_9_2_5_4_35__AngleArea.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_35__AngleArea.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/angle-area.png`](figures/angle-area.png); its printout is
  [`figures_output.txt`](figures_output.txt).
