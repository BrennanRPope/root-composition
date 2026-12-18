# sin, and cos² + sin² = 1 (Dec 12, 2026)

**Tree [9.2.5.4.5-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_5__Sin.lean`

## What this is

sin t for every fraction t, as a number made of brackets of fractions, and cos² t + sin² t = 1 exactly. Brennan,
Dec 12, 2026: "Build sin next". Status: working. Parent: [9.2.5.4 Limits](../README.md); the step before is
[9.2.5.4.4 The series product](../9_2_5_4_4__series-product/README.md). Lean:
[`Lean_9_2_5_4_5__Sin.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_5__Sin.lean),
core Lean only, no `sorry`.

![Left: the series points (cos t, sin t) close onto the unit circle as more terms are kept. Right: at t = 1, how far cos² + sin² is from 1, and the bound Lean proves](figures/sin.png)

## The picture

exp t's series is 1 + t + t²/2! + t³/3! + …. cos t takes the even terms with signs 1, −1, 1, …, and sin t takes the
odd terms with the same alternating signs: t − t³/3! + t⁵/5! − …. Left: the points (first M terms of cos, first M
of sin) for t from 0 to 6. With more terms the curve closes onto the unit circle.

Why the circle: square the two partial sums and add. As on page 9.2.5.4.4 that fills a square of products, read
along its diagonals. On the diagonal i + j = N every pair carries the same sign pattern times (−1)ⁱ, so the
diagonal is a fixed sign times tᴺ times Σ (−1)ⁱ/i! · 1/j!. That last sum is the N-th term of exp (−1 + 1) = exp 0,
by the series product: 1 at N = 0 and 0 after. So every diagonal but the first cancels, and what is left is the
corner, which shrinks just as before (right). No complex numbers are needed: the two sign patterns
1, 0, −1, 0, … and 0, 1, 0, −1, … stand in for the powers of i.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| sin | `sin`, `sinOfNonneg`, `sinTerm` | the alternating sum of t^(2k+1)/(2k+1)!; for t < 0, the bracket of −t turned over |
| a check | `sin_one_four_places` | 0.8414 ≤ sin 1 ≤ 0.8415 |
| sign patterns | `Trig.cw`, `Trig.sw`, `Trig.cw_mul_add` | cw i · cw j + sw i · sw j = cw (i + j) · (−1)ⁱ, the angle-difference pattern |
| diagonals | `Trig.diag_cos_sin` | the diagonals of cos² + sin² are cw N · tᴺ · (the N-th term of exp 0) |
| partial sums | `Trig.partial_cos_sq_add_sin_sq`, `Trig.cos_sin_gap_le` | (first M of cos)² + (first M of sin)² = 1 + corners, within 2 · (2\|t\|)ᴹ/M! of 1 |
| inside the brackets | `Trig.cos_holds`, `Trig.sin_holds` | far enough along, the partial sums sit inside the cuts of cos t and sin t |
| the result | `cos_sq_add_sin_sq_equal_one` | cos t · cos t + sin t · sin t = 1 as constructive reals, by yield equal by close points at every step |

## What comes next

- **log past 2**: done on [9.2.5.4.6](../9_2_5_4_6__log/README.md), by one series for every y > 0 instead.
- **Integrals and Gamma** for the Lee–Yang peak and stretch bounds.

## Assumptions

- t is a fraction; cos is the bracket of page 9.2.5.4.1. The proof shows the brackets equal (≈ of page 9.2.5.4.3); the
  statement is a plain `=` between the constructive reals of page [9.2.5.4.53](../9_2_5_4_53__constructive-reals/README.md) (Dec 17, 2026).
- No real-number type, no complex numbers.

## Known vs new

- **Known:** the sine series (Madhava; Newton, 1669); cos² + sin² = 1 from the series by the Cauchy product, or from
  exp(it) · exp(−it) = 1. Mathlib: `Real.sin`, `Real.sin_sq_add_cos_sq`. The repo also keeps cos² + sin² = 1 as a
  given on the unit circle (proof index: angle addition formulas, `unit_circle_closed`); this page proves it for
  the series.
- **Reframed (ours):** the proof in core Lean on brackets of fractions, with the powers of i replaced by two sign
  patterns and the cancelling diagonals read off exp (−1 + 1) = exp 0. Not new math.

## Files

- [`Lean_9_2_5_4_5__Sin.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_5__Sin.lean): the definitions and theorems.
- [`figures.py`](figures.py) draws [figures/sin.png](figures/sin.png) with exact fractions; its output is in [figures_output.txt](figures_output.txt).
