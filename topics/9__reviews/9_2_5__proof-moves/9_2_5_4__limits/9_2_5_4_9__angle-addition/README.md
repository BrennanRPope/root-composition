# Angle addition for cos and sin (Dec 13, 2026)

**Tree [9.2.5.4.9-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_9__AngleAddition.lean`

## What this is

cos (a + b) = cos a · cos b − sin a · sin b and sin (a + b) = sin a · cos b + cos a · sin b, proved for the numbers
cos and sin (brackets of fractions) at every pair of fractions. It is step 1 of 4 toward cos (π/2) = 0, the plan
Brennan approved on Dec 13, 2026 ("Build it in that order") after asking "Let's prove that pi is the turning point
of cos". Status: working. Parent: [9.2.5.4 Limits](../README.md); builds on
[9.2.5.4.4 series product](../9_2_5_4_4__series-product/README.md), [9.2.5.4.5 sin](../9_2_5_4_5__sin/README.md)
and [9.2.5.4.8 i](../9_2_5_4_8__i/README.md). Lean:
[`Lean_9_2_5_4_9__AngleAddition.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_9__AngleAddition.lean),
core Lean only, no `sorry`.

![Left: the turns at a = 0.7 and b = 1.1 and their sum 1.8 on the unit circle. Right: the corner left after multiplying the partial sums shrinks below the bound Lean proves](figures/angle-addition.png)

## The picture

Turning by a and then by b is turning by a + b (left). In the series this is one line of bookkeeping. Page 9.2.5.4.8
showed that cos's and sin's signs are the two parts of the powers of i. Powers of i add their exponents, so the signs
add the same way: cw (i + j) = cw i · cw j − sw i · sw j, and sw (i + j) = sw i · cw j + cw i · sw j.

Multiply cos a's first M terms by cos b's and take away sin a's times sin b's. Lay the products out on an M × M
square. The triangle i + j < M is exactly cos (a + b)'s first M terms (the signs add, and the sizes add by the series
product of page 9.2.5.4.4). Only the corner i + j ≥ M is left, and it is no bigger than the corner for exp, which is
at most 2 (|a| + |b|)ᴹ/M! (right). So the two numbers agree at every step.

The cos formula and the sin formula are one lemma with two settings: which products, which sign between them, and
which sign pattern (cw or sw) comes out.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| signs add | `cw_sw_add`, `sw_cases` | cw (i + j) = cw i cw j − sw i sw j, sw (i + j) = sw i cw j + cw i sw j; sw is 1, 0 or −1 |
| one product lemma | `combo_diag`, `combo_partial`, `combo_corner`, `combo_gap_le` | u₁ ⊗ v₁ + ε · (u₂ ⊗ v₂) with terms p (i + j) · aⁱ/i! · bʲ/j! is the series Σ p N (a + b)ᴺ/N! plus a corner within 2 (\|a\| + \|b\|)ᴹ/M! |
| closing | `equal_of_gap_le` | two numbers are equal when partial sums in their cuts differ by at most that shrinking bound |
| the formulas | `cos_add_equal`, `sin_add_equal` | cos (a + b) ≈ cos a cos b − sin a sin b and sin (a + b) ≈ sin a cos b + cos a sin b, for fractions a, b |

## What is still open

- **Steps 3 and 4.** (Step 2, cos and sin at a number, is done on
  [9.2.5.4.10](../9_2_5_4_10__cos-of-a-number/README.md).) The link between Gregory's sum and the angle of 1 + ix,
  and Machin's product with doubling to reach cos (π/2) = 0.

## Assumptions

- a and b are fractions; cos and sin are the brackets of page 9.2.5.4.1 and 9.2.5.4.5.

## Known vs new

- **Known:** the angle addition formulas (Ptolemy's chord table, about 150; as series, Euler 1748). Mathlib:
  `Real.cos_add`, `Real.sin_add`.
- **Reframed (ours):** the same on brackets of fractions in core Lean, with the signs adding like powers of i and
  one product lemma for both formulas. Not new math.

## Files

- [`Lean_9_2_5_4_9__AngleAddition.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_9__AngleAddition.lean): the theorems.
- [`figures.py`](figures.py) draws [figures/angle-addition.png](figures/angle-addition.png) with exact fractions and checks the corner bound; its output is in [figures_output.txt](figures_output.txt).
