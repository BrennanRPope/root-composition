# e to a complex number, and how eˣ bends (Dec 27, 2026)

**Tree [9.2.5.4.57-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_57__ExpOfComplex.lean`

## What this is

e, cosine and sine as functions on the constructive reals, and e^(x + iy) as a pair of them: grow by eˣ, turn by y. With them come the
three bounds the cosine area needs. Built for [9.2.5.4.60](../9_2_5_4_60__cosine-area-off-the-line/README.md), where a wave cos(zx) at a complex z is two of these arrows. Status: working; proved in Lean. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_57__ExpOfComplex.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_57__ExpOfComplex.lean), core Lean only, no `sorry`, no choice, no real-number type.

## The picture

![Left: a chord of the curve above it and the tangent line below. Right: the straight way from 1 to e^z](figures/exp-of-complex.png)

- **Tangent and chord.** The line 1 + x touches eˣ at 0 and is never above it. Slide the touching point to c, and the whole curve is
  above that tangent. So a weighted mean of two heights is above the height at the mean exponent (left).
- **The straight way.** Turning by y and growing by eˣ at once moves the tip of an arrow along a spiral. The straight way from 1 to
  the tip is at most eˣ·|z| (right), because the growth eˣ − 1 is at most eˣ·x and a chord is no longer than its arc.

## What is proved

| Piece | Lean | What it says |
|---|---|---|
| Exponents add | `expOfComplex_add` | e^(z + w) = e^z·e^w |
| Length | `squaredNorm_expOfComplex` | \|e^z\|² = (eˣ)², x the real part |
| Tangent line | `one_add_le_expOfConstructiveReal` | 1 + x ≤ eˣ for every x, on both sides of 0 |
| Weighted mean | `weighted_mean_of_exponentials_at_least_exponential_of_mean` | l·eˢ + m·eᵗ ≥ (l + m)·e^c when l·s + m·t = (l + m)·c and l, m ≥ 0 |
| Chord and arc | `two_sub_two_mul_cosOfConstructiveReal_le_sq` | 2 − 2·cos x ≤ x² for every x |
| A small step | `squaredNorm_expOfComplex_sub_one_le` | \|e^z − 1\|² ≤ (eˣ)²·\|z\|² when x ≥ 0 |

## Assumptions

- Numbers are constructive reals over any choice-free ordered field with whole numbers above every element (page 9.2.5.4.53).
- The small-step bound asks that the real part of z is not negative.

## Known vs new

- **Known:** all of it. e to a complex number is Euler's (1748); the weighted mean is the convexity of exp, also called weighted AM–GM.
- **Reframed:** the weighted mean is proved from the tangent line alone, with weights that need not add to 1, so one fact serves both
  x^p with p ≥ 1 and T^a with a ≤ 1 on page [9.2.5.4.61](../9_2_5_4_61__one-minus-power-weight/README.md).

## Files

- [`Lean_9_2_5_4_57__ExpOfComplex.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_57__ExpOfComplex.lean): the theorems; worked values in
  [`FusedAlgebraTest`](../../../../../lean-library/FusedAlgebraTest/Lean_9_2_5_4_57__ExpOfComplex.lean).
- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt): the picture and the checks on a grid.
