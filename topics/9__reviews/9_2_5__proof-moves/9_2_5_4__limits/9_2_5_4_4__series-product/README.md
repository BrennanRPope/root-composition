# The series product: exp (a + b) = exp a · exp b (Dec 12, 2026)

**Tree [9.2.5.4.4-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_4__SeriesProduct.lean`

## What this is

Multiplying two series term by term, used to prove exp (a + b) = exp a · exp b and exp x · exp (−x) = 1 exactly, on
numbers made of brackets of fractions. Brennan, Dec 12, 2026: "Yes, after caching". Status: working. Parent:
[9.2.5.4 Limits](../README.md); the step before is [9.2.5.4.3 Equality of numbers](../9_2_5_4_3__equality/README.md).
Lean: [`Lean_9_2_5_4_4__SeriesProduct.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_4__SeriesProduct.lean),
core Lean only, no `sorry`.

![Left: the 8 × 8 square of products, the triangle that is exp (a + b) and the corner left over. Right: for exp 1 · exp (−1), the corner's size and the bound Lean proves for it](figures/series_product.png)

## The picture

Keep the first M terms of exp a and of exp b and multiply. Every term of one meets every term of the other, so the
product is an M × M square of pieces aⁱ/i! · bʲ/j! (left). Each diagonal i + j = s adds up to exactly (a + b)ˢ/s!:
that is the binomial theorem with s! divided out. So the blue triangle is exactly the first M terms of exp (a + b).

What is left over is the red corner, i + j ≥ M. Every piece in it is at most the matching piece for |a| and |b|,
so the whole corner is at most the terms of exp (|a| + |b|) from M to 2M, and those add to at most twice the M-th
term. That halves away (right, for a = 1 and b = −1, where the product should be exp 0 = 1). So at every step the
two numbers hold points as close as you like, and they are one number.

That last step is a new candidate move, **yield equal by close points at every step**: two numbers are equal when
at every step each has a point in its bracket and the two points come within any ε. The shared-point move of
page 9.2.5.4.3 is the case ε = 0; here the two points never quite meet, they only close in.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| diagonals | `diag_exp` | Σ over i + j = s of aⁱ/i! · bʲ/j! is (a + b)ˢ/s! |
| square = triangle + corner | `expSum_mul_expSum` | (first M of exp a)(first M of exp b) = first M of exp (a + b) + corner |
| corner by sizes | `corner_bound`, `corner_le_tail` | the corner is within the corner for \|a\|, \|b\|, which is at most the series of \|a\| + \|b\| from M to 2M |
| the gap | `product_gap_le` | the gap is at most 2 · (\|a\| + \|b\|)ᴹ/M! once M is past the start |
| partial sums inside | `expSum_holds_in_exp` | far enough along, a partial sum sits inside any cut of exp x, either sign of x |
| the move | `yield_equal_by_close_points_at_every_step` (candidate, query level) | close points at every step make two numbers equal |
| uses | `exp_add_equal_mul`, `exp_mul_exp_neg_equal_one` | exp (a + b) = exp a · exp b; exp x · exp (−x) = 1, as constructive reals |

Also here since Dec 13, 2026 (moved from [9.2.5.4.10](../9_2_5_4_10__cos-of-a-number/README.md) so [9.2.5.4.16](../9_2_5_4_16__number-curves/README.md) can use them): products of things inside a window (`mul_within`, `sign_within`) and the term bounds `expTerm_le_of_le`, `expTerm_within`, `expTerm_succ_close`.

## What comes next

- **sin**, and cos² + sin² = 1 by the same product: done Dec 12, 2026 on [9.2.5.4.5](../9_2_5_4_5__sin/README.md).
- **log past 2**, by exp (a + b) = exp a · exp b.
- **Integrals and Gamma** for the Lee–Yang peak and stretch bounds.

## Assumptions

- a and b are fractions; exp is the bracket of page 9.2.5.4.1. The proof shows the brackets equal (≈ of page
  9.2.5.4.3); the statement is a plain `=` between the constructive reals of page [9.2.5.4.53](../9_2_5_4_53__constructive-reals/README.md) (Dec 17, 2026).
- No real-number type, no quotient, no choice across steps: the closing step M is worked out from the halving of the
  terms of exp (|a| + |b|).

## Known vs new

- **Known:** the Cauchy product of two series and Mertens' theorem (1875); exp (a + b) = exp a · exp b is classical.
  Mathlib proves `Real.exp_add` and `Complex.exp_add`, through `tsum_mul_tsum_eq_tsum_sum_antidiagonal`.
- **Reframed (ours):** the same in core Lean on brackets of fractions, with the corner bounded by 2 · (|a| + |b|)ᴹ/M!
  outright. The move yield equal by close points at every step is ours as a named step; as math it is the usual
  "within every ε" test for equal limits. Not new math.

## Files

- [`Lean_9_2_5_4_4__SeriesProduct.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_4__SeriesProduct.lean): the definitions and theorems.
- [`figures.py`](figures.py) draws [figures/series_product.png](figures/series_product.png) with exact fractions; its output, including the diagonal check for a = 1, b = 1/2, is in [figures_output.txt](figures_output.txt).
