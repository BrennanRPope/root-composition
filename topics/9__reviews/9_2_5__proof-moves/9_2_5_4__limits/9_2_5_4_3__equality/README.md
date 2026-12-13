# Equality of numbers (Dec 12, 2026)

**Tree [9.2.5.4.3-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_3__Equality.lean`

## What this is

When two numbers made of brackets of fractions (page [9.2.5.4](../README.md)) are the same number. Brennan, Dec 12,
2026: "Build equality next". Status: working. Parent: [9.2.5.4 Limits](../README.md); the step before is
[9.2.5.4.2 Adding and multiplying numbers](../9_2_5_4_2__arithmetic/README.md). Lean:
[`Lean_9_2_5_4_3__Equality.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_3__Equality.lean),
core Lean only, no `sorry`.

![Left: the brackets of e and of exp 1 overlap at every step. Right: e and the fraction 2.7183 part at step 5](figures/equality.png)

## The picture

Two numbers are equal when their brackets share a point at every step. On the left, e built from 1/k! (page 9.2.5.4)
and exp 1 built from its series (page 9.2.5.4.1) have different cuts, but at every step the two brackets overlap,
so they are one number. On the right, e and the fraction 2.7183 share a point for five steps, then part for good: two
different numbers. Once brackets part they stay apart, because lower cuts only climb and upper cuts only come down.

The same picture gives the usual laws of arithmetic. Adding or multiplying keeps the points: if p is inside x's
bracket and q inside y's, then p + q is inside the sum's bracket and p · q inside the product's. So x · y and y · x
both hold the fraction p · q = q · p at every step, and are equal. Every law of fractions carries over this way.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| equality | `Bracket.Equal`, written x ≈ y | x ≤ y and y ≤ x |
| the move | `yield_equal_by_shared_point_at_every_step` (candidate) | a shared point at every step makes two numbers equal |
| and back | `shared_point_of_equal`, `equal_iff_shared_point` | equal numbers share a point at every step (the larger lower cut) |
| a fraction | `equal_ofRat_iff` | x equals the fraction q exactly when q is in every bracket |
| an equivalence | `equal_refl`, `equal_symm`, `equal_trans` | |
| points kept | `add_holds`, `neg_holds`, `sub_holds`, `scale_holds`, `mul_holds` | sums and products of points inside the brackets stay inside |
| equal in, equal out | `add_congr`, `neg_congr`, `mul_congr`, `le_of_equal_le` | |
| the laws | `add_comm`, `add_assoc`, `add_zero`, `sub_self`, `mul_comm`, `mul_assoc`, `mul_one`, `mul_add`, `mul_sub_add`, `mul_ofRat_equal` | swap, regroup, spread, 0 and 1 do nothing, x − x = 0, (x − y)(x + y) = x² − y² |
| uses | `e_equal_exp_one`, `exp_zero_equal_one` | the two builds of e are one number; exp 0 = 1 exactly |

Also here since Dec 13, 2026 (moved from [9.2.5.4.10](../9_2_5_4_10__cos-of-a-number/README.md) so [9.2.5.4.16](../9_2_5_4_16__number-curves/README.md) can use it): a number from cuts that never cross and close in (`runMax`, `runMin`, `ofConsistentCuts`, `ofConsistentCuts_holds`).

## What comes next

- **exp(x) · exp(−x) = 1 exactly**, and exp(a + b) = exp a · exp b: done Dec 12, 2026 on
  [9.2.5.4.4 The series product](../9_2_5_4_4__series-product/README.md).
- **sin**, by the alternating builder of 9.2.5.4.1; then cos² + sin² = 1 and log past 2 by the same Cauchy product.
- **Integrals and Gamma** for the Lee–Yang peak and stretch bounds.

## Assumptions

- Numbers are brackets of fractions (page 9.2.5.4); nothing here uses real numbers or a quotient. Equality is a
  relation (≈), not Lean's `=`: two different brackets can be the same number.
- The shared point is chosen at each step separately; no choice across steps is needed.

## Known vs new

- **Known:** equality of Cauchy sequences (Cauchy, Méray, Cantor); nested intervals; the containment property of
  interval arithmetic (Moore, 1966); every field law of the real numbers. Mathlib builds `Real` as a quotient of
  Cauchy sequences and proves it a field (`Real.instField`).
- **Reframed (ours):** equality as a shared point at every step, one candidate move that gives every law of fractions
  to numbers, in core Lean with no quotient. Not new math.

## Files

- [`Lean_9_2_5_4_3__Equality.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_3__Equality.lean): the definitions and theorems.
- [`figures.py`](figures.py) draws [figures/equality.png](figures/equality.png) from the same definitions with exact fractions; its output is in [figures_output.txt](figures_output.txt).
