# Adding and multiplying numbers (Dec 12, 2026)

**Tree [9.2.5.4.2-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_2__Arithmetic.lean`

## What this is

Adding, subtracting, scaling and multiplying the numbers of page [9.2.5.4](../README.md), which are brackets of
fractions. Brennan, Dec 12, 2026: "Build it". Status: working. Parent: [9.2.5.4 Limits](../README.md); the step
before is [9.2.5.4.1 exp, log and cos](../9_2_5_4_1__exp-log-cos/README.md). Lean:
[`Lean_9_2_5_4_2__Arithmetic.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_2__Arithmetic.lean),
core Lean only, no `sorry`. The gap it fills is listed on [docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md).

![Left: e · e as squares, lower cut times lower cut inside, upper times upper outside. Right: the gap at each step for e, e + e, e · e and e · exp(−1)](figures/arithmetic.png)

## The picture

A number is a bracket that keeps narrowing. To multiply two numbers at or above 0, multiply the lower cuts and the
upper cuts: on the left, e · e lies between the inner square's area and the outer square's area, and the band between
them is the product's gap. It is at most (top of x)·(gap of y) + (top of y)·(gap of x), so it closes as the two gaps
close (right). Adding is cut by cut, and its gap is the two gaps added. For signs that can be negative, each number is
first slid up until it sits at or above 0, the slid numbers are multiplied, and the slides are taken back off:
xy = (x + a)(y + b) − a·y − b·x − ab.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| add, neg, sub | `Bracket.add`, `neg`, `sub` | cut by cut; neg flips the bracket |
| scale by a fraction | `Bracket.scale` | each cut times c, flipped when c < 0 |
| multiply, at or above 0 | `Bracket.mulOfNonneg` | lower × lower, upper × upper |
| multiply, any signs | `Bracket.mul` | slide up, multiply, slide back |
| order carries through | `add_le_add`, `mulOfNonneg_le_mulOfNonneg` | a bound on each input is a bound on the sum or product |
| fractions agree | `add_ofRat`, `scale_ofRat`, `mul_ofRat` | adding or multiplying fractions as numbers gives the usual answer (any signs) |
| first uses | `one_add_sq_le_exp_mul_exp`, `exp_one_sq_three_places`, `exp_mul_exp_neg_near_one` | (1 + x)² ≤ eˣ · eˣ for x ≥ 0; 7.389 ≤ e · e ≤ 7.390; 0.999 ≤ e · exp(−1) ≤ 1.001 |

No new move was needed. The first uses each end in **yield bound of limit by every cut** or **yield floor of limit by
every cut** (page 9.2.5.4), with the order facts carrying the bound through the sum or product. The arithmetic itself
is building steps, not moves: Mathlib has the same facts (`Filter.Tendsto.add`, `Filter.Tendsto.mul`), so by the move
set 2.0 rule they stay plain definitions and lemmas.

## What comes next

- **exp x · exp(−x) = 1 exactly**, and cos² + sin² = 1, need equality of numbers (two numbers are equal when their
  brackets overlap at every step). The decimal check above is the first sign; the exact statement is next.
- **log past 2**, from log(ab) = log a + log b.
- **sin**, by the alternating builder of 9.2.5.4.1.
- **Integrals and Gamma**: a Riemann sum with brackets on each side, then Gamma at a fraction, which the Lee–Yang
  peak and stretch bounds need.

## Assumptions

- Numbers are brackets of fractions (page 9.2.5.4); nothing here uses real numbers.
- `mulOfNonneg` needs both first lower cuts at or above 0; `mul` removes that by sliding, at the price of a wider
  first bracket.
- The decimal checks are kernel computations of one cut each (`decide +kernel`).

## Known vs new

- **Known:** interval arithmetic (Moore, 1966); the sum and product of limits; Cauchy's construction of the reals.
  Mathlib: `Real` as a field, `Filter.Tendsto.add`, `Filter.Tendsto.mul`.
- **Reframed (ours):** the same on brackets of fractions in core Lean, in the Root Composition Language, so the
  Lee–Yang bounds can be stated on these numbers. Not new math.

## Files

- [`Lean_9_2_5_4_2__Arithmetic.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_2__Arithmetic.lean): the definitions and theorems.
- [`figures.py`](figures.py) draws [figures/arithmetic.png](figures/arithmetic.png) from the same definitions with exact fractions; its output is in [figures_output.txt](figures_output.txt).
