# Falling, concave weights on a turning arrow (Dec 27, 2026)

**Tree [9.2.5.4.56-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_56__FallingConcaveWeights.lean`

## What this is

The theorem is Pólya's (1918): a falling, concave curve has a cosine transform with only real zeros. This page gives it a proof
from identities. **This page has the whole-step form in Lean; the curve form is in Lean on
[9.2.5.4.60](../9_2_5_4_60__cosine-area-off-the-line/README.md).**

The partner of [9.2.5.4.55](../9_2_5_4_55__falling-convex-weights/README.md). There, weights that fall to 0 and bend up never
give a turning arrow a negative total. Here the weights bend down, and the total is zero only when the arrow has length 1. It
is the whole-step form of the fact that the Lee–Yang curves (1 − xᵖ)ᵃ have a cosine area with only real zeros when p ≥ 1 and
0 < a ≤ 1 ([2.2.5](../../../../2__shapes/2_2_5__shape-dial-survey/README.md)), which rests there on a cited theorem. One
argument covers every such list of weights. Status: working; the whole-step form is proved in Lean here, the curve form on 9.2.5.4.60. Parent:
[9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_56__FallingConcaveWeights.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_56__FallingConcaveWeights.lean),
core Lean only, no `sorry`, no choice, no real-number type.

## The picture

![Left: three lists of weights falling to 0. Right: the zeros of the totals for the two bent lists](figures/falling-concave-weights.png)

Take an arrow w and its undoing v = 1/w. Turn both 0, 1, 2, … times, weigh the turns by h 0, h 1, h 2, …, and add up:
h 0 + Σ h j·(wʲ + vʲ). On the unit circle v is the mirror of w, and this is the total of shadows from the page before.

- **Weights that bend up** (orange): the total is positive all round the circle here, so its zeros sit off it, in pairs w and 1/w.
- **Weights that bend down** (blue): every zero is on the circle.
- **The straight line** is where the two meet: its zeros are on the circle and come in twos.

## How it is proved

Write S n for the first n arrows laid end to end, and d i for how much the i-th fall of the weights exceeds the one before (d 0 is
the first fall). The weights bend down exactly when the falls keep growing, so every d i is not negative.

| Step | Equation | Shape |
|---|---|---|
| sum by parts once | (w − 1)·total = Σ (fall at j)·(wʲ⁺¹ − vʲ) | only the falls are left, on the arrow forward and backward |
| read the falls as boxes | P = Σ d i·wⁱ·S(N − i), and its reverse Q = Σ d i·S(N − i) | box i covers the turns from i on; the reverse pushes every box to the start |
| if the total is 0 | wᴺ·P = Q | the stack, turned N times, is its own reverse |
| two boxes | 2·Re(S̄(i + m)·(wⁱ − 1)·S m) = \|S i\|²(\|w\|²ᵐ − 1) + \|S m\|²(\|w\|²ⁱ − 1) | cut i + m arrows after i, or after m; the two cross terms cancel |
| take the bottom box off | \|P\|² − \|Q\|² = (\|w\|² − 1)\|P′\|² + (\|P′\|² − \|Q′\|²) + Σ d 0·d i·(two boxes) | the shorter stack, and the bottom box against each box above it |

When |w| > 1 every term in the last line is not negative, so |Q| ≤ |P|. But a zero total makes |Q| = |w|ᴺ·|P|, which is longer
than |P| unless P = 0. Then every term in the last line is 0, so every box is empty and every weight is 0. Swapping w and v
covers |w| < 1.

**A step that didn't work.** The first try compared the boxes in pairs, hoping that every pair would come out not negative on
its own. It doesn't: some pairs of boxes, neither of them the bottom one, come out negative. Only the pairs with the bottom box are always
fine, which is why the proof takes boxes off from the bottom.

## What is proved

| Piece | Lean | What it says |
|---|---|---|
| Two boxes | `two_mul_re_conjugate_arrowSum_add_mul_eq_boxExcess` | the identity above, for any arrow |
| One box off | `squaredNorm_boxStack_succ_sub_squaredNorm_reversedBoxStack` | the identity above, with no division |
| The reverse is never longer | `reversed_boxes_never_longer_outside_the_unit_circle` | for \|w\|² ≥ 1 and boxes that are not negative |
| By parts | `sub_one_mul_add_rsum_eq_rsum` | for any weights that end at 0 |
| Zeros only on the circle | `falling_concave_weights_with_zero_total_off_the_unit_circle_are_zero` | off the circle, a zero total means every weight is 0 |
| How far from zero | `falling_concave_weights_total_off_the_unit_circle_at_least_a_margin` | for an arrow of length r > 1, \|(w − 1)²·total\| ≥ (r − 1)·h 0·r·(1 − r⁻ᴺ), with both sides squared |

They hold over any commutative ring with a notion of "not negative". The zeros row also asks that |w|² − 1 have an inverse, which is
how a constructive number says it isn't 0; the margin row asks for the length r, its inverse and a half. [`figures.py`](figures.py) checks the identities with exact fractions and draws the zeros
([output](figures_output.txt)).

## The curve, by hand, with a margin

This is the argument by hand; page 9.2.5.4.60 has it in Lean. Let W be continuous on [0, 1], concave, falling from 1 to 0, and G(z) = ∫₀¹ W(x) cos(zx) dx. For z = u − iv
with v > 0:

> |G(z)| ≥ v·(1 − e^(−v)) / (2|z|²)

G is even, so the same holds above the line, and G has only real zeros. The bound is the same for every such curve.

1. For |w| = R > 1, (w − 1)P = Σ d i·(wᴺ − wⁱ), so |w − 1|·|P| ≥ Σ d i·(Rᴺ − Rⁱ) ≥ (R − 1)·h 0.
2. With the steps above, |total| ≥ (R − 1)·R·(1 − R^(−N))·h 0 / |w − 1|². Steps 1 and 2 are in Lean (the margin row).
3. Take h j = W(j/N) and w = e^(iz/N). Divided by N, the total goes to 2·G(z). Divided by N, the right side goes to
   v(1 − e^(−v))/|z|², because N(R − 1) → v, R^(−N) = e^(−v) and N|w − 1| → |z|.

For (1 − xᵖ)ᵃ with p ≥ 1 and 0 < a ≤ 1: 1 − xᵖ is concave, and the power a keeps it concave. The slope at x = 1, which has no bound
when a < 1, is never used. At p = a = 1 the bound can't be raised: near a double zero of (1 − cos z)/z² the ratio goes to 1.

In Lean the curve form is on [9.2.5.4.60](../9_2_5_4_60__cosine-area-off-the-line/README.md), and (1 − xᵖ)ᵃ for constructive reals p
and a on [9.2.5.4.61](../9_2_5_4_61__one-minus-power-weight/README.md).
For a above 1 the curve bends up near x = 1, so this argument stops; the zeros need not leave the line, and page 2.2.5 has another proof
for part of that range.

## Assumptions

- w has an undoing v, and |w|² − 1 is not negative and has an inverse. No angle, cosine or limit is used in the Lean part.
- The weights end at 0, fall at the first step, and bend down at every step before the end.
- The curve form uses sums over equal steps of a continuous function, and the first-order size of e^(iz/N) − 1.

## Known vs new

- **Known:** that a falling, concave curve has a cosine transform with only real zeros is Pólya's (1918, *Über die
  Nullstellen gewisser ganzer Funktionen*, Math. Z. 2; page [9.2.5.4.60](../9_2_5_4_60__cosine-area-off-the-line/README.md) says which form each later paper gives). That rising coefficients keep a polynomial's zeros in the
  unit disk is Eneström's (1893) and Kakeya's (1912), and taking a polynomial down one degree at a time against its reverse is Schur's
  and Cohn's.
- **Reframed:** the same road with each cited theorem replaced by an identity, so nothing is divided and equal falls need no separate case.
- **Unsure:** the two-box identity in this form and the explicit margin. A short search (three web searches, [arXiv 2110.01885](https://arxiv.org/abs/2110.01885) and
  Dimitrov and Rusev's survey of zeros of Fourier transforms) didn't turn them up; Pólya's paper itself was not read.

## Files

- [`Lean_9_2_5_4_56__FallingConcaveWeights.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_56__FallingConcaveWeights.lean): the theorems; worked values in
  [`FusedAlgebraTest`](../../../../../lean-library/FusedAlgebraTest/Lean_9_2_5_4_56__FallingConcaveWeights.lean).
- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt): the picture and the exact checks.
