# Falling, convex weights on a turning arrow (Dec 27, 2026)

**Tree [9.2.5.4.55-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_55__FallingConvexWeights.lean`

## What this is

The whole-step form of rung 12 of the bound ladder toward Lee–Yang
([docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md)): weights that fall to 0 and bend up never give a turning
arrow a negative total of shadows. The rung itself is about curves, "a falling, convex curve has a cosine area that is not
negative", and stays open; this is the step under it. One argument for every arrow, every such list of weights and every
number of turns. Status: working; proved in Lean. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_55__FallingConvexWeights.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_55__FallingConvexWeights.lean),
core Lean only, no `sorry`, no choice, no real-number type.

## The picture

![Left: arrows laid end to end, each turned from the last. Right: falling weights that bend up](figures/falling-convex-weights.png)

Take an arrow z on the unit circle and turn it 0, 1, 2, … times. Its shadow after j turns is Re(zʲ), a cosine if you like
angles. Weigh the shadows by h 0, h 1, h 2, … and add them up: h 0 + 2·Σ h j·Re(zʲ). The shadows go up and down, so nothing
says at first which sign wins. Added up another way, every piece is plainly not negative:

> the total = Σ (the bend of the weights at j) × (the squared length of the first j + 1 arrows laid end to end), once the weights
> have reached 0 and stay there

- **Left.** Lay the arrows end to end. The orange line from the start to each stop has a squared length, never negative.
- **Right.** The bend at j, h j − 2·h(j + 1) + h(j + 2), is not negative when each weight sits on or below the line joining its
  neighbors. The area pages count the bend the other way (page [9.2.5.9.1.7](../../9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_7__steady-curves/README.md):
  twice the middle less the two neighbours).

## How it is proved

One running account, folded once. Write S n for the first n arrows laid end to end.

| Step | Equation | Shape |
|---|---|---|
| add an arrow at the front | S(n + 1) = 1 + z·S n | turn the whole chain, start it with 1 |
| what it does to the length | \|S(n + 1)\|² = \|S n\|² + 1 + 2·Re(z·S n) | turning keeps lengths; the new first arrow adds 1 and twice its overlap with the turned chain |
| keep an account | r n = (h n − h(n + 1))·\|S n\|² + h n·(1 + 2·Re(z·S n)) | what is still owed at the end |
| its change at each step | r(j + 1) − r j = 2·h(j + 1)·Re(zʲ⁺¹) − (bend at j)·\|S(j + 1)\|² | shadows in, bends out |
| fold (collapse) | the two sums differ by r N − r 0, and r 0 = h 0 | the steps telescope |

If h N = 0 and the weights don't rise after it, what is left at the end is not negative either.

## What is proved

| Piece | Lean | What it says |
|---|---|---|
| The identity | `weighted_shadow_total_equal_bends_times_squared_lengths` | the total equals the bends times the squared lengths plus the end term, for any weights, in any commutative ring |
| The bound | `falling_convex_weights_give_nonnegative_shadow_total` | with h N = 0, h(N + 1) ≤ h N and no bend below 0 before N, the total is not negative |

The bound holds for every notion of "not negative" the library has: ordered fields, and the constructive reals, where a sign can't
always be decided.

[`figures.py`](figures.py) checks the identity with exact fractions at three turns ([output](figures_output.txt)). Weights that
bend down (144 − j²) keep the identity and break the bound, so the bend is needed.

## What it would take to reach rung 12

- **From steps to a curve.** Cut the curve into equal steps and let the steps shrink: the total becomes the area under
  h(x)·cos(x). The area pages have the bound for the corners a cut leaves ([9.2.5.9.1.1](../../9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_1__curved-edges/README.md)),
  for curves with a top speed.
- **The arrow for a small angle.** z = cos δ + i·sin δ for each step δ, with cos and sin at numbers (pages 9.2.5.4.1 and
  9.2.5.4.5).
- **Bends and ends.** A convex curve read at equal steps gives weights with no bend below 0, and the first shadow counts half,
  which is what makes the sum the area.
- **Not negative in the limit.** A bare notion of not negative doesn't promise it when the steps shrink, so it has to be shown for the
  constructive reals. That part is done: `nonneg_of_nonneg_add_ofQ` on page [9.2.5.4.59](../9_2_5_4_59__weighted-area/README.md).
- **Out to infinity.** Rung 12 is used for a curve that never quite reaches 0. The end term then stays, with |S N|² growing as the
  steps shrink, so the curve's slope has to die out as well as its height.

## Assumptions

- z is a pair of ring elements with squared size 1. No angle, cosine or limit is used.
- The weights are 0 at N and don't rise at the next step. Weights that never reach 0 keep the end term of the identity.

## Known vs new

- **Known:** all of it. The squared length is the Fejér kernel, the sum's sign for convex coefficients is classical, and the
  bound for curves is Pólya's. The method is summation by parts twice. Sources:
  - L. Fejér, *Sur les fonctions bornées et intégrables*, C. R. Acad. Sci. Paris 131 (1900), 984–987.
  - A. Zygmund, *Trigonometric Series*, vol. I, ch. V, Theorem 1.5: a cosine series with convex coefficients that go to 0. Known
    here through arXiv 1105.5145, which cites it; the book was not opened.
  - G. Pólya, *Über die Nullstellen gewisser ganzer Funktionen*, Math. Z. 2 (1918), 352–383, and *Remarks on characteristic
    functions*, Proc. Berkeley Symp. (1949), 115–123.
- **Reframed:** the statement with an arrow in place of an angle, and one account in place of two summations, so it holds over
  any commutative ring with a notion of not negative, without choice.

## Files

- [`Lean_9_2_5_4_55__FallingConvexWeights.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_55__FallingConvexWeights.lean): the theorems; worked values in
  [`FusedAlgebraTest`](../../../../../lean-library/FusedAlgebraTest/Lean_9_2_5_4_55__FallingConvexWeights.lean).
- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt): the picture and the exact check.
