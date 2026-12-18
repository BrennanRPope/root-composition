# cos and sin of a number (Dec 13, 2026)

**Tree [9.2.5.4.10-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_10__CosOfNumber.lean`

## What this is

cos and sin of any number, not only of a fraction: `cosOfNumber X` and `sinOfNumber X` for a number X (a run of
brackets of fractions, such as π/4). It is step 2 of 4 toward cos (π/2) = 0, the plan Brennan approved on Dec 13,
2026 ("Build it in that order") after asking "Let's prove that pi is the turning point of cos". Status: working.
Parent: [9.2.5.4 Limits](../README.md); builds on [9.2.5.4.9 angle addition](../9_2_5_4_9__angle-addition/README.md)
and [9.2.5.4.5 sin](../9_2_5_4_5__sin/README.md). Lean:
[`Lean_9_2_5_4_10__CosOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_10__CosOfNumber.lean),
core Lean only, no `sorry`.

![Left: the brackets for cos of the number π/4 narrow at every step. Right: cos's partial sums at two fractions differ by at most their distance times a fixed bound](figures/cos-of-a-number.png)

## The picture

cos moves slowly: nudge the angle a little and cos moves a little (right). In the series this is one line on the
terms, sᵏ⁺¹/(k+1)! − tᵏ⁺¹/(k+1)! is within |s − t| · Mᵏ/k! when s and t are inside [−M, M], so whole partial sums
are within |s − t| times one fixed bound, the ceiling C(M) on e^M's partial sums (`expSumCeiling M`, proved on
[9.2.5.4.16](../9_2_5_4_16__number-curves/README.md)).

So cos of a number X is built from X's own brackets. At step k, take cos's partial sum at X's lower cut and widen it
twice: by the rest of the series, and by C(M) times the width of X's bracket. Wherever X really is inside its
bracket, cos of it is inside the widened cut. These cuts never cross, and they close in as X's brackets do (left,
π/4 from Machin's cuts: nine digits by step 8). A number made from cuts that never cross and close in is built once,
by `ofConsistentCuts` (keep the largest lower cut and the smallest upper cut so far).

Everything else comes from one fact, `cosOfNumber_holds`: at step n, cos's partial sum at any fraction inside X's
step-n bracket, taken far enough, is inside cos X's step-n bracket. With it, each identity for numbers is the
identity for fractions at a point of X's bracket.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| terms move slowly (now on [9.2.5.4.4](../9_2_5_4_4__series-product/README.md)) | `expTerm_within`, `expTerm_succ_close` | for s, t in [−M, M]: \|sᵏ/k!\| ≤ Mᵏ/k!, and the (k+1)-th terms are within \|s − t\| · Mᵏ/k! |
| e^M's partial sums have one ceiling (proved on [9.2.5.4.16](../9_2_5_4_16__number-curves/README.md), cited here) | `NumberCurves.expSumCeiling`, `NumberCurves.expSum_le_ceiling` | 1 + M + ⋯ + Mᴺ⁻¹/(N−1)! ≤ C(M) = (the sum up to exp M's start K) + 2·Mᴷ/K! for every N, since past K each term is at most half the one before. Picture: every partial-sum bar of e^M stays under one horizontal line, so the slope bound below never grows with the length |
| series moves slowly | `series_close_of_points_close` | cos's (or sin's) partial sums at s and t are within \|s − t\| · C(M), for every length. Picture: right panel, the gap between the two partial sums sits under the straight line \|s − t\| · C(M) |
| series settled | `series_settled` | past exp M's start, more terms move the partial sum by at most 2 · Mᴷ/K! |
| a number from cuts (now on [9.2.5.4.3](../9_2_5_4_3__equality/README.md)) | `runMax`, `runMin`, `ofConsistentCuts`, `ofConsistentCuts_holds` | cuts that never cross and close in make a number |
| cos and sin of a number | `trigLo`, `trigHi`, `trigOfNumber`, `cosOfNumber`, `sinOfNumber` | the widened cuts, and the numbers they make |
| the one fact | `series_between_cuts`, `cosOfNumber_holds`, `sinOfNumber_holds` | partial sums at any fraction in X's step-n bracket sit in the step-n bracket of cos X (sin X) |
| fractions as before | `cosOfNumber_ofRat_equal`, `sinOfNumber_ofRat_equal` | cos of the fraction t, as a number, is the old cos t (sin likewise) |
| equal in, equal out | `cosOfNumber_congr`, `sinOfNumber_congr` | X = Y gives cos X = cos Y and sin X = sin Y |
| the circle | `cos_sq_add_sin_sq_of_number` | cos² X + sin² X = 1 for every number X |
| angle addition | `cosOfNumber_add_equal`, `sinOfNumber_add_equal` | cos (X + Y) = cos X cos Y − sin X sin Y and sin (X + Y) = sin X cos Y + cos X sin Y for numbers |

## What is still open

- **Steps 3 and 4: done Dec 13, 2026** on [9.2.5.4.11](../9_2_5_4_11__gregory-angle/README.md) and
  [9.2.5.4.12](../9_2_5_4_12__cos-half-pi/README.md): cos (π/2) = 0.

## Assumptions

- A number is a bracket of fractions (page 9.2.5.4); cos and sin of a fraction are the brackets of pages 9.2.5.4.1
  and 9.2.5.4.5. The ceiling C(M) = `expSumCeiling M` uses M = |X's lower cut at step 0| + |X's upper cut at step 0|.

## Known vs new

- **Known:** cos and sin are continuous (in fact Lipschitz with constant 1), so they carry over from the rationals to
  the reals (the extension of a uniformly continuous function; Cauchy 1821, textbook). Mathlib defines `Real.cos`
  and `Real.sin` on ℝ from the start, through `Complex.exp`.
- **Reframed (ours):** the extension done by hand on brackets in core Lean, with a cruder constant (C(M), not
  1) that needs no derivative. Not new math.

## Files

- [`Lean_9_2_5_4_10__CosOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_10__CosOfNumber.lean): the theorems.
- [`figures.py`](figures.py) draws [figures/cos-of-a-number.png](figures/cos-of-a-number.png) with exact fractions, the same cuts as Lean, and checks that they never cross; its output is in [figures_output.txt](figures_output.txt).
