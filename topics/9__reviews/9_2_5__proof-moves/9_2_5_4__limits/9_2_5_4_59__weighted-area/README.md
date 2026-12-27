# The area under a falling weight times a wave (Dec 27, 2026)

**Tree [9.2.5.4.59-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_59__WeightedArea.lean`

## What this is

The box areas of page 9.2.5.4.26 need a height that is a rising curve times a falling one. A wave both rises and falls. This page
gives the area under a falling weight times any curve that never falls faster than some speed, and shows that sampled sums settle to
it. Built for [9.2.5.4.60](../9_2_5_4_60__cosine-area-off-the-line/README.md). Status: working; proved in Lean. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_59__WeightedArea.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_59__WeightedArea.lean), core Lean only, no `sorry`, no choice, no real-number type.

## The picture

![Left: a wave, a ramp and their sum, which only rises. Right: sampled sums settling to the area](figures/weighted-area.png)

Add a ramp as steep as the wave's steepest fall. The sum only rises (left), so weight times sum has a box area. The weight times the
ramp alone has one too. Take the second from the first and the ramp is gone:

∫ F·g = ∫ F·(g + L·t + M) − ∫ F·(L·t + M).

The samples of F·g on finer grids settle to that number (right), which is what lets a fact about whole-step totals become a fact about
the area.

## What is proved

| Piece | Lean | What it says |
|---|---|---|
| Weighted area | `weightedArea` | the difference of the two box areas |
| Samples settle, one shape | `sample_sums_settle_to_the_area` | from some grid on, within ε, for any box heights |
| Samples settle, weight times curve | `sample_sums_settle_to_the_weighted_area` | the same for F·g |
| Closed bounds | `nonneg_of_nonneg_add_ofQ` | a number that is not negative after adding any ε > 0 is not negative |

## Assumptions

- The weight never rises and is never negative on [0, 1]. It may drop as steeply as it likes, so (1 − x)^(1/4) is allowed.
- The curve has a one-sided speed limit on its fall. How deep it can get (M above) follows from that and its start.

## Known vs new

- **Known:** the integral of a monotone function times a Lipschitz one.
- **Reframed:** as the difference of two box areas on brackets of fractions, with no modulus chosen by hand.

## Files

- [`Lean_9_2_5_4_59__WeightedArea.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_59__WeightedArea.lean): the theorems; worked values in
  [`FusedAlgebraTest`](../../../../../lean-library/FusedAlgebraTest/Lean_9_2_5_4_59__WeightedArea.lean).
- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt): the picture and the checks on a grid.
