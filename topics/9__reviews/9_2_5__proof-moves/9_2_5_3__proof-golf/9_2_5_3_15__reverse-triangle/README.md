# Proof golf: the reverse triangle inequality in moves (Dec 12, 2026)

**Tree [9.2.5.3.15-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_15__GolfReverseTriangle.lean`

## What this is

The fourth bounds hole, picked because the Lee–Yang hand proof below p = 4 needs a floor under a total: the big part
minus the small part, |M₁| − |M₀| ≤ |M|. Brennan, Dec 12, 2026 (relayed): "Do the reverse triangle". One new candidate
move, **yield lower bound by reverse triangle**. Status: working. Parent: [9.2.5.3 Proof golf](../README.md). Lean:
[`Lean_9_2_5_3_15__GolfReverseTriangle.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_15__GolfReverseTriangle.lean), core Lean only, no
`sorry`. The needs list is [docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md).

**The result.** For pairs of fractions a and b, if a has squared size at least A·A, b has squared size at most B·B,
and 0 < B ≤ A, then a + b has squared size at least (A − B)·(A − B) (`yield_lower_bound_by_reverse_triangle`). In words:
adding a small arrow to a big one can shorten it by at most the small arrow's length. Global: one argument for every
pair, no cases on directions.

## The picture

Put the small arrow b on the tip of the big arrow a. The tip of a + b lies somewhere on a circle of radius at most B
around a's tip, and the closest that circle comes to the start is A − B, when b points straight back along a. The
proof reads that worst case off one tilted sum.

## The proof in moves

1. **Tilt.** The pair B·a + A·b has a squared size that is not negative (`size2_nonneg`). Written out, that says the
   reading of a along b is at least −(B²·|a|² + A²·|b|²)/(2AB). In the worst case (a and b opposite, sizes exactly A
   and B) the tilted pair is zero, so this step loses nothing.
2. **Fill in the sizes.** Put the floor A·A ≤ |a|² and the ceiling |b|² ≤ B·B into the expansion of |a + b|²; times
   A·B, what is left over is (A − B) times two pieces that are each not negative. So A·B·(|a + b|² − (A − B)²) ≥ 0.
3. **Cancel A·B**, which is positive.

A first try, applying the triangle move **yield squared norm of sum at most square of summed norm bounds** to (a + b) and −b, gives only the ceiling form
(any ceiling C on |a + b| has C ≥ A − B). Over the fractions there is no square root to turn that into a floor on
|a + b|², so the tilted sum is the step that does the work.

## The scorecard

| Piece | Lines |
|---|---|
| `yield_lower_bound_by_reverse_triangle` (the new move) | 10 |
| `nonneg_of_pos_mul_nonneg` (cancel a positive factor) | 6 |

## What it means for the moves

- **yield lower bound by reverse triangle** is a candidate with no use yet in a finished proof; it is built for the
  Lee–Yang floor |M₁| − |M₀| ≤ |M| below p = 4. It is the floor that pairs with **yield squared norm of sum at most square of summed norm bounds**, the
  ceiling: same objects, opposite direction, so the two stay separate moves.
- It asks 0 < B. With B = 0 there is nothing taken away and nothing to prove beyond the floor on a itself.
- Mathlib has the root form (`norm_sub_norm_le`, `abs_norm_sub_norm_le`); this is the squared form over fractions,
  which Mathlib does not state, so it is not a copy under the move set 2.0 rule.

## Assumptions

- Pairs of fractions (the plane over the rationals), sizes squared; no square roots.
- 0 < B ≤ A: the small part has a positive size bound no bigger than the big part's floor.
- Nothing is checked only numerically.

## Known vs new

| Claim | Status |
|---|---|
| Reverse triangle inequality | known (any analysis text; Mathlib `norm_sub_norm_le`) |
| Proof by the tilted sum B·a + A·b | known in spirit (the equality case of Cauchy–Schwarz); this squared form not checked against print |
| As one candidate move, the floor partner of yield squared norm of sum at most square of summed norm bounds, aimed at Lee–Yang | reframing (ours) |

No new mathematics.
