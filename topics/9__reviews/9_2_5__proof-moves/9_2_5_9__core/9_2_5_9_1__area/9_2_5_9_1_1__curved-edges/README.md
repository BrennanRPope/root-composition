# Area under a curved edge

**Tree [9.2.5.9.1.1-W](../../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.9 The core › 9.2.5.9.1 Area · Lean: `Lean_9_2_5_9_1_1__CurvedEdges.lean`, `Lean_9_2_5_9_1_1__CurveAggregates.lean`

> **Names:** some words on this page (aggregate, face, box, length, cut, step, corner) also mean something else in standard
> math, physics or computing. [NAMING-COLLISIONS.md](../../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

The step from stairs to curves. It gives one argument that makes the corners under a curve vanish, builds one set of layer
aggregates for the whole curve, and reads length, area and volume off them. Status: working; built and checked, with no `sorry`, no
axiom of choice and no real numbers. The two moves are candidates and every name is provisional. Parent: [9.2.5.9.1 Area
and volume as layers of a composition](../README.md). Lean:
[`Lean_9_2_5_9_1_1__CurvedEdges.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_1__CurvedEdges.lean)
(the corners) and
[`Lean_9_2_5_9_1_1__CurveAggregates.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_1__CurveAggregates.lean)
(the layer aggregates).

## One argument for all the corners

Stairs along a curve miss one small corner per step. **Slide every corner into one column.** Each is at most as wide as the
widest step, and they stack without overlap up to the curve's total rise. So all of them together fit in one box:

**total of the corners ≤ widest step × total rise.**

![A curve with uneven stairs; its corners slide sideways into one column, as wide as the widest step and as tall as the curve's rise](figures/one-column.png)

![The same curve with 4, 8 and 16 steps; the column keeps its height and halves its width](figures/thinning.png)

| Step | Equation | Shape |
|---|---|---|
| bound each corner | Δxₜ·Δyₜ ≤ w·Δyₜ | widen each corner to the column's width |
| add them (carry) | Σ Δxₜ·Δyₜ ≤ Σ w·Δyₜ | stack them |
| fold (collapse) | Σ w·Δyₜ = w·(y_m − y₀) | the stack is as tall as the rise |

There is no new walk: it is carry, then collapse, on the chain of steps. The steps can be uneven and no formula for the
curve is used. The one setting is the **total rise** V, a meter that climbs at least as much as the curve moves
(`IsTotalRise`):

| Curve | Total rise | Bound |
|---|---|---|
| rising | the curve itself | widest step × rise |
| no steeper than L | L × distance | widest step × L × length |
| a rising part less a rising part | the two rises added | widest step × both rises |

With fill (page 9.2.5.9.1), the regions under and beside the curve fill its rectangle to within that one box
(`areas_beside_curve_fill_rectangle_within`).

## A curve builds one set of layer aggregates

Compose the steps of a cut and you have its layer aggregates. **Any two cuts of one curve, with no step wider than δ, give layer aggregates
that agree to within a multiple of δ, in every layer** (`walkSum_two_cuts_close`). The multiple is fixed for each entry: it grows with
the layer and the curve's speed, and doesn't depend on the cuts. That is the one place where
corners are handled, by one induction on the layer. So finer cuts close in on a single set of constructive reals,
`Curve.layerAggregates`.

Joining two curves composes their layer aggregates, with no estimate at all: join the cuts, and the finite layer aggregates compose.

![A curve from a to c, stopped at b: the first area, the second area, and the one rectangle that composing makes](figures/compose.png)

`aggregates (a to c) = aggregates (a to b) ∘₁ aggregates (b to c)`

Layer aggregates also have an **undo**, on every dial: `LayerAggregates.undo`. A number has none when its slope 1 + k·a is 0, but a
walk's layers can always be undone one at a time. So the layer aggregates of any window from s to t are the undo of those up to s,
composed with those up to t (`layerAggregates_of_window_equal_undo_composed_with_layerAggregates`). Keep the running layer aggregates and every
window is already worked out.

### What reads off it

| Number | How | Lean |
|---|---|---|
| **length** along any direction | a field, exact, no limit | `length_layerAggregates` |
| **area** under the curve | the field `face`, plus start height × width | `area_under_equal_face` |
| **area beside** the curve | the opposite `face`; the two fill the rectangle with nothing left over | `opposite_faces_of_curve_fill_rectangle` |
| **moment** (height × distance across, both from the start, for a balance point) | two of the field `box`, added | `area_of_product_of_heights_eq_two_boxes` |
| **area under the square** of a height (turned solids, mean squares) | twice one `box` | the same, with i = j |
| **average height, average slope** of a window | face ÷ length across (plus the start height), length up ÷ length across | arithmetic on the fields; not stated in Lean |
| **how fast the area grows** | compose with a short window: growth = height climbed so far × width, and a remainder at most (speed × width)² | `growth_of_face_over_window` |
| total rise, arc length, highest point | need a move: they use sizes without sign, and layer aggregates add signed steps | not in the layer aggregates |
| the area from a formula for its antiderivative | needs the corner bound: the formula is compared with the curve step by step | `yield_area_equal_by_antiderivative_of_fraction_curve` |
| the starting point, the time taken | neither: layer aggregates total steps, not places or times | keep the start beside it, as `PlacedAggregates` does on [9.2.5.9.1.2](../9_2_5_9_1_2__recomposition/README.md); the time likewise |

The slope *at a point* is not a field either. Layer aggregates are totals, so a window gives its average slope, and the point's
slope is what short windows close in on.

**Does composing areas need new expression language?** No: the corner total and every layer are the dial-0 aggregate (the
aggregate) of products the layer aggregates already make.

### What the layer aggregates need

**A top speed in every direction**, and places that are fractions at fraction times. A rising curve alone is not enough. It
is enough for the area under it, since a corner is small when *one* of its two directions takes small steps. But the layer aggregates
also holds the curve's height against itself, and there a jump never becomes small: a jump taken in one go has face 0
against itself, and the same jump in two equal halves v has face k·v² (`face_of_jump_depends_on_cut`). Any top speed rules
jumps out. A jump comes back in as a link of its own, crossed while the clock stands still: page
[9.2.5.9.1.3](../9_2_5_9_1_3__jumps/README.md).

Heights that are only closing brackets, like e^(−t), don't fit `Curve` yet. Those pages keep their floor and ceiling boxes.

## The existing area proofs, counted

Six proofs lost their own estimate. Names and statements are unchanged.

| Proof | Page | Lines before | Lines after | Now reads |
|---|---|---|---|---|
| split an area at a point (fraction curve) | 9.2.5.4.15 | 94 | 32 | composing two sets of layer aggregates |
| area by antiderivative (fraction curve) | 9.2.5.4.14 | 49 | 15 | the next row |
| left sum against a rise | 9.2.5.4.31, now on 9.2.5.4.14 | 32 | 14 | the corner bound |
| halving the boxes | 9.2.5.4.14 | 30 | 20 | the corner bound |
| substitution, one step | 9.2.5.4.36 | 78 | 68 | the corner bound, twice |
| adding up the steps of a walk | 9.2.5.4.11 | 11 | 3 | the corner bound, even steps |
| **together** | | **294** | **152** | |

The second and third had been the same estimate written twice. The new files are about 1,030 lines, so the library as a
whole is longer; what it gains is the layer aggregates.

These did not change:

- **Already this argument.** The rising-times-falling boxes (9.2.5.4.26), their two-direction form (9.2.5.4.49) and the wedge
  (9.2.5.4.38) bound each step and fold. Their length is in choosing how precisely to read each height, not in the corners.
  The by-parts gap (9.2.5.4.34) does the same on bracket numbers with its own induction; it could read the general bound once
  its sums are written as `rsum`.
- **No corners in them.** Two curves near each other (9.2.5.4.16), the squeeze by an antiderivative (9.2.5.4.37), scaled and
  added heights (9.2.5.4.47, 9.2.5.4.51), tails out to infinity, and "a floor sum is at most a ceiling sum", which compares
  two cuts by order and is a different fact.

## What this would let go

Proposals only; nothing is deleted or renamed.

- **Moves that become recipes.** The fraction-curve settings of *split at point* (compose two sets of layer aggregates, read the face) and of
  *area by antiderivative* (the corner bound with the antiderivative's misses as the corners). The move *yield successive
  cross product sum at most twice end product* is a recipe of the total-rise bound, by hand only.
- **Never needed: none found.** Every other area move is still used by a proof.
- **Helpers that nothing uses any more.** Nineteen on page 9.2.5.4.15, 291 lines, all from the old split: `boxSum`,
  `boxSum_refine_close`, `leftSum_near_boxSum`, `leftSum_move_ends`, `exists_grid_edge_near` and the small facts under them.

## Assumptions

- The corner bound asks for an ordered field, steps no wider than w, and a total rise V that never goes down.
- `Curve` asks for one top speed for all its directions, on fractions of any ordered field with whole numbers above every
  element, with fraction places at fraction times.
- `area_of_product_of_heights_eq_two_boxes` also asks for a slope bound for the product, so that its area is defined.
- The reading of a window's remainder as "smaller than its width" is the stated bound (speed × width)²; no limit of
  growth over width is stated in Lean.
- Nothing is checked only numerically.

## Known vs new

- **Known: all the mathematics.** The corner bound is the estimate that makes a function of bounded variation integrable. The
  layer aggregates of a curve are the *signature* of a Lipschitz path; composing is Chen's identity, undo is the inverse in the group of
  signatures, and the two filling statements are the shuffle relation in degrees two and three. A stepped walk keeps the
  quasi-shuffle relation, with a corner term; a curve keeps the shuffle relation, without one. That is the clean line between
  the two.
- **Ours:** the route. One total-rise bound read as carry and collapse; two arbitrary cuts compared directly, layer by layer,
  with no common refinement; values as constructive reals over any ordered field; and the split of an area as a reading of
  composition. An arrangement of known mathematics, not new mathematics.

## Next steps

- Let a `Curve` take bracket numbers as places, so that e^(−t) and the Gamma pages can read their areas off layer aggregates.
- State the balance point, and the slope at a point as what windows close in on.
- Substitution as a reading of the layer aggregates. That walking the same path at another speed leaves the layer aggregates alone is now proved
  (`Curve.layerAggregates_eq_of_same_path`, page [9.2.5.9.1.3](../9_2_5_9_1_3__jumps/README.md)); the substitution move doesn't read it yet.

## Sources

- K.-T. Chen, "Integration of paths, geometric invariants and a generalized Baker–Hausdorff formula", *Annals of
  Mathematics* 65 (1957), 163–178 (from memory).
- L. C. Young, "An inequality of the Hölder type, connected with Stieltjes integration", *Acta Mathematica* 67 (1936), for
  when corners vanish on rougher paths (from memory).
