# Integrals as recomposed steps

**Tree [9.2.5.9.1.2-W](../../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.9 The core › 9.2.5.9.1 Area · Lean: `Lean_9_2_5_9_1_2__Recomposition.lean`

> **Names:** some words on this page (aggregate, start, stop, join, height, loop) also mean something else in standard math,
> physics or computing. [NAMING-COLLISIONS.md](../../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

Taking slopes takes a walk apart into steps. Integrating puts the steps back together. This page asks what the steps settle
on their own, and what shape the unknown has when something wasn't written down. Status: working; built and checked, with no
`sorry`, no axiom of choice and no real numbers. It adds no move, and every name is provisional. Parent: [9.2.5.9.1 Area and
volume as layers of a composition](../README.md). Lean:
[`Lean_9_2_5_9_1_2__Recomposition.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_2__Recomposition.lean).

## The answer

**An integral is every walk that has the given steps.** What you still have to choose is what the layer aggregates don't hold:

| What was kept | What is left open | Shape of the unknown | Lean |
|---|---|---|---|
| every step, and the start | nothing | one walk | `isRecomposition_iff`, `stop_placedThroughCorners` |
| every step, not the start | the start | "plus C"; on dial k, "∘ₖ C" | `isRecomposition_iff` |
| the steps, not their order | the area | a cross product for each swap | `swap_neighbouring_steps` |
| the lengths, not the area | the area | a closed loop, of any size | `lengths_leave_area_free` |
| everything up to layer n | layer n + 1 | plus C, one number for each word | `agree_up_to_layer_iff`, `first_layer_not_kept` |
| nothing about a direction | the whole direction | one number for the start and one for each step | `entry_addDirection` |
| only a rule for that direction's steps | its start | "plus C" again | `area_as_new_direction` |

## Known steps, unknown start

Walk with steps d on dial k: each place is the last one with a step composed in. **The walks with these steps are the walk from
0 with a start composed in, one for each start.** It holds on any dial, for every step, in one argument: collapse.

![Three walks with the same steps. On dial 0 they stay the same distance apart; on dial 1 the steps scale the gap, and a step at the wall brings all three to one place](figures/known-steps.png)

| Step | Equation | Shape |
|---|---|---|
| compose the steps | sᵢ = d₀ ∘ₖ d₁ ∘ₖ … ∘ₖ dᵢ₋₁ | the walk from 0 |
| compose in the start | gᵢ = C ∘ₖ sᵢ | dial 0: slide the walk up by C. Dial k: slide it, and scale it by C's slope 1 + k·C |
| compare two starts | gᵢ − hᵢ = (1 + k·sᵢ)·(g₀ − h₀) | the gap is scaled by the slope of the steps so far (by hand, from the line above) |

**At the wall** the slope is 0, so the gap closes. Two things follow, and they mirror each other:

- **A step at the wall forgets the start.** From there on, all the walks are one (`IsRecomposition.eq_after_wall`). Going
  forward nothing is lost, since each start still has one walk. Going back, the end no longer says where the walk began.
- **A place at the wall hides the step.** Every step leaves it where it is, so the places don't say what the step was
  (`isHeight_at_wall`).

Away from the wall, any one known place settles the start (`IsRecomposition.start_eq_of_place_eq`). Layer aggregates have an undo on
every dial (`compose_undo`), so composing the steps' undo at the end of a chain of layer aggregates always gives back its start: for them
there is no wall.

## Where the start lives

Layer aggregates total steps, so they can't say where the walk began. The start is *a step from zero*, and that gives it two uses.

- **Composed in**, as the first step (`PlacedAggregates.fromZero`): lengths become places, and areas reach down to the axis. The
  separate "start height × width" term on page [9.2.5.9.1.1](../9_2_5_9_1_1__curved-edges/README.md) disappears
  (`face_fromZero`, `Curve.area_under_equal_face_from_zero`).
- **Kept beside**, as a field (`PlacedAggregates.start`): two walks join when the second starts where the first stops. The first start
  is kept and the second is dropped, because it is already known (`PlacedAggregates.join`).

Both are needed. **Once composed in, the start can't be read back**: in one direction, start 2 and step 3 leave the same layer aggregates as
start 3 and step 2 (`fromZero_forgets_start`). And composing two walks that both had their start composed in counts the second
start twice (`length_compose_fromZero`). So the layer aggregates themselves are unchanged, and the pair (start, layer aggregates) is the new object.

## Slope and area are one composition

Let a direction y climb, at each step, by the height times the step across.

![Top, four rectangles under a staircase of heights. Below, a line that climbs by each rectangle's area in turn, from an unknown start](figures/slope-and-area.png)

| Step | Equation | Shape |
|---|---|---|
| one more step | area(n + 1) = area(n) + k·(height)·(step across) | one more rectangle, down to the axis |
| read the last step | Δarea = k·(height)·(step across) | the slope of the area is the height |
| read all the steps | y(n) − y(0) = area(n) | y has stacked the rectangles |

**y climbs by the height at every step exactly when its whole climb is the area, at every place**
(`climbs_by_height_iff_equal_area`). That is both halves of the fundamental theorem in one statement, with no limit and
no error. So an area is a *place in a new direction*, and the "plus C" is where that direction starts.

**As the steps shrink**, the same statements hold on a curve with a top speed:

- the start and the layer aggregates give back the end, exactly (`Curve.stop_placed`);
- over a window, the area grows by height × width, and a remainder of at most (speed × width)²
  (`Curve.area_from_zero_grows_by_height_over_window`), so the slope closes on the height;
- two curves that climb like the same height, up to the square of the step, differ only by their start
  (`climbs_equal_of_same_slope`). One staircase under the height stands close to both climbs, so nothing is asked of the height itself.

## What was not kept

![Three unknowns: a closed loop added at the end of a walk, the parallelogram between two orders of the same steps, and many heights over one known walk](figures/not-recorded.png)

**A layer.** If two walks agree in every layer up to n, one is the other composed with something that is empty in those layers, and
in layer n + 1 that something is simply added. So there is a "plus C" at every layer. For lengths alone, C is a closed loop: it
goes nowhere, and it can hold any area.

**A direction.** Give a walk any extra direction, with any start and any steps, and the old aggregates don't change. So a direction
nobody has seen is as unknown as it can be: one number for each step. One rule for its steps brings that back to one number.

**Two directions of steps.** Given steps to the right and steps up over a grid, there is a height with those steps, from every
start, when the two ways round every cell compose to the same thing (`exists_height_from_every_start`). The start is again the
only freedom (`IsHeight.eq_of_start_eq`). If one cell disagrees, no height fits there, except one that sits at the wall
(`IsHeight.closes_round_cell`, `isHeight_at_wall`).

**A closed ring of steps** with total s comes back to its start x exactly when s·(1 + k·x) = 0 (`returns_to_start_iff`). On dial
0 the total has to be nothing. On another dial there is one more way: start at the wall.

## What didn't work first

- **The start as a field of the layer aggregates themselves.** Composing it in gives the right areas, but it can't be read back and it doubles
  when two walks are joined. That is what led to keeping it beside.
- **"The start is the only freedom", said without conditions.** It is right for known steps. It fails for unrecorded order,
  layers and directions, and each failure has a shape of its own, which turned out to be the more useful answer.
- **"A height exists only if every cell agrees."** Not at the wall. The converse asks for a place with an undo.

## A proof this replaced

`ftc` on page [7.2.1](../../../../../7__pure-math/7_2_1__calculus/README.md), the fundamental theorem on dial 1, had its own induction.
It now reads collapse, with its name and statement unchanged.

## Assumptions

- Known steps, joining and the grid ask for a commutative semiring; slope and area, layers and loops for a commutative ring.
- `start_eq_of_place_eq` and `closes_round_cell` ask for an undo as data.
- The curve statements ask for a top speed and for places that are fractions at fraction times.
- Loops of any size are shown for the area layer. Which numbers a walk can reach in higher layers is not shown: there, C is a
  set of layer aggregates, not yet a walk.
- By hand only: the gap between two starts, and the hole count under Next steps. Nothing is checked only numerically.

## Known vs new

- **Known: all the mathematics.** Telescoping and the discrete fundamental theorem of calculus; the constant of integration; the
  general solution of a first-order linear recurrence; the action groupoid (places, and layer aggregates that move them); the kernel of the
  truncated signature; the discrete Poincaré lemma.
- **Ours:** one statement for any dial with the wall included; the start as a step from zero; and one table that reads the
  unknown in an integral as whatever the layer aggregates left out, layer by layer. An arrangement of known mathematics, not new
  mathematics.

## Next steps

- **A grid with a hole.** Round a missing cell the total need not be nothing, so each hole should add one number to the family. That
  would join this page to winding numbers and to the turn held round a loop of neighbours.
- **The area as a direction of a curve.** Its places are constructive reals, and `Curve` takes fractions. Letting a curve take
  bracket numbers would let areas be integrated again, and would let e^(−t) in.
- **Which higher-layer unknowns are walks.** Loops of loops should reach every C that the filling relations allow.

## Sources

- K.-T. Chen, "Integration of paths, geometric invariants and a generalized Baker–Hausdorff formula", *Annals of
  Mathematics* 65 (1957), 163–178 (from memory).
- R. L. Graham, D. E. Knuth and O. Patashnik, *Concrete Mathematics*, section 2.6, for the discrete fundamental theorem and its
  constant (from memory).
