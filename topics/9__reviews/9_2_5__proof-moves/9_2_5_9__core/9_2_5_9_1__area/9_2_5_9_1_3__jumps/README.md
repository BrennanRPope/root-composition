# Curves with jumps

**Tree [9.2.5.9.1.3-W](../../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.9 The core › 9.2.5.9.1 Area · Lean: `Lean_9_2_5_9_1_3__Jumps.lean`

> **Names:** some words on this page (jump, crossing, join, segment, aggregate, clock) also mean something else in standard math,
> physics or computing. [NAMING-COLLISIONS.md](../../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

A step function leaps at one point. Page [9.2.5.9.1.1](../9_2_5_9_1_1__curved-edges/README.md) builds the layer aggregates of a curve with a
top speed, and a leap has none. This page says what the layer aggregates need so that they can hold a jump. Status: working; built and
checked, with no `sorry`, no axiom of choice and no real numbers. It adds no move and changes no axiom, and every name is
provisional. Parent: [9.2.5.9.1 Area and volume as layers of a composition](../README.md). Lean:
[`Lean_9_2_5_9_1_3__Jumps.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_3__Jumps.lean).

## The answer

**The layer aggregates can hold a jump. They need to be told how the jump is crossed, and the crossing is a link of its own.**

![Left, a height with a gap at one time. Right, the same height as a walk: up to the gap, straight up while the clock stands still, and on](figures/crossing.png)

Let time be one of the directions. At the jump the clock stands still while the walk goes from the lower height to the upper
one. That walk has a top speed, so it is a `Curve` like any other, and nothing in `Curve` had to change:

`aggregates of the whole = aggregates before ∘₁ aggregates of the crossing ∘₁ aggregates after` (`Curve.layerAggregates_joinThrough`)

| Step | Equation | Shape |
|---|---|---|
| walk a path at another speed | aggregates of C at φ(t) = aggregates of C at t | the path keeps its shape, so a crossing can take any time |
| join three curves | A ∘₁ X ∘₁ B | the gap is filled by X |
| let the clock stand still in X | every entry of X that names the clock is 0 | no width, so no area under it |

A curve can have any finite number of jumps, with one link for each.

## How we got there

**First try: cut finer.** On a curve with a top speed, finer cuts settle. At a jump they don't. Take a jump of height 4 against
itself. In one step its face is 0, in two it is 4, in four it is 6 (`face_of_jump_depends_on_cut`, and the examples at the end
of the Lean file). A finer cut of *time* never reaches inside the jump, because the jump has no time inside it.

![The square of a jump's height. In one step it is all uncovered, in two steps half, in four a quarter; a straight crossing covers it all](figures/against-itself.png)

**Second try: drop the top speed, and ask only for a total rise.** That is enough for the area under the curve, where a corner is
small when one of its two directions takes small steps. It is not enough for the height against itself. The steps that have to be
small there are steps of the total rise, and a jump is one big step of it.

**What worked: count the rise as time.** Give the jump some time to be crossed in. Then the only worry is whether the made-up time
leaves a trace. It doesn't: **how fast a path is walked never shows in its layer aggregates** (`Curve.layerAggregates_eq_of_same_path`). The proof has
no estimate in it. A cut of one walk is a cut of the other, with the same steps, and any cuts will do.

## What the crossing changes, and what it doesn't

**The area under the curve doesn't care.** The crossing has no width. So the area across a jump is the area before plus the area
after (`area_across_jump` for layer aggregates, `Curve.area_joinThrough` for a curve whose clock stands still in the crossing). More generally, change the crossing at every jump at once: every entry in which the clock moves between
any two heights stays as it was (`agreeWhereMoves_of_links`). That is carry (page [9.2.5.9](../../README.md)) along the chain of links, so
it holds for any number of jumps in one argument. The Lean file works one step function through: height 1 for 2 units of time, a jump
to 5, then 3 units more, with area 1·2 + 5·3 = 17.

**One height, one crossing.** If a single height jumps, go straight up, or overshoot and come back: every layer comes out the same
(`Curve.layerAggregates_eq_of_moves_only_in`). For a jump of v the layers are v, v²/2, v³/6 and so on, since each length multiplies the entry
below it (`natCast_mul_entry_of_one_direction`).

**Several heights jumping together leave a real choice.** The crossings have the same two ends, so any two of them differ by a
closed loop (`agree_up_to_layer_iff`, page [9.2.5.9.1.2](../9_2_5_9_1_2__recomposition/README.md)). That loop is exactly what the
heights alone don't say.

![Three crossings between the same two ends: straight, one height after the other, and a way round. The loop between each and the straight one is shaded](figures/crossings-differ-by-a-loop.png)

**Three ways to take a jump**, and what each one keeps:

| The link | Face against itself, for a jump v | May it be cut? | Leaves uncovered |
|---|---|---|---|
| one step of v (`step`) | 0 | no | v², the whole corner (`unfilled_step`) |
| a straight crossing (`Curve.segment`) | v²/2 | anywhere (`Curve.layerAggregates_segment_add`) | nothing (`Curve.unfilled_layerAggregates`) |
| any other crossing that is a curve | v²/2 | at any point of the crossing | nothing |

What is left uncovered only adds along a chain, with no cross term (`unfilled_compose`). So a curve with jumps leaves uncovered
exactly what its jumps do, and nothing else does (`unfilled_between_curves`).

**If nobody says how the jump is crossed**, cuts of the clock still settle, on the first row: the jump taken in one step. A step
that straddles the jump is v plus two small pieces, and small pieces change each entry by at most a multiple of the cut's width.
So the cut dependence came from stopping partway up the jump, at heights the curve never visits. (This paragraph is by hand. In
Lean, `ClosesOn.compose` covers cuts that stop at the jump.)

## A proof this replaced

`Curve.opposite_faces_of_curve_fill_rectangle` (page 9.2.5.9.1.1) had its own estimate. It is now one setting of a general fact that
this page needed: **a length times an entry puts the letter into the word at every place** (`Curve.length_mul_entry_eq_insertedSum`).
Its name and statement are unchanged.

## Assumptions

- As on page 9.2.5.9.1.1: fractions of any ordered field with whole numbers above every element, a top speed on each piece, and
  fraction places at fraction times.
- `Curve.layerAggregates_eq_of_moves_only_in` asks that directions can be told apart (`DecidableEq`).
- By hand only: cuts that straddle a jump. Nothing is checked only numerically.
- Finitely many jumps. See Next steps for more.

## Known vs new

**Known: all the mathematics**, and this page follows it.

| Here | In the literature |
|---|---|
| crossing | *path function*: a rule for how each jump is travelled, with *fictitious time* inserted for it (Chevyrev and Friz, section 2.3, after Marcus and Williams) |
| the straight crossing | Marcus's canonical reading; the *Marcus lift* of a path with jumps (Friz and Shekhar) |
| the walk with the gap filled | the *completed graph* and its parametric representation (Skorokhod's M₁ topology) |
| the jump in one step | the forward, or Itô, reading; for steps alone, the iterated-sums signature |
| what is left uncovered | the quadratic covariation; half of it is the gap between the two readings in the second layer |
| speed leaves no trace | the signature is invariant under reparametrisation (Chen) |
| time as a direction | the *time-extended* path, used with jumps by Cuchiero, Primavera and Svaluto-Ferro |

The literature goes further: countably many jumps, random paths, and equations driven by them. It also proves that the amount of
inserted time doesn't matter.

**Ours:** the route. No estimate beyond the two-cut bound; constructive reals over any ordered field, with no choice; the clock as
one of the directions, so that the curve object needed no change; and the crossing-free entries as one carry along the chain. An
arrangement of known mathematics, not new mathematics.

## Next steps

- **Endlessly many jumps**, as in a staircase with a step at every fraction. If the jumps' sizes add up, the made-up times can be
  chosen to add up too (known). The walk's places are then limits, so `Curve` would have to take constructive reals as places. That
  same change would let in e^(−t) (page 9.2.5.9.1.1) and areas that are integrated again (page 9.2.5.9.1.2), which makes it the most
  useful next step.
- **Cuts that straddle a jump**, in Lean.
- **Jumps of the layer aggregates themselves.** A crossing may be any set of layer aggregates, not only one that a path makes, so a jump could add area with no
  length. The literature calls this a pure area jump.

## Sources

The arXiv papers were consulted online in December 2026 for the points named here, not read in full.

- I. Chevyrev and P. K. Friz, "Canonical RDEs and general semimartingales as rough paths", *Annals of Probability* 47 (2019).
  https://arxiv.org/abs/1704.08053 (sections 2.3 and 4.1, for path functions, inserted time and the Marcus lift; its introduction
  credits Marcus, and Kurtz, Pardoux and Protter).
- P. K. Friz and A. Shekhar, "General rough integration, Lévy rough paths and a Lévy–Kintchine-type formula", *Annals of
  Probability* 45 (2017). https://arxiv.org/abs/1212.5888 (rough paths with jumps).
- M. Noguer i Alonso, "A general theory of paths: signatures, jump lifts, and expected signatures of self-exciting processes"
  (preprint, 2026). https://arxiv.org/abs/2606.28869 (sections 4 to 6: forward and Marcus readings side by side, and the
  covariation as their gap).
- C. Cuchiero, F. Primavera and S. Svaluto-Ferro, "Universal approximation theorems for continuous functions of càdlàg paths and
  Lévy-type signature models" (2022). https://arxiv.org/abs/2208.02293 (definition 2.6).
- J. Diehl, K. Ebrahimi-Fard and N. Tapia, "Time-warping invariants of multidimensional time series", *Acta Applicandae
  Mathematicae* 170 (2020). https://arxiv.org/abs/1906.05823
- A. V. Skorokhod, "Limit theorems for stochastic processes", *Theory of Probability and Its Applications* 1 (1956), for the
  completed graph (from memory).
- K.-T. Chen, "Integration of paths, geometric invariants and a generalized Baker–Hausdorff formula", *Annals of Mathematics* 65
  (1957) (from memory).
