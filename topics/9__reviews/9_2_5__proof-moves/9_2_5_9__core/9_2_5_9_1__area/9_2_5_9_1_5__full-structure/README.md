# The full structure a chain builds

**Tree [9.2.5.9.1.5-W](../../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.9 The core › 9.2.5.9.1 Area · Lean: `Lean_9_2_5_9_1_5__FullStructure.lean`

> **Names:** some words on this page (piece, side, join, dimension, size, inside, log, record, snapshot) also mean something else in standard math,
> physics or computing. [NAMING-COLLISIONS.md](../../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

A chain's aggregate is one number, and its [layer aggregates](../README.md) are one sum for each order of directions. This page keeps
what both are sums of: every length, rectangle, box and so on that the steps build, each one apart. Status: working; built and
checked, with no `sorry`, no axiom of choice and no real numbers. It changes no axiom, and every name is provisional. Parent:
[9.2.5.9.1 Area and volume as layers of a composition](../README.md). Lean:
[`Lean_9_2_5_9_1_5__FullStructure.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_5__FullStructure.lean).

## The answer

**One piece for every choice of steps, in order.** Choose one step and you have a length, two a rectangle, three a box. The piece
keeps its sides. Its size is worked out from them, and from the dial, when somebody asks.

![Steps 2, 3 and 5. Left, a block pulled apart into seven pieces and the unit it grew from. Right, the same pieces listed by the step that built them](figures/pieces.png)

**Joining is the operation itself, on lists of pieces.** Read a + b + a·b with "side by side" for the plus and "each with each" for
the times:

| Step | Equation | Shape |
|---|---|---|
| join | S, then T, then every piece of S followed by every piece of T | the block grows along a new axis |
| read a size | k once for every side after the first, times the sides (`size_onDial`) | a cell's volume |
| add up the sizes | sum(join S T) = sum S ∘ₖ sum T (`sumOfSizes_join`) | the cells across the join are the cross term |

So the full structure is an aggregate too, one that forgets nothing: `fullStructure l` is the chain of single steps composed by
`join`. It is a field of a chain, worked out from the links (`Chain.fullStructure`), so a chain stores nothing new. n steps build
2ⁿ − 1 pieces (`length_fullStructure`), and counting them is dial 1: with one more for "nothing", counts multiply (`length_join`).

**Two steps along one line make a rectangle like any other two.** Every step gets an axis of its own. The operation asks for it: on
dial 1, 2 ∘ 5 = 17, and the 10 beyond 2 + 5 is that rectangle.

## It still aggregates, at every level

One theorem covers every reading: **the sum of the pieces' sizes is what the steps compose to**
(`CrossTerm.yield_aggregate_equal_sum_of_sizes_of_pieces`), for any operation of the form a + b + (a cross term). The dial sits
inside the cross term, so every dial is one case, and there is one induction, carry's.

| Add up | and you get | Lean |
|---|---|---|
| nothing | the pieces | `fullStructure` |
| the pieces with the same order of directions | an entry of the layer aggregates | `entry_layerAggregatesOfSteps_eq_sum_of_pieces` |
| the pieces of one dimension | kⁿ times an elementary symmetric polynomial | `sum_of_dimension_eq_esymm` |
| all of them, each as layer aggregates | the layer aggregates | `layerAggregatesOfSteps_eq_sum_of_pieces` |
| all of them, as numbers | the chain's aggregate | `aggregate_on_dial_eq_sum_of_pieces` |

Steps 2, 3 and 5 on dial 1: lengths 10, rectangles 31, box 30, and 71 in all, which is 2 ∘ 3 ∘ 5. The levels add up to the whole by
an existing move, yield aggregate equal by levelwise composition, on dial 0 (`aggregate_eq_sum_over_dimensions`).

![On dial 0 only the lines are left, on dial 1 every piece counts once, on dial 2 the block is drawn twice as large, and on dial −1 steps cut slabs away](figures/dials.png)

## Two views of one object

**Step by step.** A step makes a line, itself. It sweeps every line already there into a plane, every plane into a volume, and so
on: one statement for all dimensions (`ofDimension_builtBy`). `stepByStep` keeps the pieces in that arrangement, one entry for each
step, and running the entries together gives the full structure in the same order (`flatten_stepByStep`).

![Three rows, one for each step, with the lines, planes and volumes that step made](figures/by-step.png)

What a step adds in all is the step times the slope so far, x·(1 + k·aggregate) (`sum_builtBy_on_dial`): 2, then 9, then 60.

**All at once.** The same pieces are the corners of a cube with one axis for each step, less the empty corner
(`fullStructure_perm_groups`, with `CircleOp.groups`, page [0.1.2](../../../../../0__trunk/0_1_2__boolean-lattice/README.md)).

**Any moment, and any stretch of time, can be read off the finished structure.** The first 2ᵐ − 1 pieces are what the first m steps
built (`fullStructure_take`). For steps a, then b, then c, what b builds alone is in there too, and `fullStructure_window` takes it out.

![A block growing in three stages, then the finished block with an earlier moment and a later stretch picked out](figures/over-time.png)

## The words: record, log, structure, snapshot, layer aggregates

| Word | What it is | In Lean |
|---|---|---|
| **record** | anything written down once and never changed | |
| **log** | the steps in the order they were taken. Every entry is a record, of one fundamental shape: one step, a line. Nothing is erased, and an undo is one more entry | a list of steps; with undos, a list of `SignedStep`s |
| **structure** | what replaying the log builds, with every line, plane and volume a piece of its own | `fullStructure` |
| **snapshot** | the entire structure at one step of the log, worked out by replaying the log that far | `(fullStructure l).take (2 ^ m - 1)` after m steps (`fullStructure_take`) |
| **layer aggregates** | the totals: one for each order of directions, so right then up and up then right are two totals | `layerAggregatesOfSteps` |

For steps 2, 3 and 5, the log has three entries, a line each. The snapshot after the third holds 3 lines, 3 rectangles and 1 box.

**An entry is the smallest snapshot.** A log with only one step in it builds one piece, the line that is the step
(`fullStructure_of_one_step`). So an entry and a snapshot are the same kind of thing at different sizes, and every plane and volume
comes from joining entries. A snapshot needs no object of its own in Lean, because any moment is already the front of the finished
structure.

**A snapshot can be made a record.** Write it down, and it is one. That adds no information, because the log rebuilds it at any time;
it only saves the replay. Does choosing which snapshots to write down need the axiom of choice? No. Naming a step m gives exactly one
snapshot, by a rule (`fullStructure_take`), and a rule such as "every step" or "every hundredth" gives a whole sequence of them. The
axiom of choice is for picking from infinitely many collections when no rule says which. `fullStructure_take` and every fact in this
section are proved without it.

**The log and the chain.** A chain is links together with the operation that composes them. A log is only the list of entries. Give
its entries an operation and it is a chain: `join` gives the structure, and composing layer by layer gives the layer aggregates.

**When do two snapshots match?** Exactly when the same steps were taken in the same order.

- *The same steps always match, wherever in the log they stand.* `fullStructure_window` takes out what one stretch builds alone, and
  that depends on nothing outside the stretch. So two stretches from different parts of one log can match.
- *Nothing else matches.* Equal structures come from equal logs (`fullStructure_injective`). An undo is an entry like any other here,
  so a step taken and undone leaves its own mark.
- *Totals can match when snapshots don't.* Trading two steps around an undone one, or taking a step and undoing it, goes unseen in
  the layer aggregates only (page [9.2.5.9.1.6](../9_2_5_9_1_6__undone-steps/README.md)).

**Aggregate or layer aggregates?** A chain of numbers has one aggregate. A chain of steps with directions has one total for each order
of directions, and those together are its layer aggregates. They are also an aggregate, of the chain whose links are single steps.

In computing, a log that is replayed to get the current state is called *event sourcing*. Its entries are records that never change,
and the state at one entry, saved so that the replay can start there, is a *snapshot*, as here. Two words differ. There, *aggregate*
names the thing that owns the log, and a value replayed from it is a *projection*; here an aggregate is that replayed value. And
joining two logs there is appending; here the later entries also gain the pieces they make with the earlier part.

## Taking a join apart

**A join can be undone exactly, given one number: how many pieces came first.** Take that many off the front, and then one piece in every
(that many + 1) of the rest (`firstPart_join`, `secondPart_join`). Know the whole and either part, and the other is settled
(`first_eq_of_join_eq`).

**Without the number, the only ways apart are the cuts of the chain.** If any two structures join to what n steps build, then they are
what the first m steps and the rest build, for some m (`split_of_fullStructure`). So there are n + 1 ways apart, and single steps
are the parts that can't be split.

Composing layer aggregates gives no such hint. Among all possible sets of them every one is a part of every other, because they have an undo
(`exists_compose_eq`). Layer aggregates known to come from a chain of steps do say more, because that chain can nearly be read back from them
(next paragraph). The pieces show every cut directly.

**What the sums forget.** The structure gives back every step, in order (`links_fullStructure`), so it and the list of steps settle each
other. The layer aggregates, on a dial with an inverse, lose exactly two things: steps of nothing, and the order of neighbouring steps
along one line (page [9.2.5.9.1.4](../9_2_5_9_1_4__signature/README.md), over a field where equality can be decided). On dial 0 they
keep only lengths. So where two pieces land in one entry, the other entries still tell them apart:

![The walk 2 right, 3 up, 5 right. The entry for right holds both 2 and 5; every other entry holds one piece](figures/folding.png)

**The structure is itself a set of layer aggregates**, those of a walk in which every step has a direction of its own. Name each step by its
place in the chain, and each entry is 1 for a piece and 0 otherwise. If two steps share a name, the entry counts how many pieces have
those sides (`entry_of_own_directions_counts_pieces`). The layer aggregates of the actual walk fold together the axes that share a direction.

## A curve

A curve has no smallest step, so it has no last piece. What it does have:

- **A full structure for every cut**, whose steps are the layer aggregates of the parts. Its pieces add up to the curve's layer aggregates exactly,
  however coarse the cut (`Curve.sum_over_pieces_of_cut_eq_layerAggregates`). There is no error to bound.
- **One system.** Cut finer, and each piece splits into the finer pieces inside it. None is lost, none is new
  (`fullStructure_flatten_perm`), and its size is their sum (`size_eq_sum_inside`). On dial 1, a side made of 2 and then 3 is
  2 ∘ 3 = 11, and a rectangle of that side by 5 is 55 = 10 + 15 + 30: two finer rectangles and a box.

So a curve's full structure is the whole system of cuts. What it could become is a single object: for each n, a density over n times
in order, t₁ < … < tₙ, that every cut reads. That would take a way to add up over regions of ordered times in the library,
which so far adds up over boxes.

## How we got there

- **First try: a list of sizes.** For steps 1, 2 and 2, a list of sizes holds several 2s, and nothing says whether a 2 is a length or
  a 1 by 2 rectangle. A piece has to keep its sides. It doesn't have to keep its size, which its sides and the dial settle, or its
  place: number the pieces from 1, write the number in binary, and the 1s say which steps it uses (this last remark is by hand).
- **Second try: the cube's corners.** `CircleOp.groups` already lists every choice of steps, and the sizes add up as they should. But
  its order puts later steps' pieces among the earlier ones, so an earlier moment isn't a front part of the list. Listing pieces as they
  are built fixes that, and `join` then groups exactly, order included (`join_assoc`).
- **Numbers, then layer aggregates, then one proof.** Both sums obey the same rule because both operations are a + b + (cross term). Stating
  it for that shape gave one proof for both, and for every dial.

## Assumptions

- Sums over pieces ask for a commutative addition with a 0 and an associative cross term that spreads over it. For numbers and
  layer aggregates on dial k that is any commutative semiring. `exists_compose_eq` asks for subtraction.
- The part on curves takes over the assumptions of page [9.2.5.9.1.1](../9_2_5_9_1_1__curved-edges/README.md).
- "Rectangle" and "box" are sizes with sides at right angles, one axis for each step. In a walk where steps share directions they are
  not shapes in the plane of the walk.
- By hand only: the binary numbering, and the pictures on dials 2 and −1. Nothing is checked only numerically.

## Known vs new

**Known: the parts, under several names.**

| Here | In the literature |
|---|---|
| the sum over pieces | the subset expansion of a product, ∏(1 + xᵢ) = Σ over subsets; inclusion–exclusion on dial −1. Already in this library as `CircleOp.one_add_foldCirc_eq_corners` for dial 1 |
| pieces and `join` | the faces of a simplex, and the *join* of simplicial complexes, whose face counts multiply |
| unique ways apart | simplicial complexes factor uniquely under join (Theorem 3.14 of the 2026 preprint below; that join ignores order). Here the parts are single steps, so the structures under `join` are the *free monoid* on the steps |
| pieces of a word | *scattered subwords*; counting them gives *binomial coefficients of words*, and the sum of them all is the *Magnus transformation*, which sends a letter a to 1 + a |
| the sums by directions | the iterated-sums signature |
| getting the steps back | harder versions are studied: how short may the subwords be and still determine the word (Krasikov and Roditty; Dudik and Schulman) |

**Ours:** the arrangement. The operation is run on the pieces themselves, so every aggregate in the library, on every dial, is a
reading of one structure; one statement sweeps each dimension into the next; a stretch of time and an undone join are read off the
finished list; and a curve's layer aggregates are the exact sum over pieces of any cut. We found no source that sets it out this way, and each
step of it is elementary. An arrangement of known mathematics, not new mathematics.

## Next steps

- **A curve's structure as one object**, as described above. This is the lead most worth following: it would hold the area and
  volume of a curve before anything is added up.
- **Pieces with a sign.** Nothing joins to a structure to give back nothing, because pieces only accumulate. Let pieces count
  negatively and there would be an undo, as layer aggregates have one. The known form is the group of series with letters that don't commute.
- **Fewer proofs.** The layered form of an aggregate (`yield_aggregate_equal_weighted_sum_of_elementary_symmetric_polynomials`), the sum over
  corners (`one_add_foldCirc_eq_corners`) and the iterated sum in the layer aggregates could each be read off this page's theorem.

## Sources

Consulted online in December 2026 for the points named here, not read in full, except where marked.

- P. J. Chocano and L. F. Prieto-Martínez, "Negative-Dimensional Simplicial Complexes via the Grothendieck Group of the Join
  Monoid" (preprint, 2026).
  https://arxiv.org/abs/2611.14300 (Propositions 3.1 and 3.2, Theorem 3.14, Lemma 5.10).
- P. Fleischmann, M. Lejeune, F. Manea, D. Nowotka and M. Rigo, "Reconstructing words from right-bounded-block words" (2020).
  https://arxiv.org/abs/2001.11218 (binomial coefficients of words, and the results on reconstruction it credits).
- J. Diehl, K. Ebrahimi-Fard and N. Tapia, "Time-warping invariants of multidimensional time series", *Acta Applicandae
  Mathematicae* 170 (2020). https://arxiv.org/abs/1906.05823
- M. Lothaire, *Combinatorics on Words* (1983), chapter 6, for subwords and the Magnus transformation (from memory).
- Microsoft, "Event Sourcing pattern", Azure Architecture Center, for the computing terms.
  https://learn.microsoft.com/en-us/azure/architecture/patterns/event-sourcing (found by search, not read in full).
