# Where order matters: matrices, turns and trips round a loop

**Tree [9.2.5.9.2-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.9 The core · Lean: `Lean_9_2_5_9_2__Loops.lean`

> **Names:** some words on this page (loop, ladder, trace, class function, link) also mean something else in standard math,
> physics or computing. [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

What the [core](../README.md) needs so that it covers things that can't be swapped, such as matrices, rotations and quaternions, and
what it says about going round a loop of them. Status: working; built and checked, with no `sorry`, no axiom of choice and no real
numbers. Lean: [`Lean_9_2_5_9_2__Loops.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_2__Loops.lean), on top of
the base file and [`Lean_9_2_5_9__ChainMoves.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9__ChainMoves.lean).
Parent: [9.2.5.9 The core](../README.md).

![Three pictures: the dial in the corner where two sides meet; a ladder of five rungs whose rails are two chains; a loop of three links with its aggregate read from each start, three different matrices with one trace](figures/where-order-matters.png)

## The answer

**Nearly everything carries over, and it takes one change and one new move.**

| Piece | Where order matters | What it needs |
|---|---|---|
| slopes multiply, grouping, zero, change of units, powers, sums | **holds** | the dial written between the two elements, a + b + a·k·b |
| carry | **holds** | nothing |
| regroup, cutting and nesting | **holds** | grouping and a unit |
| regroup, reordering | holds for the links that commute with each other | those links commuting, not the operation |
| collapse | **holds**, now a case of the ladder below | grouping and a unit |
| a loop's aggregate | **is turned about** by a new start or a new zero, and its class stays | the ladder |
| a loop left exactly as it was by corrections | only if its aggregate passes the first correction | that, and cancelling in place of an undo |

## 1. The dial sits in the corner

Two sides a and b meet in a corner, and the dial k weighs the rectangle between them. Written as a·k·b, it stands where the sides meet.
For numbers that is k·a·b, so nothing changes there (`circK_eq_add_add_mul`). Where order matters the place counts:

- **Between the two**, a + b + a·k·b groups for every dial, in any ring and even without subtraction (`circK_assoc`). The slopes multiply,
  1 + k·(a ∘ₖ b) = (1 + k·a)(1 + k·b), and so do the slopes with the dial on the other side, 1 + a·k.
- **In front**, a + b + k·a·b groups only if the dial can slide past the elements: exactly when k·(k·a) = k·(a·k) for every a
  (`circN_assoc_iff`, [page 0.4.4](../../../../0__trunk/0_4_4__operation-at-levels/README.md)).

A dial that is a number slides past everything, so the two agree for matrices on a number dial too. They part only when the dial is itself
a matrix. So the base file now defines the operation with the dial between, for any semiring, and the facts for numbers are the same
theorems read on numbers. Only what swaps two elements still asks for commuting.

What order is worth is the difference of the two corners: a ∘ₖ b − b ∘ₖ a = a·k·b − b·k·a (`circK_sub_circK_eq_mul_mul_sub_mul_mul`).

## 2. One move: the ladder

**Yield start composed with aggregate equal aggregate composed with end by stepwise intertwining** (working name: *intertwine*).

- *Plain words.* Two chains run side by side, and at each place one value carries the one over to the other. If every small square
  closes, the big one does: carry over and go along, or go along and carry over.
- *Equation.* If gᵢ ∘ tᵢ = sᵢ ∘ gᵢ₊₁ for every i < m, then g₀ ∘ (t₀ ∘ … ∘ tₘ₋₁) = (s₀ ∘ … ∘ sₘ₋₁) ∘ gₘ.
- *Shape.* A ladder. The chains are the rails, the values g are the rungs, and a rung slides along one square at a time.

It asks for grouping and a unit, and nothing is undone. Three things that looked different are settings of it:

| Setting | What it says |
|---|---|
| one rail holds nothing | **collapse**: steps from place to place come to one step. Its proof is now one call of the ladder |
| the rungs are the links themselves | **another start**: beginning a loop one link later turns its aggregate about by that link (`aggregates_from_neighboring_starts_intertwined`) |
| the last rung is the first | **another zero at every place** of a loop: its aggregate is turned about by the first change |

So changing the start and changing the local zeros are not two effects. They are one.

**Is the ladder a field?** No: it relates two chains, and a field belongs to one. **Is a loop a new expression?** No: it is a chain whose
last place is its first, and a structure for it would hold nothing the chain doesn't. What is new to build is the thing that can be read off
it, next.

## 3. What a loop keeps

A **class function** (`ClassFunction`) is a reading that can't tell a ∘ b from b ∘ a. It has two fields, `read` and `swap`. The trace of a
matrix is one on any number dial (`traceOnDial`), and where order can be ignored every reading is one.

- It reads the same from every start, with no undo needed (`ClassFunction.read_same_from_any_start`).
- It reads the same whatever the local zeros, if the first change has an undo (`ClassFunction.read_same_for_any_local_zeros`).
- **Nothing finer stays.** Take two loops of links that can be undone, and a first change h that can be undone. Zeros can be found at
  every place, beginning and ending with h, that make the one loop look like the other *exactly when* h turns the one aggregate about into
  the other (`closed_rungs_exist_if_and_only_if_aggregates_intertwined`). The theorem holds for any h. Without an undo it says less, since
  the wall, −1/k, absorbs everything and so carries any loop over to any other. One class function alone can miss a difference: the trace
  doesn't tell [1 1 ; 0 1] from the unit matrix.
- **When a loop keeps nothing.** Its steps lead from a place that can be cancelled, such as 0, through the others and back exactly when its
  aggregate is the unit, in any order and with no undo (`closed_places_exist_if_and_only_if_aggregate_is_identity`). From the wall every
  loop of steps closes, whatever its aggregate.
- **When a loop keeps everything.** If the aggregate passes the first change, and that change can be cancelled, it stays exactly as it was
  (`aggregate_unchanged_by_intertwined_links_when_start_commutes`). Numbers are one case, and the closed-loop reading now rests on it, with cancelling
  where it used to ask for an undo. A half turn, −1, held round a loop of turns is another.

## 4. Tried on proofs that stood outside

- **Matrices** ([7.1.2](../../../../7__pure-math/7_1_2__linear-algebra/README.md)). Two-by-two matrices are now a ring in Lean, so four facts that were checked entry by
  entry are citations of the base file.
- **Operators** ([7.2.3](../../../../7__pure-math/7_2_3__functional-analysis/README.md)). Slopes, grouping and zero are citations too.
- **The two totals that had no tie.** `nsum` on page 7.2.3 and `S` on page 3.3.3.3.1 are now aggregates on dial 0, by collapse.
- **The dial in front** ([0.4.4](../../../../0__trunk/0_4_4__operation-at-levels/README.md)). That page writes k·a·b for a number dial. Its
  slopes and its grouping are now read off the base file, by one fact that says when the two ways of writing agree
  (`circN_eq_circK_of_comm`), and three private copies of that form (pages 0.1.2, 9.4.1 and 4.4.29.32.1) are gone.
- **Loops of clocks** (pages 4.4.29.18 and 4.4.29.19). Both pages proved their loop facts for three links. Both now have them for any number
  of links, from the ladder.

## Misses on the way

- Keeping the dial in front and asking that it commute with the elements works for grouping and slopes, but every fact then carries a
  condition. With the dial between, the condition is gone.
- A loop as its own structure was weighed and not built, since it would hold nothing that the chain doesn't.
- Moving the dial broke a few dozen proofs about numbers, mostly pages with a private copy of the operation written k·a·b. Each needed a
  word or a line, and no statement about numbers changed its meaning.

## Assumptions

- The ladder: one operation that groups and has a unit. Nothing else.
- Class functions round a loop: that the first change of zero has an undo on both sides. For another start, no undo.
- "Nothing finer stays": that every link of one of the two loops has an undo on both sides, and, to read it as turned about, that the
  first change has one too.
- "When a loop keeps nothing": that composing with the first place can be cancelled. "When a loop keeps everything": the same for the first
  change.
- Octonions stay outside. They don't group, and grouping is the one thing the whole core rests on.
- Nothing here is checked only numerically.

## Known vs new

**Known, all of it.** The operation with the dial between is a homotope of the ring (associative and Jordan algebra). One square of the
ladder is a semiconjugation (Mathlib `SemiconjBy`), the whole is a pasting of commuting squares. A cyclic rotation conjugates a
product, traces are class functions, and a loop's product up to conjugation is the holonomy of a connection on a circle up to gauge.
In physics this is the lattice form of a gauge field: links that carry a turn, a free choice of zero at every place. What is
left round a loop is its aggregate up to being turned about, and a Wilson loop is one reading of that. The equation is the same one,
gᵢ ∘ tᵢ = sᵢ ∘ gᵢ₊₁, so the tie is real and not only a likeness. It is shown here for one loop, not for a lattice whose loops share links,
and it says nothing about what such a turn costs, which is where the physics is.

**Ours** is the arrangement: one ladder that holds collapse, a new start and new zeros together, for any operation that groups.

## Next steps

- **The pages that still write their own copy** (4.1.3, and three-by-three matrices on 7.1.2) can read the base file the same way. Quaternions and three-by-three matrices first need their ring laws in Lean, once each.
- **Undo** ([0.1.8](../../../../0__trunk/0_1_8__undo/README.md)) is stated for commuting numbers. Where order matters an undo has to work from both sides, and the
  undo of a ∘ b is the undo of b, then the undo of a.
- **A carry between places.** Carry keeps one relation for every link. If the relation could name the places a link runs between, carry and
  the ladder would be one walk. Sketched, not built.
- **Dials that are themselves matrices.** Now that they group, page 7.2.3's dials could be tried with them.
