# Area and volume as layers of a composition

**Tree [9.2.5.9.1-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.9 The core · Lean: `Lean_9_2_5_9_1__LayerAggregates.lean`, `Lean_9_2_5_9_1__Vectors.lean`

> **Names:** some words on this page (layer, face, box, length, step, turn) also mean something else in standard math,
> physics or computing. [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

A small core for area, resting on the operation. It says where area comes from, gives an object that keeps length, area
and volume side by side, and proposes three moves on it. Status: working; built and checked, with no `sorry`, no axiom of
choice and no real numbers. The moves are candidates, and every name here is provisional. Parent: [9.2.5.9 The
core](../README.md). Lean:
[`Lean_9_2_5_9_1__LayerAggregates.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1__LayerAggregates.lean).

## The answer

**Area is made by composing.** One step has length and nothing else. Compose two steps in different directions and the
operation's cross term, k·a·b, is the rectangle between them. Compose three and k²·a·b·c is the box. In general a chain of
n steps holds nothing for more than n directions, and for n directions it holds k^(n−1) times the product of its sides. One
formula covers every dimension.

![One step has only length; two composed steps make a rectangle; three make a box](figures/grow.png)

**What this shows, and what it assumes.** The product of two numbers is already in the operation's definition,
a ∘ₖ b = a + b + k·a·b, so "2 times 3 is 6" is put in, not derived. What is derived is *where* it lands: no step carries an
area, every area in a chain comes from a pair of steps, and its size, its sign and its dependence on order all follow from
composing. Keeping two directions apart is a choice of numbers to compose (words that remember their order), not a new
operation.

## What you can build: the layer aggregates of a chain of steps

A step is so much of each direction. Give the operation a product that keeps directions apart, so that across-then-up and
up-then-across go in different places, and run it along the steps. The result is the walk's **layer aggregates**, one
total for each order of directions:

| Read it at | Lean | Holds | When you compose a, then b |
|---|---|---|---|
| one direction i | `length i` | how far the chain goes along i | lengths add |
| two, i then j | `face i j` | the rectangles "some i, later some j" | faces add, plus k·(length i of a)·(length j of b) |
| three, h, i, j | `box h i j` | the boxes "some h, later i, later j" | boxes add, plus k·(a length by a face, and a face by a length) |
| any word | `entry` | the layer of that many directions | every way to cut the word between a and b |

Nothing is subtracted to isolate the area: the lengths, faces and volume all stay, each in its place.

### Which totals to carry, and what each choice remembers

| Carry | Remembers | Forgets |
|---|---|---|
| **a number, dial fixed** | the product of the slopes 1 + k·a, and nothing else (`aggregate_eq_iff_product_of_slopes_eq`, for a dial with an inverse) | which layer anything was in: on dial 1, a 1 by 1 square and a bare length of 3 both have aggregate 3 |
| **a number, dial left open** | every layer: the coefficient of qⁿ is the sum of all products of n + 1 sides (`coeff_aggregate_open_dial_equal_esymm`) | the order of the sides (`esymm_perm`), and which direction each side was |
| **lengths and signed area** | where the chain ends, and the area it turned through | anything the two regions share: the corner each slanted step cuts, and all volume |
| **the layer aggregates** (proposed) | every layer, every direction, and the order | a step of nothing (`layerAggregatesOfSteps_zero_step`), and the order of two neighbouring steps along one line (`steps_commute_iff`); on a dial with an inverse, nothing else (page [9.2.5.9.1.4](9_2_5_9_1_4__signature/README.md)); with undone steps, page [9.2.5.9.1.6](9_2_5_9_1_6__undone-steps/README.md) |

The core should carry the layer aggregates. The other three are readings of it: use one direction and it is the open dial's
list (`iteratedSum_one_direction`); subtract opposite faces and it is the signed area.

One step wider than all of these is the *full structure*, which keeps every length, rectangle and box as its own piece and so forgets
nothing about the steps. The layer aggregates are its sums (page [9.2.5.9.1.5](9_2_5_9_1_5__full-structure/README.md)). That page also defines the words used
here: the *log* of steps, the *structure* it builds, a *snapshot* of it at one step, and the layer aggregates.

## How layer aggregates relate to a vector

**The lengths are a vector. The layer aggregates as a whole are one only on dial 0.** Lean:
[`Lean_9_2_5_9_1__Vectors.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1__Vectors.lean).

| A vector space says | Lengths, any dial | All the layer aggregates |
|---|---|---|
| joining is adding | yes (`length_compose`) | only on dial 0 (`entry_compose_dial_zero`); elsewhere a cross term comes in |
| order doesn't matter | yes | with two directions or more, only on dial 0 (`compose_comm_iff_dial_eq_zero`) |
| everything has an undo | yes | yes, on every dial (`compose_undo`). A number at the wall has no undo; layer aggregates are never at a wall, since they hold 0 for the empty word |
| c·(u + v) = c·u + c·v | yes | yes, with stretching for scaling: lengths times c, areas times c², volumes times c³ (`stretch_compose`) |
| (c + d)·u = c·u + d·u | yes | no: a step twice as long is not the step taken twice (`face_of_jump_depends_on_cut`). It holds along a straight curve (`Curve.layerAggregates_segment_add`, page [9.2.5.9.1.3](9_2_5_9_1_3__jumps/README.md)) |

On dial 0 a chain of steps keeps no areas at all, so there the layer aggregates *are* its lengths. Every dial k with an undo is dial 1 in other
units (`timesDial_compose`).

**Forget the history and the vector is what is left.** Taking lengths turns joining into adding, every vector is the lengths of some
step, and what is forgotten is exactly the closed loops, the layer aggregates whose lengths are all 0.

**Two directions and one area are the Heisenberg group.** Put two lengths and the face between them in an upper triangular 3 by 3
matrix. Joining walks multiplies the matrices, on every dial (`upperTriangular_compose`). The layer aggregates go on through every
layer.

**Point plus arrow holds for lengths, and changes for layer aggregates.** Between two places there is exactly one vector. There are many
sets of layer aggregates, and any two of them are one closed loop apart (`stop_eq_iff_differ_by_closed_loop`).

All of this is known: layer aggregates with an undo form a group of series in letters that don't commute, stretching is its *dilation* (as in
a Carnot group), and the vectors are that group with its loops divided out.

## What is true of it: three moves

| Working name | Move | Says | In calculus |
|---|---|---|---|
| **grow** | yield layer aggregate of steps equal dial power times iterated sum | each layer is made by composing: pick one step per direction, in order, multiply, add up | area as a sum of boxes |
| **fill** | yield opposite faces and step corners equal product of lengths | the region under a walk, the region beside it and the small corners fill the rectangle | integration by parts |
| **turn** | yield commutator of layer aggregates equal cross product of lengths | swap the order and what is left is the signed area between | the area round a loop |

![Left, a staircase splits its rectangle into the region under it and the region beside it. Right, two displacements taken in either order span a parallelogram](figures/fill-and-turn.png)

| Step | Equation | Shape |
|---|---|---|
| compose | face(a ∘ₖ b) = face a + face b + k·aᵢ·bⱼ | put b's picture at the end of a's; one new rectangle opens, a's width by b's height |
| fill | faceᵢⱼ + faceⱼᵢ + k·Σ vᵢvⱼ = k·lengthᵢ·lengthⱼ | the walk cuts its rectangle in two; a slanted step also cuts a small corner |
| turn | faceᵢⱼ(a ∘ₖ b) − faceᵢⱼ(b ∘ₖ a) = k·(aᵢbⱼ − bᵢaⱼ) | the two orders are the two ways round a parallelogram |

Regroup, carry and collapse still do the walking. Cutting a chain anywhere is `layerAggregatesOfSteps_append`. Fill is carry with one
named relation, "these pieces fill the rectangle". Collapse gives the lengths, and its closed-loop reading removes the
starting corner from the area round a loop. Carry was stated for one dial's chain; it never used any property of the
operation, so it now has a form for any two operations (`CompositionCompatibleRelation.fold`), and the chain's own statement is unchanged.

## Area calculations as readings of the layer aggregates

- **Under a curve.** Walk through the points of the curve. The face "up, then across" is height so far times the next bit
  of width, added up: the left sum (`face_layerAggregatesThroughCorners`).
- **By parts.** Fill, on corners: the two left sums and the small corners make the whole rectangle
  (`areas_beside_layerAggregatesThroughCorners_fill_rectangle`).
- **Round a loop.** For a closed walk with any number of corners, one face less the other is the sum of the corners' cross
  products times k: k times twice the area enclosed (`twiceSignedArea_of_closed_chain_equal_successive_cross_products`). Pages
  [3.1](../../../../3__quantum/3_1__why-i/README.md) and [3.4.2](../../../../3__quantum/3_4_2__quantum-action/README.md)
  expand the case of three steps, a triangle and a quadrilateral by hand; those are its smallest settings.

## One area proof, before and after

*The area under y = x from 0 to 1 is one half* ([page 9.2.5.4.14](../../9_2_5_4__limits/9_2_5_4_14__integral/README.md)).
Before, it guessed the antiderivative x²/2 and checked by algebra how well it fits each box:

```lean
have h := yield_area_equal_by_antiderivative_of_fraction_curve … (fun x => x * x / 2) (M := 1 / 2) …
  -- then 12 lines of algebra comparing x²/2 with x·(y − x) on a box
```

After, the picture is the proof. A staircase of equal steps has as much under it as beside it, and with the small squares on
the diagonal they fill the square:

```lean
theorem two_leftSum_x_add_boxWidth (n : Nat) : 2 * leftSum (fun x : α => x) 0 1 n + boxWidth 0 1 n = 1
```

![A unit square with 4, 8 and 16 steps up the diagonal: equal regions under and beside, and squares on the diagonal that shrink away](figures/half-square.png)

So the left sum is known exactly at every step, not only bounded, and the width halves away. The theorem's name and
statement are unchanged. It isn't shorter: the final proof drops from 18 lines to 10, but the filling lemma takes about 20,
most of it matching the integral page's way of writing its boxes.

## What didn't work, or didn't get better

- **Adding moves of the plane leaves no area.** Plain shifts of a plane commute exactly, so the order of two of them leaves
  nothing. The area needs a place of its own to go, which is what the second layer is.
- **The commutator of affine maps is not enough on its own.** Read a step (x, y) as the affine map with slope 1 + k·x and
  intercept y. For two steps the commutator leaves exactly the layer aggregates' number (`affine_commutator_eq_layerAggregates_commutator`).
  For a longer walk it doesn't: going out by x and later back by −x multiplies the slopes by (1 + k·x)·(1 − k·x) = 1 − k²·x², which
  is not 1, so round a square the aggregate is not even a shift, while the layer aggregates still hold the area. Affine maps mix the higher layers into one intercept.
- **One new rectangle as dial 1 less dial 0.** a ∘₁ b − a ∘₀ b = a·b is true, but it throws away the lengths, and it is the
  definition read back.
- **Exact statements at each step are not yet areas under curves.** The corners still have to vanish. That is
  [9.2.5.9.1.1 Area under a curved edge](9_2_5_9_1_1__curved-edges/README.md), which bounds them all at once and builds one
  set of layer aggregates for the whole curve.

**Between the two leads, the cross term is the starting point and the commutator is a consequence.** Turn follows from the
compose rule in one line; the compose rule can't be recovered from the commutator, which sees only the difference of two
opposite faces and never the two themselves.

## Assumptions

- Grow and fill ask for a commutative semiring: adding and multiplying, no subtraction and no order. Turn and the readings
  through corners ask for a commutative ring.
- Layer aggregates hold nothing for the empty word (a field of the structure). Undoing them subtracts, so it asks for a commutative ring.
- `aggregate_eq_iff_product_of_slopes_eq` asks for a dial with an inverse.
- Read "area" for a face only when the steps' directions are at right angles, or as a signed area in the coordinates given.
- Nothing on this page is checked only numerically. The comparison with intrinsic volumes below is by hand.

## Known vs new

- **Known: all the mathematics.** The layer aggregates are an *iterated-sums signature*, the discrete form of a *path signature*;
  that joining walks composes their layer aggregates is Chen's property, and fill is the quasi-shuffle relation in degree two (summation by
  parts). Turn is the commutator of the Heisenberg group, and the loop reading is the shoelace formula. The open dial's
  coefficients are the elementary symmetric polynomials. That a smooth path's signature determines it up to retracing is a
  theorem of Hambly and Lyons; it is about paths, and is not used or proved here.
- **Known, and checked by hand only: boxes and thickening.** For a box, layer n of the open dial is its n-th *intrinsic
  volume*: all lengths, all faces, then the volume. The slope 1 + k·(aggregate) is a *Steiner formula* for a box thickened by a
  box: with r = 1/k, rⁿ·∏(1 + k·aᵢ) = ∏(r + aᵢ). Thickening by a ball instead brings in the volumes of balls, so curved
  edges would bring in π, which the library holds only as a limit. That is a lead, not a result.
- **Ours:** reading these as one composition on any dial, with the dial's power marking the dimension; the statement of what
  each choice of totals forgets; and this arrangement as three moves next to regroup, carry and collapse. An arrangement of known
  mathematics, not new mathematics.

## Pages under this one

- [9.2.5.9.1.1 Area under a curved edge](9_2_5_9_1_1__curved-edges/README.md): one bound for all the corners, one set of layer
  aggregates for a curve, and the area proofs that read them.
- [9.2.5.9.1.2 Integrals as recomposed steps](9_2_5_9_1_2__recomposition/README.md): what the steps settle on their own, where the
  start is kept, and the shape of whatever was not kept.
- [9.2.5.9.1.3 Curves with jumps](9_2_5_9_1_3__jumps/README.md): a jump is crossed while the clock stands still, and the crossing
  is one link of the chain of layer aggregates.
- [9.2.5.9.1.4 The filling rule in every layer, and what the layers pin down](9_2_5_9_1_4__signature/README.md): the product of any
  two entries, on any dial and for a curve, and exactly which chains share their layer aggregates.
- [9.2.5.9.1.5 The full structure a chain builds](9_2_5_9_1_5__full-structure/README.md): every length, rectangle and box kept as its
  own piece, with the layer aggregates and the aggregate as sums over them.
- [9.2.5.9.1.6 What layer aggregates forget when steps can be undone](9_2_5_9_1_6__undone-steps/README.md): beyond a step meeting its
  own undo, one rule about three tips on a line, and nothing else.
- [9.2.5.9.1.7 A curve that never stops is never read as rest](9_2_5_9_1_7__steady-curves/README.md): for a curve, the layer aggregates can tell which of
  two steps swapped around an undone one came first, and a curve that never stops and turns gently loses only its clock and its starting point
  (all in Lean; with corners short of straight back, by hand).
- [9.2.5.9.1.8 Functions on the log of steps](9_2_5_9_1_8__log-functions/README.md): the operations of an event log beside the library's own,
  and the one that was missing, a compaction that keeps every total.

## Next steps

- **The area under x² from the volume layer.** Three equal regions of a cube, one for each direction that comes last, would
  give one third the way two halves of a square give one half here.
- **Substitution and swapping the order of two areas**, as facts about layer aggregates under a change of directions.
- **Closed walks on a grid**, where the enclosed area is a sum of unit squares: the discrete Green's theorem.

## Sources

- K.-T. Chen, "Integration of paths, geometric invariants and a generalized Baker–Hausdorff formula", *Annals of
  Mathematics* 65 (1957), 163–178 (from memory).
- J. Diehl, K. Ebrahimi-Fard and N. Tapia, "Time-warping invariants of multidimensional time series", *Acta Applicandae
  Mathematicae* 170 (2020): the iterated-sums signature, its quasi-shuffle relation and Chen property.
  https://arxiv.org/abs/1906.05823
- B. Hambly and T. Lyons, "Uniqueness for the signature of a path of bounded variation and the reduced path group", *Annals
  of Mathematics* 171 (2010). https://arxiv.org/abs/math/0507536
- D. Klain and G.-C. Rota, *Introduction to Geometric Probability* (1997), for intrinsic volumes (from memory).
