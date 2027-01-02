# The aggregate: the operation folded over many elements, and the grain of each dial (Dec 18, 2026)

**Tree [0.1.9-W](../../../docs/TREE.md)** · working · 0 Trunk: the operation › 0.1 Statement and axioms

> **Names:** some words on this page (aggregate, norm, finalize, re, im, generalized polar coordinates) also mean something else in standard math,
> physics or computing. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is.** The operation a ∘ₖ b = a + b + k·ab run down a whole list, the way SQL's SUM runs + down a column,
on both dials, with a table of what one value of each dial attaches to (its grain). Lean:
[lean-library/FusedAlgebra/Foundations/Lean_0_1_9__Aggregate.lean](../../../lean-library/FusedAlgebra/Foundations/Lean_0_1_9__Aggregate.lean);
checks: [checks.py](checks.py) (saved output [checks_output.txt](checks_output.txt); "checks N" below is the N-th line). Status: working; on main and
built choice-free and real-free. The proposal to put d into the operation itself is pending
review by the maintainer. Parent: [0.1 Statement and axioms](../0_1_1__axioms/README.md); the inverse it uses is the
[undo, 0.1.8](../0_1_8__undo/README.md); axioms are listed only in [docs/AXIOMS.md](../../../docs/AXIOMS.md).

![The grain of each dial, the aggregate as a carried pair, and a pole stepped over](aggregate.png)

*Rebuild: `python3 figures.py` (writes the 256-colour aggregate.png), `python3 event_in_the_middle.py` for the picture of a log, and
`python3 two_dials.py` for the picture of two dials.*

## Why this page exists

Goals (Dec 18, 2026): keep the dials in the same bounded context as the operation, and add them to the operation.
There may be an aggregate operation that relies on the weighted circle operation; this page explores it. That needs
the grain of each dial to be understood. The core would then be this fundamental set of operations, still built on
one operation.

## The picture

Still one operation, ∘. Two things are built from it: its inverse (the undo, page 0.1.8) and its fold (the
aggregate, this page). Nothing here adds a second operation.

1. **The grain (panel 1).** Grain is the data-warehouse word for what one row of a table stands for. Asked of each
   dial, it sorts them into four places:

   | Dial | One value attaches to | So in the aggregate it is |
   |---|---|---|
   | k, trace dial | the number system (one per system) | a setting of the numbers the operation runs on ([below](#two-dials-a-number-system-then-one-reading)); its size can be moved into the elements (x → k·x), leaving d/k². With d = 0 it is the operation's own dial |
   | d, determinant dial | the number system (one per system) | the other setting of those numbers |
   | s, height | the operation, used at row grain (along one axis) | a setting of how a pair composes |
   | p, roundness (p = 2ˢ) | the same operation, used at group grain (across the axes) | the same setting, applied after grouping |
   | t, odds | one element | a column the aggregate runs over |
   | r, ratio | one piece | a column the aggregate runs over |
   | q, commutation factor | one swapped pair | appears only if the order matters; then the aggregate needs an ORDER BY |
   | D, zoom | one group | a result the aggregate hands back, not an input |

   So the aggregate carries **no dial of its own**. The dials k and d stay inside ∘ and the numbers it runs on; the per-element values are what it
   runs over; the per-group numbers are what it returns; how to group (the GROUP BY key) and, when q ≠ 1, the order
   are the aggregate's own structure, not dials.

2. **The aggregate (panel 2).** On dial k alone the aggregate is already in the library, `(chain k l).aggregate`: fold ∘ₖ
   down the list. The second dial d brings a division, (a + b + k·ab)/(1 − d·ab). Done step by step that division can hit
   zero partway. The fix is the one SQL uses for AVG: carry a small state and divide only at the end. Here the state
   is a pair. Each element x enters as 1 + x·ε in the number system with ε² = k·ε − d (the one the two dials pick),
   the pairs are multiplied, and the value is the second number over the first, once.
   - Multiplying pairs groups any way and ignores order, so the list can be split anywhere, each part composed on
     its own and the results composed (map-reduce; the GROUP BY rollup).
   - On d = 0 the first number stays 1 the whole way: the running value is the answer and there is no division
     (`(chain k l).aggregate`, exactly). In SQL's words the aggregate is distributive on d = 0 and algebraic on d ≠ 0.
   - The pair's norm re² + k·re·im + d·im² is the product of each element's generator 1 + k·x + d·x².

3. **A pole on the way (panel 3).** On (k, d) = (0, 1) the operation is the tangent addition rule and the pair is a
   vector whose slope is the value. 1 ∘ 1 is 45° + 45° = 90°: straight up, no value. Step by step the fold stops
   there. The state does not: one more element, −1, turns it back to slope 1, the right answer.

4. **s and p: one condition at two grains.** Merging s and p into one exponent dial would be a big step. The picture
   is a similar condition in a WHERE and a HAVING clause in SQL. That is what the checks show. There is one definition, the height-s lift x ↦ x^(2ˢ) of +. Used along one axis, it joins a
   row's segments (s, like WHERE, before grouping). Used across the axes, it aggregates a group's coordinates (p = 2ˢ,
   like HAVING, after grouping). When both grains use the same height, the two-level aggregate is one flat aggregate:
   the rollup collapses (checks 15). When they differ, say plain + along the axis and p = 2 across, no single height
   does it, so both numbers are needed (checks 16; the dial audit's rank 2). So s and p are not two dials and not one
   merged dial either: they are one definition with a slot at each grain, as a WHERE and a HAVING can share an
   expression and still hold different values.

5. **The undo slides the window.** Taking the first element back out of a dial-k aggregate is one composition with its
   undo (`differenceOnDial_aggregate_cons`): SQL's moving-aggregate step for window functions.

## Two dials: a number system, then one reading

Is (a + b + k·ab)/(1 − d·ab) a second operation? No. **Two dials are the operation on dial 1, in the number system the two dials pick, followed by one
reading.** The number system is the one where ε·ε = k·ε − d. Carry a number a as 1 + a·ε and multiply:

    (1 + a·ε)·(1 + b·ε) = (1 − d·ab) + (a ∘ₖ b)·ε

The ε part is the operation on dial k, unchanged, and d says how much falls back into the plain part. With 1 taken off each side the same line is the
operation on dial 1 of a·ε and b·ε. So d belongs to the numbers and not to the operation: the two dials pick the numbers, as on page
[0.4.4.1](../0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md).

![Two arrows are multiplied, and the product's line is followed to the upright line at 1, where the answer is read. Below, the three things that can stop: a product with no value, a number with no undo, and an undo that points at no number](two-dials.png)

Three different things can stop, and the library keeps them apart:

| Where | Condition | What stops | What goes on |
|---|---|---|---|
| a pole | 1 − d·ab = 0 | the product has no value, and grouping of values fails with it | multiplying |
| no undo | 1 + k·a + d·a² has no reciprocal | nothing brings the number back to 1 | multiplying |
| the wall of dial k | 1 + k·a = 0 | the undo points at no number | the undo itself, as a pair, when d ≠ 0 |

On d = 0 the last two are one place: the norm is 1 + k·a, so a number at the wall has no undo at all. The second dial is what pulls them apart.

- On (0, 1), composing 1, 1 and 2 as values gives 2 one way and −1/2 the other, since 1 ∘ 1 is at a pole and dividing by 0 gives 0 in Lean. The pairs
  give one answer, −4 + 2·ε. So facts are proved on pairs, and a fact about values says which poles it stays off.
- On (0, −1), the speed of light is 1, and its norm is 1 − 1 = 0. The value form still says that 1 and −1 cancel, by reading 0/0 as 0. Their pairs make
  (0, 0) and not 1: nothing undoes the speed of light.
- Where the undo of a is there and points at a number, that number is −a/(1 + k·a), the same as on dial k. The second dial plays no part.

**The same numbers on other pages.** Each page below keeps its own name and its own facts, and its product is this one with the dials filled in:

| Product | Page | Dials (k, d) | What it is there |
|---|---|---|---|
| `tmul p q` | 7.1.3 | (p, q) | x + y·θ with θ² = p·θ − q |
| `umul p q` | 0.4.4.5 | (p, −q) | x + y·u with u² = p·u + q |
| `mre` and `mu` | 0.4.2 | any | the two parts of the product, one at a time |
| `cmul κ` | 7.1.4 | (0, −κ) | x + y·e with e² = κ: a plane turned or boosted |
| `rmul K` | 7.2.4 | (0, K) | turns of the conic t² + K·x² = 1 |
| `wmul k` | 0.1.7 | (k, 0) | a value and its slope over a step k |
| `tsum d` | 7.3.2 | (d, 0) | two tangles side by side |
| `vsum d` | 7.3.2 | (d, 0), the two parts swapped | two tangles stacked |
| `vadd` | 7.5.4 | (0, −1), the two parts swapped | adding velocities as top and bottom |

Three products keep a type of their own, because many facts are stated on them, and each has a proved bridge on page
[0.4.4.1](../0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md): the plane of a move (`pmul p q`, dials p and −q), complex numbers (dials 0 and 1)
and dual numbers (dials 0 and 0).

**Each value with no undo splits a composition into a product.** Sometimes a plain number r does what ε does, r·r = k·r − d. Putting r in the place of ε
keeps products exactly then (`evaluateAt`, `evaluation_keeps_products_exactly_when_number_squares_as_unit_does`). On dials k = −(u + v) and d = u·v both
−u and −v do it, and for u a product of values reads

    (1 − d·ab) − u·(a ∘ₖ b) = (1 − u·a)·(1 − u·b)

The norm of a is (1 − u·a)·(1 − v·a), so 1/u and 1/v are the values with no undo (several pages call these walls too). How far a value is from one of
them multiplies when values compose. With u = 1 and v = 0 this is the rule that chances of surviving multiply. With u = 1 and v = −1
it says how far below the speed of light two speeds leave you. The landscape's two factors (0.4.1), the curve family's (7.2.4), nerve inputs (8.2.7)
and closing two tangles (7.3.2) all rest on it.

**Letters.** The second dial d goes under the line as 1 − d·ab. Pages that write the unit as u·u = p·u + q have q = −d.

## Each operation beside its picture

![Compose, undo, aggregate and decompose as turns of a point in the plane](geometry.png)

*Rebuild: `python3 figures.py` (also writes the 256-colour geometry.png, and core.png, panel 1 drawn large).*

**The same operations in generalized polar coordinates** (the pair that opens the [repo README](../../../README.md)). Write each
number as a size times a pure turn at every dial (generalized polar coordinates: the dial sets the size, so the size-one values
form a circle or sphere, a hyperbola or a pair of lines; ordinary polar coordinates are the complex plane's, and
[page 2.3.1](../../2__shapes/2_3_1__polar-coordinates/README.md) has one size and one turn for each of many axes). Sizes and turns reach every number but 0 in
the complex plane, and in the split and dual planes the part that holds 1: the quarter between the two light lines, and
the half on 1's side of the line where the size is 0; on the own rule, the side of the wall that holds 0. Then read both parts on log rulers, the turn's amount and the log of the size; the logarithm is this second step, not
the coordinates. On those rulers compose adds the arrows (turns' amounts add, logs of sizes add), the undo is the arrow back, the aggregate is a walk and decompose leaves a
step out. The number system is a slice, and it only decides how a turn is read back as a value: tan (complex), tanh
(split), the turn itself (dual), (e^(k·turn) − 1)/k on the own rule. The second figure draws the same compose in each
slice's own plane, and the last panel in quaternion space, where the cross term makes order matter; the complex panel is the picture above. Sizes in the first figure are the complex slice's.

![Generalized polar coordinates read on log rulers: compose, undo, aggregate and decompose as adding arrows of turn amount and log size, with each slice's read-back curve](generalized-polar.png)

![The same compose in the complex, split, dual and own-rule planes, and in quaternion space](slices.png)

Every operation here has an equation and a shape, and they say the same thing. A pair (re, im) is a point in the
plane; an element x is the point (1, x) on the line re = 1; the value of any pair is the slope im/re of its ray. The
figure is drawn on (k, d) = (0, 1), where multiplying points turns them (angles add) and stretches them (lengths
multiply). On other dials the circles become the curves re² + k·re·im + d·im² = constant, and the turn is a skewed one
along them.

| Operation | Equation | What it does to the shape |
|---|---|---|
| Compose (panel 1) | a ∘ b = (a + b + k·ab)/(1 − d·ab); on d = 0, a + b + k·ab | multiply the points (1, a) and (1, b): the turns add; the answer is the slope of the new ray |
| Undo (panel 2) | undo of a = −a/(1 + k·a) | the point whose turn cancels a's, so the product lands on the flat axis, slope 0; on k = 0 it is a's mirror across that axis. On dial k alone the same undo is the mirror line of [page 0.1.8](../0_1_8__undo/README.md) |
| Aggregate (panel 3) | fold ∘ over x₁ … xₙ, carried as ∏(1 + xᵢ·ε) | a walk from (1, 0), one turn per element; the slope is read once, at the end, so a ray that passes straight up on the way does no harm |
| Decompose (panel 4) | fill the cut branch with 0 | the same walk with that one turn left out (0 is the point (1, 0), which does not turn) |
| Norm (panel 2's circle) | N(xy) = N(x)·N(y), with N = re² + k·re·im + d·im² | lengths multiply: the curve a point sits on times the curve of the next gives the curve of the product |

On dial k alone the two pictures already on main still stand: the grid of picks in
[axiom 1](../../../docs/AXIOMS.md) (1 + k·(a ∘ b) is the area of the (1 + k·a) by (1 + k·b) box) and composing lines
y = (1 + k·a)x + a on [page 0.7](../0_7__slope-intercept/README.md).

**Still without a picture beside the equation** (best first, the likeliest to draw well at the top):

1. The window slide (`differenceOnDial_aggregate_cons`): the walk with its first turn undone. Easy from panel 3.
2. The list level on a number system where order matters (quaternions): turns in three dimensions that don't commute.
3. The height lift for s and p (x ↦ x^(2ˢ) of +): one curve used along an axis and across the axes.
4. The tree level where grouping fails (octonions): no plane picture yet; the shape is the tree itself.
5. Every proof step: the moves' and fields' doc comments have a plain-words and a formal part, but not yet a part
   saying what the step does to the shape.

## Taking a composed value apart: the record keeps as much structure as the dials make matter

![Bag, list, tree: what each record lets you take out](record-ladder.png)

This is the problem the theory's earliest form ran into. That form kept a structural log, not a perfect one: the
structure stays with the value, but then there are very limited ways to decompose it. And at certain dial values,
order and grouping are choices.

- **The value alone does not split.** On dial 4, 110 = 2 ∘ 12 = 5 ∘ 5 = 0 ∘ 110 (checks 17). The undo (page 0.1.8)
  takes out a part you already know; it can't say what the parts were.
- **So keep a record, and keep only the structure that matters.** Which structure matters is set by the dials:

  | The operation on these numbers | Record | What comes out cleanly |
  |---|---|---|
  | commutes and groups (fractions, complex pairs; every k and d) | a **bag** of parts (a list up to reordering) | any handful of parts; the rest is fixed by the bag, on every dial and on whole numbers, with no undo (`aggregate_of_perm_append`, `aggregate_rest_eq_of_perm_append`; checks 18) |
  | groups but doesn't commute (quaternions; q ≠ 1) | a **list** of parts | the first part on the left and the last on the right, one undo each (check 26); a middle part by refolding what is left, or by [one entry added behind](#an-event-in-the-middle-of-a-log) when you know what came after it (checks 27, 29) |
  | doesn't group (octonions) | a **tree**: the structural log | only whole branches (checks 25, 28) |

  So the structural log was not the wrong record. It is the right one exactly where grouping fails, and there the
  narrow decomposition is forced by the numbers, not by the record. Where the operation commutes and groups, the
  tree carries order and brackets the value doesn't depend on, and those are what limited the earliest form: the bag is the
  lighter record.
- **The undo is a shortcut, not the method.** With the record, what is left is always the fold of what is left.
  The undo only saves that refold when you keep aggregates alone, and it needs the part removed to be off the wall
  (`aggregate_rest_eq_differenceOnDial`). At the wall the aggregate forgets the rest entirely, yet the bag still has it
  (checks 20, 21).
- **This is the aggregate's grain.** The aggregate reads exactly its record: a bag on every (k, d) law
  (`aggregateState_perm`, `aggregateState_of_perm_append`), a list once the order matters (SQL's ordered-set
  aggregates, WITHIN GROUP (ORDER BY ...)), a tree once grouping matters. In algebra these are the free commutative
  monoid, the free monoid and the free magma on the parts, and the aggregate is the fold out of each.
- **Proved for any operation, checked on numbers:** the next section proves each row for any operation with the
  matching laws; that quaternions and octonions fall on the list and tree rows is checked on exact fractions only.

### An event in the middle of a log

![A log of three parts: before, event, after. One entry is added at the end, made of after undone, event undone and after. The middle cancels, and before and after are left. Below, where order doesn't matter, the entry is the event undone](event-in-the-middle.png)

Say a log holds *before*, then an event, then *after*, and only its aggregate and the later entries are at hand. The event can still be taken out,
by adding one entry at the end: walk back past the event, and then walk on again without it. The log keeps its history. An entry is
added, and none is erased.

| | What you need to know | The entry to add |
|---|---|---|
| **order matters** | the event, and what came after it | after⁻ ∘ event⁻ ∘ after |
| **order doesn't matter** | the event | event⁻, since after⁻ and after cancel (check 30) |

What came before is not needed in either case. The one thing to have is an undo for the event, and where order matters for what came after it too: behind a
wall the aggregate no longer knows, and refolding the record is the way.

This is one fact, `InvertibleUnder.tail_replaced_by_one_link_behind` on page 0.1: (before ∘ tail) ∘ (tail⁻ ∘ other) = before ∘ other, for any
operation that groups. Its second input says how the log should have gone on, so the same fact also puts another event in the place of the
first (other = another ∘ after) and puts in an event that arrived late (tail = after, other = event ∘ after).

## One compose and one decompose; the levels fall out

The idea: a version of the operations at each level, for both composition and decomposition, with the grid falling
out of it, simplified for the level being worked at.

So nothing is defined per level. Both operations are defined once, on the record that keeps everything, the tree:

- **Compose** (`CompositionTree.eval`): run ∘ at every fork, leaves up.
- **Decompose** (`CompositionHole.rest`): cut a branch out and put the identity (0) in its place.

The grid is then a set of theorems, one for each law the dials make true:

| Level | When | Compose becomes | Decompose becomes | Lean |
|---|---|---|---|---|
| tree | always | evaluate the tree | the branch and the tree with 0 in its place; nothing simpler | the definitions |
| list | ∘ groups | fold the parts in order; brackets drop out | before ∘ branch ∘ after: an end comes off with one undo on its side, a middle part is fixed by its neighbours and comes off with one entry behind | `eval_eq_foldr_leaves`, `eval_fill_of_assoc`, `InvertibleUnder.tail_replaced_by_one_link_behind` |
| bag | ∘ also ignores order | the same for any reordering of the parts | value = rest ∘ branch, for any branch anywhere | `eval_eq_of_perm_leaves`, `eval_fill_of_comm` |

On the operation a ∘ₖ b itself, on every dial, the bag level holds: composing any record is the aggregate of its parts
(`eval_circK_eq_aggregate`), and any branch comes out with the rest composed back on (`eval_circK_fill`). These are proved
for any operation with an identity, so the same lines serve the two-dial pairs and, once the operation is written over
numbers that don't commute, the list level. The undo stays a separate thing: it works on aggregates, not records.

The pair is the smallest record (two leaves), so the pair grain is not a separate row: ∘ is compose on it, and the
difference a ⊖ b (0.1.8) is the aggregates-only shortcut for decompose.

## How we got here (the journey, misses kept)

- **First look: is there a fold already?** Yes, and in too many places. `(chain k l).aggregate` (with its lift
  `slope_of_circK_aggregate_equal_product_of_slopes`, order-freedom `aggregate_perm`, split `aggregate_append` and the slice-by-slice aggregate
  `yield_aggregate_equal_by_levelwise_composition`) is the dial-k aggregate. The same fold is also written as
  `foldCirc` (the k = 1 case, in Base), `foldW` (three topic files), `wfold` and `fold` (two more). So this page does
  not define the dial-k aggregate again. Since Dec 23, 2026 the chain is defined once, in Base (`CircleOp.chain`), and every
  copy has a one-line bridge to its aggregate. Since Dec 24, 2026 the two-dial state and the record of a walk are
  aggregates of chains by definition too, so the word has one meaning on this page and there ([9.2.5.9](../../9__reviews/9_2_5__proof-moves/9_2_5_9__core/README.md)).
- **Miss: "s counts the steps".** One reading said s is the number of times an element is repeated, which would put
  it in the aggregate. The dial audit ([1.1.3](../../1__dials/1_1_3__dial-audit/README.md)) shows the rung-s law has
  a cubic generator, so s changes the pair law itself: s is per law. The repetition count is a different thing, one
  per element (`wpow`), a column like t.
- **Miss: "p lives across axes".** The ℓp norm combines coordinates, which looked like an aggregate setting. It is
  the pair law a ⊕ₚ b with lift xᵖ, so p is per law; the axes are the GROUP BY key. (The WHERE and HAVING picture, point 4 above, sharpens this.) Its aggregate carries Σxᵖ and
  takes one p-th root at the end, and that root can leave the fractions: ℓ₂ of 1 and 1 is √2 (checks 12, 13). That is
  the one place on this page where reals would come in.
- **Miss: the group's D leaves the fractions too.** r is per piece and D, the zoom with Σ rᵢᴰ = 1, is per group.
  Pieces 1/2 and 1/4 give D = log₂ of the golden ratio (checks 10, 11): a result, and not a fraction.
- **Miss: the structural log.** The theory's earliest record kept the tree of how a value was built, and it let
  values be taken apart only along that tree. Checked here: that limit is real, and it is right where the operation
  doesn't group (octonions). Where it groups and commutes, the bag frees it.
- **Cleanup taken on the way.** `aggregate_perm`, `aggregate_append`, the lift (now `slope_of_circK_aggregate_equal_product_of_slopes`) and `zero_compose` used `grind` and so
  reached choice; they are now proved with `constructive_ring` and the base laws, and come off the choice list.
- **The two-dial step.** Carrying (re, im) and dividing once turned the pairwise rule into a product, so every law
  of the dial-k aggregate (split anywhere, any order) holds on both dials, and the d = 0 slice is `(chain k l).aggregate` exactly.
  7425 orderings and groupings in the checks agree with the pairwise fold wherever the pairwise fold has a value.

## What the Lean file proves

On any commutative ring (fields only for the final division), choice-free:

- `QuadraticNumber k d`: the numbers re + im·ε of two dials, a commutative ring, in a [file of their own](../../../lean-library/FusedAlgebra/Foundations/Lean_0_1_9__QuadraticNumber.lean) that lower pages can read.
- `product_of_values_equal_composition_beside_remainder`, `aggregateState_pair`, `finalize_aggregateState_pair`: two elements give
  a ∘ₖ b over 1 − d·ab, and their composition on two dials (`composeOnTwoDials`) after the one division.
- `QuadraticNumber.invertible`, `norm_times_norm_of_inverse_equal_one`, `inverse_of_value_equal_inverse_on_first_dial`,
  `composition_on_two_dials_groups_off_poles`: where the undo is, and where values group.
- `evaluation_keeps_products_exactly_when_number_squares_as_unit_does`, `distance_of_composition_from_value_without_undo_equal_product_of_distances`: when a plain
  number may stand in for ε, and how a composition splits there.
- `aggregateState_append`, `aggregateState_perm`: the state splits anywhere and ignores order.
- `aggregateState_det_zero`: on d = 0 the state is (1, (chain k l).aggregate).
- `norm_of_product_equal_product_of_norms`, `norm_of_value_equal_generator`, `norm_of_aggregate_state_equal_product_of_generators`: norms multiply, an
  element's norm is the generator, the state's norm is the product of generators.
- `differenceOnDial_aggregate_cons`: the undo slides the window.
- `CompositionTree.eval`, `CompositionHole.rest`, `eval_eq_foldr_leaves`, `eval_eq_of_perm_leaves`,
  `eval_fill_of_assoc`, `eval_fill_of_comm`, `eval_circK_eq_aggregate`, `eval_circK_fill`: one compose and one decompose
  on the tree, and the list and bag levels as what they become when the operation groups and ignores order.
- `aggregate_of_perm_append`, `aggregate_rest_eq_of_perm_append`, `aggregate_rest_eq_differenceOnDial`,
  `aggregateState_of_perm_append`: the bag of parts is the record; any part comes out, the rest is fixed, and the undo
  reads it off the aggregate when the part removed has one.

## What it would change if adopted (nothing changed yet)

- **docs/AXIOMS.md**: axiom 1 has only k. Putting d into the operation itself, as proposed above, is an axiom change and
  is pending review by the maintainer; it would need an entry in AXIOM-CHANGELOG.md. The
  aggregate and the undo need no new axiom: both are built from ∘.
- **README.md and the About box**: "built on one operation, a ∘ₖ b = a + b + k·ab" stays true either way. If d joins
  axiom 1, the formula shown would become the two-dial one; the wording "one operation" stays.
- **Duplicates, settled Dec 23, 2026**: `foldr_eq_of_perm` and `foldr_append_of_assoc` moved to Base, and `aggregate_perm`,
  `aggregateState_perm`, `foldCirc_perm` and the matching append facts are now their cases.
- **Duplicates, settled Dec 25, 2026**: topic pages no longer define their own copy of the operation run along a list; they
  read a chain's aggregate (page 9.2.5.9).
  The number-plane product of page 0.4.2 (`mre`, `mu`) is the product on two dials, one part at a time and on whole numbers.
- **Duplicates, settled Jan 2, 2027**: (a + b + k·ab)/(1 − d·ab) was written out on five pages, each under the name `lens`; they now read `composeOnTwoDials`.
  Nine products that left a dial open were written out too; they are now settings of `QuadraticNumber` (the table under [Two dials](#two-dials-a-number-system-then-one-reading)), and where
  they group, commute or keep the norm, the general fact says so.

## Assumptions

- The Lean statements assume a commutative ring, and a field only for `finalize`. No real numbers and no choice:
  `#print axioms` shows `propext` only.
- The grain of s, p, r, q and D is read from the dial audit (1.1.3) and the affine-names page (0.1.4); the
  checks here are numeric evidence for those placements, not proofs.
- The SQL words (distributive, algebraic, state, combine, final function) are a reading of the algebra, not a
  theorem about databases.

## Known vs new

- Known: free commutative monoids, free monoids and free magmas and their folds (bags, lists, trees); the quadratic algebra R[ε]/(ε² − k·ε + d) (Mathlib's `QuadraticAlgebra`), whose trace and norm of ε are the trace dial k and the determinant dial d and whose discriminant is k² − 4d; the sorting of those planes into complex, dual and split by the discriminant's sign, the Cayley–Klein classification of planes (Yaglom, *A Simple Non-Euclidean Geometry*; Harkin and Harkin 2004, generalized complex numbers); the Rodrigues (Gibbs) vector rule (u + v + u × v)/(1 − u·v) for composing rotations, which is the quaternion slice; the rational (Möbius) formal
  group law, homogeneous coordinates and the perspective divide, the multiplicative norm form (the
  Brahmagupta–Fibonacci identity in general form), the q-binomial count of inversions, and the classification of
  aggregate functions into distributive, algebraic and holistic (Gray et al., "Data cube", 1997), with PostgreSQL's
  state, combine, final and inverse functions for user aggregates.
- Known: the numbers of two dials, their norm and conjugate, and where an inverse exists (any algebra textbook; Mathlib's `QuadraticAlgebra`). Ours is
  one definition for the library's copies.
- Reframing: one aggregate of the operation on both dials, with the division moved to the end, and a grain table
  that places every dial as a setting, a column, a swap or a result.
- Known: taking an event out of the middle with one entry behind. The entry y⁻¹a⁻¹y is a conjugate of the event's inverse (group theory);
  databases and accounting call such an entry compensating, and version control carries a revert past later changes the same way.
- New: nothing claimed as new mathematics.
