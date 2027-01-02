# The core: three moves on a chain, resting on what you can build

**Tree [9.2.5.9-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · Lean: `Lean_9_2_5_9__ChainMoves.lean`

> **Names:** some words on this page (chain, carry, collapse, regroup) also mean something else in standard math, physics or
> computing. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

The small center of Root Composition Language: a list of the expressions you can build, and the few moves that say what
is true of them. The rule is that **the proof language rests on the expression language**: a core move is a fact about
an expression you can build, and everything else is a recipe, a named theorem or a general tool. Status: working; built
and checked, with no `sorry`, no axiom of choice and no real numbers. The three chain moves are candidates, and their
names are the maintainer's to settle. Parent: [9.2.5 Proof moves](../README.md). Lean:
[`Lean_9_2_5_9__ChainMoves.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9__ChainMoves.lean), with
the chain itself in [`Lean_0_1__Base.lean`](../../../../lean-library/FusedAlgebra/Lean_0_1__Base.lean).

![Below, the expression language: composition, undo, affine map, pieces, limit, and a chain of links with its aggregate read off it. Above, resting on the chain: regroup, carry and collapse](figures/core.png)

## The expression language: what you can build

| Expression | In a formula | Lean | Its fields and parts |
|---|---|---|---|
| **composition** | a + b + (a crossed with b); on dial k the cross term is a·k·b, which for numbers is k·a·b | `composeWithCrossTerm cross a b`; on a dial `circK k a b` | the cross term, or the dial k |
| **chain** | x₁ ∘ₖ x₂ ∘ₖ … ∘ₖ xₙ, each link still there | `chain k l` | `operation`, `identity`, `links`, read as `aggregate` |
| **undo** | the b that cancels a from both sides: a ∘ b = 0 and b ∘ a = 0 | `InvertibleUnder operation start a`; on a dial `InvertibleOnDial k a` ([0.1.8](../../../0__trunk/0_1_8__undo/README.md)) | `inverse` |
| **affine map** | y = (1 + k·a)·x + a | `view_as_affine_map k a` | `Aff.slope`, `Aff.b` (the intercept) |
| **pieces** | a list cut by a yes-or-no test or a key, and glued back | `partition_into_level_sets`, `restrict_to_cover`, `glue_pieces` | `Piece.patch`, `Piece.localSection` |
| **limit** | two runs of fractions closing on one number | `Bracket` | `lo`, `hi`, `narrows` |
| **limit reached outward** | a run of numbers with a shrinking bound on what is left | `OutwardAreas` | `area`, `tail`, `settle` |
| **layer aggregates** | a ∘ₖ b with directions kept apart, along a chain of steps: one total for each order of directions | `LayerAggregates`, `layerAggregatesOfSteps` ([9.2.5.9.1](9_2_5_9_1__area/README.md)) | `entry`, read as `length`, `face`, `box` |
| **placed aggregates** | layer aggregates with the place their walk starts from | `PlacedAggregates` ([9.2.5.9.1.2](9_2_5_9_1__area/9_2_5_9_1_2__recomposition/README.md)) | `start`, `layerAggregates`, read as `stop`, `fromZero` |
| **compatible relation** | a pairing that composing keeps | `CompositionCompatibleRelation` | `rel`, `identity`, `composition` |
| **class function** | a reading that gives a ∘ b and b ∘ a the same value, so a loop can be read from any start | `ClassFunction` ([9.2.5.9.2](9_2_5_9_2__where-order-matters/README.md)) | `read`, `swap` |

**One operation, one open part.** Whatever is composed, the shape is the same: keep the first thing, keep the second, and add
the corner that they make together. The [base file](../../../../lean-library/FusedAlgebra/Lean_0_1__Base.lean) defines that once, with the corner left open:

```lean
def composeWithCrossTerm [Add A] (cross : A → A → A) (a b : A) : A := a + b + cross a b
```

To compose, nothing has to be true of the cross term. Each fact asks only for what it needs, and only of the elements at hand
(distributing is the one that is asked of them all):

| Fact | Asks that the cross term | Lean |
|---|---|---|
| brackets don't matter | distributes over addition, and groups for these three | `composeWithCrossTerm_assoc` |
| order doesn't matter | is the same both ways for these two | `composeWithCrossTerm_comm` |
| 0 changes nothing | gives 0 when one side is 0 | `composeWithCrossTerm_zero`, `zero_composeWithCrossTerm` |

The systems of the library are settings of it, and differ only in the corner:

| What is composed | The cross term | Page |
|---|---|---|
| numbers on a dial | a·k·b; k·(a·b) with the dial in front | [base file](../../../../lean-library/FusedAlgebra/Lean_0_1__Base.lean), [0.4.4](../../../0__trunk/0_4_4__operation-at-levels/README.md) |
| true and false | and | [6.6](../../../6__big-problems/6_6__p-vs-np/README.md) |
| matrices | A·K·B, with a matrix for the dial; k·(A·B) when it is a number | [7.1.2](../../../7__pure-math/7_1_2__linear-algebra/README.md) |
| complex numbers, quaternions, octonions and every later doubling | k times the level's own product | [0.4.4.2](../../../0__trunk/0_4_4__operation-at-levels/0_4_4_2__doubling/README.md) |
| numbers with a part that squares to 0, or is cut off after a few powers | the product, less what is cut off | [9.2.5.1](../9_2_5_1__borrowed-operations/README.md), [0.1.7](../../../0__trunk/0_1_7__jet-fields/README.md) |
| any multiplication table | the table | [0.4.4.3](../../../0__trunk/0_4_4__operation-at-levels/0_4_4_3__number-recipe/README.md) |
| layer aggregates | k times the cut sum | [9.2.5.9.1](9_2_5_9_1__area/README.md) |
| pieces of a chain | any that distributes, groups, and gives 0 when one side is 0 (`CrossTerm`) | [9.2.5.9.1.5](9_2_5_9_1__area/9_2_5_9_1_5__full-structure/README.md) |

Pages keep their own names for these, and each name stands for the one definition.

`circK` stays the everyday name on a dial. Its formula is also written out where it is defined, because proofs all over the
library open it in one step, and `circK_eq_composeWithCrossTerm` says the two are the same by definition.

Three kinds of formula are left as they are, on purpose:

- **A formula that another field wrote.** Two bound molecules, two drugs, two enzyme sites and two solitons each come with a
  formula from their own literature, 1 + a + b + ω·a·b or close to it. It stays in that form, and a theorem beside it says that it is the operation
  (`bind2_is_circK`, `ci_is_circK`, `Z2_dial`; on two dials `vel_eq_composeOnTwoDials`, `stokes_eq_composeOnTwoDials`, `hamS_eq_composeOnTwoDials`). Defining it as the operation would leave nothing to check.
- **Composing on two dials,** (a + b + k·a·b)/(1 − d·a·b). It has a second number underneath, so it isn't a cross term. It is the operation
  on dial 1 run on other numbers, `QuadraticNumber k d`, and read once as a value, `composeOnTwoDials` ([page
  0.1.9](../../../0__trunk/0_1_9__aggregate/README.md#two-dials-a-number-system-then-one-reading), which also lists the pages whose products are settings of it).
  `ChemRates.landNum` is the top half of that formula, kept beside its bottom half `landDen` so that second-order rates can be said
  without dividing. Alone, the top half is the operation (`Moves.Bridges.chemRates`), and it stays with the formula it is half of.
- **The operation worked out one multiply-and-add at a time.** `Numerical.hornerCirc` takes in each link b by
  acc ↦ acc·(1 + b) + b, which is Horner's step. Page [7.2.5](../../../7__pure-math/7_2_5__numerical-analysis/README.md) is about that form, because it is how a
  computer works a chain out, and `Numerical.hornerCirc_eq` proves that it gives acc ◯ the chain's aggregate. Written as a
  setting, the one multiply and one add would be out of sight.

**One undo.** To undo a thing is to compose it with something that brings back the start. That asks nothing of the operation, so it too is
defined once, `InvertibleUnder`, and numbers, matrices, layer aggregates, straight maps and whole chains are settings of it. It works from both
sides, which is what makes it the only one. A chain is undone link by link, the last one first. A link in the middle of a chain is
taken out, or swapped for another, by one more link behind it ([page 0.1.9](../../../0__trunk/0_1_9__aggregate/README.md#an-event-in-the-middle-of-a-log)). [Page
0.1.8](../../../0__trunk/0_1_8__undo/README.md) has the picture, the settings and what is close to an undo but stays apart.

**A chain is not its aggregate.** Three words, one meaning each:

- A **chain** is links composed in order, x₁ ∘ₖ x₂ ∘ₖ … ∘ₖ xₙ, with each link still there.
- The **aggregate** is the one number you get by composing them all.
- A **sum** is the aggregate on dial 0.

On dial 4 the chain 2, 12 and the chain 5, 5 have the same aggregate, 110, and they are different chains: the aggregate has
forgotten the links. So a chain is an object with fields, and the aggregate is read off it the way a slope is read off an
affine map:

```lean
structure Chain (A : Type) where
  operation : A → A → A
  identity : A
  links : List A

def Chain.aggregate {A : Type} (c : Chain A) : A := c.links.foldr c.operation c.identity

abbrev chain (k : R) (l : List R) : Chain R := ⟨circK k, 0, l⟩
```

The operation is a field too, so the same two words cover every place the language composes a list: numbers on a dial,
affine maps, the pairs that carry two dials ([0.1.9](../../../0__trunk/0_1_9__aggregate/README.md)) and layer aggregates
([9.2.5.9.1](9_2_5_9_1__area/README.md)).

A sum, a running product, a power and the chance of any of several events are all aggregates, on different dials. The older
names stay where proofs use them, and each has a one-line bridge:

| Older name | Is the aggregate | Bridge |
|---|---|---|
| `sumL`, `rsum` (plain sums) | on dial 0 | `aggregate_zero_eq_sumL`, `aggregate_zero_range_eq_rsum` |
| `foldCirc` | on dial 1 | `aggregate_one_eq_foldCirc` |
| `wpow k a n` (a power) | of n copies of a | `aggregate_replicate_eq_wpow` |
| `greg`, `isum`, `mass`, `gen` and other totals a page defines for itself | on dial 0, or the dial the page uses | `<name>_eq_aggregate`, right below the definition |

The operation run along a list on dial k from 0 has no second definition: topic pages from game theory (7.5.3) to finance (8.4.1) read
`(chain k l).aggregate` directly.

A page ties its own total to the aggregate in one line, with one of two general facts beside the moves in
`Lean_9_2_5_9__ChainMoves.lean`:

- **A running total** starts at the unit (0 on a dial) and composes one more link at the end. It is **collapse**, with the running value as the
  places and the links as the steps: `running_fold_eq_aggregate` for any operation, `running_sum_eq_aggregate` on dial 0, and
  `running_product_eq_prodL` for multiplying.
- **A total along a list** composes the front link onto the rest: `list_fold_eq_aggregate`, and `list_sum_eq_aggregate` on
  dial 0.

The bridge sits below the definition, so the page's own proofs can read facts about aggregates through it.

**Base facts are cited, not proved again.** The operation's first facts sit in the base file (`Lean_0_1__Base.lean`, page 0.1)
or in a move, and a page that needs one under its own name cites it:

| Fact | The one proof | What pages call it |
|---|---|---|
| Slopes multiply | `slope_of_circK_equal_product_of_slopes`, `slope_of_circ_equal_product_of_slopes` | survival, transmission, redshift, squeeze |
| Slopes multiply, written with minus signs | `one_sub_mul_circK_neg`, `one_sub_circK_neg_one`, `circK_either` | either of two chances, complements, error rates |
| x − 1 and y − 1 compose to x·y − 1 | `circ_sub_one` | the excess of a binding constant, a partition function, odds |
| 1 − x and 1 − y compose to 1 − x·y on dial −1 | `circK_neg_one_one_sub` | De Morgan, efficiencies in series |
| An element read off its slope | `eq_circ_of_one_add_eq_mul` | "the factors multiply, so the parts compose" |
| Grouping, order, zero | `circK_assoc`, `circK_comm`, `circK_zero`, each a setting of the fact for any cross term | order does not matter |
| The wall swallows | the move yield composition with absorbing element equal absorbing element | certain events, a total loss |
| A change of units moves the dial | `circK_rescale` (the move view as scaled does it in every direction at once) | rescaling, zoom |
| Coming back | `InvertibleOnDial` and its facts (page 0.1.8), `circ_eq_zero_iff_eq_circInv` | rewind, recovery, reading an old entry back |
| Three or more links written out | the move yield aggregate equal weighted sum of elementary symmetric polynomials | layers of a cube, inclusion–exclusion |

The base file states these for any semiring, order kept, with the dial written between the two elements: a + b + a·k·b, which for
numbers is a + b + k·a·b. Only what swaps two elements asks for numbers that commute. [Page 9.2.5.9.2](9_2_5_9_2__where-order-matters/README.md)
says why the dial stands there, and what becomes of a loop when order matters.

**The step that missed.** The first version put the operation and its identity in the chain's type and kept only the links
as a field. It read well and failed in use: on dial 0, a proof that rewrites 0 to something else also rewrote the type of
the chain, and Lean refused it. With the operation and the identity as fields, the same proofs go through.

## The proof language: what is true of a chain

| Working name | Move | Says | SQL picture |
|---|---|---|---|
| **regroup** | yield aggregate equal by regrouped composition | cut, reorder or nest the chain any way you like: the aggregate is the same | `GROUP BY`, then aggregate the group results |
| **carry** | yield aggregate relation by stepwise relation | true of every link and kept by one composition: true of the aggregate | push a function or a test through an aggregate |
| **collapse** | yield end equal start composed with aggregate of steps | steps from place to place compose to one step, from the first place to the last | `SUM(x − LAG(x))` is last minus first |

All three hold on every dial. Carry is the walk along the list. It uses no property of the operation at all, not even
that brackets don't matter, so it is stated for any two operations, and a chain on a dial is one setting. Regroup is stated
for any operation that groups, ignores order and has a unit; a chain on a dial is one setting and a product along a list is
another. It is a flow of two steps: reorder, then cut and nest (`aggregate_of_blocks_run_together_equal_aggregate_of_aggregates`, a setting of carry). Only the
first asks that order can be ignored, and only of the links it moves.

Collapse is stated for any operation that groups and has a unit. Each step is composed on the right of the place it leaves, so
order is kept, and it also reads the layer aggregates of a walk, where order matters
(`Curve.sum_over_pieces_of_cut_eq_layerAggregates`, page 9.2.5.9.1.5). It needs no undo, because the steps are given and not
worked out by taking places apart. Its **closed-loop reading** (`yield_aggregate_equal_by_closed_loop_of_corrections`) says
that a correction which ends where it began changes nothing round a loop. There each correction has to pass its link, so order
must not matter.

Collapse and its closed-loop reading both rest on one more general candidate, the ladder ([page 9.2.5.9.2](9_2_5_9_2__where-order-matters/README.md)):
two chains side by side, with a value at each place that carries the one over to the other. Collapse is the ladder with nothing on one
rail.

The other core moves are about the expressions beside the chain: one composition and its affine map, a limit, and pieces.
[Page 9.2.5](../README.md#every-move-its-use-count-and-an-example-generated) lists them, and sorts every move into four lists:

1. **The core language:** a fact about an expression you can build.
2. **Recipes:** a core move with its settings filled in, kept under its own name because proofs call it.
3. **Named theorems and views:** substitution, by parts, the log of a product. People look these up by name.
4. **General tools:** steps any proof may need that are not about an expression, such as the pigeonhole step (yield
   collision witness pair) and descent.

The sorting lives in [docs/move-labels.tsv](../../../../docs/move-labels.tsv), and `tools/move_counts.py` checks it.

## One proof, before and after

*Yield aggregate bound by stepwise bound* says that if every step is at most its limit, the steps compose to at most what
the limits compose to. Before, it walked the list itself, and called a second fact (`aggregate_slope_nonneg`, since removed) that walked the list again:

```lean
theorem yield_aggregate_bound_by_stepwise_bound (k : R) : ∀ l : List (R × R), … → …
  | [], _ => by
    rw [show chain k (([] : List (R × R)).map Prod.snd) - chain k (([] : List (R × R)).map Prod.fst) = 0 by
      show (0 : R) - 0 = 0; constructive_ring]
    exact P.zero
  | p :: l, h => by
    have ⟨hp, hp1, _⟩ := h p (List.mem_cons_self ..)
    have hl := fun q (hq : q ∈ l) => h q (List.mem_cons_of_mem p hq)
    have ih := yield_aggregate_bound_by_stepwise_bound k l hl
    have hc := aggregate_slope_nonneg P k (l.map Prod.snd) (fun y hy => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy; exact (hl q hq).2.2)
    exact yield_composition_monotone_in_both_inputs P hp1 hc hp ih
```

After, the relation is named once, with the reason one composition keeps it, and the proof is one call of carry:

```lean
def boundWithNonnegativeSlope (k : R) : CompositionCompatibleRelation (circK k) 0 (circK k) 0 where
  rel a a' := P.nonneg (a' - a) ∧ P.nonneg (1 + k * a) ∧ P.nonneg (1 + k * a')
  identity := …      -- 0 is at most 0, and its slope is 1
  composition h h' := …      -- yield composition monotone in both inputs, and slopes multiply

theorem yield_aggregate_bound_by_stepwise_bound … :=
  (yield_aggregate_relation_by_stepwise_relation (boundWithNonnegativeSlope P k) Prod.fst Prod.snd l h).1
```

The first listing is the proof as it stood, when `chain` still named the number; the statement now says `aggregate`. What it
proves, its name and every proof that calls it are unchanged. The two winding-number proofs (pages
[9.2.5.1](../9_2_5_1__borrowed-operations/README.md) and [9.2.5.2](../9_2_5_2__showcase/README.md)) shortened the same way:
each redid the closed-loop argument by hand, and now each calls it.

## One sum, read many ways

A page often proves the same thing about several sums, each by its own walk along the list. On the statistics page
([7.2.8](../../../7__pure-math/7_2_8__statistics/README.md)) the total weight, the four moments, the generating function and the chances of an even or an odd count each
had a walk for "run two lists together", for "move every value" and for "add an independent variable". They are one weighted sum,
the expectation `Ex` of a function, read at 1, x, x², x³, x⁴ and tˣ. So each fact is proved once for `Ex`, and the readings are
one-line bridges (`mass_eq_Ex`, `m1_eq_Ex` to `m4_eq_Ex`, `gen_eq_Ex`).

The facts about `Ex` rest in turn on four settings of regroup and carry, kept next to the moves because any sum over a list of
points asks for them:

| Setting | Says | What it does to the picture |
|---|---|---|
| `aggregate_map_congr` | the same value at every point, the same aggregate | the bars are the same height |
| `aggregate_zero_append` | cut a list in two and the sums add | one row of bars, read in two parts |
| `aggregate_zero_map_add` | two sums over the same points add point by point | stack one set of bars on the other |
| `aggregate_map_rescale` | a common factor goes through the chain and moves the dial | every bar stretched by the same factor |

The last is one fact on every dial. On dial 0 it takes a common factor out of a sum. With factor −1, from dial −1 to dial 1, it
says that the chance of at least one of several events is the operation on the negated chances.

## Walks that pages used to do themselves

Pages in every branch walked along a list, a sum or a power by hand. Most of those walks are now a citation of one of the
facts below, which sit next to the moves (`Lean_9_2_5_9__ChainMoves.lean`), in the base file (page 0.1) or with the sums over 0, …, m − 1
(page 0.3.1). They are helpers, each a setting of regroup, carry or collapse, and not new moves.

**Two facts do most of the work for running totals.** Both are collapse.

| Fact | Says | Pages that read it |
|---|---|---|
| `slope_after_repeated_step` | the same step n times multiplies the slope by a power, on any dial | compound growth; the lift of n equal links; 2ⁿ − 1 as n ones on dial 1 |
| `running_sum_telescopes` | a sum whose steps are the rises of something is its end minus its start, with no subtraction needed | the geometric total and its alternating and even forms; odd numbers adding to squares; square pyramids; annuities |

**The rest are the readings a list, a sum, a product or a power needs once.**

| About | Facts | Move |
|---|---|---|
| any operation | `list_fold_eq_aggregate_of_any_operation`, `map_aggregate_of_any_operation`, `aggregate_property_of_any_operation` | carry |
| slopes of a chain | `slope_of_circK_aggregate_equal_product_of_slopes` | carry, with x ↦ 1 + k·x |
| sums of a list | `map_sumL`, `sumL_map_add`, `sumL_map_mul`, `sumL_map_zero`, `sumL_map_one`, `sumL_swap` | regroup and carry, dial 0 |
| products of a list | `map_prodL`, `prodL_append`, `prodL_map_mul`, `prodL_replicate`, `prodL_property`, `prodL_eq_zero_of_mem`, `mem_of_prodL_eq_zero` | carry and regroup, for multiplying |
| powers on a dial | `wpow_add_copies`, `wpow_mul_copies`, `wpow_of_composition`, `wpow_of_zero`, `wpow_on_dial_zero` | regroup, equal links |
| sums over 0, …, m − 1 | `eq_rsum`, `map_rsum`, `rsum_property`, `rsum_cut`, `rsum_of_constant` | collapse, carry, regroup |

`eq_rsum` is the most used of these: whatever starts at 0 and grows by g n at step n is the sum of g. A closed form for a sum
then needs its start and one step checked, and nothing else.

**What still walks by itself.** Some proofs go step by step for reasons of their own: the step changes with the count, as in a
factorial or a binomial coefficient; two lists or two quantities move together; the numbers need not commute, or are equal
only up to a bracket; or the proof is a one-off estimate. A chain would not make these shorter or clearer.

## Keeping the operation closed in a longer proof

A proof may open a ∘ₖ b into a + b + k·a·b when plus and times is what the fact is about. In the middle of a longer proof it
usually isn't needed: one of these says the step.

| The step | Say it with | Example |
|---|---|---|
| the slope of a composition | `slope_of_circK_equal_product_of_slopes`; on dial −1, `one_sub_circK_neg_one` | two engines in a row lose at least what each loses (page 5.2.1) |
| recognizing a composition from its slope | `eq_circK_of_slope_eq_mul`, or `eq_circ_of_one_add_eq_mul` on dial 1 | logarithms turn products into compositions (page 7.5.5); three weights and their duals (page 7.2.7) |
| two values with the same slope | `eq_of_slope_eq`, on any dial that can be divided by | composing distributes over the shifted sum (page 0.4.3) |
| a on the outside, b moving | the line of a at b, `Moves.compose_apply` | a stretch about the wall (page 1.2.5) |
| four links pairing up | `circK_circK_circK_comm` | the operation with mirrored negatives (page 0.1.8.1) |
| dividing by the slope | `circK_div_slope`, and `circK_neg_one_div_one_sub` for odds | chances of independent events (pages 1.4.2, 7.2.7 and 8.2.3) |
| the average of a composition | `StatFused.Ex_circK` | union, exclusive or and covariance (pages 7.2.7 and 7.2.8) |

The slope does most of the work. Reading a number off its slope needs a dial that can be divided by, so it fails on dial 0, where
every slope is 1.

## Estimates: keeping a bound along the way

An estimate that walks along a sum is one picture: the running value walks inside a band, and the band opens at each step by at
least as much as the value moves. If it starts inside, it ends inside. That is the candidate move yield aggregate bound by
stepwise bound, so a proof only has to check the start and one step.

| The estimate | Say it with | Example |
|---|---|---|
| no step climbs more than the bound does | `le_of_start_le_of_steps_le` (dial 0) | block sums of a falling sequence (page 0.1.6) |
| every step's error, up or down, is within the bound's step | `within_of_start_within_of_steps_within` (dial 0, both sides) | how far a series moves when its input moves (pages 9.2.5.4.10 and 9.2.5.4.16) |
| every factor is at most the bound's factor | `le_of_start_le_of_factors_le` (dial 1) | zᵏ/k! is at most zᵏ (page 9.2.5.4.32) |
| rising at every step | `le_of_le_of_steps_rise` | partial sums of positive terms (page 9.2.5.4.1) |

All four sit beside the sums on page 0.3.1, for fractions. The same readings on bracket numbers, where two sides are equal only
up to a bracket, are future work.

## Area and volume

[Page 9.2.5.9.1](9_2_5_9_1__area/README.md) builds area from the operation: the cross term of two composed steps is a
rectangle, and a chain of n steps makes the n-dimensional box. Its layer aggregates keep length, area and volume side by
side, with three candidate moves on it: grow, fill and turn. [Page
9.2.5.9.1.1](9_2_5_9_1__area/9_2_5_9_1_1__curved-edges/README.md) takes it to curves: one bound for all the corners, one
set of layer aggregates for the whole curve, and joining curves composes their layer aggregates. [Page
9.2.5.9.1.2](9_2_5_9_1__area/9_2_5_9_1_2__recomposition/README.md) reads integrals on it: the steps recompose from a start, and
whatever the layer aggregates left out is what an integral leaves open. [Page
9.2.5.9.1.3](9_2_5_9_1__area/9_2_5_9_1_3__jumps/README.md) lets a curve jump: the crossing is one more link. [Page
9.2.5.9.1.4](9_2_5_9_1__area/9_2_5_9_1_4__signature/README.md) multiplies any two entries, and says what layer aggregates lose. [Page
9.2.5.9.1.5](9_2_5_9_1__area/9_2_5_9_1_5__full-structure/README.md) keeps every piece a chain builds, so that the aggregate and the
layer aggregates are both sums over the same pieces. [Page
9.2.5.9.1.6](9_2_5_9_1__area/9_2_5_9_1_6__undone-steps/README.md) lets steps be undone, and finds the one further thing layer aggregates
then loses. [Page 9.2.5.9.1.7](9_2_5_9_1__area/9_2_5_9_1_7__steady-curves/README.md) asks the same for curves, and
[page 9.2.5.9.1.8](9_2_5_9_1__area/9_2_5_9_1_8__log-functions/README.md) uses the cancelling part of it to shorten a log and keep every total.

## What didn't fit, or didn't get better

- **Plain sums keep their own word in long proofs.** Moving the many `rsum` lines onto the aggregate would add a rewrite to each
  and make them longer. The facts under `rsum` (adding, scaling, telescoping) read the core instead.
- **Area monotone in curve** is carry in idea, but its proof reads worse once the sum is rewritten as an aggregate first, so its
  steps stay as they were.
- **The weighted average and the alternating sum** run along their own kinds of list (pairs of weights and values; signs
  that flip), and **the affine map of a power** is a two-line induction already. Each could become a chain with a relation of
  its own; none would be shorter today.
- **Most of an area proof is estimates**, not chain steps. The core gives such a proof its skeleton and shortens little else.

**The recipes read their core move**, checked on the compiled proofs by a warning in the library check
(`#check_recipes`), with two exceptions: the affine map of a power, above, and the probabilistic sum, which is a setting handed
to carry (the property "stays in [0, 1]") rather than a call of it. The check says that the core move is used somewhere under the
recipe, not that nothing else is: several area recipes, the corner bound and *yield area equal by antiderivative* among them,
reach two or all three chain moves and add an estimate.

## Assumptions

- Composing with a cross term asks for a set with an addition, and nothing of the cross term. Its three facts ask for a
  commutative addition with a 0, and for what the table above says.
- `CompositionCompatibleRelation` asks for two operations with starting values and nothing more. Carry uses only the definition of
  the aggregate.
- Regroup asks for one operation that groups, ignores order and has a unit, given as core Lean's `Std.Associative`,
  `Std.Commutative` and `Std.LawfulLeftIdentity`. Every dial and every commutative product has all three.
- Collapse asks for one operation that groups and has a unit (`Std.Associative` and `Std.LawfulIdentity`). It does not ask that order can be ignored.
- The closed-loop reading asks for everything regroup asks for, and that composing with the first place can be cancelled.
- Nothing on this page is checked only numerically.

## Known vs new

- **Known:** composing with any cross term. It is ring theory's circle operation (Perlis 1942, Jacobson 1945, as [claim C126](../../../../docs/CLAIMS.md) cites them; not re-read here)
  for a product that need not group or have a 1.
- **Known:** all three moves. Regroup is generalized associativity and commutativity (Mathlib `List.prod_flatten`,
  `List.Perm.prod_eq`). Carry is induction along a list with a compatible relation, the fundamental lemma of logical
  relations in computer science (Mathlib `List.rel_foldr`). Collapse is the telescoping sum or product (Mathlib
  `Finset.sum_range_sub`, `Finset.prod_range_div`), and the closed-loop reading is the statement that an exact term sums to
  zero round a closed loop.
- **Ours:** stating each once, so that a chain on any dial, a product and a walk's layer aggregates are settings of it, naming
  the relation as an object with fields, and building the rest of the language on them. This is an arrangement of known mathematics, not new mathematics.

## Next steps

- **The product on two dials, once.** The five pages that wrote out (a + b + k·a·b)/(1 − d·a·b) now read `composeOnTwoDials`, and nine
  products that left a dial open now read `QuadraticNumber`. Still written out: products at one fixed pair of dials (complex, split, dual and the
  triangle grid's numbers as bare pairs, mostly on physics pages), and `mulS` on page 0.7, which sits below that file.
- **Cancelling in place of an undo.** The closed-loop reading now asks only that composing with its first place can be cancelled, so
  whole numbers will do. The same could go for `aggregate_eq_iff_product_of_slopes_eq` (page 9.2.5.9.1) and
  `IsRecomposition.start_eq_of_place_eq` (page 9.2.5.9.1.2).
- **Limits.** `OutwardAreas` is a run of numbers with a shrinking error bound, and no curve appears in it, so it could be
  named as the limit it is, with the area out to infinity as a recipe.
- **Word order.** "Yield area equal by antiderivative" and "yield equal area by substitution" put the same words in two
  orders. One sweep could settle one order, and use lower and upper everywhere.
- **Camera or query.** That column of the register is typed by hand and disagrees with the name's prefix in places. It could
  be worked out from the prefix.
- **Private totals.** Each is bridged. Replacing them with the aggregate itself would remove a small definition from each
  file. Several of them are `rsum` or `sumL` word for word (`isum`, `ssum`, `bsum`, `lsum`), so those
  come first.
- **Pages over numbers that need not commute.** The base facts now cover them. Which pages read them so far, and which could next, is on
  [page 9.2.5.9.2](9_2_5_9_2__where-order-matters/README.md).
- **The data model.** The four lists could become columns of the moves table in
  [docs/data-model](../../../../docs/data-model/README.md).
