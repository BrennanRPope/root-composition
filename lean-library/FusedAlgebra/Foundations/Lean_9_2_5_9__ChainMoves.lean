/-
  FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves: the core of the proof language, three moves on a chain (tree 9.2.5.9)
  ====================================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/README.md. Core Lean 4 only (no mathlib, no `sorry`, no
  real numbers, no choice).

  The proof language rests on the expression language: the expression language says what can be built, and each core
  move is a fact about something built with it. The thing built here is the chain, x₁ ∘ₖ x₂ ∘ₖ … ∘ₖ xₙ on any dial with
  every link still there (`CircleOp.chain`, defined once on page 0.1's file), and the one number read off it, its
  aggregate (`CircleOp.Chain.aggregate`). Three moves say all there is to say about composing along one:

    working name   move                                                     says
    regroup        yield aggregate equal by regrouped composition               the same links, cut, nested or reordered:
                                                                            the same aggregate
    carry          yield aggregate relation by stepwise relation                what holds for every link, and is kept by one
                                                                            composition, holds for the aggregate
    collapse       yield end equal start composed with aggregate of steps       steps that lead from place to place compose
                                                                            to one step from the first place to the last

  Most other facts about a chain's aggregate in the library are one of these with its settings filled in (a recipe). A few keep a
  walk along the list of their own: the bridges to the older sums, the layers of a walk (grow), and walks through corners.
  Collapse is stated for numbers on a dial, where order doesn't matter. Stated for any operation that groups, it would cover
  layer aggregates too.

  Known mathematics, all of it: regroup is `List.prod_flatten` with `List.Perm.prod_eq`, carry is `List.rel_foldr` (a
  logical relation, or a submonoid of a product), collapse is the telescoping sum (`Finset.sum_range_sub`). What is
  ours is stating them once for the operation on any dial and building the rest of the language on them.
-/

import FusedAlgebra.Lean_0_1__Base

namespace Moves

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. Carry -/

/-- **CompositionCompatibleRelation**: a relation that composing keeps.
    Plain words: a way of pairing things on one side with things on the other that survives composing: pair the two
    nothings, and if a goes with b and a' goes with b', then a composed with a' goes with b composed with b'.
    Formal: a relation `rel` between A and B with rel e e' and closed under (op, op'), for operations op on A and op'
    on B with starting values e and e'; no other property of either operation is asked for.
    Standard terms: a compatible relation, a submonoid of the product A × B (algebra); a logical relation, a loop
    invariant relating two runs (computer science); a simulation (systems).
    Settings: a map that turns op into op' (`ofMap`); a property that op keeps (`ofProperty`); a yes-or-no test that
    passes when one part does (`ofTest`); a bound on every dial (`Moves.Borrowed.boundWithNonnegativeSlope`, page 9.2.5.1); a size
    bound (`Moves.Shortcuts.upperBoundOnSize`, page 9.2.5).
    Was: CompatibleRelation (renamed on review, Dec 23, 2026). -/
structure CompositionCompatibleRelation {A B : Type} (op : A → A → A) (e : A) (op' : B → B → B) (e' : B) where
  /-- Which things go together. -/
  rel : A → B → Prop
  /-- The two starting values go together. -/
  identity : rel e e'
  /-- Composing keeps the pairing. -/
  composition : ∀ {a b a' b'}, rel a b → rel a' b' → rel (op a a') (op' b b')

namespace CompositionCompatibleRelation
variable {A B : Type} {op : A → A → A} {e : A} {op' : B → B → B} {e' : B}

/-- A map that turns one operation into the other and the identity into the identity: a goes with its image. Standard
    terms: monoid homomorphism (algebra; Mathlib `MonoidHom`). -/
def ofMap (f : A → B) (identity : f e = e') (composition : ∀ a a', f (op a a') = op' (f a) (f a')) :
    CompositionCompatibleRelation op e op' e' where
  rel a b := f a = b
  identity := identity
  composition h h' := by rw [composition, h, h']

/-- A property that the operation keeps: nothing is on the other side. Standard terms: a submonoid (algebra; Mathlib
    `Submonoid`); an invariant (computer science); a `CHECK` constraint (SQL). -/
def ofProperty (P : A → Prop) (identity : P e) (composition : ∀ a a', P a → P a' → P (op a a')) :
    CompositionCompatibleRelation op e (fun _ _ : Unit => ()) () where
  rel a _ := P a
  identity := identity
  composition h h' := composition _ _ h h'

/-- A yes-or-no test that a composite passes exactly when one of its two parts does. Standard terms: a prime ideal's
    membership test, as "a product is 0" (algebra); `ANY`, `EXISTS` (SQL). -/
def ofTest (P : A → Prop) (identity : ¬ P e) (composition : ∀ a a', P (op a a') ↔ P a ∨ P a') :
    CompositionCompatibleRelation op e Or False where
  rel a p := P a ↔ p
  identity := iff_false_intro identity
  composition h h' := by rw [composition, h, h']

/-- **The walk along a list, for any two operations**: a relation that composing keeps, true of every pair of links, is
    true of the two aggregates. Carry, below, is this on a chain on dial k; the layer aggregates of a walk (page 9.2.5.9.1)
    composes by an operation that sees order, so it reads this form. Known: Mathlib `List.rel_foldr`. -/
theorem fold (C : CompositionCompatibleRelation op e op' e') {α : Type} (f : α → A) (g : α → B) :
    ∀ xs : List α, (∀ x ∈ xs, C.rel (f x) (g x)) → C.rel (Chain.mk op e (xs.map f)).aggregate (Chain.mk op' e' (xs.map g)).aggregate
  | [], _ => C.identity
  | x :: xs, h => C.composition (h x (List.mem_cons_self ..))
      (fold C f g xs fun y hy => h y (List.mem_cons_of_mem x hy))

end CompositionCompatibleRelation

section Chain
variable {R : Type} [CommSemiring R]

/-- **yield aggregate relation by stepwise relation** (working name: carry; a flow move, the one walk along a chain).
    Plain words: if something is true of every link, and composing two things keeps it true, then it is true of what
    they compose to.
    Formal: for a relation C kept by ∘ₖ on one side and any operation op' on the other (`CompositionCompatibleRelation`), if
    C.rel (f x) (g x) for every x in xs, then C.rel holds between the aggregate of f over xs on dial k and the
    aggregate of g over xs under op'. No property of either operation is used, not even that brackets don't matter.
    A flow move: `CompositionCompatibleRelation.fold`, the walk along a list for any two operations, read on a chain.
    Shape: two chains drawn side by side, link under link; a rung joins each pair, so a rung joins the two
    aggregates.
    Settings of the relation:
    - a map through a chain (`map_aggregate`): the affine map of an aggregate is the composition of the links' affine maps
      (`Moves.Borrowed.fuse`), its slope is the product of the links' slopes
      (`Moves.Borrowed.stretch_aggregate`);
    - a kept property (`Moves.Borrowed.guard_aggregate`): a slope above zero, off the wall, a chance staying in [0, 1];
    - a test (`Moves.Veneer.probe`): the aggregate lands on the wall exactly when a link does (yield zero product property
      of aggregate);
    - a bound (yield aggregate bound by stepwise bound; a size bound, `Moves.Shortcuts.aggregate_bound_by_links`).
    Standard terms: induction along a list, the fundamental lemma of logical relations (computer science); comparison
    of sums and products term by term (analysis); pushing a function or a filter through an aggregate (SQL).
    Mathlib: `List.rel_foldr`; with a map, `map_list_prod`; with a property, `Submonoid.list_prod_mem`.
    Was: yield chain relation by stepwise relation (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the links). -/
theorem yield_aggregate_relation_by_stepwise_relation {k : R} {S : Type} {op' : S → S → S} {e' : S}
    (C : CompositionCompatibleRelation (circK k) 0 op' e') {α : Type} (f : α → R) (g : α → S) (xs : List α)
    (h : ∀ x ∈ xs, C.rel (f x) (g x)) : C.rel (chain k (xs.map f)).aggregate (Chain.mk op' e' (xs.map g)).aggregate :=
  C.fold f g xs h

/-- **A map goes through a chain**: the map setting of yield aggregate relation by stepwise relation. If f turns ∘ₖ into
    op' and 0 into e', the image of the aggregate is the aggregate of the images. -/
theorem map_aggregate {k : R} {S : Type} {op' : S → S → S} {e' : S} (f : R → S) (identity : f 0 = e')
    (composition : ∀ a b, f (circK k a b) = op' (f a) (f b)) (l : List R) : f (chain k l).aggregate = (Chain.mk op' e' (l.map f)).aggregate := by
  have c := yield_aggregate_relation_by_stepwise_relation (.ofMap f identity composition) (fun a => a) f l fun _ _ => rfl
  rwa [List.map_id'] at c

/-! ## 2. Regroup -/

theorem Borrowed.zero_compose (k a : R) : circK k 0 a = a := (circK_comm k 0 a).trans (circK_zero k a)

/-- **append**: the aggregate of two joined lists is the composition of their aggregates: cut a chain anywhere. The brackets half of
    yield aggregate equal by regrouped composition, read off the general `foldr_append_of_assoc`. -/
theorem Borrowed.aggregate_append (k : R) (l l' : List R) : (chain k (l ++ l')).aggregate = circK k (chain k l).aggregate (chain k l').aggregate :=
  foldr_append_of_assoc (circK k) 0 (circK_assoc k) (Borrowed.zero_compose k) l l'

/-- An aggregate does not see order: any reshuffle of the links has the same one (dial k). The order half of yield aggregate equal by
    regrouped composition, read off the general `foldr_eq_of_perm`. Dial 1 is `CircleOp.foldCirc_perm`. Mathlib:
    `List.Perm.prod_eq`. -/
theorem LevelSets.aggregate_perm (k : R) {l l' : List R} (h : l.Perm l') : (chain k l).aggregate = (chain k l').aggregate :=
  foldr_eq_of_perm (circK k) 0 (circK_assoc k) (circK_comm k) h

/-- **aggregateOfList**: a number goes with a list when it is that list's aggregate on dial k. Joining lists goes with
    composing their aggregates (`Borrowed.aggregate_append`), so the relation carries nested chains onto one flat chain.
    Was: totalOfList (renamed on review, Dec 23, 2026: a total is a sum, and a sum is only the aggregate on dial 0). -/
def aggregateOfList (k : R) : CompositionCompatibleRelation (circK k) 0 (fun l l' : List R => l ++ l') [] where
  rel r l := r = (chain k l).aggregate
  identity := rfl
  composition h h' := by rw [h, h', Borrowed.aggregate_append]

/-- **yield aggregate equal by regrouped composition** (working name: regroup; a flow move).
    Plain words: cut a chain into blocks any way you like, in any order, compose each block, then compose the results: the
    aggregate is the same. The chain itself is not: its links are cut and moved.
    Formal: if l is a reordering of the blocks run together, the aggregate of l is the aggregate of the blocks'
    aggregates, on any dial k.
    A flow move: freedom of order (`LevelSets.aggregate_perm`), then yield aggregate relation by stepwise relation along the
    blocks with the relation "r is the aggregate of this list" (`aggregateOfList`).
    Shape: draw rings round the links; each ring closes to one link, and the chain of rings has the same
    aggregate.
    Settings: two blocks, l ++ l' (`Borrowed.aggregate_append`, `Veneer.cut`, `Veneer.cut_while`); a list of lists
    (`Veneer.aggregate_flatten`, `Veneer.aggregate_flatMap`); one block per level set (yield aggregate equal by levelwise
    composition); blocks of two, one from each of two chains (`LevelSets.aggregate_map_compose`); one block per link,
    which is plain reordering.
    Standard terms: generalized associativity and commutativity (algebra); `SUM` over a `GROUP BY` subquery (SQL);
    map-reduce with a combiner (computer science); rearranging a finite sum, summing by blocks (analysis).
    Mathlib: `List.prod_flatten`, `List.Perm.prod_eq`.
    Was: yield chain equal by regrouped composition (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the links). -/
theorem yield_aggregate_equal_by_regrouped_composition (k : R) {l : List R} {blocks : List (List R)}
    (h : l.Perm blocks.flatten) : (chain k l).aggregate = (chain k (blocks.map fun b => (chain k b).aggregate)).aggregate := by
  have c := yield_aggregate_relation_by_stepwise_relation (aggregateOfList k) (fun b => (chain k b).aggregate) (fun b => b) blocks fun _ _ => rfl
  have flat := List.foldr_append_eq_append (l := blocks) (f := fun b => b) (l' := [])
  rw [List.map_id', List.append_nil] at flat
  rw [List.map_id'] at c
  rw [LevelSets.aggregate_perm k h, ← flat]; exact c.symm

/-- Two values at every point, listed one after the other or in pairs: the same values. -/
theorem map_append_map_perm_pairs {α β : Type} (f g : α → β) :
    ∀ xs : List α, (xs.map f ++ xs.map g).Perm (xs.map fun x => [f x, g x]).flatten
  | [] => .refl _
  | _ :: xs => (List.perm_middle.trans ((map_append_map_perm_pairs f g xs).cons _)).cons _

/-- Composing two aggregates over the same points is the aggregate of the pointwise composites:
    (aggregate of f) ∘ₖ (aggregate of g) = aggregate of (f ∘ₖ g). The blocks-of-two setting of yield aggregate equal by regrouped
    composition. -/
theorem LevelSets.aggregate_map_compose (k : R) {α : Type} (xs : List α) (f g : α → R) :
    circK k (chain k (xs.map f)).aggregate (chain k (xs.map g)).aggregate = (chain k (xs.map fun x => circK k (f x) (g x))).aggregate := by
  rw [← Borrowed.aggregate_append, yield_aggregate_equal_by_regrouped_composition k (map_append_map_perm_pairs f g xs),
    List.map_map]
  exact congrArg (fun l => (chain k l).aggregate) (List.map_congr_left fun _ _ => congrArg (circK k _) (circK_zero k _))

/-- The aggregate of a list of zeros is zero: the property "is 0" carried along the chain. -/
theorem LevelSets.aggregate_map_zero (k : R) {α : Type} (xs : List α) : (chain k (xs.map fun _ => (0 : R))).aggregate = 0 :=
  yield_aggregate_relation_by_stepwise_relation
    (CompositionCompatibleRelation.ofProperty (op := circK k) (fun r : R => r = 0) rfl fun a b ha hb => by rw [ha, hb, circK_zero])
    (fun _ => (0 : R)) (fun _ => ()) xs fun _ _ => rfl

/-! ## 3. Collapse -/

/-- **yield end equal start composed with aggregate of steps** (working name: collapse).
    Plain words: if each step takes you from one place to the next, then all the steps together take you from the first
    place to the last, and the places in between drop out.
    Formal: if d i ∘ₖ g i = g (i + 1) for every i < m, then (the aggregate of d 0, …, d (m − 1)) ∘ₖ g 0 = g m, on any
    dial k.
    No undo is needed: the steps are given, not worked out by taking places apart.
    Shape: a staircase; the climb from bottom to top is the first height composed with every rise.
    Settings: dial 0 in a ring with d i = g (i + 1) − g i, where it reads g 0 + Σ (g (i + 1) − g i) = g m
    (`CircleOp.E.rsum_telescope`); dial 1, growth rates between readings, which compound to the whole growth; a walk
    that ends where it began (`yield_aggregate_equal_by_closed_loop_of_corrections`).
    Standard terms: a telescoping sum or product, the discrete fundamental theorem of calculus (analysis); the sum of
    `x − LAG(x)` is last minus first (SQL); prefix sums (computer science); a path-independent total (physics).
    Mathlib: `Finset.sum_range_sub`, `Finset.prod_range_div`.
    Was: yield end equal start composed with chain of steps (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the links). -/
theorem yield_end_equal_start_composed_with_aggregate_of_steps (k : R) (d g : Nat → R) :
    ∀ m, (∀ i, i < m → circK k (d i) (g i) = g (i + 1)) → circK k (chain k ((List.range m).map d)).aggregate (g 0) = g m
  | 0, _ => Borrowed.zero_compose k (g 0)
  | m + 1, h => by
    rw [List.range_succ, List.map_append, Borrowed.aggregate_append]
    show circK k (circK k (chain k ((List.range m).map d)).aggregate (circK k (d m) 0)) (g 0) = g (m + 1)
    rw [circK_zero, circK_comm k (chain k ((List.range m).map d)).aggregate, circK_assoc,
      yield_end_equal_start_composed_with_aggregate_of_steps k d g m fun i hi => h i (Nat.lt_succ_of_lt hi)]
    exact h m (Nat.lt_succ_self m)

/-- **A correction that comes back to its start adds nothing round a loop**: the closed-loop setting of yield end equal
    start composed with aggregate of steps, on any dial.
    Plain words: change every step of a walk by the change in some reading; if the reading ends where it began, the
    whole walk comes to the same thing.
    Formal: t i = s i ∘ₖ d i with d i ∘ₖ r i = r (i + 1) for i < m, r m = r 0, and r 0 has an undo u (r 0 ∘ₖ u = 0);
    then the aggregate of t is the aggregate of s.
    Regroup pairs the steps with the corrections (`LevelSets.aggregate_map_compose`), collapse closes the
    corrections, and the undo reads their aggregate as 0. Dial 0 on sums is `CircleOp.E.rsum_eq_of_closed_loop`, used for winding
    numbers (pages 9.2.5.1 and 9.2.5.2).
    Standard terms: an exact term integrates to zero round a closed loop (calculus, physics); a gauge change (physics);
    a coboundary sums to zero over a cycle (topology).
    Was: chain_eq_of_closed_loop (renamed on review, Dec 23, 2026).
    Was: yield chain equal by closed loop of corrections (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the links). -/
theorem yield_aggregate_equal_by_closed_loop_of_corrections (k : R) (s t d r : Nat → R) (m : Nat) (step : ∀ i, i < m → t i = circK k (s i) (d i))
    (move : ∀ i, i < m → circK k (d i) (r i) = r (i + 1)) (closed : r m = r 0) {u : R} (undo : circK k (r 0) u = 0) :
    (chain k ((List.range m).map t)).aggregate = (chain k ((List.range m).map s)).aggregate := by
  have c := yield_end_equal_start_composed_with_aggregate_of_steps k d r m move
  have z : (chain k ((List.range m).map d)).aggregate = 0 := by
    rw [← circK_zero k (chain k _).aggregate, ← undo, ← circK_assoc, c, closed, undo]
  rw [List.map_congr_left fun i hi => step i (List.mem_range.mp hi), ← LevelSets.aggregate_map_compose, z, circK_zero]

/-! ### Private sums and folds, read as aggregates

Two shapes cover the running totals and list totals that pages define for themselves: one more link at the end (counted by
a whole number) and one more link in front (read off a list). A page ties its own total to the aggregate in one line with
these, and every fact about aggregates then reads on it. -/

/-- **A running fold is an aggregate**: a value that starts at 0 and composes one more link at the end is the aggregate of
    the links so far. Collapse with the running value as the places and the links as the steps. -/
theorem running_fold_eq_aggregate {k : R} (f g : Nat → R) (start : f 0 = 0) (link : ∀ n, f (n + 1) = circK k (f n) (g n))
    (n : Nat) : f n = (chain k ((List.range n).map g)).aggregate := by
  have c := yield_end_equal_start_composed_with_aggregate_of_steps k g f n fun i _ => (circK_comm k _ _).trans (link i).symm
  rw [start, circK_zero] at c; exact c.symm

/-- A running sum is the aggregate of its terms on dial 0. -/
theorem running_sum_eq_aggregate (f g : Nat → R) (start : f 0 = 0) (link : ∀ n, f (n + 1) = f n + g n) :
    ∀ n, f n = (chain 0 ((List.range n).map g)).aggregate :=
  running_fold_eq_aggregate f g start fun n => (link n).trans (circK_weight_zero _ _).symm

/-- **A fold along a list is an aggregate**: a function of lists that is 0 on the empty list and composes the front
    element's link onto the rest is the aggregate of the links. -/
theorem list_fold_eq_aggregate {k : R} {α : Type} (f : List α → R) (g : α → R) (empty : f [] = 0)
    (link : ∀ a l, f (a :: l) = circK k (g a) (f l)) : ∀ l, f l = (chain k (l.map g)).aggregate
  | [] => empty
  | a :: l => by rw [link, list_fold_eq_aggregate f g empty link l]; rfl

/-- A sum along a list is the aggregate of its terms on dial 0. -/
theorem list_sum_eq_aggregate {α : Type} (f : List α → R) (g : α → R) (empty : f [] = 0)
    (link : ∀ a l, f (a :: l) = g a + f l) : ∀ l, f l = (chain 0 (l.map g)).aggregate :=
  list_fold_eq_aggregate f g empty fun a l => (link a l).trans (circK_weight_zero _ _).symm

/-! ### Sums over a list of points

The settings of regroup and carry that a sum over points asks for most, each stated once: the same values, two lists run
together, two values at each point, and a common factor. -/

/-- The same value at every point, the same aggregate. -/
theorem aggregate_map_congr (k : R) {α : Type} {xs : List α} {f g : α → R} (h : ∀ x ∈ xs, f x = g x) :
    (chain k (xs.map f)).aggregate = (chain k (xs.map g)).aggregate :=
  congrArg (fun l => (chain k l).aggregate) (List.map_congr_left h)

/-- **Cut a sum in two**: the regroup setting `Borrowed.aggregate_append` on dial 0. -/
theorem aggregate_zero_append (l l' : List R) :
    (chain 0 (l ++ l')).aggregate = (chain 0 l).aggregate + (chain 0 l').aggregate :=
  (Borrowed.aggregate_append 0 l l').trans (circK_weight_zero _ _)

/-- **Two sums over the same points add point by point**: the regroup setting `LevelSets.aggregate_map_compose` on dial 0. -/
theorem aggregate_zero_map_add {α : Type} (xs : List α) (f g : α → R) :
    (chain 0 (xs.map fun x => f x + g x)).aggregate = (chain 0 (xs.map f)).aggregate + (chain 0 (xs.map g)).aggregate := by
  have c := LevelSets.aggregate_map_compose 0 xs f g
  simp only [circK_weight_zero] at c; exact c.symm

/-- **A common factor goes through a chain**, and moves the dial: s times the aggregate on dial k is the aggregate of s
    times each link on the dial k' with k'·s = k. The map setting of carry, with `CircleOp.circK_rescale` as the one step.
    Settings: dial 0 to dial 0, a common factor comes out of a sum; s = −1 from dial −1 to dial 1, "at least one of" read
    as the operation on the negatives. -/
theorem aggregate_map_rescale {k k' s : R} (h : k' * s = k) {α : Type} (xs : List α) (f : α → R) :
    s * (chain k (xs.map f)).aggregate = (chain k' (xs.map fun x => s * f x)).aggregate := by
  have c := map_aggregate (k := k) (op' := circK k') (e' := 0) (fun a => s * a) (Semiring.mul_zero s)
    (fun a b => circK_rescale k k' s a b h) (xs.map f)
  rw [List.map_map] at c; exact c

end Chain

section Examples

-- Regroup, dial 2: compose [1, 2] and [3], then compose the results.
example : (chain (2 : Int) [3, 1, 2]).aggregate = (chain 2 [(chain 2 [1, 2]).aggregate, (chain 2 [3]).aggregate]).aggregate :=
  yield_aggregate_equal_by_regrouped_composition 2 (blocks := [[1, 2], [3]]) (by decide)

-- Collapse, dial 1 (growth): 1 → 3 → 7 by steps 1 and 1, since 1 ∘₁ 1 = 3 and 1 ∘₁ 3 = 7.
example : circK (1 : Int) (chain 1 ((List.range 2).map fun _ => 1)).aggregate 1 = 7 :=
  yield_end_equal_start_composed_with_aggregate_of_steps (1 : Int) (fun _ => 1) (fun i => [1, 3, 7].getD i 0) 2 (by decide)

end Examples

end Moves
