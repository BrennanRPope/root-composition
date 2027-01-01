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
  Carry is stated for any two operations, regroup for any operation that groups, ignores order and has a unit, and collapse
  for any operation that groups and has a unit, so it covers layer aggregates too, where order matters.

  Known mathematics, all of it: regroup is `List.prod_flatten` with `List.Perm.prod_eq`, carry is `List.rel_foldr` (a
  logical relation, or a submonoid of a product), collapse is the telescoping sum (`Finset.sum_range_sub`). What is
  ours is stating each once, so that a chain on any dial, a product and a walk's layer aggregates are settings of it, and
  building the rest of the language on them.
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

end CompositionCompatibleRelation

/-- **yield aggregate relation by stepwise relation** (working name: carry; a flow move, the one walk along a chain: the
    work at each link is the relation's own, its `identity` and its `composition`).
    Plain words: if something is true of every link, and composing two things keeps it true, then it is true of what
    they compose to.
    Formal: for a relation C kept by any operation op on one side and any operation op' on the other
    (`CompositionCompatibleRelation`), if C.rel (f x) (g x) for every x in xs, then C.rel holds between the aggregate of
    f over xs under op and the aggregate of g over xs under op'. No property of either operation is used, not even that
    brackets don't matter.
    Shape: two chains drawn side by side, link under link; a rung joins each pair, so a rung joins the two
    aggregates.
    Settings of the operation: a chain on dial k, op := circK k and e := 0 (`chain k l` stands for `Chain.mk (circK k) 0 l`,
    so a goal written with `chain k` matches as it stands; name the two by hand when the relation is built by a tactic);
    the operation on layer aggregates, which sees order (page 9.2.5.9.1); joining lists (`aggregateOfList`).
    Settings of the relation:
    - a map through a chain (`map_aggregate_of_any_operation`): the affine map of an aggregate is the composition of the links' affine maps
      (`Moves.Borrowed.fuse`), its slope is the product of the links' slopes
      (`CircleOp.slope_of_circK_aggregate_equal_product_of_slopes`);
    - a kept property (`Moves.Borrowed.guard_aggregate`): a slope above zero, off the wall, a chance staying in [0, 1];
    - a test (`Moves.Veneer.probe`): the aggregate lands on the wall exactly when a link does (yield zero product property
      of aggregate);
    - a bound (yield aggregate bound by stepwise bound; a size bound, `Moves.Shortcuts.aggregate_bound_by_links`).
    Standard terms: a homomorphism goes through a product (algebra; the relation `ofMap`); a submonoid is closed under
    products (`ofProperty`); a congruence is kept by products (one operation on both sides); induction along a list, the
    fundamental lemma of logical relations (computer science); comparison of sums and products term by term (analysis);
    pushing a function or a filter through an aggregate (SQL).
    Mathlib: `List.rel_foldr`; with a map, `map_list_prod`; with a property, `Submonoid.list_prod_mem`.
    Was: yield chain relation by stepwise relation (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the
    links); stated for a chain on dial k until Dec 27, 2026, with the walk for any operation kept beside it. -/
theorem yield_aggregate_relation_by_stepwise_relation {A B : Type} {op : A → A → A} {e : A} {op' : B → B → B} {e' : B}
    (C : CompositionCompatibleRelation op e op' e') {α : Type} (f : α → A) (g : α → B) :
    ∀ xs : List α, (∀ x ∈ xs, C.rel (f x) (g x)) → C.rel (Chain.mk op e (xs.map f)).aggregate (Chain.mk op' e' (xs.map g)).aggregate
  | [], _ => C.identity
  | x :: xs, h => C.composition (h x (List.mem_cons_self ..))
      (yield_aggregate_relation_by_stepwise_relation C f g xs fun y hy => h y (List.mem_cons_of_mem x hy))

/-! ### Any operation: the two readings every list needs

Sums, products and folds on a dial are one thing here, so each of these is stated once, for any operation. -/

section AnyOperation
variable {A B α : Type} {op : A → A → A} {e : A}

/-- **A list walk is an aggregate**, for any operation: a value that starts at the identity and takes one more link in
    front is the aggregate of the links. -/
theorem list_fold_eq_aggregate_of_any_operation (f : List α → A) (g : α → A) (empty : f [] = e)
    (link : ∀ a l, f (a :: l) = op (g a) (f l)) : ∀ l, f l = (Chain.mk op e (l.map g)).aggregate
  | [] => empty
  | a :: l => by rw [link, list_fold_eq_aggregate_of_any_operation f g empty link l]; rfl

/-- **A map that keeps the operation goes through the chain**, for any two operations: f of the aggregate is the
    aggregate of the images. The map setting of carry. On dial k: op := circK k, e := 0. -/
theorem map_aggregate_of_any_operation {op' : B → B → B} {e' : B} (f : A → B) (identity : f e = e')
    (composition : ∀ a b, f (op a b) = op' (f a) (f b)) (l : List A) :
    f (Chain.mk op e l).aggregate = (Chain.mk op' e' (l.map f)).aggregate := by
  have c := yield_aggregate_relation_by_stepwise_relation (.ofMap f identity composition) (fun x => x) f l fun _ _ => rfl
  rw [List.map_id'] at c; exact c

/-- **What every link has, and the operation keeps, the aggregate has**, for any operation. The kept-property setting of
    carry. On dial k: op := circK k, e := 0. -/
theorem aggregate_property_of_any_operation (P : A → Prop) (identity : P e) (composition : ∀ a b, P a → P b → P (op a b))
    (l : List A) (h : ∀ x ∈ l, P x) : P (Chain.mk op e l).aggregate := by
  have c := yield_aggregate_relation_by_stepwise_relation (.ofProperty P identity composition) (fun x => x) (fun _ => ()) l h
  rw [List.map_id'] at c; exact c

end AnyOperation

/-! ## 2. Regroup -/

section AnyOperation
variable {A : Type}

/-- **aggregateOfList**: a value goes with a list when it is that list's aggregate, for any operation that groups and has a
    unit on the left. Joining lists goes with composing their aggregates (`CircleOp.foldr_append_of_assoc`), so the
    relation carries nested chains onto one flat chain. On dial k: op := circK k, e := 0.
    Was: totalOfList (renamed on review, Dec 23, 2026: a total is a sum, and a sum is only the aggregate on dial 0);
    stated on dial k until Dec 27, 2026. -/
def aggregateOfList (op : A → A → A) (e : A) [Std.Associative op] [Std.LawfulLeftIdentity op e] :
    CompositionCompatibleRelation op e (fun l l' : List A => l ++ l') [] where
  rel r l := r = (Chain.mk op e l).aggregate
  identity := rfl
  composition h h' := by
    rw [h, h']; exact (foldr_append_of_assoc op e Std.Associative.assoc Std.LawfulLeftIdentity.left_id _ _).symm

/-- **Cut and nest, order kept**: cut a chain into blocks, in the order the links stand, compose each block, then compose
    the results: the aggregate is the same, for any operation that groups and has a unit on the left. Order may matter.
    Plain words: brackets never change a chain's aggregate, however many links they hold. The half of regroup that is left
    when links can't be swapped: carry along the blocks, with the relation "is the aggregate of this list".
    Standard terms: generalized associativity (algebra; Mathlib `List.prod_flatten`). -/
theorem aggregate_flatten_of_any_operation {op : A → A → A} {e : A} [Std.Associative op] [Std.LawfulLeftIdentity op e] (blocks : List (List A)) :
    (Chain.mk op e blocks.flatten).aggregate = (Chain.mk op e (blocks.map fun b => (Chain.mk op e b).aggregate)).aggregate := by
  have c := yield_aggregate_relation_by_stepwise_relation (aggregateOfList op e) (fun b => (Chain.mk op e b).aggregate)
    (fun b => b) blocks fun _ _ => rfl
  have flat : ∀ bs : List (List A), (Chain.mk (fun l l' : List A => l ++ l') [] (bs.map fun b => b)).aggregate = bs.flatten :=
    fun bs => by induction bs with
      | nil => rfl
      | cons b bs ih => exact congrArg (b ++ ·) ih
  rw [← flat blocks]; exact c.symm

variable {op : A → A → A} {e : A} [Std.Associative op] [Std.Commutative op] [Std.LawfulLeftIdentity op e]

/-- **yield aggregate equal by regrouped composition** (working name: regroup; a flow move).
    Plain words: cut a chain into blocks any way you like, in any order, compose each block, then compose the results: the
    aggregate is the same. The chain itself is not: its links are cut and moved.
    Formal: let op be any operation that groups, ignores order and has e as its unit. If l is a reordering of the blocks
    run together, the aggregate of l is the aggregate of the blocks' aggregates.
    A flow move, two steps and no work of its own: reorder (`CircleOp.foldr_eq_of_perm`), then cut and nest
    (`aggregate_flatten_of_any_operation`). Only the first asks that order can be ignored, and only of the links it moves
    (`CircleOp.foldr_eq_of_perm_of_links_commute`).
    Shape: draw rings round the links; each ring closes to one link, and the chain of rings has the same
    aggregate.
    Settings of the operation: a chain on dial k, op := circK k and e := 0 (`chain k l` stands for `Chain.mk (circK k) 0 l`,
    so a goal written with `chain k` matches as it stands, and the three properties are found by Lean; name the two by hand
    in a rewrite); products of a list, op := (· * ·) and e := 1. An operation that groups but sees order, as the one on layer aggregates does (page
    9.2.5.9.1), can be cut and nested but not reordered: that half is `aggregate_flatten_of_any_operation`.
    Settings of the blocks: two blocks, l ++ l' (`Borrowed.aggregate_append`, `Veneer.cut`, `Veneer.cut_while`); a list of lists
    (`Veneer.aggregate_flatten`, `Veneer.aggregate_flatMap`); one block per level set (yield aggregate equal by levelwise
    composition); blocks of two, one from each of two chains (`LevelSets.aggregate_map_compose`); one block per link,
    which is plain reordering (`LevelSets.aggregate_perm`).
    Standard terms: generalized associativity and commutativity, a product in a commutative monoid (algebra); `SUM` over
    a `GROUP BY` subquery (SQL); map-reduce with a combiner (computer science); rearranging a finite sum, summing by
    blocks (analysis).
    Mathlib: `List.prod_flatten`, `List.Perm.prod_eq`.
    Was: yield chain equal by regrouped composition (renamed on review, Dec 24, 2026: the fact is about the aggregate, not
    the links); stated for a chain on dial k until Dec 27, 2026. -/
theorem yield_aggregate_equal_by_regrouped_composition {l : List A} {blocks : List (List A)} (h : l.Perm blocks.flatten) :
    (Chain.mk op e l).aggregate = (Chain.mk op e (blocks.map fun b => (Chain.mk op e b).aggregate)).aggregate :=
  (foldr_eq_of_perm op e Std.Associative.assoc Std.Commutative.comm h).trans (aggregate_flatten_of_any_operation blocks)

/-- Two values at every point, listed one after the other or in pairs: the same values. -/
theorem map_append_map_perm_pairs {α β : Type} (f g : α → β) :
    ∀ xs : List α, (xs.map f ++ xs.map g).Perm (xs.map fun x => [f x, g x]).flatten
  | [] => .refl _
  | _ :: xs => (List.perm_middle.trans ((map_append_map_perm_pairs f g xs).cons _)).cons _

/-- Composing two aggregates over the same points is the aggregate of the pointwise composites, for any operation that
    regroup covers: op (aggregate of f) (aggregate of g) = aggregate of x ↦ op (f x) (g x). The blocks-of-two setting of
    yield aggregate equal by regrouped composition.
    On dial k: op := circK k, e := 0; name the two by hand when rewriting from left to right. -/
theorem LevelSets.aggregate_map_compose {α : Type} (xs : List α) (f g : α → A) :
    op (Chain.mk op e (xs.map f)).aggregate (Chain.mk op e (xs.map g)).aggregate
      = (Chain.mk op e (xs.map fun x => op (f x) (g x))).aggregate := by
  have cut : (Chain.mk op e (xs.map f ++ xs.map g)).aggregate
      = op (Chain.mk op e (xs.map f)).aggregate (Chain.mk op e (xs.map g)).aggregate :=
    foldr_append_of_assoc op e Std.Associative.assoc Std.LawfulLeftIdentity.left_id _ _
  have pairs : ∀ ys : List α, (ys.map fun x => [f x, g x]).map (fun b => (Chain.mk op e b).aggregate) = ys.map fun x => op (f x) (g x) :=
    fun ys => by induction ys with
      | nil => rfl
      | cons y ys ih =>
        have unit : op (g y) e = g y := (Std.Commutative.comm _ _).trans (Std.LawfulLeftIdentity.left_id _)
        exact (congrArg (fun a => op (f y) a :: _) unit).trans (congrArg (op (f y) (g y) :: ·) ih)
  rw [← cut, yield_aggregate_equal_by_regrouped_composition (map_append_map_perm_pairs f g xs), pairs]

end AnyOperation

/-! ## 3. Collapse -/

section Collapse
variable {A : Type} {op : A → A → A} {e : A} [Std.Associative op]

/-- **yield start composed with aggregate equal aggregate composed with end by stepwise intertwining** (working name:
    intertwine).
    Plain words: two chains run side by side, and at every place there is one value that carries the one over to the other.
    If each small square closes (over then along is along then over), the big one does: carry over at the start and go
    along, or go along and carry over at the end.
    Formal: let op be any operation that groups and has e as its unit. If op (g i) (t i) = op (s i) (g (i + 1)) for every
    i < m, then op (g 0) (the aggregate of t) = op (the aggregate of s) (g m). Order is kept throughout, and nothing is
    undone.
    Shape: a ladder. The rails are the two chains, the rungs are the values g; a rung slides along the ladder one square at
    a time.
    Settings: one rail holds nothing (s i = e), where the rungs are the places and it is collapse (yield end equal start
    composed with aggregate of steps); the rungs are the links themselves (g i = s i, t i = s (i + 1)), where it moves the
    start of a loop one link along (`aggregate_of_next_start_intertwined`); rungs that close (g m = g 0), a loop seen with
    other local zeros, whose aggregate is conjugated by the first rung (page 9.2.5.9.2).
    Standard terms: a telescoping product of semiconjugations (algebra; Mathlib `SemiconjBy`, one square); an intertwiner
    (representation theory); pasted commuting squares, a natural transformation along a path (category theory); a gauge
    transformation of a path-ordered product (physics); change of basis along a transform chain (graphics).
    Mathlib: none found for a chain with a different value at each place. -/
theorem yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining [Std.LawfulIdentity op e]
    (s t g : Nat → A) : ∀ m, (∀ i, i < m → op (g i) (t i) = op (s i) (g (i + 1))) →
      op (g 0) (Chain.mk op e ((List.range m).map t)).aggregate = op (Chain.mk op e ((List.range m).map s)).aggregate (g m)
  | 0, _ => (Std.LawfulRightIdentity.right_id (g 0)).trans (Std.LawfulLeftIdentity.left_id (g 0)).symm
  | m + 1, h => by
    have cut (d : Nat → A) : (Chain.mk op e ((List.range (m + 1)).map d)).aggregate
        = op (Chain.mk op e ((List.range m).map d)).aggregate (d m) := by
      rw [List.range_succ, List.map_append]
      exact (foldr_append_of_assoc op e Std.Associative.assoc Std.LawfulLeftIdentity.left_id _ _).trans
        (congrArg _ (Std.LawfulRightIdentity.right_id (d m)))
    rw [cut, cut, ← Std.Associative.assoc (op := op),
      yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining s t g m fun i hi => h i (Nat.lt_succ_of_lt hi),
      Std.Associative.assoc (op := op), h m (Nat.lt_succ_self m), ← Std.Associative.assoc (op := op)]

/-- **A loop seen with other local zeros keeps an aggregate that its first change can pass.**
    Plain words: change the zero at every place of a loop. If what the loop comes to doesn't mind the first change, it stays
    exactly as it was.
    Formal: op (g i) (t i) = op (s i) (g (i + 1)) for i < m and g m = g 0; if g 0 commutes with the aggregate of s and can be
    cancelled, the aggregate of t is the aggregate of s.
    Settings: an operation that ignores order, where every aggregate is kept (`yield_aggregate_equal_by_closed_loop_of_corrections`);
    a half turn held round a loop of turns, whose value −1 commutes with every turn (page 4.4.29.19). -/
theorem aggregate_eq_of_links_intertwined_of_start_commutes [Std.LawfulIdentity op e] (s t g : Nat → A) (m : Nat)
    (links_intertwined : ∀ i, i < m → op (g i) (t i) = op (s i) (g (i + 1))) (closed : g m = g 0)
    (start_commutes : op (Chain.mk op e ((List.range m).map s)).aggregate (g 0) = op (g 0) (Chain.mk op e ((List.range m).map s)).aggregate)
    (start_cancels : ∀ a b, op (g 0) a = op (g 0) b → a = b) :
    (Chain.mk op e ((List.range m).map t)).aggregate = (Chain.mk op e ((List.range m).map s)).aggregate :=
  start_cancels _ _ ((yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining s t g m links_intertwined).trans
    (by rw [closed, start_commutes]))

omit [Std.Associative op] in
/-- A chain of units comes to the unit: the property "is e" carried along it. -/
theorem aggregate_map_identity_of_any_operation [Std.LawfulIdentity op e] {α : Type} (l : List α) : (Chain.mk op e (l.map fun _ => e)).aggregate = e :=
  aggregate_property_of_any_operation (· = e) rfl (fun a b ha hb => by rw [ha, hb]; exact Std.LawfulLeftIdentity.left_id e) _
    fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl

/-- **yield end equal start composed with aggregate of steps** (working name: collapse).
    Plain words: if each step takes you from one place to the next, then all the steps together take you from the first
    place to the last, and the places in between drop out.
    Formal: let op be any operation that groups and has e as its unit. If op (g i) (d i) = g (i + 1) for
    every i < m, then op (g 0) (the aggregate of d 0, …, d (m − 1)) = g m. Order is not asked for: each step is composed
    on the right of the place it leaves, and the steps stay in the order they were taken.
    No undo is needed: the steps are given, not worked out by taking places apart.
    The ladder (intertwine) with nothing on one rail, so the proof is one call of it.
    Shape: a staircase; the climb from bottom to top is the first height composed with every rise.
    Settings of the operation: a chain on dial k, op := circK k and e := 0 (`chain k l` stands for `Chain.mk (circK k) 0 l`,
    so a goal written with `chain k` matches as it stands; name the two by hand in a rewrite, or where there is no goal to
    read them from; there the start may be written on either side, by
    `CircleOp.circK_comm`); a product along a list, op := (· * ·) and e := 1; the operation on layer aggregates, which sees
    order, op := compose k and e := rest (page 9.2.5.9.1), where the places are the layer aggregates of the walk so far
    (`Layers.Curve.sum_over_pieces_of_cut_eq_layerAggregates`).
    Settings of the places: dial 0 in a ring with d i = g (i + 1) − g i, where it reads g 0 + Σ (g (i + 1) − g i) = g m
    (`CircleOp.E.rsum_telescope`); dial 1, growth rates between readings, which compound to the whole growth; a walk
    that starts at nothing, whose last place is the aggregate itself (`running_fold_eq_aggregate`); a walk that ends where
    it began (`yield_aggregate_equal_by_closed_loop_of_corrections`).
    Standard terms: a telescoping sum or product, the discrete fundamental theorem of calculus (analysis); the sum of
    `x − LAG(x)` is last minus first (SQL); prefix sums, a left fold as a right fold (computer science); a
    path-independent total (physics); a right action of a monoid, applied step by step (algebra).
    Mathlib: `Finset.sum_range_sub`, `Finset.prod_range_div`.
    Was: yield end equal start composed with chain of steps (renamed on review, Dec 24, 2026: the fact is about the
    aggregate, not the links); stated for a chain on dial k until Dec 27, 2026, with the start written on the right. -/
theorem yield_end_equal_start_composed_with_aggregate_of_steps [Std.LawfulIdentity op e] (d g : Nat → A) :
    ∀ m, (∀ i, i < m → op (g i) (d i) = g (i + 1)) → op (g 0) (Chain.mk op e ((List.range m).map d)).aggregate = g m := fun m h => by
  rw [yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining (op := op) (e := e) (fun _ => e) d g m
    fun i hi => (h i hi).trans (Std.LawfulLeftIdentity.left_id _).symm, aggregate_map_identity_of_any_operation]
  exact Std.LawfulLeftIdentity.left_id _

/-- **A running fold is an aggregate**: a value that starts at the unit and composes one more link at the end is the
    aggregate of the links so far. Collapse with the running value as the places and the links as the steps.
    On dial k: op := circK k, e := 0; name the two by hand where nothing else in the proof says which operation it is. -/
theorem running_fold_eq_aggregate [Std.LawfulIdentity op e] (f g : Nat → A) (start : f 0 = e) (link : ∀ n, f (n + 1) = op (f n) (g n))
    (n : Nat) : f n = (Chain.mk op e ((List.range n).map g)).aggregate := by
  have c := yield_end_equal_start_composed_with_aggregate_of_steps (e := e) g f n fun i _ => (link i).symm
  rw [start, Std.LawfulLeftIdentity.left_id (op := op)] at c; exact c.symm

/-- **A correction that comes back to its start adds nothing round a loop**: the closed-loop setting of yield end equal
    start composed with aggregate of steps, for any operation that regroup covers.
    Plain words: change every step of a walk by the change in some reading; if the reading ends where it began, the
    whole walk comes to the same thing.
    Formal: t i = op (s i) (d i) with op (r i) (d i) = r (i + 1) for i < m, r m = r 0, and composing with r 0 can be
    cancelled; then the aggregate of t is the aggregate of s. No undo is asked for, so whole numbers will do.
    The ladder (intertwine) with the readings r as rungs. Order must not matter here, since each reading has to pass its link
    and r 0 the whole loop. Where it does matter, the loop is conjugated instead (page 9.2.5.9.2).
    On dial k: op := circK k, e := 0. Dial 0 on sums is `CircleOp.E.rsum_eq_of_closed_loop`, used for winding
    numbers (pages 9.2.5.1 and 9.2.5.2).
    Standard terms: an exact term integrates to zero round a closed loop (calculus, physics); a gauge change (physics);
    a coboundary sums to zero over a cycle (topology).
    Was: chain_eq_of_closed_loop (renamed on review, Dec 23, 2026).
    Was: yield chain equal by closed loop of corrections (renamed on review, Dec 24, 2026: the fact is about the
    aggregate, not the links); stated on dial k until Dec 27, 2026. -/
theorem yield_aggregate_equal_by_closed_loop_of_corrections [Std.Commutative op] [Std.LawfulIdentity op e] (s t d r : Nat → A) (m : Nat)
    (step : ∀ i, i < m → t i = op (s i) (d i)) (move : ∀ i, i < m → op (r i) (d i) = r (i + 1)) (closed : r m = r 0)
    (start_cancels : ∀ a b, op (r 0) a = op (r 0) b → a = b) :
    (Chain.mk op e ((List.range m).map t)).aggregate = (Chain.mk op e ((List.range m).map s)).aggregate :=
  aggregate_eq_of_links_intertwined_of_start_commutes s t r m (fun i hi => by
      rw [step i hi, ← Std.Associative.assoc (op := op), Std.Commutative.comm (op := op) (r i), Std.Associative.assoc (op := op), move i hi])
    closed (Std.Commutative.comm _ _) start_cancels

end Collapse

section Chain
variable {R : Type} [CommSemiring R]

/-! ### Regroup on a dial -/

/-- **append**: the aggregate of two joined lists is the composition of their aggregates: cut a chain anywhere. The brackets half of
    yield aggregate equal by regrouped composition, read off the general `foldr_append_of_assoc`. -/
theorem Borrowed.aggregate_append (k : R) (l l' : List R) : (chain k (l ++ l')).aggregate = circK k (chain k l).aggregate (chain k l').aggregate :=
  foldr_append_of_assoc (circK k) 0 (circK_assoc k) (zero_circK k) l l'

/-- An aggregate does not see order: any reshuffle of the links has the same one (dial k). The order half of yield aggregate equal by
    regrouped composition, read off the general `foldr_eq_of_perm`. Dial 1 is `CircleOp.foldCirc_perm`. Mathlib:
    `List.Perm.prod_eq`. -/
theorem LevelSets.aggregate_perm (k : R) {l l' : List R} (h : l.Perm l') : (chain k l).aggregate = (chain k l').aggregate :=
  foldr_eq_of_perm (circK k) 0 (circK_assoc k) (circK_comm k) h

/-- The aggregate of a list of zeros is zero: the property "is 0" carried along the chain. -/
theorem LevelSets.aggregate_map_zero (k : R) {α : Type} (xs : List α) : (chain k (xs.map fun _ => (0 : R))).aggregate = 0 :=
  yield_aggregate_relation_by_stepwise_relation
    (CompositionCompatibleRelation.ofProperty (op := circK k) (fun r : R => r = 0) rfl fun a b ha hb => by rw [ha, hb, circK_zero])
    (fun _ => (0 : R)) (fun _ => ()) xs fun _ _ => rfl

/-! ### Private sums and folds, read as aggregates

Two shapes cover the running totals and list totals that pages define for themselves: one more link at the end (counted by
a whole number) and one more link in front (read off a list). A page ties its own total to the aggregate in one line with
these, and every fact about aggregates then reads on it. -/

/-- A running sum is the aggregate of its terms on dial 0. -/
theorem running_sum_eq_aggregate (f g : Nat → R) (start : f 0 = 0) (link : ∀ n, f (n + 1) = f n + g n) :
    ∀ n, f n = (chain 0 ((List.range n).map g)).aggregate :=
  running_fold_eq_aggregate (op := circK 0) (e := 0) f g start fun n => (link n).trans (circK_weight_zero _ _).symm

/-- **A fold along a list is an aggregate**: a function of lists that is 0 on the empty list and composes the front
    element's link onto the rest is the aggregate of the links. -/
theorem list_fold_eq_aggregate {k : R} {α : Type} (f : List α → R) (g : α → R) (empty : f [] = 0)
    (link : ∀ a l, f (a :: l) = circK k (g a) (f l)) : ∀ l, f l = (chain k (l.map g)).aggregate :=
  list_fold_eq_aggregate_of_any_operation f g empty link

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
  have c := LevelSets.aggregate_map_compose (op := circK 0) (e := 0) xs f g
  simp only [circK_weight_zero] at c; exact c.symm

/-- **A common factor goes through a chain**, and moves the dial: s times the aggregate on dial k is the aggregate of s
    times each link on the dial k' with k'·s = k. The map setting of carry, with `CircleOp.circK_rescale` as the one step.
    Settings: dial 0 to dial 0, a common factor comes out of a sum; s = −1 from dial −1 to dial 1, "at least one of" read
    as the operation on the negatives. -/
theorem aggregate_map_rescale {k k' s : R} (h : k' * s = k) {α : Type} (xs : List α) (f : α → R) :
    s * (chain k (xs.map f)).aggregate = (chain k' (xs.map fun x => s * f x)).aggregate := by
  have c := map_aggregate_of_any_operation (op := circK k) (e := 0) (op' := circK k') (e' := 0) (fun a => s * a) (Semiring.mul_zero s)
    (fun a b => circK_rescale k k' s a b h) (xs.map f)
  rw [List.map_map] at c; exact c

/-! ### Sums and products of a list -/

/-- A map that keeps adding goes through a sum. -/
theorem map_sumL {S : Type} [CommSemiring S] (f : R → S) (zero : f 0 = 0) (add : ∀ a b, f (a + b) = f a + f b) (l : List R) :
    f (sumL l) = sumL (l.map f) := by
  rw [← aggregate_zero_eq_sumL, ← aggregate_zero_eq_sumL]
  exact map_aggregate_of_any_operation f zero (fun a b => by rw [circK_weight_zero, circK_weight_zero, add]) l

/-- A map that keeps multiplying goes through a product. -/
theorem map_prodL {S : Type} [CommSemiring S] (f : R → S) (one : f 1 = 1) (mul : ∀ a b, f (a * b) = f a * f b) (l : List R) :
    f (prodL l) = prodL (l.map f) := by
  rw [← aggregate_mul_eq_prodL, ← aggregate_mul_eq_prodL]
  exact map_aggregate_of_any_operation f one mul l

/-- Core Lean's list sum is this sum. Plain words: adding a list up from the right, under either name, gives the same. Formal: `l.sum = sumL l`. -/
theorem sum_eq_sumL : ∀ l : List R, l.sum = sumL l
  | [] => List.sum_nil
  | a :: l => List.sum_cons.trans (congrArg (a + ·) (sum_eq_sumL l))

theorem sumL_map_add {α : Type} (f g : α → R) (l : List α) :
    sumL (l.map fun x => f x + g x) = sumL (l.map f) + sumL (l.map g) := by
  simp only [← aggregate_zero_eq_sumL]; exact aggregate_zero_map_add l f g

theorem sumL_map_mul {α : Type} (c : R) (f : α → R) (l : List α) : sumL (l.map fun x => c * f x) = c * sumL (l.map f) := by
  simp only [← aggregate_zero_eq_sumL]; exact (aggregate_map_rescale (Semiring.zero_mul c) l f).symm

theorem sumL_map_zero {α : Type} (l : List α) : sumL (l.map fun _ => (0 : R)) = 0 :=
  (aggregate_zero_eq_sumL _).symm.trans (LevelSets.aggregate_map_zero 0 l)

/-- A product cut in two. -/
theorem prodL_append (l l' : List R) : prodL (l ++ l') = prodL l * prodL l' := by
  simp only [← aggregate_mul_eq_prodL]; exact foldr_append_of_assoc (· * ·) 1 Semiring.mul_assoc Semiring.one_mul l l'

/-- Two products over the same points multiply point by point: the regroup setting `LevelSets.aggregate_map_compose` for
    multiplying. -/
theorem prodL_map_mul {α : Type} (f g : α → R) (l : List α) :
    prodL (l.map fun x => f x * g x) = prodL (l.map f) * prodL (l.map g) := by
  simp only [← aggregate_mul_eq_prodL]; exact (LevelSets.aggregate_map_compose l f g).symm

/-- A product of n equal factors is a power. -/
theorem prodL_replicate (a : R) : ∀ n : Nat, prodL (List.replicate n a) = a ^ n
  | 0 => (Semiring.pow_zero a).symm
  | n + 1 => by rw [List.replicate_succ, Semiring.pow_succ, ← prodL_replicate a n]; exact CommSemiring.mul_comm _ _

/-- One factor 0 makes the product 0. -/
theorem prodL_eq_zero_of_mem {l : List R} (h : (0 : R) ∈ l) : prodL l = 0 := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  rw [prodL_append]; show _ * (0 * _) = 0; rw [Semiring.zero_mul, Semiring.mul_zero]

/-- A product with one more factor in front is a product of a list: the reading of a page's own recursion. -/
theorem list_product_eq_prodL {α : Type} (f : List α → R) (g : α → R) (empty : f [] = 1) (link : ∀ a l, f (a :: l) = g a * f l)
    (l : List α) : f l = prodL (l.map g) :=
  (list_fold_eq_aggregate_of_any_operation f g empty link l).trans (aggregate_mul_eq_prodL _)

/-- A map that keeps multiplying goes through a power. -/
theorem map_pow {S : Type} [CommSemiring S] (f : R → S) (one : f 1 = 1) (mul : ∀ a b, f (a * b) = f a * f b) (a : R) (n : Nat) :
    f (a ^ n) = f a ^ n := by
  have copies {T : Type} [CommSemiring T] (b : T) : b ^ n = prodL ((List.range n).map fun _ => b) := by
    rw [List.map_const', List.length_range, prodL_replicate]
  rw [copies a, map_prodL f one mul, List.map_map, copies (f a)]; rfl

/-- A common factor on the right comes out of a sum. -/
theorem sumL_map_mul_right {α : Type} (f : α → R) (c : R) (l : List α) : sumL (l.map fun x => f x * c) = sumL (l.map f) * c := by
  rw [show (fun x => f x * c) = fun x => c * f x from funext fun x => CommSemiring.mul_comm _ _, sumL_map_mul, CommSemiring.mul_comm]

attribute [local instance] Semiring.natCast in
/-- Adding 1 for every member counts the list. -/
theorem sumL_map_one {α : Type} (l : List α) : sumL (l.map fun _ => (1 : R)) = (l.length : R) :=
  (aggregate_zero_eq_sumL _).symm.trans (list_sum_eq_aggregate (fun l : List α => (l.length : R)) (fun _ => 1) Semiring.natCast_zero
    (fun _ l => (Semiring.natCast_succ l.length).trans (Semiring.add_comm _ _)) l).symm

/-- **A table adds up the same by rows and by columns**: regroup on dial 0, read on a rectangle of numbers. -/
theorem sumL_swap {α β : Type} (F : α → β → R) (xs : List α) (ys : List β) :
    sumL (xs.map fun x => sumL (ys.map fun y => F x y)) = sumL (ys.map fun y => sumL (xs.map fun x => F x y)) := by
  rw [← aggregate_zero_eq_sumL]
  exact (list_sum_eq_aggregate (fun xs => sumL (ys.map fun y => sumL (xs.map fun x => F x y))) (fun x => sumL (ys.map fun y => F x y))
    (sumL_map_zero ys) (fun x xs => sumL_map_add (F x) (fun y => sumL (xs.map fun x => F x y)) ys) xs).symm

/-- A product with one more factor at the end is a product over 0, …, n − 1: the reading of a page's own recursion.
    The multiplying setting of `running_fold_eq_aggregate`. -/
theorem running_product_eq_prodL (f g : Nat → R) (start : f 0 = 1) (link : ∀ n, f (n + 1) = f n * g n) :
    ∀ n, f n = prodL ((List.range n).map g) := fun n => by
  rw [← aggregate_mul_eq_prodL]; exact running_fold_eq_aggregate f g start link n

/-- What every factor has, and multiplying keeps, the product has: carry, for multiplying. -/
theorem prodL_property (P : R → Prop) (one : P 1) (mul : ∀ a b, P a → P b → P (a * b)) (l : List R) (h : ∀ x ∈ l, P x) :
    P (prodL l) := by
  rw [← aggregate_mul_eq_prodL]; exact aggregate_property_of_any_operation P one mul l h

/-- **A product is 0 only if a factor is**, wherever two numbers that are not 0 never multiply to 0: carry, with the
    property "if this is 0, there is a 0 in the list". -/
theorem mem_of_prodL_eq_zero (one : (1 : R) ≠ 0) (split : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) {l : List R} (h : prodL l = 0) :
    (0 : R) ∈ l :=
  prodL_property (fun x => x = 0 → (0 : R) ∈ l) (fun e => absurd e one) (fun a b ha hb e => (split a b e).elim ha hb) l
    (fun _ hx e => e ▸ hx) h

/-! ### Copies of one link

A power on a dial is a chain of equal links (`CircleOp.aggregate_replicate_eq_wpow`), so the rules for powers are regroup on
that chain. -/

/-- m copies, then n more. Standard term: the addition rule for exponents. -/
theorem wpow_add_copies (k a : R) (m n : Nat) : wpow k a (m + n) = circK k (wpow k a m) (wpow k a n) := by
  simp only [← aggregate_replicate_eq_wpow]; rw [← List.replicate_append_replicate, Borrowed.aggregate_append]

/-- n copies of m copies. Standard term: a power of a power. -/
theorem wpow_mul_copies (k a : R) (m n : Nat) : wpow k a (m * n) = wpow k (wpow k a m) n :=
  (running_fold_eq_aggregate (fun n => wpow k a (m * n)) (fun _ => wpow k a m) rfl (fun n => wpow_add_copies k a (m * n) m) n).trans
    (running_fold_eq_aggregate (wpow k (wpow k a m)) _ rfl (fun _ => rfl) n).symm

/-- Copies of a composition are the copies composed: `LevelSets.aggregate_map_compose` on equal links. Standard term: a
    power of a product. -/
theorem wpow_of_composition (k a b : R) (n : Nat) : wpow k (circK k a b) n = circK k (wpow k a n) (wpow k b n) := by
  have copies (c : R) : wpow k c n = (chain k ((List.range n).map fun _ => c)).aggregate :=
    running_fold_eq_aggregate (wpow k c) _ rfl (fun _ => rfl) n
  rw [copies, copies, copies, LevelSets.aggregate_map_compose (op := circK k) (e := 0)]

attribute [local instance] Semiring.natCast in
/-- On dial 0, n copies of a add up to n·a. -/
theorem wpow_on_dial_zero (a : R) (n : Nat) : wpow 0 a n = (n : R) * a :=
  (running_sum_eq_aggregate (wpow 0 a) (fun _ => a) rfl (fun _ => circK_weight_zero _ _) n).trans
    (running_sum_eq_aggregate (fun n : Nat => (n : R) * a) _ (by rw [Semiring.natCast_zero, Semiring.zero_mul])
      (fun n => by rw [Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul]) n).symm

/-- Copies of 0 change nothing. -/
theorem wpow_of_zero (k : R) (n : Nat) : wpow k 0 n = 0 :=
  (running_fold_eq_aggregate (wpow k 0) (fun _ => 0) rfl (fun _ => rfl) n).trans (LevelSets.aggregate_map_zero k _)

/-! ### Repeated steps, and sums that telescope

Two readings of collapse that running totals ask for again and again. The first walks with the same step every time, so
only the number of steps counts. The second walks with steps that are the rises of something, so only its two ends count. -/

/-- **The same step n times multiplies the slope by a power**: if each place is the one before composed with h, then
    1 + k·f n = (1 + k·f 0)·(1 + k·h)ⁿ. Plain words: compound growth, on any dial. Shape: a climb whose every stretch is
    the same.
    Settings: h = 1 on dial q − 1, where f n = 1 + q + ⋯ + q^(n−1) and the slope is qⁿ; h = 1 on dial 1, where f n + 1 = 2ⁿ.
    Standard terms: a geometric progression; compound interest. -/
theorem slope_after_repeated_step {k h : R} (f : Nat → R) (link : ∀ n, f (n + 1) = circK k (f n) h) (n : Nat) :
    1 + k * f n = (1 + k * f 0) * (1 + k * h) ^ n := by
  have c := yield_end_equal_start_composed_with_aggregate_of_steps (op := circK k) (e := 0) (fun _ => h) f n fun i _ => (link i).symm
  rw [show (List.range n).map (fun _ => h) = List.replicate n h by rw [List.map_const', List.length_range],
    aggregate_replicate_eq_wpow] at c
  rw [← c, slope_of_circK_equal_product_of_slopes, slope_of_circK_power_equal_power_of_slope]

/-- **A running sum telescopes** when its steps, scaled by c, are the rises of g: c·f n + g 0 = g n. Plain words: add up the
    rises and only the two ends are left. Collapse on dial 0, with the factor c taken through the chain.
    Settings: c = 1 − x with g n = −xⁿ gives the geometric total; c = 1 with g n = n² says that the odd numbers add to the squares.
    Standard terms: telescoping sum. No subtraction is used, so it holds for whole numbers. -/
theorem running_sum_telescopes (c : R) (f d g : Nat → R) (start : f 0 = 0) (link : ∀ n, f (n + 1) = f n + d n)
    (rise : ∀ n, c * d n + g n = g (n + 1)) (n : Nat) : c * f n + g 0 = g n := by
  have e := yield_end_equal_start_composed_with_aggregate_of_steps (op := circK 0) (e := 0) (fun i => c * d i) g n
    fun i _ => (circK_weight_zero _ _).trans ((Semiring.add_comm _ _).trans (rise i))
  rw [← aggregate_map_rescale (Semiring.zero_mul c), ← running_sum_eq_aggregate f d start link, circK_weight_zero] at e
  exact (Semiring.add_comm _ _).trans e

end Chain

section Examples

-- Regroup, dial 2: compose [1, 2] and [3], then compose the results.
example : (chain (2 : Int) [3, 1, 2]).aggregate = (chain 2 [(chain 2 [1, 2]).aggregate, (chain 2 [3]).aggregate]).aggregate :=
  yield_aggregate_equal_by_regrouped_composition (blocks := [[1, 2], [3]]) (by decide)

-- Regroup, multiplying: 2 · 3 · 4 is (4 · 2) · 3.
example : (Chain.mk (· * ·) (1 : Int) [2, 3, 4]).aggregate
    = (Chain.mk (· * ·) 1 [(Chain.mk (· * ·) 1 [4, 2]).aggregate, (Chain.mk (· * ·) 1 [3]).aggregate]).aggregate :=
  yield_aggregate_equal_by_regrouped_composition (blocks := [[4, 2], [3]]) (by decide)

-- Collapse, dial 1 (growth): 1 → 3 → 7 by steps 1 and 1, since 1 ∘₁ 1 = 3 and 1 ∘₁ 3 = 7.
example : circK (1 : Int) 1 (chain 1 ((List.range 2).map fun _ => 1)).aggregate = 7 :=
  yield_end_equal_start_composed_with_aggregate_of_steps (fun _ => 1) (fun i => [1, 3, 7].getD i 0) 2 (by decide)

-- Collapse where order matters, joining lists: from [7] to [7, 0] to [7, 0, 1] by adding [0], then [1].
example : [7] ++ (Chain.mk (· ++ ·) [] ((List.range 2).map fun i => [i])).aggregate = [7, 0, 1] :=
  yield_end_equal_start_composed_with_aggregate_of_steps (op := fun l l' : List Nat => l ++ l') (fun i => [i])
    (fun i => [[7], [7, 0], [7, 0, 1]].getD i []) 2 (by decide)

end Examples

end Moves
