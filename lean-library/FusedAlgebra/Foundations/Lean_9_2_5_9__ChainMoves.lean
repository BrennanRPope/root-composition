/-
  FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves: the core of the proof language, three moves on a chain (tree 9.2.5.9)
  ====================================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/README.md. Core Lean 4 only (no mathlib, no `sorry`, no
  real numbers, no choice).

  The proof language rests on the expression language: the expression language says what can be built, and each core
  move is a fact about something built with it. The thing built here is the chain, x₁ ∘ₖ x₂ ∘ₖ … ∘ₖ xₙ on any dial
  (`CircleOp.chain`, defined once on page 0.1's file). Three moves say all there is to say about walking along one:

    working name   move                                                     says
    regroup        yield chain equal by regrouped composition               the same links, cut, nested or reordered:
                                                                            the same total
    carry          yield chain relation by stepwise relation                what holds for every link, and is kept by one
                                                                            composition, holds for the whole chain
    collapse       yield end equal start composed with chain of steps       steps that lead from place to place compose
                                                                            to one step from the first place to the last

  Every other fact about a chain in the library is one of these with its settings filled in (a recipe), so the walk
  along the list is done here and nowhere else.

  Known mathematics, all of it: regroup is `List.prod_flatten` with `List.Perm.prod_eq`, carry is `List.rel_foldr` (a
  logical relation, or a submonoid of a product), collapse is the telescoping sum (`Finset.sum_range_sub`). What is
  ours is stating them once for the operation on any dial and building the rest of the language on them.
-/

import FusedAlgebra.Lean_0_1__Base

namespace Moves

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. Carry -/

/-- **CompatibleRelation**: a relation that an operation keeps.
    Plain words: a way of pairing things on one side with things on the other that survives composing: pair the two
    nothings, and if a goes with b and a' goes with b', then a composed with a' goes with b composed with b'.
    Formal: a relation `rel` between A and B with rel e e' and closed under (op, op'), for operations op on A and op'
    on B with starting values e and e'; no other property of either operation is asked for.
    Standard terms: a compatible relation, a submonoid of the product A × B (algebra); a logical relation, a loop
    invariant relating two runs (computer science); a simulation (systems).
    Settings: a map that turns op into op' (`ofMap`); a property that op keeps (`ofProperty`); a yes-or-no test that
    passes when one part does (`ofTest`); a bound on every dial (`Moves.Borrowed.boundOnDial`, page 9.2.5.1); a size
    bound (`Moves.Shortcuts.sizeAtMostLink`, page 9.2.5). -/
structure CompatibleRelation {A B : Type} (op : A → A → A) (e : A) (op' : B → B → B) (e' : B) where
  /-- Which things go together. -/
  rel : A → B → Prop
  /-- The two starting values go together. -/
  identity : rel e e'
  /-- Composing keeps the pairing. -/
  composition : ∀ {a b a' b'}, rel a b → rel a' b' → rel (op a a') (op' b b')

namespace CompatibleRelation
variable {A B : Type} {op : A → A → A} {e : A} {op' : B → B → B} {e' : B}

/-- A map that turns one operation into the other and the identity into the identity: a goes with its image. Standard
    terms: monoid homomorphism (algebra; Mathlib `MonoidHom`). -/
def ofMap (f : A → B) (identity : f e = e') (composition : ∀ a a', f (op a a') = op' (f a) (f a')) :
    CompatibleRelation op e op' e' where
  rel a b := f a = b
  identity := identity
  composition h h' := by rw [composition, h, h']

/-- A property that the operation keeps: nothing is on the other side. Standard terms: a submonoid (algebra; Mathlib
    `Submonoid`); an invariant (computer science); a `CHECK` constraint (SQL). -/
def ofProperty (P : A → Prop) (identity : P e) (composition : ∀ a a', P a → P a' → P (op a a')) :
    CompatibleRelation op e (fun _ _ : Unit => ()) () where
  rel a _ := P a
  identity := identity
  composition h h' := composition _ _ h h'

/-- A yes-or-no test that a composite passes exactly when one of its two parts does. Standard terms: a prime ideal's
    membership test, as "a product is 0" (algebra); `ANY`, `EXISTS` (SQL). -/
def ofTest (P : A → Prop) (identity : ¬ P e) (composition : ∀ a a', P (op a a') ↔ P a ∨ P a') :
    CompatibleRelation op e Or False where
  rel a p := P a ↔ p
  identity := iff_false_intro identity
  composition h h' := by rw [composition, h, h']

/-- **The walk along a list, for any two operations**: a relation that composing keeps, true of every pair of links, is
    true of the two totals. Carry, below, is this on a chain; the record of a chain of steps (page 9.2.5.9.1) composes by
    an operation that sees order, so it reads this form. Known: Mathlib `List.rel_foldr`. -/
theorem fold (C : CompatibleRelation op e op' e') {α : Type} (f : α → A) (g : α → B) :
    ∀ xs : List α, (∀ x ∈ xs, C.rel (f x) (g x)) → C.rel ((xs.map f).foldr op e) ((xs.map g).foldr op' e')
  | [], _ => C.identity
  | x :: xs, h => C.composition (h x (List.mem_cons_self ..))
      (fold C f g xs fun y hy => h y (List.mem_cons_of_mem x hy))

end CompatibleRelation

section Chain
variable {R : Type} [CommSemiring R]

/-- **yield chain relation by stepwise relation** (working name: carry; a flow move, the one walk along a chain).
    Plain words: if something is true of every link, and composing two things keeps it true, then it is true of the
    whole chain.
    Formal: for a relation C kept by ∘ₖ on one side and any operation op' on the other (`CompatibleRelation`), if
    C.rel (f x) (g x) for every x in xs, then C.rel (chain k of f over xs) (the fold of op' over g). No property of
    either operation is used, not even that brackets don't matter.
    A flow move: `CompatibleRelation.fold`, the walk along a list for any two operations, read on a chain.
    Shape: two chains drawn side by side, link under link; a rung joins each pair, so a rung joins the two totals.
    Settings of the relation:
    - a map through a chain (`map_chain`): the affine map of a chain is the composition of its links' affine maps
      (`Moves.Borrowed.fuse`), the slope of a chain is the product of its links' slopes
      (`Moves.Borrowed.stretch_chain`);
    - a kept property (`Moves.Borrowed.guard_fold`): a slope above zero, off the wall, a chance staying in [0, 1];
    - a test (`Moves.Veneer.probe`): a chain lands on the wall exactly when a link does (yield zero product property
      of chain);
    - a bound (yield chain bound by stepwise bound; a size bound, `Moves.Shortcuts.chain_bound_by_links`).
    Standard terms: induction along a list, the fundamental lemma of logical relations (computer science); comparison
    of sums and products term by term (analysis); pushing a function or a filter through an aggregate (SQL).
    Mathlib: `List.rel_foldr`; with a map, `map_list_prod`; with a property, `Submonoid.list_prod_mem`. -/
theorem yield_chain_relation_by_stepwise_relation {k : R} {S : Type} {op' : S → S → S} {e' : S}
    (C : CompatibleRelation (circK k) 0 op' e') {α : Type} (f : α → R) (g : α → S) (xs : List α)
    (h : ∀ x ∈ xs, C.rel (f x) (g x)) : C.rel (chain k (xs.map f)) ((xs.map g).foldr op' e') :=
  C.fold f g xs h

/-- **A map goes through a chain**: the map setting of yield chain relation by stepwise relation. If f turns ∘ₖ into
    op' and 0 into e', the image of a chain is the fold of the images. -/
theorem map_chain {k : R} {S : Type} {op' : S → S → S} {e' : S} (f : R → S) (identity : f 0 = e')
    (composition : ∀ a b, f (circK k a b) = op' (f a) (f b)) (l : List R) : f (chain k l) = (l.map f).foldr op' e' := by
  have c := yield_chain_relation_by_stepwise_relation (.ofMap f identity composition) (fun a => a) f l fun _ _ => rfl
  rwa [List.map_id'] at c

/-! ## 2. Regroup -/

theorem Borrowed.zero_compose (k a : R) : circK k 0 a = a := (circK_comm k 0 a).trans (circK_zero k a)

/-- **fold**: the chain of two joined lists is the composition of their chains: cut anywhere. The brackets half of
    yield chain equal by regrouped composition, read off the general `foldr_append_of_assoc`. -/
theorem Borrowed.fold_append (k : R) (l l' : List R) : chain k (l ++ l') = circK k (chain k l) (chain k l') :=
  foldr_append_of_assoc (circK k) 0 (circK_assoc k) (Borrowed.zero_compose k) l l'

/-- A chain does not see order: any reshuffle has the same total (dial k). The order half of yield chain equal by
    regrouped composition, read off the general `foldr_eq_of_perm`. Dial 1 is `CircleOp.foldCirc_perm`. Mathlib:
    `List.Perm.prod_eq`. -/
theorem LevelSets.chain_perm (k : R) {l l' : List R} (h : l.Perm l') : chain k l = chain k l' :=
  foldr_eq_of_perm (circK k) 0 (circK_assoc k) (circK_comm k) h

/-- Totals go with the lists they total, and joining lists goes with composing totals (`Borrowed.fold_append`): the
    relation that carries nested chains onto one flat chain. -/
def totalOfList (k : R) : CompatibleRelation (circK k) 0 (fun l l' : List R => l ++ l') [] where
  rel r l := r = chain k l
  identity := rfl
  composition h h' := by rw [h, h', Borrowed.fold_append]

/-- **yield chain equal by regrouped composition** (working name: regroup; a flow move).
    Plain words: cut a chain into blocks any way you like, in any order, total each block, then total the totals: the
    answer is the same.
    Formal: if l is a reordering of the blocks run together, chain k l = chain k (the blocks' chains), on any dial k.
    A flow move: freedom of order (`LevelSets.chain_perm`), then yield chain relation by stepwise relation along the
    blocks with the relation "r is the total of this list" (`totalOfList`).
    Shape: draw rings round the links; each ring closes to one link, and the chain of rings has the same total.
    Settings: two blocks, l ++ l' (`Borrowed.fold_append`, `Veneer.cut`, `Veneer.cut_while`); a list of lists
    (`Veneer.unnest_blocks`, `Veneer.unnest_fold`); one block per level set (yield chain equal by levelwise
    composition); blocks of two, one from each of two chains (`LevelSets.chain_map_compose`); one block per link,
    which is plain reordering.
    Standard terms: generalized associativity and commutativity (algebra); `SUM` over a `GROUP BY` subquery (SQL);
    map-reduce with a combiner (computer science); rearranging a finite sum, summing by blocks (analysis).
    Mathlib: `List.prod_flatten`, `List.Perm.prod_eq`. -/
theorem yield_chain_equal_by_regrouped_composition (k : R) {l : List R} {blocks : List (List R)}
    (h : l.Perm blocks.flatten) : chain k l = chain k (blocks.map (chain k)) := by
  have c := yield_chain_relation_by_stepwise_relation (totalOfList k) (chain k) (fun b => b) blocks fun _ _ => rfl
  have flat := List.foldr_append_eq_append (l := blocks) (f := fun b => b) (l' := [])
  rw [List.map_id', List.append_nil] at flat
  rw [List.map_id', flat] at c
  rw [LevelSets.chain_perm k h]; exact c.symm

/-- Two values at every point, listed one after the other or in pairs: the same values. -/
theorem map_append_map_perm_pairs {α β : Type} (f g : α → β) :
    ∀ xs : List α, (xs.map f ++ xs.map g).Perm (xs.map fun x => [f x, g x]).flatten
  | [] => .refl _
  | _ :: xs => (List.perm_middle.trans ((map_append_map_perm_pairs f g xs).cons _)).cons _

/-- Composing two chains over the same points is the chain of the pointwise composites:
    (chain of f) ∘ₖ (chain of g) = chain of (f ∘ₖ g). The blocks-of-two setting of yield chain equal by regrouped
    composition. -/
theorem LevelSets.chain_map_compose (k : R) {α : Type} (xs : List α) (f g : α → R) :
    circK k (chain k (xs.map f)) (chain k (xs.map g)) = chain k (xs.map fun x => circK k (f x) (g x)) := by
  rw [← Borrowed.fold_append, yield_chain_equal_by_regrouped_composition k (map_append_map_perm_pairs f g xs),
    List.map_map]
  exact congrArg (chain k) (List.map_congr_left fun _ _ => congrArg (circK k _) (circK_zero k _))

/-- The chain of a list of zeros is zero: the property "is 0" carried along the chain. -/
theorem LevelSets.chain_map_zero (k : R) {α : Type} (xs : List α) : chain k (xs.map fun _ => (0 : R)) = 0 :=
  yield_chain_relation_by_stepwise_relation
    (CompatibleRelation.ofProperty (op := circK k) (fun r : R => r = 0) rfl fun a b ha hb => by rw [ha, hb, circK_zero])
    (fun _ => (0 : R)) (fun _ => ()) xs fun _ _ => rfl

/-! ## 3. Collapse -/

/-- **yield end equal start composed with chain of steps** (working name: collapse).
    Plain words: if each step takes you from one place to the next, then all the steps together take you from the first
    place to the last, and the places in between drop out.
    Formal: if d i ∘ₖ g i = g (i + 1) for every i < m, then (chain k of d 0, …, d (m − 1)) ∘ₖ g 0 = g m, on any dial k.
    No undo is needed: the steps are given, not worked out by taking places apart.
    Shape: a staircase; the climb from bottom to top is the first height composed with every rise.
    Settings: dial 0 in a ring with d i = g (i + 1) − g i, where it reads g 0 + Σ (g (i + 1) − g i) = g m
    (`CircleOp.E.rsum_telescope`); dial 1, growth rates between readings, which compound to the whole growth; a walk
    that ends where it began (`chain_eq_of_closed_loop`).
    Standard terms: a telescoping sum or product, the discrete fundamental theorem of calculus (analysis); the sum of
    `x − LAG(x)` is last minus first (SQL); prefix sums (computer science); a path-independent total (physics).
    Mathlib: `Finset.sum_range_sub`, `Finset.prod_range_div`. -/
theorem yield_end_equal_start_composed_with_chain_of_steps (k : R) (d g : Nat → R) :
    ∀ m, (∀ i, i < m → circK k (d i) (g i) = g (i + 1)) → circK k (chain k ((List.range m).map d)) (g 0) = g m
  | 0, _ => Borrowed.zero_compose k (g 0)
  | m + 1, h => by
    rw [List.range_succ, List.map_append, Borrowed.fold_append]
    show circK k (circK k (chain k ((List.range m).map d)) (circK k (d m) 0)) (g 0) = g (m + 1)
    rw [circK_zero, circK_comm k (chain k ((List.range m).map d)), circK_assoc,
      yield_end_equal_start_composed_with_chain_of_steps k d g m fun i hi => h i (Nat.lt_succ_of_lt hi)]
    exact h m (Nat.lt_succ_self m)

/-- **A correction that comes back to its start adds nothing round a loop**: the closed-loop setting of yield end equal
    start composed with chain of steps, on any dial.
    Plain words: change every step of a walk by the change in some reading; if the reading ends where it began, the
    whole walk is unchanged.
    Formal: t i = s i ∘ₖ d i with d i ∘ₖ r i = r (i + 1) for i < m, r m = r 0, and r 0 has an undo u (r 0 ∘ₖ u = 0);
    then the chain of t is the chain of s.
    Regroup pairs the steps with the corrections (`LevelSets.chain_map_compose`), collapse closes the corrections'
    chain, and the undo reads it as 0. Dial 0 on sums is `CircleOp.E.rsum_eq_of_closed_loop`, used for winding
    numbers (pages 9.2.5.1 and 9.2.5.2).
    Standard terms: an exact term integrates to zero round a closed loop (calculus, physics); a gauge change (physics);
    a coboundary sums to zero over a cycle (topology). -/
theorem chain_eq_of_closed_loop (k : R) (s t d r : Nat → R) (m : Nat) (step : ∀ i, i < m → t i = circK k (s i) (d i))
    (move : ∀ i, i < m → circK k (d i) (r i) = r (i + 1)) (closed : r m = r 0) {u : R} (undo : circK k (r 0) u = 0) :
    chain k ((List.range m).map t) = chain k ((List.range m).map s) := by
  have c := yield_end_equal_start_composed_with_chain_of_steps k d r m move
  have z : chain k ((List.range m).map d) = 0 := by
    rw [← circK_zero k (chain k _), ← undo, ← circK_assoc, c, closed, undo]
  rw [List.map_congr_left fun i hi => step i (List.mem_range.mp hi), ← LevelSets.chain_map_compose, z, circK_zero]

end Chain

section Examples

-- Regroup, dial 2: total [1, 2] and [3], then compose the totals.
example : chain (2 : Int) [3, 1, 2] = chain 2 [chain 2 [1, 2], chain 2 [3]] :=
  yield_chain_equal_by_regrouped_composition 2 (blocks := [[1, 2], [3]]) (by decide)

-- Collapse, dial 1 (growth): 1 → 3 → 7 by steps 1 and 1, since 1 ∘₁ 1 = 3 and 1 ∘₁ 3 = 7.
example : circK (1 : Int) (chain 1 ((List.range 2).map fun _ => 1)) 1 = 7 :=
  yield_end_equal_start_composed_with_chain_of_steps (1 : Int) (fun _ => 1) (fun i => [1, 3, 7].getD i 0) 2 (by decide)

end Examples

end Moves
