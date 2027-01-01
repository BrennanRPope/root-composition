/-
  FusedAlgebra.Foundations.Lean_9_2_5_9_2__Loops: what a loop keeps when order matters (tree 9.2.5.9.2)
  ======================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_2__where-order-matters/README.md. Core Lean 4 only
  (no mathlib, no `sorry`, no real numbers, no choice).

  A loop is a chain whose last place is its first. Two things about it are nobody's business: which place you start from, and
  which zero each place measures from. Both are one move, intertwine (page 9.2.5.9), so both change the aggregate in the same
  way: from a to some b with g ∘ b = a ∘ g. Where order can be ignored, that says b = a. Where it can't, b is a turned
  about by g.

    1. `aggregate_of_next_start_intertwined`: starting one link further on turns the aggregate by that link;
    2. `ClassFunction`: a reading that can't tell a ∘ b from b ∘ a. It reads one value off a loop, whatever the start
       (`ClassFunction.read_aggregate_append_comm`) and whatever the local zeros
       (`ClassFunction.read_aggregate_eq_of_links_intertwined`);
    3. nothing finer stays: two loops of undoable links are one loop seen with other local zeros exactly when their aggregates
       are intertwined (`exists_closed_rungs_iff_aggregates_intertwined`);
    4. a loop's links run from place to place and back exactly when its aggregate is the unit
       (`exists_closed_places_iff_aggregate_eq_identity`), with no undo and no commuting.

  Known mathematics: conjugacy of a product under cyclic rotation, class functions, and the holonomy of a connection on a
  circle up to gauge (flat bundles over a circle are classified by a conjugacy class; Wilson loops are its class functions).
  Ours is the arrangement: one ladder for all of it, for any operation that groups and has a unit.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix

namespace Moves

open CircleOp

set_option linter.unusedSectionVars false

section Loops
variable {A B : Type} {op : A → A → A} {e : A} [Std.Associative op]

/-! ## 1. Another start, and another zero at each place, are one move -/

/-- **Starting one link further on**: the first link, then the loop read from the next place, is the loop read from here, then
    the link that comes after it. When the links repeat with period m (d m = d 0) that is d 0 ∘ b = a ∘ d 0.
    The ladder whose rungs are the links themselves, so every small square closes by itself. -/
theorem aggregate_of_next_start_intertwined [Std.LawfulIdentity op e] (d : Nat → A) (m : Nat) :
    op (d 0) (Chain.mk op e ((List.range m).map fun i => d (i + 1))).aggregate = op (Chain.mk op e ((List.range m).map d)).aggregate (d m) :=
  yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining (op := op) (e := e) d (fun i => d (i + 1)) d m fun _ _ => rfl

/-! ## 2. What a loop keeps -/

/-- **ClassFunction**: a reading that can't tell a ∘ b from b ∘ a.
    Plain words: one number (or anything else) read off a composition, that stays the same when the two parts trade places. So
    it can be read off a loop, which has no first link.
    Formal: a map `read` from A to B with read (a ∘ b) = read (b ∘ a).
    Settings: the trace of a matrix, and of its composition on any dial; its determinant; the size of a quaternion and its
    real part; any reading at all, where order can be ignored (`ClassFunction.ofCommutative`).
    Standard terms: a class function (group theory), a trace or tracial functional (algebra, operator theory); a Wilson loop
    when read round a loop (physics); a hash of a ring buffer that ignores where the head is (computer science). -/
structure ClassFunction {A : Type} (op : A → A → A) (B : Type) where
  /-- **read**: what is read.
      Plain words: the value you take away. Formal: any function on A. -/
  read : A → B
  /-- **swap**: trading the two parts doesn't show. -/
  swap : ∀ a b, read (op a b) = read (op b a)

/-- Where order can be ignored every reading is a class function, so a loop keeps its whole aggregate. -/
def ClassFunction.ofCommutative [Std.Commutative op] (read : A → B) : ClassFunction op B := ⟨read, fun a b => congrArg read (Std.Commutative.comm a b)⟩

/-- **Any start reads the same**: cut the loop anywhere and begin with the second part. No undo is asked for. -/
theorem ClassFunction.read_aggregate_append_comm [Std.LawfulLeftIdentity op e] (f : ClassFunction op B) (l l' : List A) :
    f.read (Chain.mk op e (l ++ l')).aggregate = f.read (Chain.mk op e (l' ++ l)).aggregate :=
  have cut (a b : List A) : (Chain.mk op e (a ++ b)).aggregate = op (Chain.mk op e a).aggregate (Chain.mk op e b).aggregate :=
    foldr_append_of_assoc op e Std.Associative.assoc Std.LawfulLeftIdentity.left_id a b
  (congrArg f.read (cut l l')).trans ((f.swap _ _).trans (congrArg f.read (cut l' l)).symm)

/-- **Intertwined values read the same**, when the value between them has an undo: g ∘ b = a ∘ g gives read b = read a. -/
theorem ClassFunction.read_eq_of_intertwined [Std.LawfulIdentity op e] (f : ClassFunction op B) {a b g undo : A}
    (undo_left : op undo g = e) (undo_right : op g undo = e) (intertwined : op g b = op a g) : f.read b = f.read a :=
  calc f.read b = f.read (op undo (op a g)) := by
        rw [← intertwined, ← Std.Associative.assoc (op := op), undo_left, Std.LawfulLeftIdentity.left_id (op := op)]
    _ = f.read (op (op a g) undo) := f.swap _ _
    _ = f.read a := by rw [Std.Associative.assoc (op := op), undo_right, Std.LawfulRightIdentity.right_id (op := op)]

/-- **Any local zeros read the same round a loop**: change the zero at every place (g i at place i), so that link s i is seen
    as t i; if the zeros come back to the first one, a class function reads the same off both loops. Only the first place's
    change needs an undo. -/
theorem ClassFunction.read_aggregate_eq_of_links_intertwined [Std.LawfulIdentity op e] (f : ClassFunction op B) (s t g : Nat → A) (m : Nat)
    (links_intertwined : ∀ i, i < m → op (g i) (t i) = op (s i) (g (i + 1))) (closed : g m = g 0) {undo : A}
    (undo_left : op undo (g 0) = e) (undo_right : op (g 0) undo = e) :
    f.read (Chain.mk op e ((List.range m).map t)).aggregate = f.read (Chain.mk op e ((List.range m).map s)).aggregate :=
  f.read_eq_of_intertwined undo_left undo_right
    ((yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining s t g m links_intertwined).trans (by rw [closed]))

/-! ## 3. Nothing finer stays -/

/-- What can be cancelled link by link can be cancelled for the whole chain: the kept-property setting of carry. -/
theorem aggregate_left_cancel [Std.LawfulLeftIdentity op e] (l : List A) (links_cancel : ∀ x ∈ l, ∀ a b, op x a = op x b → a = b) {a b : A}
    (same : op (Chain.mk op e l).aggregate a = op (Chain.mk op e l).aggregate b) : a = b :=
  aggregate_property_of_any_operation (op := op) (e := e) (fun x => ∀ a b, op x a = op x b → a = b)
    (fun a b same => by rwa [Std.LawfulLeftIdentity.left_id (op := op), Std.LawfulLeftIdentity.left_id (op := op)] at same)
    (fun x y hx hy a b same => hy a b (hx _ _ (by rwa [Std.Associative.assoc (op := op), Std.Associative.assoc (op := op)] at same)))
    l links_cancel a b same

/-- **Two loops are one loop seen with other local zeros exactly when their aggregates are intertwined.**
    Plain words: the turned-about aggregate is all that a loop has. If two loops agree in it, zeros can be found at every place
    that make the one look like the other.
    Formal: let every link s i have an undo. For a given first change h there are changes g with g 0 = h = g m and
    g i ∘ t i = s i ∘ g (i + 1) for every i < m, exactly when h ∘ (the aggregate of t) = (the aggregate of s) ∘ h.
    One way is the ladder. The other builds it a rung at a time, g (i + 1) = (undo of s i) ∘ g i ∘ t i, and the ladder then
    says that the last rung is the first.
    Standard terms: two connections on a circle are gauge equivalent exactly when their holonomies are conjugate. -/
theorem exists_closed_rungs_iff_aggregates_intertwined [Std.LawfulIdentity op e] (s t undo : Nat → A) (m : Nat)
    (undo_left : ∀ i, op (undo i) (s i) = e) (undo_right : ∀ i, op (s i) (undo i) = e) (h : A) :
    (∃ g : Nat → A, g 0 = h ∧ g m = h ∧ ∀ i, i < m → op (g i) (t i) = op (s i) (g (i + 1))) ↔
      op h (Chain.mk op e ((List.range m).map t)).aggregate = op (Chain.mk op e ((List.range m).map s)).aggregate h := by
  have ladder := yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining (op := op) (e := e) s t
  constructor
  · rintro ⟨g, start, stop, links⟩
    have whole := ladder g m links
    rwa [start, stop] at whole
  · intro whole
    let g : Nat → A := Nat.rec h fun i r => op (undo i) (op r (t i))
    have links : ∀ i, i < m → op (g i) (t i) = op (s i) (g (i + 1)) := fun i _ => by
      show _ = op (s i) (op (undo i) (op (g i) (t i)))
      rw [← Std.Associative.assoc (op := op) (s i), undo_right, Std.LawfulLeftIdentity.left_id (op := op)]
    refine ⟨g, rfl, ?_, links⟩
    refine aggregate_left_cancel (op := op) (e := e) ((List.range m).map s) (fun x member a b same => ?_) ((ladder g m links).symm.trans whole)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    rw [← Std.LawfulLeftIdentity.left_id (op := op) (o := e) a, ← undo_left i, Std.Associative.assoc (op := op), same,
      ← Std.Associative.assoc (op := op), undo_left, Std.LawfulLeftIdentity.left_id (op := op)]

/-- **Steps lead back to where they began exactly when their aggregate is the unit**, order or no order.
    Plain words: if the steps of a loop are differences between places, they come to nothing, and if they come to nothing they
    are differences between places. What the aggregate holds is just what keeps the places from closing.
    Formal: let composing with the first place h be cancellable. There are places g with g 0 = h = g m and g i ∘ d i = g (i + 1)
    exactly when the aggregate of d is e. Collapse, both ways.
    Standard terms: a flat connection is a pure gauge exactly when its holonomy is trivial; no arbitrage (finance); a
    conservative field (calculus). -/
theorem exists_closed_places_iff_aggregate_eq_identity [Std.LawfulIdentity op e] (d : Nat → A) (m : Nat) (h : A)
    (start_cancels : ∀ a b, op h a = op h b → a = b) :
    (∃ g : Nat → A, g 0 = h ∧ g m = h ∧ ∀ i, i < m → op (g i) (d i) = g (i + 1)) ↔ (Chain.mk op e ((List.range m).map d)).aggregate = e := by
  have collapse := yield_end_equal_start_composed_with_aggregate_of_steps (op := op) (e := e) d
  constructor
  · rintro ⟨g, start, stop, steps⟩
    exact start_cancels _ _ (((start ▸ collapse g m steps).trans stop).trans (Std.LawfulRightIdentity.right_id h).symm)
  · intro nothing
    let g : Nat → A := Nat.rec h fun i r => op r (d i)
    have steps : ∀ i, i < m → op (g i) (d i) = g (i + 1) := fun _ _ => rfl
    exact ⟨g, rfl, (collapse g m steps).symm.trans ((congrArg (op h) nothing).trans (Std.LawfulRightIdentity.right_id h)), steps⟩

end Loops

/-! ## 4. On dials, where order matters -/

section Dial
open Lean.Grind
variable {R : Type}

/-- **What order is worth**: a ∘ₖ b and b ∘ₖ a differ by the two corners, a·k·b − b·k·a, in any ring and on any dial. A dial
    that commutes with both gives k·(a·b − b·a), the commutator. -/
theorem circK_sub_circK_eq_corner_sub_corner [Ring R] (k a b : R) : circK k a b - circK k b a = a * k * b - b * k * a := by
  unfold circK; constructive_noncomm_ring

/-- **Trading the two parts turns the result about by the first**: a ∘ₖ (b ∘ₖ a) = (a ∘ₖ b) ∘ₖ a. It is grouping, and nothing else. -/
theorem swap_intertwined [Semiring R] (k a b : R) : circK k a (circK k b a) = circK k (circK k a b) a := (circK_assoc k a b a).symm

/-- **A dial in front groups only if it can slide past the elements.** Written a + b + k·a·b, with the dial in front, the
    operation groups for every three elements exactly when k·(k·a) = k·(a·k) for every a. Written a + b + a·k·b it always
    groups (`CircleOp.circK_assoc`). For numbers the two are one. -/
theorem front_dial_groups_iff_dial_slides [Ring R] (k : R) :
    (∀ a b c : R, (a + b + k * a * b) + c + k * (a + b + k * a * b) * c = a + (b + c + k * b * c) + k * a * (b + c + k * b * c)) ↔
      ∀ a : R, k * (k * a) = k * (a * k) := by
  constructor
  · intro groups a; have with_ones := groups a 1 1; constructive_noncomm
  · intro slides a b c
    have slid := congrArg (· * b * c) (slides a); simp only [Semiring.mul_assoc] at slid
    have gap : (a + b + k * a * b) + c + k * (a + b + k * a * b) * c - (a + (b + c + k * b * c) + k * a * (b + c + k * b * c))
        = k * (k * (a * (b * c))) - k * (a * (k * (b * c))) := by constructive_noncomm_ring
    rw [slid] at gap
    exact OrderedFieldFacts.eq_of_sub_eq_zero (by rw [← Ring.sub_eq_add_neg, gap, Ring.sub_eq_add_neg, OrderedFieldFacts.add_neg_cancel])

open TwoByTwoMatrix in
/-- **The trace is a class function of matrices on any number dial**, so it reads one value off a loop of them. -/
def traceOnDial [CommRing R] (k : R) : ClassFunction (circK (scalar k : TwoByTwoMatrix R)) R where
  read := trace
  swap x y := by
    show trace (add (add x y) (mul (mul x (scalar k)) y)) = trace (add (add y x) (mul (mul y (scalar k)) x))
    simp only [trace, add, mul, scalar]; constructive_ring

end Dial

end Moves
