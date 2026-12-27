/-
  FusedAlgebra.Foundations.Lean_9_2_5_9_1_3__Jumps: curves with jumps (tree 9.2.5.9.1.3)
  =======================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_3__jumps/README.md. Core Lean 4
  only (no mathlib, no `sorry`, no real numbers, no choice).

  A height that jumps has no top speed, so `Curve` (page 9.2.5.9.1.1) seems to shut it out. It doesn't, once time is one of
  the directions: at the jump the clock stands still while the walk crosses. What the heights alone leave open is how the
  walk crosses, so the crossing is a link of its own in the chain of layer aggregates.

    1. how fast a path is walked leaves no trace in its layer aggregates (`Curve.layerAggregates_eq_of_same_path`), so a crossing may take any time;
    2. curve, crossing, curve is one curve, and its layer aggregates compose the three (`Curve.layerAggregates_joinThrough`);
    3. a direction that stands still leaves nothing in any entry that names it (`Curve.entry_zero_of_standsStill`);
    4. so two crossings of one jump agree in every entry where the clock moves between any two heights, the area under the
       curve among them (`agreeWhereMoves_of_links`, `area_across_jump`);
    5. a jump in one direction has one crossing (`Curve.layerAggregates_eq_of_moves_only_in`); in more, crossings differ by a closed loop
       (`agree_up_to_layer_iff`, page 9.2.5.9.1.2);
    6. a straight crossing may be cut anywhere (`Curve.layerAggregates_segment_add`), a jump taken in one step may not
       (`face_of_jump_depends_on_cut`), and that step is all that stays uncovered of the rectangle (`unfilled_compose`).

  Known mathematics: all of it. A crossing is a path function with inserted time (Marcus; Williams; Chevyrev and Friz), the
  straight one is Marcus's, the one-step one is the forward (Itô) reading, and what it leaves uncovered is the quadratic
  covariation. Ours: the route over an ordered field, in core Lean with constructive reals.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9_1_2__Recomposition

-- The even grid's `boxPoint` facts, declared on page 9.2.5.4.14 under these names.
namespace Moves.Limits.BoxAreas
end Moves.Limits.BoxAreas

namespace Moves.Layers

open CircleOp CircleOp.E Lean.Grind Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.BoxAreas
open Moves.Limits.BracketConstructiveReals LayerAggregates

set_option linter.unusedSectionVars false

section Curves
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

namespace Curve
variable {a b : α} (C : Curve ι a b)

/-! ## 1. The same path at another speed -/

/-- **The same path walked at another speed, or from another place, has the same layer aggregates.**
    Plain words: walk a path fast, slowly, or with stops on the way; or draw it somewhere else on the page. The lengths,
    areas and volumes it makes are the same. The layer aggregates hold the path's steps and their order, not the clock.
    Formal: φ : [a, b] → [c, d] never goes back, is no steeper than K, takes a to c and b to d, and D at φ t is C at t moved by
    a fixed s. Then the two sets of layer aggregates are equal. No estimate is made here: a cut of [a, b] goes over to a cut of [c, d] with the
    same steps, and any cuts will do (`walkSum_two_cuts_close`).
    Standard terms: the signature is invariant under reparametrisation and translation (Chen). -/
theorem layerAggregates_eq_of_same_path {c d K : α} (D : Curve ι c d) (φ : α → α) (s : ι → α) (hK : 0 ≤ K)
    (hφ : ∀ x y, a ≤ x → x ≤ y → y ≤ b → φ x ≤ φ y ∧ φ y - φ x ≤ K * (y - x)) (ha : φ a = c) (hb : φ b = d)
    (same : ∀ i t, a ≤ t → t ≤ b → D.place i (φ t) = C.place i t + s i) : C.layerAggregates = D.layerAggregates := by
  have wide : ∀ n, boxWidth c d n ≤ K * boxWidth a b n := fun n => by
    induction n with
    | zero => have := (hφ a b OrderedFieldFacts.le_refl C.le OrderedFieldFacts.le_refl).2; rw [ha, hb] at this; exact this
    | succ n ih => simp only [boxWidth]; constructive_linarith
  apply LayerAggregates.ext; funext w
  match w with
  | [] => rw [LayerAggregates.empty, LayerAggregates.empty]
  | i :: w =>
    refine ClosesOn.eq_of_near (K := D.spread (i :: w).reverse * K) C.le (OrderedFieldFacts.mul_nonneg (D.spread_nonneg _) hK)
      (C.layerAggregates_closes_even (i :: w)) (D.layerAggregates_closes_even (i :: w)) fun n => ?_
    have cut := boxPoint_isCut C.le n
    have moved : IsCut (fun t => φ (boxPoint a b n t)) (boxCount n) c d (K * boxWidth a b n) := {
      start := by rw [boxPoint_zero, ha]
      stop := by rw [boxPoint_count, hb]
      rises := fun t ht => (hφ _ _ (cut.inside t (Nat.le_of_lt ht)).1 (cut.rises t ht) (cut.inside (t + 1) ht).2).1
      narrow := fun t ht => by
        have := (hφ _ _ (cut.inside t (Nat.le_of_lt ht)).1 (cut.rises t ht) (cut.inside (t + 1) ht).2).2
        rwa [show boxPoint a b n (t + 1) - boxPoint a b n t = boxWidth a b n by rw [boxPoint_succ]; constructive_ring] at this }
    have near := D.walkSum_two_cuts_close (OrderedFieldFacts.le_trans (boxWidth_nonneg D.le n) (wide n)) (i :: w).reverse d OrderedFieldFacts.le_refl
      _ _ _ _ moved ((boxPoint_isCut D.le n).widen (wide n))
    have e : walkSum (D.corners fun t => φ (boxPoint a b n t)) (i :: w).reverse (boxCount n)
        = walkSum (C.corners (boxPoint a b n)) (i :: w).reverse (boxCount n) := by
      rw [← walkSum_shift (C.corners _) s]
      exact walkSum_congr _ _ fun t ht => funext fun i => same i _ (cut.inside t ht).1 (cut.inside t ht).2
    rw [e] at near
    rw [stairs_entry, stairs_entry]
    constructor <;> constructive_linarith

/-! ## 2. Curves end to end, and a crossing between two of them -/

/-- **join**: one curve after another, the second starting where the first stops. Formal: C's places up to b, D's after it;
    the two top speeds added are a top speed. Standard terms: concatenation of paths. -/
def join {c : α} (D : Curve ι b c) (meets : ∀ i, D.place i b = C.place i b) : Curve ι a c where
  le := OrderedFieldFacts.le_trans C.le D.le
  place i t := if t ≤ b then C.place i t else D.place i t
  speed := C.speed + D.speed
  speed_nonneg := by have := C.speed_nonneg; have := D.speed_nonneg; constructive_linarith
  steady i x y hx hxy hy := by
    have more : ∀ {s x y : α}, 0 ≤ s → x ≤ y → 0 ≤ s * (y - x) := fun h h' => OrderedFieldFacts.mul_nonneg h (by constructive_linarith)
    have mc := more C.speed_nonneg hxy
    have md := more D.speed_nonneg hxy
    show (if y ≤ b then C.place i y else D.place i y) - (if x ≤ b then C.place i x else D.place i x) ≤ _ ∧
      (if x ≤ b then C.place i x else D.place i x) - (if y ≤ b then C.place i y else D.place i y) ≤ _
    by_cases h : y ≤ b
    · rw [ite_eq_left h, ite_eq_left (OrderedFieldFacts.le_trans hxy h)]
      have := C.steady i x y hx hxy h
      constructor <;> constructive_linarith
    · rw [ite_eq_right h]
      have hb : b ≤ y := (OrderedFieldFacts.le_total (a := y) (b := b)).resolve_left h
      by_cases h' : x ≤ b
      · rw [ite_eq_left h']
        have l := C.steady i x b hx h' OrderedFieldFacts.le_refl
        have r := D.steady i b y OrderedFieldFacts.le_refl hb hy
        have m := meets i
        have lm := more C.speed_nonneg hb
        have rm := more D.speed_nonneg h'
        constructor <;> constructive_linarith
      · rw [ite_eq_right h']
        have := D.steady i x y ((OrderedFieldFacts.le_total (a := x) (b := b)).resolve_left h') hxy hy
        constructor <;> constructive_linarith

/-- Two curves with the same places have the same layer aggregates. -/
theorem layerAggregates_eq_of_same_places (D : Curve ι a b) (same : ∀ i t, a ≤ t → t ≤ b → D.place i t = C.place i t) : C.layerAggregates = D.layerAggregates :=
  C.layerAggregates_eq_of_same_path (K := 1) D (fun t => t) (fun _ => 0) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (fun x y _ h _ => ⟨h, by constructive_linarith⟩) rfl rfl fun i t h h' => by rw [same i t h h']; constructive_ring

/-- Joining curves composes their layer aggregates. -/
theorem layerAggregates_join {c : α} (D : Curve ι b c) (meets : ∀ i, D.place i b = C.place i b) :
    (C.join D meets).layerAggregates = compose 1 C.layerAggregates D.layerAggregates := by
  rw [yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point (C.join D meets) C.le D.le,
    C.layerAggregates_eq_of_same_places ((C.join D meets).part _ C.le D.le) fun i t _ h => ite_eq_left h,
    D.layerAggregates_eq_of_same_places ((C.join D meets).part C.le D.le _) fun i t h _ => ?_]
  show (if t ≤ b then C.place i t else D.place i t) = D.place i t
  by_cases h' : t ≤ b
  · rw [ite_eq_left h', Std.le_antisymm h' h]; exact (meets i).symm
  · exact ite_eq_right h'

/-- **movedTo**: the same walk, begun at time e instead of a. Standard terms: a time shift. -/
def movedTo (e : α) : Curve ι e (e + (b - a)) where
  le := by have := C.le; constructive_linarith
  place i t := C.place i (t - e + a)
  speed := C.speed
  speed_nonneg := C.speed_nonneg
  steady i x y hx hxy hy := by
    have := C.steady i (x - e + a) (y - e + a) (by constructive_linarith) (by constructive_linarith) (by constructive_linarith)
    rwa [show y - e + a - (x - e + a) = y - x by constructive_ring] at this

theorem layerAggregates_movedTo (e : α) : (C.movedTo e).layerAggregates = C.layerAggregates :=
  (C.layerAggregates_eq_of_same_path (K := 1) (C.movedTo e) (fun t => t - a + e) (fun _ => 0) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (fun x y _ h _ => ⟨by constructive_linarith, by constructive_linarith⟩)
    (by constructive_ring) (by constructive_ring) fun i t _ _ => by
      show C.place i (t - a + e - e + a) = C.place i t + 0; rw [show t - a + e - e + a = t by constructive_ring]; constructive_ring).symm

/-- **joinThrough**: a curve A up to time c, a crossing X, and a curve B from time c on.
    Plain words: A stops at one height and B starts at another. X walks from the one to the other, and B waits for it.
    Formal: X starts where A stops and ends where B starts; X takes the time e − d, and B is moved later by as much. With time
    itself as a direction that stands still in X, this is the graph of a height with a jump at c, the jump filled in.
    Standard terms: the completed graph of a path with jumps (Skorokhod); a path function with inserted time (Marcus;
    Chevyrev and Friz). -/
def joinThrough {c d e b' : α} (A : Curve ι a c) (X : Curve ι d e) (B : Curve ι c b') (enter : ∀ i, X.place i d = A.place i c)
    (leave : ∀ i, B.place i c = X.place i e) : Curve ι a (c + (e - d) + (b' - c)) :=
  (A.join (X.movedTo c) fun i => by
    show X.place i (c - c + d) = _; rw [show c - c + d = d by constructive_ring]; exact enter i).join (B.movedTo _) fun i => by
    show B.place i (c + (e - d) - (c + (e - d)) + c) = if c + (e - d) ≤ c then A.place i (c + (e - d)) else X.place i (c + (e - d) - c + d)
    rw [show c + (e - d) - (c + (e - d)) + c = c by constructive_ring, leave i]
    by_cases h : c + (e - d) ≤ c
    · have := X.le
      have z : e = d := Std.le_antisymm (by constructive_linarith) this
      rw [ite_eq_left h]
      exact (congrArg (X.place i) z).trans ((enter i).trans (congrArg (A.place i) (by rw [z]; constructive_ring)))
    · rw [ite_eq_right h]; exact congrArg _ (by constructive_ring)

/-- **A curve with a jump has layer aggregates, and the crossing is one link of them.**
    Plain words: walk up to the jump, cross it, walk on. The layer aggregates are those of the three parts composed, whatever the time the
    crossing takes. A jump can be crossed as often as it occurs, one link each.
    Formal: with L for the layer aggregates, L (A, X, B) = L A ∘₁ L X ∘₁ L B.
    Standard terms: Chen's identity for a path with a filled-in jump. -/
theorem layerAggregates_joinThrough {c d e b' : α} (A : Curve ι a c) (X : Curve ι d e) (B : Curve ι c b') (enter : ∀ i, X.place i d = A.place i c)
    (leave : ∀ i, B.place i c = X.place i e) : (A.joinThrough X B enter leave).layerAggregates = compose 1 (compose 1 A.layerAggregates X.layerAggregates) B.layerAggregates := by
  unfold joinThrough; rw [layerAggregates_join, layerAggregates_join, layerAggregates_movedTo, layerAggregates_movedTo]

/-! ## 3. A direction that stands still -/

/-- **StandsStill**: direction x keeps its place all along the curve. At a jump the clock does. -/
def StandsStill (x : ι) : Prop := ∀ t, a ≤ t → t ≤ b → C.place x t = C.place x a

/-- **A direction that stands still leaves nothing in any entry that names it.** Plain words: no steps along x, so no
    rectangle and no box with a side along x. Formal: x ∈ w gives entry w = 0. -/
theorem entry_zero_of_standsStill {x : ι} (hx : C.StandsStill x) (w : List ι) (h : x ∈ w) : C.layerAggregates.entry w = 0 := by
  have zero : ∀ (v : List ι) (n s : Nat), x ∈ v → s ≤ boxCount n → walkSum (C.corners (boxPoint a b n)) v s = 0 := by
    intro v
    induction v with
    | nil => intro n s h; exact absurd h List.not_mem_nil
    | cons j v ih =>
      intro n s h hs
      have cut := boxPoint_isCut C.le n
      refine (rsum_congr s fun t ht => ?_).trans (rsum_mul 0 (fun _ => (0 : α)) s |>.trans (by constructive_ring))
      have ht' := Nat.lt_of_lt_of_le ht hs
      cases h with
      | head =>
        show _ * (C.place x _ - C.place x _) = _
        rw [hx _ (cut.inside t (Nat.le_of_lt ht')).1 (cut.inside t (Nat.le_of_lt ht')).2, hx _ (cut.inside (t + 1) ht').1 (cut.inside (t + 1) ht').2]
        constructive_ring
      | tail _ h => rw [ih n t h (Nat.le_of_lt ht')]; constructive_ring
  match w with
  | [] => exact LayerAggregates.empty _
  | i :: w =>
    have c := C.layerAggregates_closes_even (i :: w)
    have e : (fun n => (C.stairs (boxPoint a b n) (boxCount n)).entry (i :: w)) = fun _ => 0 := funext fun n => by
      rw [stairs_entry]; exact zero _ n _ (List.mem_reverse.mpr h) (Nat.le_refl _)
    rw [e] at c; exact c.unique (ClosesOn.const 0)

/-! ## 4. One direction: one crossing -/

/-- The letter i put into a word of n letters i: n + 1 places, the same word each time. -/
theorem insertedSum_replicate {R ι : Type} [CommRing R] (i : ι) : ∀ (n : Nat) (f : List ι → R),
    insertedSum f i (List.replicate n i) = ((n + 1 : Nat) : R) * f (List.replicate (n + 1) i)
  | 0, f => by show f [i] = _ * f [i]; rw [Semiring.natCast_succ, Semiring.natCast_zero]; constructive_ring
  | n + 1, f => by
    show f (i :: List.replicate (n + 1) i) + insertedSum (fun u => f (i :: u)) i (List.replicate n i) = _
    rw [insertedSum_replicate i n]
    show f (i :: List.replicate (n + 1) i) + ((n + 1 : Nat) : R) * f (i :: List.replicate (n + 1) i) = ((n + 1 + 1 : Nat) : R) * f (i :: List.replicate (n + 1) i)
    rw [Semiring.natCast_succ (n + 1)]; constructive_ring

/-- **In one direction the layers are powers**: (n + 2) times the entry of n + 2 letters is the length times the entry of
    n + 1. So a length v has face v·v/2, box v·v·v/6, and so on. Formal: `length_mul_entry_eq_insertedSum` with every letter i.
    Standard terms: the signature in one dimension is the exponential series of the displacement. -/
theorem natCast_mul_entry_of_one_direction (i : ι) (n : Nat) :
    ((n + 2 : Nat) : BracketConstructiveReal α) * C.layerAggregates.entry (List.replicate (n + 2) i) = C.layerAggregates.length i * C.layerAggregates.entry (List.replicate (n + 1) i) := by
  rw [show C.layerAggregates.length i * C.layerAggregates.entry (List.replicate (n + 1) i) = _ from C.length_mul_entry_eq_insertedSum i i (List.replicate n i)]
  exact (insertedSum_replicate i (n + 1) C.layerAggregates.entry).symm

/-- A whole number above 0 may be cancelled. -/
theorem cancel_natCast (n : Nat) {x y : BracketConstructiveReal α}
    (h : ((n + 1 : Nat) : BracketConstructiveReal α) * x = ((n + 1 : Nat) : BracketConstructiveReal α) * y) : x = y := by
  have undo : BracketConstructiveReal.ofQ (((n + 1 : Nat) : α)⁻¹) * ((n + 1 : Nat) : BracketConstructiveReal α) = 1 := by
    show BracketConstructiveReal.ofQ _ * BracketConstructiveReal.ofQ ((n + 1 : Nat) : α) = BracketConstructiveReal.ofQ 1
    rw [← BracketConstructiveReal.ofQ_mul, Field.inv_mul_cancel (OrderedFieldFacts.natCast_ne_zero (Nat.succ_ne_zero n))]
  calc x = BracketConstructiveReal.ofQ (((n + 1 : Nat) : α)⁻¹) * ((n + 1 : Nat) : BracketConstructiveReal α) * x := by rw [undo]; constructive_ring
    _ = BracketConstructiveReal.ofQ (((n + 1 : Nat) : α)⁻¹) * (((n + 1 : Nat) : BracketConstructiveReal α) * x) := by constructive_ring
    _ = BracketConstructiveReal.ofQ (((n + 1 : Nat) : α)⁻¹) * (((n + 1 : Nat) : BracketConstructiveReal α) * y) := by rw [h]
    _ = BracketConstructiveReal.ofQ (((n + 1 : Nat) : α)⁻¹) * ((n + 1 : Nat) : BracketConstructiveReal α) * y := by constructive_ring
    _ = y := by rw [undo]; constructive_ring

/-- **A jump in one direction has one crossing.**
    Plain words: go straight up, or up past the top and back down. If only one direction moves and the two ends are the same,
    every layer comes out the same. So a height that jumps on its own leaves nothing to choose, except not to cross at all and
    take it in one step.
    Formal: C and D stand still in every direction but i and have the same length i; then their layer aggregates are equal.
    Standard terms: a path in one dimension is tree-like equivalent to a straight one. -/
theorem layerAggregates_eq_of_moves_only_in [DecidableEq ι] {c d : α} (D : Curve ι c d) (i : ι) (hC : ∀ j, j ≠ i → C.StandsStill j)
    (hD : ∀ j, j ≠ i → D.StandsStill j) (h : C.layerAggregates.length i = D.layerAggregates.length i) : C.layerAggregates = D.layerAggregates := by
  have same : ∀ n, C.layerAggregates.entry (List.replicate (n + 1) i) = D.layerAggregates.entry (List.replicate (n + 1) i) := fun n => by
    induction n with
    | zero => exact h
    | succ n ih =>
      refine cancel_natCast (n + 1) ?_
      rw [C.natCast_mul_entry_of_one_direction, D.natCast_mul_entry_of_one_direction, h, ih]
  have split : ∀ w : List ι, (∃ j, j ≠ i ∧ j ∈ w) ∨ w = List.replicate w.length i := fun w => by
    induction w with
    | nil => exact Or.inr rfl
    | cons j w ih =>
      by_cases e : j = i
      · rcases ih with ⟨m, h1, h2⟩ | h
        · exact Or.inl ⟨m, h1, List.mem_cons_of_mem _ h2⟩
        · exact Or.inr (by rw [List.length_cons, List.replicate_succ, ← h, e])
      · exact Or.inl ⟨j, e, List.mem_cons_self⟩
  apply LayerAggregates.ext; funext w
  rcases split w with ⟨j, h1, h2⟩ | e
  · rw [C.entry_zero_of_standsStill (hC j h1) w h2, D.entry_zero_of_standsStill (hD j h1) w h2]
  · rw [e]
    match w.length with
    | 0 => exact (LayerAggregates.empty _).trans (LayerAggregates.empty _).symm
    | n + 1 => exact same n

/-! ## 5. The straight crossing -/

/-- **segment**: straight from p, moving u in each unit of time, for a time T. Standard terms: linear interpolation (Marcus's
    crossing); a lerp (graphics). -/
def segment (p u : ι → α) (c : α) {L T : α} (hL : 0 ≤ L) (hu : ∀ i, -L ≤ u i ∧ u i ≤ L) (hT : 0 ≤ T) : Curve ι c (c + T) where
  le := by constructive_linarith
  place i t := p i + u i * (t - c)
  speed := L
  speed_nonneg := hL
  steady i x y _ h _ := by
    have d : 0 ≤ y - x := by constructive_linarith
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (hu i).1 d
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (hu i).2 d
    show p i + u i * (y - c) - (p i + u i * (x - c)) ≤ L * (y - x) ∧ p i + u i * (x - c) - (p i + u i * (y - c)) ≤ L * (y - x)
    constructor <;> constructive_linarith

/-- **A straight crossing may be cut anywhere.**
    Plain words: cross the jump in one go or stop on the way as often as you like: the pieces compose to the same layer aggregates. This
    is what the jump taken in one step lacks (`face_of_jump_depends_on_cut`).
    Formal: the segment over S + T is the segment over S composed with the segment over T, wherever each is drawn.
    Standard terms: t ↦ exp(t·u) is a one-parameter subgroup. -/
theorem layerAggregates_segment_add (p q u : ι → α) (c c' c'' : α) {L S T : α} (hL : 0 ≤ L) (hu : ∀ i, -L ≤ u i ∧ u i ≤ L) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hST : 0 ≤ S + T) : (segment p u c hL hu hST).layerAggregates
      = compose 1 (segment p u c' hL hu hS).layerAggregates (segment q u c'' hL hu hT).layerAggregates := by
  have one := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.zero_lt_one (α := α))
  rw [yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point (segment p u c hL hu hST) (b := c + S) (by constructive_linarith) (by constructive_linarith),
    layerAggregates_eq_of_same_path (K := 1) _ (segment p u c' hL hu hS) (fun t => t - c + c') (fun _ => 0) one (fun x y _ h _ => ⟨by constructive_linarith, by constructive_linarith⟩)
      (by constructive_ring) (by constructive_ring) fun i t _ _ => by show p i + u i * (t - c + c' - c') = p i + u i * (t - c) + 0; constructive_ring]
  congr 1
  exact layerAggregates_eq_of_same_path (K := 1) _ (segment q u c'' hL hu hT) (fun t => t - (c + S) + c'') (fun i => q i - p i - u i * S) one
    (fun x y _ h _ => ⟨by constructive_linarith, by constructive_linarith⟩) (by constructive_ring) (by constructive_ring) fun i t _ _ => by
      show q i + u i * (t - (c + S) + c'' - c'') = p i + u i * (t - c) + (q i - p i - u i * S); constructive_ring

end Curve

end Curves

/-! ## 6. What does not depend on the crossing, and what does -/

section Crossings
variable {R ι : Type} [CommRing R]

/-- **NoTwoWithout x w**: of any two letters side by side in w, at least one is x. For x the clock: the clock moves between
    any two heights. -/
def NoTwoWithout (x : ι) (w : List ι) : Prop := ∀ u v i j, u ++ i :: j :: v = w → i = x ∨ j = x

/-- **AgreeWhereMoves x a b**: two sets of layer aggregates hold the same at every word in which x moves between any two other letters. -/
def AgreeWhereMoves (x : ι) (a b : LayerAggregates R ι) : Prop := ∀ w, NoTwoWithout x w → a.entry w = b.entry w

theorem NoTwoWithout.front {x : ι} {u v w : List ι} (h : NoTwoWithout x w) (e : u ++ v = w) : NoTwoWithout x u := fun p q i j e' =>
  h p (q ++ v) i j (by rw [← e, ← e', List.append_assoc]; rfl)

theorem NoTwoWithout.back {x : ι} {u v w : List ι} (h : NoTwoWithout x w) (e : u ++ v = w) : NoTwoWithout x v := fun p q i j e' =>
  h (u ++ p) q i j (by rw [← e, ← e', List.append_assoc])

/-- **Agreeing wherever x moves is kept by composing**, so carry (page 9.2.5.9) takes it along a chain with any number of jumps.
    Plain words: change the crossing at every jump at once. The area under the curve, and every entry where the clock moves
    between any two heights, stays as it was.
    Formal: a compatible relation of the operation on layer aggregates; carry reads it on whole chains. -/
def agreeWhereMoves (k : R) (x : ι) : CompositionCompatibleRelation (compose (ι := ι) k) rest (compose (ι := ι) k) rest where
  rel := AgreeWhereMoves x
  identity _ _ := rfl
  composition {a b a' b'} h h' w hw := by
    show a.entry w + a'.entry w + k * cutSum a.entry a'.entry w = b.entry w + b'.entry w + k * cutSum b.entry b'.entry w
    rw [h w hw, h' w hw, cutSum_congr_cuts w a.entry b.entry fun u v e => by rw [h u (hw.front e), h' v (hw.back e)]]

/-- **Change every crossing at once and the entries where x moves stay put**, for a chain with any number of links. Plain words:
    list the links of a curve with jumps twice, with two choices of crossings. If each pair of links agrees where the clock
    moves, so do the two composed ones. Formal: carry with the relation `agreeWhereMoves`. -/
theorem agreeWhereMoves_of_links (k : R) (x : ι) (l : List (LayerAggregates R ι × LayerAggregates R ι)) (h : ∀ p ∈ l, AgreeWhereMoves x p.1 p.2) :
    AgreeWhereMoves x (Chain.mk (compose k) rest (l.map Prod.fst)).aggregate (Chain.mk (compose k) rest (l.map Prod.snd)).aggregate :=
  yield_aggregate_relation_by_stepwise_relation (agreeWhereMoves k x) Prod.fst Prod.snd l h

/-- **Two crossings of one jump agree wherever the clock moves.** Each has nothing in an entry that names the clock, and both
    go the same way in all. Formal: a and b are 0 at every word with x in it and have equal lengths. The two hypotheses are
    `Curve.entry_zero_of_standsStill`. -/
theorem agreeWhereMoves_of_standsStill {x : ι} {a b : LayerAggregates R ι} (ha : ∀ w, x ∈ w → a.entry w = 0) (hb : ∀ w, x ∈ w → b.entry w = 0)
    (h : ∀ i, a.length i = b.length i) : AgreeWhereMoves x a b := fun w hw => by
  match w, hw with
  | [], _ => rw [a.empty, b.empty]
  | [i], _ => exact h i
  | i :: j :: w, hw =>
    have m : x ∈ i :: j :: w := by
      rcases hw [] w i j rfl with e | e
      · rw [e]; exact List.mem_cons_self
      · rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self
    rw [ha _ m, hb _ m]

/-- **The area across a jump is the area before plus the area after.**
    Plain words: a jump has no width, so it adds no area. Measure both sides down to the axis and add them.
    Formal: with c the crossing, no length along x and no face i x, and the second walk starting where c lands, the face from
    zero of a ∘ₖ c ∘ₖ b is the face from zero of a plus that of b. Standard terms: additivity of the integral, for a function
    with a jump. -/
theorem area_across_jump (k : R) (p q : ι → R) (a c b : LayerAggregates R ι) (i x : ι) (still : c.length x = 0) (flat : c.face i x = 0)
    (lands : ∀ i, q i = p i + a.length i + c.length i) :
    ((PlacedAggregates.mk p (compose k (compose k a c) b)).fromZero k).face i x
      = ((PlacedAggregates.mk p a).fromZero k).face i x + ((PlacedAggregates.mk q b).fromZero k).face i x := by
  rw [PlacedAggregates.face_fromZero, PlacedAggregates.face_fromZero, PlacedAggregates.face_fromZero]
  show (compose k (compose k a c) b).face i x + k * (p i * (compose k (compose k a c) b).length x) = a.face i x + k * (p i * a.length x) + (b.face i x + k * (q i * b.length x))
  simp only [face_compose, length_compose]; rw [still, flat, lands]; constructive_ring

/-- **unfilled**: what the two opposite faces leave uncovered of their rectangle.
    Plain words: the corners. Formal: k·(length i)·(length j) − (face i j + face j i). Standard terms: the quadratic
    covariation, or bracket, of the two directions; the defect of the shuffle relation in degree two. -/
def LayerAggregates.unfilled (k : R) (a : LayerAggregates R ι) (i j : ι) : R := k * (a.length i * a.length j) - (a.face i j + a.face j i)

/-- **What is uncovered only adds**, on any dial, with no cross term. So for a curve with a jump it is the crossing's own:
    nothing for a crossing that is a curve (`Curve.unfilled_layerAggregates`), the whole corner for a jump taken in one step
    (`unfilled_step`). -/
theorem unfilled_compose (k : R) (a b : LayerAggregates R ι) (i j : ι) :
    (compose k a b).unfilled k i j = a.unfilled k i j + b.unfilled k i j := by
  unfold LayerAggregates.unfilled; rw [length_compose, length_compose, face_compose, face_compose]; constructive_ring

/-- One step leaves its whole corner uncovered. -/
theorem unfilled_step (k : R) (v : ι → R) (i j : ι) : (step v).unfilled k i j = k * (v i * v j) := by
  show k * (v i * v j) - (0 + 0) = _; constructive_ring

end Crossings

section Uncovered
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- A curve leaves nothing uncovered. -/
theorem Curve.unfilled_layerAggregates {a b : α} (C : Curve ι a b) (i j : ι) : C.layerAggregates.unfilled 1 i j = 0 := by
  unfold LayerAggregates.unfilled; rw [C.opposite_faces_of_curve_fill_rectangle i j]; constructive_ring

/-- **Between two curves, only the crossing can leave a corner.** For any layer aggregates x put at the jump, what the whole leaves
    uncovered is what x leaves uncovered. -/
theorem unfilled_between_curves {a b c d : α} (A : Curve ι a b) (B : Curve ι c d) (x : LayerAggregates (BracketConstructiveReal α) ι) (i j : ι) :
    (compose 1 (compose 1 A.layerAggregates x) B.layerAggregates).unfilled 1 i j = x.unfilled 1 i j := by
  rw [unfilled_compose, unfilled_compose, A.unfilled_layerAggregates, B.unfilled_layerAggregates]; constructive_ring

/-- **The area under a curve with a jump is the area before the jump plus the area after it**, down to the axis.
    Plain words: the clock x stands still while the jump is crossed, so the crossing adds no area, whichever way it goes.
    Formal: for A, a crossing X with `X.StandsStill x`, and B, the face i x from zero of `A.joinThrough X B` is the sum of those of A
    and B. `area_across_jump`, with its hypotheses read off the crossing. Standard terms: additivity of the integral, for a function with
    a jump. -/
theorem Curve.area_joinThrough {a c d e b' : α} (A : Curve ι a c) (X : Curve ι d e) (B : Curve ι c b') (enter : ∀ i, X.place i d = A.place i c)
    (leave : ∀ i, B.place i c = X.place i e) {x : ι} (still : X.StandsStill x) (i : ι) :
    ((A.joinThrough X B enter leave).placed.fromZero 1).face i x
      = (A.placed.fromZero 1).face i x + (B.placed.fromZero 1).face i x := by
  have starts : (A.joinThrough X B enter leave).placed = ⟨A.placed.start, compose 1 (compose 1 A.layerAggregates X.layerAggregates) B.layerAggregates⟩ := by
    rw [← Curve.layerAggregates_joinThrough A X B enter leave]
    refine congrArg (PlacedAggregates.mk · _) (funext fun i => congrArg BracketConstructiveReal.ofQ ?_)
    show (if a ≤ c + (e - d) then (if a ≤ c then A.place i a else _) else _) = A.place i a
    rw [ite_eq_left (by have := A.le; have := X.le; constructive_linarith), ite_eq_left A.le]
  rw [starts]
  refine area_across_jump 1 _ _ A.layerAggregates X.layerAggregates B.layerAggregates i x (X.entry_zero_of_standsStill still [x] (List.mem_singleton.mpr rfl))
    (X.entry_zero_of_standsStill still [i, x] (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))) fun i => ?_
  rw [Curve.length_layerAggregates, Curve.length_layerAggregates, leave i, enter i]
  simp only [BracketConstructiveReal.ofQ_sub]; constructive_ring

/-- Where the height stands still, the area is a rectangle: height times width. -/
theorem Curve.area_of_level_curve {a b : α} (C : Curve ι a b) (x : ι) {i : ι} (level : C.StandsStill i) :
    (C.placed.fromZero 1).face i x = BracketConstructiveReal.ofQ (C.place i a * (C.place x b - C.place x a)) := by
  rw [PlacedAggregates.face_fromZero, BracketConstructiveReal.ofQ_mul]
  show C.layerAggregates.face i x + 1 * (BracketConstructiveReal.ofQ (C.place i a) * C.layerAggregates.length x) = _
  rw [Curve.length_layerAggregates, show C.layerAggregates.face i x = 0 from C.entry_zero_of_standsStill level [i, x] List.mem_cons_self]; constructive_ring

-- A step function, worked: height 1 for 2 units of time, a jump to 5, then height 5 for 3 units. The clock is `false`, the height
-- `true`. The area is 1·2 + 5·3 = 17, and the crossing, straight up while the clock stands still, adds nothing.
example : ∃ (A : Curve Bool (0 : α) (0 + 2)) (X : Curve Bool (0 : α) (0 + 1)) (B : Curve Bool (0 + 2 : α) (0 + 2 + 3))
    (enter : ∀ i, X.place i 0 = A.place i (0 + 2)) (leave : ∀ i, B.place i (0 + 2) = X.place i (0 + 1)),
    ((A.joinThrough X B enter leave).placed.fromZero 1).face true false = BracketConstructiveReal.ofQ 17 := by
  have n0 : (0 : α) ≤ 1 := OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one
  let A : Curve Bool (0 : α) (0 + 2) := Curve.segment (fun i => if i then 1 else 0) (fun i => if i then 0 else 1) 0 (L := 1) (T := 2) n0
    (fun i => by cases i <;> constructor <;> simp <;> constructive_linarith) (by constructive_linarith)
  let X : Curve Bool (0 : α) (0 + 1) := Curve.segment (fun i => if i then 1 else 2) (fun i => if i then 4 else 0) 0 (L := 4) (T := 1) (by constructive_linarith)
    (fun i => by cases i <;> constructor <;> simp <;> constructive_linarith) n0
  let B : Curve Bool (0 + 2 : α) (0 + 2 + 3) := Curve.segment (fun i => if i then 5 else 2) (fun i => if i then 0 else 1) (0 + 2) (L := 1) (T := 3) n0
    (fun i => by cases i <;> constructor <;> simp <;> constructive_linarith) (by constructive_linarith)
  refine ⟨A, X, B, ?_, ?_, ?_⟩
  · intro i; cases i
    · show (2 : α) + 0 * (0 - 0) = 0 + 1 * (0 + 2 - 0); constructive_ring
    · show (1 : α) + 4 * (0 - 0) = 1 + 0 * (0 + 2 - 0); constructive_ring
  · intro i; cases i
    · show (2 : α) + 1 * (0 + 2 - (0 + 2)) = 2 + 0 * (0 + 1 - 0); constructive_ring
    · show (5 : α) + 0 * (0 + 2 - (0 + 2)) = 1 + 4 * (0 + 1 - 0); constructive_ring
  · rw [Curve.area_joinThrough A X B _ _ (x := false) (fun t _ _ => by show (2 : α) + 0 * _ = 2 + 0 * _; constructive_ring) true,
      A.area_of_level_curve false (fun t _ _ => by show (1 : α) + 0 * _ = 1 + 0 * _; constructive_ring),
      B.area_of_level_curve false (fun t _ _ => by show (5 : α) + 0 * _ = 5 + 0 * _; constructive_ring), ← BracketConstructiveReal.ofQ_add]
    refine congrArg _ ?_
    show (1 + 0 * (0 - 0)) * ((0 : α) + 1 * (0 + 2 - 0) - (0 + 1 * (0 - 0))) + (5 + 0 * (0 + 2 - (0 + 2))) * (2 + 1 * (0 + 2 + 3 - (0 + 2)) - (2 + 1 * (0 + 2 - (0 + 2)))) = 17
    constructive_ring

end Uncovered

section Examples

private def rise (v : Int) : Bool → Int := fun i => if i then v else 0
private def across (v : Int) : Bool → Int := fun i => if i then 0 else v

-- A jump of 4 up, then 3 across. In one step, two or four, the area over the walk (up first, across later) is 12 each time.
example : (layerAggregatesOfSteps 1 [rise 4, across 3]).face true false = 12 ∧ (layerAggregatesOfSteps 1 [rise 2, rise 2, across 3]).face true false = 12 ∧
    (layerAggregatesOfSteps 1 [rise 1, rise 1, rise 1, rise 1, across 3]).face true false = 12 := by decide
-- The jump against itself: 0, 4, 6, closing on 8, half of 4 times 4. What is uncovered: 16, 8, 4, closing on 0.
example : (layerAggregatesOfSteps 1 [rise 4, across 3]).face true true = 0 ∧ (layerAggregatesOfSteps 1 [rise 2, rise 2, across 3]).face true true = 4 ∧
    (layerAggregatesOfSteps 1 [rise 1, rise 1, rise 1, rise 1, across 3]).face true true = 6 := by decide
example : (layerAggregatesOfSteps 1 [rise 4, across 3]).unfilled 1 true true = 16 ∧ (layerAggregatesOfSteps 1 [rise 2, rise 2, across 3]).unfilled 1 true true = 8 ∧
    (layerAggregatesOfSteps 1 [rise 1, rise 1, rise 1, rise 1, across 3]).unfilled 1 true true = 4 := by decide

end Examples

end Moves.Layers
