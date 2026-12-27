/-
# A curve that never stops is never read as rest (9.2.5.9.1.7)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_7__steady-curves/

  Page 9.2.5.9.1.6 found what the layer aggregates of a chain forget when steps can be undone: steps of nothing, a step against its
  own undo, and the trade along a line. This file takes two steps from there towards curves.

  1. **A trade goes unseen only for steps in one piece.** A trade swaps the outer two of three steps, the middle one undone. Take
     every step in two strides instead of one, and the layer aggregates can tell which of the two came first: they stay the same only when
     two of the three steps are the same, or all three lie along one line through the start
     (`yield_equal_layer_aggregates_of_trade_in_two_strides_iff`).
  2. **A curve that never stops and turns gently leaves a mark.** Some entry of its layer aggregates is visibly above zero, at a word
     whose letters come in equal pairs (`Curve.yield_positive_entry_of_steady_curve`). So such a curve is never read as rest, and it has not
     been walked and walked back.

  How the proof of 2 goes: read the layer aggregates at a strength L. A reading (y, Y) starts at (1, 0), and each step v sends it to
  (y + L·v·Y, Y + L·y·v). Y is the needle: it is pulled along the step, and the pull v·Y makes y grow. A turn takes away at
  most twice the turning times y, and the step gives L times its length squared times y. At a strength where the second is
  twice the first, v·Y never drops below zero, so y only grows, by an amount that does not depend on how fine the cut is. The
  layers past some fixed one add too little to explain that growth, so an earlier layer shows it.

  The curves are those of page 9.2.5.9.1.1: fraction places at fraction times and a top speed. No choice, no real numbers.

  Known mathematics: the development of a path into hyperbolic space, and the first layer at which a curve with a continuous
  direction must show (Hambly and Lyons, 2010). The route here, by steps on fractions with a gap that does not shrink with the
  cut, was not found in print in a short search; see the page.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9_1_6__UndoneSteps
import FusedAlgebra.Foundations.Lean_9_2_5_4_15__IntegralRules
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts

namespace Moves.Layers

open CircleOp CircleOp.E Lean.Grind Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.BoxAreas
open Moves.Limits.BracketConstructiveReals LayerAggregates

set_option linter.unusedSectionVars false

/-! ## 1. A trade goes unseen only for steps in one piece -/

section Strides
variable {R ι : Type} [CommRing R]

/-- **inTwoStrides**: every step of a chain taken, or undone, twice over: the chain at half the stride.
    Formal: each signed step v replaced by v, v. -/
def inTwoStrides : List (SignedStep R ι) → List (SignedStep R ι)
  | [] => []
  | s :: l => s :: s :: inTwoStrides l

/-- Steps along one line through the start can change places in a reading. -/
theorem takeInFront_comm {u v : ι → R} (h : Parallel u v) (p : List ι → R) : takeInFront u (takeInFront v p) = takeInFront v (takeInFront u p) := by
  have e := take_undo_take_comm (a := u) (b := fun _ => 0) (c := v) (fun i j => by
    show (u i - 0) * (v j - 0) = (u j - 0) * (v i - 0)
    calc (u i - 0) * (v j - 0) = u i * v j := by constructive_ring
      _ = _ := by rw [h i j]; constructive_ring) p
  rwa [undoInFront_zero, undoInFront_zero] at e

theorem take_undo_comm {u v : ι → R} (h : Parallel u v) (p : List ι → R) : takeInFront u (undoInFront v p) = undoInFront v (takeInFront u p) := by
  apply takeInFront_injective (v := v)
  rw [take_undo, ← takeInFront_comm h, take_undo]

/-- The first layer that can show a trade in two strides: twice the triangle of the tips, times four. -/
theorem trade_in_two_strides_face (a b c : ι → R) (i j : ι) :
    reading (inTwoStrides [(false, a), (true, b), (false, c)]) [i, j] - reading (inTwoStrides [(false, c), (true, b), (false, a)]) [i, j]
      = 4 * ((a i - b i) * (c j - b j) - (a j - b j) * (c i - b i)) := by
  simp only [inTwoStrides, reading, takeInFront, undoInFront, unitReading]
  constructive_ring

/-- When the tips lie on one line, the fourth layer still shows the trade: the tips of steps in two strides lie on a bent curve. -/
theorem trade_in_two_strides_fourth_layer (b q : ι → R) (t : R) (i j : ι) :
    reading (inTwoStrides [(false, fun x => b x + q x), (true, b), (false, fun x => b x + t * q x)]) [j, i, i, i]
      - reading (inTwoStrides [(false, fun x => b x + t * q x), (true, b), (false, fun x => b x + q x)]) [j, i, i, i]
      = t * (t - 1) * (q i * q i) * (b j * q i - b i * q j) := by
  simp only [inTwoStrides, reading, takeInFront, undoInFront, unitReading]
  constructive_ring

end Strides

section StridesField
variable {R ι : Type} [Field R] [DecidableEq R]

/-- Two steps are the same, or a direction tells them apart. -/
theorem same_or_differ (dirs : List ι) (hd : ∀ i, i ∈ dirs) (u v : ι → R) : u = v ∨ ∃ i, u i ≠ v i := by
  rcases all_or_exists (p := fun i => u i = v i) dirs with h | ⟨i, _, h⟩
  · exact .inl (funext fun i => h i (hd i))
  · exact .inr ⟨i, h⟩

/-- **In two strides, the layer aggregates can tell which of the two swapped steps came first.**
    Plain words: walk three steps, each in two strides, the middle one undone. The outer two can change places without a trace
    only for a plain reason: two of the three steps are the same, or all three run along one line through the start. A line
    that misses the start, which was enough for steps in one piece, is not enough any more.
    Formal: with X = (1 + a)², Y = (1 + b)², Z = (1 + c)² in letters that don't commute, X·Y⁻¹·Z = Z·Y⁻¹·X exactly when a = b or
    b = c or a = c or a, b, c are parallel in pairs. Two must not be 0.
    Was: yield equal records of trade in two strides iff (renamed Dec 24, 2026, with LayerAggregates). -/
theorem yield_equal_layer_aggregates_of_trade_in_two_strides_iff (dirs : List ι) (hd : ∀ i, i ∈ dirs) (h2 : (4 : R) ≠ 0) (a b c : ι → R) :
    reading (inTwoStrides [(false, a), (true, b), (false, c)]) = reading (inTwoStrides [(false, c), (true, b), (false, a)])
      ↔ a = b ∨ b = c ∨ a = c ∨ (Parallel a b ∧ Parallel c b ∧ Parallel a c) := by
  constructor
  · intro h
    rcases same_or_differ dirs hd a b with e | ⟨o, ho⟩
    · exact .inl e
    have hu : (a o - b o)⁻¹ * (a o - b o) = 1 := by
      rw [CommSemiring.mul_comm]; exact Field.mul_inv_cancel fun e => ho (by
        calc a o = (a o - b o) + b o := by constructive_ring
          _ = b o := by rw [e]; constructive_ring)
    generalize (a o - b o)⁻¹ = u at hu
    have line : ∀ i j, (a i - b i) * (c j - b j) = (a j - b j) * (c i - b i) := fun i j => by
      have f := trade_in_two_strides_face a b c i j
      rw [congrFun h [i, j]] at f
      have z : 4 * ((a i - b i) * (c j - b j) - (a j - b j) * (c i - b i)) = 0 := by rw [← f]; constructive_ring
      have z' := eq_zero_of_mul_eq_zero h2 z
      calc (a i - b i) * (c j - b j) = ((a i - b i) * (c j - b j) - (a j - b j) * (c i - b i)) + (a j - b j) * (c i - b i) := by constructive_ring
        _ = _ := by rw [z']; constructive_ring
    let q : ι → R := fun x => a x - b x
    let t : R := u * (c o - b o)
    have ea : a = fun x => b x + q x := funext fun x => by show a x = b x + (a x - b x); constructive_ring
    have ec : c = fun x => b x + t * q x := funext fun x => by
      show c x = b x + u * (c o - b o) * (a x - b x)
      calc c x = b x + (u * (a o - b o)) * (c x - b x) := by rw [hu]; constructive_ring
        _ = b x + u * ((a o - b o) * (c x - b x)) := by constructive_ring
        _ = _ := by rw [line]; constructive_ring
    by_cases t0 : t = 0
    · exact .inr (.inl (funext fun x => by rw [ec, t0]; show b x = b x + 0 * q x; constructive_ring))
    by_cases t1 : t = 1
    · exact .inr (.inr (.inl (by rw [ec, t1, ea]; funext x; show b x + q x = b x + 1 * q x; constructive_ring)))
    have t1' : t - 1 ≠ 0 := fun e => t1 (by calc t = (t - 1) + 1 := by constructive_ring
                                                  _ = 1 := by rw [e]; constructive_ring)
    have fourth : ∀ i j, (q i * q i) * (b j * q i - b i * q j) = 0 := fun i j => by
      have f := trade_in_two_strides_fourth_layer b q t i j
      rw [← ea, ← ec, congrFun h] at f
      refine eq_zero_of_mul_eq_zero t0 (eq_zero_of_mul_eq_zero t1' ?_)
      calc _ = t * (t - 1) * (q i * q i) * (b j * q i - b i * q j) := by constructive_ring
        _ = 0 := by rw [← f]; constructive_ring
    have qo : q o ≠ 0 := fun e => by
      have e' : a o - b o = 0 := e
      rw [e'] at hu
      exact ho (by calc a o = (a o - b o) + b o := by constructive_ring
                     _ = b o := by rw [e']; constructive_ring)
    -- b runs along q, seen from the direction o in which q goes somewhere
    have along : ∀ j, b j * q o = b o * q j := fun j => by
      have z := eq_zero_of_mul_eq_zero qo (eq_zero_of_mul_eq_zero qo (by rw [← fourth o j]; constructive_ring :
        q o * (q o * (b j * q o - b o * q j)) = 0))
      calc b j * q o = (b j * q o - b o * q j) + b o * q j := by constructive_ring
        _ = _ := by rw [z]; constructive_ring
    have par : ∀ i j, b i * q j = q i * b j := fun i j => by
      have z : q o * (b i * q j - q i * b j) = 0 := by
        calc _ = (b i * q o) * q j - q i * (b j * q o) := by constructive_ring
          _ = _ := by rw [along i, along j]; constructive_ring
      have z' := eq_zero_of_mul_eq_zero qo z
      calc b i * q j = (b i * q j - q i * b j) + q i * b j := by constructive_ring
        _ = _ := by rw [z']; constructive_ring
    refine .inr (.inr (.inr ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩))
    · rw [ea]; show (b i + q i) * b j = b i * (b j + q j)
      calc _ = b i * b j + q i * b j := by constructive_ring
        _ = _ := by rw [← par]; constructive_ring
    · rw [ec]; show (b i + t * q i) * b j = b i * (b j + t * q j)
      calc _ = b i * b j + t * (q i * b j) := by constructive_ring
        _ = _ := by rw [← par]; constructive_ring
    · rw [ec, ea]; show (b i + q i) * (b j + t * q j) = (b i + t * q i) * (b j + q j)
      calc _ = b i * b j + q i * b j + t * (b i * q j) + t * (q i * q j) := by constructive_ring
        _ = b i * b j + b i * q j + t * (q i * b j) + t * (q i * q j) := by rw [par i j]
        _ = _ := by constructive_ring
  · rintro (rfl | rfl | rfl | ⟨ab, cb, ac⟩)
    · simp only [inTwoStrides, reading, take_undo, undo_take]
    · simp only [inTwoStrides, reading, take_undo, undo_take]
    · rfl
    · simp only [inTwoStrides, reading]
      simp only [take_undo_comm ab, take_undo_comm cb, takeInFront_comm ac]

end StridesField

/-! ## 2. Adding up over directions -/

section Directions
variable {R ι : Type} [CommRing R]

/-- **overDirections**: a quantity added up over a list of directions. Formal: Σ f i over the list. -/
def overDirections : List ι → (ι → R) → R
  | [], _ => 0
  | i :: dirs, f => f i + overDirections dirs f

theorem overDirections_add (f g : ι → R) : ∀ dirs, overDirections dirs (fun i => f i + g i) = overDirections dirs f + overDirections dirs g
  | [] => by show (0 : R) = 0 + 0; constructive_ring
  | i :: dirs => by
    show f i + g i + overDirections dirs _ = f i + overDirections dirs f + (g i + overDirections dirs g)
    rw [overDirections_add f g dirs]; constructive_ring

theorem overDirections_mul (c : R) (f : ι → R) : ∀ dirs, overDirections dirs (fun i => c * f i) = c * overDirections dirs f
  | [] => by show (0 : R) = c * 0; constructive_ring
  | i :: dirs => by
    show c * f i + overDirections dirs _ = c * (f i + overDirections dirs f)
    rw [overDirections_mul c f dirs]; constructive_ring

theorem overDirections_congr {f g : ι → R} (h : ∀ i, f i = g i) (dirs : List ι) : overDirections dirs f = overDirections dirs g := by
  rw [funext h]

/-- **dot**: how far a step v points along Y. Formal: the dot product Σ v i · Y i. -/
def dot (dirs : List ι) (v Y : ι → R) : R := overDirections dirs fun i => v i * Y i

theorem dot_step (dirs : List ι) (v Y w : ι → R) (c : R) : dot dirs v (fun i => Y i + c * w i) = dot dirs v Y + c * dot dirs v w := by
  unfold dot
  rw [← overDirections_mul, ← overDirections_add]
  exact overDirections_congr (fun i => by dsimp only; constructive_ring) dirs

theorem dot_add_left (dirs : List ι) (v w Y : ι → R) : dot dirs (fun i => v i + w i) Y = dot dirs v Y + dot dirs w Y := by
  unfold dot
  rw [← overDirections_add]
  exact overDirections_congr (fun i => by dsimp only; constructive_ring) dirs

/-- The square of p·v + r·Y, over all directions. -/
theorem dot_square (dirs : List ι) (v Y : ι → R) (p r : R) :
    dot dirs (fun i => p * v i + r * Y i) (fun i => p * v i + r * Y i) = p * p * dot dirs v v + 2 * (p * r) * dot dirs v Y + r * r * dot dirs Y Y := by
  unfold dot
  rw [← overDirections_mul, ← overDirections_mul, ← overDirections_mul, ← overDirections_add, ← overDirections_add]
  exact overDirections_congr (fun i => by dsimp only; constructive_ring) dirs

/-- **pairedTotal**: the entries of layer aggregates at every word of n pairs i i j j …, added up. -/
def pairedTotal (dirs : List ι) : Nat → (List ι → R) → R
  | 0, F => F []
  | n + 1, F => overDirections dirs fun i => pairedTotal dirs n fun w => F (i :: i :: w)

/-- **develop**: the reading of a walk with steps v at strength L.
    Plain words: a size y and a needle Y. Each step pulls the needle its way, and the needle's pull along the step feeds the size.
    Formal: (y, Y) ↦ (y + L·v·Y, Y + L·y·v), from (1, 0). Standard terms: the development of a path into hyperbolic space (the
    hyperboloid model), one Euler step at a time. -/
def develop (dirs : List ι) (L : R) (v : Nat → ι → R) : Nat → R × (ι → R)
  | 0 => (1, fun _ => 0)
  | s + 1 => ((develop dirs L v s).1 + L * dot dirs (v s) (develop dirs L v s).2, fun i => (develop dirs L v s).2 i + L * (develop dirs L v s).1 * v s i)

end Directions

/-! ## 3. A chain that never stops and turns gently grows its reading -/

section Growth
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast

theorem overDirections_nonneg {f : ι → α} (h : ∀ i, 0 ≤ f i) : ∀ dirs, 0 ≤ overDirections dirs f
  | [] => OrderedFieldFacts.le_refl
  | i :: dirs => OrderedFieldFacts.add_nonneg (h i) (overDirections_nonneg h dirs)

theorem dot_self_nonneg (dirs : List ι) (v : ι → α) : 0 ≤ dot dirs v v := overDirections_nonneg (fun i => OrderedFieldFacts.mul_self_nonneg (v i)) dirs

/-- **A gentle turn costs little**: if the needle is at most twice the size y, a change of step at most κ long takes at most 2·κ·y off the pull. -/
theorem turn_costs_little (dirs : List ι) {D Y : ι → α} {κ y : α} (hκ : 0 < κ) (hy : 0 < y) (hD : dot dirs D D ≤ κ * κ)
    (hY : dot dirs Y Y ≤ 4 * (y * y)) : -(2 * (κ * y)) ≤ dot dirs D Y := by
  have sq := dot_self_nonneg dirs fun i => 2 * y * D i + κ * Y i
  rw [dot_square] at sq
  have e1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hD (OrderedFieldFacts.mul_self_nonneg (2 * y))
  have e2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hY (OrderedFieldFacts.mul_self_nonneg κ)
  have := OrderedFieldFacts.le_of_mul_le_mul_right (a := 0) (b := dot dirs D Y + 2 * (κ * y)) (c := y * κ)
    (by constructive_linarith) (OrderedFieldFacts.mul_pos hy hκ)
  constructive_linarith

/-- A short step pulls little. -/
theorem short_step_pulls_little (dirs : List ι) {v Y : ι → α} {δ V y : α} (hδ : 0 < δ) (hy : 0 < y) (hv : dot dirs v v ≤ V * (δ * δ))
    (hY : dot dirs Y Y ≤ 4 * (y * y)) : 2 * dot dirs v Y ≤ y * (δ * (V + 4)) := by
  have sq := dot_self_nonneg dirs fun i => y * v i + -δ * Y i
  rw [dot_square] at sq
  have e1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hv (OrderedFieldFacts.mul_self_nonneg y)
  have e2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hY (OrderedFieldFacts.mul_self_nonneg δ)
  have := OrderedFieldFacts.le_of_mul_le_mul_right (a := 0) (b := y * (δ * (V + 4)) - 2 * dot dirs v Y) (c := y * δ)
    (by constructive_linarith) (OrderedFieldFacts.mul_pos hy hδ)
  constructive_linarith

/-- What a cut must satisfy for the reading to grow: M steps of a curve cut δ wide. -/
structure SteadySteps (dirs : List ι) (v : Nat → ι → α) (M : Nat) (δ c V K L : α) : Prop where
  width : 0 < δ
  turning : 0 < K
  strength : 0 < L
  /-- no step is shorter than the slowest speed allows -/
  never_stops : ∀ s, s < M → c * (δ * δ) ≤ dot dirs (v s) (v s)
  /-- no step is longer than the top speed allows -/
  top_speed : ∀ s, s < M → dot dirs (v s) (v s) ≤ V * (δ * δ)
  /-- one step differs little from the next -/
  turns_gently : ∀ s, s + 1 < M → dot dirs (fun i => v (s + 1) i - v s i) (fun i => v (s + 1) i - v s i) ≤ K * (δ * δ) * (K * (δ * δ))
  /-- the strength at which a step gives twice what a turn can take -/
  strong_enough : L * c = 4 * K
  fine_enough : L * (δ * (V + 4)) ≤ 1
  fine_enough' : (M : α) * (L * L * V * (δ * δ)) ≤ 3

/-- **The reading only grows.** At every step the pull v·Y is at least K·δ² for each step so far, and the needle stays within twice the size. -/
theorem SteadySteps.invariant {dirs : List ι} {v : Nat → ι → α} {M : Nat} {δ c V K L : α} (H : SteadySteps dirs v M δ c V K L) : ∀ s, s < M →
    1 ≤ (develop dirs L v s).1 ∧ (s : α) * (K * (δ * δ)) ≤ dot dirs (v s) (develop dirs L v s).2 ∧
      dot dirs (develop dirs L v s).2 (develop dirs L v s).2 ≤ (1 + (s : α) * (L * L * V * (δ * δ))) * ((develop dirs L v s).1 * (develop dirs L v s).1) := by
  have dd := OrderedFieldFacts.mul_pos H.width H.width
  have hK := OrderedFieldFacts.mul_pos H.turning dd
  intro s
  induction s with
  | zero =>
    intro _
    have z : ∀ u : ι → α, dot dirs u (fun _ => 0) = 0 := fun u => by
      have e := overDirections_mul (0 : α) u dirs
      calc dot dirs u (fun _ => 0) = overDirections dirs (fun i => 0 * u i) := overDirections_congr (fun i => by dsimp only; constructive_ring) dirs
        _ = 0 := by rw [e]; constructive_ring
    refine ⟨OrderedFieldFacts.le_refl, ?_, ?_⟩
    · show ((0 : Nat) : α) * _ ≤ dot dirs (v 0) (fun _ => 0)
      rw [z, Semiring.natCast_zero]; constructive_linarith
    · show dot dirs (fun _ => 0) (fun _ => 0) ≤ (1 + ((0 : Nat) : α) * _) * (1 * 1)
      rw [z, Semiring.natCast_zero]; constructive_linarith
  | succ s ih =>
    intro hs
    have hs' : s < M := Nat.lt_of_succ_lt hs
    obtain ⟨y1, pull, needle⟩ := ih hs'
    have never := H.never_stops s hs'
    have top := H.top_speed s hs'
    have turn := H.turns_gently s hs
    simp only [develop]
    generalize (develop dirs L v s).1 = y at y1 pull needle ⊢
    generalize (develop dirs L v s).2 = Y at y1 pull needle ⊢
    have LL := OrderedFieldFacts.mul_pos H.strength H.strength
    have y0 : 0 < y := by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
    have yy := OrderedFieldFacts.mul_pos y0 y0
    have cast : ((s + 1 : Nat) : α) = (s : α) + 1 := by rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    have s0 : (0 : α) ≤ (s : α) := OrderedFieldFacts.natCast_nonneg
    have sM : ((s + 1 : Nat) : α) ≤ (M : α) := OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_of_lt hs)
    rw [cast] at sM ⊢
    have V0 : 0 ≤ V * (δ * δ) := OrderedFieldFacts.le_trans (dot_self_nonneg dirs (v s)) top
    have η0 : 0 ≤ L * L * V * (δ * δ) := by have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt LL) V0; constructive_linarith
    have q0 : 0 ≤ dot dirs (v s) Y := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_nonneg s0 (OrderedFieldFacts.le_of_lt hK)) pull
    have Lq := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt H.strength) q0
    have small : (s : α) * (L * L * V * (δ * δ)) ≤ 3 := by
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_right sM η0
      have := H.fine_enough'; constructive_linarith
    have small' : ((s : α) + 1) * (L * L * V * (δ * δ)) ≤ 3 := by
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_right sM η0
      have := H.fine_enough'; constructive_linarith
    have needle4 : dot dirs Y Y ≤ 4 * (y * y) := by
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_right small (OrderedFieldFacts.le_of_lt yy); constructive_linarith
    -- the new needle
    have eN : dot dirs (fun i => Y i + L * y * v s i) (fun i => Y i + L * y * v s i)
        = dot dirs Y Y + 2 * (L * y) * dot dirs (v s) Y + L * y * (L * y) * dot dirs (v s) (v s) := by
      have := dot_square dirs (v s) Y (L * y) 1
      calc _ = dot dirs (fun i => L * y * v s i + 1 * Y i) (fun i => L * y * v s i + 1 * Y i) := by
              congr 1 <;> (funext i; constructive_ring)
        _ = _ := by rw [this]; constructive_ring
    have grown : dot dirs (fun i => Y i + L * y * v s i) (fun i => Y i + L * y * v s i)
        ≤ (1 + ((s : α) + 1) * (L * L * V * (δ * δ))) * ((y + L * dot dirs (v s) Y) * (y + L * dot dirs (v s) Y)) := by
      rw [eN]
      generalize dot dirs (v s) Y = q at pull q0 Lq ⊢
      have p1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left top (OrderedFieldFacts.mul_self_nonneg (L * y))
      have p2 : y * y + 2 * (y * (L * q)) ≤ (y + L * q) * (y + L * q) := by have := OrderedFieldFacts.mul_self_nonneg (L * q); constructive_linarith
      have t0 : 0 ≤ ((s : α) + 1) * (L * L * V * (δ * δ)) := OrderedFieldFacts.mul_nonneg (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith) η0
      have p3 := OrderedFieldFacts.mul_le_mul_of_nonneg_left p2 t0
      have p4 := OrderedFieldFacts.mul_nonneg t0 (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt y0) Lq)
      constructive_linarith
    have y0' : 0 < y + L * dot dirs (v s) Y := by constructive_linarith
    refine ⟨by constructive_linarith, ?_, grown⟩
    -- the new pull: the step gives, the turn takes
    have needle4' : dot dirs (fun i => Y i + L * y * v s i) (fun i => Y i + L * y * v s i) ≤ 4 * ((y + L * dot dirs (v s) Y) * (y + L * dot dirs (v s) Y)) := by
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_right small' (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos y0' y0')); constructive_linarith
    have cost := turn_costs_little dirs hK y0' turn needle4'
    have little := short_step_pulls_little dirs H.width y0 top needle4
    have e : dot dirs (v (s + 1)) (fun i => Y i + L * y * v s i)
        = dot dirs (fun i => v (s + 1) i - v s i) (fun i => Y i + L * y * v s i) + (dot dirs (v s) Y + L * y * dot dirs (v s) (v s)) := by
      rw [← dot_step, ← dot_add_left]; congr 1; funext i; constructive_ring
    rw [e]
    generalize dot dirs (fun i => v (s + 1) i - v s i) (fun i => Y i + L * y * v s i) = turnCost at cost ⊢
    generalize dot dirs (v s) Y = q at pull q0 Lq cost little ⊢
    have gives := OrderedFieldFacts.mul_le_mul_of_nonneg_left never (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos H.strength y0))
    have g1 : L * y * (c * (δ * δ)) = 4 * (K * (δ * δ) * y) := by
      calc _ = (L * c) * ((δ * δ) * y) := by constructive_ring
        _ = _ := by rw [H.strong_enough]; constructive_ring
    rw [g1] at gives
    have c1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left little (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos hK H.strength))
    have c2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left H.fine_enough (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos hK y0))
    have c3 := OrderedFieldFacts.mul_le_mul_of_nonneg_left y1 (OrderedFieldFacts.le_of_lt hK)
    constructive_linarith

/-- **How much it grows**, twice over: at least L·K·δ² for each pair of steps, the earlier and the later. -/
theorem SteadySteps.grows {dirs : List ι} {v : Nat → ι → α} {M : Nat} {δ c V K L : α} (H : SteadySteps dirs v M δ c V K L) : ∀ s, s ≤ M →
    2 + L * (K * (δ * δ)) * ((s : α) * ((s : α) - 1)) ≤ 2 * (develop dirs L v s).1
  | 0, _ => by
    show 2 + L * (K * (δ * δ)) * (((0 : Nat) : α) * (((0 : Nat) : α) - 1)) ≤ 2 * 1
    rw [Semiring.natCast_zero]; constructive_linarith
  | s + 1, hs => by
    have ih := H.grows s (Nat.le_of_succ_le hs)
    have p := OrderedFieldFacts.mul_le_mul_of_nonneg_left (H.invariant s hs).2.1 (OrderedFieldFacts.le_of_lt H.strength)
    simp only [develop]
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    constructive_linarith

end Growth

/-! ## 4. The layers behind a reading, and how little the far ones add -/

section Layers
variable {R ι : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem overDirections_rsum (F : Nat → ι → R) (s : Nat) : ∀ dirs, overDirections dirs (fun i => rsum (fun t => F t i) s) = rsum (fun t => overDirections dirs (F t)) s
  | [] => by show (0 : R) = rsum (fun _ => 0) s; rw [rsum_zero]
  | i :: dirs => by
    show rsum (fun t => F t i) s + overDirections dirs _ = rsum (fun t => F t i + overDirections dirs (F t)) s
    rw [overDirections_rsum F s dirs, rsum_add]

/-- **twoMore**: put two more steps, in equal directions, on top of a running quantity f.
    Formal: s ↦ Σ_{t < s} Σ_i (Σ_{r < t} f r · v r i) · v t i. -/
def twoMore (dirs : List ι) (v : Nat → ι → R) (f : Nat → R) : Nat → R :=
  rsum fun t => overDirections dirs fun i => rsum (fun r => f r * v r i) t * v t i

/-- Two more, n times over. -/
def twoMoreTimes (dirs : List ι) (v : Nat → ι → R) : Nat → (Nat → R) → Nat → R
  | 0, f => f
  | n + 1, f => twoMoreTimes dirs v n (twoMore dirs v f)

theorem twoMore_add (dirs : List ι) (v : Nat → ι → R) (f g : Nat → R) : twoMore dirs v (fun s => f s + g s) = fun s => twoMore dirs v f s + twoMore dirs v g s := by
  funext s; unfold twoMore
  rw [← rsum_add]; refine rsum_congr s fun t _ => ?_
  rw [← overDirections_add]; refine overDirections_congr (fun i => ?_) dirs
  rw [rsum_congr t fun r _ => show (f r + g r) * v r i = f r * v r i + g r * v r i by constructive_ring, rsum_add]; constructive_ring

theorem twoMore_mul (dirs : List ι) (v : Nat → ι → R) (c : R) (f : Nat → R) : twoMore dirs v (fun s => c * f s) = fun s => c * twoMore dirs v f s := by
  funext s; unfold twoMore
  rw [← rsum_mul]; refine rsum_congr s fun t _ => ?_
  rw [← overDirections_mul]; refine overDirections_congr (fun i => ?_) dirs
  rw [rsum_congr t fun r _ => show c * f r * v r i = c * (f r * v r i) by constructive_ring, rsum_mul]; constructive_ring

theorem twoMoreTimes_add_mul (dirs : List ι) (v : Nat → ι → R) (c : R) : ∀ (n : Nat) (f g : Nat → R),
    twoMoreTimes dirs v n (fun s => f s + c * g s) = fun s => twoMoreTimes dirs v n f s + c * twoMoreTimes dirs v n g s
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show twoMoreTimes dirs v n (twoMore dirs v fun s => f s + c * g s) = _
    rw [twoMore_add dirs v f (fun s => c * g s), twoMore_mul]; exact twoMoreTimes_add_mul dirs v c n _ _

theorem twoMoreTimes_twoMore (dirs : List ι) (v : Nat → ι → R) : ∀ (n : Nat) (f : Nat → R),
    twoMoreTimes dirs v n (twoMore dirs v f) = twoMore dirs v (twoMoreTimes dirs v n f)
  | 0, _ => rfl
  | n + 1, f => twoMoreTimes_twoMore dirs v n (twoMore dirs v f)

theorem pairedTotal_rsum (dirs : List ι) (c : Nat → R) (s : Nat) : ∀ (n : Nat) (F : Nat → List ι → R),
    pairedTotal dirs n (fun w => rsum (fun t => F t w * c t) s) = rsum (fun t => pairedTotal dirs n (F t) * c t) s
  | 0, _ => rfl
  | n + 1, F => by
    show overDirections dirs (fun i => pairedTotal dirs n fun w => rsum (fun t => F t (i :: i :: w) * c t) s) = _
    rw [overDirections_congr fun i => pairedTotal_rsum dirs c s n fun t w => F t (i :: i :: w), overDirections_rsum]
    refine rsum_congr s fun t _ => ?_
    rw [show pairedTotal dirs (n + 1) (F t) * c t = c t * pairedTotal dirs (n + 1) (F t) by constructive_ring]
    show _ = c t * overDirections dirs fun i => pairedTotal dirs n fun w => F t (i :: i :: w)
    rw [← overDirections_mul]; exact overDirections_congr (fun i => by constructive_ring) dirs

/-- The steps of a walk through the corners P. -/
def stepOf (P : Nat → ι → R) (s : Nat) (i : ι) : R := P (s + 1) i - P s i

/-- **Two more, n times over, is one layer of the aggregates**: the entries at every word of n equal pairs, added up. -/
theorem twoMoreTimes_one_eq_pairedTotal (dirs : List ι) (P : Nat → ι → R) : ∀ (n s : Nat),
    twoMoreTimes dirs (stepOf P) n (fun _ => 1) s = pairedTotal dirs n fun w => walkSum P w s
  | 0, _ => rfl
  | n + 1, s => by
    show twoMoreTimes dirs (stepOf P) n (twoMore dirs (stepOf P) fun _ => 1) s = overDirections dirs fun i => pairedTotal dirs n fun w => walkSum P (i :: i :: w) s
    rw [twoMoreTimes_twoMore]
    have e : ∀ i, pairedTotal dirs n (fun w => walkSum P (i :: i :: w) s)
        = rsum (fun t => rsum (fun r => twoMoreTimes dirs (stepOf P) n (fun _ => 1) r * stepOf P r i) t * stepOf P t i) s := fun i => by
      refine (pairedTotal_rsum dirs (fun t => stepOf P t i) s n fun t w => walkSum P (i :: w) t).trans (rsum_congr s fun t _ => ?_)
      rw [show pairedTotal dirs n (fun w => walkSum P (i :: w) t) = _ from pairedTotal_rsum dirs (fun r => stepOf P r i) t n fun r w => walkSum P w r]
      exact congrArg (· * stepOf P t i) (rsum_congr t fun r _ => by rw [twoMoreTimes_one_eq_pairedTotal dirs P n r])
    rw [overDirections_congr e, overDirections_rsum]; rfl

/-- The size and the needle, as running sums. -/
theorem develop_eq_sums (dirs : List ι) (L : R) (v : Nat → ι → R) : ∀ s,
    (develop dirs L v s).1 = 1 + L * L * twoMore dirs v (fun r => (develop dirs L v r).1) s ∧
      ∀ i, (develop dirs L v s).2 i = L * rsum (fun r => (develop dirs L v r).1 * v r i) s
  | 0 => ⟨by show (1 : R) = 1 + L * L * 0; constructive_ring, fun i => by show (0 : R) = L * 0; constructive_ring⟩
  | s + 1 => by
    obtain ⟨h1, h2⟩ := develop_eq_sums dirs L v s
    constructor
    · show (develop dirs L v s).1 + L * dot dirs (v s) (develop dirs L v s).2 = 1 + L * L * (twoMore dirs v (fun r => (develop dirs L v r).1) s + _)
      rw [h1, funext h2]
      have : dot dirs (v s) (fun i => L * rsum (fun r => (develop dirs L v r).1 * v r i) s)
          = L * overDirections dirs fun i => rsum (fun r => (develop dirs L v r).1 * v r i) s * v s i := by
        rw [← overDirections_mul]; exact overDirections_congr (fun i => by dsimp only; constructive_ring) dirs
      rw [this]; constructive_ring
    · intro i
      show (develop dirs L v s).2 i + L * (develop dirs L v s).1 * v s i = L * (rsum _ s + (develop dirs L v s).1 * v s i)
      rw [h2]; constructive_ring

/-- **A reading is its layers and a remainder**: the first N layers of equal pairs, each times its power of the strength, and
    what the later ones hold. -/
theorem develop_eq_layers_add_remainder (dirs : List ι) (L : R) (v : Nat → ι → R) : ∀ (N s : Nat),
    (develop dirs L v s).1 = rsum (fun n => (L * L) ^ n * twoMoreTimes dirs v n (fun _ => 1) s) N
      + (L * L) ^ N * twoMoreTimes dirs v N (fun r => (develop dirs L v r).1) s
  | 0, s => by show _ = 0 + (L * L) ^ 0 * (develop dirs L v s).1; rw [OrderedFieldFacts.pow_zero]; constructive_ring
  | N + 1, s => by
    have e : twoMoreTimes dirs v N (fun r => (develop dirs L v r).1) s
        = twoMoreTimes dirs v N (fun _ => 1) s + L * L * twoMoreTimes dirs v (N + 1) (fun r => (develop dirs L v r).1) s := by
      have := congrFun (twoMoreTimes_add_mul dirs v (L * L) N (fun _ => 1) (twoMore dirs v fun r => (develop dirs L v r).1)) s
      rw [← funext fun r => (develop_eq_sums dirs L v r).1] at this; exact this
    rw [develop_eq_layers_add_remainder dirs L v N s, e]
    show _ = rsum _ N + (L * L) ^ N * _ + _
    rw [OrderedFieldFacts.pow_succ]; constructive_ring

end Layers

section Tail
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- Within b either side of 0. -/
def Within (x b : α) : Prop := -b ≤ x ∧ x ≤ b

theorem Within.mul {x b y e : α} (hx : Within x b) (hy : Within y e) : Within (x * y) (b * e) :=
  Limits.SeriesProduct.mul_within hx hy

theorem overDirections_within {f : ι → α} {b : α} (h : ∀ i, Within (f i) b) : ∀ dirs : List ι, Within (overDirections dirs f) ((dirs.length : α) * b)
  | [] => by
    show -((((0 : Nat) : α)) * b) ≤ 0 ∧ 0 ≤ ((0 : Nat) : α) * b
    rw [Semiring.natCast_zero]; constructor <;> constructive_linarith
  | i :: dirs => by
    have ih := overDirections_within h dirs
    have hi := h i
    show -(((dirs.length + 1 : Nat) : α) * b) ≤ f i + _ ∧ f i + _ ≤ ((dirs.length + 1 : Nat) : α) * b
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    unfold Within at ih hi
    constructor <;> constructive_linarith

/-- What the far layers need: every step is at most e in each direction, and the growth rate x leaves room. -/
structure RoomToGrow (dirs : List ι) (v : Nat → ι → α) (M : Nat) (L e x : α) : Prop where
  strength : 0 ≤ L
  small : 0 ≤ e
  steps : ∀ s, s < M → ∀ i, Within (v s i) e
  room : 4 * (L * e * ((dirs.length : α) + 1)) ≤ x

theorem RoomToGrow.rate_nonneg {dirs : List ι} {v : Nat → ι → α} {M : Nat} {L e x : α} (H : RoomToGrow dirs v M L e x) :
    0 ≤ L * e ∧ 0 ≤ L * e * (dirs.length : α) ∧ 0 ≤ x := by
  have h1 := OrderedFieldFacts.mul_nonneg H.strength H.small
  have h2 := OrderedFieldFacts.mul_nonneg h1 (OrderedFieldFacts.natCast_nonneg (α := α) (a := dirs.length))
  have := H.room
  exact ⟨h1, h2, by constructive_linarith⟩

/-- A running sum whose steps are at most a share of the growth of (1 + x)^s stays under that share. -/
theorem rsum_within_power {c : Nat → α} {A x : α} {m : Nat} (hA : 0 ≤ A) (h : ∀ t, t < m → Within (c t) (A * x * (1 + x) ^ t)) :
    Within (rsum c m) (A * (1 + x) ^ m) := by
  have r := rsum_within_total_rise (c := c) (V := fun t => A * (1 + x) ^ t) (m := m) fun t ht => by
    have := h t ht
    unfold Within at this
    rw [OrderedFieldFacts.pow_succ]
    constructor <;> constructive_linarith
  rw [OrderedFieldFacts.pow_zero] at r
  constructor <;> constructive_linarith

/-- **Two more steps cost a factor of sixteen**, at any strength, once the growth rate leaves room for them. -/
theorem RoomToGrow.twoMore_within {dirs : List ι} {v : Nat → ι → α} {M : Nat} {L e x : α} (H : RoomToGrow dirs v M L e x) {f : Nat → α} {A : α} (hA : 0 ≤ A)
    (hf : ∀ s, s ≤ M → Within (f s) (A * (1 + x) ^ s)) (s : Nat) (hs : s ≤ M) : Within (L * L * twoMore dirs v f s) (A * (1 / 16) * (1 + x) ^ s) := by
  obtain ⟨r1, r2, x0⟩ := H.rate_nonneg
  have room := H.room
  have pow0 : ∀ t : Nat, 0 ≤ A * (1 + x) ^ t := fun t => OrderedFieldFacts.mul_nonneg hA (OrderedFieldFacts.pow_nonneg (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith))
  have inner : ∀ t, t ≤ M → ∀ i, Within (L * rsum (fun r => f r * v r i) t) (A * (1 / 4) * (1 + x) ^ t) := fun t ht i => by
    rw [← rsum_mul]
    refine rsum_within_power (by constructive_linarith) fun r hr => ?_
    have hr' := Nat.lt_of_lt_of_le hr ht
    have b := ((hf r (Nat.le_of_lt hr')).mul (H.steps r hr' i))
    have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.1 H.strength
    have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.2 H.strength
    have w := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 4 * (L * e) ≤ x by constructive_linarith) (pow0 r)
    constructor <;> constructive_linarith
  unfold twoMore; rw [← rsum_mul]
  refine rsum_within_power (by constructive_linarith) fun t ht => ?_
  have ht' := Nat.lt_of_lt_of_le ht hs
  have b := overDirections_within (fun i => (inner t (Nat.le_of_lt ht') i).mul (H.steps t ht' i)) dirs
  rw [show L * L * overDirections dirs (fun i => rsum (fun r => f r * v r i) t * v t i)
      = L * overDirections dirs (fun i => L * rsum (fun r => f r * v r i) t * v t i) by
    rw [← overDirections_mul, ← overDirections_mul]; exact overDirections_congr (fun i => by constructive_ring) dirs]
  have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.1 H.strength
  have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.2 H.strength
  have w := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 4 * (L * e * (dirs.length : α)) ≤ x by constructive_linarith) (pow0 t)
  constructor <;> constructive_linarith

theorem RoomToGrow.twoMoreTimes_within {dirs : List ι} {v : Nat → ι → α} {M : Nat} {L e x : α} (H : RoomToGrow dirs v M L e x) : ∀ (n : Nat) (w : α) (f : Nat → α) (A : α), 0 ≤ A →
    (∀ s, s ≤ M → Within (w * f s) (A * (1 + x) ^ s)) → ∀ s, s ≤ M → Within (w * (L * L) ^ n * twoMoreTimes dirs v n f s) (A * (1 / 16) ^ n * (1 + x) ^ s)
  | 0, w, f, A, _, hf, s, hs => by
    show Within (w * (L * L) ^ 0 * f s) _
    rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero, show w * 1 * f s = w * f s by constructive_ring, show A * 1 = A by constructive_ring]
    exact hf s hs
  | n + 1, w, f, A, hA, hf, s, hs => by
    have h := H.twoMoreTimes_within n (w * (L * L)) (twoMore dirs v f) (A * (1 / 16)) (by constructive_linarith) (fun s hs => by
      have := H.twoMore_within hA hf s hs
      rw [twoMore_mul] at this
      rw [show w * (L * L) * twoMore dirs v f s = L * L * (w * twoMore dirs v f s) by constructive_ring]; exact this) s hs
    rw [show w * (L * L) * (L * L) ^ n * twoMoreTimes dirs v n (twoMore dirs v f) s = w * (L * L) ^ (n + 1) * twoMoreTimes dirs v (n + 1) f s by
      rw [OrderedFieldFacts.pow_succ]; show _ = w * _ * twoMoreTimes dirs v n (twoMore dirs v f) s; constructive_ring,
      show A * (1 / 16) * (1 / 16) ^ n = A * (1 / 16 : α) ^ (n + 1) by rw [OrderedFieldFacts.pow_succ]; constructive_ring] at h
    exact h

/-- The reading itself grows no faster than (1 + x)^s. -/
theorem RoomToGrow.develop_within {dirs : List ι} {v : Nat → ι → α} {M : Nat} {L e x : α} (H : RoomToGrow dirs v M L e x) : ∀ s, s ≤ M →
    Within (develop dirs L v s).1 (1 * (1 + x) ^ s) ∧ ∀ i, Within ((develop dirs L v s).2 i) (1 / 4 * (1 + x) ^ s)
  | 0, _ => by
    rw [OrderedFieldFacts.pow_zero]
    refine ⟨?_, fun i => ?_⟩
    · show -(1 * 1 : α) ≤ 1 ∧ (1 : α) ≤ 1 * 1; constructor <;> constructive_linarith
    · show -(1 / 4 * 1 : α) ≤ 0 ∧ (0 : α) ≤ 1 / 4 * 1; constructor <;> constructive_linarith
  | s + 1, hs => by
    obtain ⟨h1, h2⟩ := H.develop_within s (Nat.le_of_succ_le hs)
    obtain ⟨r1, r2, x0⟩ := H.rate_nonneg
    have room := H.room
    have p0 : (0 : α) ≤ (1 + x) ^ s := OrderedFieldFacts.pow_nonneg (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
    have w := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 4 * (L * e * (dirs.length : α)) ≤ x by constructive_linarith) p0
    have w' := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 4 * (L * e) ≤ x by constructive_linarith) p0
    have xp := OrderedFieldFacts.mul_nonneg p0 x0
    rw [OrderedFieldFacts.pow_succ]; simp only [develop]
    refine ⟨?_, fun i => ?_⟩
    · have b := overDirections_within (fun i => (H.steps s hs i).mul (h2 i)) dirs
      have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.1 H.strength
      have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.2 H.strength
      unfold Within at h1 ⊢; unfold dot
      constructor <;> constructive_linarith
    · have b := h1.mul (H.steps s hs i)
      have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.1 H.strength
      have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.2 H.strength
      have h2 := h2 i
      unfold Within at h2 ⊢
      constructor <;> constructive_linarith

/-- **The far layers add little**: past the first N layers of equal pairs, a reading holds at most (1/16)^N of (1 + x)^s. -/
theorem RoomToGrow.remainder_within {dirs : List ι} {v : Nat → ι → α} {M : Nat} {L e x : α} (H : RoomToGrow dirs v M L e x) (N s : Nat) (hs : s ≤ M) :
    (develop dirs L v s).1 ≤ rsum (fun n => (L * L) ^ n * twoMoreTimes dirs v n (fun _ => 1) s) N + (1 / 16) ^ N * (1 + x) ^ s := by
  have h := (H.twoMoreTimes_within N 1 (fun r => (develop dirs L v r).1) 1 (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one)
    (fun r hr => by rw [OrderedFieldFacts.one_mul (develop dirs L v r).1]; exact (H.develop_within r hr).1) s hs).2
  have e := develop_eq_layers_add_remainder dirs L v N s
  rw [e]; constructive_linarith

/-- Short of a half, compound growth is at most twice simple growth. -/
theorem power_le_twice_simple {h : α} (h0 : 0 ≤ h) : ∀ s : Nat, (s : α) * h ≤ 1 / 2 → (1 + h) ^ s ≤ 1 + 2 * ((s : α) * h)
  | 0, _ => by rw [OrderedFieldFacts.pow_zero, Semiring.natCast_zero]; constructive_linarith
  | s + 1, hs => by
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one] at hs ⊢
    have ih := power_le_twice_simple h0 s (by constructive_linarith)
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + h by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show (s : α) * h ≤ 1 / 2 by constructive_linarith) h0
    rw [OrderedFieldFacts.pow_succ]; constructive_linarith

theorem power_le_of_doubling {h : α} (h0 : 0 ≤ h) (n : Nat) (hn : (boxCount n : α) * h ≤ 1 / 2) : ∀ k, (1 + h) ^ boxCount (n + k) ≤ (2 : α) ^ boxCount k
  | 0 => by
    have := power_le_twice_simple h0 (boxCount n) hn
    show (1 + h) ^ boxCount n ≤ (2 : α) ^ 1
    rw [OrderedFieldFacts.pow_one]; constructive_linarith
  | k + 1 => by
    have ih := power_le_of_doubling h0 n hn k
    have p : (0 : α) ≤ (1 + h) ^ boxCount (n + k) := OrderedFieldFacts.pow_nonneg (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
    have q : (0 : α) ≤ (2 : α) ^ boxCount k := OrderedFieldFacts.pow_nonneg (OrderedFieldFacts.ofNat_nonneg 2)
    have d : ∀ (y : α) (m : Nat), y ^ (2 * m) = y ^ m * y ^ m := fun y m => by rw [Nat.two_mul, OrderedFieldFacts.pow_add]
    show (1 + h) ^ (2 * boxCount (n + k)) ≤ (2 : α) ^ (2 * boxCount k)
    rw [d, d]
    exact OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left ih p) (OrderedFieldFacts.mul_le_mul_of_nonneg_right ih q)

theorem boxWidth_mul_boxCount_early (a b : α) (k : Nat) : ∀ n, (boxCount n : α) * boxWidth a b (n + k) = boxWidth a b k
  | 0 => by show ((1 : Nat) : α) * boxWidth a b (0 + k) = _; rw [Semiring.natCast_one, Nat.zero_add]; constructive_ring
  | n + 1 => by
    have ih := boxWidth_mul_boxCount_early a b k n
    rw [show n + 1 + k = n + k + 1 from Nat.succ_add n k]
    simp only [boxWidth, boxCount]
    have c : ((2 * boxCount n : Nat) : α) = 2 * (boxCount n : α) := by rw [OrderedFieldFacts.natCast_mul, ← Semiring.ofNat_eq_natCast 2]
    rw [c]; constructive_linarith

/-! ## 5. Finding the entry -/

/-- A word with every letter written twice. -/
def inEqualPairs : List ι → List ι
  | [] => []
  | i :: u => i :: i :: inEqualPairs u

theorem inEqualPairs_append (u' : List ι) : ∀ u, inEqualPairs (u ++ u') = inEqualPairs u ++ inEqualPairs u'
  | [] => rfl
  | i :: u => by show i :: i :: inEqualPairs (u ++ u') = _; rw [inEqualPairs_append u' u]; rfl

theorem inEqualPairs_reverse : ∀ u : List ι, (inEqualPairs u).reverse = inEqualPairs u.reverse
  | [] => rfl
  | i :: u => by
    show (i :: i :: inEqualPairs u).reverse = _
    rw [List.reverse_cons, List.reverse_cons, List.reverse_cons, inEqualPairs_append, inEqualPairs_reverse u, List.append_assoc]; rfl

theorem inEqualPairs_length : ∀ u : List ι, (inEqualPairs u).length = 2 * u.length
  | [] => rfl
  | i :: u => by show (inEqualPairs u).length + 1 + 1 = 2 * (u.length + 1); rw [inEqualPairs_length u]; constructive_linarith

theorem overDirections_lt_somewhere {f : ι → α} {c : α} : ∀ dirs : List ι, (dirs.length : α) * c < overDirections dirs f → ∃ i, c < f i
  | [], h => by
    have h' : ((0 : Nat) : α) * c < 0 := h
    rw [Semiring.natCast_zero, OrderedFieldFacts.zero_mul] at h'; exact absurd h' (OrderedFieldFacts.lt_irrefl _)
  | i :: dirs, h => by
    have h' : ((dirs.length + 1 : Nat) : α) * c < f i + overDirections dirs f := h
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one] at h'
    by_cases hi : f i ≤ c
    · exact overDirections_lt_somewhere dirs (by constructive_linarith)
    · exact ⟨i, OrderedFieldFacts.lt_of_not_le hi⟩

theorem pairedTotal_lt_somewhere (dirs : List ι) (c : α) : ∀ (n : Nat) (F : List ι → α), (dirs.length : α) ^ n * c < pairedTotal dirs n F →
    ∃ u : List ι, u.length = n ∧ c < F (inEqualPairs u)
  | 0, F, h => ⟨[], rfl, by rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.one_mul] at h; exact h⟩
  | n + 1, F, h => by
    obtain ⟨i, hi⟩ := overDirections_lt_somewhere (c := (dirs.length : α) ^ n * c) dirs (by
      rw [OrderedFieldFacts.pow_succ] at h
      exact (show (dirs.length : α) * ((dirs.length : α) ^ n * c) = (dirs.length : α) ^ n * (dirs.length : α) * c by constructive_ring) ▸ h)
    obtain ⟨u, hu, hc⟩ := pairedTotal_lt_somewhere dirs c n _ hi
    exact ⟨i :: u, congrArg (· + 1) hu, hc⟩

theorem rsum_lt_somewhere {f g : Nat → α} : ∀ N, rsum f N < rsum g N → ∃ n, n < N ∧ f n < g n
  | 0, h => absurd h (OrderedFieldFacts.lt_irrefl _)
  | N + 1, h => by
    have h' : rsum f N + f N < rsum g N + g N := h
    by_cases hN : g N ≤ f N
    · obtain ⟨n, hn, hl⟩ := rsum_lt_somewhere N (show rsum f N < rsum g N by constructive_linarith)
      exact ⟨n, Nat.lt_succ_of_lt hn, hl⟩
    · exact ⟨N, Nat.lt_succ_self N, OrderedFieldFacts.lt_of_not_le hN⟩

end Tail

/-! ## 6. A steady curve -/

section SteadyCurve
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **Steady**: a curve that never stops and turns gently, seen in the listed directions.
    Plain words: over any short enough time it gets somewhere, at no less than a set speed; and two neighbouring short stretches of the
    same length are almost the same step. Nothing is said about the long run: it may cross itself or come back to where it started.
    Formal: |γ(t) − γ(s)|² ≥ slowest·(t − s)² when t − s ≤ reachIn, and |γ(s + 2h) − 2γ(s + h) + γ(s)| ≤ turning·h².
    Standard terms: speed bounded away from 0, and a bound on the acceleration, both written with differences. -/
structure Curve.Steady {a b : α} (C : Curve ι a b) (dirs : List ι) where
  /-- **slowest**: the square of a speed the curve never drops below. -/
  slowest : α
  slowest_pos : 0 < slowest
  /-- **reachIn**: how short a stretch must be for that speed to show. -/
  reachIn : α
  reachIn_pos : 0 < reachIn
  /-- **turning**: a bound on how fast the direction or the speed changes. -/
  turning : α
  turning_nonneg : 0 ≤ turning
  never_stops : ∀ s t, a ≤ s → s ≤ t → t ≤ b → t - s ≤ reachIn →
    slowest * ((t - s) * (t - s)) ≤ dot dirs (fun i => C.place i t - C.place i s) (fun i => C.place i t - C.place i s)
  turns_gently : ∀ s h, a ≤ s → 0 ≤ h → s + h + h ≤ b →
    dot dirs (fun i => C.place i (s + h + h) - C.place i (s + h) - (C.place i (s + h) - C.place i s))
      (fun i => C.place i (s + h + h) - C.place i (s + h) - (C.place i (s + h) - C.place i s)) ≤ turning * (h * h) * (turning * (h * h))

namespace Curve
variable {a b : α} (C : Curve ι a b)

/-- One bound on how far cuts can move an entry serves every word up to a given length. -/
theorem spread_bounded : ∀ n : Nat, ∃ S, 0 ≤ S ∧ ∀ w : List ι, w.length ≤ n → C.spread w ≤ S ∧ C.size w ≤ S
  | 0 => ⟨1, OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one, fun w h => match w with
    | [] => ⟨OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one, OrderedFieldFacts.le_refl⟩
    | _ :: _ => absurd h (Nat.not_succ_le_zero _)⟩
  | n + 1 => by
    obtain ⟨S, S0, hS⟩ := spread_bounded n
    have R0 := C.reach_nonneg
    have p0 := C.speed_nonneg
    have SR := OrderedFieldFacts.mul_nonneg S0 R0
    have Sp := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg S0 p0) R0
    refine ⟨1 + S * C.reach + 2 * (S * C.speed * C.reach) + (S * C.speed * C.reach) * 2, by constructive_linarith, fun w h => ?_⟩
    match w with
    | [] => exact ⟨by show (0 : α) ≤ _; constructive_linarith, by show (1 : α) ≤ _; constructive_linarith⟩
    | [j] =>
      obtain ⟨h1, h2⟩ := hS [] (Nat.zero_le n)
      have a1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 R0
      have a2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right h2 R0
      refine ⟨?_, ?_⟩
      · show (C.spread [] + 2 * 0) * C.reach ≤ _; constructive_linarith
      · show C.size [] * C.reach ≤ _; constructive_linarith
    | j :: i :: w =>
      obtain ⟨h1, h2⟩ := hS (i :: w) (Nat.le_of_succ_le_succ h)
      obtain ⟨_, h3⟩ := hS w (Nat.le_of_succ_le (Nat.le_of_succ_le_succ h))
      have a1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 R0
      have a2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right h2 R0
      have a3 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.mul_le_mul_of_nonneg_right h3 p0) R0
      refine ⟨?_, ?_⟩
      · show (C.spread (i :: w) + 2 * (C.size w * C.speed)) * C.reach ≤ _; constructive_linarith
      · show C.size (i :: w) * C.reach ≤ _; constructive_linarith

theorem layerAggregates_entry_eq (w : List ι) (hw : w ≠ []) : C.layerAggregates.entry w = BracketConstructiveReal.mk (C.entryBracket w.reverse) := by
  match w with
  | [] => exact absurd rfl hw
  | _ :: _ => rfl

/-- **A steady curve leaves a mark.**
    Plain words: a curve that never stops and turns gently has an entry in its layer aggregates that is visibly above zero. It is found at a word
    whose letters come in equal pairs, up to a length fixed by the slowest speed, the turning, the top speed and the time.
    Formal: some word i i j j … and some step n of a bracket for the entry there have a lower end above 0. -/
theorem yield_positive_entry_of_steady_curve {dirs : List ι} (H : C.Steady dirs) (hab : a < b) :
    ∃ (u : List ι) (x : Bracket α) (n : Nat), BracketConstructiveReal.mk x = C.layerAggregates.entry (inEqualPairs u) ∧ 0 < x.lo n := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have T0 : 0 < b - a := by constructive_linarith
  have sp0 := C.speed_nonneg
  have d0 : (0 : α) ≤ (dirs.length : α) := OrderedFieldFacts.natCast_nonneg
  -- the strength
  obtain ⟨K, K0, Kt⟩ : ∃ K, 0 < K ∧ H.turning ≤ K := ⟨H.turning + 1, by have := H.turning_nonneg; constructive_linarith, by constructive_linarith⟩
  obtain ⟨L, L0, Lc⟩ : ∃ L, 0 < L ∧ L * H.slowest = 4 * K := by
    have inv := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt H.slowest_pos)
    refine ⟨4 * K * H.slowest⁻¹, OrderedFieldFacts.mul_pos (OrderedFieldFacts.ofNat_mul_pos 3 K0) (OrderedFieldFacts.inv_pos_of_pos H.slowest_pos), ?_⟩
    rw [OrderedFieldFacts.mul_assoc, inv]; constructive_ring
  have LL := OrderedFieldFacts.mul_pos L0 L0
  obtain ⟨V, hV⟩ : ∃ V, V = (dirs.length : α) * (C.speed * C.speed) := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; exact OrderedFieldFacts.mul_nonneg d0 (OrderedFieldFacts.mul_nonneg sp0 sp0)
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 4 * (L * C.speed * ((dirs.length : α) + 1)) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by
    rw [hμ]; exact OrderedFieldFacts.ofNat_mul_nonneg 4 (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt L0) sp0) (by constructive_linarith))
  have shrink : ∀ A ε : α, 0 < ε → ∃ n, A * boxWidth a b n ≤ ε := fun A =>
    halving_to_zero (fun j => A * boxWidth a b j) fun j => by simp only [boxWidth]; constructive_linarith
  obtain ⟨k, hk⟩ := shrink μ (1 / 2) (by constructive_linarith)
  -- how much the reading grows, whatever the cut
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = L * K * ((b - a) * (b - a)) * (1 / 4) := ⟨_, rfl⟩
  have γ0 : 0 < γ := by
    have := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos L0 K0) (OrderedFieldFacts.mul_pos T0 T0)
    rw [hγ]; constructive_linarith
  -- how many layers can matter
  have B0 : (0 : α) < 2 ^ boxCount k := OrderedFieldFacts.pow_pos (OrderedFieldFacts.ofNat_pos 1)
  obtain ⟨N, hN⟩ := halving_to_zero (fun j => (1 / 16 : α) ^ j * 2 ^ boxCount k) (fun j => by
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.pow_nonneg (n := j) (show (0 : α) ≤ 1 / 16 by constructive_linarith)) (OrderedFieldFacts.le_of_lt B0)
    rw [OrderedFieldFacts.pow_succ]; constructive_linarith) (γ * (1 / 2)) (by constructive_linarith)
  -- what one entry must then hold
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = rsum (fun n => (L * L) ^ n * (dirs.length : α) ^ n) N := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by
    rw [hQ]; exact rsum_nonneg _ _ fun n _ => OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.pow_nonneg (OrderedFieldFacts.le_of_lt LL)) (OrderedFieldFacts.pow_nonneg d0)
  obtain ⟨η, η0, ηQ⟩ : ∃ η, 0 < η ∧ η * (Q + 1) = γ * (1 / 4) := by
    have Q1 : 0 < Q + 1 := by constructive_linarith
    have inv := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt Q1)
    refine ⟨γ * (1 / 4) * (Q + 1)⁻¹, OrderedFieldFacts.mul_pos (by constructive_linarith) (OrderedFieldFacts.inv_pos_of_pos Q1), ?_⟩
    rw [OrderedFieldFacts.mul_assoc, inv]; constructive_ring
  obtain ⟨S, S0, hS⟩ := C.spread_bounded (2 * N)
  -- how fine to cut
  obtain ⟨n1, h1⟩ := shrink 1 H.reachIn H.reachIn_pos
  obtain ⟨n2, h2⟩ := shrink (L * (V + 4)) 1 one0
  obtain ⟨n3, h3⟩ := shrink (L * L * V * (b - a)) 3 (OrderedFieldFacts.ofNat_pos 2)
  obtain ⟨n4, h4⟩ := shrink (2 * S) (η * (1 / 2)) (by constructive_linarith)
  let k' := n1 + n2 + n3 + n4 + 1
  let n := k' + k
  have fine : ∀ {A : α} {m : Nat}, 0 ≤ A → m ≤ n → A * boxWidth a b n ≤ A * boxWidth a b m := fun hA hm =>
    OrderedFieldFacts.mul_le_mul_of_nonneg_left (boxWidth_anti C.le hm) hA
  have f1 := OrderedFieldFacts.le_trans (fine (m := n1) (OrderedFieldFacts.le_of_lt one0) (by show n1 ≤ n1 + n2 + n3 + n4 + 1 + k; constructive_linarith)) h1
  have f2 := OrderedFieldFacts.le_trans (fine (m := n2) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt L0) (by constructive_linarith : 0 ≤ V + 4)) (by show n2 ≤ n1 + n2 + n3 + n4 + 1 + k; constructive_linarith)) h2
  have f3 := OrderedFieldFacts.le_trans (fine (m := n3) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt LL) V0) (OrderedFieldFacts.le_of_lt T0)) (by show n3 ≤ n1 + n2 + n3 + n4 + 1 + k; constructive_linarith)) h3
  have f4 : 2 * S * boxWidth a b n ≤ η * (1 / 2) := OrderedFieldFacts.le_trans (fine (m := n4) (OrderedFieldFacts.ofNat_mul_nonneg 2 S0) (by show n4 ≤ n1 + n2 + n3 + n4 + 1 + k; constructive_linarith)) h4
  have count := boxWidth_mul_count a b n
  have cut := boxPoint_isCut C.le n
  have next := fun s => boxPoint_succ a b n s
  have two : (2 : α) ≤ (boxCount n : α) := by
    have c : boxCount n = 2 * boxCount (n - 1) := by
      show boxCount (n1 + n2 + n3 + n4 + 1 + k) = 2 * boxCount (n1 + n2 + n3 + n4 + 1 + k - 1)
      rw [show n1 + n2 + n3 + n4 + 1 + k = n1 + n2 + n3 + n4 + k + 1 by constructive_linarith]; rfl
    have p := IntegralRules.boxCount_pos (n - 1)
    have : 2 ≤ boxCount n := by rw [c]; constructive_linarith
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) this
    rwa [← Semiring.ofNat_eq_natCast 2] at this
  have δ0 : 0 < boxWidth a b n := by
    rcases OrderedFieldFacts.lt_or_eq_of_le (boxWidth_nonneg C.le n) with h | h
    · exact h
    · rw [← h, OrderedFieldFacts.zero_mul] at count; rw [← count] at T0; exact absurd T0 (OrderedFieldFacts.lt_irrefl _)
  have power : (1 + μ * boxWidth a b n) ^ boxCount n ≤ 2 ^ boxCount k :=
    power_le_of_doubling (OrderedFieldFacts.mul_nonneg μ0 (OrderedFieldFacts.le_of_lt δ0)) k' (by
      have e := boxWidth_mul_boxCount_early a b k k'
      calc (boxCount k' : α) * (μ * boxWidth a b n) = μ * ((boxCount k' : α) * boxWidth a b (k' + k)) := by constructive_ring
        _ = μ * boxWidth a b k := by rw [e]
        _ ≤ 1 / 2 := hk) k
  generalize hδ : boxWidth a b n = δ at *
  generalize hM : boxCount n = M at *
  let P := C.corners (boxPoint a b n)
  have moves : ∀ s, s < M → ∀ i, Within (stepOf P s i) (C.speed * δ) := fun s hs i => by
    have h := C.steady i _ _ (cut.inside s (Nat.le_of_lt hs)).1 (cut.rises s hs) (cut.inside (s + 1) hs).2
    rw [next] at h
    show -(C.speed * δ) ≤ C.place i (boxPoint a b n (s + 1)) - C.place i (boxPoint a b n s) ∧ C.place i (boxPoint a b n (s + 1)) - C.place i (boxPoint a b n s) ≤ C.speed * δ
    rw [next]; constructor <;> constructive_linarith
  have steady : SteadySteps dirs (stepOf P) M δ H.slowest V K L := {
    width := δ0, turning := K0, strength := L0, strong_enough := Lc
    never_stops := fun s hs => by
      have h := H.never_stops _ _ (cut.inside s (Nat.le_of_lt hs)).1 (cut.rises s hs) (cut.inside (s + 1) hs).2 (by rw [next]; constructive_linarith)
      have e : boxPoint a b n (s + 1) - boxPoint a b n s = δ := by rw [next]; constructive_ring
      rw [e] at h; exact h
    top_speed := fun s hs => by
      have h := (overDirections_within (fun i => (moves s hs i).mul (moves s hs i)) dirs).2
      show overDirections dirs (fun i => stepOf P s i * stepOf P s i) ≤ V * (δ * δ)
      rw [hV]; constructive_linarith
    turns_gently := fun s hs => by
      have hs' := Nat.lt_of_succ_lt hs
      have top := (cut.inside (s + 1 + 1) hs).2
      rw [next, next] at top
      have h := H.turns_gently _ δ (cut.inside s (Nat.le_of_lt hs')).1 (OrderedFieldFacts.le_of_lt δ0) top
      have dd := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt δ0) (OrderedFieldFacts.le_of_lt δ0)
      have m1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right Kt dd
      have m0 := OrderedFieldFacts.mul_nonneg H.turning_nonneg dd
      have m2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left m1 m0
      have m3 := OrderedFieldFacts.mul_le_mul_of_nonneg_right m1 (OrderedFieldFacts.le_trans m0 m1)
      have e : ∀ i, stepOf P (s + 1) i - stepOf P s i
          = C.place i (boxPoint a b n s + δ + δ) - C.place i (boxPoint a b n s + δ) - (C.place i (boxPoint a b n s + δ) - C.place i (boxPoint a b n s)) := fun i => by
        show C.place i (boxPoint a b n (s + 1 + 1)) - C.place i (boxPoint a b n (s + 1)) - (C.place i (boxPoint a b n (s + 1)) - C.place i (boxPoint a b n s)) = _
        rw [next, next]
      rw [funext e]; exact OrderedFieldFacts.le_trans h (OrderedFieldFacts.le_trans m2 m3)
    fine_enough := by constructive_linarith
    fine_enough' := by
      calc (M : α) * (L * L * V * (δ * δ)) = L * L * V * (δ * (M : α)) * δ := by constructive_ring
        _ = L * L * V * (b - a) * δ := by rw [count]
        _ ≤ 3 := f3 }
  have room : RoomToGrow dirs (stepOf P) M L (C.speed * δ) (μ * δ) := {
    strength := OrderedFieldFacts.le_of_lt L0, small := OrderedFieldFacts.mul_nonneg sp0 (OrderedFieldFacts.le_of_lt δ0), steps := moves
    room := by rw [hμ]; constructive_linarith }
  -- the reading has grown, and the first N layers must show it
  have grown := steady.grows M (Nat.le_refl M)
  have rem := room.remainder_within N M (Nat.le_refl M)
  have pn := OrderedFieldFacts.mul_le_mul_of_nonneg_left power (OrderedFieldFacts.pow_nonneg (n := N) (show (0 : α) ≤ 1 / 16 by constructive_linarith))
  have gap : 4 * γ ≤ 2 * (L * (K * (δ * δ)) * ((M : α) * ((M : α) - 1))) := by
    have m1 : (0 : α) ≤ (M : α) := by constructive_linarith
    have m2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show (M : α) ≤ 2 * ((M : α) - 1) by constructive_linarith) m1
    have m3 := OrderedFieldFacts.mul_le_mul_of_nonneg_left m2 (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos L0 (OrderedFieldFacts.mul_pos K0 (OrderedFieldFacts.mul_pos δ0 δ0))))
    calc 4 * γ = L * K * ((b - a) * (b - a)) := by rw [hγ]; constructive_linarith
      _ = L * (K * (δ * δ)) * ((M : α) * (M : α)) := by rw [← count]; constructive_ring
      _ ≤ _ := by constructive_linarith
  have layers : 1 + γ * (1 / 2) ≤ rsum (fun n => (L * L) ^ n * twoMoreTimes dirs (stepOf P) n (fun _ => 1) M) N := by constructive_linarith
  obtain ⟨m, hm, big⟩ := rsum_lt_somewhere (f := fun n => (L * L) ^ n * ((dirs.length : α) ^ n * η) + if 0 = n then 1 else 0) N (by
    refine OrderedFieldFacts.lt_of_lt_of_le ?_ layers
    rw [rsum_add, rsum_congr N fun n _ => show (L * L) ^ n * ((dirs.length : α) ^ n * η) = η * ((L * L) ^ n * (dirs.length : α) ^ n) by constructive_ring,
      rsum_mul, ← hQ, rsum_single]
    have : (if 0 < N then (1 : α) else 0) ≤ 1 := by
      by_cases h : 0 < N
      · rw [ite_eq_left h]; exact OrderedFieldFacts.le_refl
      · rw [ite_eq_right h]; exact OrderedFieldFacts.le_of_lt one0
    constructive_linarith)
  match m, hm, big with
  | 0, _, big =>
    rw [ite_eq_left rfl, OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero] at big
    have big : 1 * (1 * η) + 1 < (1 : α) * 1 := big
    exact absurd big (fun h => OrderedFieldFacts.lt_irrefl (0 : α) (by constructive_linarith))
  | m + 1, hm, big =>
    rw [ite_eq_right (Nat.succ_ne_zero m).symm, twoMoreTimes_one_eq_pairedTotal] at big
    have p0 : (0 : α) < (L * L) ^ (m + 1) := OrderedFieldFacts.pow_pos LL
    obtain ⟨u, hu, entry⟩ := pairedTotal_lt_somewhere dirs η (m + 1) _ (OrderedFieldFacts.lt_of_not_le fun le => by
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_left le (OrderedFieldFacts.le_of_lt p0)
      exact OrderedFieldFacts.lt_irrefl (0 : α) (by constructive_linarith))
    have len : (inEqualPairs u).length ≤ 2 * N := by rw [inEqualPairs_length, hu]; constructive_linarith
    have back : (inEqualPairs u.reverse).reverse = inEqualPairs u := by rw [← inEqualPairs_reverse, List.reverse_reverse]
    refine ⟨u.reverse, C.entryBracket (inEqualPairs u), n, ?_, ?_⟩
    · rw [layerAggregates_entry_eq C _ (fun e => ?_), back]
      have := congrArg List.length e
      rw [inEqualPairs_length, List.length_reverse, hu] at this
      exact absurd this (by show 2 * (m + 1) ≠ 0; exact Nat.succ_ne_zero _)
    · show 0 < walkSum P (inEqualPairs u) (boxCount n) - 2 * (C.spread (inEqualPairs u) * boxWidth a b n)
      rw [hM, hδ]
      have entry : η < walkSum P (inEqualPairs u) M := entry
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (hS _ len).1 (OrderedFieldFacts.le_of_lt δ0)
      constructive_linarith

/-- **A steady curve is never read as rest**, so it can't be a stretch walked and walked back. -/
theorem layerAggregates_ne_rest_of_steady {dirs : List ι} (H : C.Steady dirs) (hab : a < b) : C.layerAggregates ≠ rest := fun e => by
  obtain ⟨u, x, n, hx, pos⟩ := C.yield_positive_entry_of_steady_curve H hab
  rw [e] at hx
  have h : x ≈ ofRat (0 : α) := BracketConstructiveReal.exact hx
  have := h.1 n
  exact OrderedFieldFacts.lt_irrefl (0 : α) (OrderedFieldFacts.lt_of_lt_of_le pos this)

/-- **Every graph with a bounded bend is steady**: its clock direction never stops, so only the bend of the height has to be bounded.
    Formal: if |f(s + 2h) − 2 f(s + h) + f(s)| ≤ K·h², written with squares, the curve t ↦ (t, f t) is steady with slowest speed 1. -/
def graphSteady {f : α → α} {a b B : α} (hab : a ≤ b) (hB : 0 ≤ B) (hf : SlopeBound f a b B) {K : α} (hK : 0 ≤ K)
    (bend : ∀ s h, a ≤ s → 0 ≤ h → s + h + h ≤ b →
      (f (s + h + h) - f (s + h) - (f (s + h) - f s)) * (f (s + h + h) - f (s + h) - (f (s + h) - f s)) ≤ K * (h * h) * (K * (h * h))) :
    (graph f hab hB hf).Steady [false, true] where
  slowest := 1
  slowest_pos := OrderedFieldFacts.zero_lt_one
  reachIn := 1
  reachIn_pos := OrderedFieldFacts.zero_lt_one
  turning := K
  turning_nonneg := hK
  never_stops s t _ _ _ _ := by
    show 1 * ((t - s) * (t - s)) ≤ (t - s) * (t - s) + ((f t - f s) * (f t - f s) + 0)
    have := OrderedFieldFacts.mul_self_nonneg (f t - f s); constructive_linarith
  turns_gently s h h1 h2 h3 := by
    show (s + h + h - (s + h) - (s + h - s)) * (s + h + h - (s + h) - (s + h - s))
      + ((f (s + h + h) - f (s + h) - (f (s + h) - f s)) * (f (s + h + h) - f (s + h) - (f (s + h) - f s)) + 0) ≤ _
    have := bend s h h1 h2 h3; constructive_linarith

end Curve

end SteadyCurve

end Moves.Layers
