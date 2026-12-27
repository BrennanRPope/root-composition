/-
  FusedAlgebra.Topics.Lean_7_2_12__ZerosOnTheCircle: the zeros of Tₙ, listed from the circle (tree 7.2.12)
  ==========================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/7__pure-math/7_2_12__chebyshev-real-zeros/README.md.

  Turn the arrow at angle X n times and it stands at angle n·X, so Tₙ(cos X) = cos(n·X) (`cheb_cos`), for every
  constructive real X. An arrow at an odd number of quarter turns stands straight up or down and has no shadow. So
  each angle (2j + 1)·(quarter turn)/n gives a zero of Tₙ (`cheb_zero_of_quarter_turns`): the zeros are the shadows of evenly
  spaced points on the circle.

  This lists the zeros. That the first n of them are n different numbers, and that there are no others, is counted in
  Lean_7_2_12__ZerosCounted. That every zero is real is `ChebyshevCircle.zeros_real_inside`.

  Known: Tₙ(cos θ) = cos nθ (the usual definition) and the zeros cos((2j + 1)π/(2n)).
-/
import FusedAlgebra.Topics.Lean_7_2_12__ChebyshevFromTheCircle
import FusedAlgebra.Foundations.Lean_9_2_5_4_12__CosHalfPi

namespace ChebyshevCircle

open Moves.Limits Moves.Limits.Bracket Moves.Limits.CosOfNumber Moves.Limits.Trig Moves.Limits.CosHalfPi
open Moves.Limits.BracketConstructiveReals
open CircleOp CircleOp.QuadraticPair Lean.Grind Dynamics Patterns

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α] [OrderedFieldFacts.WholeCeiling α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- An angle taken n times. -/
def times (X : Bracket α) : Nat → Bracket α
  | 0 => ofRat 0
  | n + 1 => add (times X n) X

/-- The arrow at angle X: its shadow cos X and its height sin X. -/
def arrow (X : Bracket α) : QuadraticPair (BracketConstructiveReal α) :=
  ⟨BracketConstructiveReal.mk (cosOfNumber X), BracketConstructiveReal.mk (sinOfNumber X)⟩

/-- Adding angles multiplies arrows, on dials 0 and 1. -/
theorem arrow_add (X Y : Bracket α) : arrow (add X Y) = mulOnDials 0 1 (arrow X) (arrow Y) := by
  refine QuadraticPair.ext ?_ ?_
  · refine (BracketConstructiveReal.sound (cosOfNumber_add_equal X Y)).trans ?_
    show (arrow X).re * (arrow Y).re - (arrow X).im * (arrow Y).im = (arrow X).re * (arrow Y).re - 1 * (arrow X).im * (arrow Y).im
    constructive_ring
  · refine (BracketConstructiveReal.sound (sinOfNumber_add_equal X Y)).trans ?_
    show (arrow X).im * (arrow Y).re + (arrow X).re * (arrow Y).im =
      (arrow X).re * (arrow Y).im + (arrow X).im * (arrow Y).re + 0 * (arrow X).im * (arrow Y).im
    constructive_ring

theorem arrow_congr {X Y : Bracket α} (h : X ≈ Y) : arrow X = arrow Y :=
  QuadraticPair.ext (BracketConstructiveReal.sound (cosOfNumber_congr h)) (BracketConstructiveReal.sound (sinOfNumber_congr h))

/-- Every arrow has length 1. -/
theorem normOnDials_arrow (X : Bracket α) : normOnDials 0 1 (arrow X) = 1 := by
  refine Eq.trans ?_ (BracketConstructiveReal.sound (cos_sq_add_sin_sq_of_number X))
  show (arrow X).re * (arrow X).re + 0 * (arrow X).re * (arrow X).im + 1 * (arrow X).im * (arrow X).im =
    (arrow X).re * (arrow X).re + (arrow X).im * (arrow X).im
  constructive_ring

/-- An arrow of length 1 that doubles to itself is the unit arrow. Shape: only no turn at all is unchanged by doing it twice. -/
theorem eq_one_of_mul_self {R : Type} [CommRing R] {w : QuadraticPair R} (h : mulOnDials 0 1 w w = w)
    (hn : normOnDials 0 1 w = 1) : w = one := by
  obtain ⟨x, y⟩ := w
  have h1 : x * x - 1 * y * y = x := congrArg QuadraticPair.re h
  have h2 : x * y + y * x + 0 * y * y = y := congrArg QuadraticPair.im h
  have h3 : x * x + 0 * x * y + 1 * y * y = 1 := hn
  refine QuadraticPair.ext ?_ ?_
  · show x = 1
    calc x = x * (x * x + 0 * x * y + 1 * y * y) := by rw [h3]; constructive_ring
      _ = (x * x - 1 * y * y) * x + (x * y + y * x + 0 * y * y) * y := by constructive_ring
      _ = x * x + 0 * x * y + 1 * y * y := by rw [h1, h2]; constructive_ring
      _ = 1 := h3
  · show y = 0
    calc y = y * (x * x + 0 * x * y + 1 * y * y) := by rw [h3]; constructive_ring
      _ = (x * y + y * x + 0 * y * y) * x - (x * x - 1 * y * y) * y := by constructive_ring
      _ = 0 := by rw [h1, h2]; constructive_ring

theorem arrow_zero : arrow (ofRat (0 : α)) = one :=
  eq_one_of_mul_self ((arrow_add _ _).symm.trans (arrow_congr (add_zero _))) (normOnDials_arrow _)

/-- An arrow taken n times. -/
theorem arrow_times (X : Bracket α) : ∀ n, arrow (times X n) = powOnDials 0 1 (arrow X) n
  | 0 => arrow_zero
  | n + 1 => by show arrow (add _ _) = mulOnDials _ _ _ _; rw [arrow_add, arrow_times X n]

/-- **Tₙ(cos X) = cos(n·X)** for every constructive real X.
    Plain words: the shadow after n turns is the shadow at n times the angle.
    Shape: compose n times, look from the side. -/
theorem cheb_cos (X : Bracket α) (n : Nat) :
    cheb (BracketConstructiveReal.mk (cosOfNumber X)) n = BracketConstructiveReal.mk (cosOfNumber (times X n)) := by
  have h := congrArg QuadraticPair.re (arrow_times X n)
  rw [powOnDials_unit 1 _ (normOnDials_arrow X)] at h
  exact h.symm

/-- An odd number of quarter turns leaves no shadow. -/
theorem cos_odd_quarter_turns : ∀ j : Nat,
    BracketConstructiveReal.mk (cosOfNumber (times (halfPi (α := α)) (2 * j + 1))) = 0 := by
  have q : arrow (halfPi (α := α)) = ⟨0, 1⟩ := QuadraticPair.ext (BracketConstructiveReal.sound cos_halfPi_equal_zero)
    (BracketConstructiveReal.sound sin_halfPi_equal_one)
  have odd : ∀ j : Nat, ∃ s : BracketConstructiveReal α, powOnDials 0 1 ⟨0, 1⟩ (2 * j + 1) = ⟨0, s⟩ := by
    intro j; induction j with
    | zero => exact ⟨1, by show mulOnDials 0 1 one _ = _; rw [one_mulOnDials]⟩
    | succ j ih =>
      obtain ⟨s, h⟩ := ih
      refine ⟨-s, ?_⟩
      show mulOnDials 0 1 (mulOnDials 0 1 (powOnDials 0 1 _ (2 * j + 1)) _) _ = _
      rw [h]
      refine QuadraticPair.ext ?_ ?_ <;> (simp only [mulOnDials]; constructive_ring)
  intro j
  obtain ⟨s, h⟩ := odd j
  have := congrArg QuadraticPair.re (arrow_times (halfPi (α := α)) (2 * j + 1))
  rw [q, h] at this; exact this

/-- **The zeros of Tₙ, listed from the circle**: if n times the angle X is an odd number of quarter turns, cos X is a zero of Tₙ.
    With X = (2j + 1)·π/(2n) this is the usual list. -/
theorem cheb_zero_of_quarter_turns {X : Bracket α} {n j : Nat} (h : times X n ≈ times halfPi (2 * j + 1)) :
    cheb (BracketConstructiveReal.mk (cosOfNumber X)) n = 0 := by
  rw [cheb_cos]
  exact (BracketConstructiveReal.sound (cosOfNumber_congr h)).trans (cos_odd_quarter_turns j)

omit [OrderedFieldFacts.WholeNumbersUnbounded α] [OrderedFieldFacts.WholeCeiling α] in
/-- An angle taken m times, as a number: m·X. -/
theorem mk_times (X : Bracket α) : ∀ m : Nat, BracketConstructiveReal.mk (times X m) =
    BracketConstructiveReal.ofQ (m : α) * BracketConstructiveReal.mk X
  | 0 => by
    show BracketConstructiveReal.ofQ 0 = BracketConstructiveReal.ofQ ((0 : Nat) : α) * _
    rw [Semiring.natCast_zero]
    show (0 : BracketConstructiveReal α) = 0 * _
    constructive_ring
  | m + 1 => by
    show BracketConstructiveReal.mk (times X m) + BracketConstructiveReal.mk X = _
    rw [mk_times X m, Semiring.natCast_succ, BracketConstructiveReal.ofQ_add]
    show _ = (_ + 1) * _
    constructive_ring

omit [OrderedFieldFacts.WholeNumbersUnbounded α] [OrderedFieldFacts.WholeCeiling α] in
/-- A share c of an angle, as a number: c·X. -/
theorem mk_scale (c : α) (X : Bracket α) : BracketConstructiveReal.mk (scale c X) = BracketConstructiveReal.ofQ c * BracketConstructiveReal.mk X :=
  BracketConstructiveReal.sound (equal_of_points fun k =>
    ⟨_, _, scale_holds _ (holds_lo X k), mul_holds (ofRat_holds _ k) (holds_lo X k), rfl⟩)

/-- A share 1/n of an angle, taken n times, is the angle; so every j has such an X, namely (2j + 1)·(quarter turn)/n. -/
theorem times_scale (Y : Bracket α) {n : Nat} (hn : 0 < n) : times (scale (1 / (n : α)) Y) n ≈ Y := by
  have hone : BracketConstructiveReal.ofQ (n : α) * BracketConstructiveReal.ofQ (1 / (n : α)) = 1 :=
    BracketConstructiveReal.sound (equal_trans (mul_ofRat_equal _ _) (equal_of_points fun k => ⟨_, _, ofRat_holds _ k, ofRat_holds _ k,
      OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.natCast_pos.mpr hn))⟩))
  refine BracketConstructiveReal.exact ?_
  rw [mk_times, mk_scale]
  calc BracketConstructiveReal.ofQ (n : α) * (BracketConstructiveReal.ofQ (1 / (n : α)) * BracketConstructiveReal.mk Y)
      = (BracketConstructiveReal.ofQ (n : α) * BracketConstructiveReal.ofQ (1 / (n : α))) * BracketConstructiveReal.mk Y := by constructive_ring
    _ = BracketConstructiveReal.mk Y := by rw [hone]; constructive_ring

/-- **T_n is zero at the shadow of (2j + 1)·(quarter turn)/n, for every j.** Standard terms: the Chebyshev nodes
    cos((2j + 1)π/(2n)). -/
theorem cheb_zeros_listed {n : Nat} (hn : 0 < n) (j : Nat) :
    cheb (BracketConstructiveReal.mk (cosOfNumber (scale (1 / (n : α)) (times halfPi (2 * j + 1))))) n = 0 :=
  cheb_zero_of_quarter_turns (times_scale _ hn)

end ChebyshevCircle
