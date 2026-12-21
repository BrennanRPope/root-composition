/-
# cos (π/2) = 0 (9.2.5.4.12)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_12__cos-half-pi/

  The aim of pages 9.2.5.4.7 to 9.2.5.4.12: prove that π, built as a number, is where cos turns. Step 4 of 4. π is Machin's number from Gregory's sums (page 9.2.5.4.7); twice Gregory's sum at x is the angle of
  (1 + ix)² (page 9.2.5.4.11); angles add (pages 9.2.5.4.9 and 9.2.5.4.10).

  * `HasAngle X c s`: cos X = c and sin X = s. Angles add (`hasAngle_add`), turn back under −X (`hasAngle_neg`,
    from cos being even and sin odd term by term), and pass to equal numbers (`hasAngle_congr`).
  * The angle of (5 + i)² is (12/13, 5/13), of (239 + i)² is (28560/28561, 239/28561). Four of the first less one of
    the second has angle (0, 1): (5 + i)⁸ (239 − i)² = 28561² · i (`machinAngle_angle`).
  * π/2 is that angle: half of π's lower cut is 8·G(1/5) − 2·G(1/239), a point of both at every step
    (`halfPi_equal_machinAngle`). So cos (π/2) = 0 and sin (π/2) = 1, and cos π = −1, sin π = 0: π is where cos
    reaches its lowest value and turns.

  Known math: Machin (1706); cos (π/2) = 0 is how π is usually defined (Mathlib: `Real.pi` is twice the first zero
  of cos, `Real.cos_pi_div_two`). Here π comes first, as Machin's number, and the zero of cos is proved for it.
  Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_11__ArctanAngle

namespace Moves.Limits.CosHalfPi

open Moves.Limits Moves.Limits.Bracket Moves.Limits.CosOfNumber Moves.Limits.Trig Moves.Limits.ArctanAngle
open PiCircle CircleOp.E Moves.Limits.SeriesProduct

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false

/-- X has the angle (c, s): cos X is c and sin X is s. -/
def HasAngle (X : Bracket α) (c s : α) : Prop := cosOfNumber X ≈ ofRat c ∧ sinOfNumber X ≈ ofRat s

theorem holds_of_equal_ofRat {x : Bracket α} {q : α} (h : x ≈ ofRat q) (n : Nat) : x.Holds n q :=
  (equal_ofRat_iff x q).1 h n

/-- **Angles add**: if X has angle (c, s) and Y has angle (c', s'), X + Y has angle (cc' − ss', sc' + cs'). -/
theorem hasAngle_add {X Y : Bracket α} {c s c' s' : α} (hX : HasAngle X c s) (hY : HasAngle Y c' s') :
    HasAngle (add X Y) (c * c' - s * s') (s * c' + c * s') := by
  obtain ⟨hc, hs⟩ := hX
  obtain ⟨hc', hs'⟩ := hY
  constructor
  · refine equal_trans (cosOfNumber_add_equal X Y) ((equal_ofRat_iff _ _).2 fun n => ?_)
    have := add_holds (mul_holds (holds_of_equal_ofRat hc n) (holds_of_equal_ofRat hc' n))
      (neg_holds (mul_holds (holds_of_equal_ofRat hs n) (holds_of_equal_ofRat hs' n)))
    rw [show c * c' - s * s' = c * c' + -(s * s') by constructive_ring]; exact this
  · refine equal_trans (sinOfNumber_add_equal X Y) ((equal_ofRat_iff _ _).2 fun n => ?_)
    exact add_holds (mul_holds (holds_of_equal_ofRat hs n) (holds_of_equal_ofRat hc' n))
      (mul_holds (holds_of_equal_ofRat hc n) (holds_of_equal_ofRat hs' n))

theorem hasAngle_congr {X Y : Bracket α} {c s : α} (h : X ≈ Y) (hX : HasAngle X c s) : HasAngle Y c s :=
  ⟨equal_trans (cosOfNumber_congr (equal_symm h)) hX.1, equal_trans (sinOfNumber_congr (equal_symm h)) hX.2⟩

theorem hasAngle_values {X : Bracket α} {c s c' s' : α} (hX : HasAngle X c s) (hc : c = c') (hs : s = s') :
    HasAngle X c' s' := by subst hc; subst hs; exact hX

theorem cw_mul_sg (n : Nat) : (cw n * sg n : α) = cw n := by
  have h := cw_mul_add (α := α) n 0
  simp only [Nat.add_zero] at h
  have a : (cw 0 : α) = 1 := rfl
  have b : (sw 0 : α) = 0 := rfl
  rw [a, b] at h; constructive_linarith

theorem cp_neg (t : α) (n : Nat) : cp (-t) n = cp t n := by
  unfold cp; rw [expTerm_neg_sg, ← OrderedFieldFacts.mul_assoc, cw_mul_sg]

theorem rsum_cp_neg (t : α) (N : Nat) : rsum (cp (-t)) N = rsum (cp t) N :=
  rsum_congr N (fun n _ => cp_neg t n)

/-- **Turning back**: −X has angle (c, −s). -/
theorem hasAngle_neg {X : Bracket α} {c s : α} (hX : HasAngle X c s) : HasAngle (neg X) c (-s) := by
  obtain ⟨hc, hs⟩ := hX
  constructor
  · refine equal_trans ?_ hc
    apply yield_equal_by_shared_point_at_every_step
    intro n
    have hp := holds_lo X n
    have N0 := n + expStart (cutBound (neg X)) + expStart (cutBound X)
    have a := cosOfNumber_holds (neg X) (neg_holds hp) (N := n + expStart (cutBound (neg X)) + expStart (cutBound X))
      (by constructive_linarith)
    have b := cosOfNumber_holds X hp (N := n + expStart (cutBound (neg X)) + expStart (cutBound X)) (by constructive_linarith)
    rw [rsum_cp_neg] at a
    exact ⟨_, a, b⟩
  · have h1 : sinOfNumber (neg X) ≈ neg (sinOfNumber X) := by
      apply yield_equal_by_shared_point_at_every_step
      intro n
      have hp := holds_lo X n
      have a := sinOfNumber_holds (neg X) (neg_holds hp)
        (N := n + expStart (cutBound (neg X)) + expStart (cutBound X)) (by constructive_linarith)
      have b := sinOfNumber_holds X hp (N := n + expStart (cutBound (neg X)) + expStart (cutBound X)) (by constructive_linarith)
      rw [rsum_sp_neg (X.lo n)] at b
      exact ⟨_, a, by have := neg_holds b; rw [show (- -rsum (sp (-X.lo n)) (n + expStart (cutBound (neg X)) +
        expStart (cutBound X))) = rsum (sp (-X.lo n)) (n + expStart (cutBound (neg X)) + expStart (cutBound X)) by
        constructive_ring] at this; exact this⟩
    refine equal_trans h1 (equal_trans (neg_congr hs) ((equal_ofRat_iff _ _).2 fun n => neg_holds (ofRat_holds s n)))

variable [OrderedFieldFacts.WholeCeiling α]

theorem fifth_nonneg : (0 : α) ≤ 1 / 5 := (one_div_succ_bounds 4).1
theorem fifth_le : (1 : α) / 5 ≤ 1 / 5 := OrderedFieldFacts.le_refl
theorem small_nonneg : (0 : α) ≤ 1 / 239 := (one_div_succ_bounds 238).1
theorem small_le : (1 : α) / 239 ≤ 1 / 5 :=
  OrderedFieldFacts.one_div_le_one_div (OrderedFieldFacts.ofNat_pos 4) (by constructive_linarith)

/-- Reads an identity between fractions, checked on the fractions of page 9.2.5.7, in the field. -/
private theorem angle_value {q r : Moves.Fraction} (h : q = r) : Moves.Fraction.cast (α := α) q = Moves.Fraction.cast r :=
  congrArg _ h

omit [OrderedFieldFacts.WholeCeiling α] in
/-- An equation between number expressions, from the two comparisons. -/
private theorem eq_of_le_ge {a b : α} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := Std.IsPartialOrder.le_antisymm _ _ h1 h2

/-- Twice Gregory's sum at 1/5, twice arctan (1/5): the angle of (5 + i)². -/
def angleFifth : Bracket α := doubleArctanBracket (1 / 5) fifth_nonneg (one_div_succ_bounds 4).2
/-- Twice Gregory's sum at 1/239, twice arctan (1/239): the angle of (239 + i)². -/
def angleSmall : Bracket α := doubleArctanBracket (1 / 239) small_nonneg (one_div_succ_bounds 238).2

theorem angleFifth_angle : HasAngle (angleFifth (α := α)) (12 / 13) (5 / 13) := by
  refine hasAngle_values ⟨cos_doubleArctanBracket fifth_nonneg fifth_le, sin_doubleArctanBracket fifth_nonneg fifth_le⟩
    ?_ ?_
  · have := angle_value (α := α) (q := (1 - 1 / 5 * (1 / 5)) * (1 + 1 / 5 * (1 / 5))⁻¹) (r := 12 / 13) (by decide +kernel)
    simp only [Moves.Fraction.cast_mul, Moves.Fraction.cast_sub, Moves.Fraction.cast_add, Moves.Fraction.cast_inv,
      Moves.Fraction.cast_div] at this
    repeat rw [Moves.Fraction.cast_ofNat] at this
    exact this
  · have := angle_value (α := α) (q := 2 * (1 / 5) * (1 + 1 / 5 * (1 / 5))⁻¹) (r := 5 / 13) (by decide +kernel)
    simp only [Moves.Fraction.cast_mul, Moves.Fraction.cast_sub, Moves.Fraction.cast_add, Moves.Fraction.cast_inv,
      Moves.Fraction.cast_div] at this
    repeat rw [Moves.Fraction.cast_ofNat] at this
    exact this

theorem angleSmall_angle : HasAngle (angleSmall (α := α)) (28560 / 28561) (239 / 28561) := by
  refine hasAngle_values ⟨cos_doubleArctanBracket small_nonneg small_le, sin_doubleArctanBracket small_nonneg small_le⟩
    ?_ ?_
  · have := angle_value (α := α) (q := (1 - 1 / 239 * (1 / 239)) * (1 + 1 / 239 * (1 / 239))⁻¹) (r := 28560 / 28561)
      (by decide +kernel)
    simp only [Moves.Fraction.cast_mul, Moves.Fraction.cast_sub, Moves.Fraction.cast_add, Moves.Fraction.cast_inv,
      Moves.Fraction.cast_div] at this
    repeat rw [Moves.Fraction.cast_ofNat] at this
    exact this
  · have := angle_value (α := α) (q := 2 * (1 / 239) * (1 + 1 / 239 * (1 / 239))⁻¹) (r := 239 / 28561) (by decide +kernel)
    simp only [Moves.Fraction.cast_mul, Moves.Fraction.cast_sub, Moves.Fraction.cast_add, Moves.Fraction.cast_inv,
      Moves.Fraction.cast_div] at this
    repeat rw [Moves.Fraction.cast_ofNat] at this
    exact this

/-- **Machin's angle**: four times the angle of (5 + i)², less the angle of (239 + i)². Its angle is (0, 1), the
    quarter turn: (5 + i)⁸ (239 − i)² = 28561² · i. -/
def machinAngle : Bracket α := add (add (add angleFifth angleFifth) (add angleFifth angleFifth)) (neg angleSmall)

theorem machinAngle_angle : HasAngle (machinAngle (α := α)) 0 1 := by
  have d := hasAngle_add (angleFifth_angle (α := α)) angleFifth_angle
  have q := hasAngle_add d d
  have y := hasAngle_add q (hasAngle_neg angleSmall_angle)
  exact hasAngle_values y (eq_of_le_ge (by constructive_linarith) (by constructive_linarith))
    (eq_of_le_ge (by constructive_linarith) (by constructive_linarith))

/-- **π/2** as a number: half of π. -/
def halfPi : Bracket α := scale (1 / 2) pi

/-- π/2 is Machin's angle: at every step half of π's lower cut, 8·G(1/5) − 2·G(1/239), is a point of both. -/
theorem halfPi_equal_machinAngle : halfPi (α := α) ≈ machinAngle := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  have hp := scale_holds (1 / 2) (holds_lo (pi (α := α)) n)
  have hA := holds_lo (angleFifth (α := α)) n
  have hB : (angleSmall (α := α)).Holds n (angleSmall.hi n) := ⟨angleSmall.lo_le_hi n, OrderedFieldFacts.le_refl⟩
  have hY := add_holds (add_holds (add_holds hA hA) (add_holds hA hA)) (neg_holds hB)
  refine ⟨_, hp, ?_⟩
  have e : (1 / 2 : α) * (pi (α := α)).lo n =
      angleFifth.lo n + angleFifth.lo n + (angleFifth.lo n + angleFifth.lo n) + -angleSmall.hi n := by
    show (1 / 2 : α) * machinLo n = 2 * greg (1 / 5 : α) (2 * n) + 2 * greg (1 / 5 : α) (2 * n) +
      (2 * greg (1 / 5 : α) (2 * n) + 2 * greg (1 / 5 : α) (2 * n)) + -(2 * greg (1 / 239 : α) (2 * n + 1))
    unfold machinLo; constructive_linarith
  rw [e]; exact hY

/-- **cos (π/2) = 0**: π, built from Gregory's sums, is where cos turns from positive to negative. -/
theorem cos_halfPi_equal_zero : cosOfNumber (halfPi (α := α)) ≈ ofRat (0 : α) :=
  (hasAngle_congr (equal_symm halfPi_equal_machinAngle) machinAngle_angle).1

/-- **sin (π/2) = 1**. -/
theorem sin_halfPi_equal_one : sinOfNumber (halfPi (α := α)) ≈ ofRat (1 : α) :=
  (hasAngle_congr (equal_symm halfPi_equal_machinAngle) machinAngle_angle).2

omit [OrderedFieldFacts.WholeCeiling α] in
/-- π is π/2 twice. -/
theorem pi_equal_halfPi_add_halfPi : (pi (α := α)) ≈ add halfPi halfPi := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  have hp := scale_holds (1 / 2) (holds_lo (pi (α := α)) n)
  refine ⟨_, holds_lo (pi (α := α)) n, ?_⟩
  have := add_holds hp hp
  rw [show (1 / 2 : α) * (pi (α := α)).lo n + 1 / 2 * (pi (α := α)).lo n = (pi (α := α)).lo n by constructive_linarith] at this
  exact this

/-- **cos π = −1 and sin π = 0**: at π cos reaches its lowest value and turns back up. -/
theorem cos_pi_equal_neg_one : cosOfNumber (pi (α := α)) ≈ ofRat (-1) ∧ sinOfNumber (pi (α := α)) ≈ ofRat (0 : α) := by
  have h := hasAngle_add (hasAngle_congr (equal_symm halfPi_equal_machinAngle) (machinAngle_angle (α := α)))
    (hasAngle_congr (equal_symm halfPi_equal_machinAngle) machinAngle_angle)
  exact hasAngle_congr (equal_symm pi_equal_halfPi_add_halfPi) (hasAngle_values h
    (eq_of_le_ge (by constructive_linarith) (by constructive_linarith)) (eq_of_le_ge (by constructive_linarith) (by constructive_linarith)))

end Generic

end Moves.Limits.CosHalfPi
