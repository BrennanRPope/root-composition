import FusedAlgebra.Foundations.Lean_9_2_5_4_34__GammaStepOfNumber

namespace Moves.Limits.LogOfNumber
open Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.PowerOfNumber Moves.Limits.ExpOfLog
open Moves.Limits.GammaOfNumber Moves.Limits.GammaStepOfNumber Moves.Limits.AreaLog Moves.Limits.LogAll Moves.Limits.ToInfinity Moves
set_option linter.unusedSectionVars false
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe

section
variable (X : Bracket α) (τ : α)

/-- the lower ends, never below the floor -/
def floored (n : Nat) : α := max (X.lo n) τ

variable {X τ} (positive : 0 < τ) (floor : ofRat τ ≤ X)
include positive
theorem floored_pos (n : Nat) : 0 < floored X τ n := OrderedFieldFacts.lt_of_lt_of_le positive (OrderedFieldFacts.le_max_right _ _)
include floor
theorem floored_le_hi (m n : Nat) : floored X τ m ≤ X.hi n := OrderedFieldFacts.max_le (X.lo_le_hi_any m n) (floor n)
theorem hi_pos (n : Nat) : 0 < X.hi n := OrderedFieldFacts.lt_of_lt_of_le positive (floor n)

theorem log_ends_close (ε : α) (small : 0 < ε) :
    ∃ k, (log (X.hi (diagonalPair k).1) (hi_pos positive floor (diagonalPair k).1)).hi (diagonalPair k).2
      - (log (floored X τ (diagonalPair k).1) (floored_pos positive (diagonalPair k).1)).lo (diagonalPair k).2 ≤ ε := by
  have inverse_pos := OrderedFieldFacts.inv_pos_of_pos positive
  have cancel := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt positive)
  obtain ⟨n, hn⟩ := X.narrows (ε / 2 * τ) (OrderedFieldFacts.mul_pos (by constructive_linarith) positive)
  let l := log (floored X τ n) (floored_pos positive n)
  let h := log (X.hi n) (hi_pos positive floor n)
  obtain ⟨m, hh, hl⟩ := narrows_both h l (ε / 4) (by constructive_linarith)
  obtain ⟨k, hk⟩ := diagonalPair_onto n m
  refine ⟨k, ?_⟩
  rw [hk]
  show h.hi m - l.lo m ≤ ε
  have order := floored_le_hi positive floor n n
  have rise : h.lo m + -l.hi m ≤ (X.hi n - floored X τ n) * (floored X τ n)⁻¹ := (yield_log_rise_between_inner_and_outer_box_areas (floored_pos positive n) order).2 m
  have inverse_le : (floored X τ n)⁻¹ ≤ τ⁻¹ := OrderedFieldFacts.inv_le_inv_of_le positive (OrderedFieldFacts.le_max_right _ _)
  have first := OrderedFieldFacts.mul_le_mul_of_nonneg_left inverse_le (show 0 ≤ X.hi n - floored X τ n by constructive_linarith)
  have above : X.lo n ≤ floored X τ n := OrderedFieldFacts.le_max_left _ _
  have second := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show X.hi n - floored X τ n ≤ ε / 2 * τ by constructive_linarith) (OrderedFieldFacts.le_of_lt inverse_pos)
  have e : ε / 2 * τ * τ⁻¹ = ε / 2 := by rw [OrderedFieldFacts.mul_assoc, cancel, OrderedFieldFacts.mul_one]
  rw [e] at second
  constructive_linarith

/-- **The natural logarithm of a positive constructive real** -/
def logOfNumber : Bracket α :=
  ofConsistentCuts (fun k => (log (floored X τ (diagonalPair k).1) (floored_pos positive (diagonalPair k).1)).lo (diagonalPair k).2)
    (fun k => (log (X.hi (diagonalPair k).1) (hi_pos positive floor (diagonalPair k).1)).hi (diagonalPair k).2)
    (fun _ _ => lo_le_hi_of_le (log_mono (floored_pos positive _) (floored_le_hi positive floor _ _)) _ _)
    (log_ends_close positive floor)

theorem log_floored_le (n : Nat) : log (floored X τ n) (floored_pos positive n) ≤ logOfNumber positive floor := fun m =>
  le_runMin _ m (fun _ _ => lo_le_hi_of_le (log_mono (floored_pos positive n) (floored_le_hi positive floor n _)) m _)

theorem le_log_hi (n : Nat) : logOfNumber positive floor ≤ log (X.hi n) (hi_pos positive floor n) := fun m =>
  runMax_le _ m (fun _ _ => lo_le_hi_of_le (log_mono (floored_pos positive _) (floored_le_hi positive floor _ n)) _ m)

/-- **e undoes it** -/
theorem expOfNumber_logOfNumber_equal : expOfNumber (logOfNumber positive floor) ≈ X := by
  constructor
  · exact le_of_holds_above (fun n => X.hi n) (fun n => ⟨X.lo_le_hi n, OrderedFieldFacts.le_refl⟩)
      (fun n => le_of_equal_le (equal_refl _) (yield_exp_of_log_of_fraction_equal_same_fraction (hi_pos positive floor n)) (expOfNumber_mono (le_log_hi positive floor n)))
  · exact le_of_holds_below (fun n => floored X τ n) (fun n => ⟨OrderedFieldFacts.le_max_left _ _, floored_le_hi positive floor n n⟩)
      (fun n => le_of_equal_le (yield_exp_of_log_of_fraction_equal_same_fraction (floored_pos positive n)) (equal_refl _) (expOfNumber_mono (log_floored_le positive floor n)))
end
end Moves.Limits.LogOfNumber
