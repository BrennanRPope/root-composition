/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_58__LogOfNumber: the logarithm of any positive number (tree 9.2.5.4.58)
  =============================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_58__log-of-number/README.md.

  Page 9.2.5.4.6 has log y for a fraction y > 0. Here y is any constructive real X at or above a fraction τ > 0. Each lower cut
  of X gives a log below, each upper cut a log above, and the two close in because the area under 1/x between them is at most
  (their distance)/τ. e undoes it: e^(log X) = X.

  Known: the logarithm of a positive real. Mathlib: `Real.log`, `Real.exp_log`.
-/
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

variable {X τ} (positive : 0 < τ) (floor : ofRat τ ≤ X)
include positive

/-- The lower cut, raised to the floor τ, is above 0. -/
theorem max_lo_pos (n : Nat) : 0 < max (X.lo n) τ := OrderedFieldFacts.lt_of_lt_of_le positive (OrderedFieldFacts.le_max_right _ _)
include floor

/-- The lower cut, raised to the floor τ, is still at or below every upper cut. -/
theorem max_lo_le_hi (m n : Nat) : max (X.lo m) τ ≤ X.hi n := OrderedFieldFacts.max_le (X.lo_le_hi_any m n) (floor n)

/-- Every upper cut is above 0. -/
theorem hi_pos (n : Nat) : 0 < X.hi n := OrderedFieldFacts.lt_of_lt_of_le positive (floor n)

/-- **The two logs close in.** Some pair (cut of X, step of the log) leaves a gap of at most ε.
    Shape: the area under 1/x between the two cuts is at most their distance times 1/τ. -/
theorem exists_log_hi_sub_log_lo_le (ε : α) (small : 0 < ε) :
    ∃ i, (log (X.hi (diagonalPair i).1) (hi_pos positive floor (diagonalPair i).1)).hi (diagonalPair i).2
      - (log (max (X.lo (diagonalPair i).1) τ) (max_lo_pos positive (diagonalPair i).1)).lo (diagonalPair i).2 ≤ ε := by
  have inverse_pos := OrderedFieldFacts.inv_pos_of_pos positive
  have cancel := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt positive)
  obtain ⟨n, hn⟩ := X.narrows (ε / 2 * τ) (OrderedFieldFacts.mul_pos (by constructive_linarith) positive)
  let l := log (max (X.lo n) τ) (max_lo_pos positive n)
  let h := log (X.hi n) (hi_pos positive floor n)
  obtain ⟨m, hh, hl⟩ := narrows_both h l (ε / 4) (by constructive_linarith)
  obtain ⟨i, found⟩ := diagonalPair_onto n m
  refine ⟨i, ?_⟩
  rw [found]
  show h.hi m - l.lo m ≤ ε
  have order := max_lo_le_hi positive floor n n
  have rise : h.lo m + -l.hi m ≤ (X.hi n - max (X.lo n) τ) * (max (X.lo n) τ)⁻¹ := (yield_log_rise_between_inner_and_outer_box_areas (max_lo_pos positive n) order).2 m
  have inverse_le : (max (X.lo n) τ)⁻¹ ≤ τ⁻¹ := OrderedFieldFacts.inv_le_inv_of_le positive (OrderedFieldFacts.le_max_right _ _)
  have first := OrderedFieldFacts.mul_le_mul_of_nonneg_left inverse_le (show 0 ≤ X.hi n - max (X.lo n) τ by constructive_linarith)
  have above : X.lo n ≤ max (X.lo n) τ := OrderedFieldFacts.le_max_left _ _
  have second := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show X.hi n - max (X.lo n) τ ≤ ε / 2 * τ by constructive_linarith) (OrderedFieldFacts.le_of_lt inverse_pos)
  have e : ε / 2 * τ * τ⁻¹ = ε / 2 := by rw [OrderedFieldFacts.mul_assoc, cancel, OrderedFieldFacts.mul_one]
  rw [e] at second
  constructive_linarith

/-- **The natural logarithm of a positive constructive real.**
    Plain words: squeeze log X between the logs of X's own lower and upper cuts. The floor τ > 0 keeps the lower ones away from 0.
    Formal: the number between (log (max (lo n) τ)).lo m and (log (hi n)).hi m over all pairs (n, m).
    Standard term: ln x. Mathlib: `Real.log`. -/
def logOfNumber : Bracket α :=
  ofConsistentCuts (fun i => (log (max (X.lo (diagonalPair i).1) τ) (max_lo_pos positive (diagonalPair i).1)).lo (diagonalPair i).2)
    (fun i => (log (X.hi (diagonalPair i).1) (hi_pos positive floor (diagonalPair i).1)).hi (diagonalPair i).2)
    (fun _ _ => lo_le_hi_of_le (log_mono (max_lo_pos positive _) (max_lo_le_hi positive floor _ _)) _ _)
    (exists_log_hi_sub_log_lo_le positive floor)

/-- The log of each raised lower cut is below log X. -/
theorem log_max_lo_le_logOfNumber (n : Nat) : log (max (X.lo n) τ) (max_lo_pos positive n) ≤ logOfNumber positive floor := fun m =>
  le_runMin _ m (fun _ _ => lo_le_hi_of_le (log_mono (max_lo_pos positive n) (max_lo_le_hi positive floor n _)) m _)

/-- log X is below the log of each upper cut. -/
theorem logOfNumber_le_log_hi (n : Nat) : logOfNumber positive floor ≤ log (X.hi n) (hi_pos positive floor n) := fun m =>
  runMax_le _ m (fun _ _ => lo_le_hi_of_le (log_mono (max_lo_pos positive _) (max_lo_le_hi positive floor _ n)) _ m)

/-- **e undoes log, for every positive number**: e^(log X) = X. Mathlib: `Real.exp_log`.
    Shape: e keeps order, so e^(log X) sits between X's own cuts. -/
theorem exp_of_log_of_positive_number_equal_same_number : expOfNumber (logOfNumber positive floor) ≈ X := by
  constructor
  · exact le_of_holds_above (fun n => X.hi n) (fun n => ⟨X.lo_le_hi n, OrderedFieldFacts.le_refl⟩)
      (fun n => le_of_equal_le (equal_refl _) (yield_exp_of_log_of_fraction_equal_same_fraction (hi_pos positive floor n)) (expOfNumber_mono (logOfNumber_le_log_hi positive floor n)))
  · exact le_of_holds_below (fun n => max (X.lo n) τ) (fun n => ⟨OrderedFieldFacts.le_max_left _ _, max_lo_le_hi positive floor n n⟩)
      (fun n => le_of_equal_le (yield_exp_of_log_of_fraction_equal_same_fraction (max_lo_pos positive n)) (equal_refl _) (expOfNumber_mono (log_max_lo_le_logOfNumber positive floor n)))
end
end Moves.Limits.LogOfNumber
