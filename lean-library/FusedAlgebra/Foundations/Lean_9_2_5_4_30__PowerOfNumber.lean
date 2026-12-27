import FusedAlgebra.Foundations.Lean_9_2_5_4_29__GammaTFormToInfinity
import FusedAlgebra.Foundations.Lean_9_2_5_4_10__CosOfNumber

/-!
# e and t to the power of a number (page 9.2.5.4.30)

The goal (Dec 14, 2026): t^s for every number s, not just fractions, as e^(s·log t), so Γ's integral takes any s. Step 1
of it: e to any number, then t^s for any number s and any fraction t > 0.

* **e to a number.** exp's series has every coefficient 1, so cos's build for a number (page 9.2.5.4.10) takes it as
  it is: `expOfNumber X` is that build with all coefficients 1. A fraction as a number gets the old exp
  (`expOfNumber_ofRat_equal`), equal numbers get equal exp, and e^(X + Y) = e^X · e^Y for numbers
  (`expOfNumber_add_equal_mul`), the same series product as for fractions.
* **t to a number.** `powOfNumber t S = e^(S · log t)` for a fraction t > 0 and any number S. From the two rules
  above: t^0 = 1 and t^(S + R) = t^S · t^R, for every pair of numbers.

Open, and the next step: e^(log t) = t, which ties t^s back to t, t², √t and the fraction powers of page
9.2.5.4.24 (t^1 = t). Then Γ's integral for any s.

Known math: exp extends from the rationals to the reals by continuity, and t^s = e^(s log t) is the textbook
definition of a real power. Mathlib: `Real.exp`, `Real.exp_add`, `Real.rpow_def_of_pos`, `Real.rpow_add`. Ours: on
brackets of fractions, in core Lean, no `sorry`.
-/

namespace Moves.Limits.PowerOfNumber

set_option linter.unusedSectionVars false

open Moves.Limits Moves.Limits.Bracket Moves.Limits.SeriesProduct Moves.Limits.CosOfNumber CircleOp.E

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## e to a number -/

/-- exp's coefficients: every one is 1. -/
def ew (_ : Nat) : α := 1

theorem ew_cases (n : Nat) : (ew n : α) = 1 ∨ (ew n : α) = 0 ∨ (ew n : α) = -1 := Or.inl rfl

theorem neg_one_le_ew_and_le_one (n : Nat) : -1 ≤ (ew n : α) ∧ (ew n : α) ≤ 1 := neg_one_le_and_le_one_of_eq (ew_cases n)

/-- exp's series as cos's builder sees it: the plain partial sum. -/
theorem seriesAt_ew (s : α) (N : Nat) : seriesAt ew s N = expSum s N := by
  rw [expSum_eq_rsum]; unfold seriesAt ew
  exact rsum_congr N (fun k _ => OrderedFieldFacts.one_mul _)

/-- **e to a number** X: exp's series, settled on X's brackets the way cos is (page 9.2.5.4.10).
    Plain words: e raised to any number, not only a fraction, worked out as tightly as you like.
    Formal: `trigOfNumber` with every coefficient 1; at step n, exp's partial sums at any fraction inside X's step-n
    bracket, taken far enough, sit inside the result's step-n bracket. Mathlib: `Real.exp`. -/
def expOfNumber (X : Bracket α) : Bracket α := trigOfNumber ew neg_one_le_ew_and_le_one X

theorem expOfNumber_holds (X : Bracket α) {n : Nat} {s : α} (hs : X.Holds n s) {N : Nat}
    (hN : n + expStart (cutBound X) ≤ N) : (expOfNumber X).Holds n (expSum s N) := by
  rw [← seriesAt_ew]; exact trigOfNumber_holds ew neg_one_le_ew_and_le_one X hs hN

/-- A fraction as a number gets the old exp: e^(t as a number) = exp t. -/
theorem expOfNumber_ofRat_equal (t : α) : expOfNumber (ofRat t) ≈ exp t := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨N0, h⟩ := expSum_holds_in_exp t n
  let N := N0 + n + expStart (cutBound (ofRat t))
  exact ⟨expSum t N, expOfNumber_holds _ (ofRat_holds t n)
    (show n + expStart (cutBound (ofRat t)) ≤ N0 + n + expStart (cutBound (ofRat t)) by constructive_linarith),
    h N (show N0 ≤ N0 + n + expStart (cutBound (ofRat t)) by constructive_linarith)⟩

/-- Equal numbers get equal e^X. -/
theorem expOfNumber_congr {X Y : Bracket α} (h : X ≈ Y) : expOfNumber X ≈ expOfNumber Y := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨s, hX, hY⟩ := shared_point_of_equal h n
  let N := n + expStart (cutBound X) + expStart (cutBound Y)
  exact ⟨expSum s N,
    expOfNumber_holds X hX (show n + expStart (cutBound X) ≤ n + expStart (cutBound X) + expStart (cutBound Y) by
      constructive_linarith),
    expOfNumber_holds Y hY (show n + expStart (cutBound Y) ≤ n + expStart (cutBound X) + expStart (cutBound Y) by
      constructive_linarith)⟩

/-- **e^(X + Y) = e^X · e^Y** for numbers: the series product (page 9.2.5.4.4) at fractions inside the brackets.
    Mathlib: `Real.exp_add`. -/
theorem expOfNumber_add_equal_mul (X Y : Bracket α) :
    expOfNumber (add X Y) ≈ mul (expOfNumber X) (expOfNumber Y) := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  let s := X.lo n
  let t := Y.lo n
  have hc : 0 ≤ size s + size t := OrderedFieldFacts.add_nonneg (size_nonneg s) (size_nonneg t)
  obtain ⟨M, hM0, hMs, hMε⟩ := expTerm_eventually_le hc
    (n + expStart (cutBound (add X Y)) + expStart (cutBound X) + expStart (cutBound Y)) hε
  have hst := expOfNumber_holds (add X Y) (add_holds (holds_lo X n) (holds_lo Y n)) (N := M) (by constructive_linarith)
  have a := expOfNumber_holds X (holds_lo X n) (N := M) (by constructive_linarith)
  have b := expOfNumber_holds Y (holds_lo Y n) (N := M) (by constructive_linarith)
  have hg := product_gap_le s t hMs
  refine ⟨_, _, hst, mul_holds a b, ?_, ?_⟩ <;> constructive_linarith

/-- e^0 = 1, as a number. -/
theorem expOfNumber_zero_equal_one : expOfNumber (ofRat (0 : α)) ≈ ofRat (1 : α) :=
  equal_trans (expOfNumber_ofRat_equal 0) exp_zero_equal_one

/-! ## t to a number -/

/-- **t to the power of a number** S, for a fraction t > 0: e^(S · log t).
    Plain words: t raised to any number s, not only a fraction, as e to the power s times log t.
    Formal: `powOfNumber t ht S = expOfNumber (mul S (log t ht))`. Mathlib: `Real.rpow` (`Real.rpow_def_of_pos`). -/
def powOfNumber (t : α) (ht : 0 < t) (S : Bracket α) : Bracket α := expOfNumber (mul S (log t ht))


/-- 0 times any number is 0. -/
theorem zero_mul_equal (X : Bracket α) : mul (ofRat (0 : α)) X ≈ ofRat (0 : α) := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  exact ⟨0 * X.lo n, mul_holds (ofRat_holds 0 n) (holds_lo X n), by
    rw [OrderedFieldFacts.zero_mul]; exact ofRat_holds 0 n⟩


/-- Equal exponents give equal powers. -/
theorem powOfNumber_congr (t : α) (ht : 0 < t) {S R : Bracket α} (h : S ≈ R) :
    powOfNumber t ht S ≈ powOfNumber t ht R :=
  expOfNumber_congr (mul_congr h (equal_refl _))

/-- **t^0 = 1.** Mathlib: `Real.rpow_zero`. -/
theorem powOfNumber_zero_equal_one (t : α) (ht : 0 < t) : powOfNumber t ht (ofRat (0 : α)) ≈ ofRat (1 : α) :=
  equal_trans (expOfNumber_congr (zero_mul_equal _)) expOfNumber_zero_equal_one

/-- **t^(S + R) = t^S · t^R** for any two numbers S and R. Mathlib: `Real.rpow_add`. -/
theorem powOfNumber_add_equal_mul (t : α) (ht : 0 < t) (S R : Bracket α) :
    powOfNumber t ht (add S R) ≈ mul (powOfNumber t ht S) (powOfNumber t ht R) := by
  have hd : mul (add S R) (log t ht) ≈ add (mul S (log t ht)) (mul R (log t ht)) :=
    equal_trans (mul_comm _ _) (equal_trans (mul_add _ _ _) (add_congr (mul_comm _ _) (mul_comm _ _)))
  exact equal_trans (expOfNumber_congr hd) (expOfNumber_add_equal_mul _ _)

end Generic

end Moves.Limits.PowerOfNumber
