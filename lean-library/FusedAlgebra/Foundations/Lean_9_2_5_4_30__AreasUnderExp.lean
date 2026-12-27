/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_30__AreasUnderExp: the area under tᵖ·e^(Xt) from 0 to 1, for any number X (tree 9.2.5.4.30)

  Written out as a series the area is Σ Xⁱ/(i!·(p + i + 1)): exp's own series with its i-th term weighed by 1/(p + i + 1), the area
  under tᵖ⁺ⁱ. The weights lie between 0 and 1, so the series settles wherever exp's does (page 9.2.5.4.10), and it needs no division
  by X and no question whether X is 0. One identity between partial sums, true exactly at every step, gives the rule that pins the
  areas down (`area_under_rate_of_power_times_exponential_equal_rise`): X·Aₚ + p·Aₚ₋₁ = e^X − 0ᵖ, the rise of tᵖ·e^(Xt).

  Known mathematics: integration by parts, and the lower incomplete gamma function's series. Mathlib: `integral_exp`,
  `intervalIntegral.integral_mul_deriv_eq_deriv_mul`. Core Lean only, no `sorry`, no choice, no real numbers.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_30__PowerOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__BracketConstructiveReals

namespace Moves.Limits.AreasUnderExp
open Moves.Limits Moves.Limits.Bracket Moves.Limits.SeriesProduct Moves.Limits.CosOfNumber Moves.Limits.PowerOfNumber CircleOp.E Lean.Grind

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false

/-- The weight of Xⁱ/i!: the area 1/(p + i + 1) under tᵖ⁺ⁱ. -/
def areaWeight (p i : Nat) : α := (((p + i : Nat) : α) + 1)⁻¹

theorem natCast_add_one_pos (n : Nat) : (0 : α) < (n : α) + 1 := by
  have := OrderedFieldFacts.natCast_nonneg (α := α) (a := n); constructive_linarith

theorem natCast_add_one_mul_areaWeight (p i : Nat) : (((p + i : Nat) : α) + 1) * areaWeight p i = 1 :=
  Field.mul_inv_cancel (OrderedFieldFacts.ne_of_gt (natCast_add_one_pos _))

theorem neg_one_le_areaWeight_and_le_one (p i : Nat) : -1 ≤ (areaWeight p i : α) ∧ (areaWeight p i : α) ≤ 1 := by
  have a := natCast_add_one_mul_areaWeight (α := α) p i
  have b := natCast_add_one_pos (α := α) (p + i)
  have w : (0 : α) ≤ areaWeight p i := inv_nonneg_of_pos b
  have n := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.natCast_nonneg (α := α) (a := p + i)) w
  constructor <;> constructive_linarith

/-- **The area under tᵖ·e^(Xt) from 0 to 1**, for any number X. -/
def areaUnderPowerTimesExp (p : Nat) (X : Bracket α) : Bracket α := trigOfNumber (areaWeight p) (neg_one_le_areaWeight_and_le_one p) X

/-- The rule for the areas, already exact between partial sums: s·Aₚ(N terms) + p·Aₚ₋₁(N + 1 terms) = e^s(N + 1 terms) − 0ᵖ. -/
theorem mul_seriesAt_add_mul_seriesAt (s : α) (p : Nat) : ∀ N,
    s * seriesAt (areaWeight p) s N + (p : α) * seriesAt (areaWeight (p - 1)) s (N + 1) = expSum s (N + 1) - 0 ^ p
  | 0 => by
    show s * 0 + (p : α) * (0 + areaWeight (p - 1) 0 * 1) = 0 + 1 - 0 ^ p
    cases p with
    | zero => rw [Semiring.natCast_zero, Semiring.pow_zero]; constructive_ring
    | succ p =>
      have := natCast_add_one_mul_areaWeight (α := α) p 0
      rw [Nat.add_zero] at this
      rw [Semiring.natCast_succ, Semiring.pow_succ, show p + 1 - 1 = p from rfl]
      calc _ = ((p : α) + 1) * areaWeight p 0 := by constructive_ring
        _ = _ := by rw [this]; constructive_ring
  | N + 1 => by
    have ih := mul_seriesAt_add_mul_seriesAt s p N
    have term : expTerm s (N + 1) * ((N : α) + 1) = expTerm s N * s := by
      show expTerm s N * (s * ((N : α) + 1)⁻¹) * ((N : α) + 1) = _
      calc _ = expTerm s N * s * (((N : α) + 1) * ((N : α) + 1)⁻¹) := by constructive_ring
        _ = _ := by rw [Field.mul_inv_cancel (OrderedFieldFacts.ne_of_gt (natCast_add_one_pos N))]; constructive_ring
    have shares : s * (areaWeight p N * expTerm s N) + (p : α) * (areaWeight (p - 1) (N + 1) * expTerm s (N + 1)) = expTerm s (N + 1) := by
      have w := natCast_add_one_mul_areaWeight (α := α) p N
      have e : s * (areaWeight p N * expTerm s N) = areaWeight p N * ((N : α) + 1) * expTerm s (N + 1) := by
        calc _ = areaWeight p N * (expTerm s N * s) := by constructive_ring
          _ = _ := by rw [← term]; constructive_ring
      cases p with
      | zero =>
        rw [Nat.zero_add] at w
        rw [e, Semiring.natCast_zero]
        calc _ = (((N : α) + 1) * areaWeight 0 N) * expTerm s (N + 1) := by constructive_ring
          _ = _ := by rw [w]; constructive_ring
      | succ p =>
        have same : (areaWeight (p + 1 - 1) (N + 1) : α) = areaWeight (p + 1) N := by
          unfold areaWeight; rw [show p + 1 - 1 + (N + 1) = p + 1 + N by rw [Nat.add_sub_cancel, Nat.add_right_comm]; rfl]
        rw [e, same]
        rw [Semiring.natCast_add] at w
        calc _ = (((p + 1 : Nat) : α) + N + 1) * areaWeight (p + 1) N * expTerm s (N + 1) := by constructive_ring
          _ = _ := by rw [w]; constructive_ring
    rw [seriesAt_succ (areaWeight p), seriesAt_succ (areaWeight (p - 1)) s (N + 1)]
    show _ = expSum s (N + 1) + expTerm s (N + 1) - 0 ^ p
    calc _ = (s * seriesAt (areaWeight p) s N + (p : α) * seriesAt (areaWeight (p - 1)) s (N + 1)) +
          (s * (areaWeight p N * expTerm s N) + (p : α) * (areaWeight (p - 1) (N + 1) * expTerm s (N + 1))) := by constructive_ring
      _ = _ := by rw [ih, shares]; constructive_ring

theorem areaUnderPowerTimesExp_congr (p : Nat) {X Y : Bracket α} (h : X ≈ Y) :
    areaUnderPowerTimesExp p X ≈ areaUnderPowerTimesExp p Y := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  obtain ⟨s, hX, hY⟩ := shared_point_of_equal h n
  obtain ⟨N, hN⟩ : ∃ N, N = n + expStart (cutBound X) + expStart (cutBound Y) := ⟨_, rfl⟩
  exact ⟨_, trigOfNumber_holds _ (neg_one_le_areaWeight_and_le_one p) X hX (N := N) (by constructive_linarith),
    trigOfNumber_holds _ (neg_one_le_areaWeight_and_le_one p) Y hY (N := N) (by constructive_linarith)⟩

/-- **X·Aₚ + p·Aₚ₋₁ = e^X − 0ᵖ**: the area under the rate of tᵖ·e^(Xt) is how much that curve rises from 0 to 1. -/
theorem area_under_rate_of_power_times_exponential_equal_rise (p : Nat) (X : Bracket α) :
    add (mul X (areaUnderPowerTimesExp p X)) (mul (ofRat (p : α)) (areaUnderPowerTimesExp (p - 1) X)) ≈
      sub (expOfNumber X) (ofRat (0 ^ p)) := by
  apply yield_equal_by_shared_point_at_every_step
  intro n
  have hs := holds_lo X n
  obtain ⟨N, hN⟩ : ∃ N, N = n + expStart (cutBound X) := ⟨_, rfl⟩
  refine ⟨_, add_holds (mul_holds hs (trigOfNumber_holds _ (neg_one_le_areaWeight_and_le_one p) X hs (N := N) (by constructive_linarith)))
    (mul_holds (ofRat_holds _ n) (trigOfNumber_holds _ (neg_one_le_areaWeight_and_le_one (p - 1)) X hs (N := N + 1) (by constructive_linarith))), ?_⟩
  rw [mul_seriesAt_add_mul_seriesAt, show ∀ a b : α, a - b = a + -b from fun a b => by constructive_ring]
  exact add_holds (expOfNumber_holds X hs (by constructive_linarith)) (neg_holds (ofRat_holds _ n))

end Moves.Limits.AreasUnderExp
