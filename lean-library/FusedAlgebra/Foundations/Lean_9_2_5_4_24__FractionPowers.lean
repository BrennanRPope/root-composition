import FusedAlgebra.Foundations.Lean_9_2_5_4_18__Gamma
import FusedAlgebra.Foundations.Lean_9_2_5_4_21__GammaAtFractions

/-!
# Powers t^s at fractions s (page 9.2.5.4.24)

Brennan, Dec 13, 2026 ("Build t^s next"): powers t^s for fractional s, the bridge Γ needs to reach its t-form.
Built from whole powers and roots only, the way the Γ pages use only whole powers:

* `powNum x k`: a number to a whole power, by repeated products of brackets.
* `yield_equal_nonnegative_numbers_by_equal_positive_powers` (candidate move): two numbers ≥ 0 with equal q-th powers are
  equal. One argument: if one were above the other, their q-th powers would be kept apart by a fixed gap.
* `rootNum Q T`: the q-th root of a fraction T ≥ 0 (q = Q + 1), as a number, by halving [0, 1 + T] and keeping the
  half where the cut's q-th power passes T. Its q-th power is T.
* `fracPow T p Q` = T^(p/q) = (T^(1/q))^p. It depends only on the fraction p/q, T^a · T^b = T^(a + b), at q = 1 it
  is the whole power, and √4 = 2, 4^(3/2) = 8.

Known math: roots by bisection, and the power rules for rational exponents. Mathlib: `Real.rpow`, `NNReal.rpow`,
`Real.sqrt`. Ours: on brackets of fractions in core Lean, with whole powers only. Core Lean only, no `sorry`.
-/

namespace Moves.Limits.FractionPowers

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Gamma Moves.Limits.Integral Moves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## A number to a whole power -/

/-- **x^k** for a number x and a whole k, by repeated products. -/
def powNum (x : Bracket α) : Nat → Bracket α
  | 0 => ofRat (1 : α)
  | k + 1 => mul (powNum x k) x

theorem powNum_holds {x : Bracket α} {n : Nat} {p : α} (hp : x.Holds n p) : ∀ k, (powNum x k).Holds n (p ^ k)
  | 0 => by rw [OrderedFieldFacts.pow_zero]; exact ofRat_holds 1 n
  | k + 1 => by rw [OrderedFieldFacts.pow_succ]; exact mul_holds (powNum_holds hp k) hp

theorem powNum_congr {x y : Bracket α} (h : x ≈ y) : ∀ k, powNum x k ≈ powNum y k
  | 0 => equal_refl _
  | k + 1 => mul_congr (powNum_congr h k) h

theorem powNum_add (x : Bracket α) (a : Nat) : ∀ b, mul (powNum x a) (powNum x b) ≈ powNum x (a + b)
  | 0 => mul_one _
  | b + 1 => equal_trans (equal_symm (mul_assoc _ _ _)) (mul_congr (powNum_add x a b) (equal_refl x))

theorem powNum_mul (x : Bracket α) (a : Nat) : ∀ b, powNum (powNum x a) b ≈ powNum x (a * b)
  | 0 => by rw [Nat.mul_zero]; exact equal_refl _
  | b + 1 => by
    rw [Nat.mul_succ]
    exact equal_trans (mul_congr (powNum_mul x a b) (equal_refl _)) (powNum_add x (a * b) a)

theorem powNum_ofRat (t : α) (k : Nat) : powNum (ofRat t) k ≈ ofRat (t ^ k) :=
  (equal_ofRat_iff _ _).mpr fun n => powNum_holds (ofRat_holds t n) k

theorem powNum_one (x : Bracket α) : powNum x 1 ≈ x :=
  equal_trans (mul_comm _ _) (mul_one x)

theorem holds_hi' (x : Bracket α) (n : Nat) : x.Holds n (x.hi n) := ⟨x.lo_le_hi n, OrderedFieldFacts.le_refl⟩

-- `one_le_pow'`: same statement as `Moves.Limits.GammaFractions.one_le_pow`, kept there (one proof per fact, Dec 17, 2026).

/-- A power of a number ≥ 0 is ≥ 0. -/
theorem powNum_nonneg {x : Bracket α} (hx : ofRat (0 : α) ≤ x) (k : Nat) : ofRat (0 : α) ≤ powNum x k := by
  intro n
  have h := powNum_holds (holds_hi' x n) k
  have h0 : (0 : α) ≤ x.hi n := hx n
  have := OrderedFieldFacts.pow_nonneg (n := k) h0
  show (0 : α) ≤ _
  exact OrderedFieldFacts.le_trans this h.2

/-! ## Equal powers, equal numbers -/

/-- Powers keep order for numbers that aren't negative: 0 ≤ b ≤ a gives bᵏ ≤ aᵏ. -/
theorem pow_le_pow_of_le {a b : α} (hb : 0 ≤ b) (h : b ≤ a) (k : Nat) : b ^ k ≤ a ^ k :=
  (pow_between hb h k).2

/-- With 0 ≤ b < a, the q-th powers are kept apart: a^q − b^q ≥ a^Q (a − b) > 0. -/
theorem pow_gap_pos {a b : α} (hb : 0 ≤ b) (h : b < a) (Q : Nat) : b ^ (Q + 1) < a ^ (Q + 1) := by
  have ha : 0 < a := by constructive_linarith
  have p := yield_product_keeps_sign_above_zero_power .strict (n := Q) ha
  have m := pow_le_pow_of_le hb (OrderedFieldFacts.le_of_lt h) Q
  have m1 := yield_product_monotone_in_one_input .weak .first m hb
  simp only [ProductInput.withFactor, Strictness.bound] at m1
  have m2 : a ^ Q * b < a ^ Q * a := OrderedFieldFacts.mul_lt_mul_of_pos_left h p
  rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]
  constructive_linarith

theorem le_of_powNum_le {x y : Bracket α} (_hx : ofRat (0 : α) ≤ x) (hy : ofRat (0 : α) ≤ y) (Q : Nat)
    (h : powNum x (Q + 1) ≤ powNum y (Q + 1)) : x ≤ y := by
  intro n
  by_cases hc : x.lo n ≤ y.hi n
  · exact hc
  · have hb0 : (0 : α) ≤ y.hi n := hy n
    have hlt : y.hi n < x.lo n := by constructive_linarith
    have g := pow_gap_pos hb0 hlt Q
    obtain ⟨m, hm1, hm2⟩ := narrows_both (powNum x (Q + 1)) (powNum y (Q + 1))
      ((x.lo n ^ (Q + 1) - y.hi n ^ (Q + 1)) / 3) (by constructive_linarith)
    have w1 := gap_anti (powNum x (Q + 1)) (show m ≤ m + n by constructive_linarith)
    have w2 := gap_anti (powNum y (Q + 1)) (show m ≤ m + n by constructive_linarith)
    have px := powNum_holds (holds_lo x (m + n)) (Q + 1)
    have py := powNum_holds (holds_hi' y (m + n)) (Q + 1)
    have px1 := px.1
    have px2 := px.2
    have py1 := py.1
    have py2 := py.2
    have ax : x.lo n ≤ x.lo (m + n) := lo_mono x (show n ≤ m + n by constructive_linarith)
    have ay : y.hi (m + n) ≤ y.hi n := hi_anti y (show n ≤ m + n by constructive_linarith)
    have yk0 : (0 : α) ≤ y.hi (m + n) := hy (m + n)
    have e1 := pow_le_pow_of_le (OrderedFieldFacts.le_trans hb0 (OrderedFieldFacts.le_of_lt hlt)) ax (Q + 1)
    have e2 := pow_le_pow_of_le yk0 ay (Q + 1)
    have hk : (powNum x (Q + 1)).lo (m + n) ≤ (powNum y (Q + 1)).hi (m + n) := h (m + n)
    exfalso
    generalize x.lo n ^ (Q + 1) = A at *
    generalize y.hi n ^ (Q + 1) = B at *
    constructive_linarith

/-- **yield equal nonnegative numbers by equal positive powers** (candidate).
    Interface: takes numbers x ≥ 0 and y ≥ 0 and a whole Q with x^(Q+1) = y^(Q+1); returns x = y.
    Plain words: two numbers at or above zero whose squares (or cubes, or any q-th powers) are equal are themselves
    equal. If one were above the other, their powers would be kept apart by a fixed gap.
    Formal: 0 ≤ x → 0 ≤ y → x^q ≈ y^q → x ≈ y, q = Q + 1 ≥ 1. Familiar name: injectivity of x ↦ x^q on [0, ∞), the
    uniqueness of nonnegative q-th roots. Mathlib: `pow_left_injective`, `NNReal.pow_left_injective`.
    Was: yield equal nonnegative numbers by equal powers (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_equal_nonnegative_numbers_by_equal_positive_powers {x y : Bracket α} (hx : ofRat (0 : α) ≤ x) (hy : ofRat (0 : α) ≤ y)
    (Q : Nat) (h : powNum x (Q + 1) ≈ powNum y (Q + 1)) : x ≈ y :=
  ⟨le_of_powNum_le hx hy Q h.1, le_of_powNum_le hy hx Q h.2⟩

/-! ## The q-th root of a fraction, by halving -/

/-- One halving: keep the upper half if the midpoint's q-th power is at most T, else the lower half. -/
def halveForRoot (Q : Nat) (T : α) (lh : α × α) : α × α :=
  if ((lh.1 + lh.2) / 2) ^ (Q + 1) ≤ T then ((lh.1 + lh.2) / 2, lh.2) else (lh.1, (lh.1 + lh.2) / 2)

/-- The cuts for the q-th root of T: start at [0, 1 + T], halve each step. -/
def rootCuts (Q : Nat) (T : α) : Nat → α × α
  | 0 => (0, 1 + T)
  | n + 1 => halveForRoot Q T (rootCuts Q T n)

theorem halve_cases (Q : Nat) (T : α) (lh : α × α) :
    (halveForRoot Q T lh = ((lh.1 + lh.2) / 2, lh.2) ∧ ((lh.1 + lh.2) / 2) ^ (Q + 1) ≤ T) ∨
      (halveForRoot Q T lh = (lh.1, (lh.1 + lh.2) / 2) ∧ T < ((lh.1 + lh.2) / 2) ^ (Q + 1)) := by
  unfold halveForRoot
  by_cases hc : ((lh.1 + lh.2) / 2) ^ (Q + 1) ≤ T
  · left; exact ⟨by simp only [hc, ↓reduceIte], hc⟩
  · right; exact ⟨by simp only [hc, ↓reduceIte], by constructive_linarith⟩

theorem rootCuts_succ (Q : Nat) (T : α) (n : Nat) :
    rootCuts Q T (n + 1) = halveForRoot Q T (rootCuts Q T n) := rfl

/-- What every step keeps: the cuts sit in [0, 1 + T], the lower cut's q-th power is at most T, the upper cut's is
    above T. -/
theorem rootCuts_inv (Q : Nat) {T : α} (hT : 0 ≤ T) : ∀ n,
    0 ≤ (rootCuts Q T n).1 ∧ (rootCuts Q T n).1 ≤ (rootCuts Q T n).2 ∧ (rootCuts Q T n).2 ≤ 1 + T ∧
      (rootCuts Q T n).1 ^ (Q + 1) ≤ T ∧ T < (rootCuts Q T n).2 ^ (Q + 1)
  | 0 => by
    show (0 : α) ≤ 0 ∧ (0 : α) ≤ 1 + T ∧ 1 + T ≤ 1 + T ∧ (0 : α) ^ (Q + 1) ≤ T ∧ T < (1 + T) ^ (Q + 1)
    have h1 := Moves.Limits.GammaFractions.one_le_pow (show (1 : α) ≤ 1 + T by constructive_linarith) Q
    have m := yield_product_monotone_in_one_input .weak .second h1 (show (0 : α) ≤ 1 + T by constructive_linarith)
    simp only [ProductInput.withFactor, Strictness.bound] at m
    rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]
    refine ⟨OrderedFieldFacts.le_refl, by constructive_linarith, OrderedFieldFacts.le_refl, by constructive_linarith, by constructive_linarith⟩
  | n + 1 => by
    have ih := rootCuts_inv Q hT n
    rw [rootCuts_succ]
    rcases halve_cases Q T (rootCuts Q T n) with ⟨e, hc⟩ | ⟨e, hc⟩ <;> rw [e] <;> dsimp only <;>
      exact ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith, by constructive_linarith, by constructive_linarith⟩

theorem rootCuts_step (Q : Nat) {T : α} (hT : 0 ≤ T) (n : Nat) :
    (rootCuts Q T n).1 ≤ (rootCuts Q T (n + 1)).1 ∧ (rootCuts Q T (n + 1)).2 ≤ (rootCuts Q T n).2 ∧
      ((rootCuts Q T (n + 1)).2 - (rootCuts Q T (n + 1)).1) * 2 = (rootCuts Q T n).2 - (rootCuts Q T n).1 := by
  have ih := rootCuts_inv Q hT n
  rw [rootCuts_succ]
  rcases halve_cases Q T (rootCuts Q T n) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> dsimp only <;>
    exact ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith⟩

/-- **The q-th root of T ≥ 0** (q = Q + 1) as a number: the halving cuts. -/
def rootNum (Q : Nat) (T : α) (hT : 0 ≤ T) : Bracket α where
  lo n := (rootCuts Q T n).1
  hi n := (rootCuts Q T n).2
  lo_le_hi n := (rootCuts_inv Q hT n).2.1
  lo_up n := (rootCuts_step Q hT n).1
  hi_down n := (rootCuts_step Q hT n).2.1
  narrows := halving_to_zero (fun n => (rootCuts Q T n).2 - (rootCuts Q T n).1)
    (fun n => by have := (rootCuts_step Q hT n).2.2; constructive_linarith)

theorem rootNum_nonneg (Q : Nat) {T : α} (hT : 0 ≤ T) : ofRat (0 : α) ≤ rootNum Q T hT := fun n =>
  OrderedFieldFacts.le_trans (rootCuts_inv Q hT n).1 (rootCuts_inv Q hT n).2.1

/-- **(T^(1/q))^q = T.** -/
theorem rootNum_pow (Q : Nat) {T : α} (hT : 0 ≤ T) : powNum (rootNum Q T hT) (Q + 1) ≈ ofRat T := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hX : (0 : α) ≤ 1 + T := by constructive_linarith
  have hL := powSlope_nonneg hX (Q + 1)
  have hδ : (0 : α) < ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹ :=
    OrderedFieldFacts.mul_pos hε (yield_inverse_keeps_sign_above_zero .strict (by constructive_linarith))
  obtain ⟨m, hm⟩ := (rootNum Q T hT).narrows _ hδ
  let k := m + n
  have w := gap_anti (rootNum Q T hT) (show m ≤ k from Nat.le_add_right m n)
  have inv := rootCuts_inv Q hT k
  have sl := (slope_pow (X := 1 + T) (Q + 1)) (rootCuts Q T k).1 (rootCuts Q T k).2 inv.1 inv.2.1 inv.2.2.1
  have hp := powNum_holds (holds_lo_later (rootNum Q T hT) (show n ≤ k from Nat.le_add_left n m)) (Q + 1)
  refine ⟨_, T, hp, ofRat_holds T n, by have := inv.2.2.2.1; show (rootCuts Q T k).1 ^ (Q + 1) ≤ T + ε; constructive_linarith, ?_⟩
  -- T < hi^q ≤ lo^q + L (hi − lo) ≤ lo^q + L δ ≤ lo^q + ε
  have one : (powSlope (1 + T) (Q + 1) + 1) * (powSlope (1 + T) (Q + 1) + 1)⁻¹ = 1 :=
    OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have wk : (rootCuts Q T k).2 - (rootCuts Q T k).1 ≤ ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹ :=
    OrderedFieldFacts.le_trans w hm
  have mw := yield_product_monotone_in_one_input .weak .second wk hL
  simp only [ProductInput.withFactor, Strictness.bound] at mw
  have hw0 : 0 ≤ ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹ := OrderedFieldFacts.le_of_lt hδ
  have mL : powSlope (1 + T) (Q + 1) * (ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹) ≤ ε := by
    have e : ε = (powSlope (1 + T) (Q + 1) + 1) * (ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹) := by
      rw [show (powSlope (1 + T) (Q + 1) + 1) * (ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹) =
        ε * ((powSlope (1 + T) (Q + 1) + 1) * (powSlope (1 + T) (Q + 1) + 1)⁻¹) by constructive_ring, one]; constructive_ring
    constructive_linarith
  show T ≤ (rootCuts Q T k).1 ^ (Q + 1) + ε
  have := sl.1
  constructive_linarith

/-! ## T^(p/q) -/

/-- **T^(p/q)** for a fraction T ≥ 0, p whole and q = Q + 1: the q-th root of T, to the p-th power. -/
def fracPow (T : α) (hT : 0 ≤ T) (p Q : Nat) : Bracket α := powNum (rootNum Q T hT) p

/-- Every number ≥ 0 whose q-th power is T is the root. -/
theorem equal_root_of_pow {x : Bracket α} (hx : ofRat (0 : α) ≤ x) (Q : Nat) {T : α} (hT : 0 ≤ T)
    (h : powNum x (Q + 1) ≈ ofRat T) : x ≈ rootNum Q T hT :=
  yield_equal_nonnegative_numbers_by_equal_positive_powers hx (rootNum_nonneg Q hT) Q
    (equal_trans h (equal_symm (rootNum_pow Q hT)))

/-- **Whole powers come back**: T^(p/1) = T^p. -/
theorem fracPow_over_one (T : α) (hT : 0 ≤ T) (p : Nat) : fracPow T hT p 0 ≈ ofRat (T ^ p) := by
  have h1 : powNum (ofRat T) 1 ≈ ofRat T := by
    have := powNum_ofRat T 1
    rwa [OrderedFieldFacts.pow_one] at this
  have r : ofRat T ≈ rootNum 0 T hT := equal_root_of_pow (fun _ => hT) 0 hT h1
  exact equal_trans (powNum_congr (equal_symm r) p) (powNum_ofRat T p)

/-- **T^(kp/kq) = T^(p/q)**: the power depends only on the fraction. With k = K + 1, kq = (K + 1) Q + K + 1. -/
theorem fracPow_depends_only_on_fraction (T : α) (hT : 0 ≤ T) (p Q K : Nat) :
    fracPow T hT ((K + 1) * p) ((K + 1) * Q + K) ≈ fracPow T hT p Q := by
  let ρ := rootNum ((K + 1) * Q + K) T hT
  have hσ : ofRat (0 : α) ≤ powNum ρ (K + 1) := powNum_nonneg (rootNum_nonneg _ hT) (K + 1)
  have e : (K + 1) * (Q + 1) = (K + 1) * Q + K + 1 := by constructive_ring
  have pw : powNum (powNum ρ (K + 1)) (Q + 1) ≈ ofRat T := by
    refine equal_trans (powNum_mul ρ (K + 1) (Q + 1)) ?_
    rw [e]; exact rootNum_pow _ hT
  have σr := equal_root_of_pow hσ Q hT pw
  exact equal_trans (equal_symm (powNum_mul ρ (K + 1) p)) (powNum_congr σr p)

/-- **T^a · T^b = T^(a + b)** over the same denominator. -/
theorem fracPow_mul_same_denominator (T : α) (hT : 0 ≤ T) (p p' Q : Nat) :
    mul (fracPow T hT p Q) (fracPow T hT p' Q) ≈ fracPow T hT (p + p') Q :=
  powNum_add _ p p'

/-- **T^(p/q) · T^(p'/q') = T^((p q' + p' q)/(q q'))**, over any two denominators. -/
theorem fracPow_mul (T : α) (hT : 0 ≤ T) (p Q p' Q' : Nat) :
    mul (fracPow T hT p Q) (fracPow T hT p' Q') ≈
      fracPow T hT ((Q' + 1) * p + (Q + 1) * p') ((Q' + 1) * Q + Q') := by
  have a := fracPow_depends_only_on_fraction T hT p Q Q'
  have b := fracPow_depends_only_on_fraction T hT p' Q' Q
  have e : (Q + 1) * Q' + Q = (Q' + 1) * Q + Q' := by constructive_ring
  rw [e] at b
  exact equal_trans (mul_congr (equal_symm a) (equal_symm b)) (fracPow_mul_same_denominator T hT _ _ _)

/-- **(T^(1/q))^q = T.** -/
theorem fracPow_root_to_the_q (T : α) (hT : 0 ≤ T) (Q : Nat) :
    powNum (fracPow T hT 1 Q) (Q + 1) ≈ ofRat T :=
  equal_trans (powNum_congr (powNum_one _) (Q + 1)) (rootNum_pow Q hT)

/-- Check: **√4 = 2.** -/
theorem fracPow_four_half_equal_two : fracPow (4 : α) (by constructive_linarith) 1 1 ≈ ofRat (2 : α) := by
  have h : powNum (ofRat (2 : α)) 2 ≈ ofRat (4 : α) := by
    have := powNum_ofRat (2 : α) 2
    rwa [show (2 : α) ^ 2 = 4 by constructive_ring] at this
  exact equal_trans (powNum_one _) (equal_symm (equal_root_of_pow (fun _ => show (0 : α) ≤ 2 by constructive_linarith) 1 _ h))

/-- Check: **4^(3/2) = 8.** -/
theorem fracPow_four_three_halves_equal_eight : fracPow (4 : α) (by constructive_linarith) 3 1 ≈ ofRat (8 : α) := by
  have r := equal_trans (equal_symm (powNum_one _)) (fracPow_four_half_equal_two (α := α))
  have := powNum_ofRat (2 : α) 3
  rw [show (2 : α) ^ 3 = 8 by constructive_ring] at this
  exact equal_trans (powNum_congr r 3) this


end Generic

end Moves.Limits.FractionPowers
