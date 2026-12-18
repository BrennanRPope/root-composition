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

/-! ## A number to a whole power -/

/-- **x^k** for a number x and a whole k, by repeated products. -/
def powNum (x : Bracket Rat) : Nat → Bracket Rat
  | 0 => ofRat (1 : Rat)
  | k + 1 => mul (powNum x k) x

theorem powNum_holds {x : Bracket Rat} {n : Nat} {p : Rat} (hp : x.Holds n p) : ∀ k, (powNum x k).Holds n (p ^ k)
  | 0 => by rw [Rat.pow_zero]; exact ofRat_holds 1 n
  | k + 1 => by rw [Rat.pow_succ]; exact mul_holds (powNum_holds hp k) hp

theorem powNum_congr {x y : Bracket Rat} (h : x ≈ y) : ∀ k, powNum x k ≈ powNum y k
  | 0 => equal_refl _
  | k + 1 => mul_congr (powNum_congr h k) h

theorem powNum_add (x : Bracket Rat) (a : Nat) : ∀ b, mul (powNum x a) (powNum x b) ≈ powNum x (a + b)
  | 0 => mul_one _
  | b + 1 => equal_trans (equal_symm (mul_assoc _ _ _)) (mul_congr (powNum_add x a b) (equal_refl x))

theorem powNum_mul (x : Bracket Rat) (a : Nat) : ∀ b, powNum (powNum x a) b ≈ powNum x (a * b)
  | 0 => by rw [Nat.mul_zero]; exact equal_refl _
  | b + 1 => by
    rw [Nat.mul_succ]
    exact equal_trans (mul_congr (powNum_mul x a b) (equal_refl _)) (powNum_add x (a * b) a)

theorem powNum_ofRat (t : Rat) (k : Nat) : powNum (ofRat t) k ≈ ofRat (t ^ k) :=
  (equal_ofRat_iff _ _).mpr fun n => powNum_holds (ofRat_holds t n) k

theorem powNum_one (x : Bracket Rat) : powNum x 1 ≈ x :=
  equal_trans (mul_comm _ _) (mul_one x)

theorem holds_hi' (x : Bracket Rat) (n : Nat) : x.Holds n (x.hi n) := ⟨x.lo_le_hi n, Rat.le_refl⟩

-- `one_le_pow'`: same statement as `Moves.Limits.GammaFractions.one_le_pow`, kept there (one proof per fact, Dec 17, 2026).

/-- A power of a number ≥ 0 is ≥ 0. -/
theorem powNum_nonneg {x : Bracket Rat} (hx : ofRat (0 : Rat) ≤ x) (k : Nat) : ofRat (0 : Rat) ≤ powNum x k := by
  intro n
  have h := powNum_holds (holds_hi' x n) k
  have h0 : (0 : Rat) ≤ x.hi n := hx n
  have := Rat.pow_nonneg (n := k) h0
  show (0 : Rat) ≤ _
  exact Rat.le_trans this h.2

/-! ## Equal powers, equal numbers -/

theorem pow_le_pow_of_le {a b : Rat} (hb : 0 ≤ b) (h : b ≤ a) (k : Nat) : b ^ k ≤ a ^ k :=
  (pow_between hb h k).2

/-- With 0 ≤ b < a, the q-th powers are kept apart: a^q − b^q ≥ a^Q (a − b) > 0. -/
theorem pow_gap_pos {a b : Rat} (hb : 0 ≤ b) (h : b < a) (Q : Nat) : b ^ (Q + 1) < a ^ (Q + 1) := by
  have ha : 0 < a := by grind
  have p := yield_product_keeps_sign_above_zero_power .strict (n := Q) ha
  have m := pow_le_pow_of_le hb (Rat.le_of_lt h) Q
  have m1 := yield_product_monotone_in_one_input .weak .first m hb
  simp only [ProductInput.withFactor] at m1
  have m2 : a ^ Q * b < a ^ Q * a := Rat.mul_lt_mul_of_pos_left h p
  rw [Rat.pow_succ, Rat.pow_succ]
  grind

theorem le_of_powNum_le {x y : Bracket Rat} (_hx : ofRat (0 : Rat) ≤ x) (hy : ofRat (0 : Rat) ≤ y) (Q : Nat)
    (h : powNum x (Q + 1) ≤ powNum y (Q + 1)) : x ≤ y := by
  intro n
  by_cases hc : x.lo n ≤ y.hi n
  · exact hc
  · have hb0 : (0 : Rat) ≤ y.hi n := hy n
    have hlt : y.hi n < x.lo n := by grind
    have g := pow_gap_pos hb0 hlt Q
    obtain ⟨m, hm1, hm2⟩ := narrows_both (powNum x (Q + 1)) (powNum y (Q + 1))
      ((x.lo n ^ (Q + 1) - y.hi n ^ (Q + 1)) / 3) (by grind)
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
    have yk0 : (0 : Rat) ≤ y.hi (m + n) := hy (m + n)
    have e1 := pow_le_pow_of_le (Rat.le_trans hb0 (Rat.le_of_lt hlt)) ax (Q + 1)
    have e2 := pow_le_pow_of_le yk0 ay (Q + 1)
    have hk : (powNum x (Q + 1)).lo (m + n) ≤ (powNum y (Q + 1)).hi (m + n) := h (m + n)
    exfalso
    generalize x.lo n ^ (Q + 1) = A at *
    generalize y.hi n ^ (Q + 1) = B at *
    grind

/-- **yield equal nonnegative numbers by equal positive powers** (candidate).
    Interface: takes numbers x ≥ 0 and y ≥ 0 and a whole Q with x^(Q+1) = y^(Q+1); returns x = y.
    Plain words: two numbers at or above zero whose squares (or cubes, or any q-th powers) are equal are themselves
    equal. If one were above the other, their powers would be kept apart by a fixed gap.
    Formal: 0 ≤ x → 0 ≤ y → x^q ≈ y^q → x ≈ y, q = Q + 1 ≥ 1. Familiar name: injectivity of x ↦ x^q on [0, ∞), the
    uniqueness of nonnegative q-th roots. Mathlib: `pow_left_injective`, `NNReal.pow_left_injective`.
    Was: yield equal nonnegative numbers by equal powers (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_equal_nonnegative_numbers_by_equal_positive_powers {x y : Bracket Rat} (hx : ofRat (0 : Rat) ≤ x) (hy : ofRat (0 : Rat) ≤ y)
    (Q : Nat) (h : powNum x (Q + 1) ≈ powNum y (Q + 1)) : x ≈ y :=
  ⟨le_of_powNum_le hx hy Q h.1, le_of_powNum_le hy hx Q h.2⟩

/-! ## The q-th root of a fraction, by halving -/

/-- One halving: keep the upper half if the midpoint's q-th power is at most T, else the lower half. -/
def halveForRoot (Q : Nat) (T : Rat) (lh : Rat × Rat) : Rat × Rat :=
  if ((lh.1 + lh.2) / 2) ^ (Q + 1) ≤ T then ((lh.1 + lh.2) / 2, lh.2) else (lh.1, (lh.1 + lh.2) / 2)

/-- The cuts for the q-th root of T: start at [0, 1 + T], halve each step. -/
def rootCuts (Q : Nat) (T : Rat) : Nat → Rat × Rat
  | 0 => (0, 1 + T)
  | n + 1 => halveForRoot Q T (rootCuts Q T n)

theorem halve_cases (Q : Nat) (T : Rat) (lh : Rat × Rat) :
    (halveForRoot Q T lh = ((lh.1 + lh.2) / 2, lh.2) ∧ ((lh.1 + lh.2) / 2) ^ (Q + 1) ≤ T) ∨
      (halveForRoot Q T lh = (lh.1, (lh.1 + lh.2) / 2) ∧ T < ((lh.1 + lh.2) / 2) ^ (Q + 1)) := by
  unfold halveForRoot
  by_cases hc : ((lh.1 + lh.2) / 2) ^ (Q + 1) ≤ T
  · left; exact ⟨by simp only [hc, ↓reduceIte], hc⟩
  · right; exact ⟨by simp only [hc, ↓reduceIte], by grind⟩

theorem rootCuts_succ (Q : Nat) (T : Rat) (n : Nat) :
    rootCuts Q T (n + 1) = halveForRoot Q T (rootCuts Q T n) := rfl

/-- What every step keeps: the cuts sit in [0, 1 + T], the lower cut's q-th power is at most T, the upper cut's is
    above T. -/
theorem rootCuts_inv (Q : Nat) {T : Rat} (hT : 0 ≤ T) : ∀ n,
    0 ≤ (rootCuts Q T n).1 ∧ (rootCuts Q T n).1 ≤ (rootCuts Q T n).2 ∧ (rootCuts Q T n).2 ≤ 1 + T ∧
      (rootCuts Q T n).1 ^ (Q + 1) ≤ T ∧ T < (rootCuts Q T n).2 ^ (Q + 1)
  | 0 => by
    show (0 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 1 + T ∧ 1 + T ≤ 1 + T ∧ (0 : Rat) ^ (Q + 1) ≤ T ∧ T < (1 + T) ^ (Q + 1)
    have h1 := Moves.Limits.GammaFractions.one_le_pow (show (1 : Rat) ≤ 1 + T by grind) Q
    have m := yield_product_monotone_in_one_input .weak .second h1 (show (0 : Rat) ≤ 1 + T by grind)
    simp only [ProductInput.withFactor] at m
    rw [Rat.pow_succ, Rat.pow_succ]
    refine ⟨Rat.le_refl, by grind, Rat.le_refl, by grind, by grind⟩
  | n + 1 => by
    have ih := rootCuts_inv Q hT n
    rw [rootCuts_succ]
    rcases halve_cases Q T (rootCuts Q T n) with ⟨e, hc⟩ | ⟨e, hc⟩ <;> rw [e] <;> dsimp only <;>
      exact ⟨by grind, by grind, by grind, by grind, by grind⟩

theorem rootCuts_step (Q : Nat) {T : Rat} (hT : 0 ≤ T) (n : Nat) :
    (rootCuts Q T n).1 ≤ (rootCuts Q T (n + 1)).1 ∧ (rootCuts Q T (n + 1)).2 ≤ (rootCuts Q T n).2 ∧
      ((rootCuts Q T (n + 1)).2 - (rootCuts Q T (n + 1)).1) * 2 = (rootCuts Q T n).2 - (rootCuts Q T n).1 := by
  have ih := rootCuts_inv Q hT n
  rw [rootCuts_succ]
  rcases halve_cases Q T (rootCuts Q T n) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> dsimp only <;>
    exact ⟨by grind, by grind, by grind⟩

/-- **The q-th root of T ≥ 0** (q = Q + 1) as a number: the halving cuts. -/
def rootNum (Q : Nat) (T : Rat) (hT : 0 ≤ T) : Bracket Rat where
  lo n := (rootCuts Q T n).1
  hi n := (rootCuts Q T n).2
  lo_le_hi n := (rootCuts_inv Q hT n).2.1
  lo_up n := (rootCuts_step Q hT n).1
  hi_down n := (rootCuts_step Q hT n).2.1
  narrows := halving_to_zero (fun n => (rootCuts Q T n).2 - (rootCuts Q T n).1)
    (fun n => by have := (rootCuts_step Q hT n).2.2; grind)

theorem rootNum_nonneg (Q : Nat) {T : Rat} (hT : 0 ≤ T) : ofRat (0 : Rat) ≤ rootNum Q T hT := fun n =>
  Rat.le_trans (rootCuts_inv Q hT n).1 (rootCuts_inv Q hT n).2.1

/-- **(T^(1/q))^q = T.** -/
theorem rootNum_pow (Q : Nat) {T : Rat} (hT : 0 ≤ T) : powNum (rootNum Q T hT) (Q + 1) ≈ ofRat T := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hX : (0 : Rat) ≤ 1 + T := by grind
  have hL := powSlope_nonneg hX (Q + 1)
  have hδ : (0 : Rat) < ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹ :=
    Rat.mul_pos hε (yield_inverse_keeps_sign_above_zero .strict (by grind))
  obtain ⟨m, hm⟩ := (rootNum Q T hT).narrows _ hδ
  let k := m + n
  have w := gap_anti (rootNum Q T hT) (show m ≤ k by omega)
  have inv := rootCuts_inv Q hT k
  have sl := (slope_pow (X := 1 + T) (Q + 1)) (rootCuts Q T k).1 (rootCuts Q T k).2 inv.1 inv.2.1 inv.2.2.1
  have hp := powNum_holds (holds_lo_later (rootNum Q T hT) (show n ≤ k by omega)) (Q + 1)
  refine ⟨_, T, hp, ofRat_holds T n, by have := inv.2.2.2.1; show (rootCuts Q T k).1 ^ (Q + 1) ≤ T + ε; grind, ?_⟩
  -- T < hi^q ≤ lo^q + L (hi − lo) ≤ lo^q + L δ ≤ lo^q + ε
  have one : (powSlope (1 + T) (Q + 1) + 1) * (powSlope (1 + T) (Q + 1) + 1)⁻¹ = 1 := by
    have h := yield_equal_one_from_product_with_inverse .second (powSlope (1 + T) (Q + 1) + 1) (by grind)
    simp only [ProductInput.inverseProductIsOne] at h; exact h
  have wk : (rootCuts Q T k).2 - (rootCuts Q T k).1 ≤ ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹ :=
    Rat.le_trans w hm
  have mw := yield_product_monotone_in_one_input .weak .second wk hL
  simp only [ProductInput.withFactor] at mw
  have hw0 : 0 ≤ ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹ := Rat.le_of_lt hδ
  have mL : powSlope (1 + T) (Q + 1) * (ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹) ≤ ε := by
    have e : ε = (powSlope (1 + T) (Q + 1) + 1) * (ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹) := by
      rw [show (powSlope (1 + T) (Q + 1) + 1) * (ε * (powSlope (1 + T) (Q + 1) + 1)⁻¹) =
        ε * ((powSlope (1 + T) (Q + 1) + 1) * (powSlope (1 + T) (Q + 1) + 1)⁻¹) by grind, one]; grind
    grind
  show T ≤ (rootCuts Q T k).1 ^ (Q + 1) + ε
  have := sl.1
  grind

/-! ## T^(p/q) -/

/-- **T^(p/q)** for a fraction T ≥ 0, p whole and q = Q + 1: the q-th root of T, to the p-th power. -/
def fracPow (T : Rat) (hT : 0 ≤ T) (p Q : Nat) : Bracket Rat := powNum (rootNum Q T hT) p

/-- Every number ≥ 0 whose q-th power is T is the root. -/
theorem equal_root_of_pow {x : Bracket Rat} (hx : ofRat (0 : Rat) ≤ x) (Q : Nat) {T : Rat} (hT : 0 ≤ T)
    (h : powNum x (Q + 1) ≈ ofRat T) : x ≈ rootNum Q T hT :=
  yield_equal_nonnegative_numbers_by_equal_positive_powers hx (rootNum_nonneg Q hT) Q
    (equal_trans h (equal_symm (rootNum_pow Q hT)))

/-- **Whole powers come back**: T^(p/1) = T^p. -/
theorem fracPow_over_one (T : Rat) (hT : 0 ≤ T) (p : Nat) : fracPow T hT p 0 ≈ ofRat (T ^ p) := by
  have h1 : powNum (ofRat T) 1 ≈ ofRat T := by
    have := powNum_ofRat T 1
    rwa [Rat.pow_one] at this
  have r : ofRat T ≈ rootNum 0 T hT := equal_root_of_pow (fun _ => hT) 0 hT h1
  exact equal_trans (powNum_congr (equal_symm r) p) (powNum_ofRat T p)

/-- **T^(kp/kq) = T^(p/q)**: the power depends only on the fraction. With k = K + 1, kq = (K + 1) Q + K + 1. -/
theorem fracPow_depends_only_on_fraction (T : Rat) (hT : 0 ≤ T) (p Q K : Nat) :
    fracPow T hT ((K + 1) * p) ((K + 1) * Q + K) ≈ fracPow T hT p Q := by
  let ρ := rootNum ((K + 1) * Q + K) T hT
  have hσ : ofRat (0 : Rat) ≤ powNum ρ (K + 1) := powNum_nonneg (rootNum_nonneg _ hT) (K + 1)
  have e : (K + 1) * (Q + 1) = (K + 1) * Q + K + 1 := by grind
  have pw : powNum (powNum ρ (K + 1)) (Q + 1) ≈ ofRat T := by
    refine equal_trans (powNum_mul ρ (K + 1) (Q + 1)) ?_
    rw [e]; exact rootNum_pow _ hT
  have σr := equal_root_of_pow hσ Q hT pw
  exact equal_trans (equal_symm (powNum_mul ρ (K + 1) p)) (powNum_congr σr p)

/-- **T^a · T^b = T^(a + b)** over the same denominator. -/
theorem fracPow_mul_same_denominator (T : Rat) (hT : 0 ≤ T) (p p' Q : Nat) :
    mul (fracPow T hT p Q) (fracPow T hT p' Q) ≈ fracPow T hT (p + p') Q :=
  powNum_add _ p p'

/-- **T^(p/q) · T^(p'/q') = T^((p q' + p' q)/(q q'))**, over any two denominators. -/
theorem fracPow_mul (T : Rat) (hT : 0 ≤ T) (p Q p' Q' : Nat) :
    mul (fracPow T hT p Q) (fracPow T hT p' Q') ≈
      fracPow T hT ((Q' + 1) * p + (Q + 1) * p') ((Q' + 1) * Q + Q') := by
  have a := fracPow_depends_only_on_fraction T hT p Q Q'
  have b := fracPow_depends_only_on_fraction T hT p' Q' Q
  have e : (Q + 1) * Q' + Q = (Q' + 1) * Q + Q' := by grind
  rw [e] at b
  exact equal_trans (mul_congr (equal_symm a) (equal_symm b)) (fracPow_mul_same_denominator T hT _ _ _)

/-- **(T^(1/q))^q = T.** -/
theorem fracPow_root_to_the_q (T : Rat) (hT : 0 ≤ T) (Q : Nat) :
    powNum (fracPow T hT 1 Q) (Q + 1) ≈ ofRat T :=
  equal_trans (powNum_congr (powNum_one _) (Q + 1)) (rootNum_pow Q hT)

/-- Check: **√4 = 2.** -/
theorem fracPow_four_half_equal_two : fracPow 4 (by decide +kernel) 1 1 ≈ ofRat (2 : Rat) := by
  have h : powNum (ofRat (2 : Rat)) 2 ≈ ofRat (4 : Rat) := by
    have := powNum_ofRat 2 2
    rwa [show (2 : Rat) ^ 2 = 4 by decide +kernel] at this
  exact equal_trans (powNum_one _) (equal_symm (equal_root_of_pow (fun _ => show (0 : Rat) ≤ 2 by decide +kernel) 1 _ h))

/-- Check: **4^(3/2) = 8.** -/
theorem fracPow_four_three_halves_equal_eight : fracPow 4 (by decide +kernel) 3 1 ≈ ofRat (8 : Rat) := by
  have r := equal_trans (equal_symm (powNum_one _)) fracPow_four_half_equal_two
  have := powNum_ofRat 2 3
  rw [show (2 : Rat) ^ 3 = 8 by decide +kernel] at this
  exact equal_trans (powNum_congr r 3) this

end Moves.Limits.FractionPowers
