import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_4_25__NegativePowers
import FusedAlgebra.Foundations.Lean_9_2_5_4_26__BoxAreas
import FusedAlgebra.Foundations.Lean_9_2_5_4_31__AreaLog

/-! # Closing rate of the fused natural constants (core Lean 4, no Mathlib)

What is here: the structural ladder lemma behind the closed form on [1,2],
a growth template for the escape count, the exact integer facts behind
the numbers ln 2 < 0.7, ln 4 > 1.38, 2(ln 2)^2 < 1, and the same bounds proved
for log 2 and 1/log 4 themselves, as numbers closed in on by fractions
(page 9.2.5.4.6).  The remaining real-analysis steps (fixed points of s, the
escape-time estimate, the two sandwich bounds) are argued on the page and
checked numerically in Python, not proved here. -/

namespace FusedRate

/-- Plain iteration, defined here so nothing depends on library lemmas. -/
def iter {α : Type} (s : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter s n (s x)

/-- Ladder lemma: if each rung is the one below it run after one step of `s`,
    then rung j is the bottom rung run after j steps of `s`.
    On [1,2] the fused-linear rungs satisfy this with f x = b^x and s x = b^(x-1),
    which gives H_k(b,x) = b^(s^(k-3)(x)). -/
theorem ladder {α : Type} (f s : α → α) (G : Nat → α → α)
    (h0 : ∀ x, G 0 x = f x) (hs : ∀ j x, G (j + 1) x = G j (s x)) :
    ∀ j x, G j x = f (iter s j x)
  | 0, x => by rw [h0]; rfl
  | j + 1, x => by rw [hs, ladder f s G h0 hs j (s x)]; rfl

/-- Growth template: if each step multiplies the gap by at least p/q,
    then after j steps it is at least (p/q)^j times the start. -/
theorem grow (d : Nat → Nat) (p q : Nat) (h : ∀ j, p * d j ≤ q * d (j + 1)) :
    ∀ j, p ^ j * d 0 ≤ q ^ j * d j
  | 0 => by rw [Nat.pow_zero, Nat.pow_zero]; exact Nat.le_refl _
  | j + 1 => by
      have ih := grow d p q h j
      have hj := h j
      calc p ^ (j + 1) * d 0 = p * (p ^ j * d 0) := by rw [Nat.pow_succ]; rw [Nat.mul_comm (p ^ j) p, Nat.mul_assoc]
        _ ≤ p * (q ^ j * d j) := Nat.mul_le_mul_left p ih
        _ = q ^ j * (p * d j) := by rw [← Nat.mul_assoc, Nat.mul_comm p (q ^ j), Nat.mul_assoc]
        _ ≤ q ^ j * (q * d (j + 1)) := Nat.mul_le_mul_left _ hj
        _ = q ^ (j + 1) * d (j + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-! ### Integer facts behind the numbers in the rate

Each line is an exact integer inequality checked by the kernel. What they mean
uses two textbook facts not proved here: (1 + 1/n)^n < e for every n, and
e < 2.7182819. The section after this one needs neither.

* `two_lt` : 2·1000^700 < 1001^700, so 2 < (1.001)^700 < e^0.7, so ln 2 < 0.7.
* `e_pow_lt` : 27182819^69 < 2^100·10^483, so e^69 < 2^100, so ln 2 > 0.69.
Together: 1.38 < ln 4 < 1.4, so 0.714 < 1/ln 4 < 0.7247, and
2(ln 2)^2 < 0.98 < 1 (the fact that makes the upper bound work). -/

set_option exponentiation.threshold 1000 in
theorem two_lt : 2 * 1000 ^ 700 < 1001 ^ 700 := by decide
set_option exponentiation.threshold 1000 in
theorem e_pow_lt : 27182819 ^ 69 < 2 ^ 100 * 10 ^ 483 := by decide
theorem sq_bound : 2 * 70 * 70 < 100 * 100 := by decide        -- 2·(0.7)^2 < 1
-- 1/1.4 > 0.714 and 1/1.38 < 0.7247
theorem inv_lo : 714 * 14 < 10000 := by decide
theorem inv_hi : 1000000 < 7247 * 138 := by decide

/-! ### The same bounds for the logarithm itself -/

section Logarithm
open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.NegativePowers Moves.Limits.BoxAreas Moves.Limits.AreaLog
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

/-- **2(log 2)² stays below 1**: it is at most 0.962. This is what makes the upper bound of the rate work.
    Plain words: log 2 is a little under seven tenths, and twice its square falls short of 1 by nearly four hundredths.
    Formal: 2·(log 2)² ≤ 962/1000, for log 2 as a number closed in on by fractions. -/
theorem two_mul_log_two_sq_le :
    mul (ofRat 2) (mul (log (2 : Fraction) (by decide)) (log 2 (by decide))) ≤ ofRat (962 / 1000) := by
  have low : ofRat (0 : Fraction) ≤ log (2 : Fraction) (by decide) :=
    le_trans (y := ofRat (6931 / 10000)) (fun _ => (by decide : (0 : Fraction) ≤ 6931 / 10000)) log_two_four_places.1
  have square := le_trans (bracket_mul_le_mul_of_nonneg low low log_two_four_places.2 log_two_four_places.2) (mul_ofRat _ _).1
  have nonneg : ofRat (0 : Fraction) ≤ mul (log (2 : Fraction) (by decide)) (log 2 (by decide)) :=
    le_trans (mul_ofRat 0 0).2 (bracket_mul_le_mul_of_nonneg (le_refl _) (le_refl _) low low)
  exact le_trans (bracket_mul_le_mul_of_nonneg (fun _ => (by decide : (0 : Fraction) ≤ 2)) nonneg (le_refl _) square)
    (le_trans (mul_ofRat _ _).1 fun _ => (by decide : 2 * (6932 / 10000 * (6932 / 10000)) ≤ (962 / 1000 : Fraction)))

/-- log 4 is twice log 2: the area under 1/x from 1 to 4 is two copies of the area from 1 to 2. -/
theorem log_four_eq_log_two_add_log_two :
    log (4 : Fraction) (by decide) ≈ add (log 2 (by decide)) (log 2 (by decide)) := by
  have double : ∀ (t : Fraction) (positive : 0 < t), t = 2 * 2 → log t positive ≈ add (log 2 (by decide)) (log 2 (by decide)) := by
    rintro _ _ rfl; exact yield_log_of_product_equal_sum_of_logs (by decide) (by decide)
  exact double 4 (by decide) (by decide)

/-- log 4 is at least 1.3862. -/
theorem le_log_four : ofRat (13862 / 10000 : Fraction) ≤ log (4 : Fraction) (by decide) :=
  le_trans (y := ofRat (6931 / 10000 + 6931 / 10000)) (fun _ => (by decide : (13862 / 10000 : Fraction) ≤ 6931 / 10000 + 6931 / 10000))
    (le_trans (add_le_add log_two_four_places.1 log_two_four_places.1) log_four_eq_log_two_add_log_two.2)

/-- log 4 is at most 1.3864. -/
theorem log_four_le : log (4 : Fraction) (by decide) ≤ ofRat (13864 / 10000 : Fraction) :=
  le_trans log_four_eq_log_two_add_log_two.1 (le_trans (add_le_add log_two_four_places.2 log_two_four_places.2)
    fun _ => (by decide : (6932 / 10000 + 6932 / 10000 : Fraction) ≤ 13864 / 10000))

/-- **1/log 4, the factor by which the gap to 1 shrinks on each rung, is at least 0.7212.** With `invNum_log_four_le` it is
    known to three places (0.72134…).
    Formal: the reciprocal of the number log 4 is at least 7212/10000. -/
theorem le_invNum_log_four :
    ofRat (7212 / 10000 : Fraction) ≤ invNum (log 4 (by decide)) (13862 / 10000) (by decide) le_log_four :=
  le_trans (y := ofRat (13864 / 10000)⁻¹) (fun _ => (by decide : (7212 / 10000 : Fraction) ≤ (13864 / 10000)⁻¹))
    (le_trans (invNum_ofRat (by decide) (le_refl _)).2 (invNum_anti _ _ _ _ log_four_le))

/-- **1/log 4 is at most 0.7215.** Formal: the reciprocal of the number log 4 is at most 7215/10000. -/
theorem invNum_log_four_le :
    invNum (log (4 : Fraction) (by decide)) (13862 / 10000) (by decide) le_log_four ≤ ofRat (7215 / 10000 : Fraction) :=
  le_trans (invNum_anti (by decide) _ (le_refl _) _ le_log_four)
    (le_trans (invNum_ofRat (by decide) (le_refl _)).1 fun _ => (by decide : (13862 / 10000 : Fraction)⁻¹ ≤ 7215 / 10000))

end Logarithm
end FusedRate

