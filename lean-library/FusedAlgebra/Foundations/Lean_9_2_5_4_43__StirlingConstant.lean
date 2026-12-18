/-
# Stirling's constant from Wallis ratio bounds (page 9.2.5.4.43)

Rung 4 of the Lee–Yang bound ladder (docs/LEE-YANG-BOUNDS.md), shared part. Brennan, Dec 15, 2026, on a call:
"let's try both and see which one we like best at the end" (both routes to the constant, through Gamma and through
Wallis). Each route ends by squeezing π between Wallis ratios; this page turns that squeeze into the constant.

The Wallis ratio is w(n) = 16ⁿ·(n!)⁴ / (n·((2n)!)²). Log turns its products into sums, and the Stirling gaps
d(n) = log n! − (n + ½)·log n + n of page 9.2.5.4.42 give exactly

    log(2·w(n)) = 4·d(n) − 2·d(2n).

Both gaps sit within 1/(12n) of C, so log(2·w(n)) is within 1/(3n) of 2C. If π ≤ w(n) ≤ (1 + 1/(k + 1))·π along whole
numbers n ≥ k + 1, the only number left for 2C is log 2π, so

    e^(2C) = 2π, that is, C = log √(2π).

Core Lean only, no real-number type.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_42__StirlingRemainder

namespace Moves.Limits.StirlingConstant

open Moves.Limits Moves.Limits.Bracket Moves.Limits.LogAll CircleOp.E CircleOp.Cube Moves
open Moves.Limits.StirlingStep Moves.Limits.AreaLog Moves.Limits.GammaStepOfNumber Moves.Limits.ToInfinity
open Moves.Limits.GammaFractions Moves.Limits.GammaTForm Moves.Limits.StirlingRemainder Moves.Limits.PowerOfNumber
open Moves.Limits.ExpOfLog Moves.Limits.GammaOfNumber

/-! ## Order and log helpers -/

theorem sub_mono {X X' Y Y' : Bracket Rat} (hX : X ≤ X') (hY : Y' ≤ Y) : sub X Y ≤ sub X' Y' := fun n => by
  have a := hX n; have b := hY n; simp only [sub, add, neg]; grind

theorem sixteen_pow : ∀ n : Nat, (16 : Rat) ^ n = 2 ^ (4 * n)
  | 0 => by simp
  | n + 1 => by
    rw [Rat.pow_succ, sixteen_pow n, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by constructive_linarith, Rat.pow_succ, Rat.pow_succ,
      Rat.pow_succ, Rat.pow_succ]; grind

/-- Log of a whole power: log(x^m) = m·log x. -/
theorem log_pow (x : Rat) (hx : 0 < x) : ∀ m : Nat, log (x ^ m) (pow_pos_of_pos hx m) ≈ scale (m : Rat) (log x hx)
  | 0 => by
    rw [log_congr (y' := 1) (hy' := by decide) (by simp)]
    refine equal_trans (BracketConstructiveReals.BracketConstructiveReal.exact (log_one_equal_zero (α := Rat))) ?_
    apply equal_of_points; intro n
    exact ⟨0, 0, ofRat_holds 0 n, by
      have := holds_lo (log x hx) n
      have h := scale_holds (0 : Rat) this
      simpa using h, rfl⟩
  | m + 1 => by
    rw [log_congr (y' := x ^ m * x) (hy' := Rat.mul_pos (pow_pos_of_pos hx m) hx) (Rat.pow_succ x m)]
    refine equal_trans (yield_log_of_product_equal_sum_of_logs (pow_pos_of_pos hx m) hx) ?_
    refine equal_trans (add_congr (log_pow x hx m) (equal_refl _)) ?_
    have hm : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
    have e : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by push_cast; rfl
    rw [e]
    bracket_ring

/-! ## The Wallis ratio and the gaps -/

/-- **The Wallis ratio** w(n) = 16ⁿ·(n!)⁴ / (n·((2n)!)²). Wallis' product says it tends to π. -/
def wallisRatio (n : Nat) : Rat :=
  (16 : Rat) ^ n * ((fact n : Rat) ^ 4) * ((n : Rat)⁻¹ * (((fact (2 * n) : Rat) ^ 2)⁻¹))

theorem wallisRatio_pos (m : Nat) : 0 < wallisRatio (m + 1) := by
  unfold wallisRatio
  have h1 := pow_pos_of_pos (show (0 : Rat) < 16 by decide) (m + 1)
  have h2 := pow_pos_of_pos (fact_cast_pos (α := Rat) (m + 1)) 4
  have h3 : (0 : Rat) < ((m + 1 : Nat) : Rat)⁻¹ := Rat.inv_pos.mpr (nat_pos m)
  have h4 : (0 : Rat) < (((fact (2 * (m + 1)) : Rat) ^ 2)⁻¹) := Rat.inv_pos.mpr (pow_pos_of_pos (fact_cast_pos (α := Rat) _) 2)
  exact Rat.mul_pos (Rat.mul_pos h1 h2) (Rat.mul_pos h3 h4)

theorem two_wallisRatio_pos (m : Nat) : 0 < 2 * wallisRatio (m + 1) := Rat.mul_pos (by decide) (wallisRatio_pos m)

/-- **Log of twice the Wallis ratio is four gaps less two gaps**: log(2·w(n)) = 4·d(n) − 2·d(2n), n = m + 1. -/
theorem log_two_wallisRatio (m : Nat) :
    log (2 * wallisRatio (m + 1)) (two_wallisRatio_pos m) ≈ sub (scale 4 (gap m)) (scale 2 (gap (2 * m + 1))) := by
  -- the atoms: log 2, log n, log n!, log (2n)!
  have hn := nat_pos m
  have h2 : (0 : Rat) < 2 := by decide
  have hf := fact_cast_pos (α := Rat) (m + 1)
  have hF := fact_cast_pos (α := Rat) (2 * (m + 1))
  have h2n : (0 : Rat) < ((2 * m + 1 + 1 : Nat) : Rat) := nat_pos (2 * m + 1)
  -- 2 w(n) = 2^(4n+1) · (n!)^4 · n⁻¹ · ((2n)!²)⁻¹
  have h16 : (16 : Rat) = 2 ^ 4 := by decide
  have ew : 2 * wallisRatio (m + 1) =
      (2 : Rat) ^ (4 * (m + 1) + 1) * ((fact (m + 1) : Rat) ^ 4 *
        (((m + 1 : Nat) : Rat)⁻¹ * ((fact (2 * (m + 1)) : Rat) ^ 2)⁻¹)) := by
    unfold wallisRatio
    rw [sixteen_pow, show (2 : Rat) ^ (4 * (m + 1) + 1) = 2 ^ (4 * (m + 1)) * 2 from Rat.pow_succ _ _]; grind
  have p1 := pow_pos_of_pos h2 (4 * (m + 1) + 1)
  have p2 := pow_pos_of_pos hf 4
  have p3 : (0 : Rat) < ((m + 1 : Nat) : Rat)⁻¹ := Rat.inv_pos.mpr hn
  have p4 := pow_pos_of_pos hF 2
  have p4' : (0 : Rat) < (((fact (2 * (m + 1)) : Rat) ^ 2)⁻¹) := Rat.inv_pos.mpr p4
  rw [log_congr (hy' := Rat.mul_pos p1 (Rat.mul_pos p2 (Rat.mul_pos p3 p4'))) ew]
  have L := equal_trans (yield_log_of_product_equal_sum_of_logs p1 (Rat.mul_pos p2 (Rat.mul_pos p3 p4')))
    (add_congr (log_pow 2 h2 _) (equal_trans (yield_log_of_product_equal_sum_of_logs p2 (Rat.mul_pos p3 p4'))
      (add_congr (log_pow _ hf 4) (equal_trans (yield_log_of_product_equal_sum_of_logs p3 p4')
        (add_congr (BracketConstructiveReals.BracketConstructiveReal.exact (log_inv_equal_neg _ hn)) (equal_trans (BracketConstructiveReals.BracketConstructiveReal.exact (log_inv_equal_neg _ p4)) (neg_congr (log_pow _ hF 2))))))))
  refine equal_trans L ?_
  -- the gaps, with log 2n = log 2 + log n
  have e2n : ((2 * m + 1 + 1 : Nat) : Rat) = 2 * ((m + 1 : Nat) : Rat) := by push_cast; grind
  have l2n : log ((2 * m + 1 + 1 : Nat) : Rat) h2n ≈ add (log 2 h2) (log ((m + 1 : Nat) : Rat) hn) := by
    rw [log_congr (hy' := Rat.mul_pos h2 hn) e2n]; exact yield_log_of_product_equal_sum_of_logs h2 hn
  have g1 : gap m = add (sub (log (fact (m + 1) : Rat) hf) (scale (((m + 1 : Nat) : Rat) + 1 / 2)
      (log ((m + 1 : Nat) : Rat) hn))) (ofRat ((m + 1 : Nat) : Rat)) := rfl
  have g2 : gap (2 * m + 1) ≈ add (sub (log (fact (2 * (m + 1)) : Rat) hF) (scale (((2 * m + 1 + 1 : Nat) : Rat) + 1 / 2)
      (add (log 2 h2) (log ((m + 1 : Nat) : Rat) hn)))) (ofRat ((2 * m + 1 + 1 : Nat) : Rat)) := by
    unfold gap gapAt
    have c0 : (0 : Rat) ≤ ((2 * m + 1 + 1 : Nat) : Rat) + 1 / 2 := by grind
    rw [log_congr (y' := (fact (2 * (m + 1)) : Rat)) (hy' := hF) (by congr 2)]
    exact add_congr (sub_congr (equal_refl _) (scale_congr_of_nonneg c0 l2n)) (equal_refl _)
  have c4 : (0 : Rat) ≤ 4 := by decide
  have c2 : (0 : Rat) ≤ 2 := by decide
  refine equal_symm (equal_trans (sub_congr (equal_refl _) (scale_congr_of_nonneg c2 g2)) ?_)
  rw [g1]
  have ec : ((4 * (m + 1) + 1 : Nat) : Rat) = 4 * ((m + 1 : Nat) : Rat) + 1 := by push_cast; grind
  have ec2 : ((2 * m + 1 + 1 : Nat) : Rat) = 2 * ((m + 1 : Nat) : Rat) := e2n
  rw [ec, ec2]
  have e4 : ((4 : Nat) : Rat) = 4 := by decide
  have e2 : ((2 : Nat) : Rat) = 2 := by decide
  rw [e4, e2]
  bracket_ring

/-! ## Twice the Wallis ratio is within 1/(3n) of 2C -/

theorem ceilStair_eq (m : Nat) : ceilStair m = (12 * ((m + 1 : Nat) : Rat))⁻¹ := rfl

theorem log_two_wallisRatio_le (m : Nat) :
    log (2 * wallisRatio (m + 1)) (two_wallisRatio_pos m) ≤
      add (scale 2 stirlingConstant) (ofRat (4 * ceilStair m - 2 * floorStair (2 * m + 1))) := by
  refine le_trans (log_two_wallisRatio m).1 ?_
  have a := scale_le_scale_of_nonneg (show (0 : Rat) ≤ 4 by decide) (stirling_with_remainder m).2
  have b := scale_le_scale_of_nonneg (show (0 : Rat) ≤ 2 by decide) (stirling_with_remainder (2 * m + 1)).1
  refine le_trans (sub_mono a b) (equal_of_points ?_).1
  intro n
  exact ⟨_, _, by holds_chain, by holds_chain, by grind⟩

theorem le_log_two_wallisRatio (m : Nat) :
    add (scale 2 stirlingConstant) (ofRat (4 * floorStair m - 2 * ceilStair (2 * m + 1))) ≤
      log (2 * wallisRatio (m + 1)) (two_wallisRatio_pos m) := by
  refine le_trans ?_ (log_two_wallisRatio m).2
  have a := scale_le_scale_of_nonneg (show (0 : Rat) ≤ 4 by decide) (stirling_with_remainder m).1
  have b := scale_le_scale_of_nonneg (show (0 : Rat) ≤ 2 by decide) (stirling_with_remainder (2 * m + 1)).2
  refine le_trans (equal_of_points ?_).1 (sub_mono a b)
  intro n
  exact ⟨_, _, by holds_chain, by holds_chain, by grind⟩

/-! ## The Wallis ratio from the middle binomial share -/

/-- **cₙ = (2n)!/(4ⁿ·(n!)²)**, the middle binomial coefficient over 4ⁿ, built one step at a time:
    c₀ = 1, c_{n+1} = cₙ·(2n + 1)/(2n + 2). -/
def middleShare : Nat → Rat
  | 0 => 1
  | n + 1 => middleShare n * ((2 * (n : Rat) + 1) * (2 * (n : Rat) + 2)⁻¹)

theorem middleShare_pos : ∀ n, 0 < middleShare n
  | 0 => by decide
  | n + 1 => by
    have hn := Rat.natCast_nonneg (a := n)
    simp only [middleShare]
    exact Rat.mul_pos (middleShare_pos n)
      (Rat.mul_pos (by grind) (Rat.inv_pos.mpr (by grind)))

/-- (2n + 2)·c_{n+1} = (2n + 1)·cₙ. -/
theorem middleShare_succ_mul (n : Nat) :
    (2 * (n : Rat) + 2) * middleShare (n + 1) = (2 * (n : Rat) + 1) * middleShare n := by
  have hn := Rat.natCast_nonneg (a := n)
  have u : (2 * (n : Rat) + 2)⁻¹ * (2 * (n : Rat) + 2) = 1 := Rat.inv_mul_cancel _ (by grind)
  simp only [middleShare]
  generalize (2 * (n : Rat) + 2)⁻¹ = v at u ⊢
  have : (2 * (n : Rat) + 2) * (middleShare n * ((2 * (n : Rat) + 1) * v)) =
      (2 * (n : Rat) + 1) * middleShare n * (v * (2 * (n : Rat) + 2)) := by grind
  rw [this, u]; grind

/-- One fraction can't have two different partners giving 1. -/
theorem eq_of_mul_eq_one {x y z : Rat} (hy : x * y = 1) (hz : x * z = 1) : y = z :=
  calc y = y * (x * z) := by rw [hz]; grind
    _ = (x * y) * z := by grind
    _ = z := by rw [hy]; grind

/-- 16ⁿ = 4ⁿ·4ⁿ. -/
theorem sixteen_pow_eq (n : Nat) : (16 : Rat) ^ n = (4 : Rat) ^ n * (4 : Rat) ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; grind
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, ih]; grind

/-- cₙ·4ⁿ·(n!)² = (2n)!. -/
theorem middleShare_factorials : ∀ n : Nat,
    middleShare n * ((4 : Rat) ^ n * ((fact n : Rat) * (fact n : Rat))) = (fact (2 * n) : Rat)
  | 0 => by decide +kernel
  | n + 1 => by
    have hn := Rat.natCast_nonneg (a := n)
    have ih := middleShare_factorials n
    have u : (2 * (n : Rat) + 2)⁻¹ * (2 * (n : Rat) + 2) = 1 := Rat.inv_mul_cancel _ (by grind)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by constructive_linarith]
    simp only [middleShare, fact]
    push_cast
    rw [Rat.pow_succ, ← ih]
    generalize (2 * (n : Rat) + 2)⁻¹ = v at u ⊢
    generalize middleShare n = c
    generalize (4 : Rat) ^ n = Q
    generalize (fact n : Rat) = f
    have e : c * ((2 * (n : Rat) + 1) * v) * (Q * 4 * (((n : Rat) + 1) * f * (((n : Rat) + 1) * f))) =
        c * (Q * (f * f)) * (2 * (n : Rat) + 1) * (2 * (n : Rat) + 2) * (v * (2 * (n : Rat) + 2)) := by grind
    rw [e, u]; grind

/-- **The Wallis ratio from the middle share**: n·cₙ²·w(n) = 1 for n ≥ 1, so w(n) = 1/(n·cₙ²). -/
theorem wallisRatio_mul_middle (n : Nat) (hn : 0 < n) :
    ((n : Rat) * middleShare n * middleShare n) * wallisRatio n = 1 := by
  have F := middleShare_factorials n
  have hn' : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  have Fp := fact_cast_pos (α := Rat) (2 * n)
  have u : (n : Rat)⁻¹ * (n : Rat) = 1 := Rat.inv_mul_cancel _ (by grind)
  have w : (((fact (2 * n) : Rat) ^ 2)⁻¹) * ((fact (2 * n) : Rat) ^ 2) = 1 :=
    Rat.inv_mul_cancel _ (by have := GammaTForm.pow_pos_of_pos Fp 2; grind)
  have p2 : ((fact (2 * n) : Rat) ^ 2) = (fact (2 * n) : Rat) * (fact (2 * n) : Rat) := by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind
  have p4 : ((fact n : Rat) ^ 4) = (fact n : Rat) * (fact n : Rat) * ((fact n : Rat) * (fact n : Rat)) := by
    rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]; grind
  unfold wallisRatio
  rw [sixteen_pow_eq, p4, p2]
  rw [p2] at w
  generalize ((fact (2 * n) : Rat) * (fact (2 * n) : Rat))⁻¹ = W at w ⊢
  generalize (n : Rat)⁻¹ = v at u ⊢
  generalize (fact (2 * n) : Rat) = Fv at F w
  generalize middleShare n = c at F ⊢
  generalize (4 : Rat) ^ n = Q at F ⊢
  generalize (fact n : Rat) = f at F ⊢
  have e : (n : Rat) * c * c * (Q * Q * (f * f * (f * f)) * (v * W)) =
      (v * (n : Rat)) * (W * ((c * (Q * (f * f))) * (c * (Q * (f * f))))) := by grind
  rw [e, u, F, w]; grind

/-! ## From the squeeze on π to e^(2C) = 2π -/

theorem inv_succ_small (ε : Rat) (hε : 0 < ε) : ∃ k : Nat, ((k : Rat) + 1)⁻¹ ≤ ε := by
  obtain ⟨k, hk⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge ε⁻¹
  refine ⟨k, ?_⟩
  have hi : 0 < ε⁻¹ := Rat.inv_pos.mpr hε
  have := inv_le_inv_of_le hi (show ε⁻¹ ≤ (k : Rat) + 1 by grind)
  rw [Rat.inv_inv] at this; exact this

theorem nat_le_cast {k n : Nat} (h : k + 1 ≤ n) : (k : Rat) + 1 ≤ (n : Rat) := by
  have : ((k + 1 : Nat) : Rat) ≤ (n : Rat) := by exact_mod_cast h
  push_cast at this; exact this

/-- The small terms: 4/(12n) − 2/(24n + 1) ≤ 1/(3n) and 2/(24n) − 4/(12n + 1) ≤ 1/(12n), each at most
    1/(k + 1) once n ≥ k + 1. -/
theorem stairs_small (k m : Nat) (h : k + 1 ≤ m + 1) :
    4 * ceilStair m - 2 * floorStair (2 * m + 1) ≤ ((k : Rat) + 1)⁻¹ ∧
      2 * ceilStair (2 * m + 1) - 4 * floorStair m ≤ ((k : Rat) + 1)⁻¹ := by
  have hk : (0 : Rat) < (k : Rat) + 1 := by
    have : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
    grind
  have hn := nat_le_cast h
  have hn0 := nat_pos m
  have f1 := floorStair_nonneg (2 * m + 1)
  have f2 := floorStair_nonneg m
  have i1 := inv_le_inv_of_le hk hn
  have y0 : (0 : Rat) ≤ ((m + 1 : Nat) : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hn0)
  have c1 : ceilStair m = ((m + 1 : Nat) : Rat)⁻¹ * (1 / 12) := by
    unfold ceilStair; rw [Rat.inv_mul_rev]; grind
  have e1 : ((2 * m + 1 + 1 : Nat) : Rat) = 2 * ((m + 1 : Nat) : Rat) := by push_cast; grind
  have c2 : ceilStair (2 * m + 1) = ((m + 1 : Nat) : Rat)⁻¹ * (1 / 24) := by
    unfold ceilStair; rw [e1, show 12 * (2 * ((m + 1 : Nat) : Rat)) = 24 * ((m + 1 : Nat) : Rat) by grind,
      Rat.inv_mul_rev]; grind
  rw [c1, c2]
  generalize ((m + 1 : Nat) : Rat)⁻¹ = y at *
  constructor <;> grind

theorem le_of_ofRat_le_ofRat {p q : Rat} (h : ofRat p ≤ ofRat q) : p ≤ q := h 0

theorem scale_ofRat_equal (c q : Rat) : scale c (ofRat q) ≈ ofRat (c * q) := by
  apply equal_of_points; intro n
  exact ⟨c * q, c * q, by rw [show c * q = c * q from rfl]; exact scale_holds c (ofRat_holds q n), ofRat_holds _ n, rfl⟩

theorem scale_swap (c d : Rat) (X : Bracket Rat) : scale c (scale d X) ≈ scale d (scale c X) := by bracket_ring

/-- Any fraction a > 0 at most 2π has log a at most 2C (π is at most every Wallis ratio). -/
theorem log_le_of_le_two_pi (N : Nat → Nat) (hN : ∀ k, k + 1 ≤ N k) (hup : ∀ k, pi ≤ ofRat (wallisRatio (N k)))
    {a : Rat} (ha : 0 < a) (h : ofRat a ≤ scale 2 pi) : log a ha ≤ scale 2 stirlingConstant := by
  apply le_of_le_add_small
  intro ε hε
  obtain ⟨k, hk⟩ := inv_succ_small ε hε
  obtain ⟨m, hm⟩ : ∃ m, N k = m + 1 := ⟨N k - 1, by have := hN k; constructive_linarith⟩
  have hw := hup k
  rw [hm] at hw
  have c2 : (0 : Rat) ≤ 2 := by decide
  have aw : a ≤ 2 * wallisRatio (m + 1) :=
    le_of_ofRat_le_ofRat (le_trans h (le_trans (scale_le_scale_of_nonneg c2 hw) (scale_ofRat_equal 2 _).1))
  have L := log_mono ha aw
  have S := stairs_small k m (by rw [← hm]; exact hN k)
  refine le_trans L (le_trans (log_two_wallisRatio_le m) (add_le_add (le_refl _) (ofRat_le_ofRat ?_)))
  exact Rat.le_trans S.1 hk

/-- 2C is at most log b for any fraction b at least 2π (each Wallis ratio is at most (1 + 1/(k + 1))·π). -/
theorem le_log_of_two_pi_le (N : Nat → Nat) (hN : ∀ k, k + 1 ≤ N k)
    (hlo : ∀ k, ofRat (wallisRatio (N k)) ≤ scale (1 + ((k : Rat) + 1)⁻¹) pi)
    {b : Rat} (hb : 0 < b) (h : scale 2 pi ≤ ofRat b) : scale 2 stirlingConstant ≤ log b hb := by
  apply le_of_le_add_small
  intro ε hε
  obtain ⟨k, hk⟩ := inv_succ_small (ε / 2) (by grind)
  obtain ⟨m, hm⟩ : ∃ m, N k = m + 1 := ⟨N k - 1, by have := hN k; constructive_linarith⟩
  have hw := hlo k
  rw [hm] at hw
  have hk0 : (0 : Rat) < (k : Rat) + 1 := by
    have : (0 : Rat) ≤ (k : Rat) := by exact_mod_cast Nat.zero_le k
    grind
  have hd0 : (0 : Rat) < ((k : Rat) + 1)⁻¹ := Rat.inv_pos.mpr hk0
  generalize hδ : ((k : Rat) + 1)⁻¹ = δ at *
  have c2 : (0 : Rat) ≤ 2 := by decide
  have cd : (0 : Rat) ≤ 1 + δ := by grind
  have hpos : 0 < (1 + δ) * b := Rat.mul_pos (by grind) hb
  -- 2w ≤ (1 + δ)·b
  have wb : 2 * wallisRatio (m + 1) ≤ (1 + δ) * b := by
    refine le_of_ofRat_le_ofRat (le_trans (scale_ofRat_equal 2 _).2 (le_trans (scale_le_scale_of_nonneg c2 hw) ?_))
    refine le_trans (scale_swap 2 (1 + δ) pi).1 (le_trans (scale_le_scale_of_nonneg cd h) (scale_ofRat_equal _ _).1)
  have L1 := log_mono (two_wallisRatio_pos m) wb
  have L2 := (yield_log_of_product_equal_sum_of_logs (x := 1 + δ) (y := b) (by grind) hb).1
  have L3 := log_le_sub_one (1 + δ) (by grind)
  have S := stairs_small k m (by rw [← hm]; exact hN k)
  rw [hδ] at S
  have G := le_log_two_wallisRatio m
  -- 2C ≤ log(2w) + δ ≤ log b + 2δ
  have A : scale 2 stirlingConstant ≤ add (log (2 * wallisRatio (m + 1)) (two_wallisRatio_pos m)) (ofRat δ) := by
    intro n; have g := G n; simp only [add, ofRat] at g ⊢; grind
  have B := le_trans A (add_le_add (le_trans L1 (le_trans L2 (add_le_add L3 (le_refl _)))) (le_refl (ofRat δ)))
  refine le_trans B ?_
  intro n
  have := (log b hb).lo_le_hi n
  simp only [add, ofRat]
  grind

theorem two_pi_hi_pos (i : Nat) : 0 < (scale 2 pi).hi i := by
  have p := pi_four_places.1 i
  rw [Moves.Limits.GammaStep.scale_hi (by decide)]
  simp only [ofRat] at p
  grind

/-- **Stirling's constant from Wallis ratio bounds**: if, along whole numbers n = N k ≥ k + 1, every Wallis ratio
    w(n) = 16ⁿ·(n!)⁴/(n·((2n)!)²) is at least π and at most (1 + 1/(k + 1))·π, then e^(2C) = 2π, that is,
    C = log √(2π). Both routes of rung 4 (through Gamma and through Wallis' sine areas) end here. -/
theorem exp_of_twice_stirling_constant_equal_two_pi (N : Nat → Nat) (hN : ∀ k, k + 1 ≤ N k)
    (hup : ∀ k, pi ≤ ofRat (wallisRatio (N k)))
    (hlo : ∀ k, ofRat (wallisRatio (N k)) ≤ scale (1 + ((k : Rat) + 1)⁻¹) pi) :
    expOfNumber (scale 2 stirlingConstant) ≈ scale 2 pi := by
  have lower : ∀ i, ofRat ((scale 2 pi).lo i) ≤ expOfNumber (scale 2 stirlingConstant) := by
    intro i
    by_cases hp : 0 < (scale 2 pi).lo i
    · have hle : ofRat ((scale 2 pi).lo i) ≤ scale 2 pi := fun n => Bracket.lo_le_hi_any (scale 2 pi) i n
      have L := log_le_of_le_two_pi N hN hup hp hle
      exact le_trans (yield_exp_of_log_of_fraction_equal_same_fraction hp).2 (expOfNumber_mono L)
    · refine le_trans (fun _ => ?_) (expOfNumber_nonneg _)
      simp only [ofRat]; grind
  have upper : ∀ i, expOfNumber (scale 2 stirlingConstant) ≤ ofRat ((scale 2 pi).hi i) := by
    intro i
    have hp := two_pi_hi_pos i
    have hle : scale 2 pi ≤ ofRat ((scale 2 pi).hi i) := fun n => Bracket.lo_le_hi_any _ n i
    have L := le_log_of_two_pi_le N hN hlo hp hle
    exact le_trans (expOfNumber_mono L) (yield_exp_of_log_of_fraction_equal_same_fraction hp).1
  exact ⟨fun n => upper n n, fun n => lower n n⟩

end Moves.Limits.StirlingConstant
