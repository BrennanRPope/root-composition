/-
# Stirling's constant from Wallis ratio bounds (page 9.2.5.4.43)

Rung 4 of the Lee–Yang bound ladder (docs/LEE-YANG-BOUNDS.md), shared part. Two routes to the constant are kept,
one through Gamma and one through Wallis' sine areas. Each route ends by squeezing π between Wallis ratios; this
page turns that squeeze into the constant.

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

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem sub_mono {X X' Y Y' : Bracket α} (hX : X ≤ X') (hY : Y' ≤ Y) : sub X Y ≤ sub X' Y' := fun n => by
  have a := hX n; have b := hY n; simp only [sub, add, neg]; constructive_linarith

theorem sixteen_pow : ∀ n : Nat, (16 : α) ^ n = 2 ^ (4 * n)
  | 0 => by rw [OrderedFieldFacts.pow_zero, show 4 * 0 = 0 from rfl, OrderedFieldFacts.pow_zero]
  | n + 1 => by
    rw [OrderedFieldFacts.pow_succ, sixteen_pow n, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by constructive_linarith,
      OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]
    constructive_ring

end Generic
section GenericNumber1
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false



/-- Log of a whole power: log(x^m) = m·log x. -/
theorem log_pow (x : α) (hx : 0 < x) : ∀ m : Nat, log (x ^ m) (OrderedFieldFacts.pow_pos hx) ≈ scale (m : α) (log x hx)
  | 0 => by
    rw [log_congr (y' := 1) (hy' := OrderedFieldFacts.zero_lt_one) (OrderedFieldFacts.pow_zero x)]
    refine equal_trans (BracketConstructiveReals.BracketConstructiveReal.exact (log_one_equal_zero (α := α))) ?_
    apply equal_of_points; intro n
    exact ⟨0, 0, ofRat_holds 0 n, by
      have := holds_lo (log x hx) n
      have h := scale_holds (0 : α) this
      simp only [Lean.Grind.Semiring.natCast_zero, OrderedFieldFacts.zero_mul] at h ⊢; exact h, rfl⟩
  | m + 1 => by
    rw [log_congr (y' := x ^ m * x) (hy' := OrderedFieldFacts.mul_pos (OrderedFieldFacts.pow_pos hx) hx) (OrderedFieldFacts.pow_succ x m)]
    refine equal_trans (yield_log_of_product_equal_sum_of_logs (OrderedFieldFacts.pow_pos hx) hx) ?_
    refine equal_trans (add_congr (log_pow x hx m) (equal_refl _)) ?_
    have hm : (0 : α) ≤ (m : α) := OrderedFieldFacts.natCast_nonneg
    have e : ((m + 1 : Nat) : α) = (m : α) + 1 := Lean.Grind.Semiring.natCast_succ m
    rw [e]
    bracket_ring

/-! ## The Wallis ratio and the gaps -/

end GenericNumber1
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **The central binomial ratio** w(n) = 16ⁿ·(n!)⁴ / (n·((2n)!)²), that is 16ⁿ/(n·C(2n, n)²); it tends to π.
    Also called the Wallis ratio, from Wallis' product (the old name was `wallisRatio`). -/
def centralBinomialRatio (n : Nat) : α :=
  (16 : α) ^ n * ((fact n : α) ^ 4) * ((n : α)⁻¹ * (((fact (2 * n) : α) ^ 2)⁻¹))

theorem centralBinomialRatio_pos (m : Nat) : (0 : α) < centralBinomialRatio (m + 1) := by
  unfold centralBinomialRatio
  have h1 : (0 : α) < 16 ^ (m + 1) := OrderedFieldFacts.pow_pos (by constructive_linarith)
  have h2 : (0 : α) < (fact (m + 1) : α) ^ 4 := OrderedFieldFacts.pow_pos (fact_cast_pos (α := α) (m + 1))
  have h3 : (0 : α) < ((m + 1 : Nat) : α)⁻¹ := OrderedFieldFacts.inv_pos.mpr (nat_pos m)
  have h4 : (0 : α) < (((fact (2 * (m + 1)) : α) ^ 2)⁻¹) :=
    OrderedFieldFacts.inv_pos.mpr (OrderedFieldFacts.pow_pos (fact_cast_pos (α := α) _))
  exact OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos h1 h2) (OrderedFieldFacts.mul_pos h3 h4)

theorem two_centralBinomialRatio_pos (m : Nat) : (0 : α) < 2 * centralBinomialRatio (m + 1) :=
  OrderedFieldFacts.mul_pos (by constructive_linarith) (centralBinomialRatio_pos m)

end Generic
section GenericNumber2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false



/-- **Log of twice the Wallis ratio is four gaps less two gaps**: log(2·w(n)) = 4·d(n) − 2·d(2n), n = m + 1. -/
theorem log_two_centralBinomialRatio (m : Nat) :
    log (2 * centralBinomialRatio (α := α) (m + 1)) (two_centralBinomialRatio_pos m) ≈ sub (scale 4 (gap m)) (scale 2 (gap (2 * m + 1))) := by
  -- the atoms: log 2, log n, log n!, log (2n)!
  have hn := nat_pos (α := α) m
  have h2 : (0 : α) < 2 := by constructive_linarith
  have hf := fact_cast_pos (α := α) (m + 1)
  have hF := fact_cast_pos (α := α) (2 * (m + 1))
  have h2n : (0 : α) < ((2 * m + 1 + 1 : Nat) : α) := nat_pos (2 * m + 1)
  -- 2 w(n) = 2^(4n+1) · (n!)^4 · n⁻¹ · ((2n)!²)⁻¹
  have h16 : (16 : α) = 2 ^ 4 := by constructive_ring
  have ew : 2 * centralBinomialRatio (m + 1) =
      (2 : α) ^ (4 * (m + 1) + 1) * ((fact (m + 1) : α) ^ 4 *
        (((m + 1 : Nat) : α)⁻¹ * ((fact (2 * (m + 1)) : α) ^ 2)⁻¹)) := by
    unfold centralBinomialRatio
    rw [sixteen_pow, show (2 : α) ^ (4 * (m + 1) + 1) = 2 ^ (4 * (m + 1)) * 2 from OrderedFieldFacts.pow_succ _ _]; constructive_linarith
  have p1 := OrderedFieldFacts.pow_pos (n := 4 * (m + 1) + 1) h2
  have p2 := OrderedFieldFacts.pow_pos (n := 4) hf
  have p3 : (0 : α) < ((m + 1 : Nat) : α)⁻¹ := OrderedFieldFacts.inv_pos.mpr hn
  have p4 := OrderedFieldFacts.pow_pos (n := 2) hF
  have p4' : (0 : α) < (((fact (2 * (m + 1)) : α) ^ 2)⁻¹) := OrderedFieldFacts.inv_pos.mpr p4
  rw [log_congr (hy' := OrderedFieldFacts.mul_pos p1 (OrderedFieldFacts.mul_pos p2 (OrderedFieldFacts.mul_pos p3 p4'))) ew]
  have L := equal_trans (yield_log_of_product_equal_sum_of_logs p1 (OrderedFieldFacts.mul_pos p2 (OrderedFieldFacts.mul_pos p3 p4')))
    (add_congr (log_pow 2 h2 _) (equal_trans (yield_log_of_product_equal_sum_of_logs p2 (OrderedFieldFacts.mul_pos p3 p4'))
      (add_congr (log_pow _ hf 4) (equal_trans (yield_log_of_product_equal_sum_of_logs p3 p4')
        (add_congr (BracketConstructiveReals.BracketConstructiveReal.exact (log_inv_equal_neg _ hn)) (equal_trans (BracketConstructiveReals.BracketConstructiveReal.exact (log_inv_equal_neg _ p4)) (neg_congr (log_pow _ hF 2))))))))
  refine equal_trans L ?_
  -- the gaps, with log 2n = log 2 + log n
  have e2n : ((2 * m + 1 + 1 : Nat) : α) = 2 * ((m + 1 : Nat) : α) := by
    simp only [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]
    rw [show ((2 : Nat) : α) = 2 from (Lean.Grind.Semiring.ofNat_eq_natCast 2).symm]; constructive_ring
  have l2n : log ((2 * m + 1 + 1 : Nat) : α) h2n ≈ add (log 2 h2) (log ((m + 1 : Nat) : α) hn) := by
    rw [log_congr (hy' := OrderedFieldFacts.mul_pos h2 hn) e2n]; exact yield_log_of_product_equal_sum_of_logs h2 hn
  have g1 : gap m = add (sub (log (fact (m + 1) : α) hf) (scale (((m + 1 : Nat) : α) + 1 / 2)
      (log ((m + 1 : Nat) : α) hn))) (ofRat ((m + 1 : Nat) : α)) := rfl
  have g2 : gap (2 * m + 1) ≈ add (sub (log (fact (2 * (m + 1)) : α) hF) (scale (((2 * m + 1 + 1 : Nat) : α) + 1 / 2)
      (add (log 2 h2) (log ((m + 1 : Nat) : α) hn)))) (ofRat ((2 * m + 1 + 1 : Nat) : α)) := by
    unfold gap gapAt
    have c0 : (0 : α) ≤ ((2 * m + 1 + 1 : Nat) : α) + 1 / 2 := by constructive_linarith
    rw [log_congr (y' := (fact (2 * (m + 1)) : α)) (hy' := hF) (by congr 2)]
    exact add_congr (sub_congr (equal_refl _) (scale_congr_of_nonneg c0 l2n)) (equal_refl _)
  have c4 : (0 : α) ≤ 4 := by constructive_linarith
  have c2 : (0 : α) ≤ 2 := by constructive_linarith
  refine equal_symm (equal_trans (sub_congr (equal_refl _) (scale_congr_of_nonneg c2 g2)) ?_)
  rw [g1]
  have ec : ((4 * (m + 1) + 1 : Nat) : α) = 4 * ((m + 1 : Nat) : α) + 1 := by
    simp only [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]
    rw [show ((4 : Nat) : α) = 4 from (Lean.Grind.Semiring.ofNat_eq_natCast 4).symm]
  have ec2 : ((2 * m + 1 + 1 : Nat) : α) = 2 * ((m + 1 : Nat) : α) := e2n
  rw [ec, ec2]
  have e4 : ((4 : Nat) : α) = 4 := (Lean.Grind.Semiring.ofNat_eq_natCast 4).symm
  have e2 : ((2 : Nat) : α) = 2 := (Lean.Grind.Semiring.ofNat_eq_natCast 2).symm
  rw [e4, e2]
  bracket_ring

/-! ## Twice the Wallis ratio is within 1/(3n) of 2C -/

theorem log_two_centralBinomialRatio_le (m : Nat) :
    log (2 * centralBinomialRatio (α := α) (m + 1)) (two_centralBinomialRatio_pos m) ≤
      add (scale 2 (logFactorialConstant (α := α))) (ofRat (4 * ceilStair m - 2 * floorStair (2 * m + 1))) := by
  refine le_trans (log_two_centralBinomialRatio (α := α) m).1 ?_
  have a := scale_le_scale_of_nonneg (show (0 : α) ≤ 4 by constructive_linarith) (stirling_with_remainder m).2
  have b := scale_le_scale_of_nonneg (show (0 : α) ≤ 2 by constructive_linarith) (stirling_with_remainder (2 * m + 1)).1
  refine le_trans (sub_mono a b) (equal_of_points ?_).1
  intro n
  exact ⟨_, _, by holds_chain, by holds_chain, by constructive_linarith⟩

theorem le_log_two_centralBinomialRatio (m : Nat) :
    add (scale 2 (logFactorialConstant (α := α))) (ofRat (4 * floorStair m - 2 * ceilStair (2 * m + 1))) ≤
      log (2 * centralBinomialRatio (α := α) (m + 1)) (two_centralBinomialRatio_pos m) := by
  refine le_trans ?_ (log_two_centralBinomialRatio (α := α) m).2
  have a := scale_le_scale_of_nonneg (show (0 : α) ≤ 4 by constructive_linarith) (stirling_with_remainder m).1
  have b := scale_le_scale_of_nonneg (show (0 : α) ≤ 2 by constructive_linarith) (stirling_with_remainder (2 * m + 1)).2
  refine le_trans (equal_of_points ?_).1 (sub_mono a b)
  intro n
  exact ⟨_, _, by holds_chain, by holds_chain, by constructive_linarith⟩

/-! ## The Wallis ratio from the middle binomial share -/

end GenericNumber2
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **cₙ = (2n)!/(4ⁿ·(n!)²)**, the middle binomial coefficient over 4ⁿ, built one step at a time:
    c₀ = 1, c_{n+1} = cₙ·(2n + 1)/(2n + 2). -/
def middleShare : Nat → α
  | 0 => 1
  | n + 1 => middleShare n * ((2 * (n : α) + 1) * (2 * (n : α) + 2)⁻¹)

theorem middleShare_pos : ∀ n, (0 : α) < middleShare n := fun n => by
  rw [running_product_eq_prodL (middleShare (α := α)) _ rfl (fun _ => rfl) n]
  refine Moves.prodL_property (fun a : α => 0 < a) OrderedFieldFacts.zero_lt_one (fun _ _ => OrderedFieldFacts.mul_pos) _ fun y hy => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
  have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k)
  exact OrderedFieldFacts.mul_pos (by constructive_linarith) (OrderedFieldFacts.inv_pos.mpr (by constructive_linarith))

/-- (2n + 2)·c_{n+1} = (2n + 1)·cₙ. -/
theorem middleShare_succ_mul (n : Nat) :
    (2 * (n : α) + 2) * middleShare (n + 1) = (2 * (n : α) + 1) * middleShare n := by
  have hn := OrderedFieldFacts.natCast_nonneg (α := α) (a := n)
  have u : (2 * (n : α) + 2)⁻¹ * (2 * (n : α) + 2) = 1 :=
    OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  simp only [middleShare]
  generalize (2 * (n : α) + 2)⁻¹ = v at u ⊢
  have : (2 * (n : α) + 2) * (middleShare n * ((2 * (n : α) + 1) * v)) =
      (2 * (n : α) + 1) * middleShare n * (v * (2 * (n : α) + 2)) := by constructive_ring
  rw [this, u]; constructive_ring

-- `eq_of_mul_eq_one`: the shared `OrderedFieldFacts.eq_of_mul_eq_one` (page 9.2.5) with the sides swapped, kept there
-- (one proof per fact, Dec 18, 2026): one fraction can't have two different partners giving 1.

/-- 16ⁿ = 4ⁿ·4ⁿ. -/
theorem sixteen_pow_eq (n : Nat) : (16 : α) ^ n = (4 : α) ^ n * (4 : α) ^ n := by
  induction n with
  | zero => simp only [OrderedFieldFacts.pow_zero]; constructive_ring
  | succ n ih => rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, ih]; constructive_ring

/-- cₙ·4ⁿ·(n!)² = (2n)!. -/
theorem middleShare_factorials : ∀ n : Nat,
    middleShare n * ((4 : α) ^ n * ((fact n : α) * (fact n : α))) = (fact (2 * n) : α)
  | 0 => by
    show (1 : α) * ((4 : α) ^ 0 * ((fact 0 : α) * (fact 0 : α))) = (fact (2 * 0) : α)
    rw [OrderedFieldFacts.pow_zero, show 2 * 0 = 0 from rfl, show fact 0 = 1 from rfl, Semiring.natCast_one]
    constructive_ring
  | n + 1 => by
    have hn := OrderedFieldFacts.natCast_nonneg (α := α) (a := n)
    have ih := middleShare_factorials n
    have u : (2 * (n : α) + 2)⁻¹ * (2 * (n : α) + 2) = 1 :=
      OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by constructive_linarith]
    simp only [middleShare, fact, OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    rw [OrderedFieldFacts.pow_succ, ← ih, show ((2 : Nat) : α) = 2 from (Semiring.ofNat_eq_natCast 2).symm]
    generalize (2 * (n : α) + 2)⁻¹ = v at u ⊢
    generalize (middleShare n : α) = c
    generalize (4 : α) ^ n = Q
    generalize (fact n : α) = f
    have e : c * ((2 * (n : α) + 1) * v) * (Q * 4 * (((n : α) + 1) * f * (((n : α) + 1) * f))) =
        c * (Q * (f * f)) * (2 * (n : α) + 1) * (2 * (n : α) + 2) * (v * (2 * (n : α) + 2)) := by constructive_ring
    rw [e, u]; constructive_ring

/-- **The Wallis ratio from the middle share**: n·cₙ²·w(n) = 1 for n ≥ 1, so w(n) = 1/(n·cₙ²). -/
theorem centralBinomialRatio_mul_middle (n : Nat) (hn : 0 < n) :
    ((n : α) * middleShare n * middleShare n) * centralBinomialRatio n = 1 := by
  have F := middleShare_factorials (α := α) n
  have hn' : (0 : α) < (n : α) := OrderedFieldFacts.natCast_pos.mpr hn
  have Fp := fact_cast_pos (α := α) (2 * n)
  have u : (n : α)⁻¹ * (n : α) = 1 := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt hn')
  have w : (((fact (2 * n) : α) ^ 2)⁻¹) * ((fact (2 * n) : α) ^ 2) = 1 :=
    OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.pow_pos Fp))
  have p2 : ((fact (2 * n) : α) ^ 2) = (fact (2 * n) : α) * (fact (2 * n) : α) := by constructive_ring
  have p4 : ((fact n : α) ^ 4) = (fact n : α) * (fact n : α) * ((fact n : α) * (fact n : α)) := by constructive_ring
  unfold centralBinomialRatio
  rw [sixteen_pow_eq, p4, p2]
  rw [p2] at w
  generalize ((fact (2 * n) : α) * (fact (2 * n) : α))⁻¹ = W at w ⊢
  generalize (n : α)⁻¹ = v at u ⊢
  generalize (fact (2 * n) : α) = Fv at F w
  generalize (middleShare n : α) = c at F ⊢
  generalize (4 : α) ^ n = Q at F ⊢
  generalize (fact n : α) = f at F ⊢
  have e : (n : α) * c * c * (Q * Q * (f * f * (f * f)) * (v * W)) =
      (v * (n : α)) * (W * ((c * (Q * (f * f))) * (c * (Q * (f * f))))) := by constructive_ring
  rw [e, u, F, w]; constructive_ring

end Generic

/-! ## From the squeeze on π to e^(2C) = 2π -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem inv_succ_small (ε : α) (hε : 0 < ε) : ∃ k : Nat, ((k : α) + 1)⁻¹ ≤ ε := by
  obtain ⟨k, hk⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge ε⁻¹
  refine ⟨k, ?_⟩
  have hi : 0 < ε⁻¹ := OrderedFieldFacts.inv_pos.mpr hε
  have := OrderedFieldFacts.inv_le_inv_of_le hi (show ε⁻¹ ≤ (k : α) + 1 by constructive_linarith)
  rw [OrderedFieldFacts.inv_inv] at this; exact this

end Generic

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem nat_le_cast {k n : Nat} (h : k + 1 ≤ n) : (k : α) + 1 ≤ (n : α) := by
  have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) h
  rwa [Semiring.natCast_succ] at this

/-- The small terms: 4/(12n) − 2/(24n + 1) ≤ 1/(3n) and 2/(24n) − 4/(12n + 1) ≤ 1/(12n), each at most
    1/(k + 1) once n ≥ k + 1. -/
theorem stairs_small (k m : Nat) (h : k + 1 ≤ m + 1) :
    4 * (ceilStair m : α) - 2 * floorStair (2 * m + 1) ≤ ((k : α) + 1)⁻¹ ∧
      2 * (ceilStair (2 * m + 1) : α) - 4 * floorStair m ≤ ((k : α) + 1)⁻¹ := by
  have hk : (0 : α) < (k : α) + 1 := by
    have : (0 : α) ≤ (k : α) := OrderedFieldFacts.natCast_nonneg
    constructive_linarith
  have hn := nat_le_cast (α := α) h
  have hn0 := nat_pos (α := α) m
  have f1 := floorStair_nonneg (α := α) (2 * m + 1)
  have f2 := floorStair_nonneg (α := α) m
  have i1 := OrderedFieldFacts.inv_le_inv_of_le hk hn
  have y0 : (0 : α) ≤ ((m + 1 : Nat) : α)⁻¹ := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos.mpr hn0)
  have h12 : (12 : α) * 12⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ofNat_ne_zero 11)
  have h24 : (24 : α) * 24⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ofNat_ne_zero 23)
  have c1 : 12 * (ceilStair m : α) = ((m + 1 : Nat) : α)⁻¹ := by
    unfold ceilStair; rw [OrderedFieldFacts.inv_mul_rev]
    exact Moves.ConstructiveRing.eq_of_sub_eq_mul_sub ((m + 1 : Nat) : α)⁻¹ h12 (by constructive_ring)
  have e1 : ((2 * m + 1 + 1 : Nat) : α) = 2 * ((m + 1 : Nat) : α) := by
    simp only [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    rw [show ((2 : Nat) : α) = 2 from (Semiring.ofNat_eq_natCast 2).symm]; constructive_ring
  have c2 : 24 * (ceilStair (2 * m + 1) : α) = ((m + 1 : Nat) : α)⁻¹ := by
    unfold ceilStair; rw [e1, show 12 * (2 * ((m + 1 : Nat) : α)) = 24 * ((m + 1 : Nat) : α) by constructive_ring,
      OrderedFieldFacts.inv_mul_rev]
    exact Moves.ConstructiveRing.eq_of_sub_eq_mul_sub ((m + 1 : Nat) : α)⁻¹ h24 (by constructive_ring)
  generalize ((m + 1 : Nat) : α)⁻¹ = y at *
  clear h12 h24 e1 h hk hn hn0
  set_option maxRecDepth 4000 in constructor <;> constructive_linarith

theorem le_of_ofRat_le_ofRat {p q : α} (h : ofRat p ≤ ofRat q) : p ≤ q := h 0

theorem scale_ofRat_equal (c q : α) : scale c (ofRat q) ≈ ofRat (c * q) := by
  apply equal_of_points; intro n
  exact ⟨c * q, c * q, scale_holds c (ofRat_holds q n), ofRat_holds _ n, rfl⟩

theorem scale_swap (c d : α) (X : Bracket α) : scale c (scale d X) ≈ scale d (scale c X) := by bracket_ring

end Generic
section GenericNumber3
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- Any fraction a > 0 at most 2π has log a at most 2C (π is at most every Wallis ratio). -/
theorem log_le_of_le_two_pi (N : Nat → Nat) (hN : ∀ k, k + 1 ≤ N k) (hup : ∀ k, (pi (α := α)) ≤ ofRat (centralBinomialRatio (N k)))
    {a : α} (ha : 0 < a) (h : ofRat a ≤ scale 2 (pi (α := α))) : log a ha ≤ scale 2 logFactorialConstant := by
  apply le_of_le_add_small
  intro ε hε
  obtain ⟨k, hk⟩ := inv_succ_small ε hε
  obtain ⟨m, hm⟩ : ∃ m, N k = m + 1 := ⟨N k - 1, by have := hN k; constructive_linarith⟩
  have hw := hup k
  rw [hm] at hw
  have c2 : (0 : α) ≤ 2 := by constructive_linarith
  have aw : a ≤ 2 * centralBinomialRatio (m + 1) :=
    le_of_ofRat_le_ofRat (le_trans h (le_trans (scale_le_scale_of_nonneg c2 hw) (scale_ofRat_equal 2 _).1))
  have L := log_mono ha aw
  have S := stairs_small (α := α) k m (by rw [← hm]; exact hN k)
  refine le_trans L (le_trans (log_two_centralBinomialRatio_le m) (add_le_add (le_refl _) (ofRat_le_ofRat ?_)))
  exact OrderedFieldFacts.le_trans S.1 hk

/-- 2C is at most log b for any fraction b at least 2π (each Wallis ratio is at most (1 + 1/(k + 1))·π). -/
theorem le_log_of_two_pi_le (N : Nat → Nat) (hN : ∀ k, k + 1 ≤ N k)
    (hlo : ∀ k, ofRat (centralBinomialRatio (N k)) ≤ scale (1 + ((k : α) + 1)⁻¹) (pi (α := α)))
    {b : α} (hb : 0 < b) (h : scale 2 (pi (α := α)) ≤ ofRat b) : scale 2 logFactorialConstant ≤ log b hb := by
  apply le_of_le_add_small
  intro ε hε
  obtain ⟨k, hk⟩ := inv_succ_small (ε / 2) (by constructive_linarith)
  obtain ⟨m, hm⟩ : ∃ m, N k = m + 1 := ⟨N k - 1, by have := hN k; constructive_linarith⟩
  have hw := hlo k
  rw [hm] at hw
  have hk0 : (0 : α) < (k : α) + 1 := by
    have : (0 : α) ≤ (k : α) := OrderedFieldFacts.natCast_nonneg
    constructive_linarith
  have hd0 : (0 : α) < ((k : α) + 1)⁻¹ := OrderedFieldFacts.inv_pos.mpr hk0
  generalize hδ : ((k : α) + 1)⁻¹ = δ at *
  have c2 : (0 : α) ≤ 2 := by constructive_linarith
  have cd : (0 : α) ≤ 1 + δ := by constructive_linarith
  have hpos : 0 < (1 + δ) * b := OrderedFieldFacts.mul_pos (by constructive_linarith) hb
  -- 2w ≤ (1 + δ)·b
  have wb : 2 * centralBinomialRatio (m + 1) ≤ (1 + δ) * b := by
    refine le_of_ofRat_le_ofRat (le_trans (scale_ofRat_equal 2 _).2 (le_trans (scale_le_scale_of_nonneg c2 hw) ?_))
    refine le_trans (scale_swap 2 (1 + δ) (pi (α := α))).1 (le_trans (scale_le_scale_of_nonneg cd h) (scale_ofRat_equal _ _).1)
  have L1 := log_mono (two_centralBinomialRatio_pos m) wb
  have L2 := (yield_log_of_product_equal_sum_of_logs (x := 1 + δ) (y := b) (by constructive_linarith) hb).1
  have L3 := log_le_sub_one (1 + δ) (by constructive_linarith)
  have S := stairs_small (α := α) k m (by rw [← hm]; exact hN k)
  rw [hδ] at S
  have G := le_log_two_centralBinomialRatio (α := α) m
  -- 2C ≤ log(2w) + δ ≤ log b + 2δ
  have A : scale 2 logFactorialConstant ≤ add (log (2 * centralBinomialRatio (α := α) (m + 1)) (two_centralBinomialRatio_pos m)) (ofRat δ) := by
    intro n; have g := G n; simp only [add, ofRat] at g ⊢; constructive_linarith
  have B := le_trans A (add_le_add (le_trans L1 (le_trans L2 (add_le_add L3 (le_refl _)))) (le_refl (ofRat δ)))
  refine le_trans B ?_
  intro n
  have := (log b hb).lo_le_hi n
  simp only [add, ofRat]
  constructive_linarith

theorem two_pi_hi_pos (i : Nat) : 0 < (scale 2 (pi (α := α))).hi i := by
  have p := (pi_four_places (α := α)).1 i
  rw [Moves.Limits.GammaStep.scale_hi (by constructive_linarith)]
  simp only [ofRat] at p
  have h0 : (0 : α) < 31415 / 10000 := by
    rw [OrderedFieldFacts.div_def]
    exact OrderedFieldFacts.mul_pos (OrderedFieldFacts.ofNat_pos _) (OrderedFieldFacts.inv_pos.mpr (OrderedFieldFacts.ofNat_pos _))
  exact OrderedFieldFacts.mul_pos (by constructive_linarith) (OrderedFieldFacts.lt_of_lt_of_le h0 p)

attribute [local instance] OrderedFieldFacts.decLtOfDecLE in
/-- **Stirling's constant from Wallis ratio bounds**: if, along whole numbers n = N k ≥ k + 1, every Wallis ratio
    w(n) = 16ⁿ·(n!)⁴/(n·((2n)!)²) is at least π and at most (1 + 1/(k + 1))·π, then e^(2C) = 2π, that is,
    C = log √(2π). Both routes of rung 4 (through Gamma and through Wallis' sine areas) end here. -/
theorem exp_of_twice_stirling_constant_equal_two_pi (N : Nat → Nat) (hN : ∀ k, k + 1 ≤ N k)
    (hup : ∀ k, (pi (α := α)) ≤ ofRat (centralBinomialRatio (N k)))
    (hlo : ∀ k, ofRat (centralBinomialRatio (N k)) ≤ scale (1 + ((k : α) + 1)⁻¹) (pi (α := α))) :
    expOfNumber (scale 2 logFactorialConstant) ≈ scale 2 (pi (α := α)) := by
  have lower : ∀ i, ofRat ((scale 2 (pi (α := α))).lo i) ≤ expOfNumber (scale 2 logFactorialConstant) := by
    intro i
    by_cases hp : 0 < (scale 2 (pi (α := α))).lo i
    · have hle : ofRat ((scale 2 (pi (α := α))).lo i) ≤ scale 2 (pi (α := α)) := fun n => Bracket.lo_le_hi_any (scale 2 (pi (α := α))) i n
      have L := log_le_of_le_two_pi N hN hup hp hle
      exact le_trans (yield_exp_of_log_of_fraction_equal_same_fraction hp).2 (expOfNumber_mono L)
    · refine le_trans (fun _ => ?_) (expOfNumber_nonneg _)
      simp only [ofRat]; constructive_linarith
  have upper : ∀ i, expOfNumber (scale 2 logFactorialConstant) ≤ ofRat ((scale 2 (pi (α := α))).hi i) := by
    intro i
    have hp := two_pi_hi_pos (α := α) i
    have hle : scale 2 (pi (α := α)) ≤ ofRat ((scale 2 (pi (α := α))).hi i) := fun n => Bracket.lo_le_hi_any _ n i
    have L := le_log_of_two_pi_le N hN hlo hp hle
    exact le_trans (expOfNumber_mono L) (yield_exp_of_log_of_fraction_equal_same_fraction hp).1
  exact ⟨fun n => upper n n, fun n => lower n n⟩

end GenericNumber3
end Moves.Limits.StirlingConstant
