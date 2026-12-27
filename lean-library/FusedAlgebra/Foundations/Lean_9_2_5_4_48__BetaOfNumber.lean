import FusedAlgebra.Foundations.Lean_9_2_5_4_47__GammaWithRate
import FusedAlgebra.Foundations.Lean_9_2_5_4_34__GammaStepOfNumber

/-!
# B(a, b) as a number (page 9.2.5.4.48)

Stage 6b of rung 6 (Beta moments) on the bound ladder toward Lee–Yang (docs/LEE-YANG-BOUNDS.md).

B(a, b) is the area under w^(a−1)·(1 + w)^(−(a+b)) from 0 out to infinity, for numbers a and b each at least some
fraction above 0. It is built the way Γ(s) is (page 9.2.5.4.33):

* **One shape.** The height is w^a (rising) times (1 + w)^(−(a+b))/w (falling), a `RisingFalling` shape on any
  [x, y] with 0 < x, so its area comes from boxes. The falling part is written as ((1 + w)⁻¹)^(a+b)/w, a power at
  or above 0 of a base that falls.
* **Near 0, halving shells.** On [2^(−(k+2)), 2^(−(k+1))] the falling part is at most 1/w, so the shell is
  bounded exactly as Γ's is: at most 32/σ_a² · (1/(k+1) − 1/(k+2)).
* **Far out, doubling shells.** On [u, 2u] with u = 2^(k+1), the corner of the box is
  (2u)^a · u⁻¹ · (u⁻¹)^(a+b) = 2^a · u⁻¹ · (u⁻¹)^b, and (u⁻¹)^b is a halving power, so the shell holds at most
  2^K · 16/σ_b² · (1/(k+1) − 1/(k+2)) for a whole number K ≥ a.
* **Telescope.** Both chains feed `ShellBounds.outward` (page 9.2.5.4.33), and `betaOfNumber` is the number the
  areas settle on.

Known math (Euler's Beta integral in its w-form, B(a, b) = ∫₀^∞ w^(a−1)(1 + w)^(−(a+b)) dw), reframed on
brackets of fractions in core Lean.
-/

namespace Moves.Limits.BetaOfNumber

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.ToInfinity
open Moves.Limits.NumberCurves Moves.Limits.BoxAreas Moves.Limits.GammaTForm
open Moves.Limits.GammaFractions Moves.Limits.GammaOfNumber Moves.Limits.PowerOfNumber Moves.Limits.AreaLog
open Moves.Limits.ExpOfLog Moves.Limits.GammaStepOfNumber Moves.Limits.LogAll CircleOp.E Moves

/-! ## The shape: rising w^a times falling ((1 + w)⁻¹)^c / w -/

section Shape
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem one_add_inv_pos {w : α} (hw : 0 < w) : 0 < (1 + w)⁻¹ :=
  yield_inverse_keeps_sign_above_zero .strict (by constructive_linarith)

end Generic

/-- The falling part of Beta's height: ((1 + w)⁻¹)^c / w, which is (1 + w)^(−c)/w. -/
def betaFalling (C : Bracket α) {w : α} (hw : 0 < w) : Bracket α :=
  mul (ofRat w⁻¹) (powOfNumber (1 + w)⁻¹ (one_add_inv_pos hw) C)

theorem betaFalling_nonneg (C : Bracket α) {w : α} (hw : 0 < w) : ofRat (0 : α) ≤ betaFalling C hw :=
  zero_le_mul (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hw)) (expOfNumber_nonneg _)

theorem betaFalling_falls (C : Bracket α) (hC : ofRat (0 : α) ≤ C) {x y : α} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    betaFalling C hy ≤ betaFalling C hx :=
  bracket_mul_le_mul_of_nonneg (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hy))
    (expOfNumber_nonneg _) (fun _ => OrderedFieldFacts.inv_le_inv_of_le hx hxy)
    (pow_rises C hC _ _ (OrderedFieldFacts.inv_le_inv_of_le (by constructive_linarith) (by constructive_linarith)))

/-- A power at or above 0 of a base at most 1 is at most 1. -/
theorem pow_le_one_of_le_one (C : Bracket α) (hC : ofRat (0 : α) ≤ C) {t : α} (ht : 0 < t) (h1 : t ≤ 1) :
    powOfNumber t ht C ≤ ofRat (1 : α) := by
  have m := pow_rises C hC ht (OrderedFieldFacts.zero_lt_one (α := α)) h1
  have e : powOfNumber 1 (by (first | decide | constructive_ring | constructive_linarith)) C ≈ ofRat (1 : α) :=
    equal_trans (expOfNumber_congr (equal_trans (mul_congr (equal_refl C) (BracketConstructiveReals.BracketConstructiveReal.exact log_one_equal_zero))
      (equal_trans (mul_comm _ _) (zero_mul_equal C)))) expOfNumber_zero_equal_one
  exact le_of_equal_le (equal_refl _) e m

/-- The falling part is at most 2/w (in fact 1/w). -/
theorem betaFalling_le (C : Bracket α) (hC : ofRat (0 : α) ≤ C) {w : α} (hw : 0 < w) :
    betaFalling C hw ≤ ofRat (w⁻¹ * 2) := by
  have i1 : (1 + w)⁻¹ ≤ (1:α)⁻¹ := OrderedFieldFacts.inv_le_inv_of_le (by (first | decide +kernel | constructive_ring | constructive_linarith)) (by constructive_linarith)
  have i2 : (1:α)⁻¹ = 1 := by (first | decide +kernel | constructive_ring | constructive_linarith)
  have p := pow_le_one_of_le_one C hC (one_add_inv_pos hw) (by constructive_linarith)
  exact le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
    (bracket_mul_le_mul_of_nonneg (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hw))
      (expOfNumber_nonneg _) (le_refl _) (le_trans p (fun _ => show (1:α) ≤ 2 by (first | decide | constructive_ring | constructive_linarith))))

/-- **Beta's height w^(a−1)·(1 + w)^(−c) on [x, y], 0 < x**, as rising w^a times falling ((1 + w)⁻¹)^c / w. -/
def betaShape (A C : Bracket α) (hA : ofRat (0 : α) ≤ A) (hC : ofRat (0 : α) ≤ C) {x y : α} (hx : 0 < x) (hxy : x ≤ y) :
    RisingFalling x y where
  le := hxy
  rising t ht := powOfNumber t (pos_of_ge hx ht.1) A
  falling _ ht := betaFalling C (pos_of_ge hx ht.1)
  rising_nonneg _ _ := expOfNumber_nonneg _
  falling_nonneg _ ht := betaFalling_nonneg C (pos_of_ge hx ht.1)
  rises _ _ _ _ hxy := pow_rises A hA _ _ hxy
  falls _ _ _ _ hxy := betaFalling_falls C hC _ _ hxy

/-- The area under Beta's height on [x, y], 0 < x. -/
def betaPiece (A C : Bracket α) (hA : ofRat (0 : α) ≤ A) (hC : ofRat (0 : α) ≤ C) {x y : α} (hx : 0 < x) (hxy : x ≤ y) : Bracket α :=
  (betaShape A C hA hC hx hxy).toBoxHeights.area

end Shape

/-! ## The far shells -/

section Far
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

theorem powOfNumber_base_eq {x y : α} (h : x = y) (hx : 0 < x) (hy : 0 < y) (S : Bracket α) :
    powOfNumber x hx S ≈ powOfNumber y hy S := by subst h; exact equal_refl _

/-- **The far corner**: u^a·(u⁻¹)^(a+b) = (u⁻¹)^b, read through log u = −log u⁻¹. -/
theorem pow_mul_inv_pow (A B : Bracket α) {u : α} (hu : 0 < u) (hu' : 0 < u⁻¹) :
    mul (powOfNumber u hu A) (powOfNumber u⁻¹ hu' (add A B)) ≈ powOfNumber u⁻¹ hu' B := by
  have eL : log u hu ≈ neg (log u⁻¹ hu') := by
    have h := BracketConstructiveReals.BracketConstructiveReal.exact (log_inv_equal_neg u⁻¹ hu')
    have e : (u⁻¹)⁻¹ = u := OrderedFieldFacts.inv_inv u
    exact equal_trans (log_congr_eq e.symm hu _) h
  refine equal_trans (equal_symm (expOfNumber_add_equal_mul _ _)) (expOfNumber_congr ?_)
  refine equal_trans (add_congr (mul_congr (equal_refl A) eL) (equal_refl _)) ?_
  bracket_ring

variable (A B : Bracket α) (hA : ofRat (0 : α) ≤ A) (hB : ofRat (0 : α) ≤ B) {σ : α} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ B)
  {K : Nat} (hK : A ≤ ofRat (K : α))

include hσ0 in
/-- 1/E ≤ 16/σ² · (1/(k+1) − 1/(k+2)) with E = ((k + 1)σ/2)²/2, from Γ's shell numerics. -/
theorem far_numeric (k : Nat) :
    (expTerm (((k:α) + 1) * (1/2) * σ) 2)⁻¹ ≤ 16 * (σ * σ)⁻¹ * (overNext k - overNext (k + 1)) := by
  have n := inner_numeric hσ0 (show (1:α) ≤ (k:α) + 1 by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith)
    (show (0:α) < 1 by (first | decide | constructive_ring | constructive_linarith))
  rw [expTerm_two]
  have e1 : overNext k = ((k:α) + 1)⁻¹ := rfl
  have e2 : overNext (k + 1) = ((k:α) + 1 + 1)⁻¹ := by
    simp only [overNext]; rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]
  rw [e1, e2]
  have e3 : ((1:α) * 2)⁻¹⁻¹ * 2 = 4 := by rw [OrderedFieldFacts.inv_inv]; constructive_ring
  have e4 : (1:α)⁻¹ - (1 * 2)⁻¹ = 1 / 2 := by
    have h2 : (2:α) * 2⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    rw [OrderedFieldFacts.inv_one, OrderedFieldFacts.one_mul, Field.div_eq_mul_inv]; constructive_linarith
  rw [e3, e4] at n
  generalize ((k:α) + 1) * (1 / 2) * σ * (((k:α) + 1) * (1 / 2) * σ) * (1 / 2) = D at n ⊢
  generalize (σ * σ)⁻¹ = A at n ⊢
  generalize ((k:α) + 1)⁻¹ - ((k:α) + 1 + 1)⁻¹ = B at n ⊢
  constructive_linarith

include hA hB hσ0 hσ hK in
/-- **One far shell** [2^(k+1), 2^(k+2)] holds at most 2^K · 16/σ_b² · (1/(k+1) − 1/(k+2)). -/
theorem far_shell_le (k : Nat) (hx : 0 < (2:α) ^ (k + 1)) (hxy : (2:α) ^ (k + 1) ≤ 2 ^ (k + 1 + 1)) :
    betaPiece A (add A B) hA (add_nonneg hA hB) hx hxy ≤
      ofRat ((2:α) ^ K * 16 * (σ * σ)⁻¹ * (overNext k - overNext (k + 1))) := by
  let u : α := (2:α) ^ (k + 1)
  have hu : 0 < u := hx
  have hu' : 0 < u⁻¹ := yield_inverse_keeps_sign_above_zero .strict hu
  have h2 : (0:α) < 2 := by (first | decide | constructive_ring | constructive_linarith)
  have h2u : 0 < 2 * u := by constructive_linarith
  let E : α := expTerm (((k:α) + 1) * (1/2) * σ) 2
  -- the corner of the box: rising at the right end, falling at the left end
  have corner : mul (powOfNumber ((2:α) ^ (k + 1 + 1)) (OrderedFieldFacts.lt_of_lt_of_le hx hxy) A)
      (betaFalling (add A B) hx) ≤ ofRat ((2:α) ^ K * u⁻¹ * E⁻¹) := by
    have b1 : powOfNumber ((2:α) ^ (k + 1 + 1)) (OrderedFieldFacts.lt_of_lt_of_le hx hxy) A ≈
        mul (powOfNumber 2 h2 A) (powOfNumber u hu A) :=
      equal_trans (powOfNumber_base_eq (show (2:α) ^ (k + 1 + 1) = 2 * u by rw [OrderedFieldFacts.pow_succ]; constructive_linarith) _ h2u A)
        (GammaWithRate.powOfNumber_mul_base A h2 hu h2u)
    have f1 : powOfNumber (1 + u)⁻¹ (one_add_inv_pos hu) (add A B) ≤ powOfNumber u⁻¹ hu' (add A B) :=
      pow_rises _ (add_nonneg hA hB) _ _ (OrderedFieldFacts.inv_le_inv_of_le hu (by constructive_linarith))
    have p2 : powOfNumber 2 h2 A ≤ ofRat ((2:α) ^ K) :=
      pow_le_whole_of_one_le A hK h2 (by (first | decide | constructive_ring | constructive_linarith))
    have pb : powOfNumber u⁻¹ hu' B ≤ ofRat E⁻¹ := by
      have := pow_inv_two_pow_le B hB hσ0 hσ (k + 1) (by constructive_linarith) hu'
      have e : (((k + 1 : Nat) : α)) = (k:α) + 1 := by rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]
      rw [e] at this; exact this
    -- regroup: 2^a · (u^a · (u⁻¹ · (u⁻¹)^(a+b)))
    have r : mul (mul (powOfNumber 2 h2 A) (powOfNumber u hu A))
        (mul (ofRat u⁻¹) (powOfNumber u⁻¹ hu' (add A B))) ≈
        mul (powOfNumber 2 h2 A) (mul (ofRat u⁻¹) (mul (powOfNumber u hu A) (powOfNumber u⁻¹ hu' (add A B)))) := by
      bracket_ring
    have s1 : mul (powOfNumber ((2:α) ^ (k + 1 + 1)) (OrderedFieldFacts.lt_of_lt_of_le hx hxy) A) (betaFalling (add A B) hx) ≤
        mul (mul (powOfNumber 2 h2 A) (powOfNumber u hu A)) (mul (ofRat u⁻¹) (powOfNumber u⁻¹ hu' (add A B))) :=
      le_of_equal_le (equal_refl _) (equal_refl _)
        (bracket_mul_le_mul_of_nonneg (expOfNumber_nonneg _) (betaFalling_nonneg _ hx) (le_of_equal_le (equal_refl _) b1 (le_refl _))
          (bracket_mul_le_mul_of_nonneg (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hu))
            (expOfNumber_nonneg _) (le_refl _) f1))
    have s2 : mul (powOfNumber 2 h2 A) (mul (ofRat u⁻¹) (mul (powOfNumber u hu A) (powOfNumber u⁻¹ hu' (add A B)))) ≤
        mul (ofRat ((2:α) ^ K)) (mul (ofRat u⁻¹) (ofRat E⁻¹)) :=
      bracket_mul_le_mul_of_nonneg (expOfNumber_nonneg _)
        (zero_le_mul (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hu))
          (zero_le_mul (expOfNumber_nonneg _) (expOfNumber_nonneg _))) p2
        (bracket_mul_le_mul_of_nonneg (fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hu))
          (zero_le_mul (expOfNumber_nonneg _) (expOfNumber_nonneg _)) (le_refl _)
          (le_of_equal_le (equal_symm (pow_mul_inv_pow A B hu hu')) (equal_refl _) pb))
    have s3 : mul (ofRat ((2:α) ^ K)) (mul (ofRat u⁻¹) (ofRat E⁻¹)) ≈ ofRat ((2:α) ^ K * u⁻¹ * E⁻¹) :=
      equal_trans (mul_congr (equal_refl _) (mul_ofRat_equal _ _))
        (equal_trans (mul_ofRat_equal _ _) (by rw [OrderedFieldFacts.mul_assoc]; exact equal_refl _))
    exact le_trans s1 (le_of_equal_le (equal_symm r) s3 s2)
  have area := area_le_one_box (betaShape A (add A B) hA (add_nonneg hA hB) hx hxy).toBoxHeights
    (h := (2:α) ^ K * u⁻¹ * E⁻¹) (fun t ht => le_trans
      ((betaShape A (add A B) hA (add_nonneg hA hB) hx hxy).height_at_most_corner t ht) corner)
  refine le_trans area (fun _ => ?_)
  show _ ≤ _
  simp only [ofRat]
  have nf := far_numeric hσ0 k
  have hP := OrderedFieldFacts.pow_pos (n := K) h2
  have eW : (2:α) ^ (k + 1 + 1) - u = u := by show (2:α) ^ (k + 1 + 1) - 2 ^ (k + 1) = 2 ^ (k + 1); rw [OrderedFieldFacts.pow_succ (2:α) (k + 1)]; constructive_linarith
  rw [eW]
  have eu : u⁻¹ * u = 1 := OrderedFieldFacts.inv_mul_cancel u (OrderedFieldFacts.ne_of_gt hu)
  have m : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hP)
    (show 0 ≤ 16 * (σ * σ)⁻¹ * (overNext k - overNext (k + 1)) - E⁻¹ by constructive_linarith)
  have e5 : (2:α) ^ K * u⁻¹ * E⁻¹ * u = (2:α) ^ K * E⁻¹ := by
    rw [show (2:α) ^ K * u⁻¹ * E⁻¹ * u = (2:α) ^ K * E⁻¹ * (u⁻¹ * u) by constructive_linarith, eu]; constructive_linarith
  rw [e5]
  constructive_linarith

end Far

/-! ## Near 0, and B(a, b) as a number -/

section Number
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false

variable (A B : Bracket α) {σa σb : α} (ha0 : 0 < σa) (ha : ofRat σa ≤ A) (hb0 : 0 < σb) (hb : ofRat σb ≤ B)
  {K : Nat} (hK : A ≤ ofRat (K : α))

include ha0 ha in
/-- **One near shell** [2^(−(k+2)), 2^(−(k+1))] holds at most 32/σ_a² · (1/(k+1) − 1/(k+2)), as Γ's does: the
    falling part is at most 2/w there too. -/
theorem near_shell_le (hC : ofRat (0 : α) ≤ add A B) (k : Nat) (hx : 0 < ((2:α) ^ (k + 1 + 1))⁻¹)
    (hxy : ((2:α) ^ (k + 1 + 1))⁻¹ ≤ ((2:α) ^ (k + 1))⁻¹) :
    betaPiece A (add A B) (zero_le_of_above ha0 ha) hC hx hxy ≤
      ofRat (nearConst σa * (overNext k - overNext (k + 1))) := by
  have sh : betaPiece A (add A B) (zero_le_of_above ha0 ha) hC hx hxy ≤
      ofRat (32 * (σa * σa)⁻¹ * (((k + 1 : Nat) : α)⁻¹ - (((k + 1 : Nat) : α) + 1)⁻¹)) :=
    le_trans (rising_falling_area_at_most_corner_box (betaShape A (add A B) (zero_le_of_above ha0 ha) hC hx hxy)
    (pow_inv_two_pow_le A (zero_le_of_above ha0 ha) ha0 ha (k + 1) (by constructive_linarith) _) (betaFalling_le _ hC hx)) (fun n => by
      show _ ≤ _
      have hw := two_pow_pos (𝕜 := α) (k + 1)
      simp only [ofRat]
      rw [expTerm_two, OrderedFieldFacts.pow_succ (2:α) (k + 1)]
      exact inner_numeric ha0 (show (1:α) ≤ ((k + 1 : Nat) : α) by
        rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]; have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith) hw)
  have e1 : ((k + 1 : Nat) : α)⁻¹ = overNext k := by simp only [overNext]; rw [Lean.Grind.Semiring.natCast_add, Lean.Grind.Semiring.natCast_one]
  have e2 : (((k + 1 : Nat) : α) + 1)⁻¹ = overNext (k + 1) := by simp only [overNext]
  rw [e1, e2] at sh
  simp only [nearConst]
  exact sh

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- Where the outer end sits after j steps: 2^(j+1). In any field (Dec 18, 2026, docs/CHOICE-FREE.md). -/
def doublingEnd {𝔽 : Type} [Field 𝔽] (j : Nat) : 𝔽 := (2 : 𝔽) ^ (j + 1)

theorem doublingEnd_succ (j : Nat) : (doublingEnd j : α) ≤ doublingEnd (j + 1) := by
  have : (0 : α) ≤ 2 ^ (j + 1) := yield_product_keeps_sign_above_zero_power .weak (by constructive_linarith)
  simp only [doublingEnd]; rw [OrderedFieldFacts.pow_succ (2 : α) (j + 1)]; constructive_linarith

/-- The far constant: 2^K · 16/σ_b². In any field. -/
def betaFarConst {𝔽 : Type} [Field 𝔽] (K : Nat) (σ : 𝔽) : 𝔽 := (2 : 𝔽) ^ K * 16 * (σ * σ)⁻¹

theorem betaFarConst_nonneg (K : Nat) {σ : α} (hσ0 : 0 < σ) : 0 ≤ betaFarConst K σ := by
  have hP : (0 : α) < 2 ^ K := yield_product_keeps_sign_above_zero_power .strict (by constructive_linarith)
  have := yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt (yield_product_keeps_sign_above_zero .strict hσ0 hσ0))
  have : (0 : α) ≤ _ := yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ (2 : α) ^ K * 16 by constructive_linarith) this
  simp only [betaFarConst]; constructive_linarith

end Generic

theorem doublingEnd_pos (j : Nat) : 0 < (doublingEnd j : α) := two_pow_pos (j + 1)

theorem innerEnd_le_doublingEnd (j : Nat) : innerEnd (𝕜 := α) j ≤ doublingEnd j :=
  OrderedFieldFacts.le_trans (innerEnd_le_one j) (one_le_two_pow (j + 1))

include ha0 ha hb0 hb hK in
/-- **Beta's shells**: halving shells near 0 and doubling shells far out, both telescoping. -/
def betaShells : ShellBounds α where
  piece _ _ hx hxy := betaPiece A (add A B) (zero_le_of_above ha0 ha)
    (add_nonneg (zero_le_of_above ha0 ha) (zero_le_of_above hb0 hb)) hx hxy
  piece_nonneg _ _ hx hxy := rising_falling_area_nonneg (betaShape A (add A B) _ _ hx hxy)
  piece_join _ _ _ := yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights _ _ _
    (fun _ _ _ => equal_refl _) (fun _ _ _ => equal_refl _)
  piece_zero _ hx := zero_width_area_le_zero (betaShape A (add A B) _ _ hx OrderedFieldFacts.le_refl)
  inner := innerEnd
  outer := doublingEnd
  inner_pos := innerEnd_pos
  inner_succ_le := innerEnd_succ_le
  inner_le_outer := innerEnd_le_doublingEnd
  outer_le_succ := doublingEnd_succ
  nearC := nearConst σa
  farC := betaFarConst K σb
  nearC_nonneg := nearConst_nonneg ha0
  farC_nonneg := betaFarConst_nonneg K hb0
  near_shell k := near_shell_le A B ha0 ha _ k _ _
  far_shell k := far_shell_le A B (zero_le_of_above ha0 ha) (zero_le_of_above hb0 hb) hb0 hb hK k _ _

/-- **B(a, b) for numbers a, b > 0**: the area under w^(a−1)·(1 + w)^(−(a+b)) from 0 out to infinity, for a at
    least a fraction σ_a > 0 and b at least a fraction σ_b > 0. -/
def betaOfNumber : Bracket α := (betaShells A B ha0 ha hb0 hb (le_wholeAbove A)).outward.toInfinity

end Number

end Moves.Limits.BetaOfNumber
