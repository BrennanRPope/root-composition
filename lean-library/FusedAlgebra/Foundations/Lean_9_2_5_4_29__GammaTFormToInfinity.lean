import FusedAlgebra.Foundations.Lean_9_2_5_4_28__GammaTForm

/-!
# Γ's t-form out to infinity, with the blow-up near t = 0 (page 9.2.5.4.29)

Brennan, Dec 14, 2026: "Yes, build those" (negative powers, then Γ written as an integral over t). Page 9.2.5.4.28
gives Γ's t-height t^(s−1)·e^(−t), s = (n + 1)/q, an area on [α^q, β^q] for α > 0, equal to q times the area of
u^n·e^(−u^q) on [α, β]. Here both ends go: the inner end α = 1/(1 + j) toward 0 and the outer end 1 + j toward
infinity, and the areas settle on Γ((n + 1)/q) as page 9.2.5.4.21 built it
(`yield_gamma_at_fraction_equal_t_form_area_to_infinity`). At q = 1 this is ∫₀^∞ tⁿ e^(−t) dt = n!.

The blow-up near t = 0 is its own step (`yield_gamma_height_area_near_zero_at_most_width`): for 0 < s < 1 the
t-height t^(s−1) has no top near 0, but on the u-ruler the same piece is the area of u^n·e^(−u^q) on [0, α], whose
height stays between 0 and 1, so that piece is at most α (q·α on the t-ruler). Nothing is cut into cases.

Open: the ends here are q-th powers of fractions ((1 + j)^(−q) and (1 + j)^q); any other end, and t^s for s not a
fraction (as e^(s·log t)), are not built yet.

Known math: Γ(s) = ∫₀^∞ t^(s−1) e^(−t) dt, an improper integral at both ends for 0 < s < 1. Mathlib:
`Real.Gamma_eq_integral`, `Real.GammaIntegral`. Ours: on brackets of fractions in core Lean, no `sorry`.
-/

namespace Moves.Limits.GammaTFormToInfinity

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.NumberCurves
open Moves.Limits.NumberCurveRules Moves.Limits.BoxAreas Moves.Limits.CurveBoxes Moves.Limits.NegativePowers
open Moves.Limits.FractionPowers Moves.Limits.GammaFractions Moves.Limits.ToInfinity Moves.Limits.GammaTForm
open Moves.Limits.Gamma CircleOp.E Moves

set_option linter.unusedSectionVars false

/-! ## Areas out to infinity sit within their tail of the whole -/

-- The move `yield_area_to_end_within_tail_bound_of_area_to_infinity` now lives in `Moves.Limits.ToInfinity`, where its
-- proof was already kept as the helper `area_near_toInfinity`; the two were the same statement (one proof per fact,
-- Dec 17, 2026).

/-! ## Areas between height bounds times width -/

/-- **The one-box setting of yield number curve area between lower and upper box sums** (page 9.2.5.4.27;
    Brennan's move review, Dec 14, 2026: "Merge them"): one box, the floor height m and the ceiling height M.
    Was: yield number curve area between height bounds times width.

    Layman's: if a curve stays between heights m and M on [a, b], its area is between m·(b − a) and M·(b − a).
    Use it to bound a piece of area you only need to keep small.

    Formal: for a number curve c on [a, b] with ⌜m⌝ ≤ value c t ≤ ⌜M⌝ at every t, ⌜m·(b − a)⌝ ≤ area c ≤
    ⌜M·(b − a)⌝. Known: the mean value inequality for integrals. Mathlib: `intervalIntegral.integral_mono_on`,
    `MeasureTheory.norm_setIntegral_le_of_norm_le_const`. -/
theorem yield_number_curve_area_between_lower_and_upper_box_sums_with_one_box {a b : Rat} (c : NumberCurve a b) (hab : a ≤ b)
    {m M : Rat} (hm : ∀ t ht, ofRat m ≤ c.value t ht) (hM : ∀ t ht, c.value t ht ≤ ofRat M) :
    ofRat (m * (b - a)) ≤ c.area hab ∧ c.area hab ≤ ofRat (M * (b - a)) := by
  have h := yield_number_curve_area_between_lower_and_upper_box_sums c hab (L := [(b, a, b, m)]) (U := [(b, a, b, M)])
    ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl, hab, OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl,
      fun t ht _ _ => hm t ht, trivial⟩ rfl
    ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl, hab, OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl,
      fun t ht _ _ => hM t ht, trivial⟩ rfl
  simp only [pieceSum, OrderedFieldFacts.add_zero] at h
  exact h

/-! ## The blow-up near t = 0 -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast

theorem one_pow_rat : ∀ n : Nat, (1 : α) ^ n = 1
  | 0 => OrderedFieldFacts.pow_zero 1
  | n + 1 => by rw [OrderedFieldFacts.pow_succ, one_pow_rat n, OrderedFieldFacts.mul_one]

end Generic

theorem gamma_height_between_zero_and_one (n Q : Nat) {X u : Rat} (hX : 0 ≤ X) (hu : 0 ≤ u ∧ u ≤ X) (h1 : u ≤ 1) :
    ofRat (0 : Rat) ≤ (fracCurve n Q X hX).value u hu ∧ (fracCurve n Q X hX).value u hu ≤ ofRat (1 : Rat) := by
  have hv := fracCurve_value n Q X hX u hu
  have pn := pow_between hu.1 h1 n
  have pq := (pow_between hu.1 hu.2 (Q + 1)).1
  rw [one_pow_rat] at pn
  constructor
  · refine le_of_equal_le (equal_refl _) (equal_symm hv) ?_
    exact le_trans (zero_le_scale_zero pn.1) (scale_le_scale_of_nonneg pn.1 (exp_neg_between_zero_and_two_over _ pq).1)
  · refine le_of_equal_le (equal_symm hv) (equal_refl _) ?_
    have e1 : exp (-(u ^ (Q + 1))) ≤ ofRat (1 : Rat) := by
      have := exp_neg_antitone OrderedFieldFacts.le_refl pq
      rw [show -(0 : Rat) = 0 by constructive_ring] at this
      exact le_trans this exp_zero_equal_one.1
    refine le_trans (scale_le_ofRat pn.1 e1) ?_
    intro k; show u ^ n * 1 ≤ 1; rw [OrderedFieldFacts.mul_one]; exact pn.2

/-- **The blow-up near t = 0, bounded.** The piece of Γ's area next to 0: on the u-ruler it is the area of
    u^n·e^(−u^q) on [0, α], whose height stays between 0 and 1 when α ≤ 1, so it is between 0 and α. On the
    t-ruler that is the area of t^(s−1)·e^(−t) on [0, α^q], at most q·α, though t^(s−1) has no top there. -/
theorem yield_gamma_height_area_near_zero_at_most_width (n Q : Nat) {X α : Rat} (hX : 0 ≤ X) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) (hαX : α ≤ X) :
    ofRat (0 : Rat) ≤ ((fracCurve n Q X hX).restrict 0 α OrderedFieldFacts.le_refl hαX).area h0 ∧
      ((fracCurve n Q X hX).restrict 0 α OrderedFieldFacts.le_refl hαX).area h0 ≤ ofRat α := by
  have h := yield_number_curve_area_between_lower_and_upper_box_sums_with_one_box
    ((fracCurve n Q X hX).restrict 0 α OrderedFieldFacts.le_refl hαX) h0 (m := 0) (M := 1)
    (fun t ht => (gamma_height_between_zero_and_one n Q hX ⟨ht.1, OrderedFieldFacts.le_trans ht.2 hαX⟩
      (OrderedFieldFacts.le_trans ht.2 h1)).1)
    (fun t ht => (gamma_height_between_zero_and_one n Q hX ⟨ht.1, OrderedFieldFacts.le_trans ht.2 hαX⟩
      (OrderedFieldFacts.le_trans ht.2 h1)).2)
  exact ⟨le_trans (fun _ => (by constructive_linarith : (0 : Rat) ≤ 0 * (α - 0))) h.1,
    le_trans h.2 (fun _ => (by constructive_linarith : (1 : Rat) * (α - 0) ≤ α))⟩

/-! ## Inner ends 1/(1 + j), outer ends 1 + j -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast

def innerEnd (j : Nat) : α := (1 + (j : α))⁻¹

theorem natEnd_pos (j : Nat) : 0 < 1 + (j : α) := by
  have := OrderedFieldFacts.natCast_nonneg (α := α) (a := j); have := OrderedFieldFacts.zero_lt_one (α := α)
  constructive_linarith

theorem innerEnd_pos (j : Nat) : 0 < (innerEnd j : α) := OrderedFieldFacts.inv_pos_of_pos (natEnd_pos j)

theorem innerEnd_le_one (j : Nat) : (innerEnd j : α) ≤ 1 := by
  have h := OrderedFieldFacts.one_div_le_one_div (OrderedFieldFacts.zero_lt_one (α := α))
    (show (1 : α) ≤ 1 + (j : α) by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := j); constructive_linarith)
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul, OrderedFieldFacts.one_mul,
    OrderedFieldFacts.inv_one] at h
  exact h

theorem innerEnd_le (j : Nat) : (innerEnd j : α) ≤ 1 + (j : α) := by
  have := innerEnd_le_one (α := α) j; have := OrderedFieldFacts.natCast_nonneg (α := α) (a := j); constructive_linarith

end Generic

/-- Γ's t-form area on [(1 + j)^(−q), (1 + j)^q]. -/
def tOutArea (n Q j : Nat) : Bracket Rat := tArea n Q (innerEnd_pos (α := Rat) j) (innerEnd_le j)

/-- The bound that both ends leave out: q·(1 + 2·D)/(1 + j). -/
def tFormBound (n Q : Nat) : Rat := ((Q : Rat) + 1) * (1 + 2 * gammaConst n)

theorem tFormBound_nonneg (n Q : Nat) : 0 ≤ tFormBound n Q := by
  have := gammaConst_nonneg (α := Rat) n; have : (0 : Rat) ≤ (Q : Rat) := OrderedFieldFacts.natCast_nonneg
  unfold tFormBound; exact OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem scale_le_add_ofRat {c d : α} {x y : Bracket α} (hc : 0 ≤ c) (h : x ≤ add y (ofRat d)) :
    scale c x ≤ add (scale c y) (ofRat (c * d)) := by
  intro k
  have hk := h k
  simp only [scale, hc, ↓reduceDIte, scaleOfNonneg, add, ofRat] at hk ⊢
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hk hc
  constructive_linarith

end Generic

theorem tOutArea_near_gamma (n Q j : Nat) :
    tOutArea n Q j ≤ add (gammaAtFraction n Q) (ofRat (overOnePlus (tFormBound n Q) j)) ∧
      gammaAtFraction n Q ≤ add (tOutArea n Q j) (ofRat (overOnePlus (tFormBound n Q) j)) := by
  have hq : (0 : Rat) ≤ (Q : Rat) + 1 := by
    have : (0 : Rat) ≤ (Q : Rat) := OrderedFieldFacts.natCast_nonneg; constructive_linarith
  have ha0 := OrderedFieldFacts.le_of_lt (innerEnd_pos (α := Rat) j)
  have e : overOnePlus (tFormBound n Q) j =
      ((Q : Rat) + 1) * (innerEnd j + 2 * overOnePlus (gammaConst n) j) := by
    unfold overOnePlus tFormBound innerEnd; constructive_ring
  rw [e]
  unfold tOutArea gammaAtFraction
  have hτ := overOnePlus_nonneg (gammaConst_nonneg (α := Rat) n) j
  have hX := natEnd_nonneg (α := Rat) j
  -- the split at the inner end
  have sp := yield_equal_area_and_sum_of_areas_split_at_point
    (fracCurve n Q (1 + (j : Rat)) hX) ha0 (innerEnd_le j)
  have near := yield_gamma_height_area_near_zero_at_most_width n Q hX ha0 (innerEnd_le_one j) (innerEnd_le j)
  have sub := yield_equal_area_by_substitution_of_gamma_height n Q (innerEnd_pos j) (innerEnd_le j)
  have tl := Moves.Limits.ToInfinity.yield_area_to_end_within_tail_bound_of_area_to_infinity (fracOutward (α := Rat) n Q) j
  generalize ((fracCurve n Q (1 + (j : Rat)) hX).restrict 0 (innerEnd j) OrderedFieldFacts.le_refl (innerEnd_le j)).area ha0 = A0
    at sp near
  generalize hA1 : (uCurve n Q (innerEnd_pos j) (innerEnd_le j)).area (innerEnd_le j) = A1 at sub
  have sp' : fracArea n Q j ≈ add A0 A1 := by rw [← hA1]; exact sp
  generalize (fracOutward (α := Rat) n Q).toInfinity = T at tl
  simp only [fracOutward] at tl
  generalize fracArea (α := Rat) n Q j = F at sp' tl
  generalize overOnePlus (gammaConst (α := Rat) n) j = τ at tl
  -- A1 ≤ F ≤ A1 + α
  have a1 : A1 ≤ F := le_of_equal_le (equal_refl _) (equal_trans (add_comm _ _) (equal_symm sp')) (le_add_of_zero_le near.1)
  have a2 : F ≤ add A1 (ofRat (innerEnd j)) :=
    le_trans (le_of_equal_le (equal_refl _) (add_comm _ _) sp'.1) (add_le_add (le_refl _) near.2)
  have ha : ofRat (2 * τ) ≤ ofRat (innerEnd j + 2 * τ) := fun _ => by
    show 2 * τ ≤ innerEnd j + 2 * τ
    have := innerEnd_pos (α := Rat) j; constructive_linarith
  have h1 : A1 ≤ add T (ofRat (innerEnd j + 2 * τ)) := le_trans a1 (le_trans tl.1 (add_le_add (le_refl _) ha))
  have h2 : T ≤ add A1 (ofRat (innerEnd j + 2 * τ)) :=
    le_trans tl.2 (le_trans (add_le_add a2 (le_refl _))
      (le_trans (add_assoc _ _ _).1 (add_le_add (le_refl _) (add_ofRat _ _).1)))
  exact ⟨le_of_equal_le (equal_symm sub) (equal_refl _) (scale_le_add_ofRat hq h1),
    le_of_equal_le (equal_refl _) (add_congr (equal_symm sub) (equal_refl _)) (scale_le_add_ofRat hq h2)⟩

/-- Γ's t-form areas on [(1 + j)^(−q), (1 + j)^q], walking out both ends at once. -/
def tFormOutward (n Q : Nat) : OutwardAreas where
  area := tOutArea n Q
  tail j := 2 * overOnePlus (tFormBound n Q) j
  tail_nonneg j := by have := overOnePlus_nonneg (tFormBound_nonneg n Q) j; constructive_linarith
  tail_small := overOnePlus_small (tFormBound n Q)
  settle := settle_of_shared_bound (tOutArea n Q) (gammaAtFraction n Q) (overOnePlus (tFormBound n Q))
    (fun j m h => overOnePlus_shrinks (tFormBound_nonneg n Q) j m h) (tOutArea_near_gamma n Q)

/-- **Γ((n + 1)/q) as ∫₀^∞ t^(s−1) e^(−t) dt.** The t-form areas from (1 + j)^(−q) to (1 + j)^q settle on Γ at the
    fraction s = (n + 1)/q of page 9.2.5.4.21: the inner piece costs at most q/(1 + j) (the blow-up step), the outer
    tail at most 2q·D/(1 + j). Known: Euler's integral for Γ. Mathlib: `Real.Gamma_eq_integral`. -/
theorem yield_gamma_at_fraction_equal_t_form_area_to_infinity (n Q : Nat) :
    (tFormOutward n Q).toInfinity ≈ gammaAtFraction n Q := by
  apply yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound
  intro j
  have h := tOutArea_near_gamma n Q j
  have hb := overOnePlus_nonneg (tFormBound_nonneg n Q) j
  have hw : ofRat (overOnePlus (tFormBound n Q) j) ≤ ofRat (2 * overOnePlus (tFormBound n Q) j) :=
    fun _ => by show overOnePlus (tFormBound n Q) j ≤ 2 * overOnePlus (tFormBound n Q) j; constructive_linarith
  exact ⟨le_trans h.1 (add_le_add (le_refl _) hw), le_trans h.2 (add_le_add (le_refl _) hw)⟩

/-! ## Check: at q = 1 the t-form gives n! -/

/-- **∫₀^∞ tⁿ e^(−t) dt = n!**, now from Γ's t-form: q = 1 makes the t-height tⁿ·e^(−t). -/
theorem t_form_at_whole_numbers_equal_factorial (n : Nat) :
    (tFormOutward n 0).toInfinity ≈ ofRat (CircleOp.Cube.fact n : Rat) :=
  equal_trans (yield_gamma_at_fraction_equal_t_form_area_to_infinity n 0) (gamma_at_fraction_over_one_equal_factorial n)

end Moves.Limits.GammaTFormToInfinity
