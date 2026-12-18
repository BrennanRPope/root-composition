import FusedAlgebra.Foundations.Lean_9_2_5_4_31__AreaLog

/-!
# e^(log t) = t (page 9.2.5.4.32)

Brennan, Dec 14, 2026: "build t^s for every number s, not just fractions, as e^(s·log t), so Γ's integral takes any
s"; "Build area log"; and on the route, "The more geometric proofs, the better." Step 3 of that ask: e undoes log, so
t^1 = t and the power of a number (page 9.2.5.4.30) agrees with t itself.

The proof is two pictures and a telescope, with no estimate constants:

* **Boxes under 1/x.** On [a, b] the curve 1/x sits between the heights 1/b and 1/a, so its area, which is
  log b − log a (page 9.2.5.4.31), sits between the inner box (b − a)/b and the outer box (b − a)/a.
* **e above its tangent line.** e^u ≥ 1 + u (the line through (0, 1) with slope 1 is under the curve), and for
  0 ≤ u < 1, e^u ≤ 1/(1 − u) (the series is under the geometric series).
* **The telescope.** Cut [1, y] (y ≥ 1) into N equal steps 1 = P₀ < P₁ < … < P_N = y, P_j = 1 + jΔ. On each step
  e^(log P_(j+1) − log P_j) sits between P_(j+2)/P_(j+1) and P_j/P_(j−1), and the products telescope:
  (y + Δ)/(1 + Δ) ≤ e^(log y) ≤ (y − Δ)/(1 − Δ). Both ends close on y as N grows.
* **Every t > 0 at once.** t = (t + 1)/(1 + 1/t), a ratio of two fractions at or above 1, and log turns the ratio into
  a difference, so the y ≥ 1 statement gives every t with no case split.

Known math: exp ∘ log = id on (0, ∞); the box bounds are 1 − 1/x ≤ log x ≤ x − 1 and the tangent bound is
1 + x ≤ eˣ. Mathlib: `Real.exp_log`, `Real.add_one_le_exp`, `Real.log_le_sub_one_of_pos`,
`Real.one_sub_inv_le_log_of_pos`, `Real.rpow_one`. Ours: on brackets of fractions, in core Lean, no `sorry`.
-/

namespace Moves.Limits.ExpOfLog

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.CosOfNumber Moves.Limits.GammaFractions Moves.Limits.PowerOfNumber Moves.Limits.AreaLog Moves.Limits.LogAll Moves.Limits.FractionPowers Moves

/-! ## Fractions: the tangent line and the geometric series -/

theorem expTerm_le_pow {s : Rat} (hs : 0 ≤ s) : ∀ k, expTerm s k ≤ s ^ k
  | 0 => by simp [expTerm]
  | k + 1 => by
    have ih := expTerm_le_pow hs k
    have hk : (0 : Rat) < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind
    have hi : ((k : Rat) + 1)⁻¹ ≤ 1 := by
      have := ToInfinity.inv_le_inv_of_le (show (0 : Rat) < 1 by decide) (show (1 : Rat) ≤ (k : Rat) + 1 by
        have := Rat.natCast_nonneg (a := k); grind)
      have e : (1 : Rat)⁻¹ = 1 := by decide +kernel
      rw [e] at this; exact this
    have h1 : s * ((k : Rat) + 1)⁻¹ ≤ s * 1 := by
      have := yield_product_monotone_in_one_input .weak .second hi hs
      simp only [ProductInput.withFactor] at this; exact this
    have h0 : 0 ≤ s * ((k : Rat) + 1)⁻¹ :=
      yield_product_keeps_sign_above_zero .weak hs (yield_inverse_keeps_sign_above_zero .weak (by grind))
    have hp : 0 ≤ s ^ k := Moves.Limits.Gamma.X_pow_nonneg hs k
    have a := yield_product_monotone_in_one_input .weak .first ih h0
    have b := yield_product_monotone_in_one_input .weak .second h1 hp
    simp only [ProductInput.withFactor] at a b
    simp only [expTerm]; rw [view_as_power_with_one_factor_split_off]; grind

/-- The series is under the geometric series: expSum s N · (1 − s) ≤ 1 − s^N, for 0 ≤ s ≤ 1. -/
theorem expSum_mul_one_sub_le {s : Rat} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∀ N, expSum s N * (1 - s) ≤ 1 - s ^ N
  | 0 => by simp only [expSum, Rat.pow_zero]; grind
  | N + 1 => by
    have ih := expSum_mul_one_sub_le h0 h1 N
    have ht := expTerm_le_pow h0 N
    have hd : 0 ≤ 1 - s := by grind
    have a := yield_product_monotone_in_one_input .weak .first ht hd
    simp only [ProductInput.withFactor] at a
    simp only [expSum]; rw [view_as_power_with_one_factor_split_off]; grind

/-- The first two terms are 1 + s, and the rest only add when s ≥ 0. -/
theorem one_add_le_expSum {s : Rat} (hs : 0 ≤ s) {N : Nat} (hN : 2 ≤ N) : 1 + s ≤ expSum s N := by
  have h2 : expSum s 2 = 1 + s := by simp [expSum, expTerm]; grind
  have := expSum_mono hs hN; grind

/-! ## Numbers: e above its tangent line, under the geometric series -/

/-- **e above its tangent line**, for a number at least c ≥ 0: 1 + c ≤ e^X. -/
theorem ofRat_one_add_le_expOfNumber {X : Bracket Rat} {c : Rat} (hc : 0 ≤ c) (h : ofRat c ≤ X) :
    ofRat (1 + c) ≤ expOfNumber X := by
  intro n
  have hcn : c ≤ X.hi n := h n
  let N := n + expStart (cutBound X) + 2
  have hh := (expOfNumber_holds X (holds_hi' X n) (N := N) (by omega)).2
  have := one_add_le_expSum (s := X.hi n) (by grind) (N := N) (by omega)
  show 1 + c ≤ (expOfNumber X).hi n
  grind

/-- **e under the geometric series**, for a number X between 0 and u < 1: e^X ≤ c whenever c · (1 − u) ≥ 1. -/
theorem expOfNumber_le_ofRat {X : Bracket Rat} {u c : Rat} (h0 : ofRat (0 : Rat) ≤ X) (hu : X ≤ ofRat u) (hu0 : 0 ≤ u)
    (hu1 : u < 1) (hc : 1 ≤ c * (1 - u)) : expOfNumber X ≤ ofRat c := by
  intro n
  show (expOfNumber X).lo n ≤ c
  have hX0 : 0 ≤ X.hi n := h0 n
  have hXu : X.lo n ≤ u := hu n
  have key : ∀ s, X.Holds n s → 0 ≤ s → s ≤ u → (expOfNumber X).lo n ≤ c := by
    intro s hs hs0 hsu
    let N := n + expStart (cutBound X)
    have hl := (expOfNumber_holds X hs (N := n + expStart (cutBound X)) (Nat.le_refl _)).1
    have hg := expSum_mul_one_sub_le hs0 (by grind) N
    have hpow : 0 ≤ s ^ N := Moves.Limits.Gamma.X_pow_nonneg hs0 N
    have hE : 0 ≤ expSum s N := by
      have := expSum_mono hs0 (Nat.zero_le N); simp [expSum] at this; grind
    have a := yield_product_monotone_in_one_input .weak .second (show 1 - u ≤ 1 - s by grind) hE
    simp only [ProductInput.withFactor] at a
    -- expSum · (1 − u) ≤ 1 ≤ c · (1 − u), and 1 − u > 0
    have hlt : expSum s N * (1 - u) ≤ c * (1 - u) := by grind
    have hpos : 0 < 1 - u := by grind
    have hinv := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hpos)
    have b := yield_product_monotone_in_one_input .weak .first hlt hinv
    simp only [ProductInput.withFactor] at b
    have e : (1 - u) * (1 - u)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
    have e1 : expSum s N * (1 - u) * (1 - u)⁻¹ = expSum s N := by
      rw [Rat.mul_assoc, e, Rat.mul_one]
    have e2 : c * (1 - u) * (1 - u)⁻¹ = c := by rw [Rat.mul_assoc, e, Rat.mul_one]
    grind
  by_cases hl : 0 ≤ X.lo n
  · exact key (X.lo n) (holds_lo X n) hl hXu
  · exact key 0 ⟨by grind, hX0⟩ (Rat.le_refl) hu0

/-! ## Numbers: products keep floors and ceilings -/

-- `mul_floor`: same statement as `Moves.Limits.NegativePowers.ofRat_mul_le`, kept there (one proof per fact, Dec 17, 2026).

/-- A number between 0 and a has, at every step, a point between 0 and a. -/
theorem point_between {X : Bracket Rat} {a : Rat} (h0 : ofRat (0 : Rat) ≤ X) (hX : X ≤ ofRat a) (ha : 0 ≤ a) (n : Nat) :
    ∃ p, X.Holds n p ∧ 0 ≤ p ∧ p ≤ a := by
  have hX0 : 0 ≤ X.hi n := h0 n
  have hXa : X.lo n ≤ a := hX n
  by_cases hl : 0 ≤ X.lo n
  · exact ⟨X.lo n, holds_lo X n, hl, hXa⟩
  · exact ⟨0, ⟨by grind, hX0⟩, Rat.le_refl, ha⟩

theorem mul_ceiling {X Y : Bracket Rat} {a b : Rat} (hX0 : ofRat (0 : Rat) ≤ X) (hY0 : ofRat (0 : Rat) ≤ Y) (hX : X ≤ ofRat a)
    (hY : Y ≤ ofRat b) (ha : 0 ≤ a) (hb : 0 ≤ b) : mul X Y ≤ ofRat (a * b) := by
  intro n
  show (mul X Y).lo n ≤ a * b
  obtain ⟨p, hp, hp0, hpa⟩ := point_between hX0 hX ha n
  obtain ⟨q, hq, hq0, hqb⟩ := point_between hY0 hY hb n
  have h := (mul_holds hp hq).1
  have c1 := yield_product_monotone_in_one_input .weak .first hpa hq0
  have c2 := yield_product_monotone_in_one_input .weak .second hqb ha
  simp only [ProductInput.withFactor] at c1 c2
  grind

/-! ## Boxes under 1/x -/

-- `slope_const` (The area under a flat line at height c over [a, b] is c · (b − a)): same statement as `Moves.Limits.ChainRule.slope_const`, kept there (one proof per fact, Dec 17, 2026).

theorem leftSum_const (c a b : Rat) (n : Nat) : leftSum (fun _ => c) a b n = c * (b - a) := by
  unfold leftSum
  rw [rsum_const, ← boxWidth_mul_count a b n]; grind

theorem area_const_equal {a b : Rat} (hab : a ≤ b) (c : Rat) :
    areaUnder (fun _ => c) a b 0 hab Rat.le_refl (Moves.Limits.ChainRule.slope_const c a b) ≈ ofRat (c * (b - a)) := by
  rw [equal_ofRat_iff]; intro n
  rw [← leftSum_const c a b n]; exact area_holds_leftSum hab Rat.le_refl (Moves.Limits.ChainRule.slope_const c a b) n

/-- **yield log rise between inner and outer box areas** (shortcut, query level).

    Layman's: on [a, b] the curve 1/x sits between the heights 1/b and 1/a, so the area under it, which is
    log b − log a, is at least the inner box (b − a)/b and at most the outer box (b − a)/a.

    Formal: for fractions 0 < a ≤ b, (b − a)·b⁻¹ ≤ log b − log a ≤ (b − a)·a⁻¹, by area monotone in the curve against
    the flat curves 1/b and 1/a and the area log (page 9.2.5.4.31). Familiar names: 1 − 1/x ≤ log x ≤ x − 1 at
    x = b/a. Mathlib: `Real.one_sub_inv_le_log_of_pos`, `Real.log_le_sub_one_of_pos`.
    Was: yield log rise between inner and outer boxes (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_log_rise_between_inner_and_outer_box_areas {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    ofRat ((b - a) * b⁻¹) ≤ sub (log b (by grind)) (log a ha) ∧
      sub (log b (by grind)) (log a ha) ≤ ofRat ((b - a) * a⁻¹) := by
  have hb : 0 < b := by grind
  have hA := yield_area_under_reciprocal_equal_log_rise ha hab
  have hai := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound ha)
  have hbi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hb)
  have lo := yield_area_monotone_in_curve_of_fraction_curves hab Rat.le_refl (inv_slope_nonneg ha) (Moves.Limits.ChainRule.slope_const b⁻¹ a b) (slope_inv ha)
    (fun x hx hxb => ToInfinity.inv_le_inv_of_le (by grind) hxb)
  have hi := yield_area_monotone_in_curve_of_fraction_curves hab (inv_slope_nonneg ha) Rat.le_refl (slope_inv ha) (Moves.Limits.ChainRule.slope_const a⁻¹ a b)
    (fun x hx _ => ToInfinity.inv_le_inv_of_le ha hx)
  have c1 : areaUnder (fun _ => b⁻¹) a b 0 hab Rat.le_refl (Moves.Limits.ChainRule.slope_const b⁻¹ a b) ≈ ofRat ((b - a) * b⁻¹) := by
    rw [show (b - a) * b⁻¹ = b⁻¹ * (b - a) by grind]; exact area_const_equal hab b⁻¹
  have c2 : areaUnder (fun _ => a⁻¹) a b 0 hab Rat.le_refl (Moves.Limits.ChainRule.slope_const a⁻¹ a b) ≈ ofRat ((b - a) * a⁻¹) := by
    rw [show (b - a) * a⁻¹ = a⁻¹ * (b - a) by grind]; exact area_const_equal hab a⁻¹
  exact ⟨le_of_equal_le c1 hA lo, le_of_equal_le hA c2 hi⟩

/-! ## Bracket bookkeeping -/

theorem log_congr_eq {y y' : Rat} (h : y = y') (hy : 0 < y) (hy' : 0 < y') : log y hy ≈ log y' hy' := by
  subst h; exact equal_refl _

theorem add_sub_equal (X Y : Bracket Rat) : add X (sub Y X) ≈ Y :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨Y.lo n, by
      have := add_holds (holds_lo X n) (sub_holds (holds_lo Y n) (holds_lo X n))
      rw [show X.lo n + (Y.lo n - X.lo n) = Y.lo n by grind] at this; exact this, holds_lo Y n⟩

/-- e^(log 1) = 1. -/
theorem exp_log_one : expOfNumber (log (1 : Rat) (by decide)) ≈ ofRat (1 : Rat) :=
  equal_trans (expOfNumber_congr (BracketConstructiveReals.BracketConstructiveReal.exact log_one_equal_zero)) expOfNumber_zero_equal_one

/-! ## The telescope on [1, y] -/

section Telescope

variable {y : Rat} {N : Nat}

/-- The cut points P_j = 1 + j · Δ, Δ = (y − 1)/N. -/
def cutPoint (y : Rat) (N j : Nat) : Rat := 1 + (j : Rat) * ((y - 1) * (N : Rat)⁻¹)

theorem step_nonneg (hy : 1 ≤ y) (N : Nat) : 0 ≤ (y - 1) * (N : Rat)⁻¹ :=
  yield_product_keeps_sign_above_zero .weak (by grind)
    (yield_inverse_keeps_sign_above_zero .weak (Rat.natCast_nonneg))

theorem one_le_cutPoint (hy : 1 ≤ y) (N j : Nat) : 1 ≤ cutPoint y N j := by
  have := yield_product_keeps_sign_above_zero .weak (Rat.natCast_nonneg (a := j)) (step_nonneg hy N)
  unfold cutPoint; grind

theorem cutPoint_pos (hy : 1 ≤ y) (N j : Nat) : 0 < cutPoint y N j := by
  have := one_le_cutPoint hy N j; grind

theorem cutPoint_succ (y : Rat) (N j : Nat) :
    cutPoint y N (j + 1) = cutPoint y N j + (y - 1) * (N : Rat)⁻¹ := by
  unfold cutPoint; push_cast; grind

theorem cutPoint_zero (y : Rat) (N : Nat) : cutPoint y N 0 = 1 := by unfold cutPoint; simp; grind

theorem cutPoint_last (y : Rat) {N : Nat} (hN : 0 < N) : cutPoint y N N = y := by
  have : (N : Rat) * (N : Rat)⁻¹ = 1 :=
    yield_equal_one_from_product_with_inverse .second _ (by have := Rat.natCast_pos.mpr hN; grind)
  unfold cutPoint
  rw [show (N : Rat) * ((y - 1) * (N : Rat)⁻¹) = (y - 1) * ((N : Rat) * (N : Rat)⁻¹) by grind, this]; grind

/-- e^(log P_j). -/
def expLogAt (hy : 1 ≤ y) (N j : Nat) : Bracket Rat := expOfNumber (log (cutPoint y N j) (cutPoint_pos hy N j))

/-- e^(log P_(j+1) − log P_j). -/
def expRiseAt (hy : 1 ≤ y) (N j : Nat) : Bracket Rat :=
  expOfNumber (sub (log (cutPoint y N (j + 1)) (cutPoint_pos hy N (j + 1))) (log (cutPoint y N j) (cutPoint_pos hy N j)))

theorem expLogAt_succ (hy : 1 ≤ y) (N j : Nat) :
    expLogAt hy N (j + 1) ≈ mul (expLogAt hy N j) (expRiseAt hy N j) :=
  equal_trans (expOfNumber_congr (equal_symm (add_sub_equal _ _))) (expOfNumber_add_equal_mul _ _)

theorem expLogAt_zero (hy : 1 ≤ y) (N : Nat) : expLogAt hy N 0 ≈ ofRat (1 : Rat) :=
  equal_trans (expOfNumber_congr (log_congr_eq (cutPoint_zero y N) _ (by decide))) exp_log_one

/-- The rise on one step sits between the inner and outer boxes. -/
theorem rise_between (hy : 1 ≤ y) (N j : Nat) :
    ofRat ((y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1))⁻¹) ≤
        sub (log (cutPoint y N (j + 1)) (cutPoint_pos hy N (j + 1))) (log (cutPoint y N j) (cutPoint_pos hy N j)) ∧
      sub (log (cutPoint y N (j + 1)) (cutPoint_pos hy N (j + 1))) (log (cutPoint y N j) (cutPoint_pos hy N j)) ≤
        ofRat ((y - 1) * (N : Rat)⁻¹ * (cutPoint y N j)⁻¹) := by
  have hs := cutPoint_succ y N j
  have h := yield_log_rise_between_inner_and_outer_box_areas (cutPoint_pos hy N j)
    (show cutPoint y N j ≤ cutPoint y N (j + 1) by have := step_nonneg hy N; grind)
  rw [show cutPoint y N (j + 1) - cutPoint y N j = (y - 1) * (N : Rat)⁻¹ by grind] at h
  exact h

/-- The products telescope from below: e^(log P_j) ≥ P_(j+1)/P_1. -/
theorem expLogAt_floor (hy : 1 ≤ y) (N : Nat) :
    ∀ j, ofRat (cutPoint y N (j + 1) * (cutPoint y N 1)⁻¹) ≤ expLogAt hy N j
  | 0 => by
    have e : cutPoint y N 1 * (cutPoint y N 1)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (by have := cutPoint_pos hy N 1; grind)
    rw [e]; exact le_of_equal_le (equal_refl _) (equal_symm (expLogAt_zero hy N)) (le_refl _)
  | j + 1 => by
    have ih := expLogAt_floor hy N j
    have hd := step_nonneg hy N
    have hP := cutPoint_pos hy N (j + 1)
    have hPi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hP)
    have hc : 0 ≤ (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1))⁻¹ :=
      yield_product_keeps_sign_above_zero .weak hd hPi
    have hE := ofRat_one_add_le_expOfNumber hc (rise_between hy N j).1
    have h1i := yield_inverse_keeps_sign_above_zero .weak
      (yield_weak_bound_from_strict_bound (cutPoint_pos hy N 1))
    have ha : 0 ≤ cutPoint y N (j + 1) * (cutPoint y N 1)⁻¹ :=
      yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hP) h1i
    have hm := Moves.Limits.NegativePowers.ofRat_mul_le ha (by grind) ih hE
    have e1 : cutPoint y N (j + 1) * (cutPoint y N (j + 1))⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (by grind)
    have hs := cutPoint_succ y N (j + 1)
    have e : cutPoint y N (j + 1) * (cutPoint y N 1)⁻¹ * (1 + (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1))⁻¹)
        = cutPoint y N (j + 1 + 1) * (cutPoint y N 1)⁻¹ := by
      rw [hs]
      have : cutPoint y N (j + 1) * (1 + (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1))⁻¹)
          = cutPoint y N (j + 1) + (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1) * (cutPoint y N (j + 1))⁻¹) := by
        grind
      rw [e1, Rat.mul_one] at this
      grind
    rw [e] at hm
    exact le_of_equal_le (equal_refl _) (equal_symm (expLogAt_succ hy N (j + 1 - 1))) hm

/-- The products telescope from above: e^(log P_j) ≤ (P_j − Δ)/(1 − Δ), for a step Δ < 1. -/
theorem expLogAt_ceiling (hy : 1 ≤ y) (N : Nat) (hd1 : (y - 1) * (N : Rat)⁻¹ < 1) :
    ∀ j, expLogAt hy N j ≤ ofRat ((cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹)
  | 0 => by
    have e : (cutPoint y N 0 - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ = 1 := by
      rw [cutPoint_zero]; exact yield_equal_one_from_product_with_inverse .second _ (by grind)
    rw [e]; exact le_of_equal_le (equal_symm (expLogAt_zero hy N)) (equal_refl _) (le_refl _)
  | j + 1 => by
    have ih := expLogAt_ceiling hy N hd1 j
    have hd := step_nonneg hy N
    have hP1 := one_le_cutPoint hy N j
    have hP := cutPoint_pos hy N j
    have hPi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hP)
    have hPi1 : (cutPoint y N j)⁻¹ ≤ 1 := by
      have := ToInfinity.inv_le_inv_of_le (show (0 : Rat) < 1 by decide) hP1
      have e : (1 : Rat)⁻¹ = 1 := by decide +kernel
      rw [e] at this; exact this
    -- the rise D_j: between 0 and u = Δ / P_j < 1
    obtain ⟨rlo, rhi⟩ := rise_between hy N j
    have hQ := cutPoint_pos hy N (j + 1)
    have hQi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hQ)
    have hc0 : 0 ≤ (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1))⁻¹ :=
      yield_product_keeps_sign_above_zero .weak hd hQi
    have h0 := le_trans (ofRat_le_ofRat hc0) rlo
    have hu0 : 0 ≤ (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j)⁻¹ := yield_product_keeps_sign_above_zero .weak hd hPi
    have hu1 : (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j)⁻¹ < 1 := by
      have := yield_product_monotone_in_one_input .weak .second hPi1 hd
      simp only [ProductInput.withFactor] at this; grind
    have hgap : 0 < cutPoint y N j - (y - 1) * (N : Rat)⁻¹ := by grind
    have eP : cutPoint y N j * (cutPoint y N j)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
    have eG : (cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (by grind)
    have hc : 1 ≤ cutPoint y N j * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹ *
        (1 - (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j)⁻¹) := by
      have : cutPoint y N j * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹ *
          (1 - (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j)⁻¹)
          = (cutPoint y N j - (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j * (cutPoint y N j)⁻¹)) *
            (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹ := by grind
      rw [this, eP, Rat.mul_one, eG]; exact Rat.le_refl
    have hE := expOfNumber_le_ofRat h0 rhi hu0 hu1 hc
    -- both factors are at or above 0
    have hG0 : ofRat (0 : Rat) ≤ expLogAt hy N j := by
      have hf := expLogAt_floor hy N j
      have h1i := yield_inverse_keeps_sign_above_zero .weak
        (yield_weak_bound_from_strict_bound (cutPoint_pos hy N 1))
      exact le_trans (ofRat_le_ofRat (yield_product_keeps_sign_above_zero .weak
        (yield_weak_bound_from_strict_bound (cutPoint_pos hy N (j + 1))) h1i)) hf
    have hE0 : ofRat (0 : Rat) ≤ expRiseAt hy N j :=
      le_trans (ofRat_le_ofRat (show (0 : Rat) ≤ 1 + 0 by decide +kernel)) (ofRat_one_add_le_expOfNumber Rat.le_refl h0)
    have h1d : 0 < 1 - (y - 1) * (N : Rat)⁻¹ := by grind
    have h1di := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound h1d)
    have hgi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hgap)
    have ha : 0 ≤ (cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ :=
      yield_product_keeps_sign_above_zero .weak (by grind) h1di
    have hb : 0 ≤ cutPoint y N j * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹ :=
      yield_product_keeps_sign_above_zero .weak (by grind) hgi
    have hm := mul_ceiling hG0 hE0 ih hE ha hb
    have hs := cutPoint_succ y N j
    have e : (cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ *
        (cutPoint y N j * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹)
        = (cutPoint y N (j + 1) - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ := by
      have : (cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ *
          (cutPoint y N j * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹)
          = cutPoint y N j * ((cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹) *
            (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ := by grind
      rw [this, eG, Rat.mul_one, hs]; grind
    rw [e] at hm
    exact le_of_equal_le (equal_symm (expLogAt_succ hy N j)) (equal_refl _) hm

/-- At the last cut: (y + Δ)/(1 + Δ) ≤ e^(log y) ≤ (y − Δ)/(1 − Δ). -/
theorem expLog_between (hy : 1 ≤ y) (hN : 0 < N) (hd1 : (y - 1) * (N : Rat)⁻¹ < 1) :
    ofRat ((y + (y - 1) * (N : Rat)⁻¹) * (1 + (y - 1) * (N : Rat)⁻¹)⁻¹) ≤ expOfNumber (log y (by grind)) ∧
      expOfNumber (log y (by grind)) ≤ ofRat ((y - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹) := by
  have hc : expLogAt hy N N ≈ expOfNumber (log y (by grind)) :=
    expOfNumber_congr (log_congr_eq (cutPoint_last y hN) _ _)
  have hlast := cutPoint_last y hN
  have hnext : cutPoint y N (N + 1) = y + (y - 1) * (N : Rat)⁻¹ := by rw [cutPoint_succ, hlast]
  have hone : cutPoint y N 1 = 1 + (y - 1) * (N : Rat)⁻¹ := by rw [cutPoint_succ, cutPoint_zero]
  have f := expLogAt_floor hy N N
  have g := expLogAt_ceiling hy N hd1 N
  rw [hnext, hone] at f
  rw [hlast] at g
  exact ⟨le_of_equal_le (equal_refl _) hc f, le_of_equal_le hc (equal_refl _) g⟩

end Telescope

/-! ## Closing in on y -/

theorem le_of_le_add_every {a b : Rat} (h : ∀ δ : Rat, 0 < δ → a ≤ b + δ) : a ≤ b := by
  by_cases hc : a ≤ b
  · exact hc
  · have := h ((a - b) / 2) (by grind); grind

/-- Enough steps make Δ ≤ 1/2 and 2Δ(y − 1) ≤ δ. -/
theorem enough_steps {y δ : Rat} (hy : 1 ≤ y) (hδ : 0 < δ) :
    ∃ N : Nat, 0 < N ∧ 2 * ((y - 1) * (N : Rat)⁻¹) ≤ 1 ∧ 2 * ((y - 1) * (N : Rat)⁻¹) * (y - 1) ≤ δ := by
  let A := 2 * (y - 1) * (y - 1) * δ⁻¹ + 2 * (y - 1)
  refine ⟨A.ceil.toNat + 1, by constructive_linarith, ?_⟩
  have hA := le_ceil_toNat A
  have hNA : A + 1 ≤ ((A.ceil.toNat + 1 : Nat) : Rat) := by push_cast; grind
  generalize ((A.ceil.toNat + 1 : Nat) : Rat) = M at hNA ⊢
  have hδi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hδ)
  have hsq : 0 ≤ 2 * (y - 1) * (y - 1) := yield_product_keeps_sign_above_zero .weak (by grind) (by grind)
  have hq : 0 ≤ 2 * (y - 1) * (y - 1) * δ⁻¹ := yield_product_keeps_sign_above_zero .weak hsq hδi
  have hM : 0 < M := by grind
  have hMi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hM)
  have eM : M * M⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have eδ : δ * δ⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  constructor
  · have h1 : 2 * (y - 1) ≤ M := by grind
    have := yield_product_monotone_in_one_input .weak .first h1 hMi
    simp only [ProductInput.withFactor] at this
    grind
  · have h2 : 2 * (y - 1) * (y - 1) * δ⁻¹ ≤ M := by grind
    have a := yield_product_monotone_in_one_input .weak .second h2 (yield_weak_bound_from_strict_bound hδ)
    simp only [ProductInput.withFactor] at a
    have a' : 2 * (y - 1) * (y - 1) ≤ δ * M := by
      have : δ * (2 * (y - 1) * (y - 1) * δ⁻¹) = 2 * (y - 1) * (y - 1) * (δ * δ⁻¹) := by grind
      rw [this, eδ, Rat.mul_one] at a; exact a
    have b := yield_product_monotone_in_one_input .weak .first a' hMi
    simp only [ProductInput.withFactor] at b
    have : δ * M * M⁻¹ = δ * (M * M⁻¹) := by grind
    rw [this, eM, Rat.mul_one] at b
    grind

/-- e^(log y) = y for every fraction y ≥ 1. -/
theorem expLog_equal_of_one_le {y : Rat} (hy : 1 ≤ y) : expOfNumber (log y (by grind)) ≈ ofRat y := by
  rw [equal_ofRat_iff]; intro n; constructor
  · apply le_of_le_add_every; intro δ hδ
    obtain ⟨N, hN, hd2, hdδ⟩ := enough_steps hy hδ
    have hd := step_nonneg hy N
    have hu := (expLog_between hy hN (by grind)).2 n
    simp only [ofRat] at hu
    -- (y − Δ)/(1 − Δ) ≤ y + 2Δ(y − 1) ≤ y + δ
    generalize (y - 1) * (N : Rat)⁻¹ = d at hu hd2 hdδ hd
    have h1d : 0 < 1 - d := by grind
    have hi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound h1d)
    have e : (1 - d) * (1 - d)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
    have hp : 0 ≤ d * (y - 1) * (1 - 2 * d) :=
      yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak hd (by grind)) (by grind)
    have hU : y - d ≤ (y + 2 * d * (y - 1)) * (1 - d) := by grind
    have a := yield_product_monotone_in_one_input .weak .first hU hi
    simp only [ProductInput.withFactor] at a
    have : (y + 2 * d * (y - 1)) * (1 - d) * (1 - d)⁻¹ = y + 2 * d * (y - 1) := by
      rw [Rat.mul_assoc, e, Rat.mul_one]
    grind
  · have : ∀ δ : Rat, 0 < δ → y - δ ≤ (expOfNumber (log y (by grind))).hi n := by
      intro δ hδ
      obtain ⟨N, hN, hd2, hdδ⟩ := enough_steps hy hδ
      have hd := step_nonneg hy N
      have hl := (expLog_between hy hN (by grind)).1 n
      simp only [ofRat] at hl
      generalize (y - 1) * (N : Rat)⁻¹ = d at hl hd2 hdδ hd
      have h1d : 0 < 1 + d := by grind
      have hi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound h1d)
      have e : (1 + d) * (1 + d)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
      have hp : 0 ≤ d * d * (y - 1) :=
        yield_product_keeps_sign_above_zero .weak (yield_product_keeps_sign_above_zero .weak hd hd) (by grind)
      have hL : (y - d * (y - 1)) * (1 + d) ≤ y + d := by grind
      have a := yield_product_monotone_in_one_input .weak .first hL hi
      simp only [ProductInput.withFactor] at a
      have : (y - d * (y - 1)) * (1 + d) * (1 + d)⁻¹ = y - d * (y - 1) := by
        rw [Rat.mul_assoc, e, Rat.mul_one]
      have hdy : 0 ≤ d * (y - 1) := yield_product_keeps_sign_above_zero .weak hd (by grind)
      grind
    apply le_of_le_add_every; intro δ hδ
    have := this δ hδ; grind

/-! ## Every t > 0 -/

/-- Multiplying by a fraction undoes multiplying by its inverse: a number V with B · V = 1 is 1/B. -/
theorem equal_inv_of_mul_equal_one {V : Bracket Rat} {B : Rat} (hB : B ≠ 0) (h : mul (ofRat B) V ≈ ofRat (1 : Rat)) :
    V ≈ ofRat B⁻¹ := by
  have eB : B * B⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ hB
  have h1 : ofRat (1 : Rat) ≈ mul (ofRat B) (ofRat B⁻¹) := by
    have := mul_ofRat_equal B B⁻¹; rw [eB] at this; exact equal_symm this
  refine equal_trans (equal_symm (mul_one V)) ?_
  refine equal_trans (mul_congr (equal_refl V) h1) ?_
  refine equal_trans (equal_symm (mul_assoc _ _ _)) ?_
  refine equal_trans (mul_congr (mul_comm V (ofRat B)) (equal_refl _)) ?_
  refine equal_trans (mul_congr h (equal_refl _)) ?_
  have := mul_ofRat_equal 1 B⁻¹
  rw [show (1 : Rat) * B⁻¹ = B⁻¹ by grind] at this; exact this

/-- **yield exp of log of fraction equal same fraction** (candidate move, query level).

    Layman's: e undoes log: for every fraction t above 0, e to the power log t is t again. The proof is two pictures:
    the area under 1/x sits between an inner and an outer box, and the curve e^u sits above its tangent line 1 + u.
    Cut [1, t] into equal steps; on each step the two pictures pin e^(rise of log) between two ratios of cut points,
    and the ratios cancel in a chain, leaving t up to one step. More steps, closer to t.

    Formal: for a fraction t > 0, expOfNumber (log t) ≈ t. For y ≥ 1: (y + Δ)/(1 + Δ) ≤ e^(log y) ≤ (y − Δ)/(1 − Δ),
    Δ = (y − 1)/N, then N → ∞. For any t: t = (t + 1)/(1 + 1/t) with both at least 1, and log of a product is the sum
    of logs (page 9.2.5.4.31), so no case split. Familiar name: exp ∘ log = id. Mathlib: `Real.exp_log`.
    Was: yield exp of log equal fraction (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_exp_of_log_of_fraction_equal_same_fraction {t : Rat} (ht : 0 < t) : expOfNumber (log t ht) ≈ ofRat t := by
  have hti := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound ht)
  have et : t * t⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have hA : 1 ≤ t + 1 := by grind
  have hB : 1 ≤ 1 + t⁻¹ := by grind
  have hBp : 0 < 1 + t⁻¹ := by grind
  have hBi := yield_inverse_keeps_sign_above_zero .strict hBp
  have eB : (1 + t⁻¹) * (1 + t⁻¹)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
  have ht' : (t + 1) * (1 + t⁻¹)⁻¹ = t := by
    have : t + 1 = t * (1 + t⁻¹) := by grind
    rw [this, Rat.mul_assoc, eB, Rat.mul_one]
  -- log t = log A + log (1/B)
  have hlog : log t ht ≈ add (log (t + 1) (by grind)) (log (1 + t⁻¹)⁻¹ hBi) :=
    equal_trans (log_congr_eq ht'.symm _ _) (yield_log_of_product_equal_sum_of_logs _ _)
  have hexp := equal_trans (expOfNumber_congr hlog) (expOfNumber_add_equal_mul _ _)
  have hEA := expLog_equal_of_one_le hA
  -- e^(log (1/B)) = 1/B
  have hEB := expLog_equal_of_one_le hB
  have hone : mul (ofRat (1 + t⁻¹)) (expOfNumber (log (1 + t⁻¹)⁻¹ hBi)) ≈ ofRat (1 : Rat) := by
    refine equal_trans (mul_congr (equal_symm hEB) (equal_refl _)) ?_
    refine equal_trans (equal_symm (expOfNumber_add_equal_mul _ _)) ?_
    refine equal_trans (expOfNumber_congr (equal_symm (yield_log_of_product_equal_sum_of_logs _ _))) ?_
    exact equal_trans (expOfNumber_congr (log_congr_eq eB _ (by decide))) exp_log_one
  have hEBi := equal_inv_of_mul_equal_one (by grind) hone
  refine equal_trans hexp (equal_trans (mul_congr hEA hEBi) ?_)
  have := mul_ofRat_equal (t + 1) (1 + t⁻¹)⁻¹
  rw [ht'] at this; exact this

/-- t to the power 1 is t: the power of a number (page 9.2.5.4.30) agrees with t itself. Mathlib: `Real.rpow_one`. -/
theorem powOfNumber_one_equal {t : Rat} (ht : 0 < t) : powOfNumber t ht (ofRat (1 : Rat)) ≈ ofRat t :=
  equal_trans (expOfNumber_congr (equal_trans (mul_comm _ _) (mul_one _))) (yield_exp_of_log_of_fraction_equal_same_fraction ht)

end Moves.Limits.ExpOfLog
