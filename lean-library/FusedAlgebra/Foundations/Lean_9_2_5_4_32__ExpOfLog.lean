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

Choice (Dec 18, 2026, docs/CHOICE-FREE.md): the fraction facts (the tangent line and the geometric series), the
floor and ceiling bookkeeping, the cut points and the closing-in step are stated over any ordered field and proved
without `Classical.choice`; the steps through e of a number and log (pages 9.2.5.4.30 and 9.2.5.4.6) stay at `Rat`
until those pages move, with their `grind` and `omega` steps replaced by choice-free ones.
-/

namespace Moves.Limits.ExpOfLog

set_option linter.unusedSectionVars false

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.CosOfNumber Moves.Limits.GammaFractions Moves.Limits.PowerOfNumber Moves.Limits.AreaLog Moves.Limits.LogAll Moves.Limits.FractionPowers Moves

/-! ## Fractions: the tangent line and the geometric series -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem expTerm_le_pow {s : α} (hs : 0 ≤ s) : ∀ k, expTerm s k ≤ s ^ k
  | 0 => by simp only [expTerm, OrderedFieldFacts.pow_zero]; exact OrderedFieldFacts.le_refl
  | k + 1 => by
    have ih := expTerm_le_pow hs k
    have hk0 := OrderedFieldFacts.natCast_nonneg (a := k) (α := α)
    have hk : (0 : α) < (k : α) + 1 := by constructive_linarith
    have hi : ((k : α) + 1)⁻¹ ≤ 1 := by
      have := OrderedFieldFacts.inv_le_inv_of_le OrderedFieldFacts.zero_lt_one
        (show (1 : α) ≤ (k : α) + 1 by constructive_linarith)
      rwa [OrderedFieldFacts.inv_one] at this
    have h1 : s * ((k : α) + 1)⁻¹ ≤ s * 1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hi hs
    have h0 : 0 ≤ s * ((k : α) + 1)⁻¹ :=
      OrderedFieldFacts.mul_nonneg hs (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hk))
    have hp : 0 ≤ s ^ k := OrderedFieldFacts.pow_nonneg hs
    have a : expTerm s k * (s * ((k : α) + 1)⁻¹) ≤ s ^ k * (s * ((k : α) + 1)⁻¹) :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_right ih h0
    have b : s ^ k * (s * ((k : α) + 1)⁻¹) ≤ s ^ k * (s * 1) := OrderedFieldFacts.mul_le_mul_of_nonneg_left h1 hp
    simp only [expTerm]; rw [view_as_power_with_one_factor_split_off]; constructive_linarith

/-- The series is under the geometric series: expSum s N · (1 − s) ≤ 1 − s^N, for 0 ≤ s ≤ 1. -/
theorem expSum_mul_one_sub_le {s : α} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∀ N, expSum s N * (1 - s) ≤ 1 - s ^ N
  | 0 => by simp only [expSum, OrderedFieldFacts.pow_zero]; constructive_linarith
  | N + 1 => by
    have ih := expSum_mul_one_sub_le h0 h1 N
    have ht := expTerm_le_pow h0 N
    have hd : 0 ≤ 1 - s := by constructive_linarith
    have a : expTerm s N * (1 - s) ≤ s ^ N * (1 - s) := OrderedFieldFacts.mul_le_mul_of_nonneg_right ht hd
    simp only [expSum]; rw [view_as_power_with_one_factor_split_off]; constructive_linarith

/-- The first two terms are 1 + s, and the rest only add when s ≥ 0. -/
theorem one_add_le_expSum {s : α} (hs : 0 ≤ s) {N : Nat} (hN : 2 ≤ N) : 1 + s ≤ expSum s N := by
  have h2 : expSum s 2 = 1 + s := by
    simp only [expSum, expTerm]
    rw [Semiring.natCast_zero, OrderedFieldFacts.zero_add, OrderedFieldFacts.inv_one]; constructive_ring
  have := expSum_mono hs hN; constructive_linarith

end Generic

/-! ## Numbers: e above its tangent line, under the geometric series -/

/-- **e above its tangent line**, for a number at least c ≥ 0: 1 + c ≤ e^X. -/
theorem ofRat_one_add_le_expOfNumber {X : Bracket Rat} {c : Rat} (hc : 0 ≤ c) (h : ofRat c ≤ X) :
    ofRat (1 + c) ≤ expOfNumber X := by
  intro n
  have hcn : c ≤ X.hi n := h n
  obtain ⟨N, hN⟩ : ∃ N, N = n + expStart (cutBound X) + 2 := ⟨_, rfl⟩
  have hh := (expOfNumber_holds X (holds_hi' X n) (N := N) (by constructive_linarith)).2
  have := one_add_le_expSum (s := X.hi n) (by constructive_linarith) (N := N) (by constructive_linarith)
  show 1 + c ≤ (expOfNumber X).hi n
  constructive_linarith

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
    have hg := expSum_mul_one_sub_le hs0 (by constructive_linarith) N
    have hpow : 0 ≤ s ^ N := OrderedFieldFacts.pow_nonneg hs0
    have hE : 0 ≤ expSum s N := expSum_mono hs0 (Nat.zero_le N)
    have a : expSum s N * (1 - u) ≤ expSum s N * (1 - s) :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_left (by constructive_linarith) hE
    -- expSum · (1 − u) ≤ 1 ≤ c · (1 − u), and 1 − u > 0
    have hlt : expSum s N * (1 - u) ≤ c * (1 - u) := by constructive_linarith
    have hpos : 0 < 1 - u := by constructive_linarith
    have hinv := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hpos)
    have b : expSum s N * (1 - u) * (1 - u)⁻¹ ≤ c * (1 - u) * (1 - u)⁻¹ :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_right hlt hinv
    have e : (1 - u) * (1 - u)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hpos)
    have e1 : expSum s N * (1 - u) * (1 - u)⁻¹ = expSum s N := by
      rw [OrderedFieldFacts.mul_assoc, e, OrderedFieldFacts.mul_one]
    have e2 : c * (1 - u) * (1 - u)⁻¹ = c := by rw [OrderedFieldFacts.mul_assoc, e, OrderedFieldFacts.mul_one]
    rw [e1, e2] at b
    exact OrderedFieldFacts.le_trans hl b
  by_cases hl : 0 ≤ X.lo n
  · exact key (X.lo n) (holds_lo X n) hl hXu
  · exact key 0 ⟨OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le hl), hX0⟩ OrderedFieldFacts.le_refl hu0

/-! ## Numbers: products keep floors and ceilings -/

-- `mul_floor`: same statement as `Moves.Limits.NegativePowers.ofRat_mul_le`, kept there (one proof per fact, Dec 17, 2026).

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- A number between 0 and a has, at every step, a point between 0 and a. -/
theorem point_between {X : Bracket α} {a : α} (h0 : ofRat (0 : α) ≤ X) (hX : X ≤ ofRat a) (ha : 0 ≤ a) (n : Nat) :
    ∃ p, X.Holds n p ∧ 0 ≤ p ∧ p ≤ a := by
  have hX0 : 0 ≤ X.hi n := h0 n
  have hXa : X.lo n ≤ a := hX n
  by_cases hl : 0 ≤ X.lo n
  · exact ⟨X.lo n, holds_lo X n, hl, hXa⟩
  · exact ⟨0, ⟨OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le hl), hX0⟩, OrderedFieldFacts.le_refl, ha⟩

theorem mul_ceiling {X Y : Bracket α} {a b : α} (hX0 : ofRat (0 : α) ≤ X) (hY0 : ofRat (0 : α) ≤ Y) (hX : X ≤ ofRat a)
    (hY : Y ≤ ofRat b) (ha : 0 ≤ a) (hb : 0 ≤ b) : mul X Y ≤ ofRat (a * b) := by
  intro n
  show (mul X Y).lo n ≤ a * b
  obtain ⟨p, hp, hp0, hpa⟩ := point_between hX0 hX ha n
  obtain ⟨q, hq, hq0, hqb⟩ := point_between hY0 hY hb n
  have h := (mul_holds hp hq).1
  have c1 : p * q ≤ a * q := OrderedFieldFacts.mul_le_mul_of_nonneg_right hpa hq0
  have c2 : a * q ≤ a * b := OrderedFieldFacts.mul_le_mul_of_nonneg_left hqb ha
  exact OrderedFieldFacts.le_trans h (OrderedFieldFacts.le_trans c1 c2)

/-! ## Boxes under 1/x -/

-- `slope_const` (The area under a flat line at height c over [a, b] is c · (b − a)): same statement as `Moves.Limits.ChainRule.slope_const`, kept there (one proof per fact, Dec 17, 2026).

theorem leftSum_const (c a b : α) (n : Nat) : leftSum (fun _ => c) a b n = c * (b - a) := by
  unfold leftSum
  rw [rsum_const, ← boxWidth_mul_count a b n]; constructive_ring

end Generic

theorem area_const_equal {a b : Rat} (hab : a ≤ b) (c : Rat) :
    areaUnder (fun _ => c) a b 0 hab OrderedFieldFacts.le_refl (Moves.Limits.ChainRule.slope_const c a b) ≈ ofRat (c * (b - a)) := by
  rw [equal_ofRat_iff]; intro n
  rw [← leftSum_const c a b n]; exact area_holds_leftSum hab OrderedFieldFacts.le_refl (Moves.Limits.ChainRule.slope_const c a b) n

/-- **yield log rise between inner and outer box areas** (shortcut, query level).

    Layman's: on [a, b] the curve 1/x sits between the heights 1/b and 1/a, so the area under it, which is
    log b − log a, is at least the inner box (b − a)/b and at most the outer box (b − a)/a.

    Formal: for fractions 0 < a ≤ b, (b − a)·b⁻¹ ≤ log b − log a ≤ (b − a)·a⁻¹, by area monotone in the curve against
    the flat curves 1/b and 1/a and the area log (page 9.2.5.4.31). Familiar names: 1 − 1/x ≤ log x ≤ x − 1 at
    x = b/a. Mathlib: `Real.one_sub_inv_le_log_of_pos`, `Real.log_le_sub_one_of_pos`.
    Was: yield log rise between inner and outer boxes (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_log_rise_between_inner_and_outer_box_areas {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    ofRat ((b - a) * b⁻¹) ≤ sub (log b (by constructive_linarith)) (log a ha) ∧
      sub (log b (by constructive_linarith)) (log a ha) ≤ ofRat ((b - a) * a⁻¹) := by
  have hb : 0 < b := by constructive_linarith
  have hA := yield_area_under_reciprocal_equal_log_rise ha hab
  have hai := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound ha)
  have hbi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hb)
  have lo := yield_area_monotone_in_curve_of_fraction_curves hab OrderedFieldFacts.le_refl (inv_slope_nonneg ha) (Moves.Limits.ChainRule.slope_const b⁻¹ a b) (slope_inv ha)
    (fun x hx hxb => ToInfinity.inv_le_inv_of_le (by constructive_linarith) hxb)
  have hi := yield_area_monotone_in_curve_of_fraction_curves hab (inv_slope_nonneg ha) OrderedFieldFacts.le_refl (slope_inv ha) (Moves.Limits.ChainRule.slope_const a⁻¹ a b)
    (fun x hx _ => ToInfinity.inv_le_inv_of_le ha hx)
  have c1 : areaUnder (fun _ => b⁻¹) a b 0 hab OrderedFieldFacts.le_refl (Moves.Limits.ChainRule.slope_const b⁻¹ a b) ≈ ofRat ((b - a) * b⁻¹) := by
    rw [show (b - a) * b⁻¹ = b⁻¹ * (b - a) by constructive_ring]; exact area_const_equal hab b⁻¹
  have c2 : areaUnder (fun _ => a⁻¹) a b 0 hab OrderedFieldFacts.le_refl (Moves.Limits.ChainRule.slope_const a⁻¹ a b) ≈ ofRat ((b - a) * a⁻¹) := by
    rw [show (b - a) * a⁻¹ = a⁻¹ * (b - a) by constructive_ring]; exact area_const_equal hab a⁻¹
  exact ⟨le_of_equal_le c1 hA lo, le_of_equal_le hA c2 hi⟩

/-! ## Bracket bookkeeping -/

theorem log_congr_eq {y y' : Rat} (h : y = y') (hy : 0 < y) (hy' : 0 < y') : log y hy ≈ log y' hy' := by
  subst h; exact equal_refl _

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem add_sub_equal (X Y : Bracket α) : add X (sub Y X) ≈ Y :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨Y.lo n, by
      have := add_holds (holds_lo X n) (sub_holds (holds_lo Y n) (holds_lo X n))
      rw [show X.lo n + (Y.lo n - X.lo n) = Y.lo n by constructive_ring] at this; exact this, holds_lo Y n⟩

end Generic

/-- e^(log 1) = 1. -/
theorem exp_log_one : expOfNumber (log (1 : Rat) (by decide)) ≈ ofRat (1 : Rat) :=
  equal_trans (expOfNumber_congr (BracketConstructiveReals.BracketConstructiveReal.exact log_one_equal_zero)) expOfNumber_zero_equal_one

/-! ## The telescope on [1, y] -/

section TelescopeGeneric
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

variable {y : α} {N : Nat}

/-- The cut points P_j = 1 + j · Δ, Δ = (y − 1)/N. -/
def cutPoint (y : α) (N j : Nat) : α := 1 + (j : α) * ((y - 1) * (N : α)⁻¹)

theorem step_nonneg (hy : 1 ≤ y) (N : Nat) : 0 ≤ (y - 1) * (N : α)⁻¹ :=
  OrderedFieldFacts.mul_nonneg (by constructive_linarith)
    (OrderedFieldFacts.inv_nonneg_of_nonneg OrderedFieldFacts.natCast_nonneg)

theorem one_le_cutPoint (hy : 1 ≤ y) (N j : Nat) : 1 ≤ cutPoint y N j := by
  have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.natCast_nonneg (a := j) (α := α)) (step_nonneg hy N)
  unfold cutPoint; constructive_linarith

theorem cutPoint_pos (hy : 1 ≤ y) (N j : Nat) : 0 < cutPoint y N j := by
  have := one_le_cutPoint hy N j; constructive_linarith

theorem cutPoint_succ (y : α) (N j : Nat) :
    cutPoint y N (j + 1) = cutPoint y N j + (y - 1) * (N : α)⁻¹ := by
  unfold cutPoint; rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; constructive_ring

theorem cutPoint_zero (y : α) (N : Nat) : cutPoint y N 0 = 1 := by
  unfold cutPoint; rw [Semiring.natCast_zero]; constructive_ring

theorem cutPoint_last (y : α) {N : Nat} (hN : 0 < N) : cutPoint y N N = y := by
  have : (N : α) * (N : α)⁻¹ = 1 :=
    OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.natCast_ne_zero (Nat.ne_of_gt hN))
  unfold cutPoint
  rw [show (N : α) * ((y - 1) * (N : α)⁻¹) = (y - 1) * ((N : α) * (N : α)⁻¹) by constructive_ring, this]
  constructive_ring

end TelescopeGeneric

section Telescope

variable {y : Rat} {N : Nat}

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
    (show cutPoint y N j ≤ cutPoint y N (j + 1) by have := step_nonneg hy N; constructive_linarith)
  rw [show cutPoint y N (j + 1) - cutPoint y N j = (y - 1) * (N : Rat)⁻¹ by constructive_linarith] at h
  exact h

/-- The products telescope from below: e^(log P_j) ≥ P_(j+1)/P_1. -/
theorem expLogAt_floor (hy : 1 ≤ y) (N : Nat) :
    ∀ j, ofRat (cutPoint y N (j + 1) * (cutPoint y N 1)⁻¹) ≤ expLogAt hy N j
  | 0 => by
    have e : cutPoint y N 1 * (cutPoint y N 1)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt (cutPoint_pos hy N 1))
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
    have hm := Moves.Limits.NegativePowers.ofRat_mul_le ha (by constructive_linarith) ih hE
    have e1 : cutPoint y N (j + 1) * (cutPoint y N (j + 1))⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hP)
    have hs := cutPoint_succ y N (j + 1)
    have e : cutPoint y N (j + 1) * (cutPoint y N 1)⁻¹ * (1 + (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1))⁻¹)
        = cutPoint y N (j + 1 + 1) * (cutPoint y N 1)⁻¹ := by
      rw [hs]
      have : cutPoint y N (j + 1) * (1 + (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1))⁻¹)
          = cutPoint y N (j + 1) + (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1) * (cutPoint y N (j + 1))⁻¹) := by
        constructive_ring
      rw [e1, OrderedFieldFacts.mul_one] at this
      rw [show cutPoint y N (j + 1) * (cutPoint y N 1)⁻¹ * (1 + (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1))⁻¹) =
        (cutPoint y N 1)⁻¹ * (cutPoint y N (j + 1) * (1 + (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1))⁻¹)) by
          constructive_ring, this]
      constructive_ring
    rw [e] at hm
    exact le_of_equal_le (equal_refl _) (equal_symm (expLogAt_succ hy N (j + 1 - 1))) hm

/-- The products telescope from above: e^(log P_j) ≤ (P_j − Δ)/(1 − Δ), for a step Δ < 1. -/
theorem expLogAt_ceiling (hy : 1 ≤ y) (N : Nat) (hd1 : (y - 1) * (N : Rat)⁻¹ < 1) :
    ∀ j, expLogAt hy N j ≤ ofRat ((cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹)
  | 0 => by
    have e : (cutPoint y N 0 - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ = 1 := by
      rw [cutPoint_zero]
      exact yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    rw [e]; exact le_of_equal_le (equal_symm (expLogAt_zero hy N)) (equal_refl _) (le_refl _)
  | j + 1 => by
    have ih := expLogAt_ceiling hy N hd1 j
    have hd := step_nonneg hy N
    have hP1 := one_le_cutPoint hy N j
    have hP := cutPoint_pos hy N j
    have hPi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hP)
    have hPi1 : (cutPoint y N j)⁻¹ ≤ 1 := by
      have := OrderedFieldFacts.inv_le_inv_of_le OrderedFieldFacts.zero_lt_one hP1
      rwa [OrderedFieldFacts.inv_one] at this
    -- the rise D_j: between 0 and u = Δ / P_j < 1
    obtain ⟨rlo, rhi⟩ := rise_between hy N j
    have hQ := cutPoint_pos hy N (j + 1)
    have hQi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hQ)
    have hc0 : 0 ≤ (y - 1) * (N : Rat)⁻¹ * (cutPoint y N (j + 1))⁻¹ :=
      yield_product_keeps_sign_above_zero .weak hd hQi
    have h0 := le_trans (ofRat_le_ofRat hc0) rlo
    have hu0 : 0 ≤ (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j)⁻¹ := yield_product_keeps_sign_above_zero .weak hd hPi
    have hu1 : (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j)⁻¹ < 1 := by
      have : (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j)⁻¹ ≤ (y - 1) * (N : Rat)⁻¹ * 1 :=
        OrderedFieldFacts.mul_le_mul_of_nonneg_left hPi1 hd
      constructive_linarith
    have hgap : 0 < cutPoint y N j - (y - 1) * (N : Rat)⁻¹ := by constructive_linarith
    have eP : cutPoint y N j * (cutPoint y N j)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hP)
    have eG : (cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹ = 1 :=
      yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hgap)
    have hc : 1 ≤ cutPoint y N j * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹ *
        (1 - (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j)⁻¹) := by
      have : cutPoint y N j * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹ *
          (1 - (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j)⁻¹)
          = (cutPoint y N j - (y - 1) * (N : Rat)⁻¹ * (cutPoint y N j * (cutPoint y N j)⁻¹)) *
            (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹ := by constructive_ring
      rw [this, eP, OrderedFieldFacts.mul_one, eG]; exact OrderedFieldFacts.le_refl
    have hE := expOfNumber_le_ofRat h0 rhi hu0 hu1 hc
    -- both factors are at or above 0
    have hG0 : ofRat (0 : Rat) ≤ expLogAt hy N j := by
      have hf := expLogAt_floor hy N j
      have h1i := yield_inverse_keeps_sign_above_zero .weak
        (yield_weak_bound_from_strict_bound (cutPoint_pos hy N 1))
      exact le_trans (ofRat_le_ofRat (yield_product_keeps_sign_above_zero .weak
        (yield_weak_bound_from_strict_bound (cutPoint_pos hy N (j + 1))) h1i)) hf
    have hE0 : ofRat (0 : Rat) ≤ expRiseAt hy N j :=
      le_trans (ofRat_le_ofRat (show (0 : Rat) ≤ 1 + 0 by decide +kernel)) (ofRat_one_add_le_expOfNumber OrderedFieldFacts.le_refl h0)
    have h1d : 0 < 1 - (y - 1) * (N : Rat)⁻¹ := by constructive_linarith
    have h1di := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound h1d)
    have hgi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound hgap)
    have ha : 0 ≤ (cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ :=
      yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hgap) h1di
    have hb : 0 ≤ cutPoint y N j * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹ :=
      yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hP) hgi
    have hm := mul_ceiling hG0 hE0 ih hE ha hb
    have hs := cutPoint_succ y N j
    have e : (cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ *
        (cutPoint y N j * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹)
        = (cutPoint y N (j + 1) - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ := by
      have : (cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ *
          (cutPoint y N j * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹)
          = cutPoint y N j * ((cutPoint y N j - (y - 1) * (N : Rat)⁻¹) * (cutPoint y N j - (y - 1) * (N : Rat)⁻¹)⁻¹) *
            (1 - (y - 1) * (N : Rat)⁻¹)⁻¹ := by constructive_ring
      rw [this, eG, OrderedFieldFacts.mul_one, hs]; constructive_ring
    rw [e] at hm
    exact le_of_equal_le (equal_symm (expLogAt_succ hy N j)) (equal_refl _) hm

/-- At the last cut: (y + Δ)/(1 + Δ) ≤ e^(log y) ≤ (y − Δ)/(1 − Δ). -/
theorem expLog_between (hy : 1 ≤ y) (hN : 0 < N) (hd1 : (y - 1) * (N : Rat)⁻¹ < 1) :
    ofRat ((y + (y - 1) * (N : Rat)⁻¹) * (1 + (y - 1) * (N : Rat)⁻¹)⁻¹) ≤ expOfNumber (log y (by constructive_linarith)) ∧
      expOfNumber (log y (by constructive_linarith)) ≤ ofRat ((y - (y - 1) * (N : Rat)⁻¹) * (1 - (y - 1) * (N : Rat)⁻¹)⁻¹) := by
  have hc : expLogAt hy N N ≈ expOfNumber (log y (by constructive_linarith)) :=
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

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem le_of_le_add_every {a b : α} (h : ∀ δ : α, 0 < δ → a ≤ b + δ) : a ≤ b := by
  apply OrderedFieldFacts.le_of_lt_imp_false; intro hc
  have := h ((a - b) / 2) (by constructive_linarith); constructive_linarith

/-- Enough steps make Δ ≤ 1/2 and 2Δ(y − 1) ≤ δ. -/
theorem enough_steps {y δ : α} (hy : 1 ≤ y) (hδ : 0 < δ) :
    ∃ N : Nat, 0 < N ∧ 2 * ((y - 1) * (N : α)⁻¹) ≤ 1 ∧ 2 * ((y - 1) * (N : α)⁻¹) * (y - 1) ≤ δ := by
  obtain ⟨A, hAdef⟩ : ∃ A : α, A = 2 * (y - 1) * (y - 1) * δ⁻¹ + 2 * (y - 1) := ⟨_, rfl⟩
  refine ⟨OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove A + 1, Nat.succ_pos _, ?_⟩
  have hA := OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove A
  have hNA : A + 1 ≤ ((OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove A + 1 : Nat) : α) := by
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; constructive_linarith
  generalize ((OrderedFieldFacts.WholeNumbersUnbounded.wholeAbove A + 1 : Nat) : α) = M at hNA ⊢
  have hδi := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hδ)
  have hsq : 0 ≤ 2 * (y - 1) * (y - 1) :=
    OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
  have hq : 0 ≤ 2 * (y - 1) * (y - 1) * δ⁻¹ := OrderedFieldFacts.mul_nonneg hsq hδi
  have hM : 0 < M := by constructive_linarith
  have hMi := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos hM)
  have eM : M * M⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel M (OrderedFieldFacts.ne_of_gt hM)
  have eδ : δ * δ⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel δ (OrderedFieldFacts.ne_of_gt hδ)
  constructor
  · have h1 : 2 * (y - 1) ≤ M := by constructive_linarith
    have : 2 * (y - 1) * M⁻¹ ≤ M * M⁻¹ := OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 hMi
    constructive_linarith
  · have h2 : 2 * (y - 1) * (y - 1) * δ⁻¹ ≤ M := by constructive_linarith
    have a : δ * (2 * (y - 1) * (y - 1) * δ⁻¹) ≤ δ * M :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_left h2 (OrderedFieldFacts.le_of_lt hδ)
    have a' : 2 * (y - 1) * (y - 1) ≤ δ * M := by
      have : δ * (2 * (y - 1) * (y - 1) * δ⁻¹) = 2 * (y - 1) * (y - 1) * (δ * δ⁻¹) := by constructive_ring
      rw [this, eδ, OrderedFieldFacts.mul_one] at a; exact a
    have b : 2 * (y - 1) * (y - 1) * M⁻¹ ≤ δ * M * M⁻¹ := OrderedFieldFacts.mul_le_mul_of_nonneg_right a' hMi
    rw [OrderedFieldFacts.mul_assoc δ M, eM, OrderedFieldFacts.mul_one] at b
    constructive_linarith

end Generic

/-- e^(log y) = y for every fraction y ≥ 1. -/
theorem expLog_equal_of_one_le {y : Rat} (hy : 1 ≤ y) : expOfNumber (log y (by constructive_linarith)) ≈ ofRat y := by
  rw [equal_ofRat_iff]; intro n; constructor
  · apply le_of_le_add_every; intro δ hδ
    obtain ⟨N, hN, hd2, hdδ⟩ := enough_steps hy hδ
    have hd := step_nonneg hy N
    have hu := (expLog_between hy hN (by constructive_linarith)).2 n
    simp only [ofRat] at hu
    -- (y − Δ)/(1 − Δ) ≤ y + 2Δ(y − 1) ≤ y + δ
    generalize (y - 1) * (N : Rat)⁻¹ = d at hu hd2 hdδ hd
    have h1d : 0 < 1 - d := by constructive_linarith
    have hi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound h1d)
    have e : (1 - d) * (1 - d)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt h1d)
    have hp : 0 ≤ d * (y - 1) * (1 - 2 * d) :=
      OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg hd (by constructive_linarith)) (by constructive_linarith)
    have hU : y - d ≤ (y + 2 * d * (y - 1)) * (1 - d) := by constructive_linarith
    have a : (y - d) * (1 - d)⁻¹ ≤ (y + 2 * d * (y - 1)) * (1 - d) * (1 - d)⁻¹ :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_right hU hi
    have : (y + 2 * d * (y - 1)) * (1 - d) * (1 - d)⁻¹ = y + 2 * d * (y - 1) := by
      rw [OrderedFieldFacts.mul_assoc, e, OrderedFieldFacts.mul_one]
    rw [this] at a
    constructive_linarith
  · have : ∀ δ : Rat, 0 < δ → y - δ ≤ (expOfNumber (log y (by constructive_linarith))).hi n := by
      intro δ hδ
      obtain ⟨N, hN, hd2, hdδ⟩ := enough_steps hy hδ
      have hd := step_nonneg hy N
      have hl := (expLog_between hy hN (by constructive_linarith)).1 n
      simp only [ofRat] at hl
      generalize (y - 1) * (N : Rat)⁻¹ = d at hl hd2 hdδ hd
      have h1d : 0 < 1 + d := by constructive_linarith
      have hi := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound h1d)
      have e : (1 + d) * (1 + d)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt h1d)
      have hp : 0 ≤ d * d * (y - 1) :=
        OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg hd hd) (by constructive_linarith)
      have hL : (y - d * (y - 1)) * (1 + d) ≤ y + d := by constructive_linarith
      have a : (y - d * (y - 1)) * (1 + d) * (1 + d)⁻¹ ≤ (y + d) * (1 + d)⁻¹ :=
        OrderedFieldFacts.mul_le_mul_of_nonneg_right hL hi
      have : (y - d * (y - 1)) * (1 + d) * (1 + d)⁻¹ = y - d * (y - 1) := by
        rw [OrderedFieldFacts.mul_assoc, e, OrderedFieldFacts.mul_one]
      rw [this] at a
      have hdy : 0 ≤ d * (y - 1) := OrderedFieldFacts.mul_nonneg hd (by constructive_linarith)
      constructive_linarith
    apply le_of_le_add_every; intro δ hδ
    have := this δ hδ; constructive_linarith

/-! ## Every t > 0 -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- Multiplying by a fraction undoes multiplying by its inverse: a number V with B · V = 1 is 1/B. -/
theorem equal_inv_of_mul_equal_one {V : Bracket α} {B : α} (hB : B ≠ 0) (h : mul (ofRat B) V ≈ ofRat (1 : α)) :
    V ≈ ofRat B⁻¹ := by
  have eB : B * B⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ hB
  have h1 : ofRat (1 : α) ≈ mul (ofRat B) (ofRat B⁻¹) := by
    have := mul_ofRat_equal B B⁻¹; rw [eB] at this; exact equal_symm this
  refine equal_trans (equal_symm (mul_one V)) ?_
  refine equal_trans (mul_congr (equal_refl V) h1) ?_
  refine equal_trans (equal_symm (mul_assoc _ _ _)) ?_
  refine equal_trans (mul_congr (mul_comm V (ofRat B)) (equal_refl _)) ?_
  refine equal_trans (mul_congr h (equal_refl _)) ?_
  have := mul_ofRat_equal 1 B⁻¹
  rw [OrderedFieldFacts.one_mul] at this; exact this

end Generic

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
  have hti : 0 ≤ t⁻¹ := yield_inverse_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound ht)
  have et : t * t⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt ht)
  have hA : 1 ≤ t + 1 := by constructive_linarith
  have hB : 1 ≤ 1 + t⁻¹ := by constructive_linarith
  have hBp : 0 < 1 + t⁻¹ := by constructive_linarith
  have hBi := yield_inverse_keeps_sign_above_zero .strict hBp
  have eB : (1 + t⁻¹) * (1 + t⁻¹)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (OrderedFieldFacts.ne_of_gt hBp)
  have ht' : (t + 1) * (1 + t⁻¹)⁻¹ = t := by
    have : t + 1 = t * (1 + t⁻¹) := by constructive_linarith
    rw [this, OrderedFieldFacts.mul_assoc, eB, OrderedFieldFacts.mul_one]
  -- log t = log A + log (1/B)
  have hlog : log t ht ≈ add (log (t + 1) (by constructive_linarith)) (log (1 + t⁻¹)⁻¹ hBi) :=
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
  have hEBi := equal_inv_of_mul_equal_one (OrderedFieldFacts.ne_of_gt hBp) hone
  refine equal_trans hexp (equal_trans (mul_congr hEA hEBi) ?_)
  have := mul_ofRat_equal (t + 1) (1 + t⁻¹)⁻¹
  rw [ht'] at this; exact this

/-- t to the power 1 is t: the power of a number (page 9.2.5.4.30) agrees with t itself. Mathlib: `Real.rpow_one`. -/
theorem powOfNumber_one_equal {t : Rat} (ht : 0 < t) : powOfNumber t ht (ofRat (1 : Rat)) ≈ ofRat t :=
  equal_trans (expOfNumber_congr (equal_trans (mul_comm _ _) (mul_one _))) (yield_exp_of_log_of_fraction_equal_same_fraction ht)

end Moves.Limits.ExpOfLog
