/-
  0.9 Fractions underneath: what stays exact and what becomes a limit
  ===================================================================

  Companion: topics/0__trunk/0_9__fractions-underneath/README.md and checks.py. Core Lean 4.37.0-rc1 only
  (no mathlib), no `sorry`. Every number is a whole number or a fraction (`Rat`); no real number is used.

  The goal (Dec 8, 2026): correct the smoothness assumption. The plan is a finite or rational core, with real-number (smooth)
  models proved as its limit; the working conjecture is that space is grainy underneath, so smoothness is not assumed.

  What this file shows, on fractions alone:
    A. Turns. Turns of a cell (value pairs c² + s² = 1) with fraction parts close under multiplication
       (`turn_closed`), and every fraction t gives one, with sine sp t = 2t/(1 + t²) (`turn_param`).
    B. Boosts. A change to a moving frame with fraction parts (g² − h² = 1) closes under composition
       (`boost_closed`), keeps t² − x² (`boost_keeps_interval`), comes from any fraction half-speed t
       (`boost_param`) with speed sp t (`boost_speed`), and half-speeds compose by velocity addition, the
       operation at its wall (`boost_half`). So the relativity principle holds exactly on fractions.
    C. The limit. Exact fraction boosts and turns come within 2/N of every speed and every sine, for every N
       (`boosts_dense`, by a discrete intermediate-value step `ivt` and the bounds `sp_mono`, `sp_lip`).
    D. Only limits. Some smooth values are never exact on fractions: a boost at half light speed
       (`half_speed_not_exact`), an eighth of a turn (`eighth_turn_not_exact`) and Tsirelson's 2√2
       (`tsirelson_not_exact`), all from "no fraction squares to 2 or 3" (`no_fraction_root2`, `no_fraction_root3`, by descent
       `no_int_root_of_dvd_sq`), on our own fractions (page 9.2.5.7).
    E. The exponential. n unit steps of the operation at dial 1/n have weight low n = (1 + 1/n)^n
       (`low_is_steps`, `steps_weight`). These rise, their partners up n = (1 + 1/n)^(n+1) fall, every low sits
       below every up, and the gap at n is at most 4/n (`e_trapped`, by Bernoulli's inequality `bernoulli`). So e
       is the one point the fraction intervals close on; no fraction need equal it.
    F. Fourier. C109's transform is proved over any commutative ring (FourierBridge), so it is exact on
       fractions (`fourier_exact`). A discrete transform with fraction parts needs a fraction turn of that
       period: the quarter turn works (`quarter_turn_period`), the third and sixth turns do not
       (`third_turn_not_exact`, `sixth_turn_not_exact`), nor the eighth (D). The smooth waves are limits,
       through C.

  Known vs new: rational points on the circle and hyperbola (Diophantus; the half-angle substitution), the
  rational Lorentz group and its density, the irrationality of √2 and √3, Bernoulli's inequality and the
  monotone squeeze of (1 + 1/n)^n are classical. Ours: reading them as the fraction core of axioms 2, 6
  and 7, with the smooth statements as their limit.
-/

import FusedAlgebra.Topics.Lean_7_2_11__FourierBridge
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5_3_13__GolfYoung
import FusedAlgebra.Foundations.Lean_9_2_5_4_29__GammaTFormToInfinity
import FusedAlgebra.Foundations.Lean_9_2_5_4_38__SwapOrder
import FusedAlgebra.Topics.Lean_0_1_6__OsgoodInverse
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts

namespace FractionCore

-- `sq_nonneg` (A fraction times itself is never negative): same statement as `OrderedFieldFacts.mul_self_nonneg`, kept there (one proof per fact, Dec 17, 2026).

open Lean.Grind

section OrderedField
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
open OrderedFieldFacts (div_def mul_inv_cancel)

/-! ## A. Turns with fraction parts -/

/-- Multiplying two turns (c, s): complex multiplication. -/
def tmul (x y : α × α) : α × α := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
/-- Turns with fraction parts close under multiplication. -/
theorem turn_closed (x y : α × α) (hx : x.1 * x.1 + x.2 * x.2 = 1) (hy : y.1 * y.1 + y.2 * y.2 = 1) :
    (tmul x y).1 * (tmul x y).1 + (tmul x y).2 * (tmul x y).2 = 1 := by
  simp only [tmul]
  have : (x.1 * y.1 - x.2 * y.2) * (x.1 * y.1 - x.2 * y.2) + (x.1 * y.2 + x.2 * y.1) * (x.1 * y.2 + x.2 * y.1)
      = (x.1 * x.1 + x.2 * x.2) * (y.1 * y.1 + y.2 * y.2) := by constructive_ring
  rw [this, hx, hy, OrderedFieldFacts.mul_one]
/-- Every fraction t gives a turn with fraction parts (the half-angle substitution). -/
theorem turn_param (t : α) :
    ((1 - t * t) / (1 + t * t)) * ((1 - t * t) / (1 + t * t)) + (2 * t / (1 + t * t)) * (2 * t / (1 + t * t)) = 1 := by
  have h : 1 + t * t ≠ 0 := OrderedFieldFacts.ne_of_gt (Moves.Limits.SwapOrder.col_c_pos t)
  simp only [div_def]
  calc _ = ((1 + t * t) * (1 + t * t)⁻¹) * ((1 + t * t) * (1 + t * t)⁻¹) := by constructive_ring
    _ = 1 := by rw [mul_inv_cancel _ h]; constructive_ring

/-! ## B. Boosts with fraction parts -/

/-- Composing two changes of moving frame (g, h), g² − h² = 1. -/
def bmul (x y : α × α) : α × α := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
/-- Boosts with fraction parts close under composition. -/
theorem boost_closed (x y : α × α) (hx : x.1 * x.1 - x.2 * x.2 = 1) (hy : y.1 * y.1 - y.2 * y.2 = 1) :
    (bmul x y).1 * (bmul x y).1 - (bmul x y).2 * (bmul x y).2 = 1 := by
  simp only [bmul]
  have : (x.1 * y.1 + x.2 * y.2) * (x.1 * y.1 + x.2 * y.2) - (x.1 * y.2 + x.2 * y.1) * (x.1 * y.2 + x.2 * y.1)
      = (x.1 * x.1 - x.2 * x.2) * (y.1 * y.1 - y.2 * y.2) := by constructive_ring
  rw [this, hx, hy, OrderedFieldFacts.mul_one]

/-- A boost keeps t² − x² for every event (t, x) with fraction coordinates. -/
theorem boost_keeps_interval (g h t x : α) (hb : g * g - h * h = 1) :
    (g * t + h * x) * (g * t + h * x) - (h * t + g * x) * (h * t + g * x) = t * t - x * x := by
  have : (g * t + h * x) * (g * t + h * x) - (h * t + g * x) * (h * t + g * x) = (g * g - h * h) * (t * t - x * x) := by
    constructive_ring
  rw [this, hb, OrderedFieldFacts.one_mul]

/-- 1 − t² is not zero when t² ≠ 1. -/
private theorem one_sub_ne {t : α} (h : t * t ≠ 1) : 1 - t * t ≠ 0 := fun e =>
  h (Std.le_antisymm (by constructive_linarith) (by constructive_linarith))

/-- Every fraction half-speed t (t² ≠ 1) gives a boost with fraction parts. -/
theorem boost_param (t : α) (h : t * t ≠ 1) :
    ((1 + t * t) / (1 - t * t)) * ((1 + t * t) / (1 - t * t)) - (2 * t / (1 - t * t)) * (2 * t / (1 - t * t)) = 1 := by
  have h' := one_sub_ne h
  simp only [div_def]
  calc _ = ((1 - t * t) * (1 - t * t)⁻¹) * ((1 - t * t) * (1 - t * t)⁻¹) := by constructive_ring
    _ = 1 := by rw [mul_inv_cancel _ h']; constructive_ring
/-- The speed h/g of that boost is sp t = 2t/(1 + t²). -/
theorem boost_speed (t : α) (h : t * t ≠ 1) :
    (2 * t / (1 - t * t)) / ((1 + t * t) / (1 - t * t)) = 2 * t / (1 + t * t) := by
  have h1 := one_sub_ne h
  have h2 : 1 + t * t ≠ 0 := OrderedFieldFacts.ne_of_gt (Moves.Limits.SwapOrder.col_c_pos t)
  have hY : (1 + t * t) / (1 - t * t) ≠ 0 := by
    rw [div_def]; exact OrderedFieldFacts.mul_ne_zero h2 (OrderedFieldFacts.inv_ne_zero h1)
  apply OrderedFieldFacts.div_eq_of_eq_mul hY
  simp only [div_def]
  calc 2 * t * (1 - t * t)⁻¹ = 2 * t * (1 - t * t)⁻¹ * ((1 + t * t) * (1 + t * t)⁻¹) := by
        rw [mul_inv_cancel _ h2]; constructive_ring
    _ = _ := by constructive_ring

/-- Half-speeds compose by velocity addition, u = (s + t)/(1 + s·t), the operation at its wall. -/
theorem boost_half (s t : α) (hs : s * s ≠ 1) (ht : t * t ≠ 1) (hst : 1 + s * t ≠ 0) :
    let u := (s + t) / (1 + s * t)
    bmul ((1 + s * s) / (1 - s * s), 2 * s / (1 - s * s)) ((1 + t * t) / (1 - t * t), 2 * t / (1 - t * t))
      = ((1 + u * u) / (1 - u * u), 2 * u / (1 - u * u)) := by
  intro u
  have ha := one_sub_ne hs
  have hb := one_sub_ne ht
  have hcc : (1 + s * t) * (1 + s * t)⁻¹ = 1 := mul_inv_cancel _ hst
  -- 1 − u² = (1 − s²)(1 − t²)/(1 + st)²
  have hu : 1 - u * u = (1 - s * s) * (1 - t * t) * ((1 + s * t)⁻¹ * (1 + s * t)⁻¹) := by
    simp only [u, div_def]
    calc 1 - (s + t) * (1 + s * t)⁻¹ * ((s + t) * (1 + s * t)⁻¹)
        = ((1 + s * t) * (1 + s * t)⁻¹) * ((1 + s * t) * (1 + s * t)⁻¹)
          - (s + t) * (1 + s * t)⁻¹ * ((s + t) * (1 + s * t)⁻¹) := by rw [hcc]; constructive_ring
      _ = _ := by constructive_ring
  have hui : (1 - u * u)⁻¹ = (1 - s * s)⁻¹ * (1 - t * t)⁻¹ * ((1 + s * t) * (1 + s * t)) := by
    rw [hu, OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_mul_rev,
      OrderedFieldFacts.inv_inv]
    constructive_ring
  simp only [bmul, Prod.mk.injEq]
  constructor
  · rw [div_def (1 + u * u), hui]
    simp only [u, div_def]
    calc (1 + s * s) * (1 - s * s)⁻¹ * ((1 + t * t) * (1 - t * t)⁻¹) + 2 * s * (1 - s * s)⁻¹ * (2 * t * (1 - t * t)⁻¹)
        = ((1 + s * t) * (1 + s * t) + (s + t) * (s + t) * (((1 + s * t) * (1 + s * t)⁻¹)
            * ((1 + s * t) * (1 + s * t)⁻¹))) * ((1 - s * s)⁻¹ * (1 - t * t)⁻¹) := by rw [hcc]; constructive_ring
      _ = _ := by constructive_ring
  · rw [div_def (2 * u), hui]
    simp only [u, div_def]
    calc (1 + s * s) * (1 - s * s)⁻¹ * (2 * t * (1 - t * t)⁻¹) + 2 * s * (1 - s * s)⁻¹ * ((1 + t * t) * (1 - t * t)⁻¹)
        = 2 * (s + t) * (1 + s * t) * ((1 + s * t) * (1 + s * t)⁻¹) * ((1 - s * s)⁻¹ * (1 - t * t)⁻¹) := by
          rw [hcc]; constructive_ring
      _ = _ := by constructive_ring

/-! ## C. The limit: exact fraction boosts and turns come within 2/N of every speed -/

/-- The speed of half-speed t, and the sine of the turn with half-angle tangent t. -/
def sp (t : α) : α := 2 * t / (1 + t * t)
-- `den_pos` (1 + x² is positive): same statement as `Moves.Limits.SwapOrder.col_c_pos`, kept there (one proof per fact, Dec 17, 2026).
/-- The gap between two speeds. -/
theorem sp_diff (x y : α) : sp y - sp x = 2 * (y - x) * (1 - x * y) / ((1 + x * x) * (1 + y * y)) := by
  have hx := OrderedFieldFacts.ne_of_gt (Moves.Limits.SwapOrder.col_c_pos x)
  have hy := OrderedFieldFacts.ne_of_gt (Moves.Limits.SwapOrder.col_c_pos y)
  have hxx := mul_inv_cancel _ hx; have hyy := mul_inv_cancel _ hy
  simp only [sp, div_def, OrderedFieldFacts.inv_mul_rev]
  calc 2 * y * (1 + y * y)⁻¹ - 2 * x * (1 + x * x)⁻¹
      = 2 * y * (1 + y * y)⁻¹ * ((1 + x * x) * (1 + x * x)⁻¹) - 2 * x * (1 + x * x)⁻¹ * ((1 + y * y) * (1 + y * y)⁻¹) := by
        rw [hxx, hyy]; constructive_ring
    _ = _ := by constructive_ring
-- `div_le_of` (a ≤ c·D gives a/D ≤ c for positive D) and `le_div_of` (c·D ≤ a gives c ≤ a/D for positive D): same
-- statements as `OrderedFieldFacts.div_le_of_le_mul` and `OrderedFieldFacts.le_div_of_mul_le`, kept there
-- (one proof per fact, Dec 25, 2026).
/-- Speed grows with half-speed on [0, 1]. -/
theorem sp_mono (x y : α) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : sp x ≤ sp y := by
  have hD : 0 < (1 + x * x) * (1 + y * y) := OrderedFieldFacts.mul_pos (Moves.Limits.SwapOrder.col_c_pos x) (Moves.Limits.SwapOrder.col_c_pos y)
  have hxy1 : x * y ≤ 1 := by
    have h1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hy hx
    rw [OrderedFieldFacts.mul_one] at h1
    constructive_linarith
  have h2 : (0 : α) ≤ 2 * (y - x) := by constructive_linarith
  have h3 : (0 : α) ≤ 1 - x * y := by constructive_linarith
  have hN : 0 ≤ 2 * (y - x) * (1 - x * y) := OrderedFieldFacts.mul_nonneg h2 h3
  have h4 : 0 ≤ 2 * (y - x) * (1 - x * y) / ((1 + x * x) * (1 + y * y)) :=
    OrderedFieldFacts.le_div_of_mul_le hD (by rw [OrderedFieldFacts.zero_mul]; exact hN)
  rw [← sp_diff] at h4; constructive_linarith
/-- Speed grows at most twice as fast as half-speed on [0, 1]. -/
theorem sp_lip (x y : α) (hx : 0 ≤ x) (hxy : x ≤ y) (_hy : y ≤ 1) : sp y - sp x ≤ 2 * (y - x) := by
  have hD : 0 < (1 + x * x) * (1 + y * y) := OrderedFieldFacts.mul_pos (Moves.Limits.SwapOrder.col_c_pos x) (Moves.Limits.SwapOrder.col_c_pos y)
  have hxy0 : 0 ≤ x * y := OrderedFieldFacts.mul_nonneg hx (by constructive_linarith)
  have hD1 : 1 ≤ (1 + x * x) * (1 + y * y) := by
    have := OrderedFieldFacts.mul_self_nonneg x; have := OrderedFieldFacts.mul_self_nonneg y; have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_self_nonneg x) (OrderedFieldFacts.mul_self_nonneg y); constructive_linarith
  have h2 : 0 ≤ 2 * (y - x) := by constructive_linarith
  have key : 2 * (y - x) * (1 - x * y) ≤ 2 * (y - x) * ((1 + x * x) * (1 + y * y)) := by
    apply OrderedFieldFacts.mul_le_mul_of_nonneg_left _ h2; constructive_linarith
  rw [sp_diff]; exact OrderedFieldFacts.div_le_of_le_mul hD key
/-- A discrete intermediate-value step: a list that starts at or below v and ends above it crosses v somewhere. -/
theorem ivt (g : Nat → α) (v : α) : ∀ m : Nat, g 0 ≤ v → v < g m → ∃ k, k < m ∧ g k ≤ v ∧ v < g (k + 1) := by
  intro m
  induction m with
  | zero => intro h0 h1; exact absurd h1 (by constructive_linarith)
  | succ m ih =>
    intro h0 h1
    rcases @OrderedFieldFacts.le_total _ _ _ _ _ (g m) v with h | h
    · exact ⟨m, by constructive_linarith, h, h1⟩
    · rcases OrderedFieldFacts.lt_or_eq_of_le h with h2 | h2
      · obtain ⟨k, hk, hk1, hk2⟩ := ih h0 h2; exact ⟨k, by constructive_linarith, hk1, hk2⟩
      · exact ⟨m, by constructive_linarith, by constructive_linarith, h1⟩
/-- **The limit.** For every speed v in [0, 1) and every N there is an exact fraction boost (half-speed t,
    0 ≤ t < 1) whose speed is within 2/N below v. Negative speeds follow by the mirror sp(−t) = −sp t. The same
    statement reads for turns: sp t is the sine of the turn with half-angle tangent t. -/
theorem boosts_dense (v : α) (hv0 : 0 ≤ v) (hv1 : v < 1) (N : Nat) (hN : 0 < N) :
    ∃ t : α, 0 ≤ t ∧ t < 1 ∧ sp t ≤ v ∧ v - sp t ≤ 2 / N := by
  have hNq : (0 : α) < N := OrderedFieldFacts.natCast_pos.mpr hN
  have hN0 : (N : α) ≠ 0 := OrderedFieldFacts.ne_of_gt hNq
  let g : Nat → α := fun k => sp ((k : α) / N)
  have g0 : g 0 = 0 := by
    simp only [g, sp, div_def, Semiring.natCast_zero]; constructive_ring
  have gN : g N = 1 := by
    show sp ((N : α) / N) = 1
    rw [div_def, mul_inv_cancel _ hN0]
    have h2 : (1 + 1 * 1 : α) ≠ 0 := OrderedFieldFacts.ne_of_gt (by constructive_linarith)
    simp only [sp, div_def]
    calc 2 * 1 * (1 + 1 * 1)⁻¹ = (1 + 1 * 1) * (1 + 1 * 1)⁻¹ := by constructive_ring
      _ = (1 : α) := mul_inv_cancel _ h2
  obtain ⟨k, hk, hk1, hk2⟩ := ivt g v N (by constructive_linarith) (by constructive_linarith)
  have hkq : (k : α) + 1 ≤ N := by
    have e : N = k + 1 + (N - (k + 1)) := (Nat.add_sub_of_le hk).symm
    have hd : (0 : α) ≤ ((N - (k + 1) : Nat) : α) := OrderedFieldFacts.natCast_nonneg
    have ec : (N : α) = (k : α) + 1 + ((N - (k + 1) : Nat) : α) := by
      conv => lhs; rw [e]
      rw [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    constructive_linarith
  have hk0 : (0 : α) ≤ k := OrderedFieldFacts.natCast_nonneg
  have t0 : 0 ≤ (k : α) / N := OrderedFieldFacts.le_div_of_mul_le hNq (by rw [OrderedFieldFacts.zero_mul]; exact hk0)
  have t1 : ((k : α) + 1) / N ≤ 1 := OrderedFieldFacts.div_le_of_le_mul hNq (by rw [OrderedFieldFacts.one_mul]; exact hkq)
  have tt : (k : α) / N ≤ ((k : α) + 1) / N := by
    have e : ((k : α) + 1) / N = (k : α) / N + 1 / N := by constructive_linarith
    have : (0 : α) ≤ 1 / N := OrderedFieldFacts.one_div_nonneg (OrderedFieldFacts.le_of_lt hNq)
    constructive_linarith
  have tlt : (k : α) / N < 1 := by
    have e : ((k : α) + 1) / N = (k : α) / N + 1 / N := by constructive_linarith
    have : (0 : α) < 1 / N := OrderedFieldFacts.one_div_pos hNq
    constructive_linarith
  refine ⟨(k : α) / N, t0, tlt, hk1, ?_⟩
  have hl := sp_lip ((k : α) / N) (((k : α) + 1) / N) t0 tt t1
  have e : ((k : α) + 1) / N - (k : α) / N = 1 / N := by constructive_linarith
  have hk2' : v < sp (((k : α) + 1) / N) := by
    have : g (k + 1) = sp (((k : α) + 1) / N) := by
      show sp (((k + 1 : Nat) : α) / N) = _
      rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    rw [← this]; exact hk2
  have e2 : 2 * (1 / (N : α)) = 2 / N := by constructive_linarith
  constructive_linarith

end OrderedField

/-! ## D. Only limits: smooth values no fraction reaches -/

/-- **Remainders of a square mod 3**: if 3 divides x², it divides x (the squares of 1 and 2 leave 1). -/
theorem dvd3_of_sq (x : Int) (h : 3 ∣ x * x) : 3 ∣ x := by
  rw [Int.dvd_iff_emod_eq_zero] at h ⊢
  rw [Int.mul_emod] at h
  have h0 := Int.emod_nonneg x (by decide : (3 : Int) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 3)
  generalize x % 3 = r at h h0 h1 ⊢
  rcases Int.lt_or_le r 1 with a | a
  · constructive_linarith
  · rcases Int.lt_or_le r 2 with b | b
    · have e : r = 1 := by constructive_linarith
      subst e; exact absurd h (by decide)
    · have e : r = 2 := by constructive_linarith
      subst e; exact absurd h (by decide)

/-- **Remainders of a square mod 2**: if 2 divides x², it divides x (the square of 1 leaves 1). -/
theorem dvd2_of_sq (x : Int) (h : 2 ∣ x * x) : 2 ∣ x := by
  rw [Int.dvd_iff_emod_eq_zero] at h ⊢
  rw [Int.mul_emod] at h
  have h0 := Int.emod_nonneg x (by decide : (2 : Int) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2)
  generalize x % 2 = r at h h0 h1 ⊢
  rcases Int.lt_or_le r 1 with a | a
  · constructive_linarith
  · have e : r = 1 := by constructive_linarith
    subst e; exact absurd h (by decide)

private theorem natAbs_lt_of_mul {k : Nat} {r : Int} (hk : 1 < k) (hr : r ≠ 0) :
    r.natAbs < ((k : Int) * r).natAbs := by
  rw [Int.natAbs_mul]
  have hp : 0 < r.natAbs := Nat.pos_of_ne_zero (fun e => hr (Int.natAbs_eq_zero.mp e))
  have := Nat.mul_lt_mul_of_pos_right hk hp
  rw [Nat.one_mul] at this; exact this

/-- **Descent for k·p² = q²**: when k > 1 divides x whenever it divides x², k·p² = q² has no whole-number solution
    with q ≠ 0. A solution gives q = k·r, then p = k·s, then k·s² = r² with |r| < |q|, smaller again. -/
theorem no_int_root_of_dvd_sq {k : Nat} (hk : 1 < k) (hsq : ∀ x : Int, (k : Int) ∣ x * x → (k : Int) ∣ x) :
    ∀ n : Nat, ∀ p q : Int, q.natAbs = n → q ≠ 0 → (k : Int) * p * p ≠ q * q := by
  have hk0 : (k : Int) ≠ 0 := fun e => by
    have : k = 0 := Int.ofNat.inj e
    subst this; exact absurd hk (by decide)
  intro n
  induction n using WholeNumberFacts.strong_induction with
  | h n ih =>
    intro p q hn hq h
    obtain ⟨r, rfl⟩ := hsq q ⟨p * p, by rw [← h]; constructive_ring⟩
    have hpr : p * p = (k : Int) * (r * r) :=
      Int.eq_of_mul_eq_mul_left hk0 (by rw [← Int.mul_assoc, h]; constructive_ring)
    obtain ⟨s, rfl⟩ := hsq p ⟨r * r, hpr⟩
    have hr0 : r ≠ 0 := by intro h0; apply hq; rw [h0]; rfl
    refine ih r.natAbs (hn ▸ natAbs_lt_of_mul hk hr0) s r rfl hr0 ?_
    exact Int.eq_of_mul_eq_mul_left hk0 (by rw [← hpr]; constructive_ring)

/-- Descent: 3·p² = q² has no whole-number solution with q ≠ 0. -/
theorem no_int_root3 : ∀ n : Nat, ∀ p q : Int, q.natAbs = n → q ≠ 0 → 3 * p * p ≠ q * q :=
  no_int_root_of_dvd_sq (k := 3) (by decide) dvd3_of_sq

/-- Descent: 2·p² = q² has no whole-number solution with q ≠ 0. -/
theorem no_int_root2 : ∀ n : Nat, ∀ p q : Int, q.natAbs = n → q ≠ 0 → 2 * p * p ≠ q * q :=
  no_int_root_of_dvd_sq (k := 2) (by decide) dvd2_of_sq

/-- **No fraction squares to k** when k·p² = q² has no whole-number solution with q ≠ 0: write x = q/p with p > 0;
    x² = k reads q² = k·p², and q ≠ 0 since k·p² > 0. -/
theorem no_fraction_root_of {k : Nat} (hk : 0 < k)
    (hint : ∀ n : Nat, ∀ p q : Int, q.natAbs = n → q ≠ 0 → (k : Int) * p * p ≠ q * q) (x : Moves.Fraction) :
    x * x ≠ (k : Moves.Fraction) := by
  induction x using Moves.Fraction.ind with
  | h a =>
    intro e
    rw [Moves.Fraction.natCast_eq, Moves.Fraction.mk_mul, Moves.Fraction.mk_eq_mk] at e
    change a.num * a.num * 1 = (k : Int) * (a.den * a.den) at e
    have hd := a.den_pos
    have hq : a.num ≠ 0 := by
      intro h0; rw [h0] at e
      have hk' : (0 : Int) < (k : Int) := Int.ofNat_lt.mpr hk
      have : 0 < (k : Int) * (a.den * a.den) := Int.mul_pos hk' (Int.mul_pos hd hd)
      constructive_linarith
    exact hint _ a.den a.num rfl hq (by rw [Int.mul_assoc, ← e, Int.mul_one])

/-- No fraction squares to 3. -/
theorem no_fraction_root3 (x : Moves.Fraction) : x * x ≠ 3 := no_fraction_root_of (by decide) no_int_root3 x

/-- No fraction squares to 2. -/
theorem no_fraction_root2 (x : Moves.Fraction) : x * x ≠ 2 := no_fraction_root_of (by decide) no_int_root2 x

/-- No exact fraction boost moves at half light speed: speed h/g = 1/2 means g = 2h, and then 3h² = 1. -/
theorem half_speed_not_exact : ¬ ∃ g h : Moves.Fraction, g * g - h * h = 1 ∧ g = 2 * h := by
  rintro ⟨g, h, hb, rfl⟩
  exact no_fraction_root3 (3 * h) (by constructive_linarith)

/-- No turn with fraction parts is an eighth of a full turn (cosine equal to sine). -/
theorem eighth_turn_not_exact : ¬ ∃ c : Moves.Fraction, c * c + c * c = 1 := by
  rintro ⟨c, hc⟩
  exact no_fraction_root2 (2 * c) (by constructive_linarith)

/-- Tsirelson's value 2√2 is no fraction: no fraction squares to 8. -/
theorem tsirelson_not_exact : ¬ ∃ s : Moves.Fraction, s * s = 8 := by
  rintro ⟨s, hs⟩
  exact no_fraction_root2 (s / 2) (by constructive_linarith)

/-! ## E. The exponential as a limit: e trapped between fractions the operation builds -/

-- `mul_pow'`: same statement as `OrderedFieldFacts.mul_pow`, kept there (one proof per fact, Dec 17, 2026).

-- `one_pow'`: covered by `OrderedFieldFacts.one_pow`, kept there (one proof per fact, Dec 17, 2026).

section OrderedFieldE
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
open OrderedFieldFacts (pow_zero pow_succ mul_pow natCast_nonneg mul_nonneg mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right pow_pos le_of_lt le_trans le_refl one_div_pos div_def)

/-- **Bernoulli's inequality** in any ordered field: 1 + n·x ≤ (1 + x)ⁿ for x ≥ −1. -/
theorem bernoulli (x : α) (hx : -1 ≤ x) : ∀ n : Nat, 1 + (n : α) * x ≤ (1 + x) ^ n
  | 0 => by
    rw [pow_zero, Semiring.natCast_zero, Semiring.zero_mul, AddCommMonoid.add_zero]; exact le_refl
  | n + 1 => by
    have ih := bernoulli x hx n
    have h1 : 0 ≤ 1 + x := by constructive_linarith
    have h2 := mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (n : α) * (x * x) := mul_nonneg natCast_nonneg (OrderedFieldFacts.mul_self_nonneg x)
    rw [pow_succ, OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    have : (1 + (n : α) * x) * (1 + x) = 1 + ((n : α) + 1) * x + (n : α) * (x * x) := by constructive_ring
    constructive_linarith

/-- n steps of the operation at dial 1/n from 0, each step 1: weight (1 + 1/n)^n. -/
def low (n : Nat) : α := (1 + 1 / (n : α)) ^ n
/-- The upper partner: (1 + 1/n)^(n+1). -/
def up (n : Nat) : α := (1 + 1 / (n : α)) ^ (n + 1)

theorem npos (n : Nat) (hn : 1 ≤ n) : (0 : α) < n := OrderedFieldFacts.natCast_pos.mpr hn

-- `inv_pos'`: same statement as `OrderedFieldFacts.one_div_pos`, kept there (one proof per fact, Dec 17, 2026).

/-- The step 1 + 1/n is at least 1 and positive. -/
theorem step_ge (n : Nat) (hn : 1 ≤ n) : 1 ≤ 1 + 1 / (n : α) ∧ 0 < 1 + 1 / (n : α) := by
  have h := one_div_pos (npos (α := α) n hn)
  generalize 1 / (n : α) = y at h ⊢
  constructor <;> constructive_linarith

theorem low_le_up (n : Nat) (hn : 1 ≤ n) : low (α := α) n ≤ up n := by
  have hs := step_ge (α := α) n hn
  have hp : 0 < (1 + 1 / (n : α)) ^ n := pow_pos hs.2
  unfold low up; rw [pow_succ]
  have := mul_le_mul_of_nonneg_left hs.1 (le_of_lt hp)
  rw [Semiring.mul_one] at this; exact this

theorem e_gap (n : Nat) (_hn : 1 ≤ n) : up (α := α) n - low n = low n / n := by
  unfold low up; rw [pow_succ]; simp only [div_def]
  generalize (n : α)⁻¹ = q
  generalize ((1 + 1 * q) ^ n : α) = P
  constructive_ring

-- `cancel_pos` (a·c ≤ b·c gives a ≤ b for positive c): same statement as `OrderedFieldFacts.le_of_mul_le_mul_right`,
-- kept there (one proof per fact, Dec 25, 2026).

theorem recip (a : α) (h : 0 < a) : (1 / a) * a = 1 := by
  rw [div_def, Semiring.one_mul, OrderedFieldFacts.mul_comm]
  exact OrderedFieldFacts.mul_inv_cancel a (OrderedFieldFacts.ne_of_gt h)

theorem low_step (n : Nat) (hn : 1 ≤ n) : low (α := α) n ≤ low (n + 1) := by
  have hN := npos (α := α) n hn
  generalize hNdef : (n : α) = N at hN
  have hN1 : (0 : α) < N + 1 := by constructive_linarith
  have hcast : ((n + 1 : Nat) : α) = N + 1 := by rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one, hNdef]
  unfold low; rw [hcast, hNdef, pow_succ]
  have hq := recip N hN; have hr := recip (N + 1) hN1
  have hq0 := one_div_pos hN; have hr0 := one_div_pos hN1
  generalize 1 / N = q at hq hq0 ⊢
  generalize 1 / (N + 1) = r at hr hr0 ⊢
  -- w = N·r, the inverse of 1 + q
  have hw : 0 < N * r := OrderedFieldFacts.mul_pos hN hr0
  have hvw : (1 + q) * (N * r) = 1 := by
    rw [show (1 + q) * (N * r) = r * (N + 1) + (q * N - 1) * r by constructive_ring, hq, hr]; constructive_ring
  have hP : (1 + q) ^ n * (N * r) ^ n = 1 := by
    rw [← mul_pow, hvw, OrderedFieldFacts.one_pow]
  have hrr : r * r ≤ 1 := by
    have h1 : r ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show (1 : α) ≤ N + 1 by constructive_linarith) (le_of_lt hr0); constructive_linarith
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hr0); constructive_linarith
  have hx : -1 ≤ -(r * r) := by constructive_linarith
  have huw : (1 + r) * (N * r) = 1 + -(r * r) := by
    rw [show (1 + r) * (N * r) = (r * (N + 1) - 1) * (1 + r) + (1 + -(r * r)) by constructive_ring, hr]; constructive_ring
  have hb := bernoulli _ hx n
  rw [← huw, mul_pow, hNdef] at hb
  have hb2 := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1 + r by constructive_linarith)
  have hpoly : 1 ≤ (1 + N * -(r * r)) * (1 + r) := by
    have he : (1 + N * -(r * r)) * (1 + r) = 1 + r * r * r := by
      rw [show (1 + N * -(r * r)) * (1 + r) = 1 + r * r * r - (r * (N + 1) - 1) * (r + r * r) by constructive_ring, hr]
      constructive_ring
    rw [he]; have := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hr0 hr0) hr0; constructive_linarith
  refine OrderedFieldFacts.le_of_mul_le_mul_right (c := (N * r) ^ n) ?_ (pow_pos hw)
  rw [hP]
  have : (1 + r) ^ n * (1 + r) * (N * r) ^ n = (1 + r) ^ n * (N * r) ^ n * (1 + r) := by constructive_ring
  rw [this]
  exact le_trans hpoly hb2

theorem up_step (n : Nat) (hn : 1 ≤ n) : up (α := α) (n + 1) ≤ up n := by
  have hN := npos (α := α) n hn
  generalize hNdef : (n : α) = N at hN
  have hN1 : (0 : α) < N + 1 := by constructive_linarith
  have hN2 : (0 : α) < N + 2 := by constructive_linarith
  have hcast : ((n + 1 : Nat) : α) = N + 1 := by rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one, hNdef]
  unfold up; rw [hcast, hNdef]
  have hq := recip N hN; have hr := recip (N + 1) hN1; have hs := recip (N + 2) hN2
  have hq0 := one_div_pos hN; have hr0 := one_div_pos hN1; have hs0 := one_div_pos hN2
  generalize 1 / N = q at hq hq0 ⊢
  generalize 1 / (N + 1) = r at hr hr0 ⊢
  generalize 1 / (N + 2) = t at hs hs0
  have hw : 0 < (N + 1) * t := OrderedFieldFacts.mul_pos hN1 hs0
  have hQ : (1 + r) ^ (n + 1 + 1) * ((N + 1) * t) ^ (n + 1 + 1) = 1 := by
    rw [← mul_pow, show (1 + r) * ((N + 1) * t) = 1 by
      rw [show (1 + r) * ((N + 1) * t) = t * (N + 2) + (r * (N + 1) - 1) * t by constructive_ring, hs, hr]
      constructive_ring, OrderedFieldFacts.one_pow]
  have hx : -1 ≤ q * t := by have := OrderedFieldFacts.mul_pos hq0 hs0; constructive_linarith
  have hb := bernoulli _ hx (n + 1)
  rw [hcast] at hb
  have hvw : (1 + q) * ((N + 1) * t) = 1 + q * t := by
    rw [show (1 + q) * ((N + 1) * t) = t * (N + 2) + q * t + (q * N - 1) * t by constructive_ring, hs, hq]
    constructive_ring
  have hb2 := mul_le_mul_of_nonneg_right hb (le_of_lt hw)
  have hpoly : 1 ≤ (1 + (N + 1) * (q * t)) * ((N + 1) * t) := by
    have he : (1 + (N + 1) * (q * t)) * ((N + 1) * t) = 1 + q * t * t := by
      rw [show (1 + (N + 1) * (q * t)) * ((N + 1) * t)
          = 1 + q * t * t + (t * (N + 2) - 1) * (1 + t) + (q * N - 1) * ((N + 2) * t * t) by constructive_ring, hs, hq]
      constructive_ring
    rw [he]; have := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hq0 hs0) hs0; constructive_linarith
  refine OrderedFieldFacts.le_of_mul_le_mul_right (c := ((N + 1) * t) ^ (n + 1 + 1)) ?_ (pow_pos hw)
  rw [hQ]
  have key : ∀ w : α, (1 + q) * w = 1 + q * t →
      (1 + q) ^ (n + 1) * w ^ (n + 1 + 1) = (1 + q * t) ^ (n + 1) * w := by
    intro w hw'; rw [pow_succ w (n + 1), ← hw', mul_pow, Semiring.mul_assoc]
  have := key _ hvw
  rw [this]
  exact le_trans hpoly hb2

theorem low_mono (n : Nat) (hn : 1 ≤ n) : ∀ k : Nat, low (α := α) n ≤ low (n + k)
  | 0 => le_refl
  | k + 1 => le_trans (low_mono n hn k) (low_step (n + k) (by constructive_linarith))

theorem up_mono (n : Nat) (hn : 1 ≤ n) : ∀ k : Nat, up (α := α) (n + k) ≤ up n
  | 0 => le_refl
  | k + 1 => le_trans (up_step (n + k) (by constructive_linarith)) (up_mono n hn k)

theorem up_one : up (α := α) 1 = 4 := by
  unfold up; rw [pow_succ, pow_succ, pow_zero, Semiring.natCast_one, div_def, OrderedFieldFacts.inv_one]
  constructive_ring

/-- **e as a limit of fractions.** The weights low n = (1 + 1/n)^n of n steps of the operation at dial 1/n rise,
    their partners up n = (1 + 1/n)^(n+1) fall, each low sits below each up, and the gap at n is at most 4/n. So
    the intervals [low n, up n] shrink onto one point, e, which no fraction need equal. Stated in any ordered field;
    on the fractions (page 9.2.5.7) its ends are fractions. -/
theorem e_trapped (n k : Nat) (hn : 1 ≤ n) :
    low (α := α) n ≤ low (n + k) ∧ low (α := α) (n + k) ≤ up (n + k) ∧ up (α := α) (n + k) ≤ up n ∧
      up (α := α) n - low n ≤ 4 / n := by
  refine ⟨low_mono n hn k, low_le_up (n + k) (by constructive_linarith), up_mono n hn k, ?_⟩
  have hN := npos (α := α) n hn
  rw [e_gap n hn]
  have hu : up (α := α) n ≤ 4 := by
    have := up_mono (α := α) 1 (by decide) (n - 1)
    rw [show 1 + (n - 1) = n by constructive_linarith, up_one] at this; exact this
  apply OrderedFieldFacts.div_le_of_le_mul hN
  have : 4 / (n : α) * n = 4 := by
    rw [div_def, Semiring.mul_assoc, OrderedFieldFacts.mul_comm _ (n : α),
      OrderedFieldFacts.mul_inv_cancel (n : α) (OrderedFieldFacts.ne_of_gt hN), Semiring.mul_one]
  rw [this]; exact le_trans (low_le_up n hn) hu

/-- The operation on dial k. -/
def opk (k a b : α) : α := a + b + k * a * b

/-- j steps of size 1 from 0, composed by the operation on dial k. -/
def steps (k : α) : Nat → α
  | 0 => 0
  | j + 1 => opk k (steps k j) 1

/-- The weight 1 + k·a of j unit steps is (1 + k)^j: the operation compounds. -/
theorem steps_weight (k : α) : ∀ j : Nat, 1 + k * steps k j = (1 + k) ^ j := by
  intro j
  have s := Moves.slope_after_repeated_step (k := k) (h := 1) (steps k) (fun _ => (CircleOp.circK_eq_add_add_mul ..).symm) j
  rw [s]; simp only [steps]; rw [Semiring.mul_one]; constructive_ring

/-- low n is the weight of n unit steps of the operation at dial 1/n. -/
theorem low_is_steps (n : Nat) : low (α := α) n = 1 + (1 / (n : α)) * steps (1 / (n : α)) n := by
  rw [steps_weight]; rfl

end OrderedFieldE

/-! ## F. Fourier on fractions: the finite sums stay exact; the smooth waves are limits

  The transform of C109 (`FourierBridge.transform_conv`) is proved over any commutative ring, so on fractions it is
  exact for any multiplicative φ. Only the smooth wave e^{iωx} is a limit, and its values are turns, which section C
  approaches within 2/N. A discrete Fourier transform with fraction parts needs a fraction turn of period n. The
  quarter turn is one, so period 4 is exact; the third turn needs √3 and the eighth turn needs √2, so periods 3 and 8
  are only limits. -/

/-- **C109 is exact on fractions.** For any multiplicative fraction map φ, the transform with waves φ(1 + k·a)
    turns the operation's convolution into a product, with no rounding: FourierBridge's theorem, on the fractions of
    page 9.2.5.7. -/
theorem fourier_exact (φ : Moves.Fraction → Moves.Fraction) (hφ : ∀ x y, φ (x * y) = φ x * φ y) (k : Moves.Fraction)
    (f g : List (Moves.Fraction × Moves.Fraction)) :
    FourierBridge.transform (FourierBridge.wave φ k) (FourierBridge.conv k f g)
      = FourierBridge.transform (FourierBridge.wave φ k) f * FourierBridge.transform (FourierBridge.wave φ k) g :=
  FourierBridge.transform_conv_wave φ hφ k f g

/-- The quarter turn i = (0, 1) has period 4 among fraction turns. -/
theorem quarter_turn_period :
    tmul (α := Moves.Fraction) (0, 1) (0, 1) = (-1, 0) ∧
      tmul (α := Moves.Fraction) (tmul (0, 1) (0, 1)) (tmul (0, 1) (0, 1)) = (1, 0) := by
  have h : tmul (α := Moves.Fraction) (0, 1) (0, 1) = (-1, 0) := by
    unfold tmul; exact Prod.ext (by dsimp only; constructive_ring) (by dsimp only; constructive_ring)
  refine ⟨h, ?_⟩
  rw [h]; unfold tmul; exact Prod.ext (by dsimp only; constructive_ring) (by dsimp only; constructive_ring)

/-- A third of a turn (cosine −1/2) is never a fraction turn: it would need √3. -/
theorem third_turn_not_exact : ¬ ∃ c s : Moves.Fraction, c * c + s * s = 1 ∧ 2 * c = -1 := by
  intro ⟨c, s, h1, h2⟩
  apply no_fraction_root3 (2 * s)
  have hc : c = -1 / 2 := by constructive_linarith
  subst hc; constructive_linarith

/-- A sixth of a turn (cosine 1/2) is never a fraction turn either. -/
theorem sixth_turn_not_exact : ¬ ∃ c s : Moves.Fraction, c * c + s * s = 1 ∧ 2 * c = 1 := by
  intro ⟨c, s, h1, h2⟩
  apply no_fraction_root3 (2 * s)
  have hc : c = 1 / 2 := by constructive_linarith
  subst hc; constructive_linarith

end FractionCore
