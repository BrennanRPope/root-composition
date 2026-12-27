/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_36__AngleOfEverySlope: the area under 1/(1 + s²) is the angle, at every slope
  ====================================================================================================================
  (tree 9.2.5.4.36)

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice).

  The ray with slope x makes some angle with the floor, and the area under 1/(1 + s²) from 0 to x is that angle. Said without
  a division by two: twice the area has cosine (1 − x²)/(1 + x²) and sine 2x/(1 + x²), the point of the circle at (1 + ix)²
  (`hasAngle_double_angleArea`), for every x ≥ 0 in the field.

  Up to slope 1/5 this was known from the series (page 9.2.5.4.11). Everything steeper comes from one step: turn the ray back by
  the angle of slope 1/5. A turn keeps angle areas (page 9.2.5.4.36), so the area splits into the small one and the turned
  one (`angleArea_split_by_turn`), and angles add. Each turn lowers the slope by at least 1/10, so a whole number of
  turns brings any slope down to 1/5.

  For x ≤ 1 the area is the alternating series x − x³/3 + x⁵/5 − … (page 9.2.5.4.35), so the series is the arctangent on all of
  [0, 1], the end included (`hasAngle_double_gregory`). `hasAngle_neg` gives negative slopes.

  Known: the arctangent as an integral, its addition rule, and Gregory's series (Madhava, Gregory 1671). Mathlib:
  `Real.hasSum_arctan`, `integral_one_div_one_add_sq`. Ours: the proof by turning back, choice-free.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_36__AreaBySubstitution
import FusedAlgebra.Foundations.Lean_9_2_5_4_12__CosHalfPi

namespace Moves.Limits.AngleOfEverySlope

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.ArctanAngle
open Moves.Limits.AngleArea Moves.Limits.AreaBySubstitution Moves.Limits.CosHalfPi PiCircle Moves.Limits.PiNumber
open Lean.Grind

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α] [OrderedFieldFacts.WholeCeiling α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- **Turn a slope back**: the slope (x − c)/(1 + c·x) of the ray x turned back by the angle of slope c. -/
def turnedBack (c x : α) : α := (x - c) * (1 + c * x)⁻¹

theorem one_add_mul_pos {c x : α} (hc : 0 ≤ c) (hx : 0 ≤ x) : 0 < 1 + c * x := by
  have := OrderedFieldFacts.mul_nonneg hc hx; constructive_linarith

theorem turnedBack_facts {c x : α} (hc : 0 ≤ c) (hcx : c ≤ x) :
    0 ≤ turnedBack c x ∧ 1 - c * turnedBack c x = (1 + c * c) * (1 + c * x)⁻¹ ∧
      turnedSlope c (turnedBack c x) = x := by
  have hx := OrderedFieldFacts.le_trans hc hcx
  have hp := one_add_mul_pos hc hx
  have hi : (1 + c * x) * (1 + c * x)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hp)
  have hcc : 0 < 1 + c * c := one_add_mul_pos hc hc
  have e : 1 - c * turnedBack c x = (1 + c * c) * (1 + c * x)⁻¹ := by
    unfold turnedBack
    calc 1 - c * ((x - c) * (1 + c * x)⁻¹) = (1 + c * x) * (1 + c * x)⁻¹ - c * ((x - c) * (1 + c * x)⁻¹) := by rw [hi]
      _ = _ := by constructive_ring
  refine ⟨OrderedFieldFacts.mul_nonneg (by constructive_linarith) (OrderedFieldFacts.inv_nonneg_of_nonneg (OrderedFieldFacts.le_of_lt hp)), e, ?_⟩
  have num : turnedBack c x + c = x * ((1 + c * c) * (1 + c * x)⁻¹) := by
    unfold turnedBack
    calc (x - c) * (1 + c * x)⁻¹ + c = (x - c) * (1 + c * x)⁻¹ + c * ((1 + c * x) * (1 + c * x)⁻¹) := by
          rw [hi]; constructive_ring
      _ = _ := by constructive_ring
  have hd : (1 + c * c) * (1 + c * x)⁻¹ ≠ 0 :=
    OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.mul_pos hcc (OrderedFieldFacts.inv_pos_of_pos hp))
  unfold turnedSlope
  rw [num, e, Semiring.mul_assoc, OrderedFieldFacts.mul_inv_cancel _ hd]; constructive_ring

/-- **The angle area splits at a turn**: the area up to slope x is the area up to c plus the area up to x turned back by c.
    Standard terms: arctan x = arctan c + arctan ((x − c)/(1 + c·x)).
    Shape: the turn by c lays the wedge below the turned-back ray onto the wedge between c and x. -/
theorem angleArea_split_by_turn {c x : α} (hc : 0 ≤ c) (hcx : c ≤ x) :
    angleArea x (OrderedFieldFacts.le_trans hc hcx) ≈
      add (angleArea c hc) (angleArea (turnedBack c x) (turnedBack_facts hc hcx).1) := by
  obtain ⟨h0, he, ht⟩ := turnedBack_facts hc hcx
  have hroom : c * turnedBack c x < 1 := by
    have := OrderedFieldFacts.mul_pos (one_add_mul_pos hc hc)
      (OrderedFieldFacts.inv_pos_of_pos (one_add_mul_pos hc (OrderedFieldFacts.le_trans hc hcx)))
    rw [← he] at this; constructive_linarith
  have z : turnedSlope c 0 = c := by
    unfold turnedSlope
    rw [show (1 : α) - c * 0 = 1 by constructive_ring, OrderedFieldFacts.inv_one]; constructive_ring
  have t := angle_area_keeps_by_turning hc OrderedFieldFacts.le_refl h0 hroom
  rw [area_ends_congr z ht _ hcx (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) _ (angleRate_slope hc)] at t
  exact equal_trans (yield_equal_area_and_sum_of_areas_split_at_point_of_fraction_curve hc hcx
    (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (angleRate_slope OrderedFieldFacts.le_refl))
    (add_congr (equal_refl _) t)

/-- Four numbers added in either pairing. -/
theorem add_add_add_comm (X Y : Bracket α) : add (add X Y) (add X Y) ≈ add (add X X) (add Y Y) := by bracket_ring

/-- Twice the area up to a slope of at most 1/5, from the series. -/
theorem hasAngle_double_of_le_fifth {x : α} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 5) :
    HasAngle (add (angleArea x h0) (angleArea x h0)) (wr x) (wi x) := by
  have h1' : x ≤ 1 := by constructive_linarith
  have g := area_under_angle_rate_equal_gregory_sum h0 h1'
  refine hasAngle_congr (X := doubleArctanBracket x h0 h1') ?_
    ⟨cos_doubleArctanBracket h0 h1, sin_doubleArctanBracket h0 h1⟩
  refine equal_trans ?_ (equal_symm (add_congr g g))
  refine yield_equal_by_shared_point_at_every_step _ _ fun n => ⟨2 * greg x (2 * n), holds_lo _ n, ?_⟩
  have := add_holds (holds_lo (gregory x h0 h1') n) (holds_lo (gregory x h0 h1') n)
  rw [show 2 * greg x (2 * n) = greg x (2 * n) + greg x (2 * n) by constructive_ring]
  exact this

/-- The circle point of a turned ray: turning back by c and then forward by c multiplies the two circle points. -/
theorem circle_point_of_turn {c x : α} (hc : 0 ≤ c) (hcx : c ≤ x) :
    wr c * wr (turnedBack c x) - wi c * wi (turnedBack c x) = wr x ∧
      wi c * wr (turnedBack c x) + wr c * wi (turnedBack c x) = wi x := by
  have hp := one_add_mul_pos hc (OrderedFieldFacts.le_trans hc hcx)
  obtain ⟨_, _, ic⟩ := inv_one_add_sq c
  obtain ⟨_, _, ix⟩ := inv_one_add_sq x
  obtain ⟨_, _, iy⟩ := inv_one_add_sq (turnedBack c x)
  have hi : (1 + c * x) * (1 + c * x)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hp)
  -- y·(1 + c·x) = x − c
  have hy : turnedBack c x * (1 + c * x) = x - c := by
    unfold turnedBack
    calc (x - c) * (1 + c * x)⁻¹ * (1 + c * x) = (x - c) * ((1 + c * x) * (1 + c * x)⁻¹) := by constructive_ring
      _ = _ := by rw [hi]; constructive_ring
  unfold wr wi
  generalize turnedBack c x = y at hy iy ⊢
  have hP : (1 + c * x) * (1 + c * x) ≠ 0 := OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.mul_pos hp hp)
  generalize (1 + c * c)⁻¹ = C at ic ⊢
  generalize (1 + x * x)⁻¹ = X at ix ⊢
  generalize (1 + y * y)⁻¹ = Y at iy ⊢
  -- (1 + y²)·(1 + cx)² = (1 + c²)(1 + x²), so C·Y = X·(1 + cx)⁻²
  have norm : (1 + y * y) * ((1 + c * x) * (1 + c * x)) = (1 + c * c) * (1 + x * x) := by
    calc _ = (1 + c * x) * (1 + c * x) + (y * (1 + c * x)) * (y * (1 + c * x)) := by constructive_ring
      _ = _ := by rw [hy]; constructive_ring
  have hCY : C * Y * ((1 + c * c) * (1 + c * c)) = X * ((1 + c * x) * (1 + c * x)) := by
    calc C * Y * ((1 + c * c) * (1 + c * c))
        = Y * (1 + c * c) * ((1 + c * c) * C) * ((1 + x * x) * X) := by rw [ix]; constructive_ring
      _ = Y * X * ((1 + c * c) * (1 + x * x)) := by rw [ic]; constructive_ring
      _ = X * ((1 + c * x) * (1 + c * x)) * ((1 + y * y) * Y) := by rw [← norm]; constructive_ring
      _ = _ := by rw [iy]; constructive_ring
  have cancel : ∀ {u v : α}, u * ((1 + c * c) * (1 + c * c) * ((1 + c * x) * (1 + c * x))) =
      v * ((1 + c * c) * (1 + c * c) * ((1 + c * x) * (1 + c * x))) → u = v := by
    intro u v h
    have hcc := one_add_mul_pos hc hc
    have hq : (1 + c * c) * (1 + c * c) * ((1 + c * x) * (1 + c * x)) ≠ 0 :=
      OrderedFieldFacts.ne_of_gt (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hcc hcc) (OrderedFieldFacts.mul_pos hp hp))
    have h := congrArg (· * ((1 + c * c) * (1 + c * c) * ((1 + c * x) * (1 + c * x)))⁻¹) h
    generalize (1 + c * c) * (1 + c * c) * ((1 + c * x) * (1 + c * x)) = q at hq h
    rw [Semiring.mul_assoc, Semiring.mul_assoc, OrderedFieldFacts.mul_inv_cancel _ hq] at h
    calc u = u * 1 := by constructive_ring
      _ = v * 1 := h
      _ = v := by constructive_ring
  constructor <;> apply cancel
  · calc ((1 - c * c) * C * ((1 - y * y) * Y) - 2 * c * C * (2 * y * Y)) * ((1 + c * c) * (1 + c * c) * ((1 + c * x) * (1 + c * x)))
        = (C * Y * ((1 + c * c) * (1 + c * c))) * ((1 - c * c) * ((1 + c * x) * (1 + c * x) - y * (1 + c * x) * (y * (1 + c * x)))
            - 4 * c * (y * (1 + c * x)) * (1 + c * x)) := by constructive_ring
      _ = _ := by rw [hCY, hy]; constructive_ring
  · calc (2 * c * C * ((1 - y * y) * Y) + (1 - c * c) * C * (2 * y * Y)) * ((1 + c * c) * (1 + c * c) * ((1 + c * x) * (1 + c * x)))
        = (C * Y * ((1 + c * c) * (1 + c * c))) * (2 * c * ((1 + c * x) * (1 + c * x) - y * (1 + c * x) * (y * (1 + c * x)))
            + 2 * (1 - c * c) * (y * (1 + c * x)) * (1 + c * x)) := by constructive_ring
      _ = _ := by rw [hCY, hy]; constructive_ring

/-- Turning back by slope 1/5 lowers a slope by at least 1/10. -/
theorem turnedBack_fifth_le {x : α} (hx : 1 / 5 ≤ x) : turnedBack (1 / 5) x ≤ x - 1 / 10 := by
  have h0 : (0 : α) ≤ 1 / 5 := by constructive_linarith
  have hp := one_add_mul_pos h0 (OrderedFieldFacts.le_trans h0 hx)
  have hi : (1 + 1 / 5 * x) * (1 + 1 / 5 * x)⁻¹ = 1 := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hp)
  refine OrderedFieldFacts.le_of_mul_le_mul_right (c := 1 + 1 / 5 * x) ?_ hp
  unfold turnedBack
  rw [Semiring.mul_assoc, show (1 + 1 / 5 * x)⁻¹ * (1 + 1 / 5 * x) = 1 by
    calc _ = (1 + 1 / 5 * x) * (1 + 1 / 5 * x)⁻¹ := by constructive_ring
      _ = 1 := hi]
  have sq := OrderedFieldFacts.mul_self_nonneg (x - 1 / 20)
  constructive_linarith

/-- **Twice the area under 1/(1 + s²) from 0 to x is the angle of (1 + ix)²**, for every x ≥ 0.
    Plain words: the area under this one curve is the angle of the ray with slope x, however steep.
    Formal: cos(2A) = (1 − x²)/(1 + x²) and sin(2A) = 2x/(1 + x²), A = ∫₀ˣ ds/(1 + s²), as constructive reals.
    Standard terms: ∫₀ˣ ds/(1 + s²) = arctan x; the half-angle (Weierstrass) formulas.
    Shape: turn the ray back by a fixed small angle until it is shallow; every turn adds the same wedge. -/
theorem hasAngle_double_angleArea : ∀ (N : Nat) {x : α} (h0 : 0 ≤ x), 10 * x ≤ N →
    HasAngle (add (angleArea x h0) (angleArea x h0)) (wr x) (wi x)
  | 0, x, h0, h => hasAngle_double_of_le_fifth h0 (by rw [Semiring.natCast_zero] at h; constructive_linarith)
  | N + 1, x, h0, h => by
    refine if hx : x ≤ 1 / 5 then hasAngle_double_of_le_fifth h0 hx else ?_
    have hx := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le hx)
    have hc : (0 : α) ≤ 1 / 5 := by constructive_linarith
    have low := turnedBack_fifth_le hx
    rw [Semiring.natCast_succ] at h
    have ih := hasAngle_double_angleArea N (turnedBack_facts hc hx).1 (by constructive_linarith)
    have small := hasAngle_double_of_le_fifth hc OrderedFieldFacts.le_refl
    have s := angleArea_split_by_turn hc hx
    obtain ⟨e1, e2⟩ := circle_point_of_turn hc hx
    refine hasAngle_congr ?_ (hasAngle_values (hasAngle_add small ih) e1 e2)
    exact equal_symm (equal_trans (add_congr s s) (add_add_add_comm _ _))

/-- **The alternating series x − x³/3 + x⁵/5 − … is the arctangent on all of [0, 1]**: twice it has cosine
    (1 − x²)/(1 + x²) and sine 2x/(1 + x²). -/
theorem hasAngle_double_gregory {x : α} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasAngle (add (gregory x h0 h1) (gregory x h0 h1)) (wr x) (wi x) := by
  have g := area_under_angle_rate_equal_gregory_sum h0 h1
  exact hasAngle_congr (add_congr g g)
    (hasAngle_double_angleArea _ h0 (OrderedFieldFacts.WholeNumbersUnbounded.le_wholeAbove _))

end Moves.Limits.AngleOfEverySlope
