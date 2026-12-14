import FusedAlgebra.Foundations.Lean_9_2_5_4_38__SwapOrder

/-!
# Γ(1/2)² = π (page 9.2.5.4.39)

Step 5 of 5 (Brennan, Dec 14, 2026: "Start Γ(1/2)² = π"; "Start it"). Page 21 built Γ(1/2) as
2 · ∫₀^∞ e^(−u²) du (substituting t = u²), the area under the bell out to 1, 2, 3, … settling to one number. Page 38
pinned the square of the bell's area out to R between (1 − e^(−R²))·π/4 and π/4. Here R runs out: e^(−R²) shrinks
like 1/R, the areas out to each end close in on the area to infinity, and so its square is π/4. Doubling gives
`gamma_half_squared_equal_pi`: Γ(1/2) · Γ(1/2) ≈ π.

The new candidate move `yield_square_of_area_to_infinity_equal_by_shrinking_bound` says: when the squares of the
areas out to each end close in on Y, the square of the area to infinity is Y (the limit of a square is the square of
the limit).

Known math: Γ(1/2) = √π, the Gaussian integral ∫₀^∞ e^(−x²) dx = √π/2. Mathlib: `Real.Gamma_one_half_eq`,
`integral_gaussian`, `Filter.Tendsto.mul`. Ours: on brackets of fractions in core Lean, with no square root and no
real numbers (we state the square), no `sorry`. Assumptions: none beyond the pages it builds on.
-/

namespace Moves.Limits.GammaHalfSquare

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.ToInfinity
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.BoxAreas Moves.Limits.GammaTForm
open Moves.Limits.GammaFractions Moves.Limits.GammaOfNumber Moves.Limits.GammaStepOfNumber
open Moves.Limits.AreaBySubstitution Moves.Limits.HalfSquare Moves.Limits.NegativePowers CircleOp.E Moves
open Moves.Limits.AngleArea Moves.Limits.IntegralRules Moves.Limits.PiNumber Moves.Limits.SwapOrder
open Moves.Limits.CurveBoxes Moves.Limits.Gamma

/-! ## Squares of nearby numbers -/

/-- (X + t)² = X² + t·(2X + t). -/
theorem sq_add_ofRat (X : Bracket) (t : Rat) :
    mul (add X (ofRat t)) (add X (ofRat t)) ≈ add (mul X X) (mul (ofRat t) (add (add X X) (ofRat t))) := by
  bracket_ring

/-- t·(2X + t) ≤ t·(2M + t) when 0 ≤ t and X ≤ M. -/
theorem sq_gap_le {X : Bracket} {t M : Rat} (ht : 0 ≤ t) (hX : X ≤ ofRat M) :
    mul (ofRat t) (add (add X X) (ofRat t)) ≤ ofRat (t * (2 * M + t)) := by
  have h : add (add X X) (ofRat t) ≤ ofRat (2 * M + t) := fun n => by
    have := hX n; simp only [add, ofRat] at this ⊢; grind
  exact le_trans (mul_le_mul_left_of_nonneg (zero_le_ofRat ht) h) (mul_ofRat _ _).1

/-- (X + t)² ≤ X² + t·(2M + t) for 0 ≤ X ≤ M and 0 ≤ t. -/
theorem sq_le_of_le_add {X Y : Bracket} {t M : Rat} (hX0 : ofRat 0 ≤ X) (ht : 0 ≤ t) (hY : Y ≤ ofRat M)
    (h : X ≤ add Y (ofRat t)) : mul X X ≤ add (mul Y Y) (ofRat (t * (2 * M + t))) :=
  le_trans (bracket_mul_le_mul_of_nonneg hX0 hX0 h h)
    (le_trans (sq_add_ofRat Y t).1 (add_le_add (le_refl _) (sq_gap_le ht hY)))

/-! ## The move -/

/-- **yield square of area to infinity equal by shrinking bound** (candidate move, query level).

    Layman's: if the areas out to farther and farther ends stay between 0 and M, and their squares close in on Y,
    then the square of the whole area out to infinity is Y.

    Formal: for A : OutwardAreas, Y : Bracket, M : ℚ and b : ℕ → ℚ, with 0 ≤ A.area j ≤ M for every j,
    Y ≤ (A.area j)² + b j and (A.area j)² ≤ Y + b j for every j, and b j + tail j·(2M + tail j) as small as you like,
    A.toInfinity² ≈ Y.

    Familiar terms: the limit of a square is the square of the limit; a product of limits.
    Standard terms: continuity of multiplication (analysis); error propagation through a square (physics,
    engineering: δ(x²) ≈ 2x·δx); numerical stability of squaring a converged value (computer science).
    Kept apart from yield area to infinity equal by shrinking bound (9.2.5.4.17), Dec 14, 2026: it does two jobs
    (squares a limit and finds the limit), so a merge would give that move two jobs.
    Mathlib: `Filter.Tendsto.mul`, `Filter.Tendsto.pow`. -/
theorem yield_square_of_area_to_infinity_equal_by_shrinking_bound (A : OutwardAreas) (Y : Bracket) (M : Rat)
    (b : Nat → Rat) (h0 : ∀ j, ofRat 0 ≤ A.area j) (hM : ∀ j, A.area j ≤ ofRat M)
    (hsmall : ∀ ε : Rat, 0 < ε → ∃ j, b j + A.tail j * (2 * M + A.tail j) ≤ ε)
    (hY : ∀ j, Y ≤ add (mul (A.area j) (A.area j)) (ofRat (b j)) ∧ mul (A.area j) (A.area j) ≤ add Y (ofRat (b j))) :
    mul A.toInfinity A.toInfinity ≈ Y := by
  have T0 : ofRat 0 ≤ A.toInfinity := le_of_le_add_small fun ε hε => by
    obtain ⟨j, hj⟩ := A.tail_small ε hε
    exact le_trans (h0 j) (le_trans (area_near_toInfinity A j).1 (add_le_add (le_refl _) (ofRat_le_ofRat hj)))
  have TM : A.toInfinity ≤ ofRat M := le_of_le_add_small fun ε hε => by
    obtain ⟨j, hj⟩ := A.tail_small ε hε
    refine le_trans (area_near_toInfinity A j).2 (le_trans (add_le_add (hM j) (ofRat_le_ofRat hj)) ?_)
    intro n; show M + ε ≤ M + ε; exact Rat.le_refl
  constructor
  · apply le_of_le_add_small
    intro ε hε
    obtain ⟨j, hj⟩ := hsmall ε hε
    have tj := A.tail_nonneg j
    have s := sq_le_of_le_add T0 tj (hM j) (area_near_toInfinity A j).2
    refine le_trans s (le_trans (add_le_add (hY j).2 (le_refl _)) ?_)
    intro n
    show Y.lo n + b j + A.tail j * (2 * M + A.tail j) ≤ Y.hi n + ε
    have := Y.lo_le_hi n; grind
  · apply le_of_le_add_small
    intro ε hε
    obtain ⟨j, hj⟩ := hsmall ε hε
    have tj := A.tail_nonneg j
    have s := sq_le_of_le_add (h0 j) tj TM (area_near_toInfinity A j).1
    refine le_trans (hY j).1 (le_trans (add_le_add s (le_refl _)) ?_)
    intro n
    show (mul A.toInfinity A.toInfinity).lo n + A.tail j * (2 * M + A.tail j) + b j ≤
      (mul A.toInfinity A.toInfinity).hi n + ε
    have := (mul A.toInfinity A.toInfinity).lo_le_hi n; grind

/-! ## The bell out to each end is Γ(1/2)'s area -/

/-- The area under u^0·e^(−u²) out to 1 + j is the bell's area A(1 + j). -/
theorem fracArea_equal_bellArea (j : Nat) : fracArea 0 1 j ≈ bellArea (1 + (j : Rat)) (natEnd_nonneg j) :=
  yield_equal_area_of_number_curve_and_box_heights_by_pointwise_equal_heights _ (natEnd_nonneg j) _ fun t ht => by
    show mul (ofRat 1) (exp (-(t * t))) ≈ (fracCurve 0 1 _ _).value t ht
    refine equal_trans ?_ (equal_symm (fracCurve_value 0 1 _ _ t ht))
    rw [show t ^ (1 + 1) = t * t by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul],
      show t ^ 0 = 1 from Rat.pow_zero t]
    exact equal_trans (one_mul_equal _) (equal_symm (scale_one_equal _))

theorem bell_outward_nonneg (j : Nat) : ofRat 0 ≤ (fracOutward 0 1).area j :=
  le_trans (bellArea_nonneg _) (fracArea_equal_bellArea j).2

/-- One bound for every area out to an end: the first area's top plus the first tail. -/
def bellTop : Rat := ((fracOutward 0 1).area 0).hi 0 + (fracOutward 0 1).tail 0

theorem bell_outward_le_top (j : Nat) : (fracOutward 0 1).area j ≤ ofRat bellTop :=
  le_trans ((fracOutward 0 1).settle 0 j (Nat.zero_le j)).2 (add_ofRat_le (RisingFalling.le_ofRat_hi _ 0))

theorem bellTop_nonneg : 0 ≤ bellTop := le_of_ofRat_between (bell_outward_nonneg 0) (bell_outward_le_top 0)

theorem bell_tail_eq (j : Nat) : (fracOutward 0 1).tail j = 4 * (1 + (j : Rat))⁻¹ := by
  show 2 * overOnePlus (gammaConst 0) j = _
  simp only [overOnePlus, gammaConst]; grind

/-! ## The error past each end shrinks like 1/(1 + j) -/

theorem pi_nonneg : ofRat 0 ≤ pi := le_trans (zero_le_ofRat (by decide +kernel)) pi_four_places.1

theorem pi_le_four : pi ≤ ofRat 4 := le_trans pi_four_places.2 (ofRat_le_ofRat (by decide +kernel))

/-- π/4 · e^(−R²) ≤ 2/(1 + R²). -/
theorem quarter_exp_pi_le (R : Rat) :
    scale (1 / 4) (mul (exp (-(R * R))) pi) ≤ ofRat (1 / 4 * (2 * (1 + R * R)⁻¹ * 4)) := by
  have e := exp_neg_between_zero_and_two_over (R * R) (GregoryAngle.sq_nonneg_q R)
  refine scale_le_ofRat (by decide +kernel) (le_trans (bracket_mul_le_mul_of_nonneg e.1 pi_nonneg e.2 pi_le_four) ?_)
  exact (mul_ofRat _ _).1

theorem split_quarter (E P : Bracket) :
    mul (ofRat (1 / 4)) P ≈ add (mul (ofRat (1 / 4)) (mul (sub (ofRat 1) E) P)) (mul (ofRat (1 / 4)) (mul E P)) := by
  bracket_ring

/-- π/4 ≤ A(1 + j)² + 2/(1 + j), and A(1 + j)² ≤ π/4. -/
theorem bell_square_near_quarter_pi (j : Nat) :
    scale (1 / 4) pi ≤ add (mul ((fracOutward 0 1).area j) ((fracOutward 0 1).area j)) (ofRat (2 * (1 + (j : Rat))⁻¹)) ∧
      mul ((fracOutward 0 1).area j) ((fracOutward 0 1).area j) ≤ add (scale (1 / 4) pi) (ofRat (2 * (1 + (j : Rat))⁻¹)) := by
  have hj := Rat.natCast_nonneg (a := j)
  have st := bell_area_square_between (1 + (j : Rat)) (natEnd_nonneg j)
  have eq := mul_congr (fracArea_equal_bellArea j) (fracArea_equal_bellArea j)
  have small : 1 / 4 * (2 * (1 + (1 + (j : Rat)) * (1 + (j : Rat)))⁻¹ * 4) ≤ 2 * (1 + (j : Rat))⁻¹ := by
    have := ToInfinity.inv_le_inv_of_le (show (0 : Rat) < 1 + (j : Rat) by grind)
      (show 1 + (j : Rat) ≤ 1 + (1 + (j : Rat)) * (1 + (j : Rat)) by have := Rat.mul_nonneg hj hj; grind)
    grind
  have two0 : (0 : Rat) ≤ 2 * (1 + (j : Rat))⁻¹ := by
    have := inv_pos_rat (show (0 : Rat) < 1 + (j : Rat) by grind); grind
  constructor
  · -- π/4 = π/4·(1 − e^(−R²)) + π/4·e^(−R²)
    have sp : scale (1 / 4) pi ≈ add (scale (1 / 4) (mul (sub (ofRat 1) (exp (-((1 + (j : Rat)) * (1 + (j : Rat)))))) pi))
        (scale (1 / 4) (mul (exp (-((1 + (j : Rat)) * (1 + (j : Rat))))) pi)) :=
      equal_trans (equal_symm (mul_ofRat_equal_scale _ _)) (equal_trans (split_quarter _ _)
        (add_congr (mul_ofRat_equal_scale _ _) (mul_ofRat_equal_scale _ _)))
    exact le_trans sp.1 (add_le_add (le_trans st.1 eq.2)
      (le_trans (quarter_exp_pi_le _) (ofRat_le_ofRat small)))
  · exact le_trans eq.1 (le_trans st.2 (le_add_of_zero_le (zero_le_ofRat two0)))

/-! ## Out to infinity -/

/-- **The bell's area out to infinity, squared, is π/4**: (∫₀^∞ e^(−u²) du)² = π/4. -/
theorem bell_area_to_infinity_squared_equal_quarter_pi :
    mul (fracOutward 0 1).toInfinity (fracOutward 0 1).toInfinity ≈ scale (1 / 4) pi := by
  refine yield_square_of_area_to_infinity_equal_by_shrinking_bound _ _ bellTop (fun j => 2 * (1 + (j : Rat))⁻¹)
    bell_outward_nonneg bell_outward_le_top (fun ε hε => ?_) bell_square_near_quarter_pi
  obtain ⟨j, hj⟩ := overOnePlus_small (1 + 2 * (2 * bellTop + 4)) ε hε
  refine ⟨j, ?_⟩
  have hjn := Rat.natCast_nonneg (a := j)
  have ip := inv_pos_rat (show (0 : Rat) < 1 + (j : Rat) by grind)
  have i1 := ToInfinity.inv_le_inv_of_le (show (0 : Rat) < 1 by decide) (show (1 : Rat) ≤ 1 + (j : Rat) by grind)
  rw [show (1 : Rat)⁻¹ = 1 by decide +kernel] at i1
  rw [bell_tail_eq]
  have bt := bellTop_nonneg
  simp only [overOnePlus] at hj
  show 2 * (1 + (j : Rat))⁻¹ + 4 * (1 + (j : Rat))⁻¹ * (2 * bellTop + 4 * (1 + (j : Rat))⁻¹) ≤ ε
  generalize (1 + (j : Rat))⁻¹ = x at ip i1 hj ⊢
  generalize bellTop = B at bt hj ⊢
  have key : 4 * x * (2 * B + 4 * x) ≤ 4 * x * (2 * B + 4) :=
    mul_le_mul_of_nonneg (by grind) Rat.le_refl (by grind) (by grind)
  have id : 2 * x + 4 * x * (2 * B + 4) = 2 * ((1 + 2 * (2 * B + 4)) * x) := by grind
  grind

/-- **Γ(1/2)² = π**: Γ(1/2) = 2 · ∫₀^∞ e^(−u²) du (page 9.2.5.4.21, t = u²), and that area squared is π/4. -/
theorem gamma_half_squared_equal_pi : mul (gammaAtFraction 0 1) (gammaAtFraction 0 1) ≈ pi := by
  unfold gammaAtFraction
  have q := bell_area_to_infinity_squared_equal_quarter_pi
  have e : ∀ X : Bracket, mul (mul (ofRat 2) X) (mul (ofRat 2) X) ≈ mul (ofRat 4) (mul X X) := fun X => by bracket_ring
  have f : ∀ P : Bracket, mul (ofRat 4) (mul (ofRat (1 / 4)) P) ≈ P := fun P => by bracket_ring
  rw [show ((1 : Nat) : Rat) + 1 = 2 by decide +kernel]
  refine equal_trans (mul_congr (equal_symm (mul_ofRat_equal_scale _ _)) (equal_symm (mul_ofRat_equal_scale _ _)))
    (equal_trans (e _) (equal_trans (mul_congr (equal_refl _) (equal_trans q (equal_symm (mul_ofRat_equal_scale _ _))))
      (f _)))

end Moves.Limits.GammaHalfSquare
