import FusedAlgebra.Foundations.Lean_9_2_5_4_38__SwapOrder

/-!
# Γ(1/2)² = π (page 9.2.5.4.39)

Step 5 of 5. Page 21 built Γ(1/2) as
2 · ∫₀^∞ e^(−u²) du (substituting t = u²), the area under the bell out to 1, 2, 3, … settling to one number. Page 38
pinned the square of the bell's area out to R between (1 − e^(−R²))·π/4 and π/4. Here R runs out: e^(−R²) shrinks
like 1/R, the areas out to each end close in on the area to infinity, and so its square is π/4. Doubling gives
`gamma_half_squared_equal_pi`: Γ(1/2) · Γ(1/2) ≈ π.

The new candidate move `yield_limit_of_squares_equal_square_of_limit` says the limit of the squares is the square of
the limit. Chained with yield area to infinity equal by shrinking bound it gives the candidate
`yield_square_of_area_to_infinity_equal_by_shrinking_bound`: when the squares of the areas out to each end close in
on Y, the square of the area to infinity is Y.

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

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- (X + t)² = X² + t·(2X + t). -/
theorem sq_add_ofRat (X : Bracket α) (t : α) :
    mul (add X (ofRat t)) (add X (ofRat t)) ≈ add (mul X X) (mul (ofRat t) (add (add X X) (ofRat t))) := by
  bracket_ring

end Generic
section GenericNumber1
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false



/-- t·(2X + t) ≤ t·(2M + t) when 0 ≤ t and X ≤ M. -/
theorem sq_gap_le {X : Bracket α} {t M : α} (ht : 0 ≤ t) (hX : X ≤ ofRat M) :
    mul (ofRat t) (add (add X X) (ofRat t)) ≤ ofRat (t * (2 * M + t)) := by
  have h : add (add X X) (ofRat t) ≤ ofRat (2 * M + t) := fun n => by
    have := hX n; simp only [add, ofRat] at this ⊢; constructive_linarith
  exact le_trans (mul_le_mul_left_of_nonneg (zero_le_ofRat ht) h) (mul_ofRat _ _).1

/-- (X + t)² ≤ X² + t·(2M + t) for 0 ≤ X ≤ M and 0 ≤ t. -/
theorem sq_le_of_le_add {X Y : Bracket α} {t M : α} (hX0 : ofRat (0 : α) ≤ X) (ht : 0 ≤ t) (hY : Y ≤ ofRat M)
    (h : X ≤ add Y (ofRat t)) : mul X X ≤ add (mul Y Y) (ofRat (t * (2 * M + t))) :=
  le_trans (bracket_mul_le_mul_of_nonneg hX0 hX0 h h)
    (le_trans (sq_add_ofRat Y t).1 (add_le_add (le_refl _) (sq_gap_le ht hY)))

/-! ## The square of a limit -/

theorem bound_nonneg_of_between {A : OutwardAreas α} {M : α} (h0 : ∀ j, ofRat (0 : α) ≤ A.area j)
    (hM : ∀ j, A.area j ≤ ofRat M) : 0 ≤ M :=
  le_of_ofRat_between (h0 0) (hM 0)

end GenericNumber1
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- A tail t small enough keeps t·(2M + t) under any ε > 0. -/
theorem small_square_tail (M ε : α) (m0 : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : α, 0 < δ ∧ ∀ t : α, 0 ≤ t → t ≤ δ → t * (2 * M + t) ≤ ε := by
  have c0 : (0 : α) < 2 * M + 1 + ε := by constructive_linarith
  refine ⟨ε / (2 * M + 1 + ε), ?_, fun t t0 ht => ?_⟩
  · rw [OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_pos hε (OrderedFieldFacts.inv_pos.mpr c0)
  · have hd : ε / (2 * M + 1 + ε) * (2 * M + 1 + ε) = ε := OrderedFieldFacts.div_mul_cancel (by constructive_linarith)
    have hsplit : ε / (2 * M + 1 + ε) * (2 * M + 1 + ε)
        = ε / (2 * M + 1 + ε) * (2 * M + 1) + ε / (2 * M + 1 + ε) * ε := OrderedFieldFacts.mul_add _ _ _
    have dpos : 0 ≤ ε / (2 * M + 1 + ε) := OrderedFieldFacts.le_trans t0 ht
    have de : 0 ≤ ε / (2 * M + 1 + ε) * ε := OrderedFieldFacts.mul_nonneg dpos (OrderedFieldFacts.le_of_lt hε)
    have d1 : ε / (2 * M + 1 + ε) ≤ 1 := by
      rcases (OrderedFieldFacts.le_total : ε / (2 * M + 1 + ε) ≤ 1 ∨ 1 ≤ ε / (2 * M + 1 + ε)) with h | h
      · exact h
      · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h (OrderedFieldFacts.le_of_lt c0)
        constructive_linarith
    have e1 : t * (2 * M + t) ≤ t * (2 * M + 1) := OrderedFieldFacts.mul_le_mul_of_nonneg_left (by constructive_linarith) t0
    have e2 : t * (2 * M + 1) ≤ ε / (2 * M + 1 + ε) * (2 * M + 1) :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_right ht (by constructive_linarith)
    constructive_linarith

end Generic
section GenericNumber2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- **The squares of outward areas**: when every area out to an end sits between 0 and M, their squares are outward
    areas too, with the tail t grown to t·(2M + t) (the gap between two squares, (X + t)² − X² ≤ t·(2M + t)). -/
def _root_.Moves.Limits.ToInfinity.OutwardAreas.squares (A : OutwardAreas α) (M : α) (h0 : ∀ j, ofRat (0 : α) ≤ A.area j)
    (hM : ∀ j, A.area j ≤ ofRat M) : OutwardAreas α where
  area j := mul (A.area j) (A.area j)
  tail j := A.tail j * (2 * M + A.tail j)
  tail_nonneg j := by
    have t0 := A.tail_nonneg j
    have m0 := bound_nonneg_of_between h0 hM
    exact OrderedFieldFacts.mul_nonneg t0 (by constructive_linarith)
  tail_small ε hε := by
    obtain ⟨δ, hδ, hsq⟩ := small_square_tail M ε (bound_nonneg_of_between h0 hM) hε
    obtain ⟨j, hj⟩ := A.tail_small δ hδ
    exact ⟨j, hsq _ (A.tail_nonneg j) hj⟩
  settle j m hjm :=
    ⟨sq_le_of_le_add (h0 j) (A.tail_nonneg j) (hM m) (A.settle j m hjm).1,
      sq_le_of_le_add (h0 m) (A.tail_nonneg j) (hM j) (A.settle j m hjm).2⟩

end GenericNumber2
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

theorem toInfinity_between {A : OutwardAreas α} {M : α} (h0 : ∀ j, ofRat (0 : α) ≤ A.area j)
    (hM : ∀ j, A.area j ≤ ofRat M) : ofRat (0 : α) ≤ A.toInfinity ∧ A.toInfinity ≤ ofRat M := by
  constructor
  · exact le_of_le_add_small fun ε hε => by
      obtain ⟨j, hj⟩ := A.tail_small ε hε
      exact le_trans (h0 j) (le_trans (yield_area_to_end_within_tail_bound_of_area_to_infinity A j).1 (add_le_add (le_refl _) (ofRat_le_ofRat hj)))
  · exact le_of_le_add_small fun ε hε => by
      obtain ⟨j, hj⟩ := A.tail_small ε hε
      refine le_trans (yield_area_to_end_within_tail_bound_of_area_to_infinity A j).2 (le_trans (add_le_add (hM j) (ofRat_le_ofRat hj)) ?_)
      intro n; show M + ε ≤ M + ε; exact OrderedFieldFacts.le_refl

end Generic
section GenericNumber3
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- **yield limit of squares equal square of limit** (candidate move, query level; split out of yield square of area
    to infinity equal by shrinking bound, Dec 14, 2026, so each move does one job, under the
    single-responsibility rule for moves).

    Interface: takes outward areas A and a bound M with 0 ≤ A.area j ≤ M for every j; returns
    (A.squares M).toInfinity ≈ A.toInfinity · A.toInfinity.

    Layman's: if the areas out to farther and farther ends settle on a number, their squares settle on that number's
    square. Squaring moves a value that is off by t by at most t·(2M + t), which still shrinks to nothing.

    Formal: for A : OutwardAreas α and M : ℚ with ofRat (0 : α) ≤ A.area j ≤ ofRat M for every j,
    lim (A.area j)² ≈ (lim A.area j)², the limit taken out to infinity (`toInfinity`).

    Familiar terms: the limit of a square is the square of the limit; a product of limits.
    Standard terms: continuity of multiplication (analysis; Mathlib `Filter.Tendsto.pow`, `Filter.Tendsto.mul`, on the
    real numbers); error propagation through a square (physics, engineering: δ(x²) ≈ 2x·δx); numerical stability of
    squaring a converged value (computer science). -/
theorem yield_limit_of_squares_equal_square_of_limit (A : OutwardAreas α) (M : α) (h0 : ∀ j, ofRat (0 : α) ≤ A.area j)
    (hM : ∀ j, A.area j ≤ ofRat M) : (A.squares M h0 hM).toInfinity ≈ mul A.toInfinity A.toInfinity := by
  have T := toInfinity_between h0 hM
  refine yield_area_to_infinity_equal_by_shrinking_bound (A.squares M h0 hM) (mul A.toInfinity A.toInfinity)
    (fun j => A.tail j * (2 * M + A.tail j)) (fun ε hε => ?_) (fun j => ?_)
  · obtain ⟨j, hj⟩ := (A.squares M h0 hM).tail_small (ε / 2) (by constructive_linarith)
    refine ⟨j, ?_⟩
    show A.tail j * (2 * M + A.tail j) + A.tail j * (2 * M + A.tail j) ≤ ε
    have hj' : A.tail j * (2 * M + A.tail j) ≤ ε / 2 := hj
    have e : ε / 2 + ε / 2 = ε := by constructive_linarith
    constructive_linarith
  · exact ⟨sq_le_of_le_add (h0 j) (A.tail_nonneg j) T.2 (yield_area_to_end_within_tail_bound_of_area_to_infinity A j).1,
      sq_le_of_le_add T.1 (A.tail_nonneg j) (hM j) (yield_area_to_end_within_tail_bound_of_area_to_infinity A j).2⟩

/-! ## The square move, now a chain of two moves -/

/-- **yield square of area to infinity equal by shrinking bound** (shortcut, query level; kept as a
    shortcut, Dec 15, 2026). A named chain of two single-job moves: **yield limit of squares equal square of limit**, then **yield area to infinity
    equal by shrinking bound** on the squares).

    Layman's: if the areas out to farther and farther ends stay between 0 and M, and their squares close in on Y,
    then the square of the whole area out to infinity is Y.

    Formal: for A : OutwardAreas, Y : Bracket, M : ℚ and b : ℕ → ℚ, with 0 ≤ A.area j ≤ M for every j,
    Y ≤ (A.area j)² + b j and (A.area j)² ≤ Y + b j for every j, and b j + tail j·(2M + tail j) as small as you like,
    A.toInfinity² ≈ Y.

    Familiar terms: the limit of a square is the square of the limit, then the limit found by a shrinking bound.
    Kept apart from yield area to infinity equal by shrinking bound (9.2.5.4.17), Dec 14, 2026: it did two jobs
    (squares a limit and finds the limit); the first job is now its own move and this name stays as the shortcut.
    Mathlib: `Filter.Tendsto.mul`, `Filter.Tendsto.pow`. -/
theorem yield_square_of_area_to_infinity_equal_by_shrinking_bound (A : OutwardAreas α) (Y : Bracket α) (M : α)
    (b : Nat → α) (h0 : ∀ j, ofRat (0 : α) ≤ A.area j) (hM : ∀ j, A.area j ≤ ofRat M)
    (hsmall : ∀ ε : α, 0 < ε → ∃ j, b j + A.tail j * (2 * M + A.tail j) ≤ ε)
    (hY : ∀ j, Y ≤ add (mul (A.area j) (A.area j)) (ofRat (b j)) ∧ mul (A.area j) (A.area j) ≤ add Y (ofRat (b j))) :
    mul A.toInfinity A.toInfinity ≈ Y :=
  equal_trans (equal_symm (yield_limit_of_squares_equal_square_of_limit A M h0 hM))
    (yield_area_to_infinity_equal_by_shrinking_bound (A.squares M h0 hM) Y b
      (fun ε hε => by
        obtain ⟨j, hj⟩ := hsmall ε hε
        exact ⟨j, by show A.tail j * (2 * M + A.tail j) + b j ≤ ε; constructive_linarith⟩)
      (fun j => ⟨(hY j).2, (hY j).1⟩))

/-! ## The bell out to each end is Γ(1/2)'s area -/

/-- The area under u^0·e^(−u²) out to 1 + j is the bell's area A(1 + j). -/
theorem fracArea_equal_bellArea (j : Nat) : fracArea 0 1 j ≈ bellArea (1 + (j : α)) (natEnd_nonneg j) :=
  yield_equal_area_of_number_curve_and_box_heights_by_pointwise_equal_heights _ (natEnd_nonneg j) _ fun t ht => by
    show mul (ofRat (1 : α)) (exp (-(t * t))) ≈ (fracCurve 0 1 _ _).value t ht
    refine equal_trans ?_ (equal_symm (fracCurve_value 0 1 _ _ t ht))
    rw [show t ^ (1 + 1) = t * t by rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_zero, OrderedFieldFacts.one_mul],
      show t ^ 0 = 1 from OrderedFieldFacts.pow_zero t]
    exact equal_trans (one_mul_equal _) (equal_symm (scale_one_equal _))

theorem bell_outward_nonneg (j : Nat) : ofRat (0 : α) ≤ (fracOutward (α := α) 0 1).area j :=
  le_trans (bellArea_nonneg _) (fracArea_equal_bellArea j).2

/-- One bound for every area out to an end: the first area's top plus the first tail. -/
def bellTop : α := ((fracOutward (α := α) 0 1).area 0).hi 0 + (fracOutward (α := α) 0 1).tail 0

theorem bell_outward_le_top (j : Nat) : (fracOutward (α := α) 0 1).area j ≤ ofRat bellTop :=
  le_trans ((fracOutward (α := α) 0 1).settle 0 j (Nat.zero_le j)).2 (add_ofRat_le (RisingFalling.le_ofRat_hi _ 0))

theorem bellTop_nonneg : (0 : α) ≤ bellTop := le_of_ofRat_between (bell_outward_nonneg 0) (bell_outward_le_top 0)

theorem bell_tail_eq (j : Nat) : (fracOutward (α := α) 0 1).tail j = 4 * (1 + (j : α))⁻¹ := by
  show 2 * overOnePlus (gammaConst 0) j = _
  simp only [overOnePlus, gammaConst]; constructive_linarith

/-! ## The error past each end shrinks like 1/(1 + j) -/

theorem pi_nonneg : ofRat (0 : α) ≤ (pi (α := α)) := le_trans (zero_le_ofRat (by (first | decide +kernel | constructive_ring | constructive_linarith))) (pi_four_places (α := α)).1

theorem pi_le_four : (pi (α := α)) ≤ ofRat (4 : α) := le_trans (pi_four_places (α := α)).2 (ofRat_le_ofRat (by (first | decide +kernel | constructive_ring | constructive_linarith)))

/-- π/4 · e^(−R²) ≤ 2/(1 + R²). -/
theorem quarter_exp_pi_le (R : α) :
    scale (1 / 4) (mul (exp (-(R * R))) (pi (α := α))) ≤ ofRat (1 / 4 * (2 * (1 + R * R)⁻¹ * 4)) := by
  have e := exp_neg_between_zero_and_two_over (R * R) (Moves.Missing.sq_nonneg R)
  refine scale_le_ofRat (by (first | decide +kernel | constructive_ring | constructive_linarith)) (le_trans (bracket_mul_le_mul_of_nonneg e.1 pi_nonneg e.2 pi_le_four) ?_)
  exact (mul_ofRat _ _).1

end GenericNumber3
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem split_quarter (E P : Bracket α) :
    mul (ofRat (1 / 4 : α)) P ≈ add (mul (ofRat (1 / 4 : α)) (mul (sub (ofRat (1 : α)) E) P)) (mul (ofRat (1 / 4 : α)) (mul E P)) := by
  bracket_ring

end Generic
section GenericNumber4
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false



/-- π/4 ≤ A(1 + j)² + 2/(1 + j), and A(1 + j)² ≤ π/4. -/
theorem bell_square_near_quarter_pi (j : Nat) :
    scale (1 / 4) (pi (α := α)) ≤ add (mul ((fracOutward (α := α) 0 1).area j) ((fracOutward (α := α) 0 1).area j)) (ofRat (2 * (1 + (j : α))⁻¹)) ∧
      mul ((fracOutward (α := α) 0 1).area j) ((fracOutward (α := α) 0 1).area j) ≤ add (scale (1 / 4) (pi (α := α))) (ofRat (2 * (1 + (j : α))⁻¹)) := by
  have hj := OrderedFieldFacts.natCast_nonneg (α := α) (a := j)
  have st := bell_area_square_between (1 + (j : α)) (natEnd_nonneg j)
  have eq := mul_congr (fracArea_equal_bellArea (α := α) j) (fracArea_equal_bellArea (α := α) j)
  have small : 1 / 4 * (2 * (1 + (1 + (j : α)) * (1 + (j : α)))⁻¹ * 4) ≤ 2 * (1 + (j : α))⁻¹ := by
    have := OrderedFieldFacts.inv_le_inv_of_le (show (0 : α) < 1 + (j : α) by constructive_linarith)
      (show 1 + (j : α) ≤ 1 + (1 + (j : α)) * (1 + (j : α)) by have := OrderedFieldFacts.mul_nonneg hj hj; constructive_linarith)
    constructive_linarith
  have two0 : (0 : α) ≤ 2 * (1 + (j : α))⁻¹ := by
    have := OrderedFieldFacts.inv_pos_of_pos (show (0 : α) < 1 + (j : α) by constructive_linarith); constructive_linarith
  constructor
  · -- π/4 = π/4·(1 − e^(−R²)) + π/4·e^(−R²)
    have sp : scale (1 / 4) (pi (α := α)) ≈ add (scale (1 / 4) (mul (sub (ofRat (1 : α)) (exp (-((1 + (j : α)) * (1 + (j : α)))))) (pi (α := α))))
        (scale (1 / 4) (mul (exp (-((1 + (j : α)) * (1 + (j : α))))) (pi (α := α)))) :=
      equal_trans (equal_symm (mul_ofRat_equal_scale _ _)) (equal_trans (split_quarter _ _)
        (add_congr (mul_ofRat_equal_scale _ _) (mul_ofRat_equal_scale _ _)))
    exact le_trans sp.1 (add_le_add (le_trans st.1 eq.2)
      (le_trans (quarter_exp_pi_le _) (ofRat_le_ofRat small)))
  · exact le_trans eq.1 (le_trans st.2 (le_add_of_zero_le (zero_le_ofRat two0)))

/-! ## Out to infinity -/

/-- **The bell's area out to infinity, squared, is π/4**: (∫₀^∞ e^(−u²) du)² = π/4. -/
theorem bell_area_to_infinity_squared_equal_quarter_pi :
    mul (fracOutward (α := α) 0 1).toInfinity (fracOutward (α := α) 0 1).toInfinity ≈ scale (1 / 4) (pi (α := α)) := by
  refine yield_square_of_area_to_infinity_equal_by_shrinking_bound _ _ bellTop (fun j => 2 * (1 + (j : α))⁻¹)
    bell_outward_nonneg bell_outward_le_top (fun ε hε => ?_) bell_square_near_quarter_pi
  obtain ⟨j, hj⟩ := overOnePlus_small (1 + 2 * (2 * bellTop + 4)) ε hε
  refine ⟨j, ?_⟩
  have hjn := OrderedFieldFacts.natCast_nonneg (α := α) (a := j)
  have ip := OrderedFieldFacts.inv_pos_of_pos (show (0 : α) < 1 + (j : α) by constructive_linarith)
  have i1 := OrderedFieldFacts.inv_le_inv_of_le (show (0 : α) < 1 by (first | decide | constructive_ring | constructive_linarith)) (show (1 : α) ≤ 1 + (j : α) by constructive_linarith)
  rw [show (1 : α)⁻¹ = 1 by (first | decide +kernel | constructive_ring | constructive_linarith)] at i1
  rw [bell_tail_eq]
  have bt := bellTop_nonneg (α := α)
  simp only [overOnePlus] at hj
  show 2 * (1 + (j : α))⁻¹ + 4 * (1 + (j : α))⁻¹ * (2 * bellTop + 4 * (1 + (j : α))⁻¹) ≤ ε
  generalize (1 + (j : α))⁻¹ = x at ip i1 hj ⊢
  generalize bellTop (α := α) = B at bt hj ⊢
  have key : 4 * x * (2 * B + 4 * x) ≤ 4 * x * (2 * B + 4) :=
    mul_le_mul_of_nonneg (by constructive_linarith) OrderedFieldFacts.le_refl (by constructive_linarith) (by constructive_linarith)
  have id : 2 * x + 4 * x * (2 * B + 4) = 2 * ((1 + 2 * (2 * B + 4)) * x) := by constructive_linarith
  constructive_linarith

/-- **Γ(1/2)² = π**: Γ(1/2) = 2 · ∫₀^∞ e^(−u²) du (page 9.2.5.4.21, t = u²), and that area squared is π/4. -/
theorem gamma_half_squared_equal_pi : mul (gammaAtFraction 0 1) (gammaAtFraction 0 1) ≈ (pi (α := α)) := by
  unfold gammaAtFraction
  have q := bell_area_to_infinity_squared_equal_quarter_pi (α := α)
  have e : ∀ X : Bracket α, mul (mul (ofRat (2 : α)) X) (mul (ofRat (2 : α)) X) ≈ mul (ofRat (4 : α)) (mul X X) := fun X => by bracket_ring
  have f : ∀ P : Bracket α, mul (ofRat (4 : α)) (mul (ofRat (1 / 4 : α)) P) ≈ P := fun P => by bracket_ring
  rw [show ((1 : Nat) : α) + 1 = 2 by rw [Semiring.natCast_one]; constructive_ring]
  refine equal_trans (mul_congr (equal_symm (mul_ofRat_equal_scale _ _)) (equal_symm (mul_ofRat_equal_scale _ _)))
    (equal_trans (e _) (equal_trans (mul_congr (equal_refl _) (equal_trans q (equal_symm (mul_ofRat_equal_scale _ _))))
      (f _)))

end GenericNumber4
end Moves.Limits.GammaHalfSquare
