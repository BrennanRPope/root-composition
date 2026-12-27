/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_60__CosineAreaOffTheLine: a falling, concave weight has a cosine area with zeros only on the line (tree 9.2.5.4.60)
  =========================================================================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_60__cosine-area-off-the-line/README.md.

  Page 9.2.5.4.56 proves this for a total in whole steps, with a margin. Here the steps shrink and the total becomes an area.

  The wave is e^(tζ) + e^(−tζ) = 2·cosh(tζ) with ζ = V + iU, which is 2·cos(zt) for z = U − iV; so V is how far z is off the
  real line. Its two parts fall at a bounded speed, so the area under weight times wave is a number (page 9.2.5.4.59). On each grid the
  whole-step margin holds, the samples settle to the area, and a bound that holds for numbers as close as you like holds for the
  numbers themselves:
      |ζ|⁴·|area|² ≥ (V·F(0)·(1 − e^(−V)))²,
  where the area is that under weight times wave (twice the area under F(t)·cos(zt)), F(1) = 0 and the weight bends down. When F(0) is
  apart from 0, the area is 0 only at V = 0. No step uses the weight's slope.

  Known: that the zeros are real is due to Pólya (1918). The margin: not found stated in a short search (Dec 27, 2026), unsure.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_56__FallingConcaveWeights
import FusedAlgebra.Foundations.Lean_9_2_5_4_59__WeightedArea

namespace Moves.Limits.CosineAreaOffTheLine

open Moves.Limits Moves.Limits.Bracket Moves.Limits.CosOfNumber Moves.Limits.Trig Moves.Limits.PowerOfNumber Moves.Limits.BoxAreas
open Moves.Limits.BracketConstructiveReals Moves.Limits.ExpOfComplex Moves.Limits.Integral Moves.Limits.WeightedArea
open Moves.Limits.FallingConvexWeights Moves.Limits.FallingConcaveWeights
open CircleOp CircleOp.E Lean.Grind
open ComplexNumber (squaredNorm)

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

/-! ## 1. The margin on one grid -/

/-- **The whole-step total**, N equal steps of length δ: δ·(h 0 + Σ h(j+1)·(e^((j+1)δz) + e^(−(j+1)δz))). -/
def cosineSum (h : Nat → BracketConstructiveReal α) (z : BracketConstructiveComplex α) (N : Nat) (δ : BracketConstructiveReal α) : BracketConstructiveComplex α :=
  ComplexNumber.ofReal δ * (ComplexNumber.ofReal (h 0) + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) *
    (expOfComplex (((j + 1 : Nat) : BracketConstructiveComplex α) * (ComplexNumber.ofReal δ * z)) + expOfComplex (-(((j + 1 : Nat) : BracketConstructiveComplex α) * (ComplexNumber.ofReal δ * z))))) N)

/-- **The margin on one grid.** Page 9.2.5.4.56's margin, at the step w = e^(δz) and with N·δ = 1:
    (e^(δv))²·|z|⁴·|total|² ≥ (v·h 0·(1 − e^(−v)))², v the real part of z. -/
theorem whole_step_cosine_total_off_the_line_at_least_a_margin (z : BracketConstructiveComplex α) (forward : (NonnegPart.ofConstructiveReals (α := α)).nonneg z.re)
    (N : Nat) (δ : BracketConstructiveReal α) (δ_nonneg : (NonnegPart.ofConstructiveReals (α := α)).nonneg δ)
    (steps : (N : BracketConstructiveReal α) * δ = 1) (h : Nat → BracketConstructiveReal α) (ends_at_zero : h N = 0)
    (first_fall : (NonnegPart.ofConstructiveReals (α := α)).nonneg (h 0 - h 1))
    (weights_concave : ∀ j, j + 1 < N → (NonnegPart.ofConstructiveReals (α := α)).nonneg (-secondDifference h j)) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (expOfConstructiveReal (δ * z.re) * expOfConstructiveReal (δ * z.re) * (squaredNorm z * squaredNorm z) * squaredNorm (cosineSum h z N δ)
        - (z.re * (h 0 * (1 - expOfConstructiveReal (-z.re)))) * (z.re * (h 0 * (1 - expOfConstructiveReal (-z.re))))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let s : BracketConstructiveComplex α := ComplexNumber.ofReal δ * z
  have s_re : s.re = δ * z.re := by show δ * z.re - 0 * z.im = _; constructive_ring
  have s_im : s.im = δ * z.im := by show δ * z.im + 0 * z.re = _; constructive_ring
  have s_forward : P.nonneg s.re := by rw [s_re]; exact P.mul δ_nonneg forward
  have back := expOfConstructiveReal_mul_neg s.re
  have grown : P.nonneg (expOfConstructiveReal s.re - 1 - s.re) := (congrArg P.nonneg (by constructive_ring)).mp (one_add_le_expOfConstructiveReal _)
  have at_least_one : P.nonneg (expOfConstructiveReal s.re - 1) := (congrArg P.nonneg (by constructive_ring)).mp (P.add grown s_forward)
  have margin := falling_concave_weights_total_off_the_unit_circle_at_least_a_margin P NonnegPart.half_add_half (expOfConstructiveReal_nonneg s.re)
    (expOfConstructiveReal_nonneg (-s.re)) back at_least_one (expOfComplex s) (expOfComplex (-s)) (expOfComplex_mul_neg s) (squaredNorm_expOfComplex s)
    (squaredNorm_expOfComplex (-s)) h N ends_at_zero first_fall weights_concave
  have small := squaredNorm_expOfComplex_sub_one_le s s_forward
  have far_end : expOfConstructiveReal (-s.re) ^ N = expOfConstructiveReal (-z.re) := by
    have e : ∀ n : Nat, expOfConstructiveReal (-s.re) ^ n = expOfConstructiveReal ((n : BracketConstructiveReal α) * -s.re) := fun n => by
      induction n with
      | zero => rw [Semiring.pow_zero, Semiring.natCast_zero, Semiring.zero_mul, expOfConstructiveReal_zero]
      | succ n known => rw [Semiring.pow_succ, known, ← expOfConstructiveReal_add, Semiring.natCast_succ]; congr 1; constructive_ring
    rw [e, s_re]; congr 1
    calc _ = -((N : BracketConstructiveReal α) * δ * z.re) := by constructive_ring
      _ = _ := by rw [steps]; constructive_ring
  have same : cosineSum h z N δ = ComplexNumber.ofReal δ * (ComplexNumber.ofReal (h 0)
      + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) * (expOfComplex s ^ (j + 1) + expOfComplex (-s) ^ (j + 1))) N) := by
    unfold cosineSum; congr 2
    exact rsum_congr N fun j _ => by
      rw [← expOfComplex_natCast_mul s, ← expOfComplex_natCast_mul (-s),
        show ((j + 1 : Nat) : BracketConstructiveComplex α) * -s = -(((j + 1 : Nat) : BracketConstructiveComplex α) * s) by constructive_ring]
  rw [same, show squaredNorm (ComplexNumber.ofReal δ * _) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _,
    show squaredNorm (ComplexNumber.ofReal δ) = δ * δ by show δ * δ + 0 * 0 = _; constructive_ring, ← s_re]
  rw [far_end, show squaredNorm ((expOfComplex s - 1) * ((expOfComplex s - 1) * _)) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _,
    show squaredNorm ((expOfComplex s - 1) * _) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _] at margin
  have size_s : squaredNorm s = δ * δ * squaredNorm z := by
    show s.re * s.re + s.im * s.im = δ * δ * (z.re * z.re + z.im * z.im); rw [s_re, s_im]; constructive_ring
  rw [size_s] at small
  have total_nonneg := ChebyshevCircle.squaredNorm_nonneg P (ComplexNumber.ofReal (h 0)
      + rsum (fun j => ComplexNumber.ofReal (h (j + 1)) * (expOfComplex s ^ (j + 1) + expOfComplex (-s) ^ (j + 1))) N)
  generalize squaredNorm (ComplexNumber.ofReal (h 0) + rsum _ N) = T at margin total_nonneg ⊢
  have step_nonneg := ChebyshevCircle.squaredNorm_nonneg P (expOfComplex s - 1)
  generalize squaredNorm (expOfComplex s - 1) = D at margin small step_nonneg
  have undo : expOfConstructiveReal s.re * expOfConstructiveReal (-s.re) = 1 := back
  generalize expOfConstructiveReal (-s.re) = r' at undo
  generalize expOfConstructiveReal s.re = r at *
  generalize 1 - expOfConstructiveReal (-z.re) = q at *
  generalize squaredNorm z = Z at *
  have wide := P.mul (P.mul small (P.add small (P.two_mul step_nonneg))) total_nonneg
  have tall := P.mul (P.mul grown (P.add grown (P.two_mul s_forward))) (P.mul_self (h 0 * (r * q)))
  have whole := P.mul (P.mul_self (r' * (N : BracketConstructiveReal α))) (P.add (P.add wide margin) tall)
  refine (congrArg P.nonneg ?_).mp whole
  rw [s_re] at *
  calc _ = (r * r') * (r * r') * ((N : BracketConstructiveReal α) * δ) * ((N : BracketConstructiveReal α) * δ) * (r * r * (Z * Z) * (δ * δ * T))
        - (r * r') * (r * r') * ((N : BracketConstructiveReal α) * δ) * ((N : BracketConstructiveReal α) * δ) * (z.re * (h 0 * q) * (z.re * (h 0 * q))) := by constructive_ring
    _ = _ := by rw [undo, steps]; constructive_ring

/-! ## 2. The waves move at a bounded speed -/

/-- **The pair of waves** e^(tz) + e^(−tz), which is 2·cosh(tz). -/
def twoWaves (z : BracketConstructiveComplex α) (t : BracketConstructiveReal α) : BracketConstructiveComplex α :=
  expOfComplex (ComplexNumber.ofReal t * z) + expOfComplex (-(ComplexNumber.ofReal t * z))

/-- |a + b|² ≤ 2|a|² + 2|b|², for lengths squared. -/
theorem squaredNorm_add_le (P : NonnegPart (BracketConstructiveReal α)) (a b : BracketConstructiveComplex α) :
    P.nonneg (2 * squaredNorm a + 2 * squaredNorm b - squaredNorm (a + b)) := by
  refine (congrArg P.nonneg ?_).mp (ChebyshevCircle.squaredNorm_nonneg P (a - b))
  show (a.re - b.re) * (a.re - b.re) + (a.im - b.im) * (a.im - b.im) = 2 * (a.re * a.re + a.im * a.im) + 2 * (b.re * b.re + b.im * b.im)
    - ((a.re + b.re) * (a.re + b.re) + (a.im + b.im) * (a.im + b.im))
  constructive_ring

/-- **The waves move at a bounded speed**: from x to x + d the pair moves by at most 2·e^(re z)·|z|·d, squared. -/
theorem squaredNorm_twoWaves_sub_le (z : BracketConstructiveComplex α) (forward : (NonnegPart.ofConstructiveReals (α := α)).nonneg z.re)
    (x d : BracketConstructiveReal α) (start_nonneg : (NonnegPart.ofConstructiveReals (α := α)).nonneg x) (step_nonneg : (NonnegPart.ofConstructiveReals (α := α)).nonneg d)
    (end_at_most_one : (NonnegPart.ofConstructiveReals (α := α)).nonneg (1 - (x + d))) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (4 * (expOfConstructiveReal z.re * expOfConstructiveReal z.re * squaredNorm z) * (d * d) - squaredNorm (twoWaves z (x + d) - twoWaves z x)) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let j : BracketConstructiveComplex α := ComplexNumber.ofReal d * z
  let i : BracketConstructiveComplex α := ComplexNumber.ofReal x * z
  have sum : (ComplexNumber.ofReal (x + d) * z : BracketConstructiveComplex α) = i + j := by
    show _ = ComplexNumber.ofReal x * z + ComplexNumber.ofReal d * z
    rw [ComplexNumber.ofReal_mul_eq_re_im, ComplexNumber.ofReal_mul_eq_re_im, ComplexNumber.ofReal_mul_eq_re_im]
    exact ComplexNumber.ext (by show (x + d) * z.re = x * z.re + d * z.re; constructive_ring) (by show (x + d) * z.im = x * z.im + d * z.im; constructive_ring)
  have i_re : i.re = x * z.re := by show (ComplexNumber.ofReal x * z).re = _; rw [ComplexNumber.ofReal_mul_eq_re_im]
  have j_re : j.re = d * z.re := by show (ComplexNumber.ofReal d * z).re = _; rw [ComplexNumber.ofReal_mul_eq_re_im]
  have undo := expOfComplex_mul_neg j
  have change : twoWaves z (x + d) - twoWaves z x = expOfComplex i * (expOfComplex j - 1) + expOfComplex (-(i + j)) * (1 - expOfComplex j) := by
    show expOfComplex (ComplexNumber.ofReal (x + d) * z) + expOfComplex (-(ComplexNumber.ofReal (x + d) * z)) - (expOfComplex i + expOfComplex (-i)) = _
    rw [sum, expOfComplex_add, show -(i + j) = -i + -j by constructive_ring, expOfComplex_add]
    refine Eq.symm ?_
    calc _ = expOfComplex i * expOfComplex j + expOfComplex (-i) * expOfComplex (-j) - expOfComplex i - expOfComplex (-i) * (expOfComplex j * expOfComplex (-j)) := by constructive_ring
      _ = _ := by rw [undo]; constructive_ring
  have small := squaredNorm_expOfComplex_sub_one_le j (by rw [j_re]; exact P.mul step_nonneg forward)
  have size_j : squaredNorm j = d * d * squaredNorm z := by
    show squaredNorm (ComplexNumber.ofReal d * z) = _; rw [ComplexNumber.ofReal_mul_eq_re_im]
    show d * z.re * (d * z.re) + d * z.im * (d * z.im) = d * d * (z.re * z.re + z.im * z.im); constructive_ring
  have Z0 := ChebyshevCircle.squaredNorm_nonneg P z
  have e0 := fun t : BracketConstructiveReal α => expOfConstructiveReal_nonneg t
  rw [size_j] at small
  -- an arrow of length G, moved by the step: at most E·d·|z| when G·e^(j) ≤ E
  have moved : ∀ G : BracketConstructiveReal α, P.nonneg G → P.nonneg (expOfConstructiveReal z.re - G * expOfConstructiveReal j.re) →
      P.nonneg (expOfConstructiveReal z.re * expOfConstructiveReal z.re * squaredNorm z * (d * d) - G * G * squaredNorm (expOfComplex j - 1)) := fun G hG reach => by
    have p := P.mul hG (e0 j.re)
    have wide := P.mul (P.mul reach (P.add reach (P.two_mul p))) (P.mul (P.mul_self d) Z0)
    exact (congrArg P.nonneg (by constructive_ring)).mp (P.add wide (P.mul (P.mul hG hG) small))
  have xz := P.mul start_nonneg forward
  have dz := P.mul step_nonneg forward
  have E1 := expOfConstructiveReal_sub_one_nonneg forward
  have one : P.nonneg (expOfConstructiveReal z.re * expOfConstructiveReal z.re * squaredNorm z * (d * d) - squaredNorm (expOfComplex i * (expOfComplex j - 1))) := by
    rw [show squaredNorm (expOfComplex i * (expOfComplex j - 1)) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, squaredNorm_expOfComplex]
    refine moved _ (e0 _) ?_
    have whole : expOfConstructiveReal z.re = expOfConstructiveReal i.re * expOfConstructiveReal j.re * expOfConstructiveReal ((1 - (x + d)) * z.re) := by
      rw [← expOfConstructiveReal_add, ← expOfConstructiveReal_add, i_re, j_re]; congr 1; constructive_ring
    rw [whole]
    exact (congrArg P.nonneg (by constructive_ring)).mp (P.mul (P.mul (e0 i.re) (e0 j.re)) (expOfConstructiveReal_sub_one_nonneg (P.mul end_at_most_one forward)))
  have two : P.nonneg (expOfConstructiveReal z.re * expOfConstructiveReal z.re * squaredNorm z * (d * d) - squaredNorm (expOfComplex (-(i + j)) * (1 - expOfComplex j))) := by
    rw [show squaredNorm (expOfComplex (-(i + j)) * (1 - expOfComplex j)) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, squaredNorm_expOfComplex,
      show squaredNorm (1 - expOfComplex j) = squaredNorm (expOfComplex j - 1) by
        show (1 - (expOfComplex j).re) * (1 - (expOfComplex j).re) + (0 - (expOfComplex j).im) * (0 - (expOfComplex j).im)
          = ((expOfComplex j).re - 1) * ((expOfComplex j).re - 1) + ((expOfComplex j).im - 0) * ((expOfComplex j).im - 0)
        constructive_ring]
    refine moved _ (e0 _) ?_
    have shrunk : expOfConstructiveReal (-(i + j)).re * expOfConstructiveReal j.re = expOfConstructiveReal (-(x * z.re)) := by
      rw [← expOfConstructiveReal_add]; congr 1; show -(i.re + j.re) + j.re = _; rw [i_re]; constructive_ring
    rw [shrunk]
    have under : P.nonneg (1 - expOfConstructiveReal (-(x * z.re))) := by
      have b := expOfConstructiveReal_mul_neg (x * z.re)
      refine (congrArg P.nonneg ?_).mp (P.mul (e0 (-(x * z.re))) (expOfConstructiveReal_sub_one_nonneg xz))
      calc _ = expOfConstructiveReal (x * z.re) * expOfConstructiveReal (-(x * z.re)) - expOfConstructiveReal (-(x * z.re)) := by constructive_ring
        _ = _ := by rw [b]
    exact (congrArg P.nonneg (by constructive_ring)).mp (P.add E1 under)
  rw [change]
  exact (congrArg P.nonneg (by constructive_ring)).mp (P.add (P.add (P.two_mul one) (P.two_mul two)) (squaredNorm_add_le P (expOfComplex i * (expOfComplex j - 1)) (expOfComplex (-(i + j)) * (1 - expOfComplex j))))

/-- The complex number V + iU of two bracketed numbers. -/
def complexOfNumbers (V U : Bracket α) : BracketConstructiveComplex α := ⟨BracketConstructiveReal.mk V, BracketConstructiveReal.mk U⟩

omit [OrderedFieldFacts.WholeNumbersUnbounded α] in
/-- Scaling a bracket by a fraction multiplies its number by that fraction. -/
theorem mk_scale (c : α) (X : Bracket α) : BracketConstructiveReal.mk (scale c X) = BracketConstructiveReal.ofQ c * BracketConstructiveReal.mk X :=
  BracketConstructiveReal.sound (equal_of_points fun n => ⟨_, _, scale_holds _ (holds_lo _ n), mul_holds (ofRat_holds _ n) (holds_lo _ n), rfl⟩)

/-- The real part of e^(tζ) + e^(−tζ), ζ = V + iU, as a bracket. -/
def waveRe (V U : Bracket α) (t : α) : Bracket α :=
  add (mul (expOfNumber (scale t V)) (cosOfNumber (scale t U))) (mul (expOfNumber (neg (scale t V))) (cosOfNumber (neg (scale t U))))

/-- The imaginary part of e^(tζ) + e^(−tζ), ζ = V + iU, as a bracket. -/
def waveIm (V U : Bracket α) (t : α) : Bracket α :=
  add (mul (expOfNumber (scale t V)) (sinOfNumber (scale t U))) (mul (expOfNumber (neg (scale t V))) (sinOfNumber (neg (scale t U))))

/-- The two brackets are the two parts of the pair of waves. -/
theorem twoWaves_eq (V U : Bracket α) (t : α) :
    twoWaves (complexOfNumbers V U) (BracketConstructiveReal.ofQ t) = ⟨BracketConstructiveReal.mk (waveRe V U t), BracketConstructiveReal.mk (waveIm V U t)⟩ := by
  unfold twoWaves; rw [ComplexNumber.ofReal_mul_eq_re_im]
  show expOfComplex ⟨BracketConstructiveReal.ofQ t * BracketConstructiveReal.mk V, BracketConstructiveReal.ofQ t * BracketConstructiveReal.mk U⟩
    + expOfComplex (-⟨BracketConstructiveReal.ofQ t * BracketConstructiveReal.mk V, BracketConstructiveReal.ofQ t * BracketConstructiveReal.mk U⟩) = _
  rw [← mk_scale, ← mk_scale]; rfl

/-- A fraction at or above 2·e^V·|ζ|, the fastest the waves can move. -/
def twoWavesChangeBound (V U : Bracket α) : α :=
  (scale 4 (mul (mul (expOfNumber V) (expOfNumber V)) (add (mul V V) (mul U U)))).hi 0 + 1

/-- Its square is at or above 4·(e^V)²·|ζ|². -/
theorem twoWavesChangeBound_sq (V U : Bracket α) : 0 ≤ twoWavesChangeBound V U ∧ (NonnegPart.ofConstructiveReals (α := α)).nonneg
    (BracketConstructiveReal.ofQ (twoWavesChangeBound V U) * BracketConstructiveReal.ofQ (twoWavesChangeBound V U)
      - 4 * (expOfConstructiveReal (complexOfNumbers V U).re * expOfConstructiveReal (complexOfNumbers V U).re * squaredNorm (complexOfNumbers V U))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let B : Bracket α := scale 4 (mul (mul (expOfNumber V) (expOfNumber V)) (add (mul V V) (mul U U)))
  have is_B : BracketConstructiveReal.mk B = 4 * (expOfConstructiveReal (complexOfNumbers V U).re * expOfConstructiveReal (complexOfNumbers V U).re * squaredNorm (complexOfNumbers V U)) := mk_scale 4 _
  have B0 : ofRat (0 : α) ≤ B := (NonnegPart.le_iff_nonneg _ _).2 (by
    refine (congrArg P.nonneg ?_).mp (P.two_mul (P.two_mul (P.mul (P.mul_self (expOfConstructiveReal (complexOfNumbers V U).re)) (ChebyshevCircle.squaredNorm_nonneg P (complexOfNumbers V U)))))
    rw [is_B]; show _ = _ - (0 : BracketConstructiveReal α); constructive_ring)
  have q0 : 0 ≤ B.hi 0 := B0 0
  have q1 : twoWavesChangeBound V U = B.hi 0 + 1 := rfl
  refine ⟨by rw [q1]; constructive_linarith, ?_⟩
  have above := (NonnegPart.le_iff_nonneg _ _).1 (RisingFalling.le_ofRat_hi B 0)
  rw [is_B] at above
  have room := P.add (ofQ_nonneg (OrderedFieldFacts.mul_nonneg q0 q0)) (P.add (ofQ_nonneg q0) P.one)
  refine (congrArg P.nonneg ?_).mp (P.add above room)
  rw [q1, BracketConstructiveReal.ofQ_add, BracketConstructiveReal.ofQ_mul]
  show BracketConstructiveReal.ofQ (B.hi 0) - _ + _ = (BracketConstructiveReal.ofQ (B.hi 0) + 1) * (BracketConstructiveReal.ofQ (B.hi 0) + 1) - _
  constructive_ring

/-- Each part falls by at most speed times distance. -/
theorem waveRe_sub_le_and_waveIm_sub_le (V U : Bracket α) (nonnegative : ofRat (0 : α) ≤ V) (x y : α) (start_nonneg : 0 ≤ x) (ordered : x ≤ y) (end_at_most_one : y ≤ 1) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ (twoWavesChangeBound V U * (y - x))
        - (BracketConstructiveReal.mk (waveRe V U x) - BracketConstructiveReal.mk (waveRe V U y))) ∧
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ (twoWavesChangeBound V U * (y - x))
        - (BracketConstructiveReal.mk (waveIm V U x) - BracketConstructiveReal.mk (waveIm V U y))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  obtain ⟨C0, C2⟩ := twoWavesChangeBound_sq V U
  have d0 : 0 ≤ y - x := by constructive_linarith
  have forward : P.nonneg (complexOfNumbers V U).re := (congrArg P.nonneg (show BracketConstructiveReal.mk V - 0 = BracketConstructiveReal.mk V by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 nonnegative)
  have step := squaredNorm_twoWaves_sub_le (complexOfNumbers V U) forward (BracketConstructiveReal.ofQ x) (BracketConstructiveReal.ofQ (y - x)) (ofQ_nonneg start_nonneg) (ofQ_nonneg d0)
    (by rw [← BracketConstructiveReal.ofQ_add]; exact (congrArg P.nonneg (BracketConstructiveReal.ofQ_sub 1 _)).mp (ofQ_nonneg (by constructive_linarith)))
  rw [← BracketConstructiveReal.ofQ_add, show x + (y - x) = y by constructive_ring, twoWaves_eq, twoWaves_eq] at step
  have bound := P.add (P.mul C2 (P.mul_self (BracketConstructiveReal.ofQ (y - x)))) step
  have product : BracketConstructiveReal.ofQ (twoWavesChangeBound V U * (y - x)) = BracketConstructiveReal.ofQ (twoWavesChangeBound V U) * BracketConstructiveReal.ofQ (y - x) := BracketConstructiveReal.ofQ_mul _ _
  have reach := ofQ_nonneg (OrderedFieldFacts.mul_nonneg C0 d0)
  rw [product] at reach ⊢
  generalize BracketConstructiveReal.ofQ (twoWavesChangeBound V U) = C at *
  generalize BracketConstructiveReal.ofQ (y - x) = d at *
  generalize BracketConstructiveReal.mk (waveRe V U x) = p at *
  generalize BracketConstructiveReal.mk (waveRe V U y) = q at *
  generalize BracketConstructiveReal.mk (waveIm V U x) = p' at *
  generalize BracketConstructiveReal.mk (waveIm V U y) = q' at *
  have split : squaredNorm ((⟨q, q'⟩ : BracketConstructiveComplex α) - ⟨p, p'⟩) = (p - q) * (p - q) + (p' - q') * (p' - q') := by
    show (q - p) * (q - p) + (q' - p') * (q' - p') = _; constructive_ring
  rw [split] at bound
  exact ⟨nonneg_sub_of_sq _ _ reach ((congrArg P.nonneg (by constructive_ring)).mp (P.add bound (P.mul_self (p' - q')))),
    nonneg_sub_of_sq _ _ reach ((congrArg P.nonneg (by constructive_ring)).mp (P.add bound (P.mul_self (p - q))))⟩

/-- At t = 0 the pair is 2. -/
theorem twoWaves_zero (z : BracketConstructiveComplex α) : twoWaves z 0 = ⟨2, 0⟩ := by
  have z0 : ComplexNumber.ofReal (0 : BracketConstructiveReal α) * z = 0 := by
    show (0 : BracketConstructiveComplex α) * z = 0; constructive_ring
  unfold twoWaves; rw [z0, show -(0 : BracketConstructiveComplex α) = 0 by constructive_ring, expOfComplex_zero]
  exact ComplexNumber.ext (by show (1 : BracketConstructiveReal α) + 1 = 2; constructive_ring) (by show (0 : BracketConstructiveReal α) + 0 = 0; constructive_ring)

/-- X ≤ Y + Z, read off Z − (X − Y) not being negative. -/
theorem le_add_of_nonneg_sub {X Y Z : Bracket α} (gap_nonneg : (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.mk Z - (BracketConstructiveReal.mk X - BracketConstructiveReal.mk Y))) :
    X ≤ add Y Z := (NonnegPart.le_iff_nonneg _ _).2 ((congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg (by rw [← BracketConstructiveReal.mk_add]; constructive_ring)).mp gap_nonneg)

/-- The real part of the waves, as a curve of bounded fall. -/
def waveReCurve (V U : Bracket α) (nonnegative : ofRat (0 : α) ≤ V) : CurveOfBoundedFall α where
  value := waveRe V U
  speed := twoWavesChangeBound V U
  speed_nonneg := (twoWavesChangeBound_sq V U).1
  falls_at_most x y hx hxy hy := le_add_of_nonneg_sub (waveRe_sub_le_and_waveIm_sub_le V U nonnegative x y hx hxy hy).1

/-- The imaginary part of the waves, as a curve of bounded fall. -/
def waveImCurve (V U : Bracket α) (nonnegative : ofRat (0 : α) ≤ V) : CurveOfBoundedFall α where
  value := waveIm V U
  speed := twoWavesChangeBound V U
  speed_nonneg := (twoWavesChangeBound_sq V U).1
  falls_at_most x y hx hxy hy := le_add_of_nonneg_sub (waveRe_sub_le_and_waveIm_sub_le V U nonnegative x y hx hxy hy).2

/-! ## 3. The cosine area, and the limit -/

/-- **Twice the cosine area** of a weight F at z = U − iV: 2·∫₀¹ F(t)·cos(zt) dt.
    Formal: the pair of weighted areas under F·Re(e^(tζ) + e^(−tζ)) and F·Im(e^(tζ) + e^(−tζ)), ζ = V + iU.
    Standard terms: the cosine transform of F at a complex frequency; the characteristic function of the even weight F(|t|). -/
def cosineArea (F : FallingWeight α) (V U : Bracket α) (nonnegative : ofRat (0 : α) ≤ V) : BracketConstructiveComplex α :=
  ⟨weightedArea F (waveReCurve V U nonnegative), weightedArea F (waveImCurve V U nonnegative)⟩

/-- A whole number as a complex number is the whole number on the real line. -/
theorem natCast_ofReal (j : Nat) : ((j : Nat) : BracketConstructiveComplex α) = ComplexNumber.ofReal ((j : Nat) : BracketConstructiveReal α) := rfl

/-- The whole-step total is the sampled sum with one box δ·F(0) taken away. -/
theorem cosineSum_eq_sampleSum (F : FallingWeight α) (V U : Bracket α) (n : Nat) (last : F.heightAt 1 = 0) :
    cosineSum (fun j => F.heightAt (boxPoint 0 1 n j)) (complexOfNumbers V U) (boxCount n) (BracketConstructiveReal.ofQ (boxWidth (0 : α) 1 n))
      = ⟨sampleSum (a := 0) (b := 1) (fun t => F.heightAt t * BracketConstructiveReal.mk (waveRe V U t)) n, sampleSum (a := 0) (b := 1) (fun t => F.heightAt t * BracketConstructiveReal.mk (waveIm V U t)) n⟩
        - ComplexNumber.ofReal (BracketConstructiveReal.ofQ (boxWidth (0 : α) 1 n) * F.heightAt 0) := by
  let H : Nat → BracketConstructiveComplex α := fun j => ComplexNumber.ofReal (F.heightAt (boxPoint 0 1 n j)) * twoWaves (complexOfNumbers V U) (BracketConstructiveReal.ofQ (boxPoint 0 1 n j))
  let δ : BracketConstructiveComplex α := ComplexNumber.ofReal (BracketConstructiveReal.ofQ (boxWidth (0 : α) 1 n))
  have samples : (⟨sampleSum (a := 0) (b := 1) (fun t => F.heightAt t * BracketConstructiveReal.mk (waveRe V U t)) n, sampleSum (a := 0) (b := 1) (fun t => F.heightAt t * BracketConstructiveReal.mk (waveIm V U t)) n⟩ : BracketConstructiveComplex α)
      = δ * rsum H (boxCount n) := by
    rw [← rsum_mul]
    refine ComplexNumber.ext ?_ ?_
    · rw [map_rsum (fun z : BracketConstructiveComplex α => z.re) rfl (fun _ _ => rfl)]
      exact rsum_congr _ fun j _ => by
        show F.heightAt _ * _ * _ = (δ * (ComplexNumber.ofReal _ * twoWaves _ _)).re
        rw [twoWaves_eq]
        show _ = BracketConstructiveReal.ofQ _ * (F.heightAt _ * _ - 0 * _) - 0 * _
        constructive_ring
    · rw [map_rsum (fun z : BracketConstructiveComplex α => z.im) rfl (fun _ _ => rfl)]
      exact rsum_congr _ fun j _ => by
        show F.heightAt _ * _ * _ = (δ * (ComplexNumber.ofReal _ * twoWaves _ _)).im
        rw [twoWaves_eq]
        show _ = BracketConstructiveReal.ofQ _ * (F.heightAt _ * _ + 0 * _) + 0 * _
        constructive_ring
  have ends : H (boxCount n) = 0 := by
    show ComplexNumber.ofReal (F.heightAt (boxPoint 0 1 n (boxCount n))) * _ = 0
    rw [BoxAreas.boxPoint_count, last]; show (0 : BracketConstructiveComplex α) * _ = 0; constructive_ring
  have begins : H 0 = 2 * ComplexNumber.ofReal (F.heightAt 0) := by
    show ComplexNumber.ofReal (F.heightAt (boxPoint 0 1 n 0)) * twoWaves _ _ = _
    rw [BoxAreas.boxPoint_zero, show BracketConstructiveReal.ofQ (0 : α) = 0 from rfl, twoWaves_zero, ComplexNumber.ofReal_mul_eq_re_im]
    exact ComplexNumber.ext (by show F.heightAt 0 * 2 = 2 * F.heightAt 0 - 0 * 0; constructive_ring) (by show F.heightAt 0 * 0 = 2 * 0 + 0 * F.heightAt 0; constructive_ring)
  have shifted : rsum H (boxCount n) = 2 * ComplexNumber.ofReal (F.heightAt 0) + rsum (fun j => H (j + 1)) (boxCount n) := by
    have a := rsum_shift H (boxCount n)
    rw [show rsum H (boxCount n + 1) = rsum H (boxCount n) + H (boxCount n) from rfl, ends, begins] at a
    rw [← a]; constructive_ring
  rw [samples, shifted]
  unfold cosineSum
  have inner : rsum (fun j => H (j + 1)) (boxCount n) = rsum (fun j => ComplexNumber.ofReal (F.heightAt (boxPoint 0 1 n (j + 1))) *
      (expOfComplex (((j + 1 : Nat) : BracketConstructiveComplex α) * (δ * complexOfNumbers V U)) + expOfComplex (-(((j + 1 : Nat) : BracketConstructiveComplex α) * (δ * complexOfNumbers V U))))) (boxCount n) :=
    rsum_congr _ fun j _ => by
      show _ * twoWaves _ _ = _
      unfold twoWaves
      have at_point : ComplexNumber.ofReal (BracketConstructiveReal.ofQ (boxPoint (0 : α) 1 n (j + 1))) = ((j + 1 : Nat) : BracketConstructiveComplex α) * δ := by
        rw [natCast_ofReal, ComplexNumber.ofReal_mul_eq_re_im]
        refine ComplexNumber.ext ?_ (by show (0 : BracketConstructiveReal α) = _ * 0; constructive_ring)
        show BracketConstructiveReal.ofQ (0 + ((j + 1 : Nat) : α) * boxWidth 0 1 n) = BracketConstructiveReal.ofQ ((j + 1 : Nat) : α) * BracketConstructiveReal.ofQ (boxWidth 0 1 n)
        rw [← BracketConstructiveReal.ofQ_mul]; congr 1; constructive_ring
      rw [at_point, Semiring.mul_assoc]
  rw [inner, show ComplexNumber.ofReal (BracketConstructiveReal.ofQ (boxWidth (0 : α) 1 n) * F.heightAt 0) = δ * ComplexNumber.ofReal (F.heightAt 0) by
    show _ = ComplexNumber.ofReal _ * _; rw [ComplexNumber.ofReal_mul_eq_re_im]; exact ComplexNumber.ext rfl (by show (0 : BracketConstructiveReal α) = _ * 0; constructive_ring)]
  show δ * (ComplexNumber.ofReal (F.heightAt (boxPoint 0 1 n 0)) + _) = _
  rw [BoxAreas.boxPoint_zero]
  have key : ∀ o S : BracketConstructiveComplex α, δ * (o + S) = δ * (2 * o + S) - δ * o := fun o S => by constructive_ring
  exact key _ _

/-- For any ε > 0 and factor ≥ 0 there is a q in (0, 1] with 4·factor·q ≤ ε. -/
theorem exists_mul_le (ε factor : α) (positive : 0 < ε) (nonnegative : 0 ≤ factor) : ∃ q : α, 0 < q ∧ q ≤ 1 ∧ 4 * (factor * q) ≤ ε := by
  have D : 0 < 4 * (factor + 1) + ε := by constructive_linarith
  have i := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt D)
  have ipos := OrderedFieldFacts.inv_pos_of_pos D
  have a := OrderedFieldFacts.mul_nonneg (show 0 ≤ 4 * (factor + 1) by constructive_linarith) (OrderedFieldFacts.le_of_lt ipos)
  have b := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt positive) (OrderedFieldFacts.le_of_lt ipos)
  refine ⟨ε * (4 * (factor + 1) + ε)⁻¹, OrderedFieldFacts.mul_pos positive ipos, ?_, ?_⟩
  · have e : (4 * (factor + 1) + ε) * (4 * (factor + 1) + ε)⁻¹ = 4 * (factor + 1) * (4 * (factor + 1) + ε)⁻¹ + ε * (4 * (factor + 1) + ε)⁻¹ := by constructive_ring
    rw [i] at e; constructive_linarith
  · have c := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt positive) (show 0 ≤ 4 * (4 * (factor + 1) + ε)⁻¹ + ε * (4 * (factor + 1) + ε)⁻¹ by constructive_linarith)
    have e : ε * ((4 * (factor + 1) + ε) * (4 * (factor + 1) + ε)⁻¹) = 4 * (factor * (ε * (4 * (factor + 1) + ε)⁻¹)) + ε * (4 * (4 * (factor + 1) + ε)⁻¹ + ε * (4 * (factor + 1) + ε)⁻¹) := by constructive_ring
    rw [i] at e; constructive_linarith

/-- From some grid on, the boxes are thinner than q. -/
theorem exists_forall_boxWidth_le (q : α) (positive : 0 < q) : ∃ N, ∀ n, N ≤ n → boxWidth (0 : α) 1 n ≤ q := by
  obtain ⟨N, small⟩ := halving_to_zero (fun j => boxWidth (0 : α) 1 j) (fun j => by show boxWidth 0 1 j / 2 * 2 ≤ boxWidth 0 1 j; constructive_linarith) q positive
  exact ⟨N, fun n late => OrderedFieldFacts.le_trans (boxWidth_anti (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) late) small⟩

/-- **A bound survives the limit.** If numbers as close as you like to 1, A and B satisfy e·Z²·(a² + b²) ≥ M, then
    Z²·(A² + B²) ≥ M. -/
theorem nonneg_sub_of_forall_exists_sizeAtMostFraction (Z M A B : BracketConstructiveReal α)
    (close : ∀ η : α, 0 < η → η ≤ 1 → ∃ e a b : BracketConstructiveReal α, SizeAtMostFraction (e - 1) η ∧ SizeAtMostFraction (a - A) η ∧ SizeAtMostFraction (b - B) η ∧
      (NonnegPart.ofConstructiveReals (α := α)).nonneg (e * (Z * Z) * (a * a + b * b) - M)) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (Z * Z * (A * A + B * B) - M) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  refine nonneg_of_nonneg_add_ofQ _ fun ε positive => ?_
  obtain ⟨z, z0, hZ⟩ := exists_sizeAtMostFraction (Z * Z)
  obtain ⟨g, g0, hA⟩ := exists_sizeAtMostFraction A
  obtain ⟨l, l0, hB⟩ := exists_sizeAtMostFraction B
  let t := (g + 1) * (g + 1) + (l + 1) * (l + 1)
  let factor := z * t + (z * (g + 1 + g) + z * (l + 1 + l))
  have t0 : 0 ≤ t := OrderedFieldFacts.add_nonneg (OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)) (OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith))
  have factor_nonneg : 0 ≤ factor := OrderedFieldFacts.add_nonneg (OrderedFieldFacts.mul_nonneg z0 t0) (OrderedFieldFacts.add_nonneg
    (OrderedFieldFacts.mul_nonneg z0 (by constructive_linarith)) (OrderedFieldFacts.mul_nonneg z0 (by constructive_linarith)))
  obtain ⟨η, η0, η1, small⟩ := exists_mul_le ε factor positive factor_nonneg
  obtain ⟨e, a, b, he, ha, hb, margin⟩ := close η η0 η1
  have ha' : SizeAtMostFraction a (g + 1) := sizeAtMostFraction_mono (sizeAtMostFraction_congr (by constructive_ring) (sizeAtMostFraction_add hA ha)) (by constructive_linarith)
  have hb' : SizeAtMostFraction b (l + 1) := sizeAtMostFraction_mono (sizeAtMostFraction_congr (by constructive_ring) (sizeAtMostFraction_add hB hb)) (by constructive_linarith)
  have whole := sizeAtMostFraction_add (sizeAtMostFraction_mul hZ (sizeAtMostFraction_mul he (sizeAtMostFraction_add (sizeAtMostFraction_mul ha' ha') (sizeAtMostFraction_mul hb' hb'))))
    (sizeAtMostFraction_add (sizeAtMostFraction_mul hZ (sizeAtMostFraction_mul ha (sizeAtMostFraction_add ha' hA))) (sizeAtMostFraction_mul hZ (sizeAtMostFraction_mul hb (sizeAtMostFraction_add hb' hB))))
  have gap : SizeAtMostFraction (e * (Z * Z) * (a * a + b * b) - Z * Z * (A * A + B * B)) ε := by
    refine sizeAtMostFraction_mono (sizeAtMostFraction_congr (by constructive_ring) whole) ?_
    have factorη := OrderedFieldFacts.mul_nonneg factor_nonneg (OrderedFieldFacts.le_of_lt η0)
    have e : z * (η * ((g + 1) * (g + 1) + (l + 1) * (l + 1))) + (z * (η * (g + 1 + g)) + z * (η * (l + 1 + l))) = factor * η := by
      show _ = (z * ((g + 1) * (g + 1) + (l + 1) * (l + 1)) + (z * (g + 1 + g) + z * (l + 1 + l))) * η; constructive_ring
    rw [e]; constructive_linarith
  exact (congrArg P.nonneg (by constructive_ring)).mp (P.add margin gap.1)

/-- **The cosine area keeps its distance from zero off the line.**
    Plain words: if a weight on [0, 1] falls to 0 and bends down, then off the real line twice its cosine area is at least a stated
    amount, which grows with the height it starts at.
    Formal: |ζ|⁴·|cosineArea|² ≥ (V·F(0)·(1 − e^(−V)))² for ζ = V + iU, V ≥ 0, F(1) = 0 and 2F(x + d) ≥ F(x) + F(x + 2d).
    Standard terms: the zeros of the cosine transform of a concave decreasing density are real (Pólya 1918). -/
theorem cosine_area_of_falling_concave_weight_off_the_line_at_least_a_margin (F : FallingWeight α) (V U : Bracket α) (nonnegative : ofRat (0 : α) ≤ V) (last : F.heightAt 1 = 0)
    (weight_concave : ∀ x d : α, 0 ≤ x → 0 ≤ d → x + d + d ≤ 1 →
      (NonnegPart.ofConstructiveReals (α := α)).nonneg (2 * F.heightAt (x + d) - F.heightAt x - F.heightAt (x + d + d))) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (squaredNorm (complexOfNumbers V U) * squaredNorm (complexOfNumbers V U) * squaredNorm (cosineArea F V U nonnegative)
        - ((complexOfNumbers V U).re * (F.heightAt 0 * (1 - expOfConstructiveReal (-(complexOfNumbers V U).re)))) * ((complexOfNumbers V U).re * (F.heightAt 0 * (1 - expOfConstructiveReal (-(complexOfNumbers V U).re))))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let z := complexOfNumbers V U
  have forward : P.nonneg z.re := (congrArg P.nonneg (show BracketConstructiveReal.mk V - 0 = BracketConstructiveReal.mk V by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 nonnegative)
  refine nonneg_sub_of_forall_exists_sizeAtMostFraction (squaredNorm z) _ (cosineArea F V U nonnegative).re (cosineArea F V U nonnegative).im fun η positive _ => ?_
  -- bounds for the first weight and for the growth
  obtain ⟨f, f0, hF⟩ := exists_sizeAtMostFraction (F.heightAt 0)
  let r1 := expOfConstructiveReal z.re
  obtain ⟨g, g0, hG⟩ := exists_sizeAtMostFraction (2 * z.re * (r1 * r1))
  obtain ⟨q, q0, q1, small⟩ := exists_mul_le η (f + g) positive (by constructive_linarith)
  obtain ⟨N0, thin⟩ := exists_forall_boxWidth_le q q0
  have half : 0 < η * (1 / 2) := OrderedFieldFacts.mul_pos positive (OrderedFieldFacts.one_div_pos (by constructive_linarith))
  have halves : η * (1 / 2) + η * (1 / 2) = η := by
    calc _ = η * (2 * (1 / 2)) := by constructive_ring
      _ = η := by rw [OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt (by constructive_linarith))]; constructive_ring
  obtain ⟨N1, near_re⟩ := sample_sums_settle_to_the_weighted_area F (waveReCurve V U nonnegative) _ half
  obtain ⟨N2, near_im⟩ := sample_sums_settle_to_the_weighted_area F (waveImCurve V U nonnegative) _ half
  let n := N0 + N1 + N2
  have w1 := thin n (by show N0 ≤ N0 + N1 + N2; constructive_linarith)
  have hre := near_re n (by show N1 ≤ N0 + N1 + N2; constructive_linarith)
  have him := near_im n (by show N2 ≤ N0 + N1 + N2; constructive_linarith)
  let w := boxWidth (0 : α) 1 n
  have w0 : 0 ≤ w := boxWidth_nonneg (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) n
  let δ := BracketConstructiveReal.ofQ w
  have δ0 : P.nonneg δ := ofQ_nonneg w0
  have hδ : SizeAtMostFraction δ q := ⟨(congrArg P.nonneg (BracketConstructiveReal.ofQ_sub q w)).mp (ofQ_nonneg (show 0 ≤ q - w by constructive_linarith)),
    P.add (ofQ_nonneg (OrderedFieldFacts.le_of_lt q0)) δ0⟩
  have hdF : SizeAtMostFraction (δ * F.heightAt 0) (η * (1 / 2)) := by
    refine sizeAtMostFraction_mono (sizeAtMostFraction_mul hδ hF) ?_
    have := OrderedFieldFacts.mul_nonneg g0 (OrderedFieldFacts.le_of_lt q0)
    have := OrderedFieldFacts.mul_nonneg f0 (OrderedFieldFacts.le_of_lt q0)
    have e : (f + g) * q = q * f + g * q := by constructive_ring
    have e' : f * q = q * f := by constructive_ring
    rw [e] at small; constructive_linarith
  -- the whole-step total on this grid
  let S := cosineSum (fun j => F.heightAt (boxPoint 0 1 n j)) z (boxCount n) δ
  have points : ∀ j, boxPoint (0 : α) 1 n (j + 1) = boxPoint 0 1 n j + w := fun j => BoxAreas.boxPoint_succ 0 1 n j
  have inside : ∀ j, j ≤ boxCount n → 0 ≤ boxPoint (0 : α) 1 n j ∧ boxPoint (0 : α) 1 n j ≤ 1 := fun j h => boxPoint_in (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) n h
  have count_pos : 0 < boxCount n := IntegralRules.boxCount_pos n
  have margin := whole_step_cosine_total_off_the_line_at_least_a_margin z forward (boxCount n) δ δ0
    (by show BracketConstructiveReal.ofQ ((boxCount n : Nat) : α) * BracketConstructiveReal.ofQ w = 1
        rw [← BracketConstructiveReal.ofQ_mul, show ((boxCount n : Nat) : α) * w = w * (boxCount n : α) by constructive_ring, boxWidth_mul_count, show (1 : α) - 0 = 1 by constructive_ring]; rfl)
    (fun j => F.heightAt (boxPoint 0 1 n j)) (by show F.heightAt (boxPoint 0 1 n (boxCount n)) = 0; rw [BoxAreas.boxPoint_count, last])
    (by
      have a := inside 0 (Nat.zero_le _); have b := inside 1 count_pos
      show P.nonneg (F.heightAt (boxPoint 0 1 n 0) - F.heightAt (boxPoint 0 1 n 1))
      rw [F.heightAt_eq _ a, F.heightAt_eq _ b]
      exact (NonnegPart.le_iff_nonneg _ _).1 (F.falls _ _ a b (by rw [points 0]; constructive_linarith)))
    (fun j below => by
      have a := inside j (Nat.le_of_lt (Nat.lt_of_succ_lt below)); have b := inside (j + 2) below
      have c := weight_concave (boxPoint 0 1 n j) w a.1 w0 (by rw [← points, ← points]; exact b.2)
      rw [← points, ← points] at c
      exact (congrArg P.nonneg (by show _ = -(F.heightAt (boxPoint 0 1 n j) - 2 * F.heightAt (boxPoint 0 1 n (j + 1)) + F.heightAt (boxPoint 0 1 n (j + 2))); constructive_ring)).mp c)
  have total := cosineSum_eq_sampleSum F V U n last
  have S_re : S.re = sampleSum (a := 0) (b := 1) (fun t => F.heightAt t * BracketConstructiveReal.mk (waveRe V U t)) n - δ * F.heightAt 0 := congrArg ComplexNumber.re total
  have S_im : S.im = sampleSum (a := 0) (b := 1) (fun t => F.heightAt t * BracketConstructiveReal.mk (waveIm V U t)) n := by
    refine (congrArg ComplexNumber.im total).trans ?_
    show _ - (0 : BracketConstructiveReal α) = _; constructive_ring
  refine ⟨expOfConstructiveReal (δ * z.re) * expOfConstructiveReal (δ * z.re), S.re, S.im, ?_, ?_, ?_, ?_⟩
  · -- the growth over one box is at most (2v·e^{2v})·(box width)
    let v := z.re
    let r := expOfConstructiveReal (δ * v)
    have r0 := expOfConstructiveReal_nonneg (δ * v)
    have double0 : P.nonneg (δ * v + δ * v) := P.add (P.mul δ0 forward) (P.mul δ0 forward)
    have rr : expOfConstructiveReal (δ * v + δ * v) = r * r := expOfConstructiveReal_add _ _
    have back := expOfConstructiveReal_mul_neg (δ * v + δ * v)
    rw [rr] at back
    have up : P.nonneg (r * r - 1) := (congrArg P.nonneg (by rw [rr]; constructive_ring)).mp (P.add (one_add_le_expOfConstructiveReal _) double0)
    have low := P.mul (P.mul r0 r0) (one_add_le_expOfConstructiveReal (-(δ * v + δ * v)))
    have low' : P.nonneg (r * r * (δ * v + δ * v) - (r * r - 1)) := (congrArg P.nonneg (by
      calc r * r * (expOfConstructiveReal (-(δ * v + δ * v)) - (1 + -(δ * v + δ * v)))
          = r * r * expOfConstructiveReal (-(δ * v + δ * v)) - r * r + r * r * (δ * v + δ * v) := by constructive_ring
        _ = 1 - r * r + r * r * (δ * v + δ * v) := by rw [back]
        _ = _ := by constructive_ring)).mp low
    -- the rest of the way to e^{2v}
    have rest0 : P.nonneg ((1 - δ) * v + (1 - δ) * v) := by
      have one_sub : P.nonneg (1 - δ) := (congrArg P.nonneg (show (BracketConstructiveReal.ofQ (1 - w)) = 1 - δ from BracketConstructiveReal.ofQ_sub 1 w)).mp (ofQ_nonneg (by constructive_linarith))
      exact P.add (P.mul one_sub forward) (P.mul one_sub forward)
    have split : r1 * r1 = r * r * expOfConstructiveReal ((1 - δ) * v + (1 - δ) * v) := by
      rw [← rr, ← expOfConstructiveReal_add]
      rw [← expOfConstructiveReal_add]; congr 1
      show v + v = _
      constructive_ring
    have bigger : P.nonneg (r1 * r1 - r * r) := by
      have rise := P.add (one_add_le_expOfConstructiveReal ((1 - δ) * v + (1 - δ) * v)) rest0
      refine (congrArg P.nonneg ?_).mp (P.mul (P.mul r0 r0) rise)
      rw [split]; constructive_ring
    have top : P.nonneg (2 * v * (r1 * r1) * δ - (r * r - 1)) :=
      (congrArg P.nonneg (by constructive_ring)).mp (P.add (P.mul bigger double0) low')
    have product := sizeAtMostFraction_mul hG hδ
    have fits : SizeAtMostFraction (r * r - 1) (g * q) := by
      have below : P.nonneg (BracketConstructiveReal.ofQ (g * q) - (r * r - 1)) := (congrArg P.nonneg (by constructive_ring)).mp (P.add product.1 top)
      refine ⟨below, ?_⟩
      exact P.add (ofQ_nonneg (OrderedFieldFacts.mul_nonneg g0 (OrderedFieldFacts.le_of_lt q0))) up
    refine sizeAtMostFraction_mono fits ?_
    have := OrderedFieldFacts.mul_nonneg g0 (OrderedFieldFacts.le_of_lt q0)
    have := OrderedFieldFacts.mul_nonneg f0 (OrderedFieldFacts.le_of_lt q0)
    have e : (f + g) * q = f * q + g * q := by constructive_ring
    rw [e] at small; constructive_linarith
  · exact sizeAtMostFraction_mono (sizeAtMostFraction_congr (by rw [S_re]; show _ + -(δ * F.heightAt 0) = _ - _ - weightedArea F (waveReCurve V U nonnegative); constructive_ring)
      (sizeAtMostFraction_add hre (P.sizeAtMost_neg hdF))) (by rw [halves]; exact OrderedFieldFacts.le_refl)
  · rw [S_im]; exact sizeAtMostFraction_mono him (by constructive_linarith)
  · exact (congrArg P.nonneg (by rw [BoxAreas.boxPoint_zero]; rfl)).mp margin

/-- **A falling, concave weight that starts above 0 has zeros only on the line.**
    Plain words: if a weight on [0, 1] starts above 0, falls to 0 and bends down, its cosine area can be zero only at real z.
    Formal: with F(0) apart from 0, given by its inverse, a cosine area of 0 at z = U − iV, V ≥ 0, gives V = 0. The weight that is 0
    everywhere shows why F(0) has to be apart from 0.
    Standard terms: the zeros of the cosine transform of a concave decreasing density are real (Pólya 1918). -/
theorem cosine_area_of_falling_concave_weight_is_zero_only_on_the_line (F : FallingWeight α) (V U : Bracket α) (nonnegative : ofRat (0 : α) ≤ V) (last : F.heightAt 1 = 0)
    (weight_concave : ∀ x d : α, 0 ≤ x → 0 ≤ d → x + d + d ≤ 1 →
      (NonnegPart.ofConstructiveReals (α := α)).nonneg (2 * F.heightAt (x + d) - F.heightAt x - F.heightAt (x + d + d)))
    {inverse : BracketConstructiveReal α} (starts_apart_from_zero : F.heightAt 0 * inverse = 1)
    (zero : cosineArea F V U nonnegative = 0) : BracketConstructiveReal.mk V = 0 := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have v0 : P.nonneg (BracketConstructiveReal.mk V) := (congrArg P.nonneg (show BracketConstructiveReal.mk V - 0 = BracketConstructiveReal.mk V by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 nonnegative)
  have margin := cosine_area_of_falling_concave_weight_off_the_line_at_least_a_margin F V U nonnegative last weight_concave
  rw [zero, show (complexOfNumbers V U).re = BracketConstructiveReal.mk V from rfl] at margin
  generalize BracketConstructiveReal.mk V = v at *
  generalize complexOfNumbers V U = z at *
  generalize F.heightAt 0 = start at *
  let r := expOfConstructiveReal (-v)
  have flat_total : v * (start * (1 - r)) = 0 := by
    apply P.eq_zero_of_mul_self
    refine P.eq_zero (P.mul_self _) ((congrArg P.nonneg ?_).mp margin)
    show squaredNorm z * squaredNorm z * (0 * 0 + 0 * 0) - _ = _; constructive_ring
  have flat : v * (1 - r) = 0 := by
    calc v * (1 - r) = start * inverse * (v * (1 - r)) := by rw [starts_apart_from_zero]; constructive_ring
      _ = inverse * (v * (start * (1 - r))) := by constructive_ring
      _ = 0 := by rw [flat_total]; constructive_ring
  -- 1 − r ≥ v·r, so v²·r ≤ 0
  have back := expOfConstructiveReal_mul_neg v
  have steep := P.mul (expOfConstructiveReal_nonneg (-v)) (one_add_le_expOfConstructiveReal v)
  have steep' : P.nonneg (1 - r - v * r) := (congrArg P.nonneg (by
    calc r * (expOfConstructiveReal v - (1 + v)) = expOfConstructiveReal v * r - r - v * r := by constructive_ring
      _ = _ := by rw [back])).mp steep
  have small : P.nonneg (-(v * v * r)) := (congrArg P.nonneg (by
    calc v * (1 - r - v * r) = v * (1 - r) - v * v * r := by constructive_ring
      _ = _ := by rw [flat]; constructive_ring)).mp (P.mul v0 steep')
  have square : v * v * r = 0 := P.eq_zero (P.mul (P.mul_self v) (expOfConstructiveReal_nonneg (-v))) small
  apply P.eq_zero_of_mul_self
  calc v * v = v * v * (expOfConstructiveReal v * r) := by rw [back]; constructive_ring
    _ = v * v * r * expOfConstructiveReal v := by constructive_ring
    _ = 0 := by rw [square]; constructive_ring

end Moves.Limits.CosineAreaOffTheLine
