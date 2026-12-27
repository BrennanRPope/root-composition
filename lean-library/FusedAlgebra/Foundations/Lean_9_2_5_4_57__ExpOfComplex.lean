/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_57__ExpOfComplex: e to a complex number, on the constructive reals (tree 9.2.5.4.57)
  =========================================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_57__exp-of-complex/README.md.

  exp, cos and sin as functions on the constructive reals, and e^(x + iy) = eˣ·(cos y + i·sin y) as a pair of them. Adding
  exponents multiplies, the length is e to the real part, and three bounds: 1 + x ≤ eˣ for every x, a weighted mean of two
  powers of e is at least the power at the mean exponent, and |e^z − 1| ≤ e^(re z)·|z| for re z ≥ 0, squared. The last rests on
  the chord being no longer than the arc, 2 − 2·cos x ≤ x², for every constructive real x.

  Known: all of it (Euler 1748). Mathlib: `Complex.exp`, `Complex.exp_add`, `Real.one_sub_sq_div_two_le_cos`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_34__GammaStepOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_10__CosOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__NotNegative
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber
import FusedAlgebra.Topics.Lean_2_2_4__CompoundingLimit

namespace Moves.Limits.ExpOfComplex

open Moves.Limits Moves.Limits.Bracket Moves.Limits.CosOfNumber Moves.Limits.Trig Moves.Limits.PowerOfNumber
open Moves.Limits.BracketConstructiveReals Moves.Limits.GammaStepOfNumber Moves.Limits.GammaOfNumber CompoundingLimit
open CircleOp CircleOp.E Lean.Grind
open ComplexNumber (squaredNorm)

variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## 1. exp, cos and sin of a constructive real

The bracket functions give equal answers for equal brackets, so they are functions on the constructive reals. -/

/-- **e to a constructive real.** Formal: the class of `expOfNumber X` for any bracket X of x. Standard term: exp x. -/
def expOfConstructiveReal (x : BracketConstructiveReal α) : BracketConstructiveReal α :=
  Quotient.lift (fun X => BracketConstructiveReal.mk (expOfNumber X)) (fun _ _ h => BracketConstructiveReal.sound (expOfNumber_congr h)) x

/-- **The cosine of a constructive real**: the class of `cosOfNumber X` for any bracket X of x. -/
def cosOfConstructiveReal (x : BracketConstructiveReal α) : BracketConstructiveReal α :=
  Quotient.lift (fun X => BracketConstructiveReal.mk (cosOfNumber X)) (fun _ _ h => BracketConstructiveReal.sound (cosOfNumber_congr h)) x

/-- **The sine of a constructive real**: the class of `sinOfNumber X` for any bracket X of x. -/
def sinOfConstructiveReal (x : BracketConstructiveReal α) : BracketConstructiveReal α :=
  Quotient.lift (fun X => BracketConstructiveReal.mk (sinOfNumber X)) (fun _ _ h => BracketConstructiveReal.sound (sinOfNumber_congr h)) x

/-- e to a sum is the product. -/
theorem expOfConstructiveReal_add (x y : BracketConstructiveReal α) : expOfConstructiveReal (x + y) = expOfConstructiveReal x * expOfConstructiveReal y := by
  induction x using BracketConstructiveReal.ind with | h X => induction y using BracketConstructiveReal.ind with | h Y =>
    exact BracketConstructiveReal.sound (expOfNumber_add_equal_mul X Y)

/-- The cosine of a sum. -/
theorem cosOfConstructiveReal_add (x y : BracketConstructiveReal α) : cosOfConstructiveReal (x + y) = cosOfConstructiveReal x * cosOfConstructiveReal y - sinOfConstructiveReal x * sinOfConstructiveReal y := by
  induction x using BracketConstructiveReal.ind with | h X => induction y using BracketConstructiveReal.ind with | h Y =>
    exact BracketConstructiveReal.sound (cosOfNumber_add_equal X Y)

/-- The sine of a sum. -/
theorem sinOfConstructiveReal_add (x y : BracketConstructiveReal α) : sinOfConstructiveReal (x + y) = sinOfConstructiveReal x * cosOfConstructiveReal y + cosOfConstructiveReal x * sinOfConstructiveReal y := by
  induction x using BracketConstructiveReal.ind with | h X => induction y using BracketConstructiveReal.ind with | h Y =>
    exact BracketConstructiveReal.sound (sinOfNumber_add_equal X Y)

/-- cos² + sin² = 1. -/
theorem cosOfConstructiveReal_sq_add_sinOfConstructiveReal_sq (x : BracketConstructiveReal α) : cosOfConstructiveReal x * cosOfConstructiveReal x + sinOfConstructiveReal x * sinOfConstructiveReal x = 1 := by
  induction x using BracketConstructiveReal.ind with | h X => exact BracketConstructiveReal.sound (cos_sq_add_sin_sq_of_number X)

/-- e to 0 is 1. -/
theorem expOfConstructiveReal_zero : expOfConstructiveReal (0 : BracketConstructiveReal α) = 1 := BracketConstructiveReal.sound expOfNumber_zero_equal_one

/-! ## 2. e to a complex number -/

/-- **e to a complex number**: length e to the real part, turned by the imaginary part.
    Plain words: the real part says how much the arrow grows, the imaginary part how far it turns.
    Formal: exp(x + iy) = eˣ·(cos y + i·sin y), over the constructive reals. Standard term: the complex exponential. -/
def expOfComplex (z : BracketConstructiveComplex α) : BracketConstructiveComplex α :=
  ⟨expOfConstructiveReal z.re * cosOfConstructiveReal z.im, expOfConstructiveReal z.re * sinOfConstructiveReal z.im⟩

/-- **Adding exponents multiplies the arrows**: e^(z + w) = e^z·e^w. -/
theorem expOfComplex_add (z w : BracketConstructiveComplex α) : expOfComplex (z + w) = expOfComplex z * expOfComplex w := by
  refine ComplexNumber.ext ?_ ?_
  · show expOfConstructiveReal (z.re + w.re) * cosOfConstructiveReal (z.im + w.im) = expOfConstructiveReal z.re * cosOfConstructiveReal z.im * (expOfConstructiveReal w.re * cosOfConstructiveReal w.im) - expOfConstructiveReal z.re * sinOfConstructiveReal z.im * (expOfConstructiveReal w.re * sinOfConstructiveReal w.im)
    rw [expOfConstructiveReal_add, cosOfConstructiveReal_add]; constructive_ring
  · show expOfConstructiveReal (z.re + w.re) * sinOfConstructiveReal (z.im + w.im) = expOfConstructiveReal z.re * cosOfConstructiveReal z.im * (expOfConstructiveReal w.re * sinOfConstructiveReal w.im) + expOfConstructiveReal z.re * sinOfConstructiveReal z.im * (expOfConstructiveReal w.re * cosOfConstructiveReal w.im)
    rw [expOfConstructiveReal_add, sinOfConstructiveReal_add]; constructive_ring

/-- The length of e^z is e to the real part. -/
theorem squaredNorm_expOfComplex (z : BracketConstructiveComplex α) : squaredNorm (expOfComplex z) = expOfConstructiveReal z.re * expOfConstructiveReal z.re := by
  calc squaredNorm (expOfComplex z) = expOfConstructiveReal z.re * expOfConstructiveReal z.re * (cosOfConstructiveReal z.im * cosOfConstructiveReal z.im + sinOfConstructiveReal z.im * sinOfConstructiveReal z.im) := by
        show expOfConstructiveReal z.re * cosOfConstructiveReal z.im * (expOfConstructiveReal z.re * cosOfConstructiveReal z.im) + expOfConstructiveReal z.re * sinOfConstructiveReal z.im * (expOfConstructiveReal z.re * sinOfConstructiveReal z.im) = _
        constructive_ring
    _ = _ := by rw [cosOfConstructiveReal_sq_add_sinOfConstructiveReal_sq]; constructive_ring

/-- e^0 = 1: a value that is its own square and has length 1 is 1. -/
theorem expOfComplex_zero : expOfComplex (0 : BracketConstructiveComplex α) = 1 := by
  have own := expOfComplex_add (0 : BracketConstructiveComplex α) 0
  rw [show (0 : BracketConstructiveComplex α) + 0 = 0 by constructive_ring] at own
  have length := squaredNorm_expOfComplex (0 : BracketConstructiveComplex α)
  rw [show (0 : BracketConstructiveComplex α).re = 0 from rfl, expOfConstructiveReal_zero] at length
  have back := ComplexNumber.mul_conjugate_eq_ofReal_squaredNorm (expOfComplex (0 : BracketConstructiveComplex α))
  rw [length, show ComplexNumber.ofReal ((1 : BracketConstructiveReal α) * 1) = 1 from ComplexNumber.ext (Semiring.mul_one _) rfl] at back
  calc expOfComplex (0 : BracketConstructiveComplex α) = expOfComplex 0 * (expOfComplex 0 * ComplexNumber.conjugate (expOfComplex 0)) := by rw [back, Semiring.mul_one]
    _ = expOfComplex 0 * expOfComplex 0 * ComplexNumber.conjugate (expOfComplex 0) := (Semiring.mul_assoc _ _ _).symm
    _ = 1 := by rw [← own, back]

/-- e^z and e^(−z) undo each other. -/
theorem expOfComplex_mul_neg (z : BracketConstructiveComplex α) : expOfComplex z * expOfComplex (-z) = 1 := by
  rw [← expOfComplex_add, show z + -z = 0 by constructive_ring, expOfComplex_zero]

/-- e to n times z is the n-th power. -/
theorem expOfComplex_natCast_mul (z : BracketConstructiveComplex α) : ∀ n : Nat, expOfComplex ((n : BracketConstructiveComplex α) * z) = expOfComplex z ^ n
  | 0 => by rw [Semiring.natCast_zero, Semiring.zero_mul, expOfComplex_zero, Semiring.pow_zero]
  | n + 1 => by rw [Semiring.natCast_succ, Semiring.pow_succ, ← expOfComplex_natCast_mul z n, ← expOfComplex_add]; congr 1; constructive_ring


/-! ## 3. A small step is about as long as its exponent

First the chord of a turn: 2 − 2·cos x, the squared chord, is at most x², the squared arc. It is known for a small fraction
(`cos_squeeze`), doubling the angle keeps it, and halving reaches every fraction. -/

/-- If the squared chord of x is at most x², the same holds for x + x. -/
theorem sq_sub_nonneg_add_self (x : BracketConstructiveReal α)
    (known : (NonnegPart.ofConstructiveReals (α := α)).nonneg (x * x - (2 - 2 * cosOfConstructiveReal x))) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg ((x + x) * (x + x) - (2 - 2 * cosOfConstructiveReal (x + x))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have circle := cosOfConstructiveReal_sq_add_sinOfConstructiveReal_sq x
  rw [cosOfConstructiveReal_add]
  have total := P.add (P.two_mul (P.two_mul known)) (P.two_mul (P.two_mul (P.mul_self (1 - cosOfConstructiveReal x))))
  refine (congrArg P.nonneg ?_).mp total
  calc _ = 4 * (x * x) - (2 - 2 * (cosOfConstructiveReal x * cosOfConstructiveReal x)) - 2 * 1 + 2 * (cosOfConstructiveReal x * cosOfConstructiveReal x) := by constructive_ring
    _ = _ := by rw [← circle]; constructive_ring

/-- The squared chord is at most the squared arc, for a fraction with t² ≤ 2. -/
theorem sq_sub_nonneg_of_sq_le_two (t : α) (small : t * t ≤ 2) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ t * BracketConstructiveReal.ofQ t - (2 - 2 * cosOfConstructiveReal (BracketConstructiveReal.ofQ t))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have low := (NonnegPart.le_iff_nonneg _ _).1 (cos_squeeze t small).1
  have same : cosOfConstructiveReal (BracketConstructiveReal.ofQ t) = BracketConstructiveReal.mk (cos t) := BracketConstructiveReal.sound (cosOfNumber_ofRat_equal t)
  have twice := P.two_mul low
  refine (congrArg P.nonneg ?_).mp twice
  rw [same, show BracketConstructiveReal.mk (ofRat (1 - t * t / 2)) = BracketConstructiveReal.ofQ (1 - t * t / 2) from rfl,
    BracketConstructiveReal.ofQ_sub, ← BracketConstructiveReal.ofQ_mul]
  have half : (2 : BracketConstructiveReal α) * BracketConstructiveReal.ofQ (t * t / 2) = BracketConstructiveReal.ofQ (t * t) := by
    show BracketConstructiveReal.ofQ 2 * _ = _
    rw [← BracketConstructiveReal.ofQ_mul]; congr 1
    rw [OrderedFieldFacts.div_def, show (2 : α) * (t * t * 2⁻¹) = t * t * (2 * 2⁻¹) by constructive_ring,
      OrderedFieldFacts.mul_inv_cancel 2 (OrderedFieldFacts.ne_of_gt (by constructive_linarith))]; constructive_ring
  rw [show BracketConstructiveReal.ofQ (1 : α) = 1 from rfl]
  calc _ = 2 * BracketConstructiveReal.mk (cos t) - 2 + 2 * BracketConstructiveReal.ofQ (t * t / 2) := by constructive_ring
    _ = _ := by rw [half]; constructive_ring

/-- The same for t² ≤ 2·4ⁿ: n halvings. -/
theorem sq_sub_nonneg_of_sq_le_two_mul_pow : ∀ (n : Nat) (t : α), t * t ≤ 2 * 4 ^ n →
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ t * BracketConstructiveReal.ofQ t - (2 - 2 * cosOfConstructiveReal (BracketConstructiveReal.ofQ t)))
  | 0, t, small => sq_sub_nonneg_of_sq_le_two t (by rw [Semiring.pow_zero, Semiring.mul_one] at small; exact small)
  | n + 1, t, small => by
    have halves : t / 2 + t / 2 = t := by
      rw [OrderedFieldFacts.div_def, show t * 2⁻¹ + t * 2⁻¹ = t * (2 * 2⁻¹) by constructive_ring,
        OrderedFieldFacts.mul_inv_cancel 2 (OrderedFieldFacts.ne_of_gt (by constructive_linarith))]; constructive_ring
    have four : t * t = 4 * (t / 2 * (t / 2)) := by
      calc t * t = (t / 2 + t / 2) * (t / 2 + t / 2) := by rw [halves]
        _ = _ := by constructive_ring
    have smaller : t / 2 * (t / 2) ≤ 2 * 4 ^ n := by rw [four, Semiring.pow_succ] at small; constructive_linarith
    have known := sq_sub_nonneg_add_self _ (sq_sub_nonneg_of_sq_le_two_mul_pow n (t / 2) smaller)
    rwa [← BracketConstructiveReal.ofQ_add, halves] at known

/-- The same for every fraction. -/
theorem sq_sub_nonneg_ofQ (t : α) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ t * BracketConstructiveReal.ofQ t - (2 - 2 * cosOfConstructiveReal (BracketConstructiveReal.ofQ t))) := by
  obtain ⟨n, above⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge (t * t)
  refine sq_sub_nonneg_of_sq_le_two_mul_pow n t ?_
  have grows : ∀ m : Nat, (m : α) + 1 ≤ 4 ^ m := fun m => by
    induction m with
    | zero => rw [Semiring.pow_zero, Semiring.natCast_zero]; constructive_linarith
    | succ m known => rw [Semiring.pow_succ, Semiring.natCast_succ]; have := OrderedFieldFacts.natCast_nonneg (α := α) (a := m); constructive_linarith
  have := grows n
  have := OrderedFieldFacts.natCast_nonneg (α := α) (a := n)
  constructive_linarith

/-- 1 − s²/2 ≤ cos s, for every fraction s. -/
theorem ofRat_one_sub_le_cos (s : α) : ofRat (1 - 1 / 2 * (s * s)) ≤ cos s := by
  refine (NonnegPart.le_iff_nonneg _ _).2 (NonnegPart.nonneg_of_two _ NonnegPart.half_add_half ?_)
  have b := sq_sub_nonneg_ofQ s
  rw [show cosOfConstructiveReal (BracketConstructiveReal.ofQ s) = BracketConstructiveReal.mk (cos s) from BracketConstructiveReal.sound (cosOfNumber_ofRat_equal s)] at b
  refine (congrArg _ ?_).mp b
  rw [show BracketConstructiveReal.mk (ofRat (1 - 1 / 2 * (s * s))) = 1 - BracketConstructiveReal.ofQ (1 / 2) * (BracketConstructiveReal.ofQ s * BracketConstructiveReal.ofQ s) by
    rw [← BracketConstructiveReal.ofQ_mul, ← BracketConstructiveReal.ofQ_mul]; exact BracketConstructiveReal.ofQ_sub 1 _]
  refine Eq.symm ?_
  calc _ = 2 * BracketConstructiveReal.mk (cos s) - 2 + (BracketConstructiveReal.ofQ (1 / 2) + BracketConstructiveReal.ofQ (1 / 2)) * (BracketConstructiveReal.ofQ s * BracketConstructiveReal.ofQ s) := by constructive_ring
    _ = _ := by rw [NonnegPart.half_add_half]; constructive_ring

/-- 1 − X²/2 ≤ cos X, for every bracket number X. -/
theorem sub_scale_mul_le_cosOfNumber (X : Bracket α) : sub (ofRat 1) (scale (1 / 2) (mul X X)) ≤ cosOfNumber X := fun n => by
  obtain ⟨s, inside⟩ : ∃ s, X.Holds n s := ⟨_, holds_lo X n⟩
  have left := (sub_holds (ofRat_holds (1 : α) n) (scale_holds (1 / 2) (mul_holds inside inside))).1
  refine OrderedFieldFacts.le_trans left (ExpOfLog.le_of_le_add_every fun ε positive => ?_)
  obtain ⟨m, close⟩ := (cos s).narrows ε positive
  obtain ⟨N0, settled⟩ := cos_holds s m
  have below := (cosOfNumber_holds X inside (N := n + expStart (cutBound X) + N0) (Nat.le_add_right _ _)).2
  have near := settled (n + expStart (cutBound X) + N0) (Nat.le_add_left _ _)
  have low := ofRat_one_sub_le_cos s m
  have low : 1 - 1 / 2 * (s * s) ≤ (cos s).hi m := low
  have := near.1
  constructive_linarith

/-- **The chord is never longer than the arc**, squared: 2 − 2·cos x ≤ x² for every constructive real x. -/
theorem two_sub_two_mul_cosOfConstructiveReal_le_sq (x : BracketConstructiveReal α) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (x * x - (2 - 2 * cosOfConstructiveReal x)) := by
  induction x using BracketConstructiveReal.ind with
  | h X =>
    have b := (NonnegPart.ofConstructiveReals (α := α)).two_mul ((NonnegPart.le_iff_nonneg _ _).1 (sub_scale_mul_le_cosOfNumber X))
    have halved : BracketConstructiveReal.mk (scale (1 / 2) (mul X X)) = BracketConstructiveReal.ofQ (1 / 2) * (BracketConstructiveReal.mk X * BracketConstructiveReal.mk X) :=
      BracketConstructiveReal.sound (equal_of_points fun n => ⟨_, _, scale_holds _ (holds_lo _ n), mul_holds (ofRat_holds _ n) (holds_lo _ n), rfl⟩)
    refine (congrArg _ ?_).mp b
    rw [← BracketConstructiveReal.mk_sub, halved, show BracketConstructiveReal.mk (ofRat (1 : α)) = 1 from rfl, show BracketConstructiveReal.mk (cosOfNumber X) = cosOfConstructiveReal (BracketConstructiveReal.mk X) from rfl]
    generalize BracketConstructiveReal.mk X = x
    calc _ = 2 * cosOfConstructiveReal x - 2 + (BracketConstructiveReal.ofQ (1 / 2) + BracketConstructiveReal.ofQ (1 / 2)) * (x * x) := by constructive_ring
      _ = _ := by rw [NonnegPart.half_add_half]; constructive_ring

/-- e to a constructive real is not negative. -/
theorem expOfConstructiveReal_nonneg (x : BracketConstructiveReal α) : (NonnegPart.ofConstructiveReals (α := α)).nonneg (expOfConstructiveReal x) := by
  induction x using BracketConstructiveReal.ind with
  | h X => exact (congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg (show BracketConstructiveReal.mk (expOfNumber X) - 0 = BracketConstructiveReal.mk (expOfNumber X) by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 (GammaOfNumber.expOfNumber_nonneg X))

/-- eˣ and e⁻ˣ undo each other. -/
theorem expOfConstructiveReal_mul_neg (x : BracketConstructiveReal α) : expOfConstructiveReal x * expOfConstructiveReal (-x) = 1 := by
  rw [← expOfConstructiveReal_add, show x + -x = 0 by constructive_ring, expOfConstructiveReal_zero]

/-- **e is above its tangent line at 0**: 1 + x ≤ eˣ for every constructive real x, on either side of zero.
    Plain words: the curve eˣ touches the line 1 + x at x = 0 and is never below it.
    Formal: eˣ − (1 + x) is not negative. Standard terms: the tangent-line bound for exp; Mathlib `Real.add_one_le_exp`. -/
theorem one_add_le_expOfConstructiveReal (x : BracketConstructiveReal α) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (expOfConstructiveReal x - (1 + x)) := by
  induction x using BracketConstructiveReal.ind with | h X =>
  refine (NonnegPart.le_iff_nonneg (add (ofRat 1) X) (expOfNumber X)).1 (le_of_holds_below (fun m => 1 + X.lo m) (fun m => add_holds (ofRat_holds 1 m) ⟨OrderedFieldFacts.le_refl, X.lo_le_hi m⟩) fun m => ?_)
  exact Bracket.le_trans (one_add_le_exp_both_sides (X.lo m)) (le_of_equal_le (expOfNumber_ofRat_equal _) (equal_refl _)
    (expOfNumber_mono (show ofRat (X.lo m) ≤ X from fun n => X.lo_le_hi_any m n)))

/-- **e bends up**: a weighted mean of two powers of e is at least the power at the mean exponent.
    Plain words: on the curve eˣ, any point of a chord is at or above the curve.
    Formal: if l, m ≥ 0 and l·s + m·t = (l + m)·c, then l·eˢ + m·eᵗ ≥ (l + m)·e^c. The weights need not add up to 1.
    Shape: the tangent line at c is under the curve at s and at t, and at c the weighted tangent heights meet.
    Standard terms: convexity of exp; Jensen's inequality for two points; weighted AM–GM. Mathlib: `convexOn_exp`. -/
theorem weighted_mean_of_exponentials_at_least_exponential_of_mean (l m s t c : BracketConstructiveReal α)
    (first_nonneg : (NonnegPart.ofConstructiveReals (α := α)).nonneg l) (second_nonneg : (NonnegPart.ofConstructiveReals (α := α)).nonneg m)
    (mean : l * s + m * t = (l + m) * c) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (l * expOfConstructiveReal s + m * expOfConstructiveReal t - (l + m) * expOfConstructiveReal c) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have tangent : ∀ s, P.nonneg (expOfConstructiveReal s - expOfConstructiveReal c * (1 + (s - c))) := fun s => by
    refine (congrArg P.nonneg ?_).mp (P.mul (expOfConstructiveReal_nonneg c) (one_add_le_expOfConstructiveReal (s - c)))
    calc expOfConstructiveReal c * (expOfConstructiveReal (s - c) - (1 + (s - c)))
        = expOfConstructiveReal c * expOfConstructiveReal (s - c) - expOfConstructiveReal c * (1 + (s - c)) := by constructive_ring
      _ = _ := by rw [← expOfConstructiveReal_add, show c + (s - c) = s by constructive_ring]
  refine (congrArg P.nonneg ?_).mp (P.add (P.mul first_nonneg (tangent s)) (P.mul second_nonneg (tangent t)))
  calc _ = l * expOfConstructiveReal s + m * expOfConstructiveReal t - expOfConstructiveReal c * (l + m + (l * s + m * t) - (l + m) * c) := by constructive_ring
    _ = _ := by rw [mean]; constructive_ring

/-- A fraction that is not negative is a constructive real that is not negative. -/
theorem ofQ_nonneg {q : α} (nonnegative : 0 ≤ q) : (NonnegPart.ofConstructiveReals (α := α)).nonneg (BracketConstructiveReal.ofQ q) := ⟨ofRat q, rfl, fun _ => nonnegative⟩

/-- eˣ is at least 1 when x is not negative. -/
theorem expOfConstructiveReal_sub_one_nonneg {x : BracketConstructiveReal α} (nonnegative : (NonnegPart.ofConstructiveReals (α := α)).nonneg x) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (expOfConstructiveReal x - 1) :=
  (congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg (by constructive_ring)).mp
    ((NonnegPart.ofConstructiveReals (α := α)).add (one_add_le_expOfConstructiveReal x) nonnegative)

/-- **A small step is about as long as its exponent**: |e^z − 1|² ≤ (e^(re z))²·|z|² when re z ≥ 0.
    Plain words: turning and growing by a small z moves the tip of the arrow by about |z|, and never by more than |z| times the
    growth. Shape: the growth r − 1 is at most r·re z, and the chord is at most the arc im z. -/
theorem squaredNorm_expOfComplex_sub_one_le (z : BracketConstructiveComplex α) (forward : (NonnegPart.ofConstructiveReals (α := α)).nonneg z.re) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (expOfConstructiveReal z.re * expOfConstructiveReal z.re * squaredNorm z - squaredNorm (expOfComplex z - 1)) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  obtain ⟨x, y⟩ := z
  show P.nonneg (expOfConstructiveReal x * expOfConstructiveReal x * (x * x + y * y)
    - ((expOfConstructiveReal x * cosOfConstructiveReal y - 1) * (expOfConstructiveReal x * cosOfConstructiveReal y - 1) + (expOfConstructiveReal x * sinOfConstructiveReal y - 0) * (expOfConstructiveReal x * sinOfConstructiveReal y - 0)))
  have forward : P.nonneg x := forward
  have r0 := expOfConstructiveReal_nonneg x
  have back := expOfConstructiveReal_mul_neg x
  have circle := cosOfConstructiveReal_sq_add_sinOfConstructiveReal_sq y
  have grown : P.nonneg (expOfConstructiveReal x - 1) := expOfConstructiveReal_sub_one_nonneg forward
  -- r - 1 ≤ r x
  have rise : P.nonneg (expOfConstructiveReal x * x - (expOfConstructiveReal x - 1)) := by
    have step := P.mul r0 (one_add_le_expOfConstructiveReal (-x))
    refine (congrArg P.nonneg ?_).mp step
    calc _ = expOfConstructiveReal x * expOfConstructiveReal (-x) - expOfConstructiveReal x + expOfConstructiveReal x * x := by constructive_ring
      _ = _ := by rw [back]; constructive_ring
  have one := P.add (P.mul rise rise) (P.two_mul (P.mul rise grown))
  have two := P.mul r0 (P.add (two_sub_two_mul_cosOfConstructiveReal_le_sq y) (P.mul grown (P.mul_self y)))
  refine (congrArg P.nonneg ?_).mp (P.add one two)
  calc _ = expOfConstructiveReal x * expOfConstructiveReal x * (x * x + y * y) - expOfConstructiveReal x * expOfConstructiveReal x * 1 + 2 * (expOfConstructiveReal x * cosOfConstructiveReal y) - 1 := by constructive_ring
    _ = expOfConstructiveReal x * expOfConstructiveReal x * (x * x + y * y) - expOfConstructiveReal x * expOfConstructiveReal x * (cosOfConstructiveReal y * cosOfConstructiveReal y + sinOfConstructiveReal y * sinOfConstructiveReal y) + 2 * (expOfConstructiveReal x * cosOfConstructiveReal y) - 1 := by rw [circle]
    _ = _ := by constructive_ring

end Moves.Limits.ExpOfComplex
