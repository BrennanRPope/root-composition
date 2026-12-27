/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_61__OneMinusPowerWeight: the weight (1 − x^p)^a and its zeros on the line (tree 9.2.5.4.61)
  =================================================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_61__one-minus-power-weight/README.md.

  For any constructive reals p ≥ 1 and 0 ≤ a ≤ 1, the weight (1 − x^p)^a on [0, 1] starts at 1, ends at 0, falls and bends down.
  So its cosine area has zeros only on the line, with the margin of page 9.2.5.4.60. This is the weight of one coordinate of a
  point spread evenly over the ball |x₁|^p + … + |xₙ|^p ≤ 1, where a = (n − 1)/p.

  One fact does the bending twice: a weighted mean of two powers of e is at least the power at the mean exponent (page
  9.2.5.4.57). Read on x^p, with p ≥ 1, it puts the curve above its tangent line; read on T^a, with a ≤ 1, below. No slope is
  taken, and the two ends x = 0 and x = 1 come out of the same tangent bound.

  Known: Pólya (1918) for this family; here constructive, for every constructive real p and a in the range.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_58__LogOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_60__CosineAreaOffTheLine
import FusedAlgebra.Foundations.Lean_9_2_5_4_48__BetaOfNumber

namespace Moves.Limits.OneMinusPowerWeight
set_option linter.unusedSectionVars false
open Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.PowerOfNumber Moves.Limits.ExpOfLog
open Moves.Limits.GammaOfNumber Moves.Limits.GammaStepOfNumber Moves.Limits.BetaOfNumber CompoundingLimit
open Moves.Limits.BracketConstructiveReals Moves.Limits.ExpOfComplex Moves.Limits.LogOfNumber Moves.Limits.WeightedArea Moves.Limits.CosineAreaOffTheLine
open CircleOp Lean.Grind
open ComplexNumber (squaredNorm)
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

/-! ## 1. x^p bends up -/

/-- A fraction is above 0 or it isn't: fractions can be compared. -/
theorem pos_or_nonpos (x : α) : 0 < x ∨ x ≤ 0 := if nonpositive : x ≤ 0 then Or.inr nonpositive else Or.inl (OrderedFieldFacts.lt_of_not_le nonpositive)

section Weight
variable (p : Bracket α) (one_le : ofRat (1 : α) ≤ p)

/-- **x to the power p**, for a fraction x and a number p; 0 for x at or below 0. -/
def powerFromZero (x : α) : Bracket α := if below : x ≤ 0 then ofRat 0 else powOfNumber x (OrderedFieldFacts.lt_of_not_le below) p

/-- Above 0 it is e^(p·log x). -/
theorem powerFromZero_of_pos {x : α} (positive : 0 < x) : powerFromZero p x = powOfNumber x positive p := dite_eq_right (fun h => OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le positive h))

/-- At or below 0 it is 0. -/
theorem powerFromZero_of_nonpos {x : α} (nonpositive : x ≤ 0) : powerFromZero p x = ofRat 0 := dite_eq_left nonpositive

/-- x^p is never negative. -/
theorem powerFromZero_nonneg (x : α) : ofRat (0 : α) ≤ powerFromZero p x := by
  unfold powerFromZero; split
  · exact Bracket.le_refl _
  · exact expOfNumber_nonneg _

include one_le

/-- x^p rises with x. -/
theorem powerFromZero_mono {x y : α} (ordered : x ≤ y) : powerFromZero p x ≤ powerFromZero p y := by
  by_cases z : x ≤ 0
  · rw [powerFromZero_of_nonpos p z]; exact powerFromZero_nonneg p y
  · have hx := OrderedFieldFacts.lt_of_not_le z
    rw [powerFromZero_of_pos p hx, powerFromZero_of_pos p (OrderedFieldFacts.lt_of_lt_of_le hx ordered)]
    exact pow_rises p (Bracket.le_trans (fun _ => OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) one_le) _ _ ordered

/-- log x, for a fraction x > 0, as a constructive real. -/
abbrev logOfFraction {x : α} (positive : 0 < x) : BracketConstructiveReal α := BracketConstructiveReal.mk (log x positive)

omit one_le in
/-- e^(log x) = x. -/
theorem expOfConstructiveReal_logOfFraction {x : α} (positive : 0 < x) : expOfConstructiveReal (logOfFraction positive) = BracketConstructiveReal.ofQ x := BracketConstructiveReal.sound (yield_exp_of_log_of_fraction_equal_same_fraction positive)

omit one_le in
/-- x^p = e^(p·log x), as constructive reals. -/
theorem mk_powerFromZero {x : α} (positive : 0 < x) : BracketConstructiveReal.mk (powerFromZero p x) = expOfConstructiveReal (BracketConstructiveReal.mk p * logOfFraction positive) := by
  rw [powerFromZero_of_pos p positive]; rfl

/-- **x^p lies above its tangent line at m**: x^p + (p − 1)·m^p ≥ p·m^(p−1)·x, for x ≥ 0, m > 0, p ≥ 1.
    Standard terms: Bernoulli's inequality for real powers. Mathlib: `one_add_mul_self_le_rpow_one_add`. -/
theorem power_lies_above_its_tangent_line {x m : α} (nonnegative : 0 ≤ x) (positive : 0 < m) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (BracketConstructiveReal.mk (powerFromZero p x) + (BracketConstructiveReal.mk p - 1) * BracketConstructiveReal.mk (powerFromZero p m)
        - BracketConstructiveReal.mk p * expOfConstructiveReal ((BracketConstructiveReal.mk p - 1) * logOfFraction positive) * BracketConstructiveReal.ofQ x) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let q := BracketConstructiveReal.mk p
  have q1 : P.nonneg (q - 1) := (NonnegPart.le_iff_nonneg _ _).1 one_le
  rcases pos_or_nonpos x with h | h
  · rw [mk_powerFromZero p h, mk_powerFromZero p positive]
    refine (congrArg P.nonneg ?_).mp (weighted_mean_of_exponentials_at_least_exponential_of_mean 1 (q - 1) (q * logOfFraction h) (q * logOfFraction positive) (logOfFraction h + (q - 1) * logOfFraction positive) P.one q1 (by constructive_ring))
    rw [expOfConstructiveReal_add, expOfConstructiveReal_logOfFraction]; show _ = _ - q * _ * _; constructive_ring
  · have z : x = 0 := Std.IsPartialOrder.le_antisymm _ _ h nonnegative
    subst z
    rw [powerFromZero_of_nonpos p OrderedFieldFacts.le_refl]
    refine (congrArg P.nonneg ?_).mp (P.mul q1 ((congrArg P.nonneg (show BracketConstructiveReal.mk (powerFromZero p m) - 0 = BracketConstructiveReal.mk (powerFromZero p m) by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 (powerFromZero_nonneg p m))))
    show _ = (0 : BracketConstructiveReal α) + _ - _ * (0 : BracketConstructiveReal α); constructive_ring

/-- **x^p bends up**: x^p + (x + 2d)^p ≥ 2·(x + d)^p. Standard term: midpoint convexity.
    Shape: add the two tangent-line bounds at the middle point; the tangent terms cancel. -/
theorem power_bends_up {x d : α} (start_nonneg : 0 ≤ x) (step_pos : 0 < d) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (BracketConstructiveReal.mk (powerFromZero p x) + BracketConstructiveReal.mk (powerFromZero p (x + d + d)) - 2 * BracketConstructiveReal.mk (powerFromZero p (x + d))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let q := BracketConstructiveReal.mk p
  have hm : 0 < x + d := by constructive_linarith
  have both := P.add (power_lies_above_its_tangent_line p one_le start_nonneg hm) (power_lies_above_its_tangent_line p one_le (show 0 ≤ x + d + d by constructive_linarith) hm)
  have value : expOfConstructiveReal ((q - 1) * logOfFraction hm) * BracketConstructiveReal.ofQ (x + d) = BracketConstructiveReal.mk (powerFromZero p (x + d)) := by
    rw [mk_powerFromZero p hm, ← expOfConstructiveReal_logOfFraction hm, ← expOfConstructiveReal_add]; congr 1; show _ = q * _; constructive_ring
  have ends : BracketConstructiveReal.ofQ x + BracketConstructiveReal.ofQ (x + d + d) = 2 * BracketConstructiveReal.ofQ (x + d) := by
    calc _ = BracketConstructiveReal.ofQ (x + (x + d + d)) := (BracketConstructiveReal.ofQ_add _ _).symm
      _ = BracketConstructiveReal.ofQ ((x + d) + (x + d)) := by congr 1; constructive_ring
      _ = _ := by rw [BracketConstructiveReal.ofQ_add]; constructive_ring
  refine (congrArg P.nonneg ?_).mp both
  show _ + (q - 1) * _ - q * _ * _ + (_ + (q - 1) * _ - q * _ * _) = _
  calc _ = BracketConstructiveReal.mk (powerFromZero p x) + BracketConstructiveReal.mk (powerFromZero p (x + d + d)) + 2 * ((q - 1) * BracketConstructiveReal.mk (powerFromZero p (x + d)))
          - q * expOfConstructiveReal ((q - 1) * logOfFraction hm) * (BracketConstructiveReal.ofQ x + BracketConstructiveReal.ofQ (x + d + d)) := by constructive_ring
    _ = BracketConstructiveReal.mk (powerFromZero p x) + BracketConstructiveReal.mk (powerFromZero p (x + d + d)) + 2 * ((q - 1) * BracketConstructiveReal.mk (powerFromZero p (x + d)))
          - 2 * q * (expOfConstructiveReal ((q - 1) * logOfFraction hm) * BracketConstructiveReal.ofQ (x + d)) := by rw [ends]; constructive_ring
    _ = _ := by rw [value]; constructive_ring

/-- On [0, 1], 1 − x^p is at least 1 − x, so below x = 1 it stays above a fraction. -/
theorem ofRat_one_sub_le_sub_powerFromZero {x : α} (nonnegative : 0 ≤ x) (at_most_one : x ≤ 1) : ofRat (1 - x) ≤ sub (ofRat (1 : α)) (powerFromZero p x) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  refine (NonnegPart.le_iff_nonneg _ _).2 ?_
  show P.nonneg (1 - BracketConstructiveReal.mk (powerFromZero p x) - BracketConstructiveReal.ofQ (1 - x))
  rw [BracketConstructiveReal.ofQ_sub]
  rcases pos_or_nonpos x with h | h
  · have spare : ofRat (0 : α) ≤ sub p (ofRat 1) := (NonnegPart.le_iff_nonneg _ _).2 ((congrArg P.nonneg (show BracketConstructiveReal.mk p - 1 = BracketConstructiveReal.mk p - 1 - 0 by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 one_le))
    have low := (NonnegPart.le_iff_nonneg _ _).1 (BetaOfNumber.pow_le_one_of_le_one (sub p (ofRat 1)) spare h at_most_one)
    have scaled := P.mul (ofQ_nonneg nonnegative) low
    refine (congrArg P.nonneg ?_).mp scaled
    show BracketConstructiveReal.ofQ x * (1 - expOfConstructiveReal ((BracketConstructiveReal.mk p - 1) * logOfFraction h)) = 1 - _ - (1 - _)
    rw [mk_powerFromZero p h]
    calc _ = BracketConstructiveReal.ofQ x - expOfConstructiveReal ((BracketConstructiveReal.mk p - 1) * logOfFraction h) * BracketConstructiveReal.ofQ x := by constructive_ring
      _ = BracketConstructiveReal.ofQ x - expOfConstructiveReal (BracketConstructiveReal.mk p * logOfFraction h) := by
          rw [← expOfConstructiveReal_logOfFraction h, ← expOfConstructiveReal_add, show (BracketConstructiveReal.mk p - 1) * logOfFraction h + logOfFraction h = BracketConstructiveReal.mk p * logOfFraction h by constructive_ring]
      _ = _ := by constructive_ring
  · rw [powerFromZero_of_nonpos p h]
    refine (congrArg P.nonneg ?_).mp (ofQ_nonneg nonnegative)
    show _ = 1 - 0 - (1 - _); constructive_ring

/-! ## 2. (1 − x^p)^a falls and bends down -/

/-- **1 − x^p**, the number under the outer power. -/
def oneMinusPower (x : α) : Bracket α := sub (ofRat (1 : α)) (powerFromZero p x)

/-- log (1 − x^p), for x below 1. -/
def logOneMinusPower {x : α} (nonnegative : 0 ≤ x) (below_one : x < 1) : Bracket α :=
  logOfNumber (X := oneMinusPower p x) (τ := 1 - x) (by constructive_linarith) (ofRat_one_sub_le_sub_powerFromZero p one_le nonnegative (OrderedFieldFacts.le_of_lt below_one))

/-- e undoes it: e^(log(1 − x^p)) = 1 − x^p. -/
theorem expOfConstructiveReal_logOneMinusPower {x : α} (nonnegative : 0 ≤ x) (below_one : x < 1) :
    expOfConstructiveReal (BracketConstructiveReal.mk (logOneMinusPower p one_le nonnegative below_one)) = 1 - BracketConstructiveReal.mk (powerFromZero p x) :=
  BracketConstructiveReal.sound (exp_of_log_of_positive_number_equal_same_number _ _)

variable (a : Bracket α) (a_nonneg : ofRat (0 : α) ≤ a) (a_le_one : a ≤ ofRat 1)

/-- **(1 − x^p)^a** on [0, 1]: e^(a·log(1 − x^p)) below x = 1, and 0 at x = 1. -/
def weightHeight : Heights (0 : α) 1 := fun x inside =>
  if last : 1 ≤ x then ofRat 0 else expOfNumber (mul a (logOneMinusPower p one_le inside.1 (OrderedFieldFacts.lt_of_not_le last)))

/-- At x = 1 the height is 0. -/
theorem weightHeight_of_one_le {x : α} (inside : 0 ≤ x ∧ x ≤ 1) (last : 1 ≤ x) : weightHeight p one_le a x inside = ofRat 0 := dite_eq_left last

/-- Below x = 1 the height is e^(a·log(1 − x^p)). -/
theorem weightHeight_of_lt_one {x : α} (inside : 0 ≤ x ∧ x ≤ 1) (below_one : x < 1) :
    weightHeight p one_le a x inside = expOfNumber (mul a (logOneMinusPower p one_le inside.1 below_one)) :=
  dite_eq_right (fun g => OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le below_one g))

/-- The height is never negative. -/
theorem weightHeight_nonneg (x : α) (inside : 0 ≤ x ∧ x ≤ 1) : ofRat (0 : α) ≤ weightHeight p one_le a x inside := by
  unfold weightHeight; split
  · exact Bracket.le_refl _
  · exact expOfNumber_nonneg _

include a_nonneg a_le_one in

/-- **The weight lies below its tangent line**, read in T = 1 − x^p at T_m = 1 − m^p:
    T^a ≤ (1 − a)·T_m^a + a·T_m^(a−1)·T, for 0 ≤ a ≤ 1. -/
theorem weight_lies_below_its_tangent_line {x m : α} (inside : 0 ≤ x ∧ x ≤ 1) (tangent_nonneg : 0 ≤ m) (tangent_below_one : m < 1) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      ((1 - BracketConstructiveReal.mk a) * BracketConstructiveReal.mk (weightHeight p one_le a m ⟨tangent_nonneg, OrderedFieldFacts.le_of_lt tangent_below_one⟩)
        + BracketConstructiveReal.mk a * expOfConstructiveReal ((BracketConstructiveReal.mk a - 1) * BracketConstructiveReal.mk (logOneMinusPower p one_le tangent_nonneg tangent_below_one)) * (1 - BracketConstructiveReal.mk (powerFromZero p x))
        - BracketConstructiveReal.mk (weightHeight p one_le a x inside)) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let A := BracketConstructiveReal.mk a
  let lm := BracketConstructiveReal.mk (logOneMinusPower p one_le tangent_nonneg tangent_below_one)
  have a0 : P.nonneg A := (congrArg P.nonneg (show A - 0 = A by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 a_nonneg)
  have a1 : P.nonneg (1 - A) := (NonnegPart.le_iff_nonneg _ _).1 a_le_one
  have hM : BracketConstructiveReal.mk (weightHeight p one_le a m ⟨tangent_nonneg, OrderedFieldFacts.le_of_lt tangent_below_one⟩) = expOfConstructiveReal (A * lm) := by
    rw [weightHeight_of_lt_one p one_le a _ tangent_below_one]; rfl
  rw [hM]
  by_cases last : 1 ≤ x
  · have rest : P.nonneg (1 - BracketConstructiveReal.mk (powerFromZero p x)) := (congrArg P.nonneg (show 1 - BracketConstructiveReal.mk (powerFromZero p x) - BracketConstructiveReal.ofQ (1 - x) + BracketConstructiveReal.ofQ (1 - x) = _ by constructive_ring)).mp
      (P.add ((NonnegPart.le_iff_nonneg _ _).1 (ofRat_one_sub_le_sub_powerFromZero p one_le inside.1 inside.2)) (ofQ_nonneg (by have := inside.2; constructive_linarith)))
    rw [weightHeight_of_one_le p one_le a inside last]
    refine (congrArg P.nonneg ?_).mp (P.add (P.mul a1 (expOfConstructiveReal_nonneg (A * lm))) (P.mul (P.mul a0 (expOfConstructiveReal_nonneg ((A - 1) * lm))) rest))
    show _ = _ - (0 : BracketConstructiveReal α); constructive_ring
  · have hx1 := OrderedFieldFacts.lt_of_not_le last
    let lx := BracketConstructiveReal.mk (logOneMinusPower p one_le inside.1 hx1)
    rw [weightHeight_of_lt_one p one_le a inside hx1, ← expOfConstructiveReal_logOneMinusPower p one_le inside.1 hx1]
    refine (congrArg P.nonneg ?_).mp (weighted_mean_of_exponentials_at_least_exponential_of_mean A (1 - A) ((A - 1) * lm + lx) (A * lm) (A * lx) a0 a1 (by constructive_ring))
    rw [expOfConstructiveReal_add]
    show _ = _ + A * _ * expOfConstructiveReal lx - expOfConstructiveReal (A * lx); constructive_ring

/-- T^(a−1)·T = T^a. -/
theorem expOfConstructiveReal_mul_sub_eq_weightHeight {m : α} (nonnegative : 0 ≤ m) (below_one : m < 1) :
    expOfConstructiveReal ((BracketConstructiveReal.mk a - 1) * BracketConstructiveReal.mk (logOneMinusPower p one_le nonnegative below_one)) * (1 - BracketConstructiveReal.mk (powerFromZero p m))
      = BracketConstructiveReal.mk (weightHeight p one_le a m ⟨nonnegative, OrderedFieldFacts.le_of_lt below_one⟩) := by
  rw [weightHeight_of_lt_one p one_le a _ below_one, ← expOfConstructiveReal_logOneMinusPower p one_le nonnegative below_one, ← expOfConstructiveReal_add]
  show _ = expOfConstructiveReal (BracketConstructiveReal.mk a * BracketConstructiveReal.mk (logOneMinusPower p one_le nonnegative below_one)); congr 1; constructive_ring

include a_nonneg a_le_one in
/-- **The weight falls.** -/
theorem weightHeight_anti (x y : α) (first_inside : 0 ≤ x ∧ x ≤ 1) (second_inside : 0 ≤ y ∧ y ≤ 1) (ordered : x ≤ y) : weightHeight p one_le a y second_inside ≤ weightHeight p one_le a x first_inside := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let A := BracketConstructiveReal.mk a
  have a0 : P.nonneg A := (congrArg P.nonneg (show A - 0 = A by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 a_nonneg)
  by_cases last : 1 ≤ x
  · rw [weightHeight_of_one_le p one_le a second_inside (OrderedFieldFacts.le_trans last ordered)]; exact weightHeight_nonneg p one_le a x first_inside
  · have hx1 := OrderedFieldFacts.lt_of_not_le last
    have under := weight_lies_below_its_tangent_line p one_le a a_nonneg a_le_one second_inside first_inside.1 hx1
    have drop := P.mul (P.mul a0 (expOfConstructiveReal_nonneg ((A - 1) * BracketConstructiveReal.mk (logOneMinusPower p one_le first_inside.1 hx1)))) ((NonnegPart.le_iff_nonneg _ _).1 (powerFromZero_mono p one_le ordered))
    refine (NonnegPart.le_iff_nonneg _ _).2 ((congrArg P.nonneg ?_).mp (P.add under drop))
    have value := expOfConstructiveReal_mul_sub_eq_weightHeight p one_le a first_inside.1 hx1
    generalize expOfConstructiveReal ((BracketConstructiveReal.mk a - 1) * BracketConstructiveReal.mk (logOneMinusPower p one_le first_inside.1 hx1)) = E at *
    rw [← value]; show _ + A * _ * _ = _; constructive_ring

/-- **The weight (1 − x^p)^a** as a falling weight on [0, 1], for p ≥ 1 and 0 ≤ a ≤ 1. -/
def oneMinusPowerWeight : FallingWeight α where
  height := weightHeight p one_le a
  nonneg := weightHeight_nonneg p one_le a
  falls x y hx hy h := weightHeight_anti p one_le a a_nonneg a_le_one x y hx hy h

/-- Its height at x is `weightHeight`. -/
theorem heightAt_oneMinusPowerWeight {x : α} (inside : 0 ≤ x ∧ x ≤ 1) :
    (oneMinusPowerWeight p one_le a a_nonneg a_le_one).heightAt x = BracketConstructiveReal.mk (weightHeight p one_le a x inside) := FallingWeight.heightAt_eq _ _ inside

/-- It ends at 0. -/
theorem heightAt_oneMinusPowerWeight_one : (oneMinusPowerWeight p one_le a a_nonneg a_le_one).heightAt 1 = 0 := by
  rw [heightAt_oneMinusPowerWeight p one_le a a_nonneg a_le_one ⟨OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one, OrderedFieldFacts.le_refl⟩, weightHeight_of_one_le p one_le a _ OrderedFieldFacts.le_refl]; rfl

/-- **The weight bends down**: 2·W(x + d) ≥ W(x) + W(x + 2d).
    Shape: both outer heights are below the tangent line at the middle, and x^p bending up puts their mean below the middle.
    Standard term: midpoint concavity. -/
theorem one_minus_power_to_a_power_bends_down (x d : α) (start_nonneg : 0 ≤ x) (step_nonneg : 0 ≤ d) (end_at_most_one : x + d + d ≤ 1) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (2 * (oneMinusPowerWeight p one_le a a_nonneg a_le_one).heightAt (x + d) - (oneMinusPowerWeight p one_le a a_nonneg a_le_one).heightAt x - (oneMinusPowerWeight p one_le a a_nonneg a_le_one).heightAt (x + d + d)) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let A := BracketConstructiveReal.mk a
  have a0 : P.nonneg A := (congrArg P.nonneg (show A - 0 = A by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 a_nonneg)
  rcases pos_or_nonpos d with h | h
  · have hm0 : 0 ≤ x + d := by constructive_linarith
    have hm1 : x + d < 1 := by constructive_linarith
    have ix : 0 ≤ x ∧ x ≤ 1 := ⟨start_nonneg, by constructive_linarith⟩
    have iy : 0 ≤ x + d + d ∧ x + d + d ≤ 1 := ⟨by constructive_linarith, end_at_most_one⟩
    rw [heightAt_oneMinusPowerWeight p one_le a a_nonneg a_le_one ix, heightAt_oneMinusPowerWeight p one_le a a_nonneg a_le_one iy, heightAt_oneMinusPowerWeight p one_le a a_nonneg a_le_one ⟨hm0, OrderedFieldFacts.le_of_lt hm1⟩]
    have both := P.add (weight_lies_below_its_tangent_line p one_le a a_nonneg a_le_one ix hm0 hm1) (weight_lies_below_its_tangent_line p one_le a a_nonneg a_le_one iy hm0 hm1)
    have bend := P.mul (P.mul a0 (expOfConstructiveReal_nonneg ((A - 1) * BracketConstructiveReal.mk (logOneMinusPower p one_le hm0 hm1)))) (power_bends_up p one_le start_nonneg h)
    refine (congrArg P.nonneg ?_).mp (P.add both bend)
    have value := expOfConstructiveReal_mul_sub_eq_weightHeight p one_le a hm0 hm1
    generalize expOfConstructiveReal ((BracketConstructiveReal.mk a - 1) * BracketConstructiveReal.mk (logOneMinusPower p one_le hm0 hm1)) = E at *
    rw [← value]; show _ + A * _ * _ = _; constructive_ring
  · have z : d = 0 := Std.IsPartialOrder.le_antisymm _ _ h step_nonneg
    subst z
    refine (congrArg P.nonneg ?_).mp P.zero
    rw [show x + 0 + 0 = x + 0 by constructive_ring, show x + 0 = x by constructive_ring]; constructive_ring

/-- It starts at 1. -/
theorem heightAt_oneMinusPowerWeight_zero : (oneMinusPowerWeight p one_le a a_nonneg a_le_one).heightAt 0 = 1 := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have h1 : (0 : α) < 1 := OrderedFieldFacts.zero_lt_one
  rw [heightAt_oneMinusPowerWeight p one_le a a_nonneg a_le_one ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_of_lt h1⟩, weightHeight_of_lt_one p one_le a _ h1]
  show expOfConstructiveReal (BracketConstructiveReal.mk a * BracketConstructiveReal.mk (logOneMinusPower p one_le OrderedFieldFacts.le_refl h1)) = 1
  have e := expOfConstructiveReal_logOneMinusPower p one_le OrderedFieldFacts.le_refl h1
  rw [powerFromZero_of_nonpos p OrderedFieldFacts.le_refl, show (1 : BracketConstructiveReal α) - BracketConstructiveReal.mk (ofRat 0) = 1 by show (1 : BracketConstructiveReal α) - 0 = 1; constructive_ring] at e
  generalize BracketConstructiveReal.mk (logOneMinusPower p one_le OrderedFieldFacts.le_refl h1) = l at *
  have back := expOfConstructiveReal_mul_neg l
  rw [e, Semiring.one_mul] at back
  have up := one_add_le_expOfConstructiveReal l
  have down := one_add_le_expOfConstructiveReal (-l)
  rw [e] at up; rw [back] at down
  have zero : l = 0 := P.eq_zero ((congrArg P.nonneg (by constructive_ring)).mp down) ((congrArg P.nonneg (by constructive_ring)).mp up)
  rw [zero, Semiring.mul_zero, expOfConstructiveReal_zero]

/-! ## 3. Its cosine area -/

/-- **The margin for (1 − x^p)^a**: |ζ|⁴·|2∫₀¹ (1 − x^p)^a·cos(zx) dx|² ≥ (V·(1 − e^(−V)))², ζ = V + iU, z = U − iV, V ≥ 0.
    The right side is the same for every p ≥ 1 and every a from 0 to 1. -/
theorem cosine_area_of_one_minus_power_weight_off_the_line_at_least_a_margin (V U : Bracket α) (nonnegative : ofRat (0 : α) ≤ V) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (squaredNorm (complexOfNumbers V U) * squaredNorm (complexOfNumbers V U) * squaredNorm (cosineArea (oneMinusPowerWeight p one_le a a_nonneg a_le_one) V U nonnegative)
        - (BracketConstructiveReal.mk V * (1 - expOfConstructiveReal (-BracketConstructiveReal.mk V))) * (BracketConstructiveReal.mk V * (1 - expOfConstructiveReal (-BracketConstructiveReal.mk V)))) := by
  refine (congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg ?_).mp (cosine_area_of_falling_concave_weight_off_the_line_at_least_a_margin (oneMinusPowerWeight p one_le a a_nonneg a_le_one) V U nonnegative (heightAt_oneMinusPowerWeight_one p one_le a a_nonneg a_le_one) (one_minus_power_to_a_power_bends_down p one_le a a_nonneg a_le_one))
  rw [heightAt_oneMinusPowerWeight_zero, Semiring.one_mul]; rfl

/-- **All zeros on the line, for every p ≥ 1 and every a from 0 to 1.**
    Plain words: the area under (1 − x^p)^a times the wave cos(zx) can be zero only when z is real.
    Formal: if the cosine area at z = U − iV, V ≥ 0, is 0, then V = 0. The area is the same at z and −z, so V ≥ 0 covers both
    half-planes. Standard terms: Pólya's theorem of 1918 for this family; the Lee–Yang property of one coordinate's
    distribution. -/
theorem cosine_area_of_one_minus_power_weight_is_zero_only_on_the_line (V U : Bracket α) (nonnegative : ofRat (0 : α) ≤ V)
    (zero : cosineArea (oneMinusPowerWeight p one_le a a_nonneg a_le_one) V U nonnegative = 0) : BracketConstructiveReal.mk V = 0 := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have v0 : P.nonneg (BracketConstructiveReal.mk V) := (congrArg P.nonneg (show BracketConstructiveReal.mk V - 0 = BracketConstructiveReal.mk V by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 nonnegative)
  have margin := cosine_area_of_one_minus_power_weight_off_the_line_at_least_a_margin p one_le a a_nonneg a_le_one V U nonnegative
  rw [zero] at margin
  generalize BracketConstructiveReal.mk V = v at *
  generalize complexOfNumbers V U = z at *
  let r := expOfConstructiveReal (-v)
  have flat : v * (1 - r) = 0 := by
    apply P.eq_zero_of_mul_self
    refine P.eq_zero (P.mul_self _) ((congrArg P.nonneg ?_).mp margin)
    show squaredNorm z * squaredNorm z * (0 * 0 + 0 * 0) - _ = _; constructive_ring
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
end Weight
end Moves.Limits.OneMinusPowerWeight
