import FusedAlgebra.Foundations.Lean_9_2_5_4_58__LogOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_59__CosineAreaOffTheLine
import FusedAlgebra.Foundations.Lean_9_2_5_4_48__BetaOfNumber

namespace Moves.Limits.PowerDomeWeight
set_option linter.unusedSectionVars false
open Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.PowerOfNumber Moves.Limits.ExpOfLog
open Moves.Limits.GammaOfNumber Moves.Limits.GammaStepOfNumber Moves.Limits.BetaOfNumber CompoundingLimit
open Moves.Limits.BracketConstructiveReals Moves.Limits.ExpOfComplex Moves.Limits.LogOfNumber Moves.Limits.CosineAreaOffLine
open CircleOp Lean.Grind
open ComplexNumber (squaredNorm)
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

/-- 1 + x ≤ eˣ for every x. -/
theorem one_add_le_exp_everywhere (x : BracketConstructiveReal α) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (expOfConstructiveReal x - (1 + x)) := by
  induction x using BracketConstructiveReal.ind with | h X =>
  refine (NonnegPart.le_iff_nonneg (add (ofRat 1) X) (expOfNumber X)).1 (le_of_holds_below (fun m => 1 + X.lo m) (fun m => add_holds (ofRat_holds 1 m) ⟨OrderedFieldFacts.le_refl, X.lo_le_hi m⟩) fun m => ?_)
  exact Bracket.le_trans (one_add_le_exp_both_sides (X.lo m)) (le_of_equal_le (expOfNumber_ofRat_equal _) (equal_refl _)
    (expOfNumber_mono (show ofRat (X.lo m) ≤ X from fun n => X.lo_le_hi_any m n)))

/-- **A weighted mean of two powers of e is above the power at the mean exponent** -/
theorem weighted_exp_mean (l m s t c : BracketConstructiveReal α)
    (hl : (NonnegPart.ofConstructiveReals (α := α)).nonneg l) (hm : (NonnegPart.ofConstructiveReals (α := α)).nonneg m)
    (mean : l * s + m * t = (l + m) * c) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (l * expOfConstructiveReal s + m * expOfConstructiveReal t - (l + m) * expOfConstructiveReal c) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have tangent : ∀ s, P.nonneg (expOfConstructiveReal s - expOfConstructiveReal c * (1 + (s - c))) := fun s => by
    refine (congrArg P.nonneg ?_).mp (P.mul (expOfConstructiveReal_nonneg c) (one_add_le_exp_everywhere (s - c)))
    calc expOfConstructiveReal c * (expOfConstructiveReal (s - c) - (1 + (s - c)))
        = expOfConstructiveReal c * expOfConstructiveReal (s - c) - expOfConstructiveReal c * (1 + (s - c)) := by constructive_ring
      _ = _ := by rw [← expOfConstructiveReal_add, show c + (s - c) = s by constructive_ring]
  refine (congrArg P.nonneg ?_).mp (P.add (P.mul hl (tangent s)) (P.mul hm (tangent t)))
  calc _ = l * expOfConstructiveReal s + m * expOfConstructiveReal t - expOfConstructiveReal c * (l + m + (l * s + m * t) - (l + m) * c) := by constructive_ring
    _ = _ := by rw [mean]; constructive_ring

theorem above_or_not (x : α) : 0 < x ∨ x ≤ 0 := if h : x ≤ 0 then Or.inr h else Or.inl (OrderedFieldFacts.lt_of_not_le h)

section Weight
variable (p : Bracket α) (one_le : ofRat (1 : α) ≤ p)

/-- x to the power p, for a fraction x at or above 0 (0 at x = 0) -/
def powFromZero (x : α) : Bracket α := if below : x ≤ 0 then ofRat 0 else powOfNumber x (OrderedFieldFacts.lt_of_not_le below) p

theorem powFromZero_of_pos {x : α} (positive : 0 < x) : powFromZero p x = powOfNumber x positive p := dite_eq_right (fun h => OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le positive h))

theorem powFromZero_of_le {x : α} (h : x ≤ 0) : powFromZero p x = ofRat 0 := dite_eq_left h

theorem powFromZero_nonneg (x : α) : ofRat (0 : α) ≤ powFromZero p x := by
  unfold powFromZero; split
  · exact Bracket.le_refl _
  · exact expOfNumber_nonneg _

include one_le
theorem powFromZero_rises {x y : α} (h : x ≤ y) : powFromZero p x ≤ powFromZero p y := by
  by_cases z : x ≤ 0
  · rw [powFromZero_of_le p z]; exact powFromZero_nonneg p y
  · have hx := OrderedFieldFacts.lt_of_not_le z
    rw [powFromZero_of_pos p hx, powFromZero_of_pos p (OrderedFieldFacts.lt_of_lt_of_le hx h)]
    exact pow_rises p (Bracket.le_trans (fun _ => OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) one_le) _ _ h

/-- log as a constructive real -/
abbrev lg {x : α} (hx : 0 < x) : BracketConstructiveReal α := BracketConstructiveReal.mk (log x hx)
omit one_le in
theorem exp_lg {x : α} (hx : 0 < x) : expOfConstructiveReal (lg hx) = BracketConstructiveReal.ofQ x := BracketConstructiveReal.sound (yield_exp_of_log_of_fraction_equal_same_fraction hx)
omit one_le in
theorem mk_pow {x : α} (hx : 0 < x) : BracketConstructiveReal.mk (powFromZero p x) = expOfConstructiveReal (BracketConstructiveReal.mk p * lg hx) := by
  rw [powFromZero_of_pos p hx]; rfl

/-- x^p lies above its tangent line at m -/
theorem powFromZero_above_tangent {x m : α} (hx : 0 ≤ x) (hm : 0 < m) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (BracketConstructiveReal.mk (powFromZero p x) + (BracketConstructiveReal.mk p - 1) * BracketConstructiveReal.mk (powFromZero p m)
        - BracketConstructiveReal.mk p * expOfConstructiveReal ((BracketConstructiveReal.mk p - 1) * lg hm) * BracketConstructiveReal.ofQ x) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let q := BracketConstructiveReal.mk p
  have q1 : P.nonneg (q - 1) := (NonnegPart.le_iff_nonneg _ _).1 one_le
  rcases above_or_not x with h | h
  · rw [mk_pow p h, mk_pow p hm]
    refine (congrArg P.nonneg ?_).mp (weighted_exp_mean 1 (q - 1) (q * lg h) (q * lg hm) (lg h + (q - 1) * lg hm) P.one q1 (by constructive_ring))
    rw [expOfConstructiveReal_add, exp_lg]; show _ = _ - q * _ * _; constructive_ring
  · have z : x = 0 := Std.IsPartialOrder.le_antisymm _ _ h hx
    subst z
    rw [powFromZero_of_le p OrderedFieldFacts.le_refl]
    refine (congrArg P.nonneg ?_).mp (P.mul q1 ((congrArg P.nonneg (show BracketConstructiveReal.mk (powFromZero p m) - 0 = BracketConstructiveReal.mk (powFromZero p m) by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 (powFromZero_nonneg p m))))
    show _ = (0 : BracketConstructiveReal α) + _ - _ * (0 : BracketConstructiveReal α); constructive_ring

/-- **x^p bends up**: the middle height is at most the mean of the outer two -/
theorem powFromZero_convex {x d : α} (hx : 0 ≤ x) (hd : 0 < d) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (BracketConstructiveReal.mk (powFromZero p x) + BracketConstructiveReal.mk (powFromZero p (x + d + d)) - 2 * BracketConstructiveReal.mk (powFromZero p (x + d))) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let q := BracketConstructiveReal.mk p
  have hm : 0 < x + d := by constructive_linarith
  have both := P.add (powFromZero_above_tangent p one_le hx hm) (powFromZero_above_tangent p one_le (show 0 ≤ x + d + d by constructive_linarith) hm)
  have value : expOfConstructiveReal ((q - 1) * lg hm) * BracketConstructiveReal.ofQ (x + d) = BracketConstructiveReal.mk (powFromZero p (x + d)) := by
    rw [mk_pow p hm, ← exp_lg hm, ← expOfConstructiveReal_add]; congr 1; show _ = q * _; constructive_ring
  have ends : BracketConstructiveReal.ofQ x + BracketConstructiveReal.ofQ (x + d + d) = 2 * BracketConstructiveReal.ofQ (x + d) := by
    calc _ = BracketConstructiveReal.ofQ (x + (x + d + d)) := (BracketConstructiveReal.ofQ_add _ _).symm
      _ = BracketConstructiveReal.ofQ ((x + d) + (x + d)) := by congr 1; constructive_ring
      _ = _ := by rw [BracketConstructiveReal.ofQ_add]; constructive_ring
  refine (congrArg P.nonneg ?_).mp both
  show _ + (q - 1) * _ - q * _ * _ + (_ + (q - 1) * _ - q * _ * _) = _
  calc _ = BracketConstructiveReal.mk (powFromZero p x) + BracketConstructiveReal.mk (powFromZero p (x + d + d)) + 2 * ((q - 1) * BracketConstructiveReal.mk (powFromZero p (x + d)))
          - q * expOfConstructiveReal ((q - 1) * lg hm) * (BracketConstructiveReal.ofQ x + BracketConstructiveReal.ofQ (x + d + d)) := by constructive_ring
    _ = BracketConstructiveReal.mk (powFromZero p x) + BracketConstructiveReal.mk (powFromZero p (x + d + d)) + 2 * ((q - 1) * BracketConstructiveReal.mk (powFromZero p (x + d)))
          - 2 * q * (expOfConstructiveReal ((q - 1) * lg hm) * BracketConstructiveReal.ofQ (x + d)) := by rw [ends]; constructive_ring
    _ = _ := by rw [value]; constructive_ring

/-- below 1, 1 − x^p stays at least 1 − x -/
theorem dome_floor {x : α} (hx : 0 ≤ x) (hx1 : x ≤ 1) : ofRat (1 - x) ≤ sub (ofRat (1 : α)) (powFromZero p x) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  refine (NonnegPart.le_iff_nonneg _ _).2 ?_
  show P.nonneg (1 - BracketConstructiveReal.mk (powFromZero p x) - BracketConstructiveReal.ofQ (1 - x))
  rw [BracketConstructiveReal.ofQ_sub]
  rcases above_or_not x with h | h
  · have spare : ofRat (0 : α) ≤ sub p (ofRat 1) := (NonnegPart.le_iff_nonneg _ _).2 ((congrArg P.nonneg (show BracketConstructiveReal.mk p - 1 = BracketConstructiveReal.mk p - 1 - 0 by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 one_le))
    have low := (NonnegPart.le_iff_nonneg _ _).1 (BetaOfNumber.pow_le_one_of_le_one (sub p (ofRat 1)) spare h hx1)
    have scaled := P.mul (ofQ_nonneg hx) low
    refine (congrArg P.nonneg ?_).mp scaled
    show BracketConstructiveReal.ofQ x * (1 - expOfConstructiveReal ((BracketConstructiveReal.mk p - 1) * lg h)) = 1 - _ - (1 - _)
    rw [mk_pow p h]
    calc _ = BracketConstructiveReal.ofQ x - expOfConstructiveReal ((BracketConstructiveReal.mk p - 1) * lg h) * BracketConstructiveReal.ofQ x := by constructive_ring
      _ = BracketConstructiveReal.ofQ x - expOfConstructiveReal (BracketConstructiveReal.mk p * lg h) := by
          rw [← exp_lg h, ← expOfConstructiveReal_add, show (BracketConstructiveReal.mk p - 1) * lg h + lg h = BracketConstructiveReal.mk p * lg h by constructive_ring]
      _ = _ := by constructive_ring
  · rw [powFromZero_of_le p h]
    refine (congrArg P.nonneg ?_).mp (ofQ_nonneg hx)
    show _ = 1 - 0 - (1 - _); constructive_ring

/-- the number under the outer power, 1 − x^p -/
def underPower (x : α) : Bracket α := sub (ofRat (1 : α)) (powFromZero p x)

/-- its log, for x below 1 -/
def domeLog {x : α} (hx : 0 ≤ x) (hx1 : x < 1) : Bracket α :=
  logOfNumber (X := underPower p x) (τ := 1 - x) (by constructive_linarith) (dome_floor p one_le hx (OrderedFieldFacts.le_of_lt hx1))

theorem exp_domeLog {x : α} (hx : 0 ≤ x) (hx1 : x < 1) :
    expOfConstructiveReal (BracketConstructiveReal.mk (domeLog p one_le hx hx1)) = 1 - BracketConstructiveReal.mk (powFromZero p x) :=
  BracketConstructiveReal.sound (expOfNumber_logOfNumber_equal _ _)

variable (a : Bracket α) (a_nonneg : ofRat (0 : α) ≤ a) (a_le_one : a ≤ ofRat 1)

/-- (1 − x^p)^a on [0, 1], 0 at the far end -/
def domeHeight : Heights (0 : α) 1 := fun x hx =>
  if last : 1 ≤ x then ofRat 0 else expOfNumber (mul a (domeLog p one_le hx.1 (OrderedFieldFacts.lt_of_not_le last)))

theorem domeHeight_last {x : α} (hx : 0 ≤ x ∧ x ≤ 1) (last : 1 ≤ x) : domeHeight p one_le a x hx = ofRat 0 := dite_eq_left last
theorem domeHeight_inside {x : α} (hx : 0 ≤ x ∧ x ≤ 1) (h : x < 1) :
    domeHeight p one_le a x hx = expOfNumber (mul a (domeLog p one_le hx.1 h)) :=
  dite_eq_right (fun g => OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le h g))

theorem domeHeight_nonneg (x : α) (hx : 0 ≤ x ∧ x ≤ 1) : ofRat (0 : α) ≤ domeHeight p one_le a x hx := by
  unfold domeHeight; split
  · exact Bracket.le_refl _
  · exact expOfNumber_nonneg _

include a_nonneg a_le_one in
/-- **The weight lies under its tangent**, read in the height 1 − x^p -/
theorem domeHeight_under_tangent {x m : α} (hx : 0 ≤ x ∧ x ≤ 1) (hm : 0 ≤ m) (hm1 : m < 1) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      ((1 - BracketConstructiveReal.mk a) * BracketConstructiveReal.mk (domeHeight p one_le a m ⟨hm, OrderedFieldFacts.le_of_lt hm1⟩)
        + BracketConstructiveReal.mk a * expOfConstructiveReal ((BracketConstructiveReal.mk a - 1) * BracketConstructiveReal.mk (domeLog p one_le hm hm1)) * (1 - BracketConstructiveReal.mk (powFromZero p x))
        - BracketConstructiveReal.mk (domeHeight p one_le a x hx)) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let A := BracketConstructiveReal.mk a
  let lm := BracketConstructiveReal.mk (domeLog p one_le hm hm1)
  have a0 : P.nonneg A := (congrArg P.nonneg (show A - 0 = A by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 a_nonneg)
  have a1 : P.nonneg (1 - A) := (NonnegPart.le_iff_nonneg _ _).1 a_le_one
  have hM : BracketConstructiveReal.mk (domeHeight p one_le a m ⟨hm, OrderedFieldFacts.le_of_lt hm1⟩) = expOfConstructiveReal (A * lm) := by
    rw [domeHeight_inside p one_le a _ hm1]; rfl
  rw [hM]
  by_cases last : 1 ≤ x
  · have rest : P.nonneg (1 - BracketConstructiveReal.mk (powFromZero p x)) := (congrArg P.nonneg (show 1 - BracketConstructiveReal.mk (powFromZero p x) - BracketConstructiveReal.ofQ (1 - x) + BracketConstructiveReal.ofQ (1 - x) = _ by constructive_ring)).mp
      (P.add ((NonnegPart.le_iff_nonneg _ _).1 (dome_floor p one_le hx.1 hx.2)) (ofQ_nonneg (by have := hx.2; constructive_linarith)))
    rw [domeHeight_last p one_le a hx last]
    refine (congrArg P.nonneg ?_).mp (P.add (P.mul a1 (expOfConstructiveReal_nonneg (A * lm))) (P.mul (P.mul a0 (expOfConstructiveReal_nonneg ((A - 1) * lm))) rest))
    show _ = _ - (0 : BracketConstructiveReal α); constructive_ring
  · have hx1 := OrderedFieldFacts.lt_of_not_le last
    let lx := BracketConstructiveReal.mk (domeLog p one_le hx.1 hx1)
    rw [domeHeight_inside p one_le a hx hx1, ← exp_domeLog p one_le hx.1 hx1]
    refine (congrArg P.nonneg ?_).mp (weighted_exp_mean A (1 - A) ((A - 1) * lm + lx) (A * lm) (A * lx) a0 a1 (by constructive_ring))
    rw [expOfConstructiveReal_add]
    show _ = _ + A * _ * expOfConstructiveReal lx - expOfConstructiveReal (A * lx); constructive_ring

theorem exp_split {m : α} (hm : 0 ≤ m) (hm1 : m < 1) :
    expOfConstructiveReal ((BracketConstructiveReal.mk a - 1) * BracketConstructiveReal.mk (domeLog p one_le hm hm1)) * (1 - BracketConstructiveReal.mk (powFromZero p m))
      = BracketConstructiveReal.mk (domeHeight p one_le a m ⟨hm, OrderedFieldFacts.le_of_lt hm1⟩) := by
  rw [domeHeight_inside p one_le a _ hm1, ← exp_domeLog p one_le hm hm1, ← expOfConstructiveReal_add]
  show _ = expOfConstructiveReal (BracketConstructiveReal.mk a * BracketConstructiveReal.mk (domeLog p one_le hm hm1)); congr 1; constructive_ring

include a_nonneg a_le_one in
theorem domeHeight_falls (x y : α) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (h : x ≤ y) : domeHeight p one_le a y hy ≤ domeHeight p one_le a x hx := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let A := BracketConstructiveReal.mk a
  have a0 : P.nonneg A := (congrArg P.nonneg (show A - 0 = A by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 a_nonneg)
  by_cases last : 1 ≤ x
  · rw [domeHeight_last p one_le a hy (OrderedFieldFacts.le_trans last h)]; exact domeHeight_nonneg p one_le a x hx
  · have hx1 := OrderedFieldFacts.lt_of_not_le last
    have under := domeHeight_under_tangent p one_le a a_nonneg a_le_one hy hx.1 hx1
    have drop := P.mul (P.mul a0 (expOfConstructiveReal_nonneg ((A - 1) * BracketConstructiveReal.mk (domeLog p one_le hx.1 hx1)))) ((NonnegPart.le_iff_nonneg _ _).1 (powFromZero_rises p one_le h))
    refine (NonnegPart.le_iff_nonneg _ _).2 ((congrArg P.nonneg ?_).mp (P.add under drop))
    have value := exp_split p one_le a hx.1 hx1
    generalize expOfConstructiveReal ((BracketConstructiveReal.mk a - 1) * BracketConstructiveReal.mk (domeLog p one_le hx.1 hx1)) = E at *
    rw [← value]; show _ + A * _ * _ = _; constructive_ring

/-- **The weight (1 − x^p)^a** as a falling weight on [0, 1] -/
def dome : FallingWeight α where
  height := domeHeight p one_le a
  nonneg := domeHeight_nonneg p one_le a
  falls x y hx hy h := domeHeight_falls p one_le a a_nonneg a_le_one x y hx hy h

theorem dome_at {x : α} (hx : 0 ≤ x ∧ x ≤ 1) :
    (dome p one_le a a_nonneg a_le_one).at x = BracketConstructiveReal.mk (domeHeight p one_le a x hx) := FallingWeight.at_eq _ _ hx

theorem dome_last : (dome p one_le a a_nonneg a_le_one).at 1 = 0 := by
  rw [dome_at p one_le a a_nonneg a_le_one ⟨OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one, OrderedFieldFacts.le_refl⟩, domeHeight_last p one_le a _ OrderedFieldFacts.le_refl]; rfl

/-- **The weight bends down** -/
theorem dome_concave (x d : α) (hx : 0 ≤ x) (hd : 0 ≤ d) (hy : x + d + d ≤ 1) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (2 * (dome p one_le a a_nonneg a_le_one).at (x + d) - (dome p one_le a a_nonneg a_le_one).at x - (dome p one_le a a_nonneg a_le_one).at (x + d + d)) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let A := BracketConstructiveReal.mk a
  have a0 : P.nonneg A := (congrArg P.nonneg (show A - 0 = A by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 a_nonneg)
  rcases above_or_not d with h | h
  · have hm0 : 0 ≤ x + d := by constructive_linarith
    have hm1 : x + d < 1 := by constructive_linarith
    have ix : 0 ≤ x ∧ x ≤ 1 := ⟨hx, by constructive_linarith⟩
    have iy : 0 ≤ x + d + d ∧ x + d + d ≤ 1 := ⟨by constructive_linarith, hy⟩
    rw [dome_at p one_le a a_nonneg a_le_one ix, dome_at p one_le a a_nonneg a_le_one iy, dome_at p one_le a a_nonneg a_le_one ⟨hm0, OrderedFieldFacts.le_of_lt hm1⟩]
    have both := P.add (domeHeight_under_tangent p one_le a a_nonneg a_le_one ix hm0 hm1) (domeHeight_under_tangent p one_le a a_nonneg a_le_one iy hm0 hm1)
    have bend := P.mul (P.mul a0 (expOfConstructiveReal_nonneg ((A - 1) * BracketConstructiveReal.mk (domeLog p one_le hm0 hm1)))) (powFromZero_convex p one_le hx h)
    refine (congrArg P.nonneg ?_).mp (P.add both bend)
    have value := exp_split p one_le a hm0 hm1
    generalize expOfConstructiveReal ((BracketConstructiveReal.mk a - 1) * BracketConstructiveReal.mk (domeLog p one_le hm0 hm1)) = E at *
    rw [← value]; show _ + A * _ * _ = _; constructive_ring
  · have z : d = 0 := Std.IsPartialOrder.le_antisymm _ _ h hd
    subst z
    refine (congrArg P.nonneg ?_).mp P.zero
    rw [show x + 0 + 0 = x + 0 by constructive_ring, show x + 0 = x by constructive_ring]; constructive_ring

theorem dome_start : (dome p one_le a a_nonneg a_le_one).at 0 = 1 := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have h1 : (0 : α) < 1 := OrderedFieldFacts.zero_lt_one
  rw [dome_at p one_le a a_nonneg a_le_one ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_of_lt h1⟩, domeHeight_inside p one_le a _ h1]
  show expOfConstructiveReal (BracketConstructiveReal.mk a * BracketConstructiveReal.mk (domeLog p one_le OrderedFieldFacts.le_refl h1)) = 1
  have e := exp_domeLog p one_le OrderedFieldFacts.le_refl h1
  rw [powFromZero_of_le p OrderedFieldFacts.le_refl, show (1 : BracketConstructiveReal α) - BracketConstructiveReal.mk (ofRat 0) = 1 by show (1 : BracketConstructiveReal α) - 0 = 1; constructive_ring] at e
  generalize BracketConstructiveReal.mk (domeLog p one_le OrderedFieldFacts.le_refl h1) = l at *
  have back := expOfConstructiveReal_mul_neg l
  rw [e, Semiring.one_mul] at back
  have up := one_add_le_exp_everywhere l
  have down := one_add_le_exp_everywhere (-l)
  rw [e] at up; rw [back] at down
  have zero : l = 0 := P.eq_zero ((congrArg P.nonneg (by constructive_ring)).mp down) ((congrArg P.nonneg (by constructive_ring)).mp up)
  rw [zero, Semiring.mul_zero, expOfConstructiveReal_zero]

/-- **The margin for the Lee–Yang weight** -/
theorem dome_margin (V U : Bracket α) (hV : ofRat (0 : α) ≤ V) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg
      (squaredNorm (ofBrackets V U) * squaredNorm (ofBrackets V U) * squaredNorm (cosineArea (dome p one_le a a_nonneg a_le_one) V U hV)
        - (BracketConstructiveReal.mk V * (1 - expOfConstructiveReal (-BracketConstructiveReal.mk V))) * (BracketConstructiveReal.mk V * (1 - expOfConstructiveReal (-BracketConstructiveReal.mk V)))) := by
  refine (congrArg (NonnegPart.ofConstructiveReals (α := α)).nonneg ?_).mp (cosineArea_margin (dome p one_le a a_nonneg a_le_one) V U hV (dome_last p one_le a a_nonneg a_le_one) (dome_concave p one_le a a_nonneg a_le_one))
  rw [dome_start, Semiring.one_mul]; rfl

/-- **All zeros on the line** -/
theorem dome_zeros_on_the_line (V U : Bracket α) (hV : ofRat (0 : α) ≤ V)
    (zero : cosineArea (dome p one_le a a_nonneg a_le_one) V U hV = 0) : BracketConstructiveReal.mk V = 0 := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  have v0 : P.nonneg (BracketConstructiveReal.mk V) := (congrArg P.nonneg (show BracketConstructiveReal.mk V - 0 = BracketConstructiveReal.mk V by constructive_ring)).mp ((NonnegPart.le_iff_nonneg _ _).1 hV)
  have margin := dome_margin p one_le a a_nonneg a_le_one V U hV
  rw [zero] at margin
  generalize BracketConstructiveReal.mk V = v at *
  generalize ofBrackets V U = z at *
  let r := expOfConstructiveReal (-v)
  have flat : v * (1 - r) = 0 := by
    apply P.eq_zero_of_mul_self
    refine P.eq_zero (P.mul_self _) ((congrArg P.nonneg ?_).mp margin)
    show squaredNorm z * squaredNorm z * (0 * 0 + 0 * 0) - _ = _; constructive_ring
  -- 1 − r ≥ v·r, so v²·r ≤ 0
  have back := expOfConstructiveReal_mul_neg v
  have steep := P.mul (expOfConstructiveReal_nonneg (-v)) (one_add_le_exp_everywhere v)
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
end Moves.Limits.PowerDomeWeight
