import FusedAlgebra.Foundations.Lean_9_2_5_4_33__GammaOfNumber

/-!
# Γ(s + 1) = s · Γ(s) for every number s > 0 (page 9.2.5.4.34)

**The picture.** Take the curve that runs through the points (u, v) = (t^s, e^(−t)) as t goes
from a to b. The region it bounds with the axes has one area, and it can be cut two ways.
Cut it across, along t, and you add up t^s·e^(−t): Γ(s + 1)'s height. Cut it down, along u,
and you add up s·t^(s−1)·e^(−t): s times Γ(s)'s height. The two areas differ only by the two
corner rectangles a^s·e^(−a) and b^s·e^(−b). Near 0 and far out the corners shrink to
nothing, so Γ(s + 1) = s·Γ(s).

**How it is proved, all in boxes.** On one small piece [x, y] the rise of t^s sits between
s·x^s·(y − x)/y and s·y^s·(y − x)/x (log as area under 1/t, page 9.2.5.4.30), and the drop of
e^(−t) between e^(−y)·(y − x) and e^(−x)·(y − x). So on that piece the two cuts differ by at
most a thin strip. Over an even grid the strips telescope into one box of width w, and w can
be as small as we like, so the gap on [a, b] is exactly 0
(`yield_area_by_parts`, any rising curve times any falling curve; this
is its setting `yield_area_by_parts_of_power_times_exp`). The halving shells near 0 and unit pieces far out from
page 9.2.5.4.33 then carry it to the whole line (`gamma_of_number_add_one_equal_mul`).

One argument for every s > 0, no split at s = 1 and no case by case. Known math (integration
by parts for Γ; Mathlib `Real.Gamma_add_one`), reframed as one region cut two ways.
-/

-- To move to OrderedFieldFacts
/-! ## The smaller of two (to move to OrderedFieldFacts)

  `min` in an ordered type with a decidable order, as core Lean's `minOfLe` gives it (if a ≤ b then a else b), the
  partner of the `max` facts parked on page 9.2.5.4.26. Core's `Rat` takes its `min` from `minOfLe` too. -/

namespace OrderedFieldFacts

set_option linter.unusedSectionVars false

section MinFacts
variable {α : Type} [LE α] [Std.IsLinearOrder α] [DecidableLE α]
attribute [local instance] minOfLe

theorem min_le_left (a b : α) : min a b ≤ a := by
  show (if a ≤ b then a else b) ≤ a
  split
  · exact Std.IsPreorder.le_refl a
  · exact (Std.IsLinearPreorder.le_total a b).resolve_left (by assumption)

theorem min_le_right (a b : α) : min a b ≤ b := by
  show (if a ≤ b then a else b) ≤ b
  split
  · assumption
  · exact Std.IsPreorder.le_refl b

theorem le_min {a b c : α} (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by
  show c ≤ (if a ≤ b then a else b)
  split
  · exact ha
  · exact hb

theorem min_eq_left {a b : α} (h : a ≤ b) : min a b = a := by
  show (if a ≤ b then a else b) = a
  split
  · rfl
  · exact absurd h (by assumption)

theorem min_eq_right {a b : α} (h : b ≤ a) : min a b = b := by
  show (if a ≤ b then a else b) = b
  split
  · exact Std.IsPartialOrder.le_antisymm _ _ (by assumption) h
  · rfl

end MinFacts

end OrderedFieldFacts

namespace Moves.Limits.GammaStepOfNumber

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.CosOfNumber Moves.Limits.GammaFractions Moves.Limits.PowerOfNumber Moves.Limits.AreaLog
open Moves.Limits.LogAll Moves.Limits.FractionPowers Moves.Limits.ExpOfLog Moves.Limits.BoxAreas
open CircleOp.Cube Moves.Limits.Gamma Moves.Limits.ToInfinity Moves.Limits.GammaTForm Moves.Limits.NumberCurves Moves
open Moves.Limits.GammaOfNumber

set_option linter.unusedSectionVars false

/-! ## Bracket tools: orders by what is left over -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

theorem add_nonneg {x y : Bracket α} (hx : ofRat (0 : α) ≤ x) (hy : ofRat (0 : α) ≤ y) : ofRat (0 : α) ≤ add x y :=
  fun n => by show (0 : α) ≤ x.hi n + y.hi n; exact OrderedFieldFacts.add_nonneg (hx n) (hy n)

/-- X ≤ Y when X holds a fraction q m at every step m with q m ≤ Y. -/
theorem le_of_holds_below {X Y : Bracket α} (q : Nat → α) (hq : ∀ m, X.Holds m (q m)) (hY : ∀ m, ofRat (q m) ≤ Y) :
    X ≤ Y := fun n => OrderedFieldFacts.le_trans (hq n).1 (hY n n)

/-- X ≤ Y when Y holds a fraction q m at every step m with X ≤ q m. -/
theorem le_of_holds_above {X Y : Bracket α} (q : Nat → α) (hq : ∀ m, Y.Holds m (q m)) (hX : ∀ m, X ≤ ofRat (q m)) :
    X ≤ Y := fun n => OrderedFieldFacts.le_trans (hX n n) (hq n).2

theorem zero_le_ofRat {q : α} (h : 0 ≤ q) : ofRat (0 : α) ≤ ofRat q := fun _ => h

theorem holds_max_lo (X : Bracket α) (hX : ofRat (0 : α) ≤ X) (m : Nat) : X.Holds m (max (X.lo m) 0) :=
  ⟨OrderedFieldFacts.le_max_left _ _, OrderedFieldFacts.max_le (X.lo_le_hi m) (hX m)⟩

theorem sub_le_sub_left {A B C : Bracket α} (h : B ≤ C) : sub A C ≤ sub A B := by
  intro n; have := h n; have := A.lo_le_hi n
  show A.lo n + -C.hi n ≤ A.hi n + -B.lo n; constructive_linarith

theorem neg_anti {x y : Bracket α} (h : x ≤ y) : neg y ≤ neg x := fun n => by
  have := h n; show -y.hi n ≤ -x.lo n; constructive_linarith

end Generic

/-- B is at least A when B is A plus something at least 0. -/
theorem le_of_equal_add {A B N : Bracket Rat} (hN : ofRat (0 : Rat) ≤ N) (h : B ≈ add A N) : A ≤ B :=
  le_of_equal_le (equal_refl _) (equal_symm h) (le_add_of_zero_le hN)

/-! ## e above its tangent line, for numbers -/

/-- **e above its tangent line** for a number Z ≥ 0: 1 + Z ≤ e^Z. -/
theorem one_add_le_expOfNumber {Z : Bracket Rat} (hZ : ofRat (0 : Rat) ≤ Z) : add (ofRat (1 : Rat)) Z ≤ expOfNumber Z :=
  le_of_holds_below (fun m => 1 + max (Z.lo m) 0)
    (fun m => add_holds (ofRat_holds 1 m) (holds_max_lo Z hZ m))
    (fun m => ofRat_one_add_le_expOfNumber (OrderedFieldFacts.le_max_right _ _) (RisingFalling.ofRat_max_lo_le Z hZ m))

theorem expOfNumber_neg_mul (Z : Bracket Rat) : mul (expOfNumber (neg Z)) (expOfNumber Z) ≈ ofRat (1 : Rat) :=
  equal_trans (equal_symm (expOfNumber_add_equal_mul _ _))
    (equal_trans (expOfNumber_congr (by bracket_ring)) expOfNumber_zero_equal_one)

/-- **e above its tangent line on the left** for a number Z ≥ 0: 1 − Z ≤ e^(−Z). -/
theorem one_sub_le_expOfNumber_neg {Z : Bracket Rat} (hZ : ofRat (0 : Rat) ≤ Z) : sub (ofRat (1 : Rat)) Z ≤ expOfNumber (neg Z) := by
  refine le_of_holds_below (fun m => 1 - Z.hi m) (fun m => sub_holds (ofRat_holds 1 m) (holds_hi' Z m)) ?_
  intro m
  have hz0 : 0 ≤ Z.hi m := hZ m
  have hE0 : ofRat (0 : Rat) ≤ expOfNumber (neg Z) := expOfNumber_nonneg _
  by_cases hz : Z.hi m < 1
  · have hpos : 0 < 1 - Z.hi m := by constructive_linarith
    have e : (1 - Z.hi m)⁻¹ * (1 - Z.hi m) = 1 :=
      yield_equal_one_from_product_with_inverse .first _ (OrderedFieldFacts.ne_of_gt hpos)
    have hc := expOfNumber_le_ofRat (u := Z.hi m) (c := (1 - Z.hi m)⁻¹) hZ (RisingFalling.le_ofRat_hi Z m) hz0 hz
      (OrderedFieldFacts.le_of_eq e.symm)
    -- 1 = e^(−Z)·e^Z ≤ e^(−Z)·c, so 1 − z = (1 − z)·1 ≤ e^(−Z)·c·(1 − z) = e^(−Z)
    have h1 : ofRat (1 : Rat) ≤ mul (expOfNumber (neg Z)) (ofRat (1 - Z.hi m)⁻¹) :=
      le_of_equal_le (expOfNumber_neg_mul Z) (equal_refl _)
        (bracket_mul_le_mul_of_nonneg hE0 (expOfNumber_nonneg Z) (le_refl _) hc)
    have h2 := bracket_mul_le_mul_of_nonneg (zero_le_ofRat (by decide : (0:Rat) ≤ 1))
      (zero_le_ofRat (OrderedFieldFacts.le_of_lt hpos)) h1 (le_refl (ofRat (1 - Z.hi m)))
    refine le_of_equal_le ?_ ?_ h2
    · exact equal_trans (mul_ofRat_equal _ _) (by rw [OrderedFieldFacts.one_mul]; exact equal_refl _)
    · exact equal_of_points fun n => ⟨_, _, mul_holds (mul_holds (holds_lo _ n) (ofRat_holds _ n)) (ofRat_holds _ n),
        holds_lo _ n, by rw [OrderedFieldFacts.mul_assoc, e, OrderedFieldFacts.mul_one]⟩
  · have h1 : 1 ≤ Z.hi m := OrderedFieldFacts.le_of_not_lt hz
    exact le_trans (fun _ => show 1 - Z.hi m ≤ (0:Rat) by constructive_linarith) hE0


/-! ## Identities, stated once on plain numbers -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

theorem id_split_mul (S a b : Bracket α) : mul S b ≈ add (mul S a) (mul S (sub b a)) := by bracket_ring

theorem id_split_mul_neg (S a b : Bracket α) : mul S a ≈ add (mul S b) (neg (mul S (sub b a))) := by bracket_ring

theorem id_one_add (U S M : Bracket α) : mul U (add (ofRat (1 : α)) (mul S M)) ≈ add U (mul (mul S U) M) := by bracket_ring

theorem id_one_sub (U S M : Bracket α) : add (mul U (sub (ofRat (1 : α)) (mul S M))) (mul (mul S U) M) ≈ U := by bracket_ring

theorem id_one_add_w (V : Bracket α) (w : α) : mul V (ofRat (1 + w)) ≈ add V (mul V (ofRat w)) := by bracket_ring

theorem id_one_sub_w (V : Bracket α) (w : α) : add (mul V (sub (ofRat (1 : α)) (ofRat w))) (mul V (ofRat w)) ≈ V := by
  bracket_ring

theorem le_add_of_equal_add {P Q R X : Bracket α} (e : R ≈ add P Q) (h : P ≤ X) : R ≤ add X Q :=
  le_of_equal_le (equal_symm e) (equal_refl _) (add_le_add h (le_refl Q))

end Generic

/-! ## One piece [x, y]: how far t^s rises and e^(−t) falls -/

/-- t^s rises across [x, y] by at least s·x^s·(y − x)/y. -/
theorem pow_rise_ge (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    add (powOfNumber x hx S) (mul (mul S (powOfNumber x hx S)) (mul (ofRat (y - x)) (ofRat y⁻¹))) ≤
      powOfNumber y hy S := by
  have hl : ofRat ((y - x) * y⁻¹) ≤ sub (log y hy) (log x hx) := (yield_log_rise_between_inner_and_outer_box_areas hx hxy).1
  have hw : 0 ≤ (y - x) * y⁻¹ :=
    yield_product_keeps_sign_above_zero .weak (by constructive_linarith) (yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hy))
  have hZ : ofRat (0 : Rat) ≤ mul S (sub (log y hy) (log x hx)) := zero_le_mul hS (le_trans (zero_le_ofRat hw) hl)
  have e : powOfNumber y hy S ≈ mul (powOfNumber x hx S) (expOfNumber (mul S (sub (log y hy) (log x hx)))) :=
    equal_trans (expOfNumber_congr (id_split_mul S (log x hx) (log y hy))) (expOfNumber_add_equal_mul _ _)
  have h1 : add (ofRat (1 : Rat)) (mul S (mul (ofRat (y - x)) (ofRat y⁻¹))) ≤ expOfNumber (mul S (sub (log y hy) (log x hx))) :=
    le_trans (add_le_add (le_refl _) (mul_le_mul_left_of_nonneg hS
      (le_of_equal_le (equal_symm (mul_ofRat_equal _ _)) (equal_refl _) hl))) (one_add_le_expOfNumber hZ)
  exact le_of_equal_le (id_one_add _ _ _) (equal_symm e) (mul_le_mul_left_of_nonneg (expOfNumber_nonneg _) h1)

/-- t^s rises across [x, y] by at most s·y^s·(y − x)/x. -/
theorem pow_rise_le (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    powOfNumber y hy S ≤
      add (powOfNumber x hx S) (mul (mul S (powOfNumber y hy S)) (mul (ofRat (y - x)) (ofRat x⁻¹))) := by
  have hb := yield_log_rise_between_inner_and_outer_box_areas hx hxy
  have hl : ofRat ((y - x) * y⁻¹) ≤ sub (log y hy) (log x hx) := hb.1
  have hu : sub (log y hy) (log x hx) ≤ ofRat ((y - x) * x⁻¹) := hb.2
  have hw : 0 ≤ (y - x) * y⁻¹ :=
    yield_product_keeps_sign_above_zero .weak (by constructive_linarith) (yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt hy))
  have hZ : ofRat (0 : Rat) ≤ mul S (sub (log y hy) (log x hx)) := zero_le_mul hS (le_trans (zero_le_ofRat hw) hl)
  have e : powOfNumber x hx S ≈ mul (powOfNumber y hy S) (expOfNumber (neg (mul S (sub (log y hy) (log x hx))))) :=
    equal_trans (expOfNumber_congr (id_split_mul_neg S (log x hx) (log y hy))) (expOfNumber_add_equal_mul _ _)
  have h1 : sub (ofRat (1 : Rat)) (mul S (mul (ofRat (y - x)) (ofRat x⁻¹))) ≤
      expOfNumber (neg (mul S (sub (log y hy) (log x hx)))) :=
    le_trans (sub_le_sub_left (mul_le_mul_left_of_nonneg hS
      (le_of_equal_le (equal_refl _) (equal_symm (mul_ofRat_equal _ _)) hu))) (one_sub_le_expOfNumber_neg hZ)
  exact le_add_of_equal_add (equal_symm (id_one_sub _ _ _))
    (le_of_equal_le (equal_refl _) (equal_symm e) (mul_le_mul_left_of_nonneg (expOfNumber_nonneg _) h1))

/-- e^(−t) falls across [x, y] by at least e^(−y)·(y − x). -/
theorem exp_drop_ge {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : add (exp (-y)) (mul (exp (-y)) (ofRat (y - x))) ≤ exp (-x) := by
  have e : exp (-x) ≈ mul (exp (-y)) (exp (y - x)) := by
    have := BracketConstructiveReals.BracketConstructiveReal.exact (exp_add_equal_mul (-y) (y - x)); rwa [show -y + (y - x) = -x by constructive_ring] at this
  exact le_of_equal_le (id_one_add_w _ _) (equal_symm e)
    (mul_le_mul_left_of_nonneg (exp_neg_between_zero_and_two_over y (by constructive_linarith)).1 (one_add_le_exp (y - x) (by constructive_linarith)))

/-- e^(−t) falls across [x, y] by at most e^(−x)·(y − x). -/
theorem exp_drop_le {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : exp (-x) ≤ add (exp (-y)) (mul (exp (-x)) (ofRat (y - x))) := by
  have e : exp (-y) ≈ mul (exp (-x)) (exp (-(y - x))) := by
    have := BracketConstructiveReals.BracketConstructiveReal.exact (exp_add_equal_mul (-x) (-(y - x))); rwa [show -x + -(y - x) = -y by constructive_ring] at this
  have h1 : sub (ofRat (1 : Rat)) (ofRat (y - x)) ≤ exp (-(y - x)) :=
    le_of_equal_le (equal_refl _)
      (equal_trans (expOfNumber_congr ((equal_ofRat_iff _ _).2 fun n => neg_holds (ofRat_holds _ n)))
        (expOfNumber_ofRat_equal _))
      (one_sub_le_expOfNumber_neg (zero_le_ofRat (by constructive_linarith)))
  exact le_add_of_equal_add (equal_symm (id_one_sub_w _ _))
    (le_of_equal_le (equal_refl _) (equal_symm e) (mul_le_mul_left_of_nonneg (exp_neg_between_zero_and_two_over x hx).1 h1))


/-! ## Corner boxes, as numbers -/

/-- The area under a rising-times-falling height on [a, b] sits between two corner boxes:
the low box uses the rising part's start and the falling part's end, the high box the
rising part's end and the falling part's start. A two-sided form of
`rising_falling_area_at_most_corner_box` (which reads the corner-height field). -/
theorem rising_falling_area_between_corner_boxes {a b : Rat} (R : RisingFalling a b) :
    mul (mul (R.rising a ⟨OrderedFieldFacts.le_refl, R.le⟩) (R.falling b ⟨R.le, OrderedFieldFacts.le_refl⟩)) (ofRat (b - a)) ≤ R.toBoxHeights.area ∧
      R.toBoxHeights.area ≤ mul (mul (R.rising b ⟨R.le, OrderedFieldFacts.le_refl⟩) (R.falling a ⟨OrderedFieldFacts.le_refl, R.le⟩)) (ofRat (b - a)) := by
  constructor
  · refine le_of_holds_below (fun m => R.floor m a b * (b - a)) (fun m => ?_) (fun m => ?_)
    · unfold RisingFalling.floor
      rw [loAt_of ⟨OrderedFieldFacts.le_refl, R.le⟩, loAt_of ⟨R.le, OrderedFieldFacts.le_refl⟩]
      exact mul_holds (mul_holds (holds_max_lo _ (R.rising_nonneg _ _) m) (holds_max_lo _ (R.falling_nonneg _ _) m))
        (ofRat_holds _ m)
    · have := R.toBoxHeights.floor_sum_le_area (L := [(b, a, b, R.floor m a b)])
        ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl, R.le, OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl, R.floor_ok m a b OrderedFieldFacts.le_refl R.le OrderedFieldFacts.le_refl, trivial⟩ rfl
      simpa only [pieceSum, OrderedFieldFacts.add_zero] using this
  · exact le_of_holds_above (fun m => (R.rising b ⟨R.le, OrderedFieldFacts.le_refl⟩).hi m * (R.falling a ⟨OrderedFieldFacts.le_refl, R.le⟩).hi m * (b - a))
      (fun m => mul_holds (mul_holds (holds_hi' _ m) (holds_hi' _ m)) (ofRat_holds _ m))
      (fun m => rising_falling_area_at_most_corner_box R (RisingFalling.le_ofRat_hi _ m) (RisingFalling.le_ofRat_hi _ m))

/-! ## The two slicings of one region -/

/-- t^s·e^(−t) on [a, b], 0 < a: rising t^s times falling e^(−t). -/
def stepShape (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : RisingFalling a b where
  le := hab
  rising t ht := powOfNumber t (pos_of_ge ha ht.1) S
  falling t _ := exp (-t)
  rising_nonneg _ _ := expOfNumber_nonneg _
  falling_nonneg _ ht := (exp_neg_between_zero_and_two_over _ (OrderedFieldFacts.le_of_lt (pos_of_ge ha ht.1))).1
  rises _ _ _ _ hxy := pow_rises S hS _ _ hxy
  falls _ _ hx _ hxy := exp_neg_antitone (OrderedFieldFacts.le_of_lt (pos_of_ge ha hx.1)) hxy

/-- The area under t^s·e^(−t) on [a, b]. -/
def stepPiece (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : Bracket Rat :=
  (stepShape S hS ha hab).toBoxHeights.area

/-- The corner t^s·e^(−t) of the region at one end. -/
def cornerTerm (S : Bracket Rat) {t : Rat} (ht : 0 < t) : Bracket Rat := mul (powOfNumber t ht S) (exp (-t))

/-! ## The strips stack into one box -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

/-- A running sum of numbers. -/
def bsum (g : Nat → Bracket α) : Nat → Bracket α
  | 0 => ofRat (0 : α)
  | k + 1 => add (bsum g k) (g k)

theorem id_stack_step (R0 R R' F0 F F' : Bracket α) :
    sub (sub (mul (ofRat (2 : α)) (mul R' F0)) (mul R0 F0)) (mul R' F') ≈
      add (add (sub (sub (mul (ofRat (2 : α)) (mul R F0)) (mul R0 F0)) (mul R F)) (sub (mul R' F) (mul R F')))
        (mul (sub R' R) (add (sub F0 F) (sub F0 F'))) := by bracket_ring

theorem id_stack_zero (R F : Bracket α) : sub (sub (mul (ofRat (2 : α)) (mul R F)) (mul R F)) (mul R F) ≈ ofRat (0 : α) := by
  bracket_ring

theorem id_stack_end (R0 R F0 F : Bracket α) :
    mul (ofRat (2 : α)) (mul R F0) ≈ add (sub (sub (mul (ofRat (2 : α)) (mul R F0)) (mul R0 F0)) (mul R F)) (add (mul R0 F0) (mul R F)) := by
  bracket_ring

theorem anti_from_steps (f : Nat → Bracket α) (hf : ∀ k, f (k + 1) ≤ f k) : ∀ k, f k ≤ f 0
  | 0 => le_refl _
  | k + 1 => le_trans (hf k) (anti_from_steps f hf k)

end Generic

/-- **yield successive cross product sum at most twice end product** (candidate move, query level).

Layman's: when a rising list r and a falling list f are both at least 0, the corner gaps
r(i+1)·f(i) − r(i)·f(i+1), added up over all steps, never come to more than twice the one big
box r(k)·f(0). Thin strips along a staircase fit inside one rectangle.

Formal: for r, f : ℕ → ℝ≥0 with r monotone and f antitone,
Σ_{i<k} (r(i+1)·f(i) − r(i)·f(i+1)) ≤ 2·r(k)·f(0). It is the bookkeeping behind summation by
parts (Abel summation); Mathlib's nearest is `Finset.sum_range_by_parts`.
    Was: yield rising falling gaps stack into one box (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_successive_cross_product_sum_at_most_twice_end_product (r f : Nat → Bracket Rat) (hr0 : ∀ k, ofRat (0 : Rat) ≤ r k)
    (hf0 : ∀ k, ofRat (0 : Rat) ≤ f k) (hr : ∀ k, r k ≤ r (k + 1)) (hf : ∀ k, f (k + 1) ≤ f k) (k : Nat) :
    bsum (fun i => sub (mul (r (i + 1)) (f i)) (mul (r i) (f (i + 1)))) k ≤ mul (ofRat (2 : Rat)) (mul (r k) (f 0)) := by
  have hfa := anti_from_steps f hf
  let T : Nat → Bracket Rat := fun k => sub (sub (mul (ofRat (2 : Rat)) (mul (r k) (f 0))) (mul (r 0) (f 0))) (mul (r k) (f k))
  have run : ∀ k, bsum (fun i => sub (mul (r (i + 1)) (f i)) (mul (r i) (f (i + 1)))) k ≤ T k := by
    intro k
    induction k with
    | zero => exact le_of_equal_le (equal_refl _) (equal_symm (id_stack_zero _ _)) (le_refl _)
    | succ k ih =>
      refine le_trans (add_le_add ih (le_refl _)) (le_of_equal_add ?_ (id_stack_step (r 0) (r k) (r (k + 1)) (f 0) (f k) (f (k + 1))))
      exact zero_le_mul (zero_le_sub_of_le (hr k))
        (add_nonneg (zero_le_sub_of_le (hfa k)) (zero_le_sub_of_le (hfa (k + 1))))
  exact le_trans (run k) (le_of_equal_add (add_nonneg (zero_le_mul (hr0 0) (hf0 0)) (zero_le_mul (hr0 k) (hf0 k)))
    (id_stack_end (r 0) (r k) (f 0) (f k)))

/-! ## The gap on [a, b] goes to 0 -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

/-- The even grid a, a + w, a + 2w, … -/
def gridAt (a w : α) (k : Nat) : α := a + (k : α) * w

theorem le_gridAt {a w : α} (hw : 0 ≤ w) (k : Nat) : a ≤ gridAt a w k := by
  have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.natCast_nonneg (α := α) (a := k)) hw
  simp only [gridAt]; constructive_linarith

theorem gridAt_le_succ {a w : α} (hw : 0 ≤ w) (k : Nat) : gridAt a w k ≤ gridAt a w (k + 1) := by
  simp only [gridAt]; rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; constructive_linarith

theorem gridAt_pos {a w : α} (ha : 0 < a) (hw : 0 ≤ w) (k : Nat) : 0 < gridAt a w k :=
  OrderedFieldFacts.lt_of_lt_of_le ha (le_gridAt hw k)

theorem id_gap_join {P P1 P2 Q Q1 Q2 : Bracket α} (S Ea Eb Ec : Bracket α) (hP : P ≈ add P1 P2) (hQ : Q ≈ add Q1 Q2) :
    sub (sub P (mul S Q)) (sub Ea Ec) ≈
      add (sub (sub P1 (mul S Q1)) (sub Ea Eb)) (sub (sub P2 (mul S Q2)) (sub Eb Ec)) := by
  refine equal_trans (add_congr (add_congr hP (neg_congr (mul_congr (equal_refl S) hQ))) (equal_refl _)) ?_
  bracket_ring

theorem chain_step {G G' g B b : Bracket α} (e : G' ≈ add G g) (h : neg B ≤ G ∧ G ≤ B) (hg : neg b ≤ g ∧ g ≤ b) :
    neg (add B b) ≤ G' ∧ G' ≤ add B b := by
  constructor
  · refine le_of_equal_le (equal_refl _) (equal_symm e) (le_trans ?_ (add_le_add h.1 hg.1))
    intro n; have := B.lo_le_hi n; have := b.lo_le_hi n
    show -(B.hi n + b.hi n) ≤ -B.lo n + -b.lo n; constructive_linarith
  · exact le_of_equal_le (equal_symm e) (equal_refl _) (add_le_add h.2 hg.2)

end Generic

/-- A number caught within ±(c/(N+1))·K for every N is 0. -/
theorem equal_zero_of_within_shrinking (X K : Bracket Rat) (hK : ofRat (0 : Rat) ≤ K) {c : Rat} (hc : 0 ≤ c)
    (h : ∀ N, neg (mul (ofRat (c * overNext N)) K) ≤ X ∧ X ≤ mul (ofRat (c * overNext N)) K) : X ≈ ofRat (0 : Rat) := by
  have hκ : (0:Rat) ≤ K.hi 0 := hK 0
  have box : ∀ N, mul (ofRat (c * overNext N)) K ≤ ofRat (c * overNext N * K.hi 0) := fun N =>
    le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
      (bracket_mul_le_mul_of_nonneg (zero_le_ofRat (yield_product_keeps_sign_above_zero .weak hc
        (OrderedFieldFacts.le_of_lt (overNext_pos N)))) hK (le_refl _) (RisingFalling.le_ofRat_hi K 0))
  have hC : 0 ≤ c * K.hi 0 := yield_product_keeps_sign_above_zero .weak hc hκ
  constructor
  · intro n
    show X.lo n ≤ 0
    apply le_of_le_add_every
    intro δ hδ
    obtain ⟨J, hJ⟩ := overNext_small (c * K.hi 0) hC δ hδ
    have a := le_trans (h J).2 (box J) n
    have b := hJ J (Nat.le_refl _)
    simp only [ofRat] at a
    constructive_linarith
  · intro n
    show (0:Rat) ≤ X.hi n
    have : ∀ δ : Rat, 0 < δ → (0:Rat) ≤ X.hi n + δ := by
      intro δ hδ
      obtain ⟨J, hJ⟩ := overNext_small (c * K.hi 0) hC δ hδ
      have a := le_trans (neg_anti (box J)) (h J).1 n
      have b := hJ J (Nat.le_refl _)
      simp only [ofRat, neg] at a
      constructive_linarith
    apply le_of_le_add_every
    intro δ hδ
    have := this δ hδ
    constructive_linarith

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

theorem id_by_parts {P Q Ea Eb : Bracket α} (S : Bracket α) (h : sub (sub P (mul S Q)) (sub Ea Eb) ≈ ofRat (0 : α)) :
    P ≈ add (mul S Q) (sub Ea Eb) := by
  have e : P ≈ add (sub (sub P (mul S Q)) (sub Ea Eb)) (add (mul S Q) (sub Ea Eb)) := by bracket_ring
  refine equal_trans e (equal_trans (add_congr h (equal_refl _)) ?_)
  bracket_ring

end Generic

/-! ## Area by parts for any rising curve times any falling curve -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

/-- **Two curves with their rates, for area by parts on [a, b]** (a structure; every fact the move reads is a field).

Layman's: a rising curve U and a falling curve V, each never below 0. U's rate of rise is a fixed scale times a
rising part times a falling part; V's rate of fall is a rising part times a falling part. On every piece [x, y]
the field `rise_between` says how far U climbs, caught between the two corner boxes of its rate, and
`drop_between` says the same for how far V drops.

Formal: U ↑, V ↓ on [a, b], U' = scale·R₁·F₁ and −V' = R₂·F₂ with R₁, R₂ monotone, F₁, F₂ antitone, all ≥ 0,
stated without derivatives as two-sided difference bounds on every subinterval. -/
structure ByPartsCurves (a b : α) where
  le : a ≤ b
  scale : Bracket α
  scale_nonneg : ofRat (0 : α) ≤ scale
  rising : Heights a b
  falling : Heights a b
  rate_rising : Heights a b
  rate_falling : Heights a b
  drop_rising : Heights a b
  drop_falling : Heights a b
  rising_nonneg : ∀ t ht, ofRat (0 : α) ≤ rising t ht
  falling_nonneg : ∀ t ht, ofRat (0 : α) ≤ falling t ht
  rate_rising_nonneg : ∀ t ht, ofRat (0 : α) ≤ rate_rising t ht
  rate_falling_nonneg : ∀ t ht, ofRat (0 : α) ≤ rate_falling t ht
  drop_rising_nonneg : ∀ t ht, ofRat (0 : α) ≤ drop_rising t ht
  drop_falling_nonneg : ∀ t ht, ofRat (0 : α) ≤ drop_falling t ht
  rate_rising_rises : ∀ x y hx hy, x ≤ y → rate_rising x hx ≤ rate_rising y hy
  rate_falling_falls : ∀ x y hx hy, x ≤ y → rate_falling y hy ≤ rate_falling x hx
  drop_rising_rises : ∀ x y hx hy, x ≤ y → drop_rising x hx ≤ drop_rising y hy
  drop_falling_falls : ∀ x y hx hy, x ≤ y → drop_falling y hy ≤ drop_falling x hx
  rise_between : ∀ x y hx hy, x ≤ y →
    add (rising x hx) (mul (mul scale (mul (rate_rising x hx) (rate_falling y hy))) (ofRat (y - x))) ≤ rising y hy ∧
    rising y hy ≤ add (rising x hx) (mul (mul scale (mul (rate_rising y hy) (rate_falling x hx))) (ofRat (y - x)))
  drop_between : ∀ x y hx hy, x ≤ y →
    add (falling y hy) (mul (mul (drop_rising x hx) (drop_falling y hy)) (ofRat (y - x))) ≤ falling x hx ∧
    falling x hx ≤ add (falling y hy) (mul (mul (drop_rising y hy) (drop_falling x hx)) (ofRat (y - x)))

end Generic

namespace ByPartsCurves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

section
variable {a b : α} (C : ByPartsCurves a b)

theorem inside {x y t : α} (hx : a ≤ x) (hy : y ≤ b) (ht : x ≤ t ∧ t ≤ y) : a ≤ t ∧ t ≤ b :=
  ⟨OrderedFieldFacts.le_trans hx ht.1, OrderedFieldFacts.le_trans ht.2 hy⟩

/-- The corner U·V at one point. -/
def cornerAt (t : α) (ht : a ≤ t ∧ t ≤ b) : Bracket α := mul (C.rising t ht) (C.falling t ht)

/-- The two corner gaps on [x, y], at two points: across's and down's. -/
def crossPair (x y : α) (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) : Bracket α :=
  add (sub (mul (mul (C.rising y hy) (C.drop_rising y hy)) (C.drop_falling x hx))
      (mul (mul (C.rising x hx) (C.drop_rising x hx)) (C.drop_falling y hy)))
    (mul C.scale (sub (mul (C.rate_rising y hy) (mul (C.rate_falling x hx) (C.falling x hx)))
      (mul (C.rate_rising x hx) (mul (C.rate_falling y hy) (C.falling y hy)))))

end
end Generic

section RatPart
variable {a b : Rat} (C : ByPartsCurves a b)

theorem rate_box_nonneg {x y : Rat} (hxy : x ≤ y) (P : Bracket Rat) (hP : ofRat (0 : Rat) ≤ P) : ofRat (0 : Rat) ≤ mul P (ofRat (y - x)) :=
  zero_le_mul hP (zero_le_ofRat (by constructive_linarith))

/-- U rises: read off `rise_between`. -/
theorem rising_rises (x y : Rat) (hx hy) (h : x ≤ y) : C.rising x hx ≤ C.rising y hy :=
  le_trans (le_add_of_zero_le (rate_box_nonneg h _ (zero_le_mul C.scale_nonneg
    (zero_le_mul (C.rate_rising_nonneg _ _) (C.rate_falling_nonneg _ _))))) (C.rise_between x y hx hy h).1

/-- V falls: read off `drop_between`. -/
theorem falling_falls (x y : Rat) (hx hy) (h : x ≤ y) : C.falling y hy ≤ C.falling x hx :=
  le_trans (le_add_of_zero_le (rate_box_nonneg h _
    (zero_le_mul (C.drop_rising_nonneg _ _) (C.drop_falling_nonneg _ _)))) (C.drop_between x y hx hy h).1

/-- Cut across on [x, y]: height U·(−V') = (U·R₂)·F₂, rising times falling. -/
def acrossOn {x y : Rat} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : RisingFalling x y where
  le := hxy
  rising t ht := mul (C.rising t (inside hx hy ht)) (C.drop_rising t (inside hx hy ht))
  falling t ht := C.drop_falling t (inside hx hy ht)
  rising_nonneg _ _ := zero_le_mul (C.rising_nonneg _ _) (C.drop_rising_nonneg _ _)
  falling_nonneg _ _ := C.drop_falling_nonneg _ _
  rises _ _ _ _ h := bracket_mul_le_mul_of_nonneg (C.rising_nonneg _ _) (C.drop_rising_nonneg _ _)
    (C.rising_rises _ _ _ _ h) (C.drop_rising_rises _ _ _ _ h)
  falls _ _ _ _ h := C.drop_falling_falls _ _ _ _ h

/-- Cut down on [x, y]: height U'·V / scale = R₁·(F₁·V), rising times falling. -/
def downOn {x y : Rat} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : RisingFalling x y where
  le := hxy
  rising t ht := C.rate_rising t (inside hx hy ht)
  falling t ht := mul (C.rate_falling t (inside hx hy ht)) (C.falling t (inside hx hy ht))
  rising_nonneg _ _ := C.rate_rising_nonneg _ _
  falling_nonneg _ _ := zero_le_mul (C.rate_falling_nonneg _ _) (C.falling_nonneg _ _)
  rises _ _ _ _ h := C.rate_rising_rises _ _ _ _ h
  falls _ _ _ _ h := bracket_mul_le_mul_of_nonneg (C.rate_falling_nonneg _ _) (C.falling_nonneg _ _)
    (C.rate_falling_falls _ _ _ _ h) (C.falling_falls _ _ _ _ h)

/-- The by-parts gap on [x, y]: across − scale·down − (corner at x − corner at y). -/
def gapOn {x y : Rat} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) : Bracket Rat :=
  sub (sub (C.acrossOn hx hxy hy).toBoxHeights.area (mul C.scale (C.downOn hx hxy hy).toBoxHeights.area))
    (sub (C.cornerAt x ⟨hx, OrderedFieldFacts.le_trans hxy hy⟩) (C.cornerAt y ⟨OrderedFieldFacts.le_trans hx hxy, hy⟩))

theorem crossPair_nonneg (x y : Rat) (hx hy) (h : x ≤ y) : ofRat (0 : Rat) ≤ C.crossPair x y hx hy := by
  unfold crossPair
  exact add_nonneg
    (zero_le_sub_of_le (bracket_mul_le_mul_of_nonneg (zero_le_mul (C.rising_nonneg _ _) (C.drop_rising_nonneg _ _))
      (C.drop_falling_nonneg _ _)
      (bracket_mul_le_mul_of_nonneg (C.rising_nonneg _ _) (C.drop_rising_nonneg _ _) (C.rising_rises _ _ _ _ h)
        (C.drop_rising_rises _ _ _ _ h)) (C.drop_falling_falls _ _ _ _ h)))
    (zero_le_mul C.scale_nonneg (zero_le_sub_of_le (bracket_mul_le_mul_of_nonneg (C.rate_rising_nonneg _ _)
      (zero_le_mul (C.rate_falling_nonneg _ _) (C.falling_nonneg _ _)) (C.rate_rising_rises _ _ _ _ h)
      (bracket_mul_le_mul_of_nonneg (C.rate_falling_nonneg _ _) (C.falling_nonneg _ _) (C.rate_falling_falls _ _ _ _ h)
        (C.falling_falls _ _ _ _ h)))))

end RatPart

end ByPartsCurves

/-- On one piece the by-parts gap is at most the width times the two corner gaps (plain algebra). -/
theorem by_parts_gap_le {A1 A0 S Ux Uy Vx Vy R1x R1y F1x F1y R2x R2y F2x F2y W : Bracket Rat}
    (hS : ofRat (0 : Rat) ≤ S) (hUx : ofRat (0 : Rat) ≤ Ux) (hVy : ofRat (0 : Rat) ≤ Vy) (hR1y : ofRat (0 : Rat) ≤ R1y) (hF1x : ofRat (0 : Rat) ≤ F1x)
    (hW : ofRat (0 : Rat) ≤ W)
    (hA1 : A1 ≤ mul (mul (mul Uy R2y) F2x) W) (hA0 : mul (mul R1x (mul F1y Vy)) W ≤ A0)
    (hV : add Vy (mul (mul R2x F2y) W) ≤ Vx) (hU : Uy ≤ add Ux (mul (mul S (mul R1y F1x)) W)) (hVV : Vy ≤ Vx) :
    sub (sub A1 (mul S A0)) (sub (mul Ux Vx) (mul Uy Vy)) ≤
      mul W (add (sub (mul (mul Uy R2y) F2x) (mul (mul Ux R2x) F2y))
        (mul S (sub (mul R1y (mul F1x Vx)) (mul R1x (mul F1y Vy))))) := by
  refine le_of_equal_add (N := add (add (add (add (sub (mul (mul (mul Uy R2y) F2x) W) A1)
      (mul S (sub A0 (mul (mul R1x (mul F1y Vy)) W)))) (mul Ux (sub Vx (add Vy (mul (mul R2x F2y) W)))))
      (mul Vy (sub (add Ux (mul (mul S (mul R1y F1x)) W)) Uy))) (mul (mul (mul S (mul R1y F1x)) W) (sub Vx Vy))) ?_ ?_
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (zero_le_sub_of_le hA1)
      (zero_le_mul hS (zero_le_sub_of_le hA0))) (zero_le_mul hUx (zero_le_sub_of_le hV)))
      (zero_le_mul hVy (zero_le_sub_of_le hU)))
      (zero_le_mul (zero_le_mul (zero_le_mul hS (zero_le_mul hR1y hF1x)) hW) (zero_le_sub_of_le hVV))
  · bracket_ring

/-- On one piece the by-parts gap is at least minus the width times the two corner gaps (plain algebra). -/
theorem neg_by_parts_gap_le {A1 A0 S Ux Uy Vx Vy R1x R1y F1x F1y R2x R2y F2x F2y W : Bracket Rat}
    (hS : ofRat (0 : Rat) ≤ S) (hUx : ofRat (0 : Rat) ≤ Ux) (hVy : ofRat (0 : Rat) ≤ Vy) (hR2y : ofRat (0 : Rat) ≤ R2y) (hF2x : ofRat (0 : Rat) ≤ F2x)
    (hW : ofRat (0 : Rat) ≤ W)
    (hA1 : mul (mul (mul Ux R2x) F2y) W ≤ A1) (hA0 : A0 ≤ mul (mul R1y (mul F1x Vx)) W)
    (hV : Vx ≤ add Vy (mul (mul R2y F2x) W)) (hU : add Ux (mul (mul S (mul R1x F1y)) W) ≤ Uy) (hUU : Ux ≤ Uy) :
    neg (mul W (add (sub (mul (mul Uy R2y) F2x) (mul (mul Ux R2x) F2y))
        (mul S (sub (mul R1y (mul F1x Vx)) (mul R1x (mul F1y Vy)))))) ≤
      sub (sub A1 (mul S A0)) (sub (mul Ux Vx) (mul Uy Vy)) := by
  refine le_of_equal_add (N := add (add (add (add (sub A1 (mul (mul (mul Ux R2x) F2y) W))
      (mul S (sub (mul (mul R1y (mul F1x Vx)) W) A0))) (mul Ux (sub (add Vy (mul (mul R2y F2x) W)) Vx)))
      (mul Vy (sub Uy (add Ux (mul (mul S (mul R1x F1y)) W))))) (mul (mul (mul R2y F2x) W) (sub Uy Ux))) ?_ ?_
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (zero_le_sub_of_le hA1)
      (zero_le_mul hS (zero_le_sub_of_le hA0))) (zero_le_mul hUx (zero_le_sub_of_le hV)))
      (zero_le_mul hVy (zero_le_sub_of_le hU))) (zero_le_mul (zero_le_mul (zero_le_mul hR2y hF2x) hW)
      (zero_le_sub_of_le hUU))
  · bracket_ring

namespace ByPartsCurves

section RatPart
variable {a b : Rat} (C : ByPartsCurves a b)

/-- On one piece [x, y] the gap is within ± (y − x) times the corner gaps. -/
theorem piece_gap {x y : Rat} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    neg (mul (ofRat (y - x)) (C.crossPair x y ⟨hx, OrderedFieldFacts.le_trans hxy hy⟩ ⟨OrderedFieldFacts.le_trans hx hxy, hy⟩)) ≤ C.gapOn hx hxy hy ∧
      C.gapOn hx hxy hy ≤ mul (ofRat (y - x)) (C.crossPair x y ⟨hx, OrderedFieldFacts.le_trans hxy hy⟩ ⟨OrderedFieldFacts.le_trans hx hxy, hy⟩) := by
  have Ca := rising_falling_area_between_corner_boxes (C.acrossOn hx hxy hy)
  have Cd := rising_falling_area_between_corner_boxes (C.downOn hx hxy hy)
  have hW : ofRat (0 : Rat) ≤ ofRat (y - x) := zero_le_ofRat (by constructive_linarith)
  have Ux := inside hx hy ⟨OrderedFieldFacts.le_refl, hxy⟩
  have Uy := inside hx hy ⟨hxy, OrderedFieldFacts.le_refl⟩
  constructor
  · exact neg_by_parts_gap_le C.scale_nonneg (C.rising_nonneg _ _) (C.falling_nonneg _ _) (C.drop_rising_nonneg _ _)
      (C.drop_falling_nonneg _ _) hW Ca.1 Cd.2 (C.drop_between x y _ _ hxy).2 (C.rise_between x y _ _ hxy).1
      (C.rising_rises x y _ _ hxy)
  · exact by_parts_gap_le C.scale_nonneg (C.rising_nonneg _ _) (C.falling_nonneg _ _) (C.rate_rising_nonneg _ _)
      (C.rate_falling_nonneg _ _) hW Ca.2 Cd.1 (C.drop_between x y _ _ hxy).1 (C.rise_between x y _ _ hxy).2
      (C.falling_falls x y _ _ hxy)

/-- Gaps over touching pieces add up. -/
theorem gapOn_join {x y z : Rat} (hx : a ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ b) :
    C.gapOn hx (OrderedFieldFacts.le_trans hxy hyz) hz ≈
      add (C.gapOn hx hxy (OrderedFieldFacts.le_trans hyz hz)) (C.gapOn (OrderedFieldFacts.le_trans hx hxy) hyz hz) :=
  id_gap_join C.scale _ _ _
    (yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights _ _ _ (fun _ _ _ => equal_refl _) (fun _ _ _ => equal_refl _))
    (yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights _ _ _ (fun _ _ _ => equal_refl _) (fun _ _ _ => equal_refl _))

theorem gapOn_end_congr {x y y' : Rat} (hx : a ≤ x) (h : y = y') (hxy : x ≤ y) (hy : y ≤ b) (hxy' : x ≤ y')
    (hy' : y' ≤ b) : C.gapOn hx hxy hy ≈ C.gapOn hx hxy' hy' := by
  subst h; exact equal_refl _

end RatPart

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe

section
variable {a b : α} (C : ByPartsCurves a b)

/-- The even grid, held inside [a, b]. -/
def gridIn (_ : ByPartsCurves a b) (w : α) (k : Nat) : α := min (gridAt a w k) b

theorem gridIn_inside {w : α} (hw : 0 ≤ w) (k : Nat) : a ≤ C.gridIn w k ∧ C.gridIn w k ≤ b := by
  unfold gridIn
  exact ⟨OrderedFieldFacts.le_min (le_gridAt hw k) C.le, OrderedFieldFacts.min_le_right _ _⟩

theorem gridIn_le_succ {w : α} (hw : 0 ≤ w) (k : Nat) : C.gridIn w k ≤ C.gridIn w (k + 1) := by
  unfold gridIn
  exact OrderedFieldFacts.le_min
    (OrderedFieldFacts.le_trans (OrderedFieldFacts.min_le_left _ _) (gridAt_le_succ hw k)) (OrderedFieldFacts.min_le_right _ _)

theorem gridAt_zero (a w : α) : gridAt a w 0 = a := by
  unfold gridAt; rw [Semiring.natCast_zero, OrderedFieldFacts.zero_mul, OrderedFieldFacts.add_zero]

theorem gridIn_zero (w : α) : C.gridIn w 0 = a := by
  unfold gridIn; rw [gridAt_zero]; exact OrderedFieldFacts.min_eq_left C.le

theorem gridIn_step_le {w : α} (hw : 0 ≤ w) (k : Nat) : C.gridIn w (k + 1) - C.gridIn w k ≤ w := by
  unfold gridIn
  have h2 := OrderedFieldFacts.min_le_left (gridAt a w (k + 1)) b
  have h3 := OrderedFieldFacts.min_le_right (gridAt a w (k + 1)) b
  have e : gridAt a w (k + 1) = gridAt a w k + w := by
    unfold gridAt; rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; constructive_ring
  by_cases h : gridAt a w k ≤ b
  · rw [OrderedFieldFacts.min_eq_left h]; constructive_linarith
  · rw [OrderedFieldFacts.min_eq_right ((OrderedFieldFacts.le_total (a := gridAt a w k) (b := b)).resolve_left h)]
    constructive_linarith

theorem gridIn_from_start {w : α} (hw : 0 ≤ w) (k : Nat) : C.gridIn w 0 ≤ C.gridIn w k := by
  rw [gridIn_zero]; exact (C.gridIn_inside hw k).1

end
end Generic

section RatPart
variable {a b : Rat} (C : ByPartsCurves a b)

theorem gapOn_congr {x x' y y' : Rat} (h1 : x = x') (h2 : y = y') (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
    (hx' : a ≤ x') (hxy' : x' ≤ y') (hy' : y' ≤ b) : C.gapOn hx hxy hy ≈ C.gapOn hx' hxy' hy' := by
  subst h1; subst h2; exact equal_refl _

end RatPart

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

theorem bsum_add_scaled (c1 c2 : Nat → Bracket α) (S : Bracket α) : ∀ k,
    bsum (fun i => add (c1 i) (mul S (c2 i))) k ≈ add (bsum c1 k) (mul S (bsum c2 k))
  | 0 => by show ofRat (0 : α) ≈ add (ofRat (0 : α)) (mul S (ofRat (0 : α))); bracket_ring
  | k + 1 => by
    show add (bsum (fun i => add (c1 i) (mul S (c2 i))) k) (add (c1 k) (mul S (c2 k))) ≈
      add (add (bsum c1 k) (c1 k)) (mul S (add (bsum c2 k) (c2 k)))
    refine equal_trans (add_congr (bsum_add_scaled c1 c2 S k) (equal_refl _)) ?_
    bracket_ring

end Generic

section RatPart
variable {a b : Rat} (C : ByPartsCurves a b)

-- `ofRat_le_ofRat`: same statement as `Moves.Limits.GammaFractions.ofRat_le_ofRat`, kept there (one proof per fact, Dec 17, 2026).

end RatPart

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe

/-- The corner gaps on the k-th grid piece. -/
def gridCross {a b : α} (C : ByPartsCurves a b) {w : α} (hw : 0 ≤ w) (k : Nat) : Bracket α :=
  C.crossPair (C.gridIn w k) (C.gridIn w (k + 1)) (C.gridIn_inside hw k) (C.gridIn_inside hw (k + 1))

end Generic

section RatPart
variable {a b : Rat} (C : ByPartsCurves a b)

section Grid
variable {w : Rat} (hw : 0 ≤ w)

/-- The by-parts gap from the first grid point to the k-th stays within ± w times the stacked corner gaps. -/
theorem gap_within_stack : ∀ k,
    neg (mul (ofRat w) (bsum (C.gridCross hw) k)) ≤
        C.gapOn (C.gridIn_inside hw 0).1 (C.gridIn_from_start hw k) (C.gridIn_inside hw k).2 ∧
      C.gapOn (C.gridIn_inside hw 0).1 (C.gridIn_from_start hw k) (C.gridIn_inside hw k).2 ≤
        mul (ofRat w) (bsum (C.gridCross hw) k) := by
  intro k
  induction k with
  | zero =>
    have P := C.piece_gap (C.gridIn_inside hw 0).1 (C.gridIn_from_start hw 0) (C.gridIn_inside hw 0).2
    have z : mul (ofRat (C.gridIn w 0 - C.gridIn w 0))
        (C.crossPair _ _ ⟨(C.gridIn_inside hw 0).1, OrderedFieldFacts.le_trans (C.gridIn_from_start hw 0) (C.gridIn_inside hw 0).2⟩
          ⟨OrderedFieldFacts.le_trans (C.gridIn_inside hw 0).1 (C.gridIn_from_start hw 0), (C.gridIn_inside hw 0).2⟩) ≈ ofRat (0 : Rat) :=
      equal_trans (mul_congr ((equal_ofRat_iff _ _).2 fun n => by
        show (C.gridIn w 0 - C.gridIn w 0) ≤ 0 ∧ (0:Rat) ≤ C.gridIn w 0 - C.gridIn w 0
        constructor <;> constructive_linarith) (equal_refl _)) (zero_mul_equal _)
    have z2 : mul (ofRat w) (ofRat (0 : Rat)) ≈ ofRat (0 : Rat) := by bracket_ring
    constructor
    · exact le_trans (le_of_equal_le (neg_congr (equal_symm z2)) (neg_congr (equal_symm z)) (le_refl _)) P.1
    · exact le_trans P.2 (le_of_equal_le (equal_symm z) (equal_symm z2) (le_refl _))
  | succ k ih =>
    have J := C.gapOn_join (C.gridIn_inside hw 0).1 (C.gridIn_from_start hw k) (C.gridIn_le_succ hw k)
      (C.gridIn_inside hw (k + 1)).2
    have P := C.piece_gap (C.gridIn_inside hw k).1 (C.gridIn_le_succ hw k) (C.gridIn_inside hw (k + 1)).2
    have c0 : ofRat (0 : Rat) ≤ C.gridCross hw k := C.crossPair_nonneg _ _ _ _ (C.gridIn_le_succ hw k)
    have wide : mul (ofRat (C.gridIn w (k + 1) - C.gridIn w k)) (C.gridCross hw k) ≤ mul (ofRat w) (C.gridCross hw k) :=
      bracket_mul_le_mul_of_nonneg (zero_le_ofRat (by have := C.gridIn_le_succ hw k; constructive_linarith)) c0
        (Moves.Limits.GammaFractions.ofRat_le_ofRat (C.gridIn_step_le hw k)) (le_refl _)
    have st := chain_step J ih ⟨le_trans (neg_anti wide) P.1, le_trans P.2 wide⟩
    have E : add (mul (ofRat w) (bsum (C.gridCross hw) k)) (mul (ofRat w) (C.gridCross hw k)) ≈
        mul (ofRat w) (bsum (C.gridCross hw) (k + 1)) := by
      show add (mul (ofRat w) (bsum (C.gridCross hw) k)) (mul (ofRat w) (C.gridCross hw k)) ≈
        mul (ofRat w) (add (bsum (C.gridCross hw) k) (C.gridCross hw k))
      bracket_ring
    exact ⟨le_of_equal_le (neg_congr E) (equal_refl _) st.1, le_of_equal_le (equal_refl _) E st.2⟩

end Grid

/-- The by-parts gap on the whole of [a, b] is 0. -/
theorem gapOn_whole_equal_zero : C.gapOn OrderedFieldFacts.le_refl C.le OrderedFieldFacts.le_refl ≈ ofRat (0 : Rat) := by
  have ha : a ≤ a ∧ a ≤ b := ⟨OrderedFieldFacts.le_refl, C.le⟩
  have hb : a ≤ b ∧ b ≤ b := ⟨C.le, OrderedFieldFacts.le_refl⟩
  let K : Bracket Rat := add (mul (ofRat (2 : Rat)) (mul (mul (C.rising b hb) (C.drop_rising b hb)) (C.drop_falling a ha)))
    (mul C.scale (mul (ofRat (2 : Rat)) (mul (C.rate_rising b hb) (mul (C.rate_falling a ha) (C.falling a ha)))))
  have two : ofRat (0 : Rat) ≤ ofRat (2:Rat) := zero_le_ofRat (by decide)
  have hK : ofRat (0 : Rat) ≤ K := add_nonneg (zero_le_mul two (zero_le_mul (zero_le_mul (C.rising_nonneg _ _)
      (C.drop_rising_nonneg _ _)) (C.drop_falling_nonneg _ _)))
    (zero_le_mul C.scale_nonneg (zero_le_mul two (zero_le_mul (C.rate_rising_nonneg _ _)
      (zero_le_mul (C.rate_falling_nonneg _ _) (C.falling_nonneg _ _)))))
  apply equal_zero_of_within_shrinking _ K hK (c := b - a) (by have := C.le; constructive_linarith)
  intro N
  have hw : 0 ≤ (b - a) * overNext N :=
    yield_product_keeps_sign_above_zero .weak (by have := C.le; constructive_linarith) (OrderedFieldFacts.le_of_lt (overNext_pos N))
  have hend : C.gridIn ((b - a) * overNext N) (N + 1) = b := by
    have := overNext_pos N
    have e : ((N:Rat) + 1) * overNext N = 1 := by
      simp only [overNext]; have : (0:Rat) ≤ N := OrderedFieldFacts.natCast_nonneg
      exact OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
    have e2 : ((N:Rat) + 1) * ((b - a) * overNext N) = (b - a) * (((N:Rat) + 1) * overNext N) := by constructive_ring
    rw [e, OrderedFieldFacts.mul_one] at e2
    unfold gridIn gridAt; rw [OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one]
    rw [show a + ((N:Rat) + 1) * ((b - a) * overNext N) = b by constructive_linarith]
    exact OrderedFieldFacts.min_eq_left OrderedFieldFacts.le_refl
  have G := C.gap_within_stack hw (N + 1)
  have Eq := C.gapOn_congr (C.gridIn_zero _) hend (C.gridIn_inside hw 0).1 (C.gridIn_from_start hw (N + 1))
    (C.gridIn_inside hw (N + 1)).2 OrderedFieldFacts.le_refl C.le OrderedFieldFacts.le_refl
  let g := C.gridIn ((b - a) * overNext N)
  have gi := C.gridIn_inside hw
  have s1 := yield_successive_cross_product_sum_at_most_twice_end_product
    (fun k => mul (C.rising (g k) (gi k)) (C.drop_rising (g k) (gi k))) (fun k => C.drop_falling (g k) (gi k))
    (fun _ => zero_le_mul (C.rising_nonneg _ _) (C.drop_rising_nonneg _ _)) (fun _ => C.drop_falling_nonneg _ _)
    (fun k => bracket_mul_le_mul_of_nonneg (C.rising_nonneg _ _) (C.drop_rising_nonneg _ _)
      (C.rising_rises _ _ _ _ (C.gridIn_le_succ hw k)) (C.drop_rising_rises _ _ _ _ (C.gridIn_le_succ hw k)))
    (fun k => C.drop_falling_falls _ _ _ _ (C.gridIn_le_succ hw k)) (N + 1)
  have s2 := yield_successive_cross_product_sum_at_most_twice_end_product
    (fun k => C.rate_rising (g k) (gi k)) (fun k => mul (C.rate_falling (g k) (gi k)) (C.falling (g k) (gi k)))
    (fun _ => C.rate_rising_nonneg _ _) (fun _ => zero_le_mul (C.rate_falling_nonneg _ _) (C.falling_nonneg _ _))
    (fun k => C.rate_rising_rises _ _ _ _ (C.gridIn_le_succ hw k))
    (fun k => bracket_mul_le_mul_of_nonneg (C.rate_falling_nonneg _ _) (C.falling_nonneg _ _)
      (C.rate_falling_falls _ _ _ _ (C.gridIn_le_succ hw k)) (C.falling_falls _ _ _ _ (C.gridIn_le_succ hw k))) (N + 1)
  have hNb : g (N + 1) ≤ b := (gi (N + 1)).2
  have h0a : a ≤ g 0 := (gi 0).1
  have m1 : mul (ofRat (2 : Rat)) (mul (mul (C.rising (g (N + 1)) (gi (N + 1))) (C.drop_rising (g (N + 1)) (gi (N + 1))))
      (C.drop_falling (g 0) (gi 0))) ≤
      mul (ofRat (2 : Rat)) (mul (mul (C.rising b hb) (C.drop_rising b hb)) (C.drop_falling a ha)) :=
    mul_le_mul_left_of_nonneg two (bracket_mul_le_mul_of_nonneg (zero_le_mul (C.rising_nonneg _ _)
      (C.drop_rising_nonneg _ _)) (C.drop_falling_nonneg _ _) (bracket_mul_le_mul_of_nonneg (C.rising_nonneg _ _)
      (C.drop_rising_nonneg _ _) (C.rising_rises _ _ _ _ hNb) (C.drop_rising_rises _ _ _ _ hNb))
      (C.drop_falling_falls _ _ _ _ h0a))
  have m2 : mul (ofRat (2 : Rat)) (mul (C.rate_rising (g (N + 1)) (gi (N + 1)))
      (mul (C.rate_falling (g 0) (gi 0)) (C.falling (g 0) (gi 0)))) ≤
      mul (ofRat (2 : Rat)) (mul (C.rate_rising b hb) (mul (C.rate_falling a ha) (C.falling a ha))) :=
    mul_le_mul_left_of_nonneg two (bracket_mul_le_mul_of_nonneg (C.rate_rising_nonneg _ _)
      (zero_le_mul (C.rate_falling_nonneg _ _) (C.falling_nonneg _ _)) (C.rate_rising_rises _ _ _ _ hNb)
      (bracket_mul_le_mul_of_nonneg (C.rate_falling_nonneg _ _) (C.falling_nonneg _ _)
        (C.rate_falling_falls _ _ _ _ h0a) (C.falling_falls _ _ _ _ h0a)))
  have hs := bsum_add_scaled
    (fun i => sub (mul (mul (C.rising (g (i + 1)) (gi (i + 1))) (C.drop_rising (g (i + 1)) (gi (i + 1))))
      (C.drop_falling (g i) (gi i))) (mul (mul (C.rising (g i) (gi i)) (C.drop_rising (g i) (gi i)))
      (C.drop_falling (g (i + 1)) (gi (i + 1)))))
    (fun i => sub (mul (C.rate_rising (g (i + 1)) (gi (i + 1)))
      (mul (C.rate_falling (g i) (gi i)) (C.falling (g i) (gi i))))
      (mul (C.rate_rising (g i) (gi i)) (mul (C.rate_falling (g (i + 1)) (gi (i + 1))) (C.falling (g (i + 1)) (gi (i + 1))))))
    C.scale (N + 1)
  have T : bsum (C.gridCross hw) (N + 1) ≤ K :=
    le_of_equal_le (equal_symm hs) (equal_refl _)
      (add_le_add (le_trans s1 m1) (mul_le_mul_left_of_nonneg C.scale_nonneg (le_trans s2 m2)))
  have big := mul_le_mul_left_of_nonneg (zero_le_ofRat hw) T
  exact ⟨le_of_equal_le (equal_refl _) Eq (le_trans (neg_anti big) G.1),
    le_of_equal_le Eq (equal_refl _) (le_trans G.2 big)⟩

/-- **yield area by parts** (candidate move, query level).

Layman's: take a rising curve U and a falling curve V and draw the path (U, V) from a to b. The region under it can
be cut two ways. Cut across and you add up U times V's rate of fall; cut down and you add up U's rate of rise times
V. The two areas differ only by the two corner rectangles U(a)·V(a) and U(b)·V(b). Here U's rate is a scale times a
rising part times a falling part, and V's rate is a rising part times a falling part, so every height is one rising
curve times one falling curve.

Formal: for U ↑, V ↓ on [a, b] with U' = c·R₁·F₁ and −V' = R₂·F₂ (R₁, R₂ monotone, F₁, F₂ antitone, all ≥ 0,
given as two-sided difference bounds, the fields of `ByPartsCurves`),
∫_a^b U·(−V') = c·∫_a^b R₁F₁·V + U(a)V(a) − U(b)V(b). Integration by parts (Abel summation in the limit); Mathlib
`intervalIntegral.integral_mul_deriv_eq_deriv_mul`. The Γ step's t^s times e^(−t) is the named setting
`yield_area_by_parts_of_power_times_exp`.
    Was: yield power times exp area by parts (generalized in Brennan's move review, Dec 14, 2026: "Generalize it"). -/
theorem yield_area_by_parts :
    (C.acrossOn OrderedFieldFacts.le_refl C.le OrderedFieldFacts.le_refl).toBoxHeights.area ≈
      add (mul C.scale (C.downOn OrderedFieldFacts.le_refl C.le OrderedFieldFacts.le_refl).toBoxHeights.area)
        (sub (C.cornerAt a ⟨OrderedFieldFacts.le_refl, C.le⟩) (C.cornerAt b ⟨C.le, OrderedFieldFacts.le_refl⟩)) :=
  id_by_parts C.scale C.gapOn_whole_equal_zero

end RatPart

end ByPartsCurves

/-! ## The Γ step's setting: t^s times e^(−t) -/

/-- t^s and e^(−t) on [a, b], 0 < a, with their rates: t^s rises at s·t^s·(1/t), e^(−t) falls at 1·e^(−t). -/
def powerTimesExp (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : ByPartsCurves a b where
  le := hab
  scale := S
  scale_nonneg := hS
  rising t ht := powOfNumber t (pos_of_ge ha ht.1) S
  falling t _ := exp (-t)
  rate_rising t ht := powOfNumber t (pos_of_ge ha ht.1) S
  rate_falling t _ := ofRat t⁻¹
  drop_rising _ _ := ofRat (1 : Rat)
  drop_falling t _ := exp (-t)
  rising_nonneg _ _ := expOfNumber_nonneg _
  falling_nonneg _ ht := (exp_neg_between_zero_and_two_over _ (OrderedFieldFacts.le_of_lt (pos_of_ge ha ht.1))).1
  rate_rising_nonneg _ _ := expOfNumber_nonneg _
  rate_falling_nonneg _ ht := fun _ => yield_inverse_keeps_sign_above_zero .weak (OrderedFieldFacts.le_of_lt (pos_of_ge ha ht.1))
  drop_rising_nonneg _ _ := zero_le_ofRat (by decide)
  drop_falling_nonneg _ ht := (exp_neg_between_zero_and_two_over _ (OrderedFieldFacts.le_of_lt (pos_of_ge ha ht.1))).1
  rate_rising_rises _ _ _ _ hxy := pow_rises S hS _ _ hxy
  rate_falling_falls _ _ hx _ hxy := fun _ => inv_le_inv_of_le (pos_of_ge ha hx.1) hxy
  drop_rising_rises _ _ _ _ _ := le_refl _
  drop_falling_falls _ _ hx _ hxy := exp_neg_antitone (OrderedFieldFacts.le_of_lt (pos_of_ge ha hx.1)) hxy
  rise_between x y hx hy hxy :=
    ⟨le_of_equal_le (by bracket_ring) (equal_refl _) (pow_rise_ge S hS (pos_of_ge ha hx.1) (pos_of_ge ha hy.1) hxy),
     le_of_equal_le (equal_refl _) (by bracket_ring) (pow_rise_le S hS (pos_of_ge ha hx.1) (pos_of_ge ha hy.1) hxy)⟩
  drop_between x y hx hy hxy :=
    ⟨le_of_equal_le (by bracket_ring) (equal_refl _) (exp_drop_ge (OrderedFieldFacts.le_of_lt (pos_of_ge ha hx.1)) hxy),
     le_of_equal_le (equal_refl _) (by bracket_ring) (exp_drop_le (OrderedFieldFacts.le_of_lt (pos_of_ge ha hx.1)) hxy)⟩

/-- **Setting of yield area by parts: t^s times e^(−t).** The area under t^s·e^(−t) on [a, b] is s times the area
under t^(s−1)·e^(−t), plus a^s·e^(−a), minus b^s·e^(−b) (Γ(s + 1) = s·Γ(s) on a piece).
    Was: yield power times exp area by parts (now this setting of yield area by parts, Brennan's move review,
    Dec 14, 2026: "Generalize it"). -/
theorem yield_area_by_parts_of_power_times_exp (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    stepPiece S hS ha hab ≈
      add (mul S (gammaPiece S hS ha hab)) (sub (cornerTerm S ha) (cornerTerm S (lt_le_trans ha hab))) := by
  have M := (powerTimesExp S hS ha hab).yield_area_by_parts
  refine equal_trans (BoxHeights.area_equal_of_same_heights _ _ fun t ht => ?_) M
  show mul (powOfNumber t _ S) (exp (-t)) ≈ mul (mul (powOfNumber t _ S) (ofRat (1 : Rat))) (exp (-t))
  bracket_ring


/-! ## Sliced across: t^s·e^(−t) is Γ(s + 1)'s height -/

theorem zero_le_add_one {S : Bracket Rat} (hS : ofRat (0 : Rat) ≤ S) : ofRat (0 : Rat) ≤ add S (ofRat (1 : Rat)) :=
  le_trans hS (le_add_of_zero_le (zero_le_ofRat (by decide)))

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

theorem id_cancel (U V : Bracket α) {t : α} (e : t * t⁻¹ = 1) :
    mul (mul U (ofRat t)) (mul (ofRat t⁻¹) V) ≈ mul U V :=
  equal_of_points fun n => ⟨_, _, mul_holds (mul_holds (holds_lo U n) (ofRat_holds t n))
    (mul_holds (ofRat_holds t⁻¹ n) (holds_lo V n)), mul_holds (holds_lo U n) (holds_lo V n), by
      rw [show U.lo n * t * (t⁻¹ * V.lo n) = U.lo n * V.lo n * (t * t⁻¹) by constructive_ring, e,
        OrderedFieldFacts.mul_one]⟩

end Generic

/-- The area under t^s·e^(−t) is the area under Γ(s + 1)'s height t^(s+1)·e^(−t)/t. -/
theorem stepPiece_equal_gammaPiece_succ (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    stepPiece S hS ha hab ≈ gammaPiece (add S (ofRat (1 : Rat))) (zero_le_add_one hS) ha hab :=
  BoxHeights.area_equal_of_same_heights _ _ fun t ht => by
    have ht0 : 0 < t := pos_of_ge ha ht.1
    have P : powOfNumber t ht0 (add S (ofRat (1 : Rat))) ≈ mul (powOfNumber t ht0 S) (ofRat t) :=
      equal_trans (powOfNumber_add_equal_mul t ht0 S (ofRat (1 : Rat))) (mul_congr (equal_refl _) (powOfNumber_one_equal ht0))
    exact equal_symm (equal_trans (mul_congr P (equal_refl (fallingPart t)))
      (id_cancel _ _ (OrderedFieldFacts.mul_inv_cancel t (OrderedFieldFacts.ne_of_gt ht0))))

/-- **Γ(s + 1) = s·Γ(s) on [a, b]**, with the two corner terms. -/
theorem gammaPiece_succ_equal (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    gammaPiece (add S (ofRat (1 : Rat))) (zero_le_add_one hS) ha hab ≈
      add (mul S (gammaPiece S hS ha hab)) (sub (cornerTerm S ha) (cornerTerm S (lt_le_trans ha hab))) :=
  equal_trans (equal_symm (stepPiece_equal_gammaPiece_succ S hS ha hab)) (yield_area_by_parts_of_power_times_exp S hS ha hab)

/-! ## Out to both ends: the corners vanish -/

theorem cornerTerm_nonneg (S : Bracket Rat) {t : Rat} (ht : 0 < t) : ofRat (0 : Rat) ≤ cornerTerm S ht :=
  zero_le_mul (expOfNumber_nonneg _) (exp_neg_between_zero_and_two_over t (OrderedFieldFacts.le_of_lt ht)).1

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

/-- Proof: with X = (σσ)⁻¹ and Y = m⁻¹, the box's inverse is 8·X·Y·Y (it times the box is 1), so the left side is
    16·X·Y·Y, at most 32·X·Y because Y ≤ 1. -/
theorem near_corner_numeric {σ m : α} (hσ : 0 < σ) (hm : 1 ≤ m) :
    (m * (1/2) * σ * (m * (1/2) * σ) * (1/2))⁻¹ * 2 ≤ 32 * (σ * σ)⁻¹ * m⁻¹ := by
  have h01 := OrderedFieldFacts.zero_lt_one (α := α)
  have hss : 0 < σ * σ := OrderedFieldFacts.mul_pos hσ hσ
  have hm0 : 0 < m := by constructive_linarith
  have hX := OrderedFieldFacts.inv_pos_of_pos hss
  have hY := OrderedFieldFacts.inv_pos_of_pos hm0
  have eX := OrderedFieldFacts.mul_inv_cancel (σ * σ) (OrderedFieldFacts.ne_of_gt hss)
  have eY := OrderedFieldFacts.mul_inv_cancel m (OrderedFieldFacts.ne_of_gt hm0)
  have eD : m * (1/2) * σ * (m * (1/2) * σ) * (1/2) = (σ * σ) * (m * m) * (1/8) := by constructive_linarith
  have hD : 0 < m * (1/2) * σ * (m * (1/2) * σ) * (1/2) := by
    rw [eD]; exact OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hss (OrderedFieldFacts.mul_pos hm0 hm0))
      (by constructive_linarith)
  have eZ : (m * (1/2) * σ * (m * (1/2) * σ) * (1/2))⁻¹ = 8 * (σ * σ)⁻¹ * m⁻¹ * m⁻¹ := by
    apply OrderedFieldFacts.eq_of_mul_eq_one (a := m * (1/2) * σ * (m * (1/2) * σ) * (1/2))
      (OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt hD))
    rw [eD]
    have e : 8 * (σ * σ)⁻¹ * m⁻¹ * m⁻¹ * ((σ * σ) * (m * m) * (1/8)) =
        ((σ * σ) * (σ * σ)⁻¹) * (m * m⁻¹) * (m * m⁻¹) := by constructive_linarith
    rw [e, eX, eY, OrderedFieldFacts.mul_one, OrderedFieldFacts.mul_one]
  -- Y ≤ 1, so X·Y·Y ≤ X·Y
  have hY1 : m⁻¹ ≤ 1 := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hm (OrderedFieldFacts.le_of_lt hY)
    rw [OrderedFieldFacts.mul_comm m⁻¹ m, eY] at this; constructive_linarith
  have hXY : 0 ≤ (σ * σ)⁻¹ * m⁻¹ := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos hX hY)
  have k := OrderedFieldFacts.mul_le_mul_of_nonneg_left hY1 hXY
  rw [eZ]; constructive_linarith

end Generic

/-- The corner at the inner end 2^(−(j+1)) is at most 32/σ² · 1/(j+1). -/
theorem inner_corner_le (S : Bracket Rat) (hS : ofRat (0 : Rat) ≤ S) {σ : Rat} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) (j : Nat) :
    cornerTerm S (innerEnd_pos j) ≤ ofRat (nearConst σ * overNext j) := by
  have hU := pow_inv_two_pow_le S hS hσ0 hσ (j + 1) (by constructive_linarith) (innerEnd_pos j)
  have hV : exp (-innerEnd j) ≤ ofRat (2 : Rat) :=
    le_trans (exp_neg_between_zero_and_two_over _ (OrderedFieldFacts.le_of_lt (innerEnd_pos j))).2 (fun _ => by
      show 2 * (1 + innerEnd j)⁻¹ ≤ (2:Rat)
      have h0 := innerEnd_pos j
      have hp : (0:Rat) < 1 + innerEnd j := by constructive_linarith
      have hy := OrderedFieldFacts.inv_pos_of_pos hp
      have e := OrderedFieldFacts.inv_mul_cancel (1 + innerEnd j) (OrderedFieldFacts.ne_of_gt hp)
      have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hy) (OrderedFieldFacts.le_of_lt h0)
      constructive_linarith)
  refine le_trans (le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
    (bracket_mul_le_mul_of_nonneg (expOfNumber_nonneg _)
      (exp_neg_between_zero_and_two_over _ (OrderedFieldFacts.le_of_lt (innerEnd_pos j))).1 hU hV)) (fun _ => ?_)
  show _ ≤ _
  simp only [ofRat, nearConst, overNext]
  rw [expTerm_two]
  have hm : (1:Rat) ≤ ((j + 1 : Nat) : Rat) := by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := Rat) (show 1 ≤ j + 1 from Nat.succ_le_succ (Nat.zero_le j))
    rw [Lean.Grind.Semiring.natCast_one] at this; exact this
  have := near_corner_numeric hσ0 hm
  rw [OrderedFieldFacts.natCast_add, Lean.Grind.Semiring.natCast_one] at this ⊢
  exact this

/-- The corner at the outer end j + 1 is at most (K+1)!/(j+1) when s ≤ K. -/
theorem outer_corner_le (S : Bracket Rat) {K : Nat} (hK : S ≤ ofRat (K : Rat)) (j : Nat) :
    cornerTerm S (lt_le_trans (by decide +kernel) (one_le_outerEnd j)) ≤ ofRat ((fact (K + 1) : Rat) * overNext j) := by
  have hb : (0:Rat) < outerEnd j := OrderedFieldFacts.lt_of_lt_of_le OrderedFieldFacts.zero_lt_one (one_le_outerEnd j)
  have hU := pow_le_whole_of_one_le S hK hb (one_le_outerEnd j)
  have hV : exp (-outerEnd j) ≤ ofRat ((expTerm (outerEnd j) (K + 1))⁻¹) :=
    le_of_equal_le (expOfNumber_ofRat_equal _) (equal_refl _) (expOfNumber_le_inv_expTerm hb (le_refl _) (K + 1))
  refine le_trans (le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
    (bracket_mul_le_mul_of_nonneg (expOfNumber_nonneg _)
      (exp_neg_between_zero_and_two_over _ (OrderedFieldFacts.le_of_lt hb)).1 hU hV)) (fun _ => ?_)
  show _ ≤ _
  simp only [ofRat]
  have hF : (0:Rat) < (fact (K + 1) : Rat) := OrderedFieldFacts.natCast_pos.mpr (fact_pos (K + 1))
  have hE : expTerm (outerEnd j) (K + 1) = outerEnd j ^ K * outerEnd j * (fact (K + 1) : Rat)⁻¹ := by
    have := expTerm_mul_fact (outerEnd j) (K + 1)
    rw [OrderedFieldFacts.pow_succ] at this
    have hFi := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hF)
    rw [← this, OrderedFieldFacts.mul_assoc, hFi, OrderedFieldFacts.mul_one]
  have hP := pow_pos_of_pos hb K
  have e : overNext j = (outerEnd j)⁻¹ := rfl
  rw [hE, e]
  have : outerEnd j ^ K * (outerEnd j ^ K * outerEnd j * (fact (K + 1) : Rat)⁻¹)⁻¹ =
      (fact (K + 1) : Rat) * (outerEnd j)⁻¹ := by
    have hPi := OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt hP)
    rw [OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.inv_inv]
    rw [show ∀ u v w z : Rat, u * (v * (w * z)) = (u * z) * (v * w) from fun _ _ _ _ => by constructive_ring, hPi,
      OrderedFieldFacts.one_mul]
  rw [this]; exact OrderedFieldFacts.le_refl


-- `id_mul_add`: same statement as `Moves.Limits.Bracket.mul_add`, kept there (one proof per fact, Dec 17, 2026).

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

theorem id_solve {A P Ea Eb : Bracket α} (h : A ≈ add P (sub Ea Eb)) : P ≈ add A (sub Eb Ea) := by
  refine equal_trans ?_ (add_congr (equal_symm h) (equal_refl _))
  bracket_ring

theorem sub_le_sub_bounds {A B : Bracket α} {a b : α} (hA : A ≤ ofRat a) (hB : ofRat b ≤ B) :
    sub A B ≤ sub (ofRat a) (ofRat b) := add_le_add hA (neg_anti hB)

theorem tail_collect (M : Bracket α) {h a q : α} (hq : h + a ≤ q) :
    add (add M (ofRat h)) (sub (ofRat a) (ofRat (0 : α))) ≤ add M (ofRat q) := fun n => by
  have := M.lo_le_hi n; show M.lo n + h + (a + -0) ≤ M.hi n + q; constructive_linarith

theorem tail_collect' (M : Bracket α) {h a q : α} (hq : a + h ≤ q) :
    add (add M (sub (ofRat a) (ofRat (0 : α)))) (ofRat h) ≤ add M (ofRat q) := fun n => by
  have := M.lo_le_hi n; show M.lo n + (a + -0) + h ≤ M.hi n + q; constructive_linarith

end Generic

/-- **Γ(s + 1) = s·Γ(s)** for every number s > 0.

Layman's: Γ one step up is s times Γ, because the two areas are the same region cut two ways
and the corners vanish at both ends.

Formal: for s ≥ σ > 0, Γ(s + 1) = s·Γ(s), with both sides the areas out to infinity of
page 9.2.5.4.33. Mathlib `Real.Gamma_add_one`. -/
theorem gamma_of_number_add_one_equal_mul (S : Bracket Rat) {σ : Rat} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) :
    gammaOfNumber (add S (ofRat (1 : Rat))) hσ0 (le_trans hσ (le_add_of_zero_le (zero_le_ofRat (by decide)))) ≈
      mul S (gammaOfNumber S hσ0 hσ) := by
  have hS := zero_le_of_above hσ0 hσ
  have hT : 0 ≤ nearConst σ + farConst (wholeAbove (S.hi 0)) := by
    have := nearConst_nonneg hσ0; have := farConst_nonneg (wholeAbove (S.hi 0)); constructive_linarith
  have hsh : (0:Rat) ≤ S.hi 0 := hS 0
  have hF : (0:Rat) ≤ (fact (wholeAbove (S.hi 0) + 1) : Rat) := OrderedFieldFacts.natCast_nonneg
  have hC : 0 ≤ S.hi 0 * (nearConst σ + farConst (wholeAbove (S.hi 0))) + nearConst σ + (fact (wholeAbove (S.hi 0) + 1) : Rat) := by
    have := OrderedFieldFacts.mul_nonneg hsh hT; have := nearConst_nonneg hσ0; constructive_linarith
  unfold gammaOfNumber
  refine toInfinity_equal_of_close _ _
    (fun j => (S.hi 0 * (nearConst σ + farConst (wholeAbove (S.hi 0))) + nearConst σ + (fact (wholeAbove (S.hi 0) + 1) : Rat)) *
      overNext j) (overNext_small _ hC) (fun j => ?_)
  show gammaStep (add S (ofRat (1 : Rat))) (zero_le_add_one hS) j ≤ _ ∧ _ ≤ add (gammaStep (add S (ofRat (1 : Rat))) (zero_le_add_one hS) j) _
  have hj := overNext_pos j
  have BP := gammaPiece_succ_equal S hS (innerEnd_pos j) (innerEnd_le_outerEnd j)
  have W := Moves.Limits.ToInfinity.yield_area_to_end_within_tail_bound_of_area_to_infinity
    (gammaOutward S hS hσ0 hσ (le_wholeAbove S)) j
  have hτ : 0 ≤ (nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j :=
    yield_product_keeps_sign_above_zero .weak hT (OrderedFieldFacts.le_of_lt hj)
  have mS : mul S (ofRat ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j)) ≤
      ofRat (S.hi 0 * ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j)) :=
    le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
      (bracket_mul_le_mul_of_nonneg hS (zero_le_ofRat hτ) (RisingFalling.le_ofRat_hi S 0) (le_refl _))
  have hEa := inner_corner_le S hS hσ0 hσ j
  have hEb := outer_corner_le S (le_wholeAbove S) j
  have hEa0 := cornerTerm_nonneg S (innerEnd_pos j)
  have hEb0 := cornerTerm_nonneg S (lt_le_trans (innerEnd_pos j) (innerEnd_le_outerEnd j))
  have W1 : gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j) ≤
      add (gammaOfNumber S hσ0 hσ) (ofRat ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j)) := W.1
  have W2 : gammaOfNumber S hσ0 hσ ≤
      add (gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j)) (ofRat ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j)) := W.2
  have BP' : (gammaStep (add S (ofRat (1 : Rat))) (zero_le_add_one hS) j) ≈ add (mul S (gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j))) (sub (cornerTerm S (innerEnd_pos j)) (cornerTerm S (lt_le_trans (innerEnd_pos j) (innerEnd_le_outerEnd j)))) := BP
  have s2 : mul S (add (gammaOfNumber S hσ0 hσ) (ofRat ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j))) ≤ add (mul S (gammaOfNumber S hσ0 hσ)) (ofRat (S.hi 0 * ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j))) :=
    le_of_equal_le (equal_symm (Moves.Limits.Bracket.mul_add S (gammaOfNumber S hσ0 hσ) (ofRat ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j)))) (equal_refl _) (add_le_add (le_refl _) mS)
  have up : (gammaStep (add S (ofRat (1 : Rat))) (zero_le_add_one hS) j) ≤ add (add (mul S (gammaOfNumber S hσ0 hσ)) (ofRat (S.hi 0 * ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j)))) (sub (cornerTerm S (innerEnd_pos j)) (cornerTerm S (lt_le_trans (innerEnd_pos j) (innerEnd_le_outerEnd j)))) :=
    le_of_equal_le (equal_symm BP') (equal_refl _)
      (add_le_add (le_trans (mul_le_mul_left_of_nonneg hS W1) s2) (le_refl _))
  have s4 : mul S (add (gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j)) (ofRat ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j))) ≤ add (mul S (gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j))) (ofRat (S.hi 0 * ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j))) :=
    le_of_equal_le (equal_symm (Moves.Limits.Bracket.mul_add S (gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j)) (ofRat ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j)))) (equal_refl _) (add_le_add (le_refl _) mS)
  have dn : mul S (gammaOfNumber S hσ0 hσ) ≤ add (add (gammaStep (add S (ofRat (1 : Rat))) (zero_le_add_one hS) j) (sub (cornerTerm S (lt_le_trans (innerEnd_pos j) (innerEnd_le_outerEnd j))) (cornerTerm S (innerEnd_pos j)))) (ofRat (S.hi 0 * ((nearConst σ + farConst (wholeAbove (S.hi 0))) * overNext j))) :=
    le_trans (le_trans (mul_le_mul_left_of_nonneg hS W2) s4)
      (add_le_add (le_of_equal_le (equal_refl _) (id_solve BP') (le_refl _)) (le_refl _))
  have hF0 := OrderedFieldFacts.mul_nonneg hF (OrderedFieldFacts.le_of_lt hj)
  have hN0 := OrderedFieldFacts.mul_nonneg (nearConst_nonneg hσ0) (OrderedFieldFacts.le_of_lt hj)
  constructor
  · refine le_trans up (le_trans (add_le_add (le_refl _) (sub_le_sub_bounds hEa hEb0)) (tail_collect _ ?_))
    constructive_linarith
  · refine le_trans dn (le_trans (add_le_add (add_le_add (le_refl _) (sub_le_sub_bounds hEb hEa0)) (le_refl _))
      (tail_collect' _ ?_))
    constructive_linarith

end Moves.Limits.GammaStepOfNumber
