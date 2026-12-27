import FusedAlgebra.Foundations.Lean_9_2_5_4_36__AreaBySubstitution
import FusedAlgebra.Foundations.Lean_9_2_5_4_34__GammaStepOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__NotNegative

/-!
# Half the square: the bell's area grows like half a square (page 9.2.5.4.37)

Step 3 of Γ(1/2)² = π. A(x) is the area under the bell
e^(−t²) from 0 to x. The square of side A(R) splits along its diagonal into two equal halves, and the lower half is
the staircase of thin strips A(x)·(rise of A at x): so the area under A(x)·e^(−x²) from 0 to R is A(R)²/2
(`area_under_bell_area_times_bell_equal_half_square`). The same strips, read along the ray y = x·s, give each row:
the area under x·e^(−x²(1 + s²)) for s from 0 to 1 is e^(−x²)·A(x) (`row_area_equal_bell_times_bell_area`).

Both come from one move (`yield_area_equal_by_antiderivative_of_rising_falling`): when a rule Φ rises on every
piece [x, y] by at least (y − x)·rising(x)·falling(y) and at most (y − x)·rising(y)·falling(x), the area under
rising times falling is Φ(b) − Φ(a). Every box sum is then pinned between telescoping sums of Φ.

Known math: the fundamental theorem of calculus for Darboux integrals of monotone products; ∫₀^R A A' = A(R)²/2;
the substitution y = x·s. Mathlib: `intervalIntegral.integral_eq_sub_of_hasDerivAt`. Ours: on brackets of
fractions in core Lean, no `sorry`.
-/

namespace Moves.Limits.HalfSquare

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.ToInfinity
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.BoxAreas Moves.Limits.GammaTForm
open Moves.Limits.GammaFractions Moves.Limits.GammaOfNumber Moves.Limits.GammaStepOfNumber Moves.Limits.AreaBySubstitution CircleOp.E Moves

-- To move to OrderedFieldFacts
-- Two order facts of core's `max` and `min` on a decidable linear order (`maxOfLe` and `minOfLe`, which `Rat`'s `max`
-- and `min` are), proved without choice by splitting on the decidable comparison. Mathlib: `max_eq_right`, `lt_min`.
-- One proof per fact (Dec 18, 2026): the other six this page once proved are kept where they were parked first:
-- `le_max_left`: same statement as `OrderedFieldFacts.le_max_left` (page 9.2.5.4.25), kept there.
-- `le_max_right`: same statement as `OrderedFieldFacts.le_max_right` (page 9.2.5.4.25), kept there.
-- `max_le`: same statement as `OrderedFieldFacts.max_le` (page 9.2.5.4.25), kept there.
-- `max_eq_left`: same statement as `OrderedFieldFacts.max_eq_left` (page 9.2.5.4.26), kept there.
-- `min_le_left`: same statement as `OrderedFieldFacts.min_le_left` (page 9.2.5.4.34), kept there.
-- `min_le_right`: same statement as `OrderedFieldFacts.min_le_right` (page 9.2.5.4.34), kept there.

section MaxFacts
variable {α : Type} [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [DecidableLE α]
attribute [local instance] maxOfLe

theorem max_eq_right {a b : α} (h : a ≤ b) : max a b = b := by
  show (if a ≤ b then b else a) = b
  split
  · rfl
  · rename_i h'; exact absurd h h'

attribute [local instance] minOfLe

theorem lt_min {a b c : α} (hb : a < b) (hc : a < c) : a < min b c := by
  show a < (if b ≤ c then b else c)
  split
  · exact hb
  · exact hc

end MaxFacts

/-! ## Bracket helpers -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem add_sub_sub (A B C : Bracket α) : add (sub B A) (sub C B) ≈ sub C A :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨(B.lo n - A.lo n) + (C.lo n - B.lo n),
      add_holds (sub_holds (holds_lo B n) (holds_lo A n)) (sub_holds (holds_lo C n) (holds_lo B n)), by
      rw [show (B.lo n - A.lo n) + (C.lo n - B.lo n) = C.lo n - A.lo n by constructive_linarith]
      exact sub_holds (holds_lo C n) (holds_lo A n)⟩

theorem scale_mul_right (c : α) (X Y : Bracket α) : scale c (mul X Y) ≈ mul X (scale c Y) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨c * (X.lo n * Y.lo n), scale_holds c (mul_holds (holds_lo X n) (holds_lo Y n)), by
      rw [show c * (X.lo n * Y.lo n) = X.lo n * (c * Y.lo n) by constructive_linarith]
      exact mul_holds (holds_lo X n) (scale_holds c (holds_lo Y n))⟩

theorem scale_sub (c : α) (X Y : Bracket α) : scale c (sub X Y) ≈ sub (scale c X) (scale c Y) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨c * (X.lo n - Y.lo n), scale_holds c (sub_holds (holds_lo X n) (holds_lo Y n)), by
      rw [show c * (X.lo n - Y.lo n) = c * X.lo n - c * Y.lo n by constructive_linarith]
      exact sub_holds (scale_holds c (holds_lo X n)) (scale_holds c (holds_lo Y n))⟩

theorem mul_sub_right (X Y Z : Bracket α) : mul X (sub Y Z) ≈ sub (mul X Y) (mul X Z) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨X.lo n * (Y.lo n - Z.lo n), mul_holds (holds_lo X n) (sub_holds (holds_lo Y n) (holds_lo Z n)), by
      rw [show X.lo n * (Y.lo n - Z.lo n) = X.lo n * Y.lo n - X.lo n * Z.lo n by constructive_linarith]
      exact sub_holds (mul_holds (holds_lo X n) (holds_lo Y n)) (mul_holds (holds_lo X n) (holds_lo Z n))⟩

theorem half_add_self (X : Bracket α) : scale (1 / 2) (add X X) ≈ X :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨1 / 2 * (X.lo n + X.lo n), scale_holds _ (add_holds (holds_lo X n) (holds_lo X n)), by
      rw [show 1 / 2 * (X.lo n + X.lo n) = X.lo n by constructive_linarith]; exact holds_lo X n⟩

theorem sub_zero_right (X : Bracket α) {Z : Bracket α} (hZ : Z ≈ ofRat (0 : α)) : sub X Z ≈ X := by
  refine equal_trans (add_congr (equal_refl X) (neg_congr hZ)) ?_
  exact yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨X.lo n + -0, add_holds (holds_lo X n) (neg_holds (ofRat_holds 0 n)), by
      rw [show X.lo n + -0 = X.lo n by constructive_linarith]; exact holds_lo X n⟩

/-! ## Telescoping sums of rises -/

/-- Box sums under every rise add up under the whole rise: termwise bounds add up (`NonnegPart.rsum_le`, the dial-0
    reading of yield aggregate bound by stepwise bound) on the constructive reals, with the rises folded by
    `rsum_telescope`. -/
theorem telescope_le (F : Nat → Bracket α) (g : Nat → α) (N : Nat)
    (h : ∀ k, k < N → ofRat (g k) ≤ sub (F (k + 1)) (F k)) : ofRat (rsum g N) ≤ sub (F N) (F 0) := by
  refine (NonnegPart.le_iff_nonneg _ _).2 ?_
  have b := NonnegPart.ofConstructiveReals.rsum_le (fun k => BracketConstructiveReals.BracketConstructiveReal.ofQ (g k))
    (fun k => BracketConstructiveReals.BracketConstructiveReal.mk (F (k + 1)) - BracketConstructiveReals.BracketConstructiveReal.mk (F k)) N
    (fun k hk => (NonnegPart.le_iff_nonneg _ _).1 (h k hk))
  rw [rsum_telescope (fun k => BracketConstructiveReals.BracketConstructiveReal.mk (F k)), NonnegPart.ofQ_rsum] at b
  exact b

/-- Box sums over every rise add up over the whole rise: the same reading, the other way round. -/
theorem le_telescope (F : Nat → Bracket α) (g : Nat → α) (N : Nat)
    (h : ∀ k, k < N → sub (F (k + 1)) (F k) ≤ ofRat (g k)) : sub (F N) (F 0) ≤ ofRat (rsum g N) := by
  refine (NonnegPart.le_iff_nonneg _ _).2 ?_
  have b := NonnegPart.ofConstructiveReals.rsum_le
    (fun k => BracketConstructiveReals.BracketConstructiveReal.mk (F (k + 1)) - BracketConstructiveReals.BracketConstructiveReal.mk (F k))
    (fun k => BracketConstructiveReals.BracketConstructiveReal.ofQ (g k)) N
    (fun k hk => (NonnegPart.le_iff_nonneg _ _).1 (h k hk))
  rw [rsum_telescope (fun k => BracketConstructiveReals.BracketConstructiveReal.mk (F k)), NonnegPart.ofQ_rsum] at b
  exact b

end Generic

/-! ## The move -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- Heights read at any fraction (0 off [a, b]). -/
def atPt {a b : α} (Φ : Heights a b) (x : α) : Bracket α := if h : a ≤ x ∧ x ≤ b then Φ x h else ofRat (0 : α)

theorem atPt_of {a b : α} {Φ : Heights a b} {x : α} (h : a ≤ x ∧ x ≤ b) : atPt Φ x = Φ x h := by
  unfold atPt; rw [dite_eq_left h]

end Generic
section GenericNumber1
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false


variable {a b : α}

theorem floor_le_mul (R : RisingFalling a b) (m : Nat) {x y : α} (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) :
    ofRat (R.floor m x y) ≤ mul (R.rising x hx) (R.falling y hy) := by
  unfold RisingFalling.floor; rw [loAt_of hx, loAt_of hy]
  exact le_trans (mul_ofRat _ _).2 (bracket_mul_le_mul_of_nonneg (fun _ => OrderedFieldFacts.le_max_right _ _)
    (fun _ => OrderedFieldFacts.le_max_right _ _) (RisingFalling.ofRat_max_lo_le _ (R.rising_nonneg x hx) m)
    (RisingFalling.ofRat_max_lo_le _ (R.falling_nonneg y hy) m))

theorem mul_le_ceiling (R : RisingFalling a b) (m : Nat) {x y : α} (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) :
    mul (R.rising y hy) (R.falling x hx) ≤ ofRat (R.ceiling m x y) := by
  unfold RisingFalling.ceiling; rw [hiAt_of hx, hiAt_of hy]
  exact le_trans (bracket_mul_le_mul_of_nonneg (R.rising_nonneg y hy) (R.falling_nonneg x hx)
    (RisingFalling.le_ofRat_hi _ m) (RisingFalling.le_ofRat_hi _ m)) (mul_ofRat _ _).1

/-- **The rising-falling setting of yield area equal by antiderivative** (the move is on page 9.2.5.4.16; merged
    Dec 14, 2026: same action, different parameters, each setting keeping a single job). Was: the move yield area of rising falling equal by antiderivative.

    Layman's: if a rule Φ climbs across every short piece by at least the piece's width times the lowest height the
    curve could have there (rising part at the left end, falling part at the right end), and by at most the width
    times the highest (rising part at the right end, falling part at the left), then the area under the curve is
    simply how far Φ climbs from a to b.

    Formal: for R : RisingFalling a b and Φ : Heights a b with, for a ≤ x ≤ y ≤ b,
    (y − x)·F(x)·G(y) ≤ Φ(y) − Φ(x) ≤ (y − x)·F(y)·G(x), the area of R is Φ(b) − Φ(a). Every grid's floor sum
    telescopes under Φ(b) − Φ(a) and every ceiling sum over it.

    Standard terms: fundamental theorem of calculus, antiderivative, Darboux integral (analysis; Mathlib
    `intervalIntegral.integral_eq_sub_of_hasDerivAt`); definite integral from an antiderivative (engineering,
    physics); prefix sums (computer science). The same action as `yield_area_equal_by_antiderivative` (page
    9.2.5.4.16, number curves) on a different object. -/
theorem yield_area_equal_by_antiderivative_of_rising_falling (R : RisingFalling a b) (Φ : Heights a b)
    (hlo : ∀ x y (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b), x ≤ y →
      scale (y - x) (mul (R.rising x hx) (R.falling y hy)) ≤ sub (Φ y hy) (Φ x hx))
    (hhi : ∀ x y (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b), x ≤ y →
      sub (Φ y hy) (Φ x hx) ≤ scale (y - x) (mul (R.rising y hy) (R.falling x hx))) :
    R.toBoxHeights.area ≈ sub (Φ b ⟨R.le, OrderedFieldFacts.le_refl⟩) (Φ a ⟨OrderedFieldFacts.le_refl, R.le⟩) := by
  have hab := R.le
  apply R.toBoxHeights.yield_equal_area_of_box_heights_by_squeeze
  intro n m
  have hin : ∀ k, k ≤ boxCount n → a ≤ boxPoint a b n k ∧ boxPoint a b n k ≤ b := fun k hk => boxPoint_in hab n hk
  have hw : ∀ k, boxPoint a b n (k + 1) - boxPoint a b n k = boxWidth a b n := fun k => by
    rw [boxPoint_succ]; constructive_linarith
  have hw0 : 0 ≤ boxWidth a b n := by
    have := hw 0; have := boxPoint_mono hab n (show 0 ≤ 1 by constructive_linarith); constructive_linarith
  have ends : sub (atPt Φ (boxPoint a b n (boxCount n))) (atPt Φ (boxPoint a b n 0)) =
      sub (Φ b ⟨R.le, OrderedFieldFacts.le_refl⟩) (Φ a ⟨OrderedFieldFacts.le_refl, R.le⟩) := by
    rw [boxPoint_count, boxPoint_zero, atPt_of ⟨R.le, OrderedFieldFacts.le_refl⟩, atPt_of ⟨OrderedFieldFacts.le_refl, R.le⟩]
  constructor
  · show ofRat (gridSum a b (R.floor m) n) ≤ _
    rw [← ends]; unfold gridSum
    apply telescope_le (fun k => atPt Φ (boxPoint a b n k))
    intro k hk
    have h1 := hin k (by constructive_linarith)
    have h2 := hin (k + 1) (by constructive_linarith)
    show ofRat _ ≤ sub (atPt Φ _) (atPt Φ _)
    rw [atPt_of h1, atPt_of h2]
    have l := hlo _ _ h1 h2 (by have := hw k; constructive_linarith)
    rw [hw k] at l
    refine le_trans ?_ l
    rw [OrderedFieldFacts.mul_comm]
    exact ofRat_le_scale hw0 (floor_le_mul R m h1 h2)
  · show _ ≤ ofRat (gridSum a b (R.ceiling m) n)
    rw [← ends]; unfold gridSum
    apply le_telescope (fun k => atPt Φ (boxPoint a b n k))
    intro k hk
    have h1 := hin k (by constructive_linarith)
    have h2 := hin (k + 1) (by constructive_linarith)
    show sub (atPt Φ _) (atPt Φ _) ≤ ofRat _
    rw [atPt_of h1, atPt_of h2]
    have u := hhi _ _ h1 h2 (by have := hw k; constructive_linarith)
    rw [hw k] at u
    refine le_trans u ?_
    rw [OrderedFieldFacts.mul_comm]
    exact scale_le_ofRat hw0 (mul_le_ceiling R m h1 h2)

/-! ## The bell e^(−t²) and its area A(x) from 0 to x -/

end GenericNumber1
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem sq_le_sq_of {u v : α} (hu : 0 ≤ u) (h : u ≤ v) : u * u ≤ v * v := mul_le_mul_of_nonneg hu h hu h

end Generic

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

theorem bell_nonneg (t : α) : ofRat (0 : α) ≤ exp (-(t * t)) := (exp_neg_between_zero_and_two_over _ (OrderedFieldFacts.mul_self_nonneg t)).1

theorem bell_falls {u v : α} (hu : 0 ≤ u) (h : u ≤ v) : exp (-(v * v)) ≤ exp (-(u * u)) :=
  exp_neg_antitone (OrderedFieldFacts.mul_self_nonneg u) (sq_le_sq_of hu h)

end Generic
section GenericNumber2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false


/-- **The bell on [A, X]**, A ≥ 0: height 1 times the falling e^(−t²). -/
def bellOn (A X : α) (hA : 0 ≤ A) (hAX : A ≤ X) : RisingFalling A X where
  le := hAX
  rising _ _ := ofRat (1 : α)
  falling t _ := exp (-(t * t))
  rising_nonneg _ _ := fun _ => by show (0 : α) ≤ 1; constructive_linarith
  falling_nonneg t _ := bell_nonneg t
  rises _ _ _ _ _ := le_refl _
  falls _ _ hx _ hxy := bell_falls (OrderedFieldFacts.le_trans hA hx.1) hxy

/-- **A(X)**: the area under the bell from 0 to X. -/
def bellArea (X : α) (hX : 0 ≤ X) : Bracket α := (bellOn 0 X OrderedFieldFacts.le_refl hX).toBoxHeights.area

theorem bellArea_congr {u v : α} (h : u = v) (hu : 0 ≤ u) (hv : 0 ≤ v) : bellArea u hu ≈ bellArea v hv := by
  subst h; exact equal_refl _

/-- One box (from the corner boxes of a rising-falling curve): the bell's area on [u, v] is between (v − u)·e^(−v²) and (v − u)·e^(−u²). -/
theorem bellOn_area_between {u v : α} (hu : 0 ≤ u) (huv : u ≤ v) :
    scale (v - u) (exp (-(v * v))) ≤ (bellOn u v hu huv).toBoxHeights.area ∧
    (bellOn u v hu huv).toBoxHeights.area ≤ scale (v - u) (exp (-(u * u))) := by
  obtain ⟨l, r⟩ := rising_falling_area_between_corner_boxes (bellOn u v hu huv)
  have e : ∀ X : Bracket α, mul (mul (ofRat (1 : α)) X) (ofRat (v - u)) ≈ scale (v - u) X := fun X =>
    yield_equal_by_shared_point_at_every_step _ _ fun n =>
      ⟨1 * X.lo n * (v - u), mul_holds (mul_holds (ofRat_holds 1 n) (holds_lo X n)) (ofRat_holds _ n), by
        rw [show 1 * X.lo n * (v - u) = (v - u) * X.lo n by constructive_linarith]; exact scale_holds _ (holds_lo X n)⟩
  exact ⟨le_trans (e _).2 l, le_trans r (e _).1⟩

end GenericNumber2
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem scale_zero_equal (X : Bracket α) : scale 0 X ≈ ofRat (0 : α) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨0 * X.lo n, scale_holds 0 (holds_lo X n), by rw [show (0 : α) * X.lo n = 0 by constructive_linarith]; exact ofRat_holds 0 n⟩

end Generic
section GenericNumber3
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false


theorem bellArea_zero : bellArea 0 OrderedFieldFacts.le_refl ≈ ofRat (0 : α) := by
  obtain ⟨l, r⟩ := bellOn_area_between (u := (0 : α)) (v := 0) OrderedFieldFacts.le_refl OrderedFieldFacts.le_refl
  rw [show (0 : α) - 0 = 0 by constructive_linarith] at l r
  exact ⟨le_trans r (scale_zero_equal _).1, le_trans (scale_zero_equal _).2 l⟩

/-- **The rise of A**: A(v) − A(u) is between (v − u)·e^(−v²) and (v − u)·e^(−u²). -/
theorem bellArea_rise {u v : α} (hu : 0 ≤ u) (huv : u ≤ v) :
    scale (v - u) (exp (-(v * v))) ≤ sub (bellArea v (OrderedFieldFacts.le_trans hu huv)) (bellArea u hu) ∧
    sub (bellArea v (OrderedFieldFacts.le_trans hu huv)) (bellArea u hu) ≤ scale (v - u) (exp (-(u * u))) := by
  have sp := yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights
    (bellOn 0 v OrderedFieldFacts.le_refl (OrderedFieldFacts.le_trans hu huv)).toBoxHeights (bellOn 0 u OrderedFieldFacts.le_refl hu).toBoxHeights
    (bellOn u v hu huv).toBoxHeights (fun _ _ _ => equal_refl _) (fun _ _ _ => equal_refl _)
  have e := right_equal_sub_of_add_equal (equal_symm sp) (equal_refl _)
  obtain ⟨l, r⟩ := bellOn_area_between hu huv
  exact ⟨le_trans l e.1, le_trans e.2 r⟩

theorem bellArea_nonneg {x : α} (hx : 0 ≤ x) : ofRat (0 : α) ≤ bellArea x hx := by
  have r := (bellArea_rise (u := 0) OrderedFieldFacts.le_refl hx).1
  have z := zero_le_scale (show 0 ≤ x - 0 by constructive_linarith) (bell_nonneg x)
  exact le_trans (le_trans z r) (sub_zero_right _ bellArea_zero).1

theorem bellArea_mono {u v : α} (hu : 0 ≤ u) (huv : u ≤ v) : bellArea u hu ≤ bellArea v (OrderedFieldFacts.le_trans hu huv) :=
  le_of_zero_le_sub (le_trans (zero_le_scale (by constructive_linarith) (bell_nonneg v)) (bellArea_rise hu huv).1)

/-! ## Half the square -/

end GenericNumber3
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem mul_scale_left (c : α) (X Y : Bracket α) : mul (scale c X) Y ≈ scale c (mul Y X) :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨c * X.lo n * Y.lo n, mul_holds (scale_holds c (holds_lo X n)) (holds_lo Y n), by
      rw [show c * X.lo n * Y.lo n = c * (Y.lo n * X.lo n) by constructive_linarith]
      exact scale_holds c (mul_holds (holds_lo Y n) (holds_lo X n))⟩

end Generic
section GenericNumber4
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false


/-- **A times the bell, from 0 to R**: rising A(x), falling e^(−x²). -/
def bellAreaSide (R : α) (hR : 0 ≤ R) : RisingFalling 0 R where
  le := hR
  rising t ht := bellArea t ht.1
  falling t _ := exp (-(t * t))
  rising_nonneg _ ht := bellArea_nonneg ht.1
  falling_nonneg t _ := bell_nonneg t
  rises _ _ hx _ hxy := bellArea_mono hx.1 hxy
  falls _ _ hx _ hxy := bell_falls hx.1 hxy

/-- **Area under A(x)·e^(−x²) from 0 to R equals A(R)²/2**: the lower half of the square of side A(R), cut along
    its diagonal. -/
theorem area_under_bell_area_times_bell_equal_half_square (R : α) (hR : 0 ≤ R) :
    (bellAreaSide R hR).toBoxHeights.area ≈ scale (1 / 2) (mul (bellArea R hR) (bellArea R hR)) := by
  have hh : (0 : α) ≤ 1 / 2 := by constructive_linarith
  refine equal_trans (yield_area_equal_by_antiderivative_of_rising_falling (bellAreaSide R hR)
    (fun t ht => scale (1 / 2) (mul (bellArea t ht.1) (bellArea t ht.1))) ?_ ?_) ?_
  · intro x y hx hy hxy
    show scale (y - x) (mul (bellArea x hx.1) (exp (-(y * y)))) ≤
      sub (scale (1 / 2) (mul (bellArea y hy.1) (bellArea y hy.1))) (scale (1 / 2) (mul (bellArea x hx.1) (bellArea x hx.1)))
    have rise := bellArea_rise hx.1 hxy
    have mono := bellArea_mono hx.1 hxy
    have Ax0 := bellArea_nonneg hx.1
    have half : bellArea x hx.1 ≤ scale (1 / 2) (add (bellArea y hy.1) (bellArea x hx.1)) :=
      le_trans (half_add_self _).2 (scale_le_scale_of_nonneg hh (add_le_add mono (le_refl _)))
    refine le_trans (scale_mul_right _ _ _).1 (le_trans (bracket_mul_le_mul_of_nonneg Ax0
      (zero_le_scale (by constructive_linarith) (bell_nonneg y)) half rise.1) ?_)
    refine le_trans (mul_scale_left _ _ _).1 (le_trans (scale_le_scale_of_nonneg hh (mul_sub_add _ _).1) ?_)
    exact (scale_sub _ _ _).1
  · intro x y hx hy hxy
    show sub (scale (1 / 2) (mul (bellArea y hy.1) (bellArea y hy.1))) (scale (1 / 2) (mul (bellArea x hx.1) (bellArea x hx.1)))
      ≤ scale (y - x) (mul (bellArea y hy.1) (exp (-(x * x))))
    have rise := bellArea_rise hx.1 hxy
    have mono := bellArea_mono hx.1 hxy
    have Ax0 := bellArea_nonneg hx.1
    have Ay0 := bellArea_nonneg hy.1
    have D0 : ofRat (0 : α) ≤ sub (bellArea y hy.1) (bellArea x hx.1) :=
      le_trans (zero_le_scale (by constructive_linarith) (bell_nonneg y)) rise.1
    have half : scale (1 / 2) (add (bellArea y hy.1) (bellArea x hx.1)) ≤ bellArea y hy.1 :=
      le_trans (scale_le_scale_of_nonneg hh (add_le_add (le_refl _) mono)) (half_add_self _).1
    have S0 : ofRat (0 : α) ≤ scale (1 / 2) (add (bellArea y hy.1) (bellArea x hx.1)) :=
      zero_le_scale hh (add_nonneg Ay0 Ax0)
    refine le_trans (scale_sub _ _ _).2 (le_trans (scale_le_scale_of_nonneg hh (mul_sub_add _ _).2) ?_)
    refine le_trans (scale_mul_right _ _ _).1 (le_trans (bracket_mul_le_mul_of_nonneg D0 S0 rise.2 half) ?_)
    exact (mul_scale_left _ _ _).1
  · show sub (scale (1 / 2) (mul (bellArea R hR) (bellArea R hR))) (scale (1 / 2) (mul (bellArea 0 _) (bellArea 0 _))) ≈ _
    apply sub_zero_right
    refine equal_trans (scale_congr_of_nonneg hh (mul_congr bellArea_zero bellArea_zero)) ?_
    exact yield_equal_by_shared_point_at_every_step _ _ fun n =>
      ⟨1 / 2 * (0 * 0), scale_holds _ (mul_holds (ofRat_holds 0 n) (ofRat_holds 0 n)), by
        rw [show (1 : α) / 2 * (0 * 0) = 0 by constructive_ring]; exact ofRat_holds 0 n⟩

/-! ## Rows: the ray y = x·s -/

end GenericNumber4
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

theorem row_nonneg (x s : α) : 0 ≤ x * x + (x * s) * (x * s) := by
  have := OrderedFieldFacts.mul_self_nonneg x; have := OrderedFieldFacts.mul_self_nonneg (x * s); constructive_linarith

end Generic
section GenericNumber5
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false


/-- **The row at x ≥ 0**: s ↦ x·e^(−(x² + (x s)²)) on [0, 1]. -/
def rowSide (x : α) (hx : 0 ≤ x) : RisingFalling (0 : α) 1 where
  le := by constructive_linarith
  rising _ _ := ofRat x
  falling s _ := exp (-(x * x + (x * s) * (x * s)))
  rising_nonneg _ _ := fun _ => hx
  falling_nonneg s _ := (exp_neg_between_zero_and_two_over _ (row_nonneg x s)).1
  rises _ _ _ _ _ := le_refl _
  falls s t hs _ hst := exp_neg_antitone (row_nonneg x s)
    (by have := sq_le_sq_of (OrderedFieldFacts.mul_nonneg hx hs.1) (OrderedFieldFacts.mul_le_mul_of_nonneg_left hst hx); constructive_linarith)

end GenericNumber5
section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

theorem exp_split (p q : α) : exp (-(p + q)) ≈ mul (exp (-p)) (exp (-q)) := by
  rw [show -(p + q) = -p + -q by constructive_linarith]; exact BracketConstructiveReals.BracketConstructiveReal.exact (exp_add_equal_mul _ _)

/-- The row's strip identity: (t − s)·x·e^(−(x² + w)) = e^(−x²)·((x t − x s)·e^(−w)). -/
theorem row_strip (x s t w : α) (hst : s ≤ t) :
    scale (t - s) (mul (ofRat x) (exp (-(x * x + w)))) ≈
      mul (exp (-(x * x))) (scale (x * t - x * s) (exp (-w))) := by
  refine equal_trans (scale_congr_of_nonneg (by constructive_linarith) (mul_congr (equal_refl _) (exp_split _ _))) ?_
  exact yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨(t - s) * (x * ((exp (-(x * x))).lo n * (exp (-w)).lo n)),
      scale_holds _ (mul_holds (ofRat_holds x n) (mul_holds (holds_lo _ n) (holds_lo _ n))), by
      rw [show (t - s) * (x * ((exp (-(x * x))).lo n * (exp (-w)).lo n)) =
        (exp (-(x * x))).lo n * ((x * t - x * s) * (exp (-w)).lo n) by constructive_linarith]
      exact mul_holds (holds_lo _ n) (scale_holds _ (holds_lo _ n))⟩

end Generic
section GenericNumber6
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
set_option linter.unusedSectionVars false


/-- **Each row**: the area under x·e^(−x²(1 + s²)) for s from 0 to 1 is e^(−x²)·A(x). The substitution y = x·s,
    done by the rise of A along the ray. -/
theorem row_area_equal_bell_times_bell_area (x : α) (hx : 0 ≤ x) :
    (rowSide x hx).toBoxHeights.area ≈ mul (exp (-(x * x))) (bellArea x hx) := by
  have E0 := bell_nonneg x
  refine equal_trans (yield_area_equal_by_antiderivative_of_rising_falling (rowSide x hx)
    (fun s hs => mul (exp (-(x * x))) (bellArea (x * s) (OrderedFieldFacts.mul_nonneg hx hs.1))) ?_ ?_) ?_
  · intro s t hs ht hst
    show scale (t - s) (mul (ofRat x) (exp (-(x * x + (x * t) * (x * t))))) ≤
      sub (mul (exp (-(x * x))) (bellArea (x * t) _)) (mul (exp (-(x * x))) (bellArea (x * s) _))
    have rise := bellArea_rise (OrderedFieldFacts.mul_nonneg hx hs.1) (OrderedFieldFacts.mul_le_mul_of_nonneg_left hst hx)
    refine le_trans (row_strip x s t ((x * t) * (x * t)) hst).1 (le_trans (mul_le_mul_left_of_nonneg E0 rise.1) (mul_sub_right _ _ _).1)
  · intro s t hs ht hst
    show sub (mul (exp (-(x * x))) (bellArea (x * t) _)) (mul (exp (-(x * x))) (bellArea (x * s) _)) ≤
      scale (t - s) (mul (ofRat x) (exp (-(x * x + (x * s) * (x * s)))))
    have rise := bellArea_rise (OrderedFieldFacts.mul_nonneg hx hs.1) (OrderedFieldFacts.mul_le_mul_of_nonneg_left hst hx)
    exact le_trans (mul_sub_right _ _ _).2
      (le_trans (mul_le_mul_left_of_nonneg E0 rise.2) (row_strip x s t ((x * s) * (x * s)) hst).2)
  · show sub (mul (exp (-(x * x))) (bellArea (x * 1) _)) (mul (exp (-(x * x))) (bellArea (x * 0) _)) ≈ _
    refine equal_trans (sub_zero_right _ (equal_trans (mul_congr (equal_refl _)
      (equal_trans (bellArea_congr (by constructive_linarith) _ OrderedFieldFacts.le_refl) bellArea_zero)) ?_)) ?_
    · exact yield_equal_by_shared_point_at_every_step _ _ fun n =>
        ⟨(exp (-(x * x))).lo n * 0, mul_holds (holds_lo _ n) (ofRat_holds 0 n), by
          rw [show (exp (-(x * x))).lo n * 0 = 0 by constructive_linarith]; exact ofRat_holds 0 n⟩
    · exact mul_congr (equal_refl _) (bellArea_congr (by constructive_linarith) _ _)

end GenericNumber6
end Moves.Limits.HalfSquare
