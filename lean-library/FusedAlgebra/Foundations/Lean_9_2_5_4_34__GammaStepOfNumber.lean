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
(`yield_power_times_exp_area_by_parts`). The halving shells near 0 and unit pieces far out from
page 9.2.5.4.33 then carry it to the whole line (`gamma_of_number_add_one_equal_mul`).

One argument for every s > 0, no split at s = 1 and no case by case. Known math (integration
by parts for Γ; Mathlib `Real.Gamma_add_one`), reframed as one region cut two ways.
-/

namespace Moves.Limits.GammaStepOfNumber

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.IntegralRules Moves.Limits.SeriesProduct
open Moves.Limits.CosOfNumber Moves.Limits.GammaFractions Moves.Limits.PowerOfNumber Moves.Limits.AreaLog
open Moves.Limits.LogAll Moves.Limits.FractionPowers Moves.Limits.ExpOfLog Moves.Limits.BoxAreas
open CircleOp.Cube Moves.Limits.Gamma Moves.Limits.ToInfinity Moves.Limits.GammaTForm Moves.Limits.NumberCurves Moves
open Moves.Limits.GammaOfNumber

/-! ## Bracket tools: identities by points, orders by what is left over -/

/-- Two numbers that hold the same fraction at every step are equal. -/
theorem equal_of_points {x y : Bracket} (h : ∀ n, ∃ p q, x.Holds n p ∧ y.Holds n q ∧ p = q) : x ≈ y :=
  yield_equal_by_shared_point_at_every_step x y fun n => by
    obtain ⟨p, q, hp, hq, e⟩ := h n; exact ⟨p, hp, e ▸ hq⟩

/-- Walk a number's build (sums, differences, products, fractions) down to points at step n. -/
macro "holds_chain" : tactic => `(tactic| repeat (first
  | with_reducible apply sub_holds | with_reducible apply add_holds | with_reducible apply mul_holds
  | with_reducible apply neg_holds | with_reducible apply ofRat_holds | apply holds_lo))

/-- An identity of numbers that is an identity of fractions at every step. -/
macro "bracket_ring" : tactic =>
  `(tactic| (apply equal_of_points; intro n; apply Exists.intro; apply Exists.intro; refine ⟨?ha, ?hb, ?hc⟩; (case ha => holds_chain); (case hb => holds_chain); (case hc => grind)))

theorem add_nonneg {x y : Bracket} (hx : ofRat 0 ≤ x) (hy : ofRat 0 ≤ y) : ofRat 0 ≤ add x y := fun n => by
  have a := hx n; have b := hy n; simp only [add, ofRat] at a b ⊢; grind

/-- B is at least A when B is A plus something at least 0. -/
theorem le_of_equal_add {A B N : Bracket} (hN : ofRat 0 ≤ N) (h : B ≈ add A N) : A ≤ B :=
  le_of_equal_le (equal_refl _) (equal_symm h) (le_add_of_zero_le hN)

/-- X ≤ Y when X holds a fraction q m at every step m with q m ≤ Y. -/
theorem le_of_holds_below {X Y : Bracket} (q : Nat → Rat) (hq : ∀ m, X.Holds m (q m)) (hY : ∀ m, ofRat (q m) ≤ Y) :
    X ≤ Y := fun n => by
  have a := (hq n).1; have b : q n ≤ Y.hi n := hY n n; grind

/-- X ≤ Y when Y holds a fraction q m at every step m with X ≤ q m. -/
theorem le_of_holds_above {X Y : Bracket} (q : Nat → Rat) (hq : ∀ m, Y.Holds m (q m)) (hX : ∀ m, X ≤ ofRat (q m)) :
    X ≤ Y := fun n => by
  have a := (hq n).2; have b : X.lo n ≤ q n := hX n n; grind

theorem zero_le_ofRat {q : Rat} (h : 0 ≤ q) : ofRat 0 ≤ ofRat q := fun _ => h

/-! ## e above its tangent line, for numbers -/

/-- **e above its tangent line** for a number Z ≥ 0: 1 + Z ≤ e^Z. -/
theorem one_add_le_expOfNumber {Z : Bracket} (hZ : ofRat 0 ≤ Z) : add (ofRat 1) Z ≤ expOfNumber Z :=
  le_of_holds_below (fun m => 1 + max (Z.lo m) 0)
    (fun m => add_holds (ofRat_holds 1 m) (show Z.Holds m (max (Z.lo m) 0) by
      have := hZ m; have := Z.lo_le_hi m; simp only [ofRat] at *; unfold Holds; constructor <;> grind))
    (fun m => ofRat_one_add_le_expOfNumber (by grind) (RisingFalling.ofRat_max_lo_le Z hZ m))

theorem expOfNumber_neg_mul (Z : Bracket) : mul (expOfNumber (neg Z)) (expOfNumber Z) ≈ ofRat 1 :=
  equal_trans (equal_symm (expOfNumber_add_equal_mul _ _))
    (equal_trans (expOfNumber_congr (by bracket_ring)) expOfNumber_zero_equal_one)

/-- **e above its tangent line on the left** for a number Z ≥ 0: 1 − Z ≤ e^(−Z). -/
theorem one_sub_le_expOfNumber_neg {Z : Bracket} (hZ : ofRat 0 ≤ Z) : sub (ofRat 1) Z ≤ expOfNumber (neg Z) := by
  refine le_of_holds_below (fun m => 1 - Z.hi m) (fun m => sub_holds (ofRat_holds 1 m) (holds_hi' Z m)) ?_
  intro m
  have hz0 : 0 ≤ Z.hi m := hZ m
  have hE0 : ofRat 0 ≤ expOfNumber (neg Z) := expOfNumber_nonneg _
  by_cases hz : Z.hi m < 1
  · have hpos : 0 < 1 - Z.hi m := by grind
    have e : (1 - Z.hi m)⁻¹ * (1 - Z.hi m) = 1 := yield_equal_one_from_product_with_inverse .first _ (by grind)
    have hc := expOfNumber_le_ofRat (u := Z.hi m) (c := (1 - Z.hi m)⁻¹) hZ (RisingFalling.le_ofRat_hi Z m) hz0 hz
      (by grind)
    -- 1 = e^(−Z)·e^Z ≤ e^(−Z)·c, so 1 − z = (1 − z)·1 ≤ e^(−Z)·c·(1 − z) = e^(−Z)
    have h1 : ofRat 1 ≤ mul (expOfNumber (neg Z)) (ofRat (1 - Z.hi m)⁻¹) :=
      le_of_equal_le (expOfNumber_neg_mul Z) (equal_refl _)
        (bracket_mul_le_mul_of_nonneg hE0 (expOfNumber_nonneg Z) (le_refl _) hc)
    have h2 := bracket_mul_le_mul_of_nonneg (zero_le_ofRat (by decide : (0:Rat) ≤ 1))
      (zero_le_ofRat (Rat.le_of_lt hpos)) h1 (le_refl (ofRat (1 - Z.hi m)))
    refine le_of_equal_le ?_ ?_ h2
    · exact equal_trans (mul_ofRat_equal _ _) (by rw [Rat.one_mul]; exact equal_refl _)
    · exact equal_of_points fun n => ⟨_, _, mul_holds (mul_holds (holds_lo _ n) (ofRat_holds _ n)) (ofRat_holds _ n),
        holds_lo _ n, by rw [Rat.mul_assoc, e, Rat.mul_one]⟩
  · exact le_trans (fun _ => show 1 - Z.hi m ≤ (0:Rat) by grind) hE0


theorem holds_max_lo (X : Bracket) (hX : ofRat 0 ≤ X) (m : Nat) : X.Holds m (max (X.lo m) 0) := by
  have h1 : (0:Rat) ≤ X.hi m := hX m; have h2 := X.lo_le_hi m
  show X.lo m ≤ max (X.lo m) 0 ∧ max (X.lo m) 0 ≤ X.hi m; constructor <;> grind

theorem sub_le_sub_left {A B C : Bracket} (h : B ≤ C) : sub A C ≤ sub A B := by
  intro n; have := h n; have := A.lo_le_hi n; simp only [sub, add, neg] at this ⊢; grind

/-! ## Identities, stated once on plain numbers -/

theorem id_split_mul (S a b : Bracket) : mul S b ≈ add (mul S a) (mul S (sub b a)) := by bracket_ring

theorem id_split_mul_neg (S a b : Bracket) : mul S a ≈ add (mul S b) (neg (mul S (sub b a))) := by bracket_ring

theorem id_one_add (U S M : Bracket) : mul U (add (ofRat 1) (mul S M)) ≈ add U (mul (mul S U) M) := by bracket_ring

theorem id_one_sub (U S M : Bracket) : add (mul U (sub (ofRat 1) (mul S M))) (mul (mul S U) M) ≈ U := by bracket_ring

theorem id_one_add_w (V : Bracket) (w : Rat) : mul V (ofRat (1 + w)) ≈ add V (mul V (ofRat w)) := by bracket_ring

theorem id_one_sub_w (V : Bracket) (w : Rat) : add (mul V (sub (ofRat 1) (ofRat w))) (mul V (ofRat w)) ≈ V := by
  bracket_ring

theorem le_add_of_equal_add {P Q R X : Bracket} (e : R ≈ add P Q) (h : P ≤ X) : R ≤ add X Q :=
  le_of_equal_le (equal_symm e) (equal_refl _) (add_le_add h (le_refl Q))

/-! ## One piece [x, y]: how far t^s rises and e^(−t) falls -/

/-- t^s rises across [x, y] by at least s·x^s·(y − x)/y. -/
theorem pow_rise_ge (S : Bracket) (hS : ofRat 0 ≤ S) {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    add (powOfNumber x hx S) (mul (mul S (powOfNumber x hx S)) (mul (ofRat (y - x)) (ofRat y⁻¹))) ≤
      powOfNumber y hy S := by
  have hl : ofRat ((y - x) * y⁻¹) ≤ sub (log y hy) (log x hx) := (yield_log_rise_between_inner_and_outer_box_areas hx hxy).1
  have hw : 0 ≤ (y - x) * y⁻¹ :=
    yield_product_keeps_sign_above_zero .weak (by grind) (yield_inverse_keeps_sign_above_zero .weak (Rat.le_of_lt hy))
  have hZ : ofRat 0 ≤ mul S (sub (log y hy) (log x hx)) := zero_le_mul hS (le_trans (zero_le_ofRat hw) hl)
  have e : powOfNumber y hy S ≈ mul (powOfNumber x hx S) (expOfNumber (mul S (sub (log y hy) (log x hx)))) :=
    equal_trans (expOfNumber_congr (id_split_mul S (log x hx) (log y hy))) (expOfNumber_add_equal_mul _ _)
  have h1 : add (ofRat 1) (mul S (mul (ofRat (y - x)) (ofRat y⁻¹))) ≤ expOfNumber (mul S (sub (log y hy) (log x hx))) :=
    le_trans (add_le_add (le_refl _) (mul_le_mul_left_of_nonneg hS
      (le_of_equal_le (equal_symm (mul_ofRat_equal _ _)) (equal_refl _) hl))) (one_add_le_expOfNumber hZ)
  exact le_of_equal_le (id_one_add _ _ _) (equal_symm e) (mul_le_mul_left_of_nonneg (expOfNumber_nonneg _) h1)

/-- t^s rises across [x, y] by at most s·y^s·(y − x)/x. -/
theorem pow_rise_le (S : Bracket) (hS : ofRat 0 ≤ S) {x y : Rat} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    powOfNumber y hy S ≤
      add (powOfNumber x hx S) (mul (mul S (powOfNumber y hy S)) (mul (ofRat (y - x)) (ofRat x⁻¹))) := by
  have hb := yield_log_rise_between_inner_and_outer_box_areas hx hxy
  have hl : ofRat ((y - x) * y⁻¹) ≤ sub (log y hy) (log x hx) := hb.1
  have hu : sub (log y hy) (log x hx) ≤ ofRat ((y - x) * x⁻¹) := hb.2
  have hw : 0 ≤ (y - x) * y⁻¹ :=
    yield_product_keeps_sign_above_zero .weak (by grind) (yield_inverse_keeps_sign_above_zero .weak (Rat.le_of_lt hy))
  have hZ : ofRat 0 ≤ mul S (sub (log y hy) (log x hx)) := zero_le_mul hS (le_trans (zero_le_ofRat hw) hl)
  have e : powOfNumber x hx S ≈ mul (powOfNumber y hy S) (expOfNumber (neg (mul S (sub (log y hy) (log x hx))))) :=
    equal_trans (expOfNumber_congr (id_split_mul_neg S (log x hx) (log y hy))) (expOfNumber_add_equal_mul _ _)
  have h1 : sub (ofRat 1) (mul S (mul (ofRat (y - x)) (ofRat x⁻¹))) ≤
      expOfNumber (neg (mul S (sub (log y hy) (log x hx)))) :=
    le_trans (sub_le_sub_left (mul_le_mul_left_of_nonneg hS
      (le_of_equal_le (equal_refl _) (equal_symm (mul_ofRat_equal _ _)) hu))) (one_sub_le_expOfNumber_neg hZ)
  exact le_add_of_equal_add (equal_symm (id_one_sub _ _ _))
    (le_of_equal_le (equal_refl _) (equal_symm e) (mul_le_mul_left_of_nonneg (expOfNumber_nonneg _) h1))

/-- e^(−t) falls across [x, y] by at least e^(−y)·(y − x). -/
theorem exp_drop_ge {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : add (exp (-y)) (mul (exp (-y)) (ofRat (y - x))) ≤ exp (-x) := by
  have e : exp (-x) ≈ mul (exp (-y)) (exp (y - x)) := by
    have := exp_add_equal_mul (-y) (y - x); rwa [show -y + (y - x) = -x by grind] at this
  exact le_of_equal_le (id_one_add_w _ _) (equal_symm e)
    (mul_le_mul_left_of_nonneg (exp_neg_between_zero_and_two_over y (by grind)).1 (one_add_le_exp (y - x) (by grind)))

/-- e^(−t) falls across [x, y] by at most e^(−x)·(y − x). -/
theorem exp_drop_le {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : exp (-x) ≤ add (exp (-y)) (mul (exp (-x)) (ofRat (y - x))) := by
  have e : exp (-y) ≈ mul (exp (-x)) (exp (-(y - x))) := by
    have := exp_add_equal_mul (-x) (-(y - x)); rwa [show -x + -(y - x) = -y by grind] at this
  have h1 : sub (ofRat 1) (ofRat (y - x)) ≤ exp (-(y - x)) :=
    le_of_equal_le (equal_refl _)
      (equal_trans (expOfNumber_congr ((equal_ofRat_iff _ _).2 fun n => neg_holds (ofRat_holds _ n)))
        (expOfNumber_ofRat_equal _))
      (one_sub_le_expOfNumber_neg (zero_le_ofRat (by grind)))
  exact le_add_of_equal_add (equal_symm (id_one_sub_w _ _))
    (le_of_equal_le (equal_refl _) (equal_symm e) (mul_le_mul_left_of_nonneg (exp_neg_between_zero_and_two_over x hx).1 h1))


/-! ## Corner boxes, as numbers -/

/-- The area under a rising-times-falling height on [a, b] sits between two corner boxes:
the low box uses the rising part's start and the falling part's end, the high box the
rising part's end and the falling part's start. A two-sided form of
`yield_rising_falling_area_at_most_corner_box`, kept as a helper so there is one move. -/
theorem rising_falling_area_between_corner_boxes {a b : Rat} (R : RisingFalling a b) :
    mul (mul (R.rising a ⟨Rat.le_refl, R.le⟩) (R.falling b ⟨R.le, Rat.le_refl⟩)) (ofRat (b - a)) ≤ R.toBoxHeights.area ∧
      R.toBoxHeights.area ≤ mul (mul (R.rising b ⟨R.le, Rat.le_refl⟩) (R.falling a ⟨Rat.le_refl, R.le⟩)) (ofRat (b - a)) := by
  constructor
  · refine le_of_holds_below (fun m => R.floor m a b * (b - a)) (fun m => ?_) (fun m => ?_)
    · unfold RisingFalling.floor
      rw [loAt_of ⟨Rat.le_refl, R.le⟩, loAt_of ⟨R.le, Rat.le_refl⟩]
      exact mul_holds (mul_holds (holds_max_lo _ (R.rising_nonneg _ _) m) (holds_max_lo _ (R.falling_nonneg _ _) m))
        (ofRat_holds _ m)
    · have := R.toBoxHeights.floor_sum_le_area (L := [(b, a, b, R.floor m a b)])
        ⟨Rat.le_refl, Rat.le_refl, R.le, Rat.le_refl, Rat.le_refl, R.floor_ok m a b Rat.le_refl R.le Rat.le_refl, trivial⟩ rfl
      simpa only [pieceSum, Rat.add_zero] using this
  · exact le_of_holds_above (fun m => (R.rising b ⟨R.le, Rat.le_refl⟩).hi m * (R.falling a ⟨Rat.le_refl, R.le⟩).hi m * (b - a))
      (fun m => mul_holds (mul_holds (holds_hi' _ m) (holds_hi' _ m)) (ofRat_holds _ m))
      (fun m => yield_rising_falling_area_at_most_corner_box R (RisingFalling.le_ofRat_hi _ m) (RisingFalling.le_ofRat_hi _ m))

/-! ## The by-parts gap on one piece, as plain algebra -/

/-- On one piece the by-parts gap is at most the two box strips. -/
theorem gap_le_strips {A1 A0 S Ux Uy Vx Vy W Xi Yi : Bracket} (hS : ofRat 0 ≤ S) (hUx : ofRat 0 ≤ Ux)
    (hUy : ofRat 0 ≤ Uy) (hVy : ofRat 0 ≤ Vy) (hW : ofRat 0 ≤ W) (hXi : ofRat 0 ≤ Xi)
    (hA1 : A1 ≤ mul (mul Uy Vx) W) (hA0 : mul (mul Ux (mul Yi Vy)) W ≤ A0)
    (c2 : Uy ≤ add Ux (mul (mul S Uy) (mul W Xi))) (c3 : add Vy (mul Vy W) ≤ Vx) (hV : Vy ≤ Vx) :
    sub (sub A1 (mul S A0)) (sub (mul Ux Vx) (mul Uy Vy)) ≤
      mul W (add (sub (mul Uy Vx) (mul Ux Vy)) (mul S (sub (mul Uy (mul Xi Vx)) (mul Ux (mul Yi Vy))))) := by
  refine le_of_equal_add (N := add (add (add (add (sub (mul (mul Uy Vx) W) A1)
      (mul S (sub A0 (mul (mul Ux (mul Yi Vy)) W)))) (mul Ux (sub Vx (add Vy (mul Vy W)))))
      (mul Vy (sub (add Ux (mul (mul S Uy) (mul W Xi))) Uy))) (mul (mul (mul S Uy) (mul W Xi)) (sub Vx Vy))) ?_ ?_
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (zero_le_sub_of_le hA1)
      (zero_le_mul hS (zero_le_sub_of_le hA0))) (zero_le_mul hUx (zero_le_sub_of_le c3)))
      (zero_le_mul hVy (zero_le_sub_of_le c2))) (zero_le_mul (zero_le_mul (zero_le_mul hS hUy) (zero_le_mul hW hXi))
      (zero_le_sub_of_le hV))
  · bracket_ring

/-- On one piece the by-parts gap is at least minus the two box strips. -/
theorem neg_strips_le_gap {A1 A0 S Ux Uy Vx Vy W Xi Yi : Bracket} (hS : ofRat 0 ≤ S) (hUx : ofRat 0 ≤ Ux)
    (hVx : ofRat 0 ≤ Vx) (hVy : ofRat 0 ≤ Vy) (hW : ofRat 0 ≤ W)
    (hA1 : mul (mul Ux Vy) W ≤ A1) (hA0 : A0 ≤ mul (mul Uy (mul Xi Vx)) W)
    (c1 : add Ux (mul (mul S Ux) (mul W Yi)) ≤ Uy) (c4 : Vx ≤ add Vy (mul Vx W)) (hU : Ux ≤ Uy) :
    neg (mul W (add (sub (mul Uy Vx) (mul Ux Vy)) (mul S (sub (mul Uy (mul Xi Vx)) (mul Ux (mul Yi Vy)))))) ≤
      sub (sub A1 (mul S A0)) (sub (mul Ux Vx) (mul Uy Vy)) := by
  refine le_of_equal_add (N := add (add (add (add (sub A1 (mul (mul Ux Vy) W))
      (mul S (sub (mul (mul Uy (mul Xi Vx)) W) A0))) (mul Ux (sub (add Vy (mul Vx W)) Vx)))
      (mul Vy (sub Uy (add Ux (mul (mul S Ux) (mul W Yi)))))) (mul (mul Vx W) (sub Uy Ux))) ?_ ?_
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (zero_le_sub_of_le hA1)
      (zero_le_mul hS (zero_le_sub_of_le hA0))) (zero_le_mul hUx (zero_le_sub_of_le c4)))
      (zero_le_mul hVy (zero_le_sub_of_le c1))) (zero_le_mul (zero_le_mul hVx hW) (zero_le_sub_of_le hU))
  · bracket_ring


theorem neg_anti {x y : Bracket} (h : x ≤ y) : neg y ≤ neg x := fun n => by
  have := h n; simp only [neg]; grind

/-! ## The two slicings of one region -/

/-- t^s·e^(−t) on [a, b], 0 < a: rising t^s times falling e^(−t). -/
def stepShape (S : Bracket) (hS : ofRat 0 ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : RisingFalling a b where
  le := hab
  rising t ht := powOfNumber t (pos_of_ge ha ht.1) S
  falling t _ := exp (-t)
  rising_nonneg _ _ := expOfNumber_nonneg _
  falling_nonneg _ ht := (exp_neg_between_zero_and_two_over _ (Rat.le_of_lt (pos_of_ge ha ht.1))).1
  rises _ _ _ _ hxy := pow_rises S hS _ _ hxy
  falls _ _ hx _ hxy := exp_neg_antitone (Rat.le_of_lt (pos_of_ge ha hx.1)) hxy

/-- The area under t^s·e^(−t) on [a, b]. -/
def stepPiece (S : Bracket) (hS : ofRat 0 ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : Bracket :=
  (stepShape S hS ha hab).toBoxHeights.area

theorem stepPiece_join (S : Bracket) (hS : ofRat 0 ≤ S) {a b c : Rat} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    stepPiece S hS ha (Rat.le_trans hab hbc) ≈
      add (stepPiece S hS ha hab) (stepPiece S hS (lt_le_trans ha hab) hbc) :=
  yield_equal_area_and_sum_of_areas_split_at_point_of_box_heights _ _ _ (fun _ _ _ => equal_refl _) (fun _ _ _ => equal_refl _)

/-- The corner t^s·e^(−t) of the region at one end. -/
def cornerTerm (S : Bracket) {t : Rat} (ht : 0 < t) : Bracket := mul (powOfNumber t ht S) (exp (-t))

/-- The by-parts gap on [a, b]: (area under t^s e^(−t)) − s·(area under t^(s−1) e^(−t)) − (a^s e^(−a) − b^s e^(−b)). -/
def byPartsGap (S : Bracket) (hS : ofRat 0 ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : Bracket :=
  sub (sub (stepPiece S hS ha hab) (mul S (gammaPiece S hS ha hab)))
    (sub (cornerTerm S ha) (cornerTerm S (lt_le_trans ha hab)))

/-- The strip on one piece [x, y]: (y − x) times the two corner gaps U(y)V(x) − U(x)V(y). -/
def pieceStrip (S : Bracket) {x y : Rat} (hx : 0 < x) (hy : 0 < y) : Bracket :=
  mul (ofRat (y - x)) (add (sub (mul (powOfNumber y hy S) (exp (-x))) (mul (powOfNumber x hx S) (exp (-y))))
    (mul S (sub (mul (powOfNumber y hy S) (fallingPart x)) (mul (powOfNumber x hx S) (fallingPart y)))))

/-- On one piece the by-parts gap is within the strip. -/
theorem piece_gap (S : Bracket) (hS : ofRat 0 ≤ S) {x y : Rat} (hx : 0 < x) (hxy : x ≤ y) :
    neg (pieceStrip S hx (lt_le_trans hx hxy)) ≤ byPartsGap S hS hx hxy ∧
      byPartsGap S hS hx hxy ≤ pieceStrip S hx (lt_le_trans hx hxy) := by
  have hy := lt_le_trans hx hxy
  have Cs := rising_falling_area_between_corner_boxes (stepShape S hS hx hxy)
  have Cg := rising_falling_area_between_corner_boxes (gammaShape S hS hx hxy)
  have hW : ofRat 0 ≤ ofRat (y - x) := zero_le_ofRat (by grind)
  have hVx := (exp_neg_between_zero_and_two_over x (Rat.le_of_lt hx)).1
  have hVy := (exp_neg_between_zero_and_two_over y (Rat.le_of_lt hy)).1
  constructor
  · exact neg_strips_le_gap (A1 := stepPiece S hS hx hxy) (A0 := gammaPiece S hS hx hxy) (S := S)
      (Ux := powOfNumber x hx S) (Uy := powOfNumber y hy S) (Vx := exp (-x)) (Vy := exp (-y)) (W := ofRat (y - x))
      (Xi := ofRat x⁻¹) (Yi := ofRat y⁻¹) hS (expOfNumber_nonneg _) hVx hVy hW Cs.1 Cg.2
      (pow_rise_ge S hS hx hy hxy) (exp_drop_le (Rat.le_of_lt hx) hxy) (pow_rises S hS hx hy hxy)
  · exact gap_le_strips (A1 := stepPiece S hS hx hxy) (A0 := gammaPiece S hS hx hxy) (S := S)
      (Ux := powOfNumber x hx S) (Uy := powOfNumber y hy S) (Vx := exp (-x)) (Vy := exp (-y)) (W := ofRat (y - x))
      (Xi := ofRat x⁻¹) (Yi := ofRat y⁻¹) hS (expOfNumber_nonneg _) (expOfNumber_nonneg _) hVy hW
      (zero_le_ofRat (yield_inverse_keeps_sign_above_zero .weak (Rat.le_of_lt hx))) Cs.2 Cg.1
      (pow_rise_le S hS hx hy hxy) (exp_drop_ge (Rat.le_of_lt hx) hxy) (exp_neg_antitone (Rat.le_of_lt hx) hxy)


/-! ## The strips stack into one box -/

/-- A running sum of numbers. -/
def bsum (g : Nat → Bracket) : Nat → Bracket
  | 0 => ofRat 0
  | k + 1 => add (bsum g k) (g k)

theorem id_stack_step (R0 R R' F0 F F' : Bracket) :
    sub (sub (mul (ofRat 2) (mul R' F0)) (mul R0 F0)) (mul R' F') ≈
      add (add (sub (sub (mul (ofRat 2) (mul R F0)) (mul R0 F0)) (mul R F)) (sub (mul R' F) (mul R F')))
        (mul (sub R' R) (add (sub F0 F) (sub F0 F'))) := by bracket_ring

theorem id_stack_zero (R F : Bracket) : sub (sub (mul (ofRat 2) (mul R F)) (mul R F)) (mul R F) ≈ ofRat 0 := by
  bracket_ring

theorem id_stack_end (R0 R F0 F : Bracket) :
    mul (ofRat 2) (mul R F0) ≈ add (sub (sub (mul (ofRat 2) (mul R F0)) (mul R0 F0)) (mul R F)) (add (mul R0 F0) (mul R F)) := by
  bracket_ring

theorem anti_from_steps (f : Nat → Bracket) (hf : ∀ k, f (k + 1) ≤ f k) : ∀ k, f k ≤ f 0
  | 0 => le_refl _
  | k + 1 => le_trans (hf k) (anti_from_steps f hf k)

/-- **yield successive cross product sum at most twice end product** (candidate move, query level).

Layman's: when a rising list r and a falling list f are both at least 0, the corner gaps
r(i+1)·f(i) − r(i)·f(i+1), added up over all steps, never come to more than twice the one big
box r(k)·f(0). Thin strips along a staircase fit inside one rectangle.

Formal: for r, f : ℕ → ℝ≥0 with r monotone and f antitone,
Σ_{i<k} (r(i+1)·f(i) − r(i)·f(i+1)) ≤ 2·r(k)·f(0). It is the bookkeeping behind summation by
parts (Abel summation); Mathlib's nearest is `Finset.sum_range_by_parts`.
    Was: yield rising falling gaps stack into one box (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_successive_cross_product_sum_at_most_twice_end_product (r f : Nat → Bracket) (hr0 : ∀ k, ofRat 0 ≤ r k)
    (hf0 : ∀ k, ofRat 0 ≤ f k) (hr : ∀ k, r k ≤ r (k + 1)) (hf : ∀ k, f (k + 1) ≤ f k) (k : Nat) :
    bsum (fun i => sub (mul (r (i + 1)) (f i)) (mul (r i) (f (i + 1)))) k ≤ mul (ofRat 2) (mul (r k) (f 0)) := by
  have hfa := anti_from_steps f hf
  let T : Nat → Bracket := fun k => sub (sub (mul (ofRat 2) (mul (r k) (f 0))) (mul (r 0) (f 0))) (mul (r k) (f k))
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

/-- The even grid a, a + w, a + 2w, … -/
def gridAt (a w : Rat) (k : Nat) : Rat := a + (k : Rat) * w

theorem le_gridAt {a w : Rat} (hw : 0 ≤ w) (k : Nat) : a ≤ gridAt a w k := by
  have : (0:Rat) ≤ k := by exact_mod_cast Nat.zero_le k
  have := yield_product_keeps_sign_above_zero .weak this hw
  simp only [gridAt]; grind

theorem gridAt_le_succ {a w : Rat} (hw : 0 ≤ w) (k : Nat) : gridAt a w k ≤ gridAt a w (k + 1) := by
  simp only [gridAt]; push_cast; grind

theorem gridAt_pos {a w : Rat} (ha : 0 < a) (hw : 0 ≤ w) (k : Nat) : 0 < gridAt a w k := lt_le_trans ha (le_gridAt hw k)

theorem id_gap_join {P P1 P2 Q Q1 Q2 : Bracket} (S Ea Eb Ec : Bracket) (hP : P ≈ add P1 P2) (hQ : Q ≈ add Q1 Q2) :
    sub (sub P (mul S Q)) (sub Ea Ec) ≈
      add (sub (sub P1 (mul S Q1)) (sub Ea Eb)) (sub (sub P2 (mul S Q2)) (sub Eb Ec)) := by
  refine equal_trans (add_congr (add_congr hP (neg_congr (mul_congr (equal_refl S) hQ))) (equal_refl _)) ?_
  bracket_ring

/-- Gaps over touching intervals add up. -/
theorem byPartsGap_join (S : Bracket) (hS : ofRat 0 ≤ S) {a b c : Rat} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    byPartsGap S hS ha (Rat.le_trans hab hbc) ≈
      add (byPartsGap S hS ha hab) (byPartsGap S hS (lt_le_trans ha hab) hbc) :=
  id_gap_join S _ _ _ (stepPiece_join S hS ha hab hbc) (gammaPiece_join S hS ha hab hbc)

theorem id_strip_sum (W Wi A B a b S : Bracket) (h : Wi ≈ W) :
    add (mul W (add A (mul S B))) (mul Wi (add a (mul S b))) ≈ mul W (add (add A a) (mul S (add B b))) := by
  refine equal_trans (add_congr (equal_refl _) (mul_congr h (equal_refl _))) ?_
  bracket_ring

theorem neg_zero_le_of_le_zero {X : Bracket} (h : X ≤ ofRat 0) : neg (ofRat 0) ≤ neg X := neg_anti h

theorem chain_step {G G' g B b : Bracket} (e : G' ≈ add G g) (h : neg B ≤ G ∧ G ≤ B) (hg : neg b ≤ g ∧ g ≤ b) :
    neg (add B b) ≤ G' ∧ G' ≤ add B b := by
  constructor
  · refine le_of_equal_le (equal_refl _) (equal_symm e) (le_trans ?_ (add_le_add h.1 hg.1))
    intro n; have := B.lo_le_hi n; have := b.lo_le_hi n; simp only [add, neg]; grind
  · exact le_of_equal_le (equal_symm e) (equal_refl _) (add_le_add h.2 hg.2)

section Grid
variable (S : Bracket) (hS : ofRat 0 ≤ S) {a w : Rat} (ha : 0 < a) (hw : 0 ≤ w)

/-- t^s at the grid points. -/
def gridPow (k : Nat) : Bracket := powOfNumber (gridAt a w k) (gridAt_pos ha hw k) S

/-- The by-parts gap on [a, a + kw] stays within the stacked strips. -/
theorem gap_within_stack : ∀ k,
    neg (mul (ofRat w) (add (bsum (fun i => sub (mul (gridPow S ha hw (i + 1)) (exp (-gridAt a w i)))
        (mul (gridPow S ha hw i) (exp (-gridAt a w (i + 1))))) k)
      (mul S (bsum (fun i => sub (mul (gridPow S ha hw (i + 1)) (fallingPart (gridAt a w i)))
        (mul (gridPow S ha hw i) (fallingPart (gridAt a w (i + 1))))) k)))) ≤ byPartsGap S hS ha (le_gridAt hw k) ∧
    byPartsGap S hS ha (le_gridAt hw k) ≤
      mul (ofRat w) (add (bsum (fun i => sub (mul (gridPow S ha hw (i + 1)) (exp (-gridAt a w i)))
        (mul (gridPow S ha hw i) (exp (-gridAt a w (i + 1))))) k)
      (mul S (bsum (fun i => sub (mul (gridPow S ha hw (i + 1)) (fallingPart (gridAt a w i)))
        (mul (gridPow S ha hw i) (fallingPart (gridAt a w (i + 1))))) k))) := by
  intro k
  induction k with
  | zero =>
    have P := piece_gap S hS ha (le_gridAt hw 0)
    have z : pieceStrip S ha (lt_le_trans ha (le_gridAt hw 0)) ≈ ofRat 0 :=
      equal_trans (mul_congr ((equal_ofRat_iff _ _).2 fun n => by
        show (gridAt a w 0 - a) ≤ 0 ∧ (0:Rat) ≤ gridAt a w 0 - a
        simp only [gridAt]; push_cast; grind) (equal_refl _)) (zero_mul_equal _)
    have z2 : mul (ofRat w) (add (ofRat 0) (mul S (ofRat 0))) ≈ ofRat 0 := by bracket_ring
    constructor
    · exact le_of_equal_le (equal_refl _) (equal_refl _)
        (le_trans (le_of_equal_le (neg_congr (equal_symm z2)) (neg_congr (equal_symm z)) (le_refl _)) P.1)
    · exact le_trans P.2 (le_of_equal_le (equal_symm z) (equal_symm z2) (le_refl _))
  | succ k ih =>
    have J := byPartsGap_join S hS ha (le_gridAt hw k) (gridAt_le_succ hw k)
    have P := piece_gap S hS (gridAt_pos ha hw k) (gridAt_le_succ hw k)
    have st := chain_step J ih P
    have hW : ofRat (gridAt a w (k + 1) - gridAt a w k) ≈ ofRat w :=
      (equal_ofRat_iff _ _).2 fun n => by
        show (gridAt a w (k + 1) - gridAt a w k) ≤ w ∧ w ≤ gridAt a w (k + 1) - gridAt a w k
        simp only [gridAt]; push_cast; grind
    have E := id_strip_sum (ofRat w) _ (bsum (fun i => sub (mul (gridPow S ha hw (i + 1)) (exp (-gridAt a w i)))
        (mul (gridPow S ha hw i) (exp (-gridAt a w (i + 1))))) k)
      (bsum (fun i => sub (mul (gridPow S ha hw (i + 1)) (fallingPart (gridAt a w i)))
        (mul (gridPow S ha hw i) (fallingPart (gridAt a w (i + 1))))) k)
      (sub (mul (gridPow S ha hw (k + 1)) (exp (-gridAt a w k))) (mul (gridPow S ha hw k) (exp (-gridAt a w (k + 1)))))
      (sub (mul (gridPow S ha hw (k + 1)) (fallingPart (gridAt a w k)))
        (mul (gridPow S ha hw k) (fallingPart (gridAt a w (k + 1))))) S hW
    exact ⟨le_of_equal_le (neg_congr E) (equal_refl _) st.1, le_of_equal_le (equal_refl _) E st.2⟩

end Grid


/-- A number caught within ±(c/(N+1))·K for every N is 0. -/
theorem equal_zero_of_within_shrinking (X K : Bracket) (hK : ofRat 0 ≤ K) {c : Rat} (hc : 0 ≤ c)
    (h : ∀ N, neg (mul (ofRat (c * overNext N)) K) ≤ X ∧ X ≤ mul (ofRat (c * overNext N)) K) : X ≈ ofRat 0 := by
  have hκ : (0:Rat) ≤ K.hi 0 := hK 0
  have box : ∀ N, mul (ofRat (c * overNext N)) K ≤ ofRat (c * overNext N * K.hi 0) := fun N =>
    le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
      (bracket_mul_le_mul_of_nonneg (zero_le_ofRat (yield_product_keeps_sign_above_zero .weak hc
        (Rat.le_of_lt (overNext_pos N)))) hK (le_refl _) (RisingFalling.le_ofRat_hi K 0))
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
    grind
  · intro n
    show (0:Rat) ≤ X.hi n
    have : ∀ δ : Rat, 0 < δ → (0:Rat) ≤ X.hi n + δ := by
      intro δ hδ
      obtain ⟨J, hJ⟩ := overNext_small (c * K.hi 0) hC δ hδ
      have a := le_trans (neg_anti (box J)) (h J).1 n
      have b := hJ J (Nat.le_refl _)
      simp only [ofRat, neg] at a
      grind
    apply le_of_le_add_every
    intro δ hδ
    have := this δ hδ
    grind

theorem byPartsGap_end_congr (S : Bracket) (hS : ofRat 0 ≤ S) {a b b' : Rat} (ha : 0 < a) (h : b = b') (hab : a ≤ b)
    (hab' : a ≤ b') : byPartsGap S hS ha hab ≈ byPartsGap S hS ha hab' := by
  subst h; exact equal_refl _

theorem id_by_parts {P Q Ea Eb : Bracket} (S : Bracket) (h : sub (sub P (mul S Q)) (sub Ea Eb) ≈ ofRat 0) :
    P ≈ add (mul S Q) (sub Ea Eb) := by
  have e : P ≈ add (sub (sub P (mul S Q)) (sub Ea Eb)) (add (mul S Q) (sub Ea Eb)) := by bracket_ring
  refine equal_trans e (equal_trans (add_congr h (equal_refl _)) ?_)
  bracket_ring

/-- The by-parts gap on [a, b] is 0. -/
theorem byPartsGap_equal_zero (S : Bracket) (hS : ofRat 0 ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    byPartsGap S hS ha hab ≈ ofRat 0 := by
  have hb := lt_le_trans ha hab
  let K : Bracket := add (mul (ofRat 2) (mul (powOfNumber b hb S) (exp (-a))))
    (mul S (mul (ofRat 2) (mul (powOfNumber b hb S) (fallingPart a))))
  have hVa := (exp_neg_between_zero_and_two_over a (Rat.le_of_lt ha)).1
  have hK : ofRat 0 ≤ K := add_nonneg (zero_le_mul (zero_le_ofRat (by decide)) (zero_le_mul (expOfNumber_nonneg _) hVa))
    (zero_le_mul hS (zero_le_mul (zero_le_ofRat (by decide)) (zero_le_mul (expOfNumber_nonneg _) (fallingPart_nonneg ha))))
  apply equal_zero_of_within_shrinking _ K hK (c := b - a) (by grind)
  intro N
  have hw : 0 ≤ (b - a) * overNext N := yield_product_keeps_sign_above_zero .weak (by grind) (Rat.le_of_lt (overNext_pos N))
  have hend : gridAt a ((b - a) * overNext N) (N + 1) = b := by
    have := overNext_pos N
    have e : ((N:Rat) + 1) * overNext N = 1 := by
      simp only [overNext]; have : (0:Rat) ≤ N := by exact_mod_cast Nat.zero_le N
      exact Rat.mul_inv_cancel _ (by grind)
    simp only [gridAt]; push_cast; grind
  have G := gap_within_stack S hS ha hw (N + 1)
  have Eq := byPartsGap_end_congr S hS ha hend (le_gridAt hw (N + 1)) hab
  -- the stacked strips are at most the box K
  have s1 := yield_successive_cross_product_sum_at_most_twice_end_product (fun k => gridPow S ha hw k)
    (fun k => exp (-gridAt a ((b - a) * overNext N) k)) (fun _ => expOfNumber_nonneg _)
    (fun k => (exp_neg_between_zero_and_two_over _ (Rat.le_of_lt (gridAt_pos ha hw k))).1)
    (fun k => pow_rises S hS _ _ (gridAt_le_succ hw k))
    (fun k => exp_neg_antitone (Rat.le_of_lt (gridAt_pos ha hw k)) (gridAt_le_succ hw k)) (N + 1)
  have s2 := yield_successive_cross_product_sum_at_most_twice_end_product (fun k => gridPow S ha hw k)
    (fun k => fallingPart (gridAt a ((b - a) * overNext N) k)) (fun _ => expOfNumber_nonneg _)
    (fun k => fallingPart_nonneg (gridAt_pos ha hw k))
    (fun k => pow_rises S hS _ _ (gridAt_le_succ hw k))
    (fun k => fallingPart_falls (gridAt_pos ha hw k) (gridAt_le_succ hw k)) (N + 1)
  have hU : gridPow S ha hw (N + 1) ≤ powOfNumber b hb S := pow_rises S hS _ _ (by rw [hend]; exact Rat.le_refl)
  have h0 : a ≤ gridAt a ((b - a) * overNext N) 0 := le_gridAt hw 0
  have hV : exp (-gridAt a ((b - a) * overNext N) 0) ≤ exp (-a) := exp_neg_antitone (Rat.le_of_lt ha) h0
  have hVt : fallingPart (gridAt a ((b - a) * overNext N) 0) ≤ fallingPart a := fallingPart_falls ha h0
  have two : ofRat 0 ≤ ofRat (2:Rat) := zero_le_ofRat (by decide)
  have m1 : mul (ofRat 2) (mul (gridPow S ha hw (N + 1)) (exp (-gridAt a ((b - a) * overNext N) 0))) ≤
      mul (ofRat 2) (mul (powOfNumber b hb S) (exp (-a))) :=
    mul_le_mul_left_of_nonneg two (bracket_mul_le_mul_of_nonneg (expOfNumber_nonneg _)
      (exp_neg_between_zero_and_two_over _ (Rat.le_of_lt (gridAt_pos ha hw 0))).1 hU hV)
  have m2 : mul (ofRat 2) (mul (gridPow S ha hw (N + 1)) (fallingPart (gridAt a ((b - a) * overNext N) 0))) ≤
      mul (ofRat 2) (mul (powOfNumber b hb S) (fallingPart a)) :=
    mul_le_mul_left_of_nonneg two (bracket_mul_le_mul_of_nonneg (expOfNumber_nonneg _)
      (fallingPart_nonneg (gridAt_pos ha hw 0)) hU hVt)
  have big := mul_le_mul_left_of_nonneg (zero_le_ofRat hw)
    (add_le_add (le_trans s1 m1) (mul_le_mul_left_of_nonneg hS (le_trans s2 m2)))
  exact ⟨le_of_equal_le (equal_refl _) Eq (le_trans (neg_anti big) G.1),
    le_of_equal_le Eq (equal_refl _) (le_trans G.2 big)⟩

/-- **yield power times exp area by parts** (candidate move, query level).

Layman's: under the curve (t^s, e^(−t)) from a to b, cutting the region across and cutting it
down give the same area once you account for the two corner rectangles. So the area under
t^s·e^(−t) equals s times the area under t^(s−1)·e^(−t), plus a^s·e^(−a), minus b^s·e^(−b).

Formal: for s ≥ 0 and 0 < a ≤ b,
∫_a^b t^s e^(−t) dt = s·∫_a^b t^(s−1) e^(−t) dt + a^s e^(−a) − b^s e^(−b).
Integration by parts with u = t^s, dv = e^(−t) dt; Mathlib
`intervalIntegral.integral_mul_deriv_eq_deriv_mul`. -/
theorem yield_power_times_exp_area_by_parts (S : Bracket) (hS : ofRat 0 ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    stepPiece S hS ha hab ≈
      add (mul S (gammaPiece S hS ha hab)) (sub (cornerTerm S ha) (cornerTerm S (lt_le_trans ha hab))) :=
  id_by_parts S (byPartsGap_equal_zero S hS ha hab)


/-! ## Sliced across: t^s·e^(−t) is Γ(s + 1)'s height -/

theorem zero_le_add_one {S : Bracket} (hS : ofRat 0 ≤ S) : ofRat 0 ≤ add S (ofRat 1) :=
  le_trans hS (le_add_of_zero_le (zero_le_ofRat (by decide)))

theorem id_cancel (U V : Bracket) {t : Rat} (e : t * t⁻¹ = 1) :
    mul (mul U (ofRat t)) (mul (ofRat t⁻¹) V) ≈ mul U V := by bracket_ring

/-- The area under t^s·e^(−t) is the area under Γ(s + 1)'s height t^(s+1)·e^(−t)/t. -/
theorem stepPiece_equal_gammaPiece_succ (S : Bracket) (hS : ofRat 0 ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    stepPiece S hS ha hab ≈ gammaPiece (add S (ofRat 1)) (zero_le_add_one hS) ha hab :=
  BoxHeights.area_equal_of_same_heights _ _ fun t ht => by
    have ht0 : 0 < t := pos_of_ge ha ht.1
    have P : powOfNumber t ht0 (add S (ofRat 1)) ≈ mul (powOfNumber t ht0 S) (ofRat t) :=
      equal_trans (powOfNumber_add_equal_mul t ht0 S (ofRat 1)) (mul_congr (equal_refl _) (powOfNumber_one_equal ht0))
    exact equal_symm (equal_trans (mul_congr P (equal_refl (fallingPart t)))
      (id_cancel _ _ (Rat.mul_inv_cancel t (by grind))))

/-- **Γ(s + 1) = s·Γ(s) on [a, b]**, with the two corner terms. -/
theorem gammaPiece_succ_equal (S : Bracket) (hS : ofRat 0 ≤ S) {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    gammaPiece (add S (ofRat 1)) (zero_le_add_one hS) ha hab ≈
      add (mul S (gammaPiece S hS ha hab)) (sub (cornerTerm S ha) (cornerTerm S (lt_le_trans ha hab))) :=
  equal_trans (equal_symm (stepPiece_equal_gammaPiece_succ S hS ha hab)) (yield_power_times_exp_area_by_parts S hS ha hab)

/-! ## Out to both ends: the corners vanish -/

theorem cornerTerm_nonneg (S : Bracket) {t : Rat} (ht : 0 < t) : ofRat 0 ≤ cornerTerm S ht :=
  zero_le_mul (expOfNumber_nonneg _) (exp_neg_between_zero_and_two_over t (Rat.le_of_lt ht)).1

theorem near_corner_numeric {σ m : Rat} (hσ : 0 < σ) (hm : 1 ≤ m) :
    (m * (1/2) * σ * (m * (1/2) * σ) * (1/2))⁻¹ * 2 ≤ 32 * (σ * σ)⁻¹ * m⁻¹ := by
  have e1 : (m * (1/2) * σ * (m * (1/2) * σ) * (1/2))⁻¹ * 2 = 16 * (σ * σ * m * m)⁻¹ := by grind
  have e2 : 32 * (σ * σ)⁻¹ * m⁻¹ = 32 * (σ * σ * m)⁻¹ := by grind
  have hss : 0 < σ * σ := yield_product_keeps_sign_above_zero .strict hσ hσ
  have hB : 0 < σ * σ * m := yield_product_keeps_sign_above_zero .strict hss (by grind)
  have hx : 0 ≤ σ * σ * m * (m - 1) :=
    yield_product_keeps_sign_above_zero .weak (Rat.le_of_lt hB) (by grind)
  have i := inv_le_inv_of_le hB (show σ * σ * m ≤ 2 * (σ * σ * m * m) by grind)
  have e3 : (2 * (σ * σ * m * m))⁻¹ = (σ * σ * m * m)⁻¹ * (1/2) := by grind
  have hi := inv_nonneg_of_pos hB
  rw [e1, e2]; grind

/-- The corner at the inner end 2^(−(j+1)) is at most 32/σ² · 1/(j+1). -/
theorem inner_corner_le (S : Bracket) (hS : ofRat 0 ≤ S) {σ : Rat} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) (j : Nat) :
    cornerTerm S (innerEnd_pos j) ≤ ofRat (nearConst σ * overNext j) := by
  have hU := pow_inv_two_pow_le S hS hσ0 hσ (j + 1) (by omega) (innerEnd_pos j)
  have hV : exp (-innerEnd j) ≤ ofRat 2 :=
    le_trans (exp_neg_between_zero_and_two_over _ (Rat.le_of_lt (innerEnd_pos j))).2 (fun _ => by
      show 2 * (1 + innerEnd j)⁻¹ ≤ (2:Rat)
      have := innerEnd_pos j
      have i := inv_le_inv_of_le (show (0:Rat) < 1 by decide) (show (1:Rat) ≤ 1 + innerEnd j by grind)
      have : (1:Rat)⁻¹ = 1 := by decide +kernel
      grind)
  refine le_trans (le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
    (bracket_mul_le_mul_of_nonneg (expOfNumber_nonneg _)
      (exp_neg_between_zero_and_two_over _ (Rat.le_of_lt (innerEnd_pos j))).1 hU hV)) (fun _ => ?_)
  show _ ≤ _
  simp only [ofRat, nearConst, overNext]
  rw [expTerm_two]
  have hm : (1:Rat) ≤ ((j + 1 : Nat) : Rat) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  have := near_corner_numeric hσ0 hm
  push_cast at this ⊢
  exact this

/-- The corner at the outer end j + 1 is at most (K+1)!/(j+1) when s ≤ K. -/
theorem outer_corner_le (S : Bracket) {K : Nat} (hK : S ≤ ofRat (K : Rat)) (j : Nat) :
    cornerTerm S (lt_le_trans (by decide +kernel) (one_le_outerEnd j)) ≤ ofRat ((fact (K + 1) : Rat) * overNext j) := by
  have hb : (0:Rat) < outerEnd j := lt_le_trans (by decide +kernel) (one_le_outerEnd j)
  have hU := pow_le_whole_of_one_le S hK hb (one_le_outerEnd j)
  have hV : exp (-outerEnd j) ≤ ofRat ((expTerm (outerEnd j) (K + 1))⁻¹) :=
    le_of_equal_le (expOfNumber_ofRat_equal _) (equal_refl _) (expOfNumber_le_inv_expTerm hb (le_refl _) (K + 1))
  refine le_trans (le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
    (bracket_mul_le_mul_of_nonneg (expOfNumber_nonneg _)
      (exp_neg_between_zero_and_two_over _ (Rat.le_of_lt hb)).1 hU hV)) (fun _ => ?_)
  show _ ≤ _
  simp only [ofRat]
  have hF : (0:Rat) < (fact (K + 1) : Rat) := by exact_mod_cast fact_pos (K + 1)
  have hE : expTerm (outerEnd j) (K + 1) = outerEnd j ^ K * outerEnd j * (fact (K + 1) : Rat)⁻¹ := by
    have := expTerm_mul_fact (outerEnd j) (K + 1)
    rw [Rat.pow_succ] at this
    grind
  have hP := pow_pos_of_pos hb K
  have e : overNext j = (outerEnd j)⁻¹ := rfl
  rw [hE, e]
  have : outerEnd j ^ K * (outerEnd j ^ K * outerEnd j * (fact (K + 1) : Rat)⁻¹)⁻¹ =
      (fact (K + 1) : Rat) * (outerEnd j)⁻¹ := by grind
  rw [this]; exact Rat.le_refl


theorem id_mul_add (S X Z : Bracket) : mul S (add X Z) ≈ add (mul S X) (mul S Z) := by bracket_ring

theorem id_solve {A P Ea Eb : Bracket} (h : A ≈ add P (sub Ea Eb)) : P ≈ add A (sub Eb Ea) := by
  refine equal_trans ?_ (add_congr (equal_symm h) (equal_refl _))
  bracket_ring

theorem sub_le_sub_bounds {A B : Bracket} {a b : Rat} (hA : A ≤ ofRat a) (hB : ofRat b ≤ B) :
    sub A B ≤ sub (ofRat a) (ofRat b) := add_le_add hA (neg_anti hB)

theorem tail_collect (M : Bracket) {h a q : Rat} (hq : h + a ≤ q) :
    add (add M (ofRat h)) (sub (ofRat a) (ofRat 0)) ≤ add M (ofRat q) := fun n => by
  have := M.lo_le_hi n; simp only [add, sub, neg, ofRat]; grind

theorem tail_collect' (M : Bracket) {h a q : Rat} (hq : a + h ≤ q) :
    add (add M (sub (ofRat a) (ofRat 0))) (ofRat h) ≤ add M (ofRat q) := fun n => by
  have := M.lo_le_hi n; simp only [add, sub, neg, ofRat]; grind

/-- **Γ(s + 1) = s·Γ(s)** for every number s > 0.

Layman's: Γ one step up is s times Γ, because the two areas are the same region cut two ways
and the corners vanish at both ends.

Formal: for s ≥ σ > 0, Γ(s + 1) = s·Γ(s), with both sides the areas out to infinity of
page 9.2.5.4.33. Mathlib `Real.Gamma_add_one`. -/
theorem gamma_of_number_add_one_equal_mul (S : Bracket) {σ : Rat} (hσ0 : 0 < σ) (hσ : ofRat σ ≤ S) :
    gammaOfNumber (add S (ofRat 1)) hσ0 (le_trans hσ (le_add_of_zero_le (zero_le_ofRat (by decide)))) ≈
      mul S (gammaOfNumber S hσ0 hσ) := by
  have hS := zero_le_of_above hσ0 hσ
  have hT : 0 ≤ nearConst σ + farConst (wholeAbove S) := by
    have := nearConst_nonneg hσ0; have := farConst_nonneg (wholeAbove S); grind
  have hsh : (0:Rat) ≤ S.hi 0 := hS 0
  have hF : (0:Rat) ≤ (fact (wholeAbove S + 1) : Rat) := by exact_mod_cast Nat.zero_le _
  have hC : 0 ≤ S.hi 0 * (nearConst σ + farConst (wholeAbove S)) + nearConst σ + (fact (wholeAbove S + 1) : Rat) := by
    have := yield_product_keeps_sign_above_zero .weak hsh hT; have := nearConst_nonneg hσ0; grind
  unfold gammaOfNumber
  refine toInfinity_equal_of_close _ _
    (fun j => (S.hi 0 * (nearConst σ + farConst (wholeAbove S)) + nearConst σ + (fact (wholeAbove S + 1) : Rat)) *
      overNext j) (overNext_small _ hC) (fun j => ?_)
  show gammaStep (add S (ofRat 1)) (zero_le_add_one hS) j ≤ _ ∧ _ ≤ add (gammaStep (add S (ofRat 1)) (zero_le_add_one hS) j) _
  have hj := overNext_pos j
  have BP := gammaPiece_succ_equal S hS (innerEnd_pos j) (innerEnd_le_outerEnd j)
  have W := Moves.Limits.GammaTFormToInfinity.yield_area_to_end_within_tail_bound_of_area_to_infinity
    (gammaOutward S hS hσ0 hσ (le_wholeAbove S)) j
  have hτ : 0 ≤ (nearConst σ + farConst (wholeAbove S)) * overNext j :=
    yield_product_keeps_sign_above_zero .weak hT (Rat.le_of_lt hj)
  have mS : mul S (ofRat ((nearConst σ + farConst (wholeAbove S)) * overNext j)) ≤
      ofRat (S.hi 0 * ((nearConst σ + farConst (wholeAbove S)) * overNext j)) :=
    le_of_equal_le (equal_refl _) (mul_ofRat_equal _ _)
      (bracket_mul_le_mul_of_nonneg hS (zero_le_ofRat hτ) (RisingFalling.le_ofRat_hi S 0) (le_refl _))
  have hEa := inner_corner_le S hS hσ0 hσ j
  have hEb := outer_corner_le S (le_wholeAbove S) j
  have hEa0 := cornerTerm_nonneg S (innerEnd_pos j)
  have hEb0 := cornerTerm_nonneg S (lt_le_trans (innerEnd_pos j) (innerEnd_le_outerEnd j))
  have W1 : gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j) ≤
      add (gammaOfNumber S hσ0 hσ) (ofRat ((nearConst σ + farConst (wholeAbove S)) * overNext j)) := W.1
  have W2 : gammaOfNumber S hσ0 hσ ≤
      add (gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j)) (ofRat ((nearConst σ + farConst (wholeAbove S)) * overNext j)) := W.2
  have BP' : (gammaStep (add S (ofRat 1)) (zero_le_add_one hS) j) ≈ add (mul S (gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j))) (sub (cornerTerm S (innerEnd_pos j)) (cornerTerm S (lt_le_trans (innerEnd_pos j) (innerEnd_le_outerEnd j)))) := BP
  have s2 : mul S (add (gammaOfNumber S hσ0 hσ) (ofRat ((nearConst σ + farConst (wholeAbove S)) * overNext j))) ≤ add (mul S (gammaOfNumber S hσ0 hσ)) (ofRat (S.hi 0 * ((nearConst σ + farConst (wholeAbove S)) * overNext j))) :=
    le_of_equal_le (equal_symm (id_mul_add S (gammaOfNumber S hσ0 hσ) (ofRat ((nearConst σ + farConst (wholeAbove S)) * overNext j)))) (equal_refl _) (add_le_add (le_refl _) mS)
  have up : (gammaStep (add S (ofRat 1)) (zero_le_add_one hS) j) ≤ add (add (mul S (gammaOfNumber S hσ0 hσ)) (ofRat (S.hi 0 * ((nearConst σ + farConst (wholeAbove S)) * overNext j)))) (sub (cornerTerm S (innerEnd_pos j)) (cornerTerm S (lt_le_trans (innerEnd_pos j) (innerEnd_le_outerEnd j)))) :=
    le_of_equal_le (equal_symm BP') (equal_refl _)
      (add_le_add (le_trans (mul_le_mul_left_of_nonneg hS W1) s2) (le_refl _))
  have s4 : mul S (add (gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j)) (ofRat ((nearConst σ + farConst (wholeAbove S)) * overNext j))) ≤ add (mul S (gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j))) (ofRat (S.hi 0 * ((nearConst σ + farConst (wholeAbove S)) * overNext j))) :=
    le_of_equal_le (equal_symm (id_mul_add S (gammaPiece S hS (innerEnd_pos j) (innerEnd_le_outerEnd j)) (ofRat ((nearConst σ + farConst (wholeAbove S)) * overNext j)))) (equal_refl _) (add_le_add (le_refl _) mS)
  have dn : mul S (gammaOfNumber S hσ0 hσ) ≤ add (add (gammaStep (add S (ofRat 1)) (zero_le_add_one hS) j) (sub (cornerTerm S (lt_le_trans (innerEnd_pos j) (innerEnd_le_outerEnd j))) (cornerTerm S (innerEnd_pos j)))) (ofRat (S.hi 0 * ((nearConst σ + farConst (wholeAbove S)) * overNext j))) :=
    le_trans (le_trans (mul_le_mul_left_of_nonneg hS W2) s4)
      (add_le_add (le_of_equal_le (equal_refl _) (id_solve BP') (le_refl _)) (le_refl _))
  have hF0 := yield_product_keeps_sign_above_zero .weak hF (Rat.le_of_lt hj)
  have hN0 := yield_product_keeps_sign_above_zero .weak (nearConst_nonneg hσ0) (Rat.le_of_lt hj)
  constructor
  · refine le_trans up (le_trans (add_le_add (le_refl _) (sub_le_sub_bounds hEa hEb0)) (tail_collect _ ?_))
    grind
  · refine le_trans dn (le_trans (add_le_add (add_le_add (le_refl _) (sub_le_sub_bounds hEb hEa0)) (le_refl _))
      (tail_collect' _ ?_))
    grind

end Moves.Limits.GammaStepOfNumber
