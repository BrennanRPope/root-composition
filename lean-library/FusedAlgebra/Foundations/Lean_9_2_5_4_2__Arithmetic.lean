/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_2__Arithmetic: adding and multiplying numbers (tree 9.2.5.4.2)

  Brennan, Dec 12, 2026: "Build it" (adding and multiplying the numbers of page 9.2.5.4). A number is its brackets of
  fractions; here two numbers are added and multiplied bracket by bracket.

  * **add**: lower cut plus lower cut, upper cut plus upper cut. The gap is the two gaps added.
  * **neg**: the lower cut is minus the upper cut and the other way round (the bracket flips).
  * **scale by a fraction c**: each cut times c, flipped when c is negative.
  * **multiply, numbers at or above 0** (`mulOfNonneg`): lower cut times lower cut, upper times upper. The gap is at
    most (top of x)·(gap of y) + (top of y)·(gap of x), so it still closes.
  * **multiply, any signs** (`mul`): slide each number up until it sits at or above 0 (x + a, y + b with a = −(first
    lower cut of x)), multiply those, and take the slides back off: xy = (x + a)(y + b) − a·y − b·x − ab.

  The moves used: none new. The order facts below (`add_le_add`, `mulOfNonneg_le_mulOfNonneg`) are what carry a bound
  through a sum or product, and the uses at the end each finish with **yield upper bound of limit by every lower bracket end** or **yield
  floor of limit by every upper bracket end**.

  Known math: interval arithmetic (Moore, 1966), the sum and product of limits. Mathlib: `Real` is a field,
  `Filter.Tendsto.add`, `Filter.Tendsto.mul`. Ours: the same on brackets of fractions in core Lean. Core Lean only,
  no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_1__ExpLogCos
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Limits

open Bracket

namespace Bracket

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- Gaps only shrink as the steps go on. -/
theorem gap_anti (x : Bracket α) {n m : Nat} (h : n ≤ m) : x.hi m - x.lo m ≤ x.hi n - x.lo n := by
  have := x.lo_mono h; have := x.hi_anti h; constructive_linarith

/-- Two numbers can be made narrower than ε at one shared step. -/
theorem narrows_both (x y : Bracket α) (ε : α) (hε : 0 < ε) :
    ∃ n, x.hi n - x.lo n ≤ ε ∧ y.hi n - y.lo n ≤ ε := by
  obtain ⟨n1, h1⟩ := x.narrows ε hε
  obtain ⟨n2, h2⟩ := y.narrows ε hε
  exact ⟨max n1 n2, OrderedFieldFacts.le_trans (x.gap_anti (Nat.le_max_left _ _)) h1,
    OrderedFieldFacts.le_trans (y.gap_anti (Nat.le_max_right _ _)) h2⟩

/-- **add**: cut by cut. -/
def add (x y : Bracket α) : Bracket α where
  lo n := x.lo n + y.lo n
  hi n := x.hi n + y.hi n
  lo_le_hi n := by have := x.lo_le_hi n; have := y.lo_le_hi n; constructive_linarith
  lo_up n := by have := x.lo_up n; have := y.lo_up n; constructive_linarith
  hi_down n := by have := x.hi_down n; have := y.hi_down n; constructive_linarith
  narrows ε hε := by
    obtain ⟨n, h1, h2⟩ := narrows_both x y (ε / 2) (by constructive_linarith)
    exact ⟨n, by constructive_linarith⟩

/-- **neg**: the bracket flips. -/
def neg (x : Bracket α) : Bracket α where
  lo n := - x.hi n
  hi n := - x.lo n
  lo_le_hi n := by have := x.lo_le_hi n; constructive_linarith
  lo_up n := by have := x.hi_down n; constructive_linarith
  hi_down n := by have := x.lo_up n; constructive_linarith
  narrows ε hε := by
    obtain ⟨n, h⟩ := x.narrows ε hε
    exact ⟨n, by constructive_linarith⟩

/-- x − y = x + (−y). -/
def sub (x y : Bracket α) : Bracket α := add x (neg y)

/-- Scale by a fraction c ≥ 0. -/
def scaleOfNonneg (c : α) (hc : 0 ≤ c) (x : Bracket α) : Bracket α where
  lo n := c * x.lo n
  hi n := c * x.hi n
  lo_le_hi n := yield_product_monotone_in_one_input .weak .second (x.lo_le_hi n) hc
  lo_up n := yield_product_monotone_in_one_input .weak .second (x.lo_up n) hc
  hi_down n := yield_product_monotone_in_one_input .weak .second (x.hi_down n) hc
  narrows ε hε := by
    obtain ⟨n, h⟩ := x.narrows (ε * (c + 1)⁻¹) (yield_product_keeps_sign_above_zero .strict hε (yield_inverse_keeps_sign_above_zero .strict (by constructive_linarith)))
    refine ⟨n, ?_⟩
    have hw : (c + 1) * (c + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by constructive_linarith)
    have hg := x.lo_le_hi n
    have a1 := yield_product_monotone_in_one_input .weak .second h hc
    have a2 : c * (ε * (c + 1)⁻¹) ≤ (c + 1) * (ε * (c + 1)⁻¹) :=
      yield_product_monotone_in_one_input .weak .first (by constructive_linarith) (yield_weak_bound_from_strict_bound (yield_product_keeps_sign_above_zero .strict hε (yield_inverse_keeps_sign_above_zero .strict (by constructive_linarith))))
    have a3 : (c + 1) * (ε * (c + 1)⁻¹) = ε := by
      rw [show (c + 1) * (ε * (c + 1)⁻¹) = ε * ((c + 1) * (c + 1)⁻¹) by constructive_ring, hw]; constructive_ring
    have : c * x.hi n - c * x.lo n = c * (x.hi n - x.lo n) := by constructive_ring
    show c * x.hi n - c * x.lo n ≤ ε
    rw [this]
    exact OrderedFieldFacts.le_trans a1 (OrderedFieldFacts.le_trans a2 (OrderedFieldFacts.le_of_eq a3))

/-- **scale** by any fraction c: flipped when c is negative. -/
def scale (c : α) (x : Bracket α) : Bracket α :=
  if h : 0 ≤ c then scaleOfNonneg c h x else neg (scaleOfNonneg (-c) (by constructive_linarith) x)

/-- Two parts each at most their share of d sum to at most the whole: A ≤ P·d, B ≤ Q·d, (P + Q)·d ≤ E give A + B ≤ E. -/
private theorem sum_le_of_le_mul {A B P Q d E : α} (h1 : A ≤ P * d) (h2 : B ≤ Q * d) (h3 : (P + Q) * d ≤ E) :
    A + B ≤ E := by constructive_linarith

/-- **multiply, numbers at or above 0**: lower times lower, upper times upper. -/
def mulOfNonneg (x y : Bracket α) (hx : 0 ≤ x.lo 0) (hy : 0 ≤ y.lo 0) : Bracket α where
  lo n := x.lo n * y.lo n
  hi n := x.hi n * y.hi n
  lo_le_hi n := by
    have a := OrderedFieldFacts.le_trans hx (x.lo_mono (Nat.zero_le n))
    have b := OrderedFieldFacts.le_trans hy (y.lo_mono (Nat.zero_le n))
    have c1 := yield_product_monotone_in_one_input .weak .first (x.lo_le_hi n) b
    have c2 := yield_product_monotone_in_one_input .weak .second (y.lo_le_hi n) (OrderedFieldFacts.le_trans a (x.lo_le_hi n))
    exact OrderedFieldFacts.le_trans c1 c2
  lo_up n := by
    have a := OrderedFieldFacts.le_trans hx (x.lo_mono (Nat.zero_le n))
    have b := OrderedFieldFacts.le_trans hy (y.lo_mono (Nat.zero_le n))
    have c1 := yield_product_monotone_in_one_input .weak .first (x.lo_up n) b
    have c2 := yield_product_monotone_in_one_input .weak .second (y.lo_up n) (OrderedFieldFacts.le_trans a (x.lo_up n))
    exact OrderedFieldFacts.le_trans c1 c2
  hi_down n := by
    have a := OrderedFieldFacts.le_trans hx (x.lo_mono (Nat.zero_le (n + 1)))
    have b := OrderedFieldFacts.le_trans hy (y.lo_mono (Nat.zero_le (n + 1)))
    have ha := OrderedFieldFacts.le_trans a (x.lo_le_hi (n + 1))
    have hb := OrderedFieldFacts.le_trans b (y.lo_le_hi (n + 1))
    have c1 := yield_product_monotone_in_one_input .weak .first (x.hi_down n) hb
    have c2 := yield_product_monotone_in_one_input .weak .second (y.hi_down n) (OrderedFieldFacts.le_trans ha (x.hi_down n))
    exact OrderedFieldFacts.le_trans c1 c2
  narrows ε hε := by
    -- gap = hi_x·(hi_y − lo_y) + lo_y·(hi_x − lo_x) ≤ (X + Y)·δ with X = hi_x 0, Y = hi_y 0
    have hX := OrderedFieldFacts.le_trans hx (x.lo_le_hi 0)
    have hY := OrderedFieldFacts.le_trans hy (y.lo_le_hi 0)
    have hS : (0 : α) < x.hi 0 + y.hi 0 + 1 := by constructive_linarith
    have hδ : 0 < ε * (x.hi 0 + y.hi 0 + 1)⁻¹ := yield_product_keeps_sign_above_zero .strict hε (yield_inverse_keeps_sign_above_zero .strict hS)
    obtain ⟨n, h1, h2⟩ := narrows_both x y _ hδ
    refine ⟨n, ?_⟩
    have a := OrderedFieldFacts.le_trans hx (x.lo_mono (Nat.zero_le n))
    have b := OrderedFieldFacts.le_trans hy (y.lo_mono (Nat.zero_le n))
    have hxn : x.hi n ≤ x.hi 0 := x.hi_anti (Nat.zero_le n)
    have hyn : y.lo n ≤ y.hi 0 := OrderedFieldFacts.le_trans (y.lo_le_hi n) (y.hi_anti (Nat.zero_le n))
    have hxh : 0 ≤ x.hi n := OrderedFieldFacts.le_trans a (x.lo_le_hi n)
    have gx : 0 ≤ x.hi n - x.lo n := by have := x.lo_le_hi n; constructive_linarith
    have gy : 0 ≤ y.hi n - y.lo n := by have := y.lo_le_hi n; constructive_linarith
    have t1 := yield_product_monotone_in_one_input .weak .second h2 hxh
    have t2 := yield_product_monotone_in_one_input .weak .first hxn (yield_weak_bound_from_strict_bound hδ)
    have t3 := yield_product_monotone_in_one_input .weak .second h1 b
    have t4 := yield_product_monotone_in_one_input .weak .first hyn (yield_weak_bound_from_strict_bound hδ)
    have hw : (x.hi 0 + y.hi 0 + 1) * (x.hi 0 + y.hi 0 + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by constructive_linarith)
    have t5 : (x.hi 0 + y.hi 0) * (ε * (x.hi 0 + y.hi 0 + 1)⁻¹) ≤ ε := by
      have : (x.hi 0 + y.hi 0) * (ε * (x.hi 0 + y.hi 0 + 1)⁻¹)
          ≤ (x.hi 0 + y.hi 0 + 1) * (ε * (x.hi 0 + y.hi 0 + 1)⁻¹) :=
        yield_product_monotone_in_one_input .weak .first (by constructive_linarith) (yield_weak_bound_from_strict_bound hδ)
      rw [show (x.hi 0 + y.hi 0 + 1) * (ε * (x.hi 0 + y.hi 0 + 1)⁻¹)
          = ε * ((x.hi 0 + y.hi 0 + 1) * (x.hi 0 + y.hi 0 + 1)⁻¹) by constructive_ring, hw] at this
      constructive_linarith
    have split : x.hi n * y.hi n - x.lo n * y.lo n
        = x.hi n * (y.hi n - y.lo n) + y.lo n * (x.hi n - x.lo n) := by constructive_ring
    show x.hi n * y.hi n - x.lo n * y.lo n ≤ ε
    rw [split]
    exact sum_le_of_le_mul (OrderedFieldFacts.le_trans t1 t2) (OrderedFieldFacts.le_trans t3 t4) t5

/-- Slide a number up by minus its first lower cut, so it sits at or above 0. -/
theorem slide_nonneg (x : Bracket α) : 0 ≤ (add x (ofRat (- x.lo 0))).lo 0 := by
  show (0 : α) ≤ x.lo 0 + - x.lo 0; constructive_linarith

/-- **multiply**, any signs: xy = (x + a)(y + b) − a·y − b·x − ab, with a, b the slides that put x and y at or
    above 0. -/
def mul (x y : Bracket α) : Bracket α :=
  sub (sub (sub (mulOfNonneg (add x (ofRat (- x.lo 0))) (add y (ofRat (- y.lo 0))) (slide_nonneg x) (slide_nonneg y))
    (scale (- x.lo 0) y)) (scale (- y.lo 0) x)) (ofRat ((- x.lo 0) * (- y.lo 0)))

/-! ## The order carries through -/

theorem add_le_add {x x' y y' : Bracket α} (hx : x ≤ x') (hy : y ≤ y') : add x y ≤ add x' y' := by
  intro n; have := hx n; have := hy n; show x.lo n + y.lo n ≤ x'.hi n + y'.hi n; constructive_linarith

theorem mulOfNonneg_le_mulOfNonneg {x x' y y' : Bracket α} (hx0 hy0 hx0' hy0') (hx : x ≤ x') (hy : y ≤ y') :
    mulOfNonneg x y hx0 hy0 ≤ mulOfNonneg x' y' hx0' hy0' := by
  intro n
  show x.lo n * y.lo n ≤ x'.hi n * y'.hi n
  have a := OrderedFieldFacts.le_trans hx0 (x.lo_mono (Nat.zero_le n))
  have b := OrderedFieldFacts.le_trans hy0 (y.lo_mono (Nat.zero_le n))
  have c1 := yield_product_monotone_in_one_input .weak .first (hx n) b
  have c2 := yield_product_monotone_in_one_input .weak .second (hy n) (OrderedFieldFacts.le_trans a (hx n))
  exact OrderedFieldFacts.le_trans c1 c2

/-- Adding fractions as numbers is adding the fractions. -/
theorem add_ofRat (p q : α) : add (ofRat p) (ofRat q) ≤ ofRat (p + q) ∧ ofRat (p + q) ≤ add (ofRat p) (ofRat q) :=
  ⟨fun _ => OrderedFieldFacts.le_refl, fun _ => OrderedFieldFacts.le_refl⟩

/-- Scaling a fraction as a number is multiplying the fraction. -/
theorem scale_ofRat (c q : α) (n : Nat) : (scale c (ofRat q)).lo n = c * q ∧ (scale c (ofRat q)).hi n = c * q := by
  unfold scale
  split
  · exact ⟨rfl, rfl⟩
  · show -(-c * q) = c * q ∧ -(-c * q) = c * q; constructor <;> constructive_ring

/-- Multiplying fractions as numbers (any signs) is multiplying the fractions. -/
theorem mul_ofRat (p q : α) : mul (ofRat p) (ofRat q) ≤ ofRat (p * q) ∧ ofRat (p * q) ≤ mul (ofRat p) (ofRat q) := by
  have h1 := scale_ofRat (-p) q
  have h2 := scale_ofRat (-q) p
  constructor <;> intro n
  · show (p + -p) * (q + -q) + -(scale (-p) (ofRat q)).hi n + -(scale (-q) (ofRat p)).hi n + -(-p * -q) ≤ p * q
    rw [(h1 n).2, (h2 n).2]; constructive_linarith
  · show p * q ≤ (p + -p) * (q + -q) + -(scale (-p) (ofRat q)).lo n + -(scale (-q) (ofRat p)).lo n + -(-p * -q)
    rw [(h1 n).1, (h2 n).1]; constructive_linarith

end Generic

end Bracket

/-! ## Uses -/

section Uses
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

theorem exp_lo_zero_nonneg (x : α) (hx : 0 ≤ x) : 0 ≤ (exp x).lo 0 := by
  simp only [exp, hx, ↓reduceDIte]
  show 0 ≤ expSum x (0 + expStart x)
  exact OrderedFieldFacts.le_trans OrderedFieldFacts.le_refl (expSum_mono hx (Nat.zero_le _))

/-- (1 + x)² ≤ eˣ · eˣ for x ≥ 0: 1 + x ≤ eˣ carried through the product, then **yield floor of limit by every
    upper bracket end** turns the fraction (1 + x)² into a number. -/
theorem one_add_sq_le_exp_mul_exp (x : α) (hx : 0 ≤ x) :
    ofRat ((1 + x) * (1 + x)) ≤ mulOfNonneg (exp x) (exp x) (exp_lo_zero_nonneg x hx) (exp_lo_zero_nonneg x hx) := by
  have h1 : (0 : α) ≤ 1 + x := by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
  exact mulOfNonneg_le_mulOfNonneg (x := ofRat (1 + x)) (y := ofRat (1 + x)) h1 h1
    (exp_lo_zero_nonneg x hx) (exp_lo_zero_nonneg x hx) (one_add_le_exp x hx) (one_add_le_exp x hx)

end Uses

/-- e² to three places, as a product of two numbers: 7.389 ≤ e · e ≤ 7.390 (e² = 7.38905…). -/
theorem exp_one_sq_three_places :
    ofRat (7389 / 1000 : Fraction) ≤ mulOfNonneg (exp (1 : Fraction)) (exp (1 : Fraction)) (exp_lo_zero_nonneg (1 : Fraction) (by decide)) (exp_lo_zero_nonneg (1 : Fraction) (by decide)) ∧
      mulOfNonneg (exp (1 : Fraction)) (exp (1 : Fraction)) (exp_lo_zero_nonneg (1 : Fraction) (by decide)) (exp_lo_zero_nonneg (1 : Fraction) (by decide)) ≤ ofRat (7390 / 1000 : Fraction) := by
  have he : exp (1 : Fraction) = expOfNonneg (1 : Fraction) (by decide) := by simp only [exp]; rfl
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (7389 / 1000 : Fraction) ≤ expSum (1 : Fraction) (8 + expStart (1 : Fraction)) * expSum (1 : Fraction) (8 + expStart (1 : Fraction)) := by
      rw [cached_exp_one_lower_cut_at_step_8]; decide +kernel
    have := (mulOfNonneg (exp (1 : Fraction)) (exp (1 : Fraction)) (exp_lo_zero_nonneg (1 : Fraction) (by decide)) (exp_lo_zero_nonneg (1 : Fraction) (by decide))).lo_le_hi_any 8 m
    have hl : (mulOfNonneg (exp (1 : Fraction)) (exp (1 : Fraction)) (exp_lo_zero_nonneg (1 : Fraction) (by decide)) (exp_lo_zero_nonneg (1 : Fraction) (by decide))).lo 8
        = expSum (1 : Fraction) (8 + expStart (1 : Fraction)) * expSum (1 : Fraction) (8 + expStart (1 : Fraction)) := by
      show (exp (1 : Fraction)).lo 8 * (exp (1 : Fraction)).lo 8 = _; rw [he]; rfl
    rw [hl] at this
    exact OrderedFieldFacts.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : (expSum (1 : Fraction) (8 + expStart (1 : Fraction)) + 2 * expTerm (1 : Fraction) (8 + expStart (1 : Fraction))) *
        (expSum (1 : Fraction) (8 + expStart (1 : Fraction)) + 2 * expTerm (1 : Fraction) (8 + expStart (1 : Fraction))) ≤ (7390 / 1000 : Fraction) := by
      rw [cached_exp_one_upper_cut_at_step_8]; decide +kernel
    have := (mulOfNonneg (exp (1 : Fraction)) (exp (1 : Fraction)) (exp_lo_zero_nonneg (1 : Fraction) (by decide)) (exp_lo_zero_nonneg (1 : Fraction) (by decide))).lo_le_hi_any m 8
    have hh : (mulOfNonneg (exp (1 : Fraction)) (exp (1 : Fraction)) (exp_lo_zero_nonneg (1 : Fraction) (by decide)) (exp_lo_zero_nonneg (1 : Fraction) (by decide))).hi 8
        = (expSum (1 : Fraction) (8 + expStart (1 : Fraction)) + 2 * expTerm (1 : Fraction) (8 + expStart (1 : Fraction))) *
          (expSum (1 : Fraction) (8 + expStart (1 : Fraction)) + 2 * expTerm (1 : Fraction) (8 + expStart (1 : Fraction))) := by
      show (exp (1 : Fraction)).hi 8 * (exp (1 : Fraction)).hi 8 = _; rw [he]; rfl
    rw [hh] at this
    exact OrderedFieldFacts.le_trans this hu

/-- e · e⁻¹ = 1 to three places, with the general product (signs allowed): 0.999 ≤ exp 1 · exp(−1) ≤ 1.001. -/
theorem exp_mul_exp_neg_near_one : ofRat (999 / 1000 : Fraction) ≤ mul (exp (1 : Fraction)) (exp (-1 : Fraction)) ∧ mul (exp (1 : Fraction)) (exp (-1 : Fraction)) ≤ ofRat (1001 / 1000 : Fraction) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (999 / 1000 : Fraction) ≤ (mul (exp (1 : Fraction)) (exp (-1 : Fraction))).lo 6 := by decide +kernel
    exact OrderedFieldFacts.le_trans hs ((mul (exp (1 : Fraction)) (exp (-1 : Fraction))).lo_le_hi_any 6 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : (mul (exp (1 : Fraction)) (exp (-1 : Fraction))).hi 6 ≤ (1001 / 1000 : Fraction) := by decide +kernel
    exact OrderedFieldFacts.le_trans ((mul (exp (1 : Fraction)) (exp (-1 : Fraction))).lo_le_hi_any m 6) hu

end Moves.Limits
