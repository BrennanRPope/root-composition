/-
  0.4.4.6 The operation in tropical numbers
  ==========================================

  Companion: topics/0__trunk/0_4_4__operation-at-levels/0_4_4_6__tropical/README.md, checks.py and figures.py.
  Core Lean 4 only (no mathlib), no `sorry`. No real number is used: tropical numbers here are the whole numbers
  with one point at infinity, and a valuation takes whole-number values.

  Brennan, Dec 15, 2026 (call): "let's go ahead and work on tropical." The number-jobs page (0.4.4.1) listed tropical
  numbers as unproven here, known only as the cold limit of the dial (Maslov). This file proves them without a limit.

  Tropical numbers (min-plus). ℤ with +∞ on top; tropical "+" is min and tropical "×" is +, tropical zero is +∞ and
  tropical one is 0. Mathlib: `Tropical (WithTop ℤ)`.

  What is proved:
    1. Tropical numbers are a commutative semiring (`instCommSemiring`), so the operation a ∘ₖ b = a + b + k·ab is
       defined on them with no new definition: read tropically it is min(A, B, K + A + B) (`tropical_compose_fin`).
       Grouping, either order and the do-nothing value come from the proof language's own moves, unchanged
       (`yield_tropical_composition_grouped_ordered_with_identity`); the do-nothing value is +∞.
    2. There is no wall in tropical numbers. A tropical slope 1 + K·A is min(0, K + A), never +∞
       (`yield_tropical_slope_never_tropical_zero`), and no value absorbs (`yield_no_absorbing_element_in_tropical_numbers`).
       Where K + A ≥ 0 the slope is tropical one, and there composing is tropical adding, min
       (`yield_composition_equal_sum_where_slope_equal_one`, `yield_tropical_slope_equal_one_where_dial_plus_value_nonnegative`).
    3. A valuation (an `AddValuation`: v(xy) = v x + v y, v(x + y) ≥ min(v x, v y)) carries the operation to the
       same operation in tropical numbers, at the dial's valuation:
       v(a ∘ₖ b) ≥ (v a) ∘_(v k) (v b) (`yield_valuation_of_composition_at_least_tropical_composition`),
       exactly on slopes (`yield_valuation_of_slope_of_composition_equal_tropical_product`), with the wall sent to
       −v(k), the corner of the tropical line (`yield_valuation_of_wall_equal_negative_valuation_of_dial`), and with
       equality for a sum whenever the two valuations differ
       (`yield_valuation_of_sum_equal_tropical_sum_when_valuations_differ`).

  Known math: the tropical semiring (Pin; Litvinov and Maslov), valuations and tropicalization (Kapranov; Einsiedler,
  Kapranov and Lind 2006), the strict triangle inequality of a non-archimedean valuation. Ours: reading the operation
  itself as its own tropicalization at the dial's valuation, the corner sitting at the wall, and the wall becoming a
  corner instead of an absorbing value. See the page's Known vs new.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace TropicalNumbers

open Lean.Grind CircleOp SlopeIntercept Moves

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## 1. Tropical numbers: whole numbers with +∞ on top -/

/-- **Tropical integers**, min-plus: a whole number, or `top` (+∞).
    Plain words: numbers where "adding" keeps the smaller and "multiplying" adds, as when only the biggest power of a
    prime in a number matters.
    Formal: ℤ ∪ {+∞} with tropical sum min, tropical product +, zero +∞, one 0.
    Standard terms: tropical semiring, min-plus algebra (mathematics; Mathlib `Tropical (WithTop ℤ)`); min-plus
    (shortest paths, dynamic programming, network calculus in computer science and engineering); the exponent of a
    number in floating point, decibels (magnitudes that add when values multiply). -/
inductive TropicalInt where
  | fin : Int → TropicalInt
  | top : TropicalInt
  deriving DecidableEq

namespace TropicalInt

/-- Tropical sum: the minimum, with `top` doing nothing. -/
def tropAdd : TropicalInt → TropicalInt → TropicalInt
  | fin m, fin n => fin (min m n)
  | fin m, top => fin m
  | top, y => y

/-- Tropical product: ordinary +, with `top` absorbing. -/
def tropMul : TropicalInt → TropicalInt → TropicalInt
  | fin m, fin n => fin (m + n)
  | fin _, top => top
  | top, _ => top

/-- The tropical counting numbers: 0 is `top`, every n ≥ 1 is tropical one (1 ⊕ 1 = min(0, 0) = 0). -/
def natCastT : Nat → TropicalInt
  | 0 => top
  | _ + 1 => fin 0

/-- Tropical powers: aⁿ is n·a. -/
def npowT (a : TropicalInt) : Nat → TropicalInt
  | 0 => natCastT 1
  | n + 1 => tropMul (npowT a n) a

/-- The order of ℤ with `top` above everything. -/
def le : TropicalInt → TropicalInt → Prop
  | fin m, fin n => m ≤ n
  | _, top => True
  | top, fin _ => False

instance : Add TropicalInt := ⟨tropAdd⟩
instance : Mul TropicalInt := ⟨tropMul⟩
instance : NatCast TropicalInt := ⟨natCastT⟩
instance (n : Nat) : OfNat TropicalInt n := ⟨natCastT n⟩
instance : SMul Nat TropicalInt := ⟨fun n a => tropMul (natCastT n) a⟩
instance : HPow TropicalInt Nat TropicalInt := ⟨npowT⟩
instance : LE TropicalInt := ⟨le⟩

theorem fin_add_fin (m n : Int) : fin m + fin n = fin (min m n) := rfl
theorem fin_add_top (m : Int) : fin m + top = fin m := rfl
theorem top_add (x : TropicalInt) : top + x = x := rfl
theorem fin_mul_fin (m n : Int) : fin m * fin n = fin (m + n) := rfl
theorem fin_mul_top (m : Int) : fin m * top = top := rfl
theorem top_mul (x : TropicalInt) : top * x = top := rfl
theorem zero_eq_top : (0 : TropicalInt) = top := rfl
theorem one_eq_fin_zero : (1 : TropicalInt) = fin 0 := rfl
theorem fin_le_fin (m n : Int) : (fin m ≤ fin n) = (m ≤ n) := rfl
theorem le_top_eq (x : TropicalInt) : (x ≤ top) = True := by cases x <;> rfl
theorem top_le_fin (n : Int) : (top ≤ fin n) = False := rfl

/-- Turn a statement about tropical numbers into whole-number arithmetic: tropical sums become `min`, tropical
    products become `+`, each `min` is split into its two cases, and `constructive_linarith` closes what is left,
    without choice. -/
macro "trop_omega" : tactic => `(tactic|
  (simp only [fin_add_fin, fin_add_top, top_add, fin_mul_fin, fin_mul_top, top_mul, zero_eq_top, one_eq_fin_zero,
    fin_le_fin, le_top_eq, top_le_fin, TropicalInt.fin.injEq, reduceCtorEq, ne_eq, eq_self_iff_true, not_false_eq_true,
    not_true_eq_false, Int.min_def] at * <;> (repeat' (first | split | split at *)) <;>
    (first | trivial | rfl | (exfalso; constructive_linarith) | constructive_linarith |
      (exact Int.le_antisymm (by constructive_linarith) (by constructive_linarith)))))

theorem tropical_add_comm (a b : TropicalInt) : a + b = b + a := by cases a <;> cases b <;> trop_omega
theorem tropical_add_assoc (a b c : TropicalInt) : a + b + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> trop_omega
theorem tropical_add_zero (a : TropicalInt) : a + 0 = a := by cases a <;> trop_omega
theorem tropical_mul_comm (a b : TropicalInt) : a * b = b * a := by cases a <;> cases b <;> trop_omega
theorem tropical_mul_assoc (a b c : TropicalInt) : a * b * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> trop_omega
theorem tropical_mul_one (a : TropicalInt) : a * 1 = a := by cases a <;> trop_omega
theorem tropical_one_mul (a : TropicalInt) : 1 * a = a := by cases a <;> trop_omega
theorem tropical_zero_mul (a : TropicalInt) : 0 * a = 0 := by cases a <;> trop_omega
theorem tropical_mul_zero (a : TropicalInt) : a * 0 = 0 := by cases a <;> trop_omega
theorem tropical_left_distrib (a b c : TropicalInt) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> trop_omega
theorem tropical_right_distrib (a b c : TropicalInt) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> trop_omega

/-- **Tropical numbers are a commutative semiring.** (Known: the tropical semiring.) -/
instance instCommSemiring : Lean.Grind.CommSemiring TropicalInt where
  add_zero := tropical_add_zero
  add_comm := tropical_add_comm
  add_assoc := tropical_add_assoc
  mul_assoc := tropical_mul_assoc
  mul_one := tropical_mul_one
  one_mul := tropical_one_mul
  left_distrib := tropical_left_distrib
  right_distrib := tropical_right_distrib
  zero_mul := tropical_zero_mul
  mul_zero := tropical_mul_zero
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => by
    cases n with
    | zero => rfl
    | succ m => show fin 0 = fin 0 + fin 0; trop_omega
  mul_comm := tropical_mul_comm

/-! ### The order -/

theorem tropical_le_refl (x : TropicalInt) : x ≤ x := by cases x <;> trop_omega

theorem tropical_le_trans {x y z : TropicalInt} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  cases x <;> cases y <;> cases z <;> trop_omega

/-- Tropical adding keeps the order on both sides (min is monotone). -/
theorem tropical_add_le_add {x x' y y' : TropicalInt} (h1 : x ≤ x') (h2 : y ≤ y') : x + y ≤ x' + y' := by
  cases x <;> cases x' <;> cases y <;> cases y' <;> trop_omega

/-- A tropical number whose square is tropical one is tropical one (2m = 0 gives m = 0). -/
theorem tropical_eq_one_of_mul_self_eq_one {x : TropicalInt} (h : x * x = 1) : x = 1 := by
  cases x <;> trop_omega

/-- A tropical inverse of fin K is fin (−K). -/
theorem tropical_eq_neg_of_mul_eq_one {K : Int} {x : TropicalInt} (h : fin K * x = 1) : x = fin (-K) := by
  cases x <;> trop_omega

/-- The tropical sum is pinned by three bounds when its two terms differ: if r ≥ min(p, q), p ≥ min(r, q) and
    q ≥ min(r, p) with p ≠ q, then r = min(p, q). (The strict triangle inequality, on the tropical side.) -/
theorem tropical_eq_sum_of_bounds {p q r : TropicalInt} (hpq : p ≠ q) (h1 : p + q ≤ r) (h2 : r + q ≤ p)
    (h3 : r + p ≤ q) : r = p + q := by
  cases p with
  | top => cases q <;> cases r <;> trop_omega
  | fin a =>
    cases q with
    | top => cases r <;> trop_omega
    | fin b =>
      rcases Int.lt_or_gt_of_ne (fun e : a = b => hpq (congrArg fin e)) with hl | hl <;> cases r <;> trop_omega

end TropicalInt

open TropicalInt

/-! ## 2. The operation in tropical numbers -/

/-- **The operation read in tropical numbers.** a ∘ₖ b = a + b + k·a·b, with tropical sum and product, is
    min(A, B, K + A + B).
    Plain words: in tropical numbers composing keeps the smallest of three things: A, B, and A + B shifted by the dial.
    Formal: circK (fin K) (fin A) (fin B) = fin (min (min A B) (K + A + B)).
    Standard terms: the tropical polynomial A ⊕ B ⊕ K ⊙ A ⊙ B (tropical geometry); its corner locus is a tropical
    line. -/
theorem tropical_compose_fin (K A B : Int) :
    circK (fin K) (fin A) (fin B) = fin (min (min A B) (K + A + B)) := by
  show fin A + fin B + fin K * fin A * fin B = _
  trop_omega

/-- On dial +∞ (the valuation of k = 0) composing is the tropical sum, min. -/
theorem tropical_compose_top_dial (A B : Int) : circK top (fin A) (fin B) = fin (min A B) := by
  show fin A + fin B + top * fin A * fin B = _
  trop_omega

/-- **Root composition holds in tropical numbers**: grouping, either order, and +∞ (tropical zero) does nothing.
    Proof: the moves `compose_assoc`, `compose_comm` and `compose_zero` (view as affine map, compose, regroup or swap
    or collapse, read the intercept), run unchanged on the tropical semiring. No tropical arithmetic is redone. -/
theorem yield_tropical_composition_grouped_ordered_with_identity (K : TropicalInt) :
    (∀ A B C : TropicalInt, circK K (circK K A B) C = circK K A (circK K B C)) ∧
    (∀ A B : TropicalInt, circK K A B = circK K B A) ∧
    (∀ A : TropicalInt, circK K A 0 = A) :=
  ⟨CircleOp.circK_assoc K, CircleOp.circK_comm K, CircleOp.circK_zero K⟩

/-! ## 3. No wall: the wall becomes a corner -/

/-- The tropical slope: 1 + K·A read tropically is min(0, K + A). -/
theorem tropical_slope_fin (K A : Int) : (view_as_affine_map (fin K) (fin A)).slope = fin (min 0 (K + A)) := by
  show fin 0 + fin K * fin A = _
  trop_omega

/-- **No tropical slope is flat.** The slope 1 + K·A is never tropical zero (+∞), on any dial.
    Plain words: in tropical numbers no line is flat, so the wall, which needs a flat line, is not there. -/
theorem yield_tropical_slope_never_tropical_zero (K A : TropicalInt) : (view_as_affine_map K A).slope ≠ 0 := by
  show fin 0 + K * A ≠ top
  cases K <;> cases A <;> trop_omega

/-- **No value absorbs in tropical numbers**, on any dial: for every w there is a b with w ∘ b ≠ w. -/
theorem yield_no_absorbing_element_in_tropical_numbers (K : TropicalInt) :
    ¬ ∃ w : TropicalInt, ∀ b, circK K w b = w := by
  intro ⟨w, h⟩
  cases w with
  | top =>
    have h0 := h (fin 0)
    have e : circK K top (fin 0) = fin 0 := by
      show top + fin 0 + K * top * fin 0 = fin 0
      cases K <;> trop_omega
    rw [e] at h0
    cases h0
  | fin W =>
    have h1 := h (fin (W - 1))
    cases K with
    | top =>
      rw [tropical_compose_top_dial] at h1; simp only [TropicalInt.fin.injEq, Int.min_def] at h1
      (repeat' split at h1) <;> constructive_linarith
    | fin k =>
      rw [tropical_compose_fin] at h1; simp only [TropicalInt.fin.injEq, Int.min_def] at h1
      (repeat' split at h1) <;> constructive_linarith

/-- **Where a value's slope is one, composing with it is adding** (any commutative semiring).
    Plain words: a number whose line has slope one just shifts, so composing with it adds it.
    Formal: (view_as_affine_map k a).slope = 1 → a ∘ₖ b = b + a. Moves: apply (compose_apply), then the slope.
    In ordinary numbers this happens only where k·a = 0; in tropical numbers it covers a whole quarter-plane. -/
theorem yield_composition_equal_sum_where_slope_equal_one {R : Type} [CommSemiring R] {k a : R}
    (h : (view_as_affine_map k a).slope = 1) (b : R) : circK k a b = b + a := by
  rw [compose_apply]
  unfold Aff.apply
  rw [h, Semiring.one_mul, view_as_affine_map_intercept]

/-- In tropical numbers the slope is tropical one exactly where K + A ≥ 0: above the corner. -/
theorem yield_tropical_slope_equal_one_where_dial_plus_value_nonnegative {K A : Int} (h : 0 ≤ K + A) :
    (view_as_affine_map (fin K) (fin A)).slope = 1 := by
  rw [tropical_slope_fin]
  show fin (min 0 (K + A)) = fin 0
  trop_omega

/-- **Above the corner, tropical composing is the tropical sum (min).** For K + A ≥ 0 and every B,
    A ∘_K B = B ⊕ A. -/
theorem yield_tropical_composition_equal_tropical_sum_above_corner {K A : Int} (h : 0 ≤ K + A)
    (B : TropicalInt) : circK (fin K) (fin A) B = B + fin A :=
  yield_composition_equal_sum_where_slope_equal_one
    (yield_tropical_slope_equal_one_where_dial_plus_value_nonnegative h) B

/-! ## 4. Valuations carry the operation to tropical numbers -/

/-- **An additive valuation** with whole-number values: v 0 = +∞, v 1 = 0, v(xy) = v x + v y and
    v(x + y) ≥ min(v x, v y), written with tropical sum and product.
    Plain words: a size that only counts powers, such as how many times a prime p divides a fraction.
    Standard terms: additive valuation (Mathlib `AddValuation R (WithTop ℤ)`); p-adic valuation, order of vanishing
    (number theory, algebraic geometry); tropicalization map (tropical geometry); exponent or order of magnitude
    (engineering, floating point). -/
structure AddValuation (R : Type) [CommSemiring R] where
  /-- The valuation itself. -/
  v : R → TropicalInt
  map_zero : v 0 = 0
  map_one : v 1 = 1
  map_mul : ∀ x y, v (x * y) = v x * v y
  map_add : ∀ x y, v x + v y ≤ v (x + y)

/-- **A valuation of a composite is at least the tropical composite of the valuations, at the dial's valuation.**
    Plain words: count powers of p in a ∘ₖ b, and you get at least what the same operation, done in tropical numbers on
    the counts, gives.
    Formal: (v a) ∘_(v k) (v b) ≤ v(a ∘ₖ b), i.e. min(v a, v b, v k + v a + v b) ≤ v(a + b + k·a·b).
    Standard terms: tropicalization of a polynomial (tropical geometry); the ultrametric inequality (number theory). -/
theorem yield_valuation_of_composition_at_least_tropical_composition {R : Type} [CommSemiring R]
    (val : AddValuation R) (k a b : R) : circK (val.v k) (val.v a) (val.v b) ≤ val.v (circK k a b) := by
  have h1 := val.map_add (a + b) (k * a * b)
  have h2 := val.map_add a b
  rw [val.map_mul, val.map_mul] at h1
  exact tropical_le_trans (tropical_add_le_add h2 (tropical_le_refl _)) h1

/-- **On slopes a valuation is exact: the valuation of the composite's slope is the tropical product of the slopes'
    valuations.** Moves: view as affine map, compose, slopes multiply, then the valuation of a product.
    Formal: v(1 + k·(a ∘ₖ b)) = v(1 + k·a) + v(1 + k·b). -/
theorem yield_valuation_of_slope_of_composition_equal_tropical_product {R : Type} [CommSemiring R]
    (val : AddValuation R) (k a b : R) :
    val.v (view_as_affine_map k (circK k a b)).slope =
      val.v (view_as_affine_map k a).slope * val.v (view_as_affine_map k b).slope := by
  rw [view_as_affine_map_compose, yield_slope_of_composition_equal_product_of_slopes, val.map_mul]

section Ring
variable {R : Type} [CommRing R]

/-- A valuation gives −1 the value 0 (tropical one). -/
theorem yield_valuation_of_neg_one_equal_tropical_one (val : AddValuation R) : val.v (-1) = 1 := by
  apply tropical_eq_one_of_mul_self_eq_one
  rw [← val.map_mul, (by constructive_ring : ((-1 : R) * -1) = 1), val.map_one]

/-- A valuation gives −z the value of z. -/
theorem yield_valuation_of_neg_equal_valuation (val : AddValuation R) (z : R) : val.v (-z) = val.v z := by
  rw [(by constructive_ring : -z = (-1) * z), val.map_mul, yield_valuation_of_neg_one_equal_tropical_one, tropical_one_mul]

/-- **The wall's valuation is minus the dial's.** If w is the wall on dial k (its line is flat, 1 + k·w = 0), then
    v k ⊙ v w is tropical one: the corner of the tropical line sits at the wall's valuation (−v k, −v k).
    Plain words: the dial decides where the corner is, and it is where the wall would be. -/
theorem yield_valuation_of_wall_equal_negative_valuation_of_dial (val : AddValuation R) {k w : R}
    (hw : (view_as_affine_map k w).slope = 0) : val.v k * val.v w = 1 := by
  have h0 : 1 + k * w = 0 := hw
  rw [← val.map_mul, (OrderedFieldFacts.eq_neg_of_add_eq_zero (by rw [OrderedFieldFacts.add_comm]; exact h0) : k * w = -1), yield_valuation_of_neg_one_equal_tropical_one]

/-- The same with a whole-number dial value: if v k = K then v w = −K. -/
theorem yield_valuation_of_wall_equal_neg {val : AddValuation R} {k w : R} {K : Int}
    (hw : (view_as_affine_map k w).slope = 0) (hk : val.v k = fin K) : val.v w = fin (-K) := by
  apply tropical_eq_neg_of_mul_eq_one
  rw [← hk]
  exact yield_valuation_of_wall_equal_negative_valuation_of_dial val hw

/-- **Off the corner a valuation is exact on sums**: if v x ≠ v y then v(x + y) = min(v x, v y). (The strict
    triangle inequality; known.) This is the partner a + b + 1/k's slope, (1 + k·a) + (1 + k·b), read tropically. -/
theorem yield_valuation_of_sum_equal_tropical_sum_when_valuations_differ (val : AddValuation R) {x y : R}
    (h : val.v x ≠ val.v y) : val.v (x + y) = val.v x + val.v y := by
  have h1 := val.map_add x y
  have h2 := val.map_add (x + y) (-y)
  have h3 := val.map_add (x + y) (-x)
  rw [(by constructive_ring : x + y + -y = x), yield_valuation_of_neg_equal_valuation] at h2
  rw [(by constructive_ring : x + y + -x = y), yield_valuation_of_neg_equal_valuation] at h3
  exact tropical_eq_sum_of_bounds h h1 h2 h3

end Ring

end TropicalNumbers
