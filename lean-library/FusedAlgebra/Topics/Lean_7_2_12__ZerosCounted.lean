/-
  FusedAlgebra.Topics.Lean_7_2_12__ZerosCounted: Tₙ has exactly n zeros (tree 7.2.12)
  ===================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/7__pure-math/7_2_12__chebyshev-real-zeros/README.md.

  The zeros of Tₙ are the shadows of n evenly spaced angles between 0 and π (`cheb_zeros_listed`). Two things are left to say.

  1. **They are n different numbers** (`zeros_on_circle_fall_in_order`): the cosine falls all the way from 0 to π (page
     9.2.5.4.12), so each shadow is shorter than the last, by at least 27/(64n³).
  2. **There are no others** (`every_zero_is_listed_on_circle`): Tₙ is a polynomial of degree n, so dividing out n zeros
     that stand apart leaves only its leading coefficient, and Tₙ(x) = 2ⁿ⁻¹·∏(x − zⱼ). When that is 0, some x − zⱼ is 0.
     Over the constructive reals a product can be 0 without telling which factor is, so this last step needs the gap: x can be
     near at most one zⱼ, the other factors are apart from 0, and dividing them out leaves x = zⱼ.

  Known: the zeros cos((2j + 1)π/(2n)) and the factor theorem. Mathlib: `Polynomial.Chebyshev.roots_T_real`. Ours: the proof over
  the constructive reals, which finds which zero x is.
-/
import FusedAlgebra.Topics.Lean_7_2_12__ZerosOnTheCircle
import FusedAlgebra.Foundations.Lean_9_2_5_4_12__CosineFalls
import FusedAlgebra.Foundations.Lean_9_2_5_1__InvariantDerivative
import FusedAlgebra.Foundations.Lean_9_2_5_4_54__ComplexFromConstructiveReals

namespace ChebyshevCircle

open CircleOp Dynamics Lean.Grind Moves

/-! ## 1. A polynomial with enough zeros is a product -/

section Polynomials
variable {R : Type} [CommRing R]

open Moves.InvariantDerivative (evaluatePolynomial)

/-- The coefficient of the highest power in a list of coefficients [c₀, c₁, …]: its last entry, and 0 for the empty list. -/
def leadingCoefficient : List R → R
  | [] => 0
  | [c] => c
  | _ :: c :: p => leadingCoefficient (c :: p)

/-- **Dividing out a point**: the coefficients of (p(x) − p(z))/(x − z). Standard terms: synthetic division, Horner's rule kept
    line by line. -/
def divideOutPoint (z : R) : List R → List R
  | [] => []
  | [_] => []
  | _ :: c :: p => evaluatePolynomial (c :: p) z :: divideOutPoint z (c :: p)

/-- p(x) = p(z) + (x − z)·(what is left after dividing z out). -/
theorem evaluatePolynomial_eq_add_sub_mul (x z : R) : ∀ p : List R,
    evaluatePolynomial p x = evaluatePolynomial p z + (x - z) * evaluatePolynomial (divideOutPoint z p) x
  | [] => by show (0 : R) = 0 + (x - z) * 0; constructive_ring
  | [c] => by show c + x * 0 = c + z * 0 + (x - z) * 0; constructive_ring
  | b :: c :: p => by
    show b + x * evaluatePolynomial (c :: p) x = b + z * evaluatePolynomial (c :: p) z +
      (x - z) * (evaluatePolynomial (c :: p) z + x * evaluatePolynomial (divideOutPoint z (c :: p)) x)
    rw [evaluatePolynomial_eq_add_sub_mul x z (c :: p)]; constructive_ring

theorem length_divideOutPoint (z c : R) : ∀ p : List R, (divideOutPoint z (c :: p)).length = p.length
  | [] => rfl
  | b :: p => congrArg (· + 1) (length_divideOutPoint z b p)

theorem leadingCoefficient_divideOutPoint (z : R) : ∀ (p : List R) (b c : R),
    leadingCoefficient (divideOutPoint z (b :: c :: p)) = leadingCoefficient (b :: c :: p)
  | [], b, c => by show c + z * 0 = c; constructive_ring
  | d :: p, b, c => leadingCoefficient_divideOutPoint z p c d

/-- **A polynomial of degree n with n zeros, none of whose differences kills anything, is its leading coefficient times the
    product of the x − z.**
    Plain words: divide out one zero at a time; the others stay zeros of what is left.
    Formal: over a commutative ring, for a list of n zeros whose differences are not zero divisors. Standard terms: the factor
    theorem, used once per zero. -/
theorem evaluatePolynomial_eq_leadingCoefficient_mul_prodL (x : R) : ∀ (zeros p : List R),
    p.length = zeros.length + 1 → (∀ z ∈ zeros, evaluatePolynomial p z = 0) →
    zeros.Pairwise (fun z w => ∀ y, (w - z) * y = 0 → y = 0) →
    evaluatePolynomial p x = leadingCoefficient p * prodL (zeros.map fun z => x - z)
  | [], [c], _, _, _ => by show c + x * 0 = c * 1; constructive_ring
  | z :: zeros, b :: c :: p, size, vanish, apart => by
    obtain ⟨others, rest⟩ := List.pairwise_cons.mp apart
    have at_z := vanish z List.mem_cons_self
    have left : ∀ y, evaluatePolynomial (b :: c :: p) y = (y - z) * evaluatePolynomial (divideOutPoint z (b :: c :: p)) y := fun y => by
      rw [evaluatePolynomial_eq_add_sub_mul y z, at_z]; constructive_ring
    have ih := evaluatePolynomial_eq_leadingCoefficient_mul_prodL x zeros (divideOutPoint z (b :: c :: p))
      ((length_divideOutPoint z b (c :: p)).trans (Nat.succ.inj size))
      (fun w hw => others w hw _ ((left w).symm.trans (vanish w (List.mem_cons_of_mem _ hw)))) rest
    rw [left, ih, leadingCoefficient_divideOutPoint]
    show _ = _ * ((x - z) * prodL (zeros.map fun z => x - z)); constructive_ring

/-- p − q, coefficient by coefficient. -/
def coefficientDifference : List R → List R → List R
  | p, [] => p
  | [], c :: q => -c :: coefficientDifference [] q
  | b :: p, c :: q => (b - c) :: coefficientDifference p q

theorem evaluatePolynomial_coefficientDifference (x : R) : ∀ p q : List R,
    evaluatePolynomial (coefficientDifference p q) x = evaluatePolynomial p x - evaluatePolynomial q x
  | [], [] => by show (0 : R) = 0 - 0; constructive_ring
  | b :: p, [] => by show _ = _ - (0 : R); unfold coefficientDifference; constructive_ring
  | [], c :: q => by
    show -c + x * evaluatePolynomial (coefficientDifference [] q) x = 0 - (c + x * evaluatePolynomial q x)
    rw [evaluatePolynomial_coefficientDifference x [] q]; show -c + x * (0 - _) = _; constructive_ring
  | b :: p, c :: q => by
    show b - c + x * evaluatePolynomial (coefficientDifference p q) x = b + x * evaluatePolynomial p x - (c + x * evaluatePolynomial q x)
    rw [evaluatePolynomial_coefficientDifference x p q]; constructive_ring

/-- Taking away a shorter polynomial doesn't change the length. -/
theorem length_coefficientDifference : ∀ {p q : List R}, q.length < p.length → (coefficientDifference p q).length = p.length
  | _ :: _, [], _ => rfl
  | _ :: d :: p, _ :: q, shorter => congrArg (· + 1) (length_coefficientDifference (p := d :: p) (q := q) (Nat.lt_of_succ_lt_succ shorter))
  | [_], _ :: _, shorter => absurd (Nat.lt_of_succ_lt_succ shorter) (Nat.not_lt_zero _)
  | [], _, shorter => absurd shorter (Nat.not_lt_zero _)

/-- Taking away a shorter polynomial doesn't change the leading coefficient. -/
theorem leadingCoefficient_coefficientDifference : ∀ {p q : List R}, q.length < p.length →
    leadingCoefficient (coefficientDifference p q) = leadingCoefficient p
  | _ :: _, [], _ => rfl
  | b :: d :: p, c :: q, shorter => by
    have shorter := Nat.lt_of_succ_lt_succ shorter
    show leadingCoefficient ((b - c) :: coefficientDifference (d :: p) q) = leadingCoefficient (d :: p)
    rw [← leadingCoefficient_coefficientDifference shorter]
    match coefficientDifference (d :: p) q, length_coefficientDifference shorter with
    | _ :: _, _ => rfl
  | [_], _ :: _, shorter => absurd (Nat.lt_of_succ_lt_succ shorter) (Nat.not_lt_zero _)
  | [], _, shorter => absurd shorter (Nat.not_lt_zero _)

/-- The coefficients of Tₙ: T₀ = 1, T₁ = x and Tₙ₊₂ = 2x·Tₙ₊₁ − Tₙ. -/
def multipleAngleCoefficients : Nat → List R
  | 0 => [1]
  | 1 => [0, 1]
  | n + 2 => coefficientDifference (0 :: (multipleAngleCoefficients (n + 1)).map fun c => 2 * c) (multipleAngleCoefficients n)

theorem evaluatePolynomial_map_two_mul (x : R) : ∀ p : List R, evaluatePolynomial (p.map fun c => 2 * c) x = 2 * evaluatePolynomial p x
  | [] => by show (0 : R) = 2 * 0; constructive_ring
  | c :: p => by
    show 2 * c + x * evaluatePolynomial (p.map _) x = 2 * (c + x * evaluatePolynomial p x)
    rw [evaluatePolynomial_map_two_mul x p]; constructive_ring

theorem leadingCoefficient_map_two_mul : ∀ p : List R, leadingCoefficient (p.map fun c => 2 * c) = 2 * leadingCoefficient p
  | [] => by show (0 : R) = 2 * 0; constructive_ring
  | [_] => rfl
  | _ :: c :: p => leadingCoefficient_map_two_mul (c :: p)

theorem evaluatePolynomial_multipleAngleCoefficients (x : R) : ∀ n, evaluatePolynomial (multipleAngleCoefficients n) x = cheb x n
  | 0 => by show 1 + x * 0 = 1; constructive_ring
  | 1 => by show 0 + x * (1 + x * 0) = x; constructive_ring
  | n + 2 => by
    show evaluatePolynomial (coefficientDifference (0 :: (multipleAngleCoefficients (n + 1)).map _) (multipleAngleCoefficients n)) x =
      2 * x * cheb x (n + 1) - cheb x n
    rw [evaluatePolynomial_coefficientDifference, evaluatePolynomial_multipleAngleCoefficients x n]
    show 0 + x * evaluatePolynomial ((multipleAngleCoefficients (n + 1)).map _) x - _ = _
    rw [evaluatePolynomial_map_two_mul, evaluatePolynomial_multipleAngleCoefficients x (n + 1)]; constructive_ring

theorem length_multipleAngleCoefficients : ∀ n, (multipleAngleCoefficients (R := R) n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have long : (0 :: (multipleAngleCoefficients (R := R) (n + 1)).map fun c => 2 * c).length = n + 3 := by
      rw [List.length_cons, List.length_map, length_multipleAngleCoefficients (n + 1)]
    show (coefficientDifference _ _).length = _
    rw [length_coefficientDifference (by rw [long, length_multipleAngleCoefficients n]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _)), long]

/-- The leading coefficient of Tₙ₊₁ is 2ⁿ. -/
theorem leadingCoefficient_multipleAngleCoefficients : ∀ n, leadingCoefficient (multipleAngleCoefficients (R := R) (n + 1)) = 2 ^ n
  | 0 => (Semiring.pow_zero 2).symm
  | n + 1 => by
    have size : (multipleAngleCoefficients (R := R) (n + 1)).length = n + 2 := length_multipleAngleCoefficients (n + 1)
    have long : (0 :: (multipleAngleCoefficients (R := R) (n + 1)).map fun c => 2 * c).length = n + 3 := by
      rw [List.length_cons, List.length_map, size]
    show leadingCoefficient (coefficientDifference _ _) = _
    rw [leadingCoefficient_coefficientDifference (by rw [long, length_multipleAngleCoefficients n]; exact Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
    have drop : leadingCoefficient (0 :: (multipleAngleCoefficients (R := R) (n + 1)).map fun c => 2 * c) =
        leadingCoefficient ((multipleAngleCoefficients (R := R) (n + 1)).map fun c => 2 * c) := by
      match multipleAngleCoefficients (R := R) (n + 1), size with
      | _ :: _, _ => rfl
    rw [drop, leadingCoefficient_map_two_mul, leadingCoefficient_multipleAngleCoefficients n, Semiring.pow_succ]; constructive_ring

end Polynomials

/-! ## 2. When a product of numbers is 0, one of them is -/

section Numbers
open Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals Moves.Limits.ComplexFromConstructiveReals
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- A number at least a fraction c > 0 is apart from 0. -/
theorem apart_of_nonneg_sub {y : BracketConstructiveReal α} {c : α} (positive : 0 < c)
    (above : (NonnegPart.ofConstructiveReals (α := α)).nonneg (y - BracketConstructiveReal.ofQ c)) : Apart y := by
  induction y using BracketConstructiveReal.ind with
  | h Y =>
    have low : ofRat c ≤ Y := (NonnegPart.le_iff_nonneg _ _).2 above
    obtain ⟨n, hn⟩ := Y.narrows (c / 2) (by constructive_linarith)
    have : c ≤ Y.hi n := low n
    exact ⟨Y, n, rfl, .inl (by constructive_linarith)⟩

/-- A product of numbers that are all apart from 0 can be undone. -/
theorem exists_prodL_mul_eq_one : ∀ l : List (BracketConstructiveReal α), (∀ y ∈ l, Apart y) → ∃ w, prodL l * w = 1
  | [], _ => ⟨1, by show (1 : BracketConstructiveReal α) * 1 = 1; constructive_ring⟩
  | y :: l, h => by
    obtain ⟨v, hv⟩ := exists_mul_eq_one_of_apart (h y List.mem_cons_self)
    obtain ⟨w, hw⟩ := exists_prodL_mul_eq_one l fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨v * w, by
      calc y * prodL l * (v * w) = (y * v) * (prodL l * w) := by constructive_ring
        _ = 1 := by rw [hv, hw]; constructive_ring⟩

theorem eq_zero_of_mul_eq_zero_of_apart {y z : BracketConstructiveReal α} (apart : Apart y) (product : y * z = 0) : z = 0 := by
  obtain ⟨v, hv⟩ := exists_mul_eq_one_of_apart apart
  calc z = (y * v) * z := by rw [hv]; constructive_ring
    _ = (y * z) * v := by constructive_ring
    _ = 0 := by rw [product]; constructive_ring

/-- **When (x − z₁)(x − z₂)⋯ is 0 and the z's stand apart, x is one of them, and the proof says which.**
    Plain words: look at x closely enough and it can be near at most one of the z's; the other factors aren't 0, so that one is.
    Formal: for a list falling by at least a fraction δ > 0 between any two of its entries. Over the constructive reals a product
    can be 0 without telling which factor is, so the gap is needed. Standard terms: a product of factors, all but at most one of
    them apart from zero (Bishop). -/
theorem mem_of_prodL_sub_eq_zero {δ : α} (positive : 0 < δ) (x : BracketConstructiveReal α) : ∀ zeros : List (BracketConstructiveReal α),
    zeros.Pairwise (fun z w => (NonnegPart.ofConstructiveReals (α := α)).nonneg (z - w - BracketConstructiveReal.ofQ δ)) →
    prodL (zeros.map fun z => x - z) = 0 → x ∈ zeros
  | [], _, h => by
    have one_zero : ofRat (1 : α) ≈ ofRat 0 := BracketConstructiveReal.exact h
    have : (1 : α) ≤ 0 := one_zero.1 0
    exact absurd this (by constructive_linarith)
  | z :: zeros, falls, h => by
    obtain ⟨below, rest⟩ := List.pairwise_cons.mp falls
    have h : (x - z) * prodL (zeros.map fun w => x - w) = 0 := h
    have onwards : Apart (x - z) → x ∈ z :: zeros := fun apart =>
      List.mem_cons_of_mem _ (mem_of_prodL_sub_eq_zero positive x zeros rest (eq_zero_of_mul_eq_zero_of_apart apart h))
    obtain ⟨W, hW⟩ : ∃ W, BracketConstructiveReal.mk W = x - z := by
      generalize x - z = y; induction y using BracketConstructiveReal.ind with | h Y => exact ⟨Y, rfl⟩
    obtain ⟨n, hn⟩ := W.narrows (δ / 2) (by constructive_linarith)
    letI := OrderedFieldFacts.decLtOfDecLE (α := α)
    by_cases right : 0 < W.lo n
    · exact onwards ⟨W, n, hW, .inl right⟩
    by_cases left : W.hi n < 0
    · exact onwards ⟨W, n, hW, .inr left⟩
    -- x is within δ/2 of z, so it is at least δ/2 above every other zero
    have near : (NonnegPart.ofConstructiveReals (α := α)).nonneg (x - z - BracketConstructiveReal.ofQ (-(δ / 2))) := by
      rw [← hW]
      refine (NonnegPart.le_iff_nonneg (ofRat (-(δ / 2))) W).1 (yield_lower_bound_of_limit_by_every_upper_bracket_end _ _ fun m => ?_)
      have := W.lo_le_hi_any n m
      have := OrderedFieldFacts.not_lt.mp left
      constructive_linarith
    have others : ∀ y ∈ zeros.map (fun w => x - w), Apart y := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      refine apart_of_nonneg_sub (c := δ / 2) (by constructive_linarith) ?_
      have sum := (NonnegPart.ofConstructiveReals (α := α)).add near (below w hw)
      have halves : BracketConstructiveReal.ofQ (δ / 2) = BracketConstructiveReal.ofQ (-(δ / 2)) + BracketConstructiveReal.ofQ δ := by
        rw [← BracketConstructiveReal.ofQ_add]; exact congrArg _ (by constructive_field)
      rw [halves]
      rwa [show x - w - (BracketConstructiveReal.ofQ (-(δ / 2)) + BracketConstructiveReal.ofQ δ) =
        x - z - BracketConstructiveReal.ofQ (-(δ / 2)) + (z - w - BracketConstructiveReal.ofQ δ) by constructive_ring]
    obtain ⟨v, hv⟩ := exists_prodL_mul_eq_one _ others
    have : x = z := by
      calc x = (x - z) * (prodL (zeros.map fun w => x - w) * v) + z := by rw [hv]; constructive_ring
        _ = ((x - z) * prodL (zeros.map fun w => x - w)) * v + z := by constructive_ring
        _ = z := by rw [h]; constructive_ring
    exact this ▸ List.mem_cons_self

end Numbers

/-! ## 3. The zeros of Tₙ, counted -/

private theorem three_div_eq_three_mul_one_div {K : Type} [Field K] (c : K) : 3 / c = 3 * (1 / c) := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv 1]; constructive_ring

section Count
open Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals Moves.Limits.CosOfNumber Moves.Limits.CosHalfPi
open Moves.Limits.CosineFalls Moves.Limits.ComplexFromConstructiveReals
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α] [OrderedFieldFacts.WholeCeiling α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- The angle (2j + 1)·(quarter turn)/n. -/
def zeroAngle (n j : Nat) : Bracket α := scale (1 / (n : α)) (times halfPi (2 * j + 1))

/-- **Zero number j of Tₙ**, the shadow of the angle (2j + 1)·(quarter turn)/n. Standard terms: a Chebyshev node,
    cos((2j + 1)π/(2n)). -/
def zeroShadow (n j : Nat) : BracketConstructiveReal α := BracketConstructiveReal.mk (cosOfNumber (zeroAngle n j))


/-- **The first n zeros stand apart**: each is below the ones before it by at least 27/(64n³).
    Plain words: evenly spaced points on a half circle have different shadows, each shorter than the last by an amount you can name.
    Formal: for i < j < n, cos((2j + 1)π/(2n)) + 27/(64n³) ≤ cos((2i + 1)π/(2n)), because the two angles are at least 3/n apart
    between 0 and π, where the cosine falls. -/
theorem zeros_on_circle_fall_in_order {n i j : Nat} (before : i < j) (within : j < n) :
    (NonnegPart.ofConstructiveReals (α := α)).nonneg (zeroShadow n i - zeroShadow n j -
      BracketConstructiveReal.ofQ (3 / (n : α) * (3 / (n : α)) * (3 / (n : α)) / 64)) := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt before
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt within
  obtain ⟨n, hn⟩ : ∃ n, n = i + d + 1 + e + 1 := ⟨_, rfl⟩
  rw [← hn]
  have n_pos : 0 < (n : α) := OrderedFieldFacts.natCast_pos.mpr (hn ▸ Nat.succ_pos _)
  obtain ⟨h, hh⟩ : ∃ h, h = BracketConstructiveReal.mk (halfPi (α := α)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = BracketConstructiveReal.ofQ (1 / (n : α)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Nat → BracketConstructiveReal α, ∀ k, c k = BracketConstructiveReal.ofQ (k : α) := ⟨_, fun _ => rfl⟩
  have succ : ∀ k, c (k + 1) = c k + 1 := fun k => by rw [hc, hc, Semiring.natCast_succ, BracketConstructiveReal.ofQ_add]; rfl
  have plus : ∀ k m, c (k + m) = c k + c m := fun k m => by rw [hc, hc, hc, OrderedFieldFacts.natCast_add, BracketConstructiveReal.ofQ_add]
  have Pc : ∀ k, P.nonneg (c k) := fun k => hc k ▸ ⟨ofRat _, rfl, fun _ => OrderedFieldFacts.natCast_nonneg⟩
  have Pu : P.nonneg u := hu ▸ ⟨ofRat _, rfl, fun _ => OrderedFieldFacts.le_of_lt (OrderedFieldFacts.one_div_pos n_pos)⟩
  have whole : u * c n = 1 := by
    rw [hu, hc, ← BracketConstructiveReal.ofQ_mul]
    exact congrArg BracketConstructiveReal.ofQ ((OrderedFieldFacts.mul_comm _ _).trans (OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt n_pos)))
  have angle : ∀ k, BracketConstructiveReal.mk (zeroAngle (α := α) n k) = u * ((c k + c k + 1) * h) := fun k => by
    unfold zeroAngle
    rw [mk_scale, mk_times, ← hu, ← hh, ← hc, succ, show 2 * k = k + k from Nat.two_mul k, plus]
  -- a quarter turn is at least 3/2
  have half_turn : BracketConstructiveReal.mk (pi (α := α)) = h + h := hh ▸ BracketConstructiveReal.sound pi_equal_halfPi_add_halfPi
  have three : BracketConstructiveReal.ofQ (3 : α) = 3 := rfl
  obtain ⟨t, ht⟩ : ∃ t, t = BracketConstructiveReal.ofQ (3 / 2 : α) := ⟨_, rfl⟩
  have tt : t + t = 3 := by rw [ht, ← BracketConstructiveReal.ofQ_add, ← three]; exact congrArg _ (by constructive_field)
  have Ph' : P.nonneg (h - t) := by
    have := (NonnegPart.le_iff_nonneg _ _).1 (le_trans (x := ofRat (3 : α)) (y := ofRat (31415 / 10000 : α)) (fun _ => (by constructive_linarith : (3 : α) ≤ 31415 / 10000)) pi_four_places.1)
    rw [half_turn, show BracketConstructiveReal.mk (ofRat (3 : α)) = t + t from tt.symm] at this
    exact P.nonneg_of_two NonnegPart.half_add_half (by rwa [show h - t + (h - t) = h + h - (t + t) by constructive_ring])
  have Pt : P.nonneg t := ht ▸ ⟨ofRat _, rfl, fun _ => (by constructive_linarith : (0 : α) ≤ 3 / 2)⟩
  have Ph : P.nonneg h := by have := P.add Ph' Pt; rwa [show h - t + t = h by constructive_ring] at this
  have share : BracketConstructiveReal.ofQ (3 / (n : α)) = u * (t + t) := by
    rw [tt, hu, ← three, ← BracketConstructiveReal.ofQ_mul]; exact congrArg _ ((three_div_eq_three_mul_one_div _).trans (OrderedFieldFacts.mul_comm _ _))
  have falls := (NonnegPart.le_iff_nonneg _ _).1 (cosine_falls_from_zero_to_half_turn (A := zeroAngle n i) (B := zeroAngle n (i + d + 1)) (q := 3 / (n : α))
    (by have := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.one_div_pos n_pos); rw [three_div_eq_three_mul_one_div]; constructive_linarith)
    ((NonnegPart.le_iff_nonneg _ _).2 (by
      show P.nonneg (_ - 0)
      rw [angle, show u * ((c i + c i + 1) * h) - 0 = u * ((c i + c i + 1) * h) by constructive_ring]
      exact P.mul Pu (P.mul (P.add (P.add (Pc i) (Pc i)) P.one) Ph)))
    ((NonnegPart.le_iff_nonneg _ _).2 (by
      show P.nonneg (_ - (BracketConstructiveReal.mk (zeroAngle n i) + BracketConstructiveReal.ofQ (3 / (n : α))))
      rw [angle, angle, share, succ, plus]
      rw [show u * ((c i + c d + 1 + (c i + c d + 1) + 1) * h) - (u * ((c i + c i + 1) * h) + u * (t + t)) =
        u * ((h - t) + (h - t) + (c d + c d) * h) by constructive_ring]
      exact P.mul Pu (P.add (P.add Ph' Ph') (P.mul (P.add (Pc d) (Pc d)) Ph))))
    ((NonnegPart.le_iff_nonneg _ _).2 (by
      rw [angle, half_turn]
      have : h + h - u * ((c (i + d + 1) + c (i + d + 1) + 1) * h) = u * ((c e + c e + 1) * h) := by
        have cn : c n = c (i + d + 1) + c e + 1 := by rw [hn, succ, plus]
        calc h + h - u * ((c (i + d + 1) + c (i + d + 1) + 1) * h)
            = (u * c n) * (h + h) - u * ((c (i + d + 1) + c (i + d + 1) + 1) * h) := by rw [whole]; constructive_ring
          _ = _ := by rw [cn]; constructive_ring
      rw [this]
      exact P.mul Pu (P.mul (P.add (P.add (Pc e) (Pc e)) P.one) Ph))))
  show P.nonneg _
  have same : ∀ x y z : BracketConstructiveReal α, x - (y + z) = x - y - z := fun x y z => by constructive_ring
  exact same _ _ _ ▸ falls

/-- **Tₙ has exactly n zeros: these n, and no others.** A number x with Tₙ(x) = 0 is one of the n listed zeros, and the proof finds
    which one. With `cheb_zeros_listed` (each is a zero) and `zeros_on_circle_fall_in_order` (they are n different numbers) the count
    is exact.
    Plain words: the n shadows are all the zeros there are.
    Formal: for n ≥ 1 and a constructive real x, Tₙ(x) = 0 gives j < n with x = cos((2j + 1)π/(2n)). Standard terms: the roots of
    the Chebyshev polynomial of the first kind (Mathlib `Polynomial.Chebyshev.roots_T_real`). -/
theorem every_zero_is_listed_on_circle {n : Nat} (positive : 0 < n) {x : BracketConstructiveReal α} (zero : cheb x n = 0) :
    ∃ j, j < n ∧ x = zeroShadow n j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos positive).symm⟩
  let gap : α := 3 / ((m + 1 : Nat) : α) * (3 / ((m + 1 : Nat) : α)) * (3 / ((m + 1 : Nat) : α)) / 64
  have gap_pos : 0 < gap := by
    have n_pos : 0 < ((m + 1 : Nat) : α) := OrderedFieldFacts.natCast_pos.mpr positive
    have a : 0 < 3 / ((m + 1 : Nat) : α) := by
      have := OrderedFieldFacts.one_div_pos n_pos
      rw [three_div_eq_three_mul_one_div]; constructive_linarith
    have := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos a a) a
    show 0 < _ / 64
    constructive_linarith
  have falls : ((List.range (m + 1)).map (zeroShadow (α := α) (m + 1))).Pairwise
      (fun z w => (NonnegPart.ofConstructiveReals (α := α)).nonneg (z - w - BracketConstructiveReal.ofQ gap)) :=
    List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun _ hj before => zeros_on_circle_fall_in_order before (List.mem_range.mp hj)) (WholeNumberFacts.pairwise_lt_range _))
  have product := evaluatePolynomial_eq_leadingCoefficient_mul_prodL x ((List.range (m + 1)).map (zeroShadow (α := α) (m + 1)))
    (multipleAngleCoefficients (m + 1)) (by rw [length_multipleAngleCoefficients, List.length_map, List.length_range])
    (fun z hz => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
      rw [evaluatePolynomial_multipleAngleCoefficients]; exact cheb_zeros_listed positive j)
    (falls.imp fun {z w} apart y product => eq_zero_of_mul_eq_zero_of_apart (apart_of_nonneg_sub gap_pos apart) (by
      calc (z - w) * y = -((w - z) * y) := by constructive_ring
        _ = 0 := by rw [product]; constructive_ring))
  rw [evaluatePolynomial_multipleAngleCoefficients, zero, leadingCoefficient_multipleAngleCoefficients] at product
  have two_apart : Apart (2 : BracketConstructiveReal α) := ⟨ofRat 2, 0, rfl, .inl (by show (0 : α) < 2; constructive_linarith)⟩
  have halve : ∀ (k : Nat) (y : BracketConstructiveReal α), 2 ^ k * y = 0 → y = 0 := by
    intro k; induction k with
    | zero => intro y h; rwa [Semiring.pow_zero, Semiring.one_mul] at h
    | succ k ih =>
      intro y h
      refine eq_zero_of_mul_eq_zero_of_apart two_apart (ih _ ?_)
      rw [← h, Semiring.pow_succ]; constructive_ring
  have found := mem_of_prodL_sub_eq_zero gap_pos x _ falls (halve m _ product.symm)
  obtain ⟨j, hj, e⟩ := List.mem_map.mp found
  exact ⟨j, List.mem_range.mp hj, e.symm⟩

end Count
end ChebyshevCircle
