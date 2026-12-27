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

  Both general steps have their own files: dividing out a zero (page 9.2.5.1) and a product of factors that stand apart (page
  9.2.5.4.54).

  Known: the zeros cos((2j + 1)π/(2n)) and the factor theorem. Mathlib: `Polynomial.Chebyshev.roots_T_real`. Ours: the proof over
  the constructive reals, which finds which zero x is.
-/
import FusedAlgebra.Topics.Lean_7_2_12__ZerosOnTheCircle
import FusedAlgebra.Foundations.Lean_9_2_5_4_12__CosineFalls
import FusedAlgebra.Foundations.Lean_9_2_5_1__DividingOutAPoint
import FusedAlgebra.Foundations.Lean_9_2_5_4_54__ApartFromZero

namespace ChebyshevCircle

open CircleOp Dynamics Lean.Grind Moves

/-! ## 1. The coefficients of Tₙ -/

section Polynomials
variable {R : Type} [CommRing R]

open Moves.InvariantDerivative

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

/-! ## 2. The zeros of Tₙ, counted -/

section Count
open Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals Moves.Limits.CosOfNumber Moves.Limits.CosHalfPi
open Moves.Limits.CosineFalls Moves.Limits.ComplexFromConstructiveReals Moves.InvariantDerivative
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
  obtain ⟨c, hc⟩ : ∃ c : Nat → BracketConstructiveReal α, ∀ j, c j = BracketConstructiveReal.ofQ (j : α) := ⟨_, fun _ => rfl⟩
  have succ : ∀ j, c (j + 1) = c j + 1 := fun j => by rw [hc, hc, Semiring.natCast_succ, BracketConstructiveReal.ofQ_add]; rfl
  have plus : ∀ j m, c (j + m) = c j + c m := fun j m => by rw [hc, hc, hc, OrderedFieldFacts.natCast_add, BracketConstructiveReal.ofQ_add]
  have Pc : ∀ j, P.nonneg (c j) := fun j => hc j ▸ ⟨ofRat _, rfl, fun _ => OrderedFieldFacts.natCast_nonneg⟩
  have Pu : P.nonneg u := hu ▸ ⟨ofRat _, rfl, fun _ => OrderedFieldFacts.le_of_lt (OrderedFieldFacts.one_div_pos n_pos)⟩
  have whole : u * c n = 1 := by
    rw [hu, hc, ← BracketConstructiveReal.ofQ_mul]
    exact congrArg BracketConstructiveReal.ofQ ((OrderedFieldFacts.mul_comm _ _).trans (OrderedFieldFacts.mul_one_div_cancel (OrderedFieldFacts.ne_of_gt n_pos)))
  have angle : ∀ j, BracketConstructiveReal.mk (zeroAngle (α := α) n j) = u * ((c j + c j + 1) * h) := fun j => by
    unfold zeroAngle
    rw [BracketConstructiveReal.mk_scale, mk_times, ← hu, ← hh, ← hc, succ, show 2 * j = j + j from Nat.two_mul j, plus]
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
    rw [tt, hu, ← three, ← BracketConstructiveReal.ofQ_mul]; exact congrArg _ ((OrderedFieldFacts.div_eq_mul_one_div _ _).trans (OrderedFieldFacts.mul_comm _ _))
  have falls := (NonnegPart.le_iff_nonneg _ _).1 (cosine_falls_from_zero_to_half_turn (A := zeroAngle n i) (B := zeroAngle n (i + d + 1)) (q := 3 / (n : α))
    (by have := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.one_div_pos n_pos); rw [OrderedFieldFacts.div_eq_mul_one_div]; constructive_linarith)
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
      rw [OrderedFieldFacts.div_eq_mul_one_div]; constructive_linarith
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
  have halve : ∀ (i : Nat) (y : BracketConstructiveReal α), 2 ^ i * y = 0 → y = 0 := by
    intro i; induction i with
    | zero => intro y h; rwa [Semiring.pow_zero, Semiring.one_mul] at h
    | succ i ih =>
      intro y h
      refine eq_zero_of_mul_eq_zero_of_apart two_apart (ih _ ?_)
      rw [← h, Semiring.pow_succ]; constructive_ring
  have found := mem_of_prodL_sub_eq_zero gap_pos x _ falls (halve m _ product.symm)
  obtain ⟨j, hj, e⟩ := List.mem_map.mp found
  exact ⟨j, List.mem_range.mp hj, e.symm⟩

end Count
end ChebyshevCircle
