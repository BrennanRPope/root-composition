/-
  FusedAlgebra.Topics.Lean_7_4_2__ChangeOfCoordinates: one cubic curve, many equations (tree 7.4.2)

  Slide, tilt and rescale the plane, and a long-form cubic (Lean_7_4_2__LongFormCubicCurve) keeps its shape while its five
  coefficients change. This file has the rules for the change, with no division: each rule multiplies the new coefficient by its
  power of the scale u. Two combinations only get rescaled, u⁴c₄' = c₄ and u¹²Δ' = Δ, and one short argument follows from them:
  an equation whose Δ and c₄ share nothing has the smallest discriminant of all the equations of its curve. Page 6.5.2 uses it for
  the Frey curve.

  Why the argument needs no list of primes: write u = m/n in lowest terms. Then n⁴c₄ = m⁴c₄' and n¹²Δ = m¹²Δ', so m divides n¹²·(p·Δ
  + q·c₄) = n¹². It shares nothing with n, so m divides 1, and Δ' is a twelfth power times Δ.

  Known mathematics: Silverman, The Arithmetic of Elliptic Curves, Table III.1.2 (the rules) and Remark VII.1.1 (an equation is
  smallest at a prime that doesn't divide both Δ and c₄). Mathlib: `WeierstrassCurve.VariableChange` (`variableChange_c₄`,
  `variableChange_Δ`) and `WeierstrassCurve.IsMinimal`. New here: only the form, one statement for all primes at once.
  Core Lean only, no `sorry`, no choice.
-/
import FusedAlgebra.Topics.Lean_7_4_2__LongFormCubicCurve
import FusedAlgebra.Foundations.Lean_9_2_5_3_7__GolfBezout

namespace LongFormCubicCurve
open Lean.Grind

section Coordinates
variable {R : Type} [CommRing R]

/-- **The same cubic in other coordinates**: W' is W after x = u²x' + r, y = u³y' + s·u²x' + t. Where u has no inverse the rules can
    hold for a curve that isn't the same; the facts below say where that matters.
    Plain words: slide, tilt and rescale the plane, and the curve's equation gets new coefficients; these are the five rules for them.
    Formal: the coefficient table of an admissible change of variables. No division: each rule multiplies the new coefficient by its
    power of u. Standard terms: Silverman, The Arithmetic of Elliptic Curves, Table III.1.2 (Mathlib `WeierstrassCurve.VariableChange`). -/
structure ChangeOfCoordinates (W W' : LongFormCubicCurve R) (u r s t : R) : Prop where
  first : u * W'.a₁ = W.a₁ + 2 * s
  second : u ^ 2 * W'.a₂ = W.a₂ - s * W.a₁ + 3 * r - s * s
  third : u ^ 3 * W'.a₃ = W.a₃ + r * W.a₁ + 2 * t
  fourth : u ^ 4 * W'.a₄ = W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * (r * r) - 2 * (s * t)
  sixth : u ^ 6 * W'.a₆ = W.a₆ + r * W.a₄ + r * r * W.a₂ + r * r * r - t * W.a₃ - t * t - r * t * W.a₁

namespace ChangeOfCoordinates
variable {W W' : LongFormCubicCurve R} {u r s t : R} (C : ChangeOfCoordinates W W' u r s t)
include C

/-- **The rules are the substitution**: put x = u²X + r and y = u³Y + s·u²X + t into the equation of W, and out comes u⁶ times the
    equation of W' in X and Y. So where u has an inverse, a point is on one exactly when it is on the other. -/
theorem equation_in_new_coordinates_equal_power_times_new_equation (X Y : R) :
    (u ^ 3 * Y + s * (u ^ 2 * X) + t) * (u ^ 3 * Y + s * (u ^ 2 * X) + t) +
        W.a₁ * (u ^ 2 * X + r) * (u ^ 3 * Y + s * (u ^ 2 * X) + t) + W.a₃ * (u ^ 3 * Y + s * (u ^ 2 * X) + t) -
        ((u ^ 2 * X + r) * (u ^ 2 * X + r) * (u ^ 2 * X + r) + W.a₂ * ((u ^ 2 * X + r) * (u ^ 2 * X + r)) +
          W.a₄ * (u ^ 2 * X + r) + W.a₆) =
      u ^ 6 * (Y * Y + W'.a₁ * X * Y + W'.a₃ * Y - (X * X * X + W'.a₂ * (X * X) + W'.a₄ * X + W'.a₆)) := by
  symm
  calc _ = u ^ 6 * (Y * Y) + u ^ 5 * X * Y * (u * W'.a₁) + u ^ 3 * Y * (u ^ 3 * W'.a₃) - (u ^ 6 * (X * X * X) +
          u ^ 4 * (X * X) * (u ^ 2 * W'.a₂) + u ^ 2 * X * (u ^ 4 * W'.a₄) + u ^ 6 * W'.a₆) := by constructive_ring
    _ = _ := by rw [C.first, C.second, C.third, C.fourth, C.sixth]; constructive_ring

/-- The b's of the new equation: u²b₂' = b₂ + 12r, and so on. -/
theorem b₂_eq : u ^ 2 * W'.b₂ = W.b₂ + 12 * r := by
  unfold b₂
  calc u ^ 2 * (W'.a₁ * W'.a₁ + 4 * W'.a₂) = (u * W'.a₁) * (u * W'.a₁) + 4 * (u ^ 2 * W'.a₂) := by constructive_ring
    _ = _ := by rw [C.first, C.second]; constructive_ring

theorem b₄_eq : u ^ 4 * W'.b₄ = W.b₄ + r * W.b₂ + 6 * (r * r) := by
  unfold b₄ b₂
  calc u ^ 4 * (2 * W'.a₄ + W'.a₁ * W'.a₃) = 2 * (u ^ 4 * W'.a₄) + (u * W'.a₁) * (u ^ 3 * W'.a₃) := by constructive_ring
    _ = _ := by rw [C.first, C.third, C.fourth]; constructive_ring

theorem b₆_eq : u ^ 6 * W'.b₆ = W.b₆ + 2 * r * W.b₄ + r * r * W.b₂ + 4 * (r * r * r) := by
  unfold b₆ b₄ b₂
  calc u ^ 6 * (W'.a₃ * W'.a₃ + 4 * W'.a₆) = (u ^ 3 * W'.a₃) * (u ^ 3 * W'.a₃) + 4 * (u ^ 6 * W'.a₆) := by constructive_ring
    _ = _ := by rw [C.third, C.sixth]; constructive_ring

theorem b₈_eq : u ^ 8 * W'.b₈ = W.b₈ + 3 * r * W.b₆ + 3 * (r * r) * W.b₄ + r * r * r * W.b₂ + 3 * (r * r * r * r) := by
  unfold b₈ b₆ b₄ b₂
  calc u ^ 8 * (W'.a₁ * W'.a₁ * W'.a₆ + 4 * W'.a₂ * W'.a₆ - W'.a₁ * W'.a₃ * W'.a₄ + W'.a₂ * W'.a₃ * W'.a₃ - W'.a₄ * W'.a₄)
      = (u * W'.a₁) * (u * W'.a₁) * (u ^ 6 * W'.a₆) + 4 * (u ^ 2 * W'.a₂) * (u ^ 6 * W'.a₆) -
          (u * W'.a₁) * (u ^ 3 * W'.a₃) * (u ^ 4 * W'.a₄) + (u ^ 2 * W'.a₂) * (u ^ 3 * W'.a₃) * (u ^ 3 * W'.a₃) -
          (u ^ 4 * W'.a₄) * (u ^ 4 * W'.a₄) := by constructive_ring
    _ = _ := by rw [C.first, C.second, C.third, C.fourth, C.sixth]; constructive_ring

/-- **The fourth invariant, c₄, only gets rescaled**: u⁴c₄' = c₄. -/
theorem fourth_power_of_scale_times_fourth_invariant_equal_original_fourth_invariant : u ^ 4 * W'.c₄ = W.c₄ := by
  unfold c₄
  calc u ^ 4 * (W'.b₂ * W'.b₂ - 24 * W'.b₄) = (u ^ 2 * W'.b₂) * (u ^ 2 * W'.b₂) - 24 * (u ^ 4 * W'.b₄) := by constructive_ring
    _ = _ := by rw [C.b₂_eq, C.b₄_eq]; constructive_ring

/-- **So does the discriminant**: u¹²Δ' = Δ. -/
theorem twelfth_power_of_scale_times_discriminant_equal_original_discriminant : u ^ 12 * W'.discriminant = W.discriminant := by
  unfold discriminant
  calc u ^ 12 * (-(W'.b₂ * W'.b₂ * W'.b₈) - 8 * (W'.b₄ * W'.b₄ * W'.b₄) - 27 * (W'.b₆ * W'.b₆) + 9 * W'.b₂ * W'.b₄ * W'.b₆)
      = -((u ^ 2 * W'.b₂) * (u ^ 2 * W'.b₂) * (u ^ 8 * W'.b₈)) - 8 * ((u ^ 4 * W'.b₄) * (u ^ 4 * W'.b₄) * (u ^ 4 * W'.b₄)) -
          27 * ((u ^ 6 * W'.b₆) * (u ^ 6 * W'.b₆)) + 9 * (u ^ 2 * W'.b₂) * (u ^ 4 * W'.b₄) * (u ^ 6 * W'.b₆) := by constructive_ring
    _ = _ := by
      rw [C.b₂_eq, C.b₄_eq, C.b₆_eq, C.b₈_eq]; unfold b₂ b₄ b₆ b₈; constructive_ring

end ChangeOfCoordinates

/-- **When Δ and c₄ share nothing, Δ is as small as it gets**, over any commutative ring: with the scale m/n in lowest terms, m has
    an undo and the other discriminant is a twelfth power times this one. Over a ring with one prime it says the equation is smallest
    at that prime (Mathlib `WeierstrassCurve.IsMinimal`). -/
theorem exists_discriminant_eq_pow_mul_discriminant {W W' : LongFormCubicCurve R} {p q m n x y : R} (invariants_share_no_factor : p * W.discriminant + q * W.c₄ = 1)
    (scale_terms_share_no_factor : x * m + y * n = 1) (fourth_powers : n ^ 4 * W.c₄ = m ^ 4 * W'.c₄)
    (twelfth_powers : n ^ 12 * W.discriminant = m ^ 12 * W'.discriminant) :
    ∃ v, m * v = 1 ∧ W'.discriminant = (n * v) ^ 12 * W.discriminant := by
  -- m divides n¹², and shares nothing with n, so m has an undo
  have divides : n ^ 12 = m * (p * m ^ 11 * W'.discriminant + q * n ^ 8 * m ^ 3 * W'.c₄) := by
    calc n ^ 12 = p * (n ^ 12 * W.discriminant) + q * n ^ 8 * (n ^ 4 * W.c₄) := by
          calc n ^ 12 = n ^ 12 * (p * W.discriminant + q * W.c₄) := by rw [invariants_share_no_factor]; constructive_ring
            _ = _ := by constructive_ring
      _ = _ := by rw [fourth_powers, twelfth_powers]; constructive_ring
  have unit : ∃ v, m * v = 1 := by
    have rest : y * n = 1 - x * m := by rw [← scale_terms_share_no_factor]; constructive_ring
    refine ⟨x * ((1 + y * n) * (1 + (y * n) ^ 2) * (1 + (y * n) ^ 4 + (y * n) ^ 8)) +
      y ^ 12 * (p * m ^ 11 * W'.discriminant + q * n ^ 8 * m ^ 3 * W'.c₄), ?_⟩
    calc m * (x * ((1 + y * n) * (1 + (y * n) ^ 2) * (1 + (y * n) ^ 4 + (y * n) ^ 8)) +
          y ^ 12 * (p * m ^ 11 * W'.discriminant + q * n ^ 8 * m ^ 3 * W'.c₄))
        = (1 - (1 - x * m)) * ((1 + y * n) * (1 + (y * n) ^ 2) * (1 + (y * n) ^ 4 + (y * n) ^ 8)) +
          y ^ 12 * (m * (p * m ^ 11 * W'.discriminant + q * n ^ 8 * m ^ 3 * W'.c₄)) := by constructive_ring
      _ = 1 := by rw [← divides, ← rest]; constructive_ring
  obtain ⟨v, hv⟩ := unit
  refine ⟨v, hv, ?_⟩
  calc W'.discriminant = (m * v) ^ 12 * W'.discriminant := by rw [hv]; constructive_ring
    _ = v ^ 12 * (m ^ 12 * W'.discriminant) := by constructive_ring
    _ = (n * v) ^ 12 * W.discriminant := by rw [← twelfth_powers]; constructive_ring

/-- **The same equation over another number system**: read the five coefficients there. Standard terms: base change. -/
theorem map_c₄_eq_and_map_discriminant_eq {S : Type} [CommRing S] {φ : R → S} (keeps_add : ∀ a b, φ (a + b) = φ a + φ b) (keeps_mul : ∀ a b, φ (a * b) = φ a * φ b)
    (keeps_one : φ 1 = 1) (W : LongFormCubicCurve R) :
    (W.map φ).c₄ = φ W.c₄ ∧ (W.map φ).discriminant = φ W.discriminant := by
  have zero : φ 0 = 0 := by
    calc φ 0 = φ (0 + 0) - φ 0 := by rw [keeps_add]; constructive_ring
      _ = 0 := by rw [Semiring.add_zero]; constructive_ring
  have neg : ∀ a, φ (-a) = -φ a := fun a => by
    calc φ (-a) = φ (-a + a) - φ a := by rw [keeps_add]; constructive_ring
      _ = -φ a := by rw [show -a + a = 0 by constructive_ring, zero]; constructive_ring
  have sub : ∀ a b, φ (a - b) = φ a - φ b := fun a b => by
    rw [show a - b = a + -b by constructive_ring, keeps_add, neg]; constructive_ring
  have number : ∀ n : Nat, φ (OfNat.ofNat n) = OfNat.ofNat n := by
    intro n; induction n with
    | zero => exact zero
    | succ n ih => rw [Semiring.ofNat_succ, keeps_add, ih, keeps_one, ← Semiring.ofNat_succ]
  constructor
  · unfold c₄ b₂ b₄ map; dsimp only
    simp only [sub, keeps_add, keeps_mul, number]
  · unfold discriminant b₂ b₄ b₆ b₈ map; dsimp only
    simp only [sub, neg, keeps_add, keeps_mul, number]

end Coordinates

open Moves

/-- **An equation whose Δ and c₄ share no factor has the smallest discriminant of all the equations of its curve.** For any other
    whole-number equation of the same curve, however it is slid, tilted and rescaled by fractions, the scale is one over a whole
    number d and Δ' = d¹²Δ. All primes at once.
    Plain words: no change of coordinates can shrink the number that says where the curve pinches.
    Formal: gcd(Δ, c₄) = 1 gives d with u·d = 1 and Δ' = d¹²·Δ. Standard terms: a global minimal Weierstrass equation. -/
theorem discriminant_is_smallest_for_curve_when_invariants_share_no_factor {W W' : LongFormCubicCurve Int} (invariants_share_no_factor : Int.gcd W.discriminant W.c₄ = 1) {u r s t : Fraction}
    (same_curve : ChangeOfCoordinates (W.map Fraction.ofInt) (W'.map Fraction.ofInt) u r s t) :
    ∃ d : Int, u * Fraction.ofInt d = 1 ∧ W'.discriminant = d ^ 12 * W.discriminant := by
  have fraction_map := fun V : LongFormCubicCurve Int =>
    map_c₄_eq_and_map_discriminant_eq (φ := Fraction.ofInt) OrderedFieldFacts.intCast_add OrderedFieldFacts.intCast_mul rfl V
  obtain ⟨m, n, x, y, scale, lowest_terms⟩ := Fraction.exists_ofInt_mul_eq_ofInt_and_mul_add_mul_eq_one u
  -- u = m/n turns uⁱ·c' = c into mⁱ·c' = nⁱ·c, between whole numbers
  have clear : ∀ {i : Nat} {c c' : Int}, u ^ i * Fraction.ofInt c' = Fraction.ofInt c → n ^ i * c = m ^ i * c' := by
    intro i c c' h
    refine Fraction.intCast_inj (?_ : Fraction.ofInt _ = Fraction.ofInt _)
    have mul : ∀ a b, Fraction.ofInt (a * b) = Fraction.ofInt a * Fraction.ofInt b := OrderedFieldFacts.intCast_mul
    have pow : ∀ a i, Fraction.ofInt (a ^ i) = Fraction.ofInt a ^ i := Fraction.intCast_pow
    rw [mul, mul, pow, pow, ← h, ← scale, CommSemiring.mul_pow]; constructive_ring
  obtain ⟨p, q, e⟩ := ProofGolf.Bezout.bezout (a := W.discriminant) (b := W.c₄) (by
    refine Decidable.or_iff_not_imp_left.2 fun h h' => ?_
    rw [Decidable.not_not.mp h, h'] at invariants_share_no_factor; exact absurd invariants_share_no_factor (by decide))
  obtain ⟨v, mv, final⟩ := exists_discriminant_eq_pow_mul_discriminant (W := W) (W' := W') (p := p) (q := q) (by rw [Int.mul_comm p, Int.mul_comm q, e, invariants_share_no_factor]; rfl) lowest_terms
    (clear (by rw [← (fraction_map W).1, ← (fraction_map W').1]; exact same_curve.fourth_power_of_scale_times_fourth_invariant_equal_original_fourth_invariant))
    (clear (by rw [← (fraction_map W).2, ← (fraction_map W').2]; exact same_curve.twelfth_power_of_scale_times_discriminant_equal_original_discriminant))
  refine ⟨n * v, ?_, final⟩
  calc u * Fraction.ofInt (n * v) = Fraction.ofInt n * u * Fraction.ofInt v := by
        rw [show Fraction.ofInt (n * v) = Fraction.ofInt n * Fraction.ofInt v from OrderedFieldFacts.intCast_mul n v]; constructive_ring
    _ = Fraction.ofInt (m * v) := by rw [scale]; exact (OrderedFieldFacts.intCast_mul m v).symm
    _ = 1 := by rw [mv]; rfl

/-- So Δ divides the discriminant of every other whole-number equation of its curve. -/
theorem discriminant_dvd_discriminant {W W' : LongFormCubicCurve Int} (invariants_share_no_factor : Int.gcd W.discriminant W.c₄ = 1)
    {u r s t : Fraction} (same_curve : ChangeOfCoordinates (W.map Fraction.ofInt) (W'.map Fraction.ofInt) u r s t) :
    W.discriminant ∣ W'.discriminant := by
  obtain ⟨d, _, rescaled⟩ := discriminant_is_smallest_for_curve_when_invariants_share_no_factor invariants_share_no_factor same_curve
  exact ⟨d ^ 12, rescaled.trans (Int.mul_comm _ _)⟩
