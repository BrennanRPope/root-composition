/-
  Tests of Lean_7_4_2__ChangeOfCoordinates, on y² + y = x³ − x² (Δ = −11, c₄ = 16). How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_4_2__ChangeOfCoordinates

open LongFormCubicCurve Moves

/-- y² + y = x³ − x². -/
def small : LongFormCubicCurve Int := ⟨0, -1, 1, 0, 0⟩

/-- The same curve with the plane doubled: x = X/4, y = Y/8, so y² + 8y = x³ − 4x². -/
def doubled : LongFormCubicCurve Int := ⟨0, -4, 8, 0, 0⟩

-- b₂ = −4, b₄ = 0, b₆ = 1, b₈ = −1, so Δ = 16 − 27 = −11 and c₄ = 16: no factor in common.
#guard (small.b₂, small.b₄, small.b₆, small.b₈) = (-4, 0, 1, -1)
#guard (small.discriminant, small.c₄) = (-11, 16)
#guard Int.gcd small.discriminant small.c₄ = 1

-- Doubling multiplies Δ by 2¹² and c₄ by 2⁴.
#guard doubled.discriminant = 2 ^ 12 * -11
#guard doubled.c₄ = 2 ^ 4 * 16

-- The scale is one half, and the theorem hands back d with Δ' = d¹²·Δ.
example : ∃ d : Int, (1 / 2 : Fraction) * Fraction.ofInt d = 1 ∧ doubled.discriminant = d ^ 12 * small.discriminant :=
  discriminant_is_smallest_for_curve_when_invariants_share_no_factor (r := 0) (s := 0) (t := 0) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide⟩

-- A slide by 1 with u = 1 gives y² + y = x³ + 2x² + x, and Δ stays −11.
#guard (⟨0, 2, 1, 1, 0⟩ : LongFormCubicCurve Int).discriminant = -11
example : ChangeOfCoordinates small ⟨0, 2, 1, 1, 0⟩ 1 1 0 0 := ⟨by decide, by decide, by decide, by decide, by decide⟩

-- A tilt and a lift, y = Y + X + 1 with u = 1, gives Y² + 2XY + 3Y = X³ − 2X² − 3X − 2, and Δ stays −11.
example : ChangeOfCoordinates small ⟨2, -2, 3, -3, -2⟩ 1 0 1 1 := ⟨by decide, by decide, by decide, by decide, by decide⟩
#guard (⟨2, -2, 3, -3, -2⟩ : LongFormCubicCurve Int).discriminant = -11

-- The common factor matters: the doubled equation shares 2⁴ and is not the smallest. From it, u = 2 leads back down to Δ = −11.
example : ChangeOfCoordinates doubled small 2 0 0 0 := ⟨by decide, by decide, by decide, by decide, by decide⟩
#guard Int.gcd doubled.discriminant doubled.c₄ = 256
