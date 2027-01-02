/-
  Tests of Lean_9_2_5_1__InvariantDerivative: dual numbers added, multiplied, taken away and raised to a power, with their whole numbers.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_1__InvariantDerivative

open Moves.InvariantDerivative

/-- The two parts, to compare. -/
def twoParts (x : DualNumber Int) : Int × Int := (x.value, x.tangent)

-- (2 + 3e)(5 + 7e) = 10 + (14 + 15)e, since e squared is nought.
#guard twoParts ((⟨2, 3⟩ : DualNumber Int) * ⟨5, 7⟩) = (10, 29) ∧ twoParts ((⟨0, 1⟩ : DualNumber Int) * ⟨0, 1⟩) = (0, 0)
#guard twoParts ((⟨2, 3⟩ : DualNumber Int) + ⟨5, 7⟩) = (7, 10) ∧ twoParts ((⟨2, 3⟩ : DualNumber Int) - ⟨5, 7⟩) = (-3, -4) ∧ twoParts (-(⟨2, 3⟩ : DualNumber Int)) = (-2, -3)
-- The cube has slope 3·2² = 12 at two, and a whole power nought is one.
#guard twoParts ((⟨2, 1⟩ : DualNumber Int) ^ 3) = (8, 12) ∧ twoParts ((⟨2, 1⟩ : DualNumber Int) ^ 0) = (1, 0)
-- Whole numbers have no second part.
#guard twoParts 4 = (4, 0) ∧ twoParts ((-4 : Int) : DualNumber Int) = (-4, 0) ∧ twoParts ((3 : Nat) • (⟨2, 1⟩ : DualNumber Int)) = (6, 3)

-- The operation on dial 2: 3 + 4 + 2·12 = 31, and the second part is 1 + 1 + 2·(3 + 4).
#guard twoParts (DualNumber.compose 2 (⟨3, 1⟩ : DualNumber Int) ⟨4, 1⟩) = (31, 16)
