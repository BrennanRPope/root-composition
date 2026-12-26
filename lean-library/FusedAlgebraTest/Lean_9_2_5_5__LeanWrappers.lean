/-
  Tests of Lean_9_2_5_5__LeanWrappers: the settings that the moves take. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open Moves

/-! ## At least, or more than -/

-- 0 is where they part: it is at least 0 and not more than 0.
#guard Strictness.weak.aboveZero (0 : Int)
#guard ¬ Strictness.strict.aboveZero (0 : Int)
#guard Strictness.weak.aboveZero (1 : Int)
#guard Strictness.strict.aboveZero (1 : Int)
#guard ¬ Strictness.weak.aboveZero (-1 : Int)
#guard ¬ Strictness.strict.aboveZero (-1 : Int)

#guard Strictness.weak.bound (2 : Int) 2
#guard ¬ Strictness.strict.bound (2 : Int) 2
#guard Strictness.weak.bound (2 : Int) 3
#guard Strictness.strict.bound (2 : Int) 3
#guard ¬ Strictness.weak.bound (3 : Int) 2
#guard ¬ Strictness.strict.bound (3 : Int) 2

/-! ## Which side of a line -/

-- The line is at 2. A height of 3 is above it, 1 is below it, and 2 is on both sides.
#guard LineSide.above.holds (2 : Int) 3
#guard ¬ LineSide.below.holds (2 : Int) 3
#guard ¬ LineSide.above.holds (2 : Int) 1
#guard LineSide.below.holds (2 : Int) 1
#guard LineSide.above.holds (2 : Int) 2
#guard LineSide.below.holds (2 : Int) 2

/-! ## Which input of a product -/

/-- A product whose order shows: one word after another. -/
private instance : Mul String := ⟨fun first second => first ++ second⟩

-- The factor is c, and x goes in the input named.
#guard ProductInput.first.withFactor "c" "x" = "xc"
#guard ProductInput.second.withFactor "c" "x" = "cx"

-- 2 and 1/2 multiply to 1 either way. The upside down of 0 is taken to be 0, so 0 has none.
#guard ProductInput.first.inverseProductIsOne (2 : Fraction)
#guard ProductInput.second.inverseProductIsOne (2 : Fraction)
#guard ¬ ProductInput.first.inverseProductIsOne (0 : Fraction)
#guard ¬ ProductInput.second.inverseProductIsOne (0 : Fraction)
