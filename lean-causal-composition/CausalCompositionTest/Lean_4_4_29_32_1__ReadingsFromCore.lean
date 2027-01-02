/-
  Tests of Lean_4_4_29_32_1__ReadingsFromCore: the operation on whole complex numbers.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_4_29_32_1__ReadingsFromCore

open ReadingsFromCore

-- (1 + 2i)(3 + 4i) = −5 + 10i, and the two values make 4 + 6i.
#guard ccirc (1, 2) (3, 4) = (-1, 16)
