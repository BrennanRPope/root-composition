/-
  Tests of Lean_4_4_29_32_1__ReadingsFromCore: the operation on whole complex numbers and on one-number values.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_4_29_32_1__ReadingsFromCore

open ReadingsFromCore

-- (1 + 2i)(3 + 4i) = −5 + 10i, and the two values make 4 + 6i.
#guard ccirc (1, 2) (3, 4) = (-1, 16)

-- On one-number values, 1 and 2 on dial 5: 1 + 2 + 5·2 = 13. On dial −1 the wall is 1: 1 + 7 − 7.
#guard circ (5 : Int) 1 2 = 13
#guard circ (-1 : Int) 1 7 = 1
