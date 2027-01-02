/-
  Tests of Lean_3_3_3_3_1__AlgebraicJoint: the operation on a dial.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_3_1__AlgebraicJoint

open AlgebraicJoint

-- 2 and −4 on dial 3: 2 − 4 − 3·8 = −26.
#guard circ (3 : Int) 2 (-4) = -26
-- On dial 0 it is plain adding, and on dial −1 the wall is 1: 1 + 7 − 7.
#guard circ (0 : Int) 2 (-4) = -2
#guard circ (-1 : Int) 1 7 = 1
