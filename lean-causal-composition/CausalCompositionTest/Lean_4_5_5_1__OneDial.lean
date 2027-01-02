/-
  Tests of Lean_4_5_5_1__OneDial: the operation with a quaternion on the dial.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_5_5_1__OneDial

open OneDial

-- Dial i in front, composing j with k: i·j = k, and k·k = −1.
#guard circQ (0, 1, 0, 0) (0, 0, 1, 0) (0, 0, 0, 1) = (-1, 0, 1, 1)
