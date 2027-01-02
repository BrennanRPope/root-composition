/-
  Tests of Lean_5_1_1__Electromagnetism: the operation on the split plane, where the second unit squares to 1.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_5_1_1__Electromagnetism

open Electromagnetism

-- (1 + 2j)(3 + 4j) = 11 + 10j, and the two values make 4 + 6j.
#guard (let composed := maS ⟨1, 2⟩ ⟨3, 4⟩; (composed.re, composed.im)) = (15, 16)
