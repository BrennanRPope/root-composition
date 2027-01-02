/-
  Tests of Lean_4_1_3__Precession: the operation on quaternions with fractions for entries.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_3__Precession

open Precession

-- i and j on dial 2: the two side by side, and twice their product k.
#guard (let composed := circ 2 ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩; [composed.w, composed.x, composed.y, composed.z]) = [0, 1, 1, 2]
