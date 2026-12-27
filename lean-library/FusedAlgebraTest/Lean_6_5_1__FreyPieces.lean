/-
  Tests of Lean_6_5_1__FreyPieces: when the Frey curve's node splits, on the curve of 3 + 32 = 35. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Fermat.Lean_6_5_1__FreyPieces

open FreyPieces

-- A = 3 and B = 32 give a2 = (32 − 3 − 1)/4 = 7 and a4 = −(3·32)/16 = −6.
#guard a2of 3 32 = 7
#guard a4of 3 32 = -6

-- At 7, which divides 35, 32 − 3 = 29 leaves 1, the square of 1, so the node splits: 0 is a root, since 7 divides 0 + 0 − 7.
example : ∃ t : Int, (7 : Int) ∣ t * t + t - 7 :=
  (node_splits_exactly_when_difference_is_square_modulo_odd_number (A := 3) (B := 32) (by decide) (by decide)).2 ⟨1, by decide⟩

-- At 3, which divides A, 29 leaves 2, and the squares leave 0 or 1, so the node doesn't split: t² + t − 7 leaves 2, 1 and 2.
#guard ((List.range 3).map fun s => s * s % 3) = [0, 1, 1]
#guard (([0, 1, 2] : List Int).map fun t => (t * t + t - 7) % 3) = [2, 1, 2]

-- The number has to be odd. Mod 2 the difference 29 is a square, yet t² + t − 7 is always odd.
#guard (29 - 1 * 1) % 2 = 0
#guard (([0, 1] : List Int).map fun t => (t * t + t - 7) % 2) = [1, 1]
