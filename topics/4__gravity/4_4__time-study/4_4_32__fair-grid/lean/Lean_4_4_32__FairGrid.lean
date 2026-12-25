/-
  4.4.32 A whole-number grid fair to every observer
  =================================================

  FIRST DRAFT, NOT YET COMPILED: written on a machine without Lean. Listed in tools/topic_lean_known.tsv until it is.
  Companion: the README.md one folder up and its checks.py (F1, F3, W1). Core Lean only (no mathlib), no `sorry`, no
  real numbers, no choice, no new axiom.

  What is stated: the whole-number facts the page's argument stands on.
    1. The golden step size a² + ab − b² is kept by multiplying by φ² and flips sign under φ.
    2. If 3t² = x² + y², every entry but t is divisible by 3; if 7t² = x² + y² + z², every entry is even. Repeating
       this for ever is what rules out a step on a light ray (the descent itself is not written here yet).
    3. Flat space's four-piece rule and how a curvature k bends it, as one identity on the four corners.
  What is not here: the descent as an induction, Minkowski's second theorem, Meyer's and Margulis's theorems (cited).
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace FairGrid

/-- The size T² − X² of the golden step a + b·φ.
In plain words: how long the step is in time, or in space when negative; every observer agrees on it.
Formally: the norm form a² + a·b − b² of discriminant 5. -/
def goldenSize (a b : Int) : Int := a * a + a * b - b * b

/-- Multiplying by φ² sends a + bφ to (a + b) + (a + 2b)φ and keeps the size: a boost of the grid onto itself. -/
theorem goldenSize_boost (a b : Int) : goldenSize (a + b) (a + 2 * b) = goldenSize a b := by
  unfold goldenSize; constructive_ring

/-- Multiplying by φ sends a + bφ to b + (a + b)φ and flips the size: time and space change places. -/
theorem goldenSize_half_boost (a b : Int) : goldenSize b (a + b) = -goldenSize a b := by
  unfold goldenSize; constructive_ring

/-- Remainders mod 3: a sum of two squares divisible by 3 has both parts divisible by 3. -/
theorem two_squares_mod_three :
    ∀ x y : Fin 3, (x.val * x.val + y.val * y.val) % 3 = 0 → x.val = 0 ∧ y.val = 0 := by decide

/-- Remainders mod 8: x² + y² + z² = 7t² forces all four to be even. -/
theorem three_squares_seven_mod_eight :
    ∀ x y z t : Fin 8, (x.val * x.val + y.val * y.val + z.val * z.val + t.val * t.val) % 8 = 0 →
      x.val % 2 = 0 ∧ y.val % 2 = 0 ∧ z.val % 2 = 0 ∧ t.val % 2 = 0 := by decide +kernel

/-- The four corners of a diamond cut by two light rays, with reaches a, b (forward) and c, d (back): the product of the
future and past corners is the product of the right and left ones. The counts are curved readings of these corners, so
in flat space future × past = right × left. -/
theorem four_corners (a b c d : Int) : (a * b) * (c * d) = (a * d) * (c * b) := by constructive_ring

end FairGrid
