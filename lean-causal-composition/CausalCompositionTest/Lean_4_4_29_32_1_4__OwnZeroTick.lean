/-
  Tests of Lean_4_4_29_32_1_4__OwnZeroTick: the values along one step of a dial and their count, and the whole-number
  turns of a plane.
  Every value is worked out by hand from a ∘ₖ b = a + b + k·a·b. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_4_29_32_1_4__OwnZeroTick

open CircleOp Moves OwnZeroTick

/-- A step on a dial, with its undo worked out. -/
def undone (k step : Fraction) (off_wall : 1 + k * step ≠ 0) : InvertibleOnDial k step := InvertibleOnDial.ofSlopeNeZero k step off_wall

-- Dial 1, step 1: each step doubles 1 + value, and its undo −1/2 halves it. Counts −2 to 3 give −3/4, −1/2, 0, 1, 3, 7.
#guard [-2, -1, 0, 1, 2, 3].map (valueAfterSteps (undone 1 1 (by decide))) = [-3 / 4, -1 / 2, 0, 1, 3, 7]

-- Dial 0, step 2: plain adding, −4, −2, 0, 2, 4.
#guard [-2, -1, 0, 1, 2].map (valueAfterSteps (undone 0 2 (by decide))) = [-4, -2, 0, 2, 4]

-- Dial −2, step 1, the edge where the slope is −1: the step undoes itself, so the values go 1, 0, 1, 0 and only the count tells them apart.
#guard [-1, 0, 1, 2].map (valueAfterSteps (undone (-2) 1 (by decide))) = [1, 0, 1, 0]

-- On dial 1, 3 (two steps) composed with −1/2 (one step back) is 3 − 1/2 − 3/2 = 1, one step.
#guard (let D := valuesWithCountsOnDial (undone 1 1 (by decide)); let y := D.op (D.ofSteps 2) (D.ofSteps (-1)); (y.value, y.count)) = (1, 1)

-- A whole-number turn that keeps sizes sends each unit arrow to a unit arrow: 4 places for the first, then 2 for the second, 8 in all.
-- The quarter turn is one of them and a shear is not.
#guard smallTurns.length = 8
#guard (smallTurns.contains ⟨0, -1, 1, 0⟩, smallTurns.contains ⟨1, 1, 0, 1⟩) = (true, false)

-- The dial 1 − ω with 1 and ω: their product is ω, and (1 − ω)·ω = ω − ω² = 1 + 2ω.
#guard eisCirc lambdaDial (1, 0) (0, 1) = (2, 3)
