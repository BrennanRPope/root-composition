/-
  Tests of Lean_4_1_7_2__StraightPathHasMostTicks: the loss of two legs, the loss of a path, and going straight.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_2__StraightPathHasMostTicks

open BentPaths StraightPathHasMostTicks TicksAlongAPath Moves

-- Readings 8 and 2, then 2 and 8: 8·8 + 2·2 - 2·16 = 36. The end reads 10 and 10, and 100 = 8·8 + 36. The order of the legs doesn't matter.
#guard lossOfTwoLegs 1 ⟨⟨5, 3⟩, 4⟩ ⟨⟨5, -3⟩, 4⟩ = 36 ∧ lossOfTwoLegs 1 ⟨⟨5, -3⟩, 4⟩ ⟨⟨5, 3⟩, 4⟩ = 36
-- The same way on, with twice the ticks: 8·4 + 16·2 - 2·4·8 = 0. A leg loses nothing against itself.
#guard lossOfTwoLegs 1 ⟨⟨5, 3⟩, 4⟩ ⟨⟨10, 6⟩, 8⟩ = 0 ∧ lossOfTwoLegs 1 ⟨⟨5, 3⟩, 4⟩ ⟨⟨5, 3⟩, 4⟩ = 0
-- At light speed 2 the same readings come from twice the places.
#guard lossOfTwoLegs 2 ⟨⟨5, 6⟩, 4⟩ ⟨⟨5, -6⟩, 4⟩ = 36
-- The page's first picture: readings 12 and 4/3, then 3 and 16/3. 64 + 4 - 32 = 36, and 15 times 20/3 is 100, ten ticks.
#guard lossOfTwoLegs 1 ⟨⟨20 / 3, 16 / 3⟩, 4⟩ ⟨⟨25 / 6, -7 / 6⟩, 4⟩ = 36 ∧ WholeTicks 1 ⟨65 / 6, 25 / 6⟩ 10

-- Out, wait four, back: 36 for out and back, and 8 for each of them with the wait: 8·4 + 4·2 - 2·16 = 8. In all 52, and 14·14 = 12·12 + 52.
#guard lossOfPath 1 [⟨⟨5, 3⟩, 4⟩, ⟨⟨4, 0⟩, 4⟩, ⟨⟨5, -3⟩, 4⟩] = 52 ∧ lossOfPath 1 [⟨⟨5, 3⟩, 4⟩] = 0 ∧ lossOfPath 1 [] = 0
-- Straight: all legs one way, also a path of one leg and of none. One bend anywhere, also between legs far apart, and it isn't.
#guard GoesStraight [⟨⟨5, 3⟩, 4⟩, ⟨⟨10, 6⟩, 8⟩, ⟨⟨5, 3⟩, 4⟩] ∧ GoesStraight [⟨⟨5, 3⟩, 4⟩] ∧ GoesStraight []
#guard ¬ GoesStraight [⟨⟨5, 3⟩, 4⟩, ⟨⟨5, 3⟩, 4⟩, ⟨⟨5, -3⟩, 4⟩]
