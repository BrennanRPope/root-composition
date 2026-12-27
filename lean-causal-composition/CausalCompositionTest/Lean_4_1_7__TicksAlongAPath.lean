/-
  Tests of Lean_4_1_7__TicksAlongAPath: whole ticks, a mark put on again and again, whole roots, and the rule that carries one given mark.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7__TicksAlongAPath

open TicksAlongAPath Moves

-- Five units of time and three of place, at light speed 1: the readings are 8 and 2, their product is 16, so four ticks.
#guard WholeTicks 1 ⟨5, 3⟩ 4 ∧ WholeTicks 1 ⟨5, -3⟩ 4 ∧ ¬ WholeTicks 1 ⟨5, 3⟩ 5
-- At light speed 2 it takes six of place to read 8 and 2.
#guard WholeTicks 2 ⟨5, 6⟩ 4 ∧ ¬ WholeTicks 2 ⟨5, 3⟩ 4
-- A path that stays ticks once for each unit of time. Going back in time doesn't count, and neither does light: 3 and 3 read 6 and 0.
#guard WholeTicks 1 ⟨7, 0⟩ 7 ∧ ¬ WholeTicks 1 ⟨-5, 3⟩ 4 ∧ ¬ WholeTicks 1 ⟨3, 3⟩ 0

-- Three, four times over. Words show the order, and taking away shows that the new mark goes on second: 10 - 3 - 3.
#guard marksInARow (· + ·) 0 3 4 = 12
#guard marksInARow (· ++ ·) "" "ab" 3 = "ababab" ∧ marksInARow (· ++ ·) "" "ab" 0 = ""
#guard marksInARow (· - ·) (10 : Int) 3 2 = 4

-- The search from the top: 9 is 3 times 3, found from 3 up and not from 2; 8 has no whole root.
#guard [2, 3, 5].map (wholeRootUpTo 9) = [0, 3, 3] ∧ wholeRootUpTo 8 5 = 0
#guard ([0, 1, 2, 16, 9 / 4] : List Fraction).map wholeRoot = [0, 1, 0, 4, 0]

-- One tick is worth 7. Times and places (5, 3), (5, 4), (4, 0) are 4, 3 and 4 ticks. (2, 1) has readings 3 and 1, no whole ticks, and the rule puts nothing on it.
#guard ([⟨5, 3⟩, ⟨5, 4⟩, ⟨4, 0⟩, ⟨2, 1⟩] : List SpeedRuler.V).map (ruleOfOneMark 1 1 (· + ·) 0 7) = [28, 21, 28, 0]
-- With two parts to the unit of time, half a unit carries the mark once and (5, 3) carries it eight times.
#guard ([⟨1 / 2, 0⟩, ⟨5, 3⟩] : List SpeedRuler.V).map (ruleOfOneMark 1 2 (· + ·) 0 7) = [7, 56]
