/-
  Tests of Lean_4_1_7_4__TurnsMakeTheTick: the zigzags to a place, how often they turn back, and their weights.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_4__TurnsMakeTheTick

open TurnsMakeTheTick Moves

-- Two right and one left can come in three orders. With none to one side there is one, also with none at all.
#guard zigzags 2 1 = [[true, true, false], [true, false, true], [false, true, true]]
#guard zigzags 0 3 = [[false, false, false]] ∧ zigzags 2 0 = [[true, true]] ∧ zigzags 0 0 = [[]] ∧ (zigzags 3 3).length = 20

-- Right then left is a turn back. Left then right isn't, and going on isn't.
#guard turnsBack [true, false] = 1 ∧ turnsBack [false, true] = 0 ∧ turnsBack [true, true, false, false] = 1 ∧ turnsBack [true, false, true, false, false] = 2 ∧ turnsBack [] = 0

-- Two right and two left: one never turns back, four turn back once, one does twice. So 1 + 4·10 + 100 at a weight of ten.
#guard overZigzags 2 2 (fun turns => (10 : Fraction) ^ turns) = 141 ∧ overZigzags 2 2 (fun turns => if turns = 1 then (1 : Fraction) else 0) = 4
-- Three ticks, read as 3 and 3: nine ways. The sides can be told apart: 1 and 3 give three.
#guard overZigzags 3 3 (fun turns => if turns = 1 then (1 : Fraction) else 0) = 9 ∧ overZigzags 1 3 (fun turns => if turns = 1 then (1 : Fraction) else 0) = 3

-- Three steps: eight ways. Two turns and one step on, at weights 3 for a turn and 5 for going on: 45.
#guard (stepsWithOrWithoutTurn 3).length = 8 ∧ weightOfZigzag (5 : Fraction) 3 [true, false, true] = 45 ∧ weightOfZigzag (5 : Fraction) 3 [] = 1
-- All eight together: (5 + 3)³ = 512.
#guard ((stepsWithOrWithoutTurn 3).map (weightOfZigzag (5 : Fraction) 3)).sum = 512
