/-
  Tests of Lean_3_3_3_4_26__TotalOfClocks: three clocks in a row, and two strands on two cells.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_26__TotalOfClocks

open EvenHere SquaresHere TotalOfClocks

/-- Clocks 0 and 1 are linked, and 1 and 2, each link with strength 1 both ways. -/
def rowOfThree (j i : Fin 3) : Int := if j.val + 1 = i.val ∨ i.val + 1 = j.val then 1 else 0

/-- Clock 1 pulls clock 0, and nothing pulls back. -/
def oneWay (j i : Fin 3) : Int := if j = 0 ∧ i = 1 then 1 else 0

-- Values 0, 3, 10. The first is pulled by 3, the middle by −3 + 7, the last by −7. Together nought.
#guard (List.finRange 3).map (pullOn rowOfThree fun j => [0, 3, 10].getD j.val 0) = [3, 4, -7]
#guard total (pullOn rowOfThree fun j => [0, 3, 10].getD j.val 0) = 0

-- Move them all by 5, and no pull changes.
#guard (List.finRange 3).map (pullOn rowOfThree fun j => [5, 8, 15].getD j.val 0) = [3, 4, -7]

-- A pull that isn't returned does move the total: only the first clock is pulled, by 3.
#guard total (pullOn oneWay fun j => [0, 3, 10].getD j.val 0) = 3

-- All alike: nobody is pulled.
#guard (List.finRange 3).map (pullOn rowOfThree fun _ => 4) = [0, 0, 0]

-- Three clocks, total 13, and the middle one's gaps are 3 and −7: 3·3 = 13 + 3 + 0 − 7.
#guard (total fun i : Fin 3 => (3 : Int) - [0, 3, 10].getD i.val 0) = -4
