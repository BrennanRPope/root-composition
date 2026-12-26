/-
  Tests of Lean_3_3_3_4_28__SineFromWholeSteps: two hands a quarter turn apart, a mix, and one tick on a dial.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_28__SineFromWholeSteps

open SineFromWholeSteps HeldLength EvenHere FarStepAndRest TheTickMixesArrows
open SinePullOnArrows (Reading)

/-- An arrow by its two parts. -/
def arrowOf (x y : Int) : Bool → Int := fun part => if part then y else x

/-- Both parts as a list. -/
def parts (u : Bool → Int) : List Int := [u false, u true]

-- Three histories at (5, 0) and one at (0, 5): the sum is (15, 5), its square 250. All alike it would be 20 · 20 = 400, so 150 is lost: 3 · 1 · 50.
#guard parts (mix (fun a : Bool => if a then 1 else 3) fun a => if a then arrowOf 0 5 else arrowOf 5 0) = [15, 5]
#guard dot (arrowOf 15 5) (arrowOf 15 5) = 250
#guard 3 * 1 * dot (arrowOf 5 (-5)) (arrowOf 5 (-5)) = 150

-- (3, 4) turned by (0, 5) is (−20, 15). Turned back it goes the other way: (20, −15).
#guard parts (turned (arrowOf 3 4) (arrowOf 0 5)) = [-20, 15]
#guard parts (turned (arrowOf 3 4) (undone (arrowOf 0 5))) = [20, -15]

-- The gap from (5, 0) to (3, 4) is (15, 20), and from (3, 4) to (3, 4) it is none: (25, 0).
#guard parts (gapArrow (arrowOf 5 0) (arrowOf 3 4)) = [15, 20]
#guard parts (gapArrow (arrowOf 3 4) (arrowOf 3 4)) = [25, 0]

-- To the side: (0, 5) stands 25 to the left of (5, 0), and (5, 0) as much to the right of (0, 5).
#guard sideways (arrowOf 5 0) (arrowOf 0 5) = 25
#guard sideways (arrowOf 0 5) (arrowOf 5 0) = -25

-- A clock that went from (5, 0) to (0, 5), a quarter turn, goes on to (−5, 0), grown by 25.
#guard parts (goesOn (arrowOf 5 0) (arrowOf 0 5)) = [-125, 0]

-- The cost result's conditions can be met: a clock at rest at (5, 0), a neighbour at (3, 4), three histories in four not pulled.
example := square_lost_by_mix_of_coasting_and_pulled_hand_equal_link_cost (now := arrowOf 5 0) (beside := arrowOf 3 4) (size := 25) (by decide) (by decide) (goesOn (arrowOf 5 0) (arrowOf 5 0)) 3 1

-- A half share and a gap of a quarter turn: the sum of (25, 0) and (0, 25) stands as high as it is wide. So it has turned half a quarter turn, while its height is half the sine: 25 out of two hands of 25.
#guard parts (fun part => 1 * (25 * arrowOf 1 0 part) + 1 * turned (arrowOf 1 0) (gapArrow (arrowOf 5 0) (arrowOf 0 5)) part) = [25, 25]
#guard sideways (arrowOf 1 0) (arrowOf 25 25) = 25

-- Marks: before 1, now 3, a neighbour at 7. It goes on to 5; pulled by one gap it reaches 9, by two 13.
#guard ([0, 1, 2] : List Int).map (fun pull => wholeTick pull fun | .before => 1 | .now => 3 | .beside _ => 7) = [5, 9, 13]
