/-
  Worked values for 3.3.3.4.24: the two far steps' weights, and the pull on its two gaps. docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_24__FarStepAndRest

open FarStepAndRest OwnZeroTick HiddenOrderForcesAdding EvenHere SquaresHere AnyNumberOfSteps

-- A far clock at 3 before and 5 now coasts to 7. Page false is now, page true is before.
def beforeAndNow : Bool → Int := fun page => if page then 3 else 5
#guard total (fun page => coastingWeights page * beforeAndNow page) == 7
-- The weights of a coasting clock total one, so a rest of 4 is still 4. Two pages added total two, and it would show as 8.
#guard total coastingWeights == 1
#guard total (fun page => coastingWeights page * 4) == 4
#guard total addingWeights == 2
#guard total (fun page => addingWeights page * 4) == 8

-- Rest 5, three times the left gap, twice the right one, at gaps 1 (left) and 4 (right): 5 + 3 + 8.
#guard pullOnGaps intSteps (fun x l r => 5 + 3 * (l - x) + 2 * (r - x)) (fun side => if side then 4 else 1) == 16
-- The left gap is the one at false.
#guard pullOnGaps intSteps (fun x l _ => l - x) (fun side => if side then 4 else 1) == 1
