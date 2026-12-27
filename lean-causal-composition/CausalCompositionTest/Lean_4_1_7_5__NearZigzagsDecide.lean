/-
  Tests of Lean_4_1_7_5__NearZigzagsDecide: a crowd's steps, how far astray it is, and which zigzags are kept.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_1_7_5__NearZigzagsDecide

open NearZigzagsDecide Moves CircleOp NumberJobs

/-- One arrow of length one, at place 1, going to the right. -/
def oneToTheRight : Crowd := fun going place => if going && place == 1 then ⟨1, 0⟩ else ⟨0, 0⟩

/-- An arrow's two partsOfArrow, to compare. -/
def partsOfArrow (z : ComplexNumber Fraction) : Fraction × Fraction := (z.re, z.im)

-- With weights 3 and 4 for one step: what goes on is at place 2, and what turned stays at 1, a quarter turn round.
#guard partsOfArrow (oneStepOn (stayOf 3) (turnOf 4) oneToTheRight true 2) = (3, 0) ∧ partsOfArrow (oneStepOn (stayOf 3) (turnOf 4) oneToTheRight false 1) = (0, 4) ∧ partsOfArrow (oneStepOn (stayOf 3) (turnOf 4) oneToTheRight true 0) = (0, 0) ∧ partsOfArrow (oneStepOn (stayOf 3) (turnOf 4) oneToTheRight true 1) = (0, 0)
-- Two steps: turned twice, so half a turn round at place 2 going to the right, and 3·3 on at place 3. Squares: 25 times 25.
#guard partsOfArrow (after (stayOf 3) (turnOf 4) oneToTheRight 2 true 2) = (-16, 0) ∧ partsOfArrow (after (stayOf 3) (turnOf 4) oneToTheRight 2 true 3) = (9, 0) ∧ squareUpTo 9 (after (stayOf 3) (turnOf 4) oneToTheRight 2) = 625 ∧ squareUpTo 1 oneToTheRight = 0

-- Three to the right of five steps, from the middle: one astray. Weighed by it, and uneven where it begins and where it ends.
#guard astray 0 5 3 = 1 ∧ astray 2 0 0 = -4 ∧ partsOfArrow (weighedAstray 0 5 oneToTheRight true 1) = (-3, 0) ∧ partsOfArrow (unevenness oneToTheRight true 1) = (1, 0) ∧ partsOfArrow (unevenness oneToTheRight true 2) = (-1, 0) ∧ partsOfArrow (unevenness oneToTheRight true 0) = (0, 0)

-- Near takes in its own edge.
#guard IsNear 0 3 5 4 ∧ IsNear 0 3 5 1 ∧ ¬ IsNear 0 2 5 4 ∧ partsOfArrow (keepNear 0 2 5 (fun _ _ => 1) true 4) = (0, 0) ∧ partsOfArrow (dropNear 0 2 5 (fun _ _ => 1) true 4) = (1, 0) ∧ partsOfArrow (keepNear 0 2 5 (fun _ _ => 1) true 3) = (1, 0)

-- A zigzag read backwards: now to the right at place 3, before that right, left and (at the start) right. So it was at 1, 1, 2, 3, with a weight of 4i, 4i and 3.
#guard [0, 1, 2, 3].map (placeAt true [true, false, true] 3) = [1, 1, 2, 3] ∧ partsOfArrow (broughtBy (stayOf 3) (turnOf 4) oneToTheRight true [true, false, true] 3) = (-48, 0) ∧ partsOfArrow (broughtBy (stayOf 3) (turnOf 4) oneToTheRight true [true] 0) = (0, 0)
-- With a stop after two steps, it was at place 2 there: one step right of the start in two. From middle 1 that is no steps astray, from middle 0 two.
#guard isNearAtStops (stopEvery 2) 1 0 true [true, false, true] 3 ∧ ¬ isNearAtStops (stopEvery 2) 0 1 true [true, false, true] 3

-- Stops after 3 and 6 of 8 steps. A hill of half 2: 0, 3, 4, 3, 0, and nought after it.
#guard stopsUpTo (stopEvery 3) 8 = 2 ∧ stopsUpTo (stopEvery 3) 2 = 0 ∧ (List.range 6).map (hill 2) = [0, 3, 4, 3, 0, 0] ∧ partsOfArrow (smoothStart 2 1 ⟨0, 2⟩ false 2) = (0, 8)
