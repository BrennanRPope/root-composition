/-
  Worked values for 3.3.3.4.39: the kept squares, updates that keep them, and near misses. docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_39__KeptSquares

namespace KeptSquares

open EvenHere TotalOfClocks

-- Two clocks, tied with strength one. They showed 0 and 3, and show 1 and 5.
private def tied (_ _ : Fin 2) : Int := 1
private def two (a b : Int) (j : Fin 2) : Int := if j = 0 then a else b
private def noRest (_ : Fin 2) : Int := 0

-- They moved 1 and 2: 1 + 4 = 5, twice 10. Stretch now 4, before 3: 12, from both ends 24. 34.
#guard keptSquares tied noRest (two 1 5) (two 0 3) = 34
-- The tick: 2 − 0 + 4 = 6 and 10 − 3 − 4 = 3. They move 5 and −2: 29, twice 58. Stretch −3 times 4, from both ends −24. 34 again.
private def straight (before : Int) (now : Fin 2 → Int) (j : Fin 2) : Int := 2 * now j - before + pullOn tied now j
#guard [straight 0 (two 1 5) 0, straight 3 (two 1 5) 1] = [6, 3]
#guard keptSquares tied noRest (two 6 3) (two 1 5) = 34

-- A rest of 1 on the first clock takes 2 · 1 · (1 + 0) off: 32. Its next is 7: 36 + 4 = 40, twice 80; −4 · 4, from both ends −32; less 2 · 1 · (7 + 1). 32 again.
#guard keptSquares tied (two 1 0) (two 1 5) (two 0 3) = 32
#guard keptSquares tied (two 1 0) (two 7 3) (two 1 5) = 32

-- Pushes by the cube of the gap, equal and opposite: 2 + 64 and 7 − 64. Not kept.
#guard keptSquares tied noRest (two 66 (-57)) (two 1 5) ≠ 34
-- Only the first clock is pulled, and the other coasts: 6 and 7. Not kept.
#guard keptSquares tied noRest (two 6 7) (two 1 5) ≠ 34

-- Equal and opposite pushes of 5 that stay on when the clocks agree: 11 and −2. Not kept, 100 + 49 = 149, twice 298, less 104.
#guard keptSquares tied noRest (two 11 (-2)) (two 1 5) = 194
-- They leave rests of 5 and −5. With those in the total it is kept: 34 + 70 before, 194 − 90 after.
#guard [keptSquares tied (two 5 (-5)) (two 1 5) (two 0 3), keptSquares tied (two 5 (-5)) (two 11 (-2)) (two 1 5)] = [104, 104]

-- Why no clock may read another's value before: each goes on as the other went, 1 + 2 = 3 and 5 + 1 = 6. The squares are kept, and it is no pull.
#guard keptSquares tied noRest (two 3 6) (two 1 5) = 34

-- Nothing is pulled when all agree, and the steady push is.
#guard [pullOf straight (fun _ => 0) 0, pullOf (fun before now j => straight before now j + two 5 (-5) j) (fun _ => 0) 0] = [0, 5]

-- What a step of one clock adds to the pull on the other, and on itself.
#guard [stepAdds straight 0 1, stepAdds straight 1 0, stepAdds straight 0 0] = [1, 1, -1]
-- The first clock as a rule on what it reads: before 0, and the two show 1 and 5.
#guard readsOf straight 0 (fun read => match read with | none => 0 | some i => two 1 5 i) = 6

-- The cube shows its order. Near: nothing before, the first clock at nought, the second tied to a far clock that went from 0 to 1.
private def cube (before : Int) (now : Fin 2 → Int) (j : Fin 2) : Int := 2 * now j - before + ((now 1 - now 0) * (now 1 - now 0) * (now 1 - now 0) * if j = 0 then 1 else -1)
example : ¬ HiddenOrderGivesThePull.HidesItsOrder (readsOf cube 0) := fun hidden =>
  absurd (hidden fun near far => match near, far with | some 1, some _ => 1 | _, _ => 0) (by decide)

end KeptSquares
