/-
  Tests of Lean_7_1_2__LinearAlgebra: what the page builds on the shared two-by-two matrix. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_1_2__LinearAlgebra
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open CircleOp Moves

-- [[1, 2], [3, 4]] has trace 5 and determinant −2, so its dial invariant is 5 on dial 0 and 5 + 2·(−2) = 1 on dial 2.
#guard TwoByTwoMatrix.dialInvariant 0 (⟨1, 2, 3, 4⟩ : TwoByTwoMatrix Int) = 5
#guard TwoByTwoMatrix.dialInvariant 2 (⟨1, 2, 3, 4⟩ : TwoByTwoMatrix Int) = 1

-- s = 1/2 gives the rotation with cosine 3/5 and sine 4/5, and s = 0 the identity.
#guard TwoByTwoMatrix.rationalRotation (1 / 2 : Fraction) = ⟨3 / 5, 4 / 5, -4 / 5, 3 / 5⟩
#guard TwoByTwoMatrix.rationalRotation (0 : Fraction) = .one

-- The difference undoes the operation. [[11, 0], [28, -3]] is [[1, 2], [3, 4]] ∘ [[0, 1], [5, -2]].
#guard TwoByTwoMatrix.circDifference (⟨11, 0, 28, -3⟩ : TwoByTwoMatrix Fraction) ⟨0, 1, 5, -2⟩ = ⟨1, 2, 3, 4⟩

-- Three by three, dial 2: a 1 in the first row's second place, then a 1 in the second row's first, make a 2 in the corner.
open LinearAlgebraCirc in
#guard (let composed := M3.circK (2 : Int) ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  [composed.a11, composed.a12, composed.a21, composed.a22, composed.a33]) = [2, 1, 1, 0, 0]

/-! ## Taking a matrix off again -/

-- The dial is the matrix [[2, 0], [0, 3]] and A = [[0, 1], [1, 0]]. The slope I + K·A is [[1, 2], [3, 1]], with determinant −5. Turned over it is
-- [[−1/5, 2/5], [3/5, −1/5]], and −A times that is [[−3/5, 1/5], [1/5, −2/5]]. It undoes A from both sides.
private def dial : TwoByTwoMatrix Fraction := ⟨2, 0, 0, 3⟩
private def swap : TwoByTwoMatrix Fraction := ⟨0, 1, 1, 0⟩
private def swapUndone : TwoByTwoMatrix Fraction := (TwoByTwoMatrix.invertibleOffWall dial swap (by decide)).inverse
#guard swapUndone = ⟨-3 / 5, 1 / 5, 1 / 5, -2 / 5⟩
#guard CircleOp.circK dial swap swapUndone = .zero ∧ CircleOp.circK dial swapUndone swap = .zero

-- Order kept: multiply by [[1, 1], [0, 1]] and then by [[1, 0], [1, 1]] and you have [[2, 1], [1, 1]]. Undone last first that is
-- [[1, 0], [−1, 1]] · [[1, −1], [0, 1]] = [[1, −1], [−1, 2]]. First first would give [[2, −1], [−1, 1]], which undoes nothing.
private def steps : List (TwoByTwoMatrix Int × TwoByTwoMatrix Int) := [(⟨1, 1, 0, 1⟩, ⟨1, -1, 0, 1⟩), (⟨1, 0, 1, 1⟩, ⟨1, 0, -1, 1⟩)]
#guard (InvertibleUnder.ofLinks (op := fun a b : TwoByTwoMatrix Int => a * b) (e := 1) Prod.fst Prod.snd steps (by decide)).inverse = ⟨1, -1, -1, 2⟩
#guard (steps.map Prod.fst).foldr (· * ·) 1 * (steps.map Prod.snd).foldr (· * ·) 1 ≠ 1

/-! ## An event taken out of the middle of a log

The log is before = [[1, 1], [0, 1]], event = [[1, 0], [1, 1]], later = [[1, 2], [0, 1]], with the product [[2, 5], [1, 3]]. Without the event it is
[[1, 3], [0, 1]]. Walking back past the event is later⁻¹ · event⁻¹ = [[3, −2], [−1, 1]]. -/

private def before : TwoByTwoMatrix Int := ⟨1, 1, 0, 1⟩
private def event : TwoByTwoMatrix Int := ⟨1, 0, 1, 1⟩
private def later : TwoByTwoMatrix Int := ⟨1, 2, 0, 1⟩
private def log : TwoByTwoMatrix Int := before * (event * later)
private def tailUndone : TwoByTwoMatrix Int :=
  (InvertibleUnder.ofLinks (op := fun a b : TwoByTwoMatrix Int => a * b) (e := 1) Prod.fst Prod.snd
    [(event, ⟨1, 0, -1, 1⟩), (later, ⟨1, -2, 0, 1⟩)] (by decide)).inverse
#guard log = ⟨2, 5, 1, 3⟩ ∧ tailUndone = ⟨3, -2, -1, 1⟩
-- One entry behind takes the event out: back past it, and on again without it.
#guard tailUndone * later = ⟨3, 4, -1, -1⟩ ∧ log * ⟨3, 4, -1, -1⟩ = ⟨1, 3, 0, 1⟩ ∧ before * later = ⟨1, 3, 0, 1⟩
-- The event's own undo doesn't, since order matters here.
#guard log * ⟨1, 0, -1, 1⟩ = ⟨-3, 5, -2, 3⟩
-- Another event, [[1, 0], [2, 1]], in its place.
#guard log * (tailUndone * (⟨1, 0, 2, 1⟩ * later)) = ⟨3, 7, 2, 5⟩ ∧ before * (⟨1, 0, 2, 1⟩ * later) = ⟨3, 7, 2, 5⟩
-- A late event put in: back past `later` only, then the event, then `later` again.
#guard before * later * (⟨1, -2, 0, 1⟩ * (event * later)) = log
