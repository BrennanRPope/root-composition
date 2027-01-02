/-
  Tests of Lean_0_1_9__QuadraticNumber: numbers on two dials, what undoes them, and values composed on two dials. Each value was worked out by
  hand from ε·ε = k·ε − d. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open CircleOp QuadraticNumber Moves

/-! ## The numbers re + im·ε -/

-- (3 + 2ε)(4 + 5ε) = 12 + 23ε + 10ε². What ε² is decides the rest: 2ε − 3, then −1, 1, 0 and ε.
#guard toPair (⟨3, 2⟩ * ⟨4, 5⟩ : QuadraticNumber (2 : Int) 3) = (-18, 43)
#guard toPair (⟨3, 2⟩ * ⟨4, 5⟩ : QuadraticNumber (0 : Int) 1) = (2, 23)
#guard toPair (⟨3, 2⟩ * ⟨4, 5⟩ : QuadraticNumber (0 : Int) (-1)) = (22, 23)
#guard toPair (⟨3, 2⟩ * ⟨4, 5⟩ : QuadraticNumber (0 : Int) 0) = (12, 23)
#guard toPair (⟨3, 2⟩ * ⟨4, 5⟩ : QuadraticNumber (1 : Int) 0) = (12, 33)
-- The number that changes nothing, a plain number, and a value carried as a pair.
#guard toPair (1 : QuadraticNumber (2 : Int) 3) = (1, 0)
#guard toPair (⟨3, 2⟩ * 1 : QuadraticNumber (2 : Int) 3) = (3, 2)
#guard toPair (ofScalar 7 : QuadraticNumber (2 : Int) 3) = (7, 0)
#guard toPair (ofValue 7 : QuadraticNumber (2 : Int) 3) = (1, 7)
-- A bare pair, read on two dials and back.
#guard toPair (ofPair (3, 2) * ofPair (4, 5) : QuadraticNumber (2 : Int) 3) = (-18, 43)
-- On ε² = 2ε + 3 the numbers 3 and −1 do what ε does. At 3 the two read 9 and 19, and their product 42 + 43ε reads 171 = 9·19.
#guard toPair (⟨3, 2⟩ * ⟨4, 5⟩ : QuadraticNumber (2 : Int) (-3)) = (42, 43)
#guard evaluateAt 3 (⟨3, 2⟩ : QuadraticNumber (2 : Int) (-3)) = 9
#guard evaluateAt 3 (⟨42, 43⟩ : QuadraticNumber (2 : Int) (-3)) = 171
-- At 1, which doesn't, 5 and 9 would make 45 and the product reads 85.
#guard evaluateAt 1 (⟨42, 43⟩ : QuadraticNumber (2 : Int) (-3)) = 85
-- Powers, and the edge: ε³ on (1, 2) is ε(ε − 2) = ε − 2 − 2ε = −2 − ε, and the power 0 is 1.
#guard toPair ((⟨0, 1⟩ : QuadraticNumber (1 : Int) 2) ^ 3) = (-2, -1)
#guard toPair ((⟨0, 1⟩ : QuadraticNumber (1 : Int) 2) ^ 0) = (1, 0)

-- The norm of 3 + 2ε: 9 + 6k + 4d.
#guard (⟨3, 2⟩ : QuadraticNumber (2 : Int) 3).norm = 33
#guard (⟨3, 2⟩ : QuadraticNumber (0 : Int) 1).norm = 13
#guard (⟨3, 2⟩ : QuadraticNumber (0 : Int) (-1)).norm = 5
#guard (⟨3, 2⟩ : QuadraticNumber (1 : Int) 0).norm = 15
-- Norms multiply: 4 + 5ε has norm 131, and the product −18 + 43ε has norm 33·131 = 4323.
#guard (⟨4, 5⟩ : QuadraticNumber (2 : Int) 3).norm = 131
#guard (⟨-18, 43⟩ : QuadraticNumber (2 : Int) 3).norm = 4323
-- The conjugate of 3 + 2ε on k = 2 is (3 + 2·2) − 2ε, and the product of the two is the norm.
#guard toPair (⟨3, 2⟩ : QuadraticNumber (2 : Int) 3).conjugate = (7, -2)
#guard toPair (⟨3, 2⟩ * ⟨7, -2⟩ : QuadraticNumber (2 : Int) 3) = (33, 0)

-- Read as one value: the second number over the first. Over 0 it is 0 by convention.
#guard (⟨2, 3⟩ : QuadraticNumber (0 : Fraction) 1).finalize = 3 / 2
#guard (⟨2, 0⟩ : QuadraticNumber (0 : Fraction) 1).finalize = 0
#guard (⟨0, 3⟩ : QuadraticNumber (0 : Fraction) 1).finalize = 0

/-! ## Values, and the three places where something stops -/

-- (2 + 3 + k·6)/(1 − d·6): dial 2 alone, then with d = 1/2, and two halves of the speed of light.
#guard composeOnTwoDials (2 : Fraction) 0 2 3 = 17
#guard composeOnTwoDials (2 : Fraction) (1 / 2) 2 3 = -17 / 2
#guard composeOnTwoDials (0 : Fraction) (-1) (1 / 2) (1 / 2) = 4 / 5

-- 1. A pole. On (0, 1), 1 and 1 make 2ε: no value, and Lean's t/0 = 0 answers 0. The pair goes on to (1 + ε)²(1 + 2ε) = −4 + 2ε, which reads −1/2.
-- Values stop grouping there: one way gives 2 and the other −1/2.
#guard toPair (ofValue 1 * ofValue 1 : QuadraticNumber (0 : Fraction) 1) = (0, 2)
#guard toPair (ofValue 1 * ofValue 1 * ofValue 2 : QuadraticNumber (0 : Fraction) 1) = (-4, 2)
#guard composeOnTwoDials (0 : Fraction) 1 (composeOnTwoDials 0 1 1 1) 2 = 2
#guard composeOnTwoDials (0 : Fraction) 1 1 (composeOnTwoDials 0 1 1 2) = -1 / 2

-- 2. No undo. On (0, −1) the value 1, the speed of light, has norm 1 − 1 = 0. The value form still answers 0 for 1 and −1, since it reads 0/0 as 0:
-- their pairs make (0, 0), and not 1.
#guard (ofValue 1 : QuadraticNumber (0 : Fraction) (-1)).norm = 0
#guard toPair (ofValue 1 * ofValue (-1) : QuadraticNumber (0 : Fraction) (-1)) = (0, 0)
#guard composeOnTwoDials (0 : Fraction) (-1) 1 (-1) = 0

-- 3. The undo is there and points at no number. On (1, 1) the value −1 sits at the wall of dial 1 and has norm 1 − 1 + 1 = 1. Its undo is the pair (0, 1).
#guard toPair ((ofValue (-1) : QuadraticNumber (1 : Fraction) 1).invertible 1 (by decide)).inverse = (0, 1)
#guard toPair (ofValue (-1) * ⟨0, 1⟩ : QuadraticNumber (1 : Fraction) 1) = (1, 0)
-- Elsewhere the undo reads −a/(1 + k·a), whatever d is: for 2 on dial 1 it is −2/3, with d = 1 (norm 7) and with d = 3 (norm 15).
#guard ((ofValue 2 : QuadraticNumber (1 : Fraction) 1).invertible (1 / 7) (by decide)).inverse.finalize = -2 / 3
#guard ((ofValue 2 : QuadraticNumber (1 : Fraction) 3).invertible (1 / 15) (by decide)).inverse.finalize = -2 / 3
