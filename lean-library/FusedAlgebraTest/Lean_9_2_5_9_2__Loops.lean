/-
  Tests of Lean_9_2_5_9_2__Loops: one loop of three whole-number matrices, worked out by hand from each start, and a dial that
  doesn't slide. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_2__Loops

open CircleOp Moves

private abbrev Square := TwoByTwoMatrix Int
private def across : Square := ⟨1, 1, 0, 1⟩
private def up : Square := ⟨1, 0, 1, 1⟩
private def double : Square := ⟨2, 0, 0, 1⟩
private def product (l : List Square) : Square := (Chain.mk (· * ·) 1 l).aggregate

-- across · up · double: [[1,1],[0,1]] · [[1,0],[1,1]] = [[2,1],[1,1]], then the first column doubles.
#guard product [across, up, double] = ⟨4, 1, 2, 1⟩
#guard product [up, double, across] = ⟨2, 2, 2, 3⟩
#guard product [double, across, up] = ⟨4, 2, 1, 1⟩
-- The next start is the first one turned about by the link that was passed: across · b = a · across.
#guard across * product [up, double, across] = product [across, up, double] * across
#guard ¬ across * product [up, double, across] = product [up, double, across] * across
-- One trace from every start, 5.
#guard (traceOnDial (0 : Int)).read (product [across, up, double]) = 5
#guard (traceOnDial (0 : Int)).read (product [up, double, across]) = 5
#guard (traceOnDial (0 : Int)).read (product [double, across, up]) = 5
-- Out of order is another loop: across · double · up has trace 4.
#guard (traceOnDial (0 : Int)).read (product [across, double, up]) = 4

-- A dial that is itself a matrix, across: between the two elements it groups, in front it doesn't.
private def front (k a b : Square) : Square := a + b + k * a * b
#guard circK across (circK across up up) up = circK across up (circK across up up)
#guard ¬ front across (front across up up) up = front across up (front across up up)
