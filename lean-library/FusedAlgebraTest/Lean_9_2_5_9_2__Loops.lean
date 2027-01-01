/-
  Tests of Lean_9_2_5_9_2__Loops: one loop of three whole-number matrices, worked out by hand from each start.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9_2__Loops

open CircleOp Moves

private abbrev Square := TwoByTwoMatrix Int
private def shearAcross : Square := ⟨1, 1, 0, 1⟩
private def shearUp : Square := ⟨1, 0, 1, 1⟩
private def doubleFirst : Square := ⟨2, 0, 0, 1⟩
private def product (l : List Square) : Square := (Chain.mk (· * ·) 1 l).aggregate

-- shearAcross · shearUp · doubleFirst: [[1,1],[0,1]] · [[1,0],[1,1]] = [[2,1],[1,1]], then the first column doubles.
#guard product [shearAcross, shearUp, doubleFirst] = ⟨4, 1, 2, 1⟩
#guard product [shearUp, doubleFirst, shearAcross] = ⟨2, 2, 2, 3⟩
#guard product [doubleFirst, shearAcross, shearUp] = ⟨4, 2, 1, 1⟩
-- The next start is the first one turned about by the link that was passed: shearAcross · b = a · shearAcross.
#guard shearAcross * product [shearUp, doubleFirst, shearAcross] = product [shearAcross, shearUp, doubleFirst] * shearAcross
#guard ¬ shearAcross * product [shearUp, doubleFirst, shearAcross] = product [shearUp, doubleFirst, shearAcross] * shearAcross
-- One trace from every start, 5.
#guard (traceOnDial (0 : Int)).read (product [shearAcross, shearUp, doubleFirst]) = 5
#guard (traceOnDial (0 : Int)).read (product [shearUp, doubleFirst, shearAcross]) = 5
#guard (traceOnDial (0 : Int)).read (product [doubleFirst, shearAcross, shearUp]) = 5
-- Out of order is another loop: shearAcross · doubleFirst · shearUp has trace 4.
#guard (traceOnDial (0 : Int)).read (product [shearAcross, doubleFirst, shearUp]) = 4
