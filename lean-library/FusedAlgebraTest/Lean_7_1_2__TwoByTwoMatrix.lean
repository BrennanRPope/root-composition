/-
  Tests of Lean_7_1_2__TwoByTwoMatrix: the shared two-by-two matrix. Each value was worked out by hand, rows times columns.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open CircleOp Moves

/-- [[1, 2], [3, 4]], in whole numbers. -/
def firstMatrix : TwoByTwoMatrix Int := ⟨1, 2, 3, 4⟩

/-- [[0, 1], [5, -2]], in whole numbers. -/
def secondMatrix : TwoByTwoMatrix Int := ⟨0, 1, 5, -2⟩

-- The four entries go in row by row.
#guard firstMatrix.topRight = 2
#guard firstMatrix.bottomLeft = 3

-- Entry by entry: sum, difference, negative and scaling.
#guard firstMatrix.add secondMatrix = ⟨1, 3, 8, 2⟩
#guard firstMatrix.sub secondMatrix = ⟨1, 1, -2, 6⟩
#guard firstMatrix.add ⟨5, 7, 9, 13⟩ = ⟨6, 9, 12, 17⟩
#guard firstMatrix.sub ⟨5, 7, 9, 13⟩ = ⟨-4, -5, -6, -9⟩
#guard firstMatrix.neg = ⟨-1, -2, -3, -4⟩
#guard TwoByTwoMatrix.smul 3 firstMatrix = ⟨3, 6, 9, 12⟩

-- The product, both ways round: order matters. The identity changes nothing.
#guard firstMatrix.mul secondMatrix = ⟨10, -3, 20, -5⟩
#guard secondMatrix.mul firstMatrix = ⟨3, 4, -1, 2⟩
#guard firstMatrix.mul .one = firstMatrix
#guard TwoByTwoMatrix.one.mul firstMatrix = firstMatrix

-- 3 as a matrix scales by 3, and the diagonal 2 and 5 scales the rows by 2 and by 5.
#guard TwoByTwoMatrix.scalar (3 : Int) = ⟨3, 0, 0, 3⟩
#guard (TwoByTwoMatrix.scalar 3).mul firstMatrix = ⟨3, 6, 9, 12⟩
#guard (TwoByTwoMatrix.diagonal 2 5).mul firstMatrix = ⟨2, 4, 15, 20⟩

-- The signs mean the same operations: [[1, 2], [3, 4]] with [[2, 0], [1, 3]] by hand.
#guard (⟨1, 2, 3, 4⟩ + ⟨2, 0, 1, 3⟩ : TwoByTwoMatrix Int) = ⟨3, 2, 4, 7⟩
#guard (⟨1, 2, 3, 4⟩ - ⟨2, 0, 1, 3⟩ : TwoByTwoMatrix Int) = ⟨-1, 2, 2, 1⟩
#guard (⟨1, 2, 3, 4⟩ * ⟨2, 0, 1, 3⟩ : TwoByTwoMatrix Int) = ⟨4, 6, 10, 12⟩
#guard (⟨2, 0, 1, 3⟩ * ⟨1, 2, 3, 4⟩ : TwoByTwoMatrix Int) = ⟨2, 4, 10, 14⟩
#guard firstMatrix + secondMatrix = firstMatrix.add secondMatrix
#guard firstMatrix - secondMatrix = firstMatrix.sub secondMatrix
#guard firstMatrix * secondMatrix = firstMatrix.mul secondMatrix

-- Powers: the identity, the matrix, its square [[7, 10], [15, 22]]; a shear done three times shears three times as far.
#guard [0, 1, 2].map firstMatrix.pow = [.one, firstMatrix, ⟨7, 10, 15, 22⟩]
#guard (⟨1, 2, 0, 1⟩ : TwoByTwoMatrix Int).pow 3 = ⟨1, 6, 0, 1⟩

-- The transpose swaps the two off the diagonal; the trace is 1 + 4 and the determinant 1·4 − 2·3.
#guard firstMatrix.transpose = ⟨1, 3, 2, 4⟩
#guard firstMatrix.trace = 5
#guard firstMatrix.determinant = -2

-- The operation: the sum plus the product, or plus twice the product on dial 2. On dial 0 it is the sum, and the matrix of
-- 0s changes nothing.
#guard firstMatrix.circ secondMatrix = ⟨11, 0, 28, -3⟩
#guard TwoByTwoMatrix.circK 2 firstMatrix secondMatrix = ⟨21, -3, 48, -8⟩
#guard TwoByTwoMatrix.circK 0 firstMatrix secondMatrix = ⟨1, 3, 8, 2⟩
#guard firstMatrix.circ .zero = firstMatrix

-- The inverse of [[1, 2], [3, 4]], in fractions: [[4, -2], [-3, 1]] over −2.
#guard (⟨1, 2, 3, 4⟩ : TwoByTwoMatrix Fraction).inv = ⟨-2, 1, 3 / 2, -1 / 2⟩

-- The edge: [[1, 2], [2, 4]] has determinant 0 and no inverse, and dividing by 0 gives the matrix of 0s.
#guard (⟨1, 2, 2, 4⟩ : TwoByTwoMatrix Fraction).inv = .zero
