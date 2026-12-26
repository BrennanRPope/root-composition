/-
  Tests of Lean_7_2_2__ComplexAnalysis: the operation on complex numbers, and a step of it as a Möbius map, by its matrix.
  Every value is worked out by hand, the matrices from b ↦ (a + b + p·a·b)/(1 − q·a·b) at a = N/D, which is
  [[D + p·N, N], [−q·N, D]]. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_2_2__ComplexAnalysis

open CircleOp ComplexAnalysis
open scoped CircleOp

-- The operation on complex numbers is the library's: (1 + 2i) ◯ (3 + 4i) is the sum 4 + 6i plus the product −5 + 10i. The
-- wall −1 swallows what it meets, and 0 changes nothing.
#guard (⟨1, 2⟩ ◯ ⟨3, 4⟩ : ComplexNumber Int) = ⟨-1, 16⟩
#guard (.wall ◯ ⟨3, 4⟩ : ComplexNumber Int) = .wall
#guard (⟨3, 4⟩ ◯ 0 : ComplexNumber Int) = ⟨3, 4⟩

-- i − 1 with itself: once, twice, three times and four times, all the way round the square.
#guard [0, 1, 2, 3, 4].map (mpow (⟨-1, 1⟩ : ComplexNumber Int)) = [0, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, 0]

-- Two of the cube root's three copies, in Eisenstein numbers, where ω² = −1 − ω: (ω − 1) twice is ω² − 1 = −2 − ω.
#guard ((Eis.ma ⟨-1, 1⟩ ⟨-1, 1⟩ : Eis Int).a, (Eis.ma ⟨-1, 1⟩ ⟨-1, 1⟩ : Eis Int).b) = (-2, -1)

-- p = 1, q = 0, a = 2 is the operation on dial 1: b ↦ 3b + 2. The step 0 does nothing.
#guard trans (1 : Int) 0 2 1 = ⟨3, 2, 0, 1⟩
#guard trans (1 : Int) 0 0 1 = .one

-- p = 0, q = 1 adds tangents: b ↦ (b + 2)/(1 − 2b).
#guard trans (0 : Int) 1 2 1 = ⟨1, 2, -2, 1⟩

-- By 2/3 with p = 5 and q = 7: 3 + 5·2 = 13 and −7·2 = −14.
#guard trans (5 : Int) 7 2 3 = ⟨13, 2, -14, 3⟩
