/-
  Tests of Lean_8_2_1__MolecularBiology: the helix–coil matrix and the relabelling of its two states.
  Every value is worked out by hand from [[s, 1], [σ·s, 1]]. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Biology.Lean_8_2_1__MolecularBiology

open CircleOp MolecularBiology

-- σ = 2, s = 3. Relabelling swaps the rows and the columns.
#guard zb (2 : Int) 3 = ⟨3, 1, 6, 1⟩
#guard swap (zb (2 : Int) 3) = ⟨1, 6, 1, 3⟩
