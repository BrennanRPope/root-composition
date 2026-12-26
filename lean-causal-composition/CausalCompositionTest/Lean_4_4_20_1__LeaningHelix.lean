/-
  Tests of Lean_4_4_20_1__LeaningHelix: the plane's speeds as matrices.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_4_4_20_1__LeaningHelix

open LeaningHelix.Zigzag

-- Twice the speed along x has 2 off the diagonal, and scaling by 0 leaves nothing.
#guard sc 2 sx = ⟨0, 2, 2, 0⟩
#guard sc 0 sx = .zero

-- The diagonal and the imaginary parts are scaled too: half of σz, and twice σy, whose entries are −i and i.
#guard sc (1 / 2) sz = ⟨⟨1 / 2, 0⟩, 0, 0, ⟨-1 / 2, 0⟩⟩
#guard sc 2 sy = ⟨0, ⟨0, -2⟩, ⟨0, 2⟩, 0⟩

-- The direction (3/5, 4/5): 3/5 of σx plus 4/5 of σy, whose entries are −i and i.
#guard dirv (3 / 5) (4 / 5) = ⟨0, ⟨3 / 5, -4 / 5⟩, ⟨3 / 5, 4 / 5⟩, 0⟩

-- The edge: along either axis the direction is that axis's own matrix.
#guard dirv 1 0 = sx
#guard dirv 0 1 = sy
