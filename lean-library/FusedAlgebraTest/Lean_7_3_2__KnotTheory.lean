/-
  Tests of Lean_7_3_2__KnotTheory: tangles side by side and stacked.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_7_3_2__KnotTheory

open KnotTheory

-- A loop worth 2. Side by side, 3·4 goes straight through and 3·5 + 2·4 + 2·(2·5) turns back.
#guard tsum (2 : Int) (3, 2) (4, 5) = (12, 43)
-- Stacked, the two kinds trade places: 3·5 + 2·4 + 2·(3·4) and 2·5.
#guard vsum (2 : Int) (3, 2) (4, 5) = (47, 10)
-- The tangle that changes nothing side by side is (1, 0), and stacked it is (0, 1).
#guard tsum (2 : Int) zeroT (4, 5) = (4, 5)
#guard vsum (2 : Int) infT (4, 5) = (4, 5)
-- Closing multiplies: 3 + 2·2 = 7 and 4 + 2·5 = 14 make 98.
#guard closeD (2 : Int) (12, 43) = 98
