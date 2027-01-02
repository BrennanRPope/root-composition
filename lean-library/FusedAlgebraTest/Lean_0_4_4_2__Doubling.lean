/-
  Tests of Lean_0_4_4_2__Doubling: one operation on every level of the ladder that doubling climbs.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_4_4_2__Doubling

open Doubling

-- Numbers, dial 2: 3 + 4 + 2·12.
#guard circ (base Int) 2 3 4 = 31
-- One doubling up, complex numbers: (1 + 2i)(3 + 4i) = −5 + 10i, twice that, and 4 + 6i for the two values.
#guard circ (cx Int) 2 (1, 2) (3, 4) = (-6, 26)
-- Two doublings up order matters: the corner of i and j on dial 1 is k one way and −k the other.
#guard circ (qt Int) 1 ((0, 1), (0, 0)) ((0, 0), (1, 0)) ≠ circ (qt Int) 1 ((0, 0), (1, 0)) ((0, 1), (0, 0))
-- 0 changes nothing.
#guard circ (qt Int) 5 ((1, 2), (3, 4)) ((0, 0), (0, 0)) = ((1, 2), (3, 4))
