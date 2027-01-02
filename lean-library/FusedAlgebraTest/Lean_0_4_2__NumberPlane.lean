/-
  Tests of Lean_0_4_2__NumberPlane: a product on two dials, one part at a time.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_0_4_2__NumberPlane

open SimpleLaws

-- (3 + 2u)(4 + 5u) = 12 + 23u + 10u², with u² = 2u − 3. The plain part sees only q, the u part only k.
#guard mre 3 3 2 4 5 = -18
#guard mu 2 3 2 4 5 = 43
#guard mre 0 3 2 4 5 = 12
#guard mu 0 3 2 4 5 = 23
#guard norm 2 3 3 2 = 33
