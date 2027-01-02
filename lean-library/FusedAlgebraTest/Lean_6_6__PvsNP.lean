/-
  Tests of Lean_6_6__PvsNP: the operation on two-valued logic.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Lean_6_6__PvsNP

open PvsNP Circ

-- Exclusive or for the sum and "and" for the product make "or".
#guard [(false, false), (false, true), (true, false), (true, true)].map (fun pair => gf2Circle pair.1 pair.2) = [false, true, true, true]
