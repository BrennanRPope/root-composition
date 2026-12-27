# Lean for the functional analysis page

> **Names:** some words or symbols on this page (mult-add, wall) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** a guide to the sections of [Lean_7_2_3__FunctionalAnalysis.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_2_3__FunctionalAnalysis.lean), which holds the theorems of
[the page above](../README.md). The file is in the library (module `FusedAlgebra.Topics.Lean_7_2_3__FunctionalAnalysis`, namespace
`FunctionalAnalysis`), so the library build compiles it: core Lean only, no `sorry`, standard axioms.

- Operator laws are proved over a general noncommutative `[Lean.Grind.Ring R]` with the operator circle operation ∘₁ (called mult-add before 1.0) `opCirc a b = a + b + a*b`
  (local notation ◯ₒ, because the library's ◯ needs a commutative semiring); `opCirc_comm_eq` shows it is ◯ when R is commutative.

Sections: lift and wall (op_lift, op_assoc, wall_left/right, wall_no_quasi_inverse); quasi-inverses (perlis_iff,
quasi_inverse_unique, qi_of_inverse, jacobson_circle, qi_reverse, resolvent_identity); Neumann series (neumann_miss,
neumann_miss_right, nilpotent_quasi_inverse, square_zero_qi, cube_zero_qi); commuting, conjugation, characters, dial
(op_comm_of_commute, op_conj, character_op, op_dial_lift); noncommuting nilpotent pair on 2×2 records (tr_circ_swap,
det_circ_swap, nilpotent_pair, nilpotent_pair_noncomm, nilpotent_pair_sixth_root); gap probabilities (gap_fold,
fredholm_fold).
Not in Lean (needs analysis): norms, spectra of infinite operators, Volterra, Fredholm determinants of integral operators,
random matrices. Those are checked in checks.py.
