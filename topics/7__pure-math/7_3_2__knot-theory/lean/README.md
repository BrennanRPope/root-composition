# Lean for this page

> **Names:** some words or symbols on this page (wall) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** a guide to [Lean_7_3_2__KnotTheory.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_3_2__KnotTheory.lean), which holds the theorems of
[the page above](../README.md). The file is in the library (namespace `KnotTheory`), so the library build compiles
it: core Lean only, no `sorry`, standard axioms.

Contents: tangle algebra (tsum, vsum, closures) on any `Lean.Grind.CommRing`; the lift law
closure_of_tangle_sum_equal_product_of_closures (connected sum) and walls; twist_formula ([n] = Aⁿ[0] + Aⁿ⁻²[n]_q[∞], q = −A⁻⁴);
walls_merge / loop_zero / q_one (A⁴ = −1); potts_Q; quantum_integer_of_product_equal_product_with_second_base_raised_to_first_factor ([pq]_t = [p]_t[q]_(t^p)),
alexander_T2; field section: ratio_dial (sum is the d-dial in g/f), lift_is_closing, stack_dial,
twist_step_y (y ↦ qy + 1), stack_step_y, twists_on_circle, twists_close, conway_twist,
conway_add, conway_stack; integer continued fractions (rational_fractions, SL(2,ℤ) steps);
Laurent-bracket kernel computations showing the tangle algebra reproduces the PD-code brackets
of QAcross.Knots (trefoil, figure-eight twice, cinquefoil).
