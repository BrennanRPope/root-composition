# Lean for this page

> **Names:** some words or symbols on this page (wall) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** a guide to [Lean_7_2_2__ComplexAnalysis.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_2_2__ComplexAnalysis.lean), which holds the theorems of
[the page above](../README.md). The file is in the library (namespace `ComplexAnalysis`), so the library build compiles
it: core Lean only, no `sorry`, standard axioms. Names with a prefix are facts from other library files.

Sections: spin and stretch about the wall (`CircleOp.slope_of_circ_equal_product_of_slopes`, spin_about_wall, step_is_turned_w, wall_distance_mul, circle_closed,
circle_equation); affine maps fixing −1 (affine_fixing_wall); circle roots of 0 (mroot_of_unity, gauss_root_four,
eis_root_three, totals); Möbius landscape (fixed_points_are_walls, trans_compose, trans_det, trans_type, two_walls_lift,
cayley_tan, double_wall_adds); products (fold_wall_iff_int, corner_bound, fold_bound); Tate gluing (tate_glue).
Not in Lean (no reals or exp in core): log branch and winding, e^z − 1 petals and the ripple a1, sine and Gamma products,
argument principle. Those are checked in checks.py.
