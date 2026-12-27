# Lean for the groups and Lie page

**What this is:** a guide to the sections of [Lean_7_1_3__GroupsLie.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_1_3__GroupsLie.lean), which holds the theorems of
[the page above](../README.md). The file is in the library (module `FusedAlgebra.Topics.Lean_7_1_3__GroupsLie`, namespace `GroupsLie`),
so the library build compiles it: core Lean only, no `sorry`, standard axioms.

It uses the library's 2×2 matrix and defines one record of its own, `Fld` (fields α + βx + γx²).

Sections: (1) landscape law as a Möbius product, mob a = I + aX, X² = pX − qI;
(2) the θ-lift (1 + aθ)(1 + bθ), multiplicative norm, rate law, invariant ruler;
(3) Lie's fields α + βx + γx²: bracket, Jacobi, ad-invariant form β² − 4αγ;
(4) chart changes keep p² − 4d; (5) the dial in the ax+b group; (6) the matrix circle-operation commutator
= bracket; (7) finite clocks mod 5, 7, 11, 13 by `decide`, Mersenne powers, circle counts.
