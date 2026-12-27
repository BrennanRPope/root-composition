# Lean for this page

> **Names:** some words or symbols on this page (mult-add, wall) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** a guide to [Lean_7_2_4__DiffGeometry.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_2_4__DiffGeometry.lean), which holds the theorems of
[the page above](../README.md). The file is in the library (namespace `DiffGeometry`), so the library build compiles
it: core Lean only, no `sorry`, standard axioms.

Sections: (1) turns of t² + Kx² = 1 keep the form, and the central chart composes by F(0, K);
flat case adds; (2) doubling 2a/(1 − da²) (Poincaré → Klein, stereographic → gnomonic) respects the
law, in cleared numerator/denominator form; (3) 4d − p² is chart-free and scales by λ²; values for
the circle operation ∘₁ (called mult-add before 1.0), the dial, tangent, velocity, parity; real walls give negative curvature; (4) cross-ratio
with the walls is the lens; (5) isometries of
(dx² + dy²)/y², wall on the horizon (the circle operation as dilations is
`EllipticS3.circ_is_1x1`, in another library file); (6) Möbius and Einstein addition agree on a line.
Left to checks.py (needs real numbers): Gaussian curvatures, arc lengths, Cayley–Klein logs,
Ungar's 2-D doubling, Gauss–Bonnet.
