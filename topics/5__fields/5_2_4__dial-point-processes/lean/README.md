# Lean: DialPointProcesses

> **Names:** some words or symbols on this page (mult-add, wall) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** a guide to the parts of [Lean_5_2_4__DialPointProcesses.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_5_2_4__DialPointProcesses.lean),
which holds the theorems of [the page above](../README.md). The file is in the library (namespace `DialPointProcesses`), so the
library build compiles it: core Lean only, no `sorry`, standard axioms.

Parts: (1) the fermion dial, scaling and swapping a fold, a wall eigenvalue fills the region (the hole lift 1 + k·fold = ∏(1 + kμ) is the library's `CircleOp.slope_of_circK_aggregate_equal_product_of_slopes`);
(2) mode variance μ(1 + kμ), Var = Σμ + kΣμ² (Fano line), sub/super-Poisson, second factorial moment;
(3) superposition (k, K) × c = (k/c, cK) and its variance; (4) tilt ruler and the lens law at
p = 1 + 2kμ, d = kμ(1 + kμ), parabola p² − 4d = 1, named points (the circle operation ∘₁ (called mult-add before 1.0), union of failures,
velocity addition with speed limit 2), particle-hole symmetry.
