# Lean for this page

> **Names:** some words or symbols on this page (mult-add, wall) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** a guide to [Lean_7_1_5__CategoryTheory.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_1_5__CategoryTheory.lean), which holds the theorems of
[the page above](../README.md). The file is in the library (namespace `CategoryTheory`), so the library build compiles
it: core Lean only, no `sorry`, standard axioms.

Contents: `These α β` (A ∘₁ B); Option(These α β) ≅ Option α × Option β with both round trips; Option Empty
is a point; functor laws; naturality; unit (These Empty β ≅ β); symmetry; associativity (7 corners each way);
tagged dial `TheseK` with 1 + K×(A ∘ₖ B) ≅ (1 + K×A) × (1 + K×B); Par: Kleisli composition, partial
projections, pairing, the product's universal property (fst_pair, snd_pair, pair_unique), Empty as zero object;
counting (all values listed, length = a ∘₁ b, completeness); wedge + smash; align: length = max, both inputs
recovered, zip = the both-part; cell polynomials: evaluation is multiplicative under products, reduced count
combines by the circle operation ∘₁ (called mult-add before 1.0) at every t, spheres at (−1)ⁿ, circle is the wall, torus cells 1-2-1, χ̃(S²×S²) = 3, suspension split count.
