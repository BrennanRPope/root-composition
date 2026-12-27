# Lean for this page

> **Names:** some words or symbols on this page (mult-add, wall) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** a guide to [Lean_7_2_7__MeasureProbability.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_2_7__MeasureProbability.lean), which holds the theorems of
[the page above](../README.md). The file is in the library (namespace `MeasureProbability`), so the library build compiles
it: core Lean only, no `sorry`, standard axioms.

Parts: (1) Sugeno λ-measure as the dial fold: Möbius corners and the 3-atom expansion; its disjoint union, lift, scale, λ = 0 and λ = −1 cases are facts from other library files (`Moves.Borrowed.aggregate_append`, `CircleOp.slope_of_circK_aggregate_equal_product_of_slopes`, `DialPointProcesses.fold_scale`, `CircleOp.aggregate_zero_eq_sumL`, `DialPointProcesses.fold_fermion`); (2) two-atom normalization, its sign, multiplicative inclusion–exclusion, duality with weight `circInv λ`, involution, q* = 1/q, equal atoms = g·[m]_q; (3) the wall: `wall_blocks`, `wall_list`, `no_norm_past_wall`, sure atom at λ = −1; (4) odds of an "or" and odds against an "and" combine by the circle operation ∘₁ (called mult-add before 1.0); (5) independent product distributions, `indep_dial` (E[X ∘ₖ Y] = EX ∘ₖ EY), `dial_gap_cov` (gap = k·Cov), `martingale_step`; (6) Yor's formula, discrete.
