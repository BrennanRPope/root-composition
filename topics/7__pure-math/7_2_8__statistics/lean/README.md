# Lean for the statistics page

**What this is:** the axiom check for [Lean_7_2_8__Statistics.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_2_8__Statistics.lean), which holds the theorems of
[the page above](../README.md). The file is in the library (namespace `StatFused`): core Lean only, no `sorry`, standard axioms.

- `Lean_7_2_8__CheckStatistics.lean`: axiom check for this module alone (writes build/statistics_theorems.tsv).
- `theorems.tsv`: the theorems with their axioms.
- Reused from Base (not re-proved): circK lift/comm/assoc, mpow/wpow lift, foldCirc corner expansion,
  circInv. From E: binomial, rsum. From Cube: layer.
