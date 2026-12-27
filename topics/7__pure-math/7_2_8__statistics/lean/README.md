# Statistics, Lean part

- `Lean_7_2_8__Statistics.lean`: 98 theorems, namespace `StatFused`, core Lean 4.37.0-rc1, no mathlib, no sorry,
  standard axioms only. Imports `FusedAlgebra.Lean_0_1__Base`, `FusedAlgebra.Lean_0_1_2__Cube`, `FusedAlgebra.Topics.Lean_0_3_1__E`.
  The library has its own copy, `FusedAlgebra/Topics/Lean_7_2_8__Statistics.lean`, which its build compiles.
- `Lean_7_2_8__CheckStatistics.lean`: axiom check for this module alone (writes build/statistics_theorems.tsv).
- `theorems.tsv`: the 98 theorems with their axioms.
- Reused from Base (not re-proved): circK lift/comm/assoc, mpow/wpow lift, foldCirc corner expansion,
  circInv. From E: binomial, rsum. From Cube: layer.
