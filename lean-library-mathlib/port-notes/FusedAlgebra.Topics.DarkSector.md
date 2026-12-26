# FusedAlgebra.Topics.DarkSector

- `redshift_compose`, `redshift_compose_int`, `redshift_power` are exactly
  `CircleOp.slope_of_circ_equal_product_of_slopes` and `CircleOp.slope_of_circ_power_equal_power_of_slope` (with the sides swapped), so they are
  dropped rather than restated.
- `add_le_circ` and `sum_le_foldCirc` (were `multAdd_ge_add`, `foldMA_ge_sum` on `ℕ`) are
  stated in an ordered semiring and so carry nonnegativity hypotheses; on `ℕ` these are
  `Nat.zero_le`. The helper `foldCirc_nonneg` is new; it and `add_le_circ` would fit in
  `FusedAlgebra.Basic`.
- `lcdm_is_weighted_cube` is stated with `mpow z 3` on the right; `mpow_three` converts.
