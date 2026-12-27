# Lean for this page

**What this is:** a guide to [Lean_7_2_5__Numerical.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_2_5__Numerical.lean), which holds the theorems of
[the page above](../README.md). The file is in the library (namespace `Numerical`), so the library build compiles
it: core Lean only, no `sorry`, standard axioms.

Main results: `relerr_mul`, `relerr_mul3`, `relerr_div` (relative errors compose by ∘₁ and ⊟),
`theta_is_fold`, `chain_eq`, `theta_bound` (Higham's Lemma 3.1 as a circle-operation fold), `gamma_lift`,
`gamma_bound` ((1+u)^n − 1 ≤ nu/(1 − nu), multiplied out), `lift_amplifier`, `inverse_sensitivity`,
`sterbenz_window_pos/neg` (the inverse is within a factor 2 of −a when 1/2 ≤ 1 + a ≤ 2),
`newton_residual`, `newton_iter_residual` (residual −(−e₀)^(2ⁿ)), `gold_eq` (Goldschmidt),
`hornerCirc_eq`, `horner_cube`, `composition_power_equal_nested_polynomial_evaluation`, `bernoulli`.
Floating point itself is not modelled; the float64 behaviour is checked in ../checks.py.
