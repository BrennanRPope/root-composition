# Elliptic curves lead

**Tree [7.4.2-S](../../../docs/TREE.md)** · solid · 7 Pure-math branches › 7.4 Numbers and primes

Page: [page/index.html](page/index.html), a copy you can open in a browser.

Listed in [INDEX.md](../../../INDEX.md) under Other branches and fields.

## Changing coordinates (Dec 27, 2026)

[`Lean_7_4_2__ChangeOfCoordinates.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_7_4_2__ChangeOfCoordinates.lean) slides, tilts and
rescales the plane under a cubic y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆, over any commutative ring and with no division.

- **The rules are the substitution** (`equation_in_new_coordinates_equal_power_times_new_equation`): putting x = u²X + r and
  y = u³Y + s·u²X + t into one equation gives u⁶ times the other.
- **Two numbers only get rescaled** (`fourth_power_of_scale_times_fourth_invariant_equal_original_fourth_invariant`,
  `twelfth_power_of_scale_times_discriminant_equal_original_discriminant`): u⁴c₄' = c₄ and u¹²Δ' = Δ.
- **When Δ and c₄ share no factor, Δ is as small as it gets** (`discriminant_is_smallest_for_curve_when_invariants_share_no_factor`):
  every other whole-number equation of the curve has discriminant d¹²·Δ for a whole number d. Write the scale as m/n in lowest
  terms. Then m divides both Δ·n¹² and c₄·n¹², so it divides n¹², and it shares nothing with n, so it is 1 or −1. No prime is ever
  picked out.

**Assumptions:** none beyond the ring; the last fact is about whole-number coefficients and fractional changes of coordinates.

**Known vs new:** all known (Silverman, *The Arithmetic of Elliptic Curves*, Table III.1.2 and Remark VII.1.1; Mathlib
`WeierstrassCurve.VariableChange` and `IsMinimal`). Only the form is ours: one statement for all primes at once.
