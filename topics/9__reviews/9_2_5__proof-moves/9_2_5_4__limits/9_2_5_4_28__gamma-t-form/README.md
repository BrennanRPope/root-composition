# Γ's t-form on [α, β] by power substitution (Dec 14, 2026)

**Tree [9.2.5.4.28-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_28__GammaTForm.lean`

## What this is

Γ's usual form, ∫ t^(s−1) e^(−t) dt, on a stretch [α^q, β^q] away from 0, for s = (n + 1)/q: its area equals q times
the area of u^n·e^(−u^q) on [α, β], the height Γ at fractions was built from
([9.2.5.4.21](../9_2_5_4_21__gamma-at-fractions/README.md)). The fifth part of the bridge to Γ as an integral over t
(Brennan, Dec 14, 2026: "Yes, build those"). Status: working. Parent: [9.2.5.4 Limits](../README.md).
Lean: [`Lean_9_2_5_4_28__GammaTForm.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_28__GammaTForm.lean), core Lean only, no `sorry`.

## The picture

Stretch the ruler: t = u^q. A box of width w on the u-ruler becomes a box of width u_(k+1)^q − u_k^q on the t-ruler,
which sits between q·u_k^Q·w and q·u_(k+1)^Q·w. On it, the t-height t^(n/q)·t^(−Q/q)·e^(−t) is u^n·e^(−u^q) with
one factor u^Q moved to the width. So every box sum on the t-ruler is pinned between q times box sums on the
u-ruler, and those close in: the two areas differ by exactly the stretch q.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Power substitution, any curve | `yield_equal_area_by_substitution_of_rising_falling_power_map` (candidate move; move review round 2, Dec 14, 2026: "Generalize it"), `powerPullback` | for any rising-times-falling height R(t)·F(t), its area on [α^q, β^q] ≈ q · area of u^Q·R(u^q)·F(u^q) on [α, β] |
| Setting: Γ's height | `yield_equal_area_by_substitution_of_gamma_height`, `pullback_tSide_height` | t-area on [α^q, β^q] ≈ q · area of u^n·e^(−u^q) on [α, β] |
| Both sides as rising times falling | `uSide`, `tSide`, `uCurve_area_equal_uSide` | u^(n+Q) times u^(−Q)·e^(−u^q); t^(n/q) times t^(−Q/q)·e^(−t) |
| Width of a stretched box | `pow_succ_sub_between` | q·v^Q·(u − v) ≤ u^q − v^q ≤ q·u^Q·(u − v) |
| Box sums compared | `scaled_pullback_floor_le_area`, `area_le_scaled_pullback_ceiling`, `scaled_grid_sums_close`, `grid_sums_around_area` | t-area between q times u-floor and u-ceiling sums, which close in |
| Pieces along a map | `mapPieces`, `mapPieces_ok`, `mapPieces_sum`, `mapPieces_end` | the cuts u_k^q as box pieces on the t-ruler |

## Assumptions

- 0 < α ≤ β are fractions; s = (n + 1)/q with q = Q + 1. The ends are q-th powers α^q, β^q.
- The t-heights use the fraction powers of pages 9.2.5.4.24 and 9.2.5.4.25.

## Known vs new

- **Known:** change of variables in an integral, ∫ f(t) dt = ∫ f(φ(u)) φ′(u) du. Mathlib:
  `intervalIntegral.integral_comp_mul_deriv`.
- **Reframed (ours):** for box areas of brackets of fractions in core Lean, with the stretch read off the box widths.
  Not new math.

## Files

- [`Lean_9_2_5_4_28__GammaTForm.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_28__GammaTForm.lean): the theorems.
