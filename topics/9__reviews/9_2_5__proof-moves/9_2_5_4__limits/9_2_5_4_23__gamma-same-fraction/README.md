# Γ(kp/kq) = Γ(p/q): Gamma depends only on the fraction (Dec 13, 2026)

**Tree [9.2.5.4.23-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_23__GammaSameFraction.lean`

## What this is

The same fraction written two ways gives the same Γ, so Γ(2/4) = Γ(1/2) (Brennan, Dec 13, 2026: "Prove it next",
"Start it"). Status: working (proved; the bridge to t^s is later). Parent: [9.2.5.4 Limits](../README.md); builds on
[9.2.5.4.21 Γ at fractions](../9_2_5_4_21__gamma-at-fractions/README.md) and [9.2.5.4.22 Γ step](../9_2_5_4_22__gamma-step/README.md).
Lean: [`Lean_9_2_5_4_23__GammaSameFraction.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_23__GammaSameFraction.lean),
core Lean only, no `sorry`.

## The picture

Γ(p/q) is q times the area under u^(p−1) e^(−u^q). For kp/kq the curve is v^(kp−1) e^(−v^(kq)). Put u = v^k: the
second curve out to Y is the first curve out to Y^k, squeezed sideways, and its area is 1/k of the first. The factor
kq in front of the second area makes up the 1/k, so both Γs are the same number. It is checked term by term on the
e^(−t) series: each term's antiderivative v^(kN)/(kN) is (1/k) · u^N/N at u = v^k. One argument for every fraction
and every k.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| **New candidate move** | `yield_area_equal_scaled_area_by_scaled_antiderivative_rises` | if, curve by curve, d's antiderivative rises r times as much as c's, then area d = r · area c |
| Series antiderivatives | `seriesPrim`, `seriesPrim_close`, `seriesPrim_zero` | u^n times the first L terms of e^(−u^q) has antiderivative Σ (−1)^i/i! · u^(n+qi+1)/(n+qi+1) |
| The substitution, term by term | `seriesPrim_scaled` | the kp/kq antiderivative at v is 1/k times the p/q antiderivative at v^k |
| Out to any end | `area_at_scaled_fraction` | ∫₀^Y v^(kp−1) e^(−v^(kq)) dv = (1/k) ∫₀^(Y^k) u^(p−1) e^(−u^q) du |
| Out to infinity | `fracArea_at_scaled_fraction`, `scaledEnd`, `scaledEnd_cast` | the end 1 + j for kp/kq matches the end (1 + j)^k for p/q |
| **Γ(kp/kq) = Γ(p/q)** | `gamma_at_fraction_depends_only_on_fraction` | for p = n + 1, q = Q + 1, k = K + 1 |
| Check | `gamma_two_quarters_equal_gamma_half` | Γ(2/4) = Γ(1/2) |
| Helpers | `pow_mul_exp`, `expTerm_mul`, `close_scale_any`, `close_same_rise`, `fracCurve_approx`, `pow_of_scaled_exponent`, `area_equal_of_ends_equal`, `le_scaledEnd` | powers of powers, series terms, antiderivatives |

## What is still open

- A general change-of-variables move for areas (any rising curve u = g(v)) is not built; this proof matches
  antiderivatives series term by term, which works because every term is a whole power.
- The bridge to the t-form ∫₀^∞ t^(s−1) e^(−t) dt needs t^s for fractional s, from exp and log.
- Γ(1/2) = √π is not attempted here.

## Assumptions

- p = n + 1, q = Q + 1 and k = K + 1 are whole numbers at least 1; the ends out to infinity are 1, 2, 3, …. Nothing
  here is checked only numerically.

## Known vs new

- **Known:** Γ depends only on its argument, and the substitution u = v^k in an integral. Mathlib: `Real.Gamma` is a
  function of a real number, and `intervalIntegral.integral_comp_mul_deriv` is change of variables.
- **Reframed (ours):** here Γ takes the fraction as two whole numbers, so this has to be proved; it is done on
  brackets of fractions in core Lean, with whole powers only. Not new math.

## Files

- [`Lean_9_2_5_4_23__GammaSameFraction.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_23__GammaSameFraction.lean): the theorems.
