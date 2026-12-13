# Gamma at whole numbers (Dec 13, 2026)

**Tree [9.2.5.4.18-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_18__Gamma.lean`

## What this is

Step 5 of the five steps toward integrals and Gamma in Root Composition Language (Brennan, Dec 13, 2026: "Yes build
those 5 steps"; "I want to work on putting integrals and gamma in the root composition language"):
Γ(n + 1) = ∫₀^∞ tⁿ e^(−t) dt = n! for every whole number n, and Γ(n + 2) = (n + 1) · Γ(n + 1), which is the rule
Γ(s + 1) = s · Γ(s) at whole s. Status: working (whole numbers done; fractional s open). Parent:
[9.2.5.4 Limits](../README.md); builds on [9.2.5.4.16](../9_2_5_4_16__number-curves/README.md) and
[9.2.5.4.17](../9_2_5_4_17__to-infinity/README.md). Lean:
[`Lean_9_2_5_4_18__Gamma.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_18__Gamma.lean),
core Lean only, no `sorry`.

## The picture

tⁿ e^(−t) is a fraction curve, tⁿ, times a number curve, e^(−t), so it is a number curve too. To find its area,
integrate by parts. The product rule says t^(n+1) e^(−t) grows by (n + 1) tⁿ e^(−t) minus t^(n+1) e^(−t). Read
backwards: the area under t^(n+1) e^(−t) is (n + 1) times the area under tⁿ e^(−t), less the end term
X^(n+1) e^(−X). Starting from ∫ e^(−t) and climbing one power at a time gives an antiderivative whose value at 0 is
−n! and whose value at X shrinks like 1/X. So the area out to X is n! plus a small end value, and the area out to
infinity is n!. One argument for every n, no case split.

Worked on partial sums of e^(−t), each step of the climb is exact: the antiderivative of tⁿ times the L-term sum is
built from t^(n+1) times the (L + 1)-term sum and the one for n with one more term.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Rising like a slope, to second order | `CloseAntiderivative`, `BoundedBy`, `close_add`, `close_neg`, `close_scale`, `close_congr` | the antiderivative hypothesis of the integral moves, and its sum, sign and scale rules |
| **yield close antiderivative of product** (candidate) | `yield_close_antiderivative_of_product` | the product rule; read backwards, integration by parts |
| Products keep slope bounds | `slopeBound_mul` | a product of bounded curves with slope bounds has one |
| Powers on [0, X] | `pow_between`, `powSlope`, `slope_pow`, `close_pow` | 0 ≤ tⁿ ≤ Xⁿ; t^(n+1) rises like (n + 1) tⁿ |
| Partial sums of e^(−t) | `negSumBound`, `expSum_neg_boundedBy`, `expSum_neg_slope`, `close_expSum_neg` | bounded, with a slope bound, each falling like minus the one before |
| A number curve times a fraction curve | `timesFraction`, `gammaCurve` | tⁿ e^(−t) on [0, X] as a number curve |
| The antiderivative by parts | `gammaAnti`, `gammaAnti_close`, `gammaAnti_at_zero` | exact for each partial sum; −n! at 0 |
| The far end | `gammaEnd`, `gammaEnd_holds`, `gammaAnti_far_end_small`, `gammaEnd_small` | its value at X, within D n/X of 0 (from xⁱ⁺¹ e^(−x) ≤ 2 (i + 1)!) |
| ∫₀^X tⁿ e^(−t) dt | `area_under_power_times_exp_neg` | n! plus the far-end value, for every fraction X ≥ 0 |
| **Γ(n + 1) = n!** | `gammaArea`, `gammaOutward`, `gammaAtSucc`, `gamma_at_succ_equal_factorial` | the areas out to 1, 2, 3, … settle on n! |
| **Γ(n + 2) = (n + 1) Γ(n + 1)** | `gamma_at_succ_recurrence` | Γ(s + 1) = s Γ(s) at whole s |

Small helpers: `expTerm_mul_fact` (the k-th term of e^x times k! is x^k), `expTerm_le_expSum`,
`expSum_neg_times_power_eventually`, `gammaConst`, `overOnePlus` and its three facts.

## What is still open

- **Γ(s) for fractional s.** t^(s−1) needs roots, or exp and log of t, as a fraction curve with a slope bound; and for
  s < 1 it blows up at 0, so the area there needs its own step, the mirror of step 4 at the near end.
- **Γ(s + 1) = s Γ(s) for fractional s.** The parts rule here already works for any curve with the bounds; what is
  missing is the curve t^s.
- **Lee–Yang.** The Gamma-centre bound (p ≥ 4) uses Γ at fractional points; this page is the whole-number base.

## Assumptions

- Whole-number powers only. The ends out to infinity are 1, 2, 3, …. Nothing here is checked only numerically.

## Known vs new

- **Known:** Euler's integral for Γ; integration by parts; Γ(n + 1) = n! and Γ(s + 1) = s Γ(s). Mathlib:
  `Real.Gamma_nat_eq_factorial`, `Real.Gamma_add_one`, `HasDerivAt.mul`,
  `intervalIntegral.integral_mul_deriv_eq_deriv_mul` (on ℝ).
- **Reframed (ours):** the route on brackets of fractions in core Lean, with every rate written down. Not new math.

## Files

- [`Lean_9_2_5_4_18__Gamma.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_18__Gamma.lean): the theorems.
