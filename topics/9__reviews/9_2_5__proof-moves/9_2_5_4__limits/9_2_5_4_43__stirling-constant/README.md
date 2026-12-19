# Stirling's constant from Wallis ratios (Dec 15, 2026)

**Tree [9.2.5.4.43-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_43__StirlingConstant.lean`

## What this is

The shared end of rung 4 of the bound ladder toward Lee–Yang: the number C that the Stirling gaps settle on
([9.2.5.4.42](../9_2_5_4_42__stirling-remainder/README.md)) is log √(2π), once a route pins π between Wallis ratios.
On Dec 15, 2026 two routes were tried side by side, one through Gamma
and one through Wallis, to see which reads better at the end. Both were built, and both were kept, each as the source of its own rules. The constant is proved once, through Gamma on [9.2.5.4.44](../9_2_5_4_44__half-gamma-steps/README.md); Wallis' integrals stay on [9.2.5.4.45](../9_2_5_4_45__wallis-sine-powers/README.md) as the source of the reciprocal rule. No new move.
Status: working. Parent: [9.2.5.4 Limits](../README.md); the ladder is on
[docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md). Lean:
[`Lean_9_2_5_4_43__StirlingConstant.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_43__StirlingConstant.lean), core Lean only, no `sorry`.

## The picture

![The Wallis ratio closing in on π, and the gaps closing in on log 2π](figures/stirling-constant.png)

- **The Wallis ratio** is w(n) = 16ⁿ·(n!)⁴ / (n·((2n)!)²), a fraction for every n.
- **Log turns it into gaps.** Its products become sums, and the n log n and n terms cancel exactly:
  log(2·w(n)) = 4·d(n) − 2·d(2n), with d the Stirling gap (right panel).
- **The gaps are pinned.** Each sits within 1/(12n) of C, so log(2·w(n)) is within 1/(3n) of 2C.
- **So a pin on π pins C.** If a route shows π ≤ w(n) ≤ (1 + 1/(k + 1))·π at some n ≥ k + 1, for every k (left
  panel), the only number left for 2C is log 2π, so e^(2C) = 2π.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The ratio | `centralBinomialRatio`, `centralBinomialRatio_pos` | w(n) = 16ⁿ·(n!)⁴·(n·((2n)!)²)⁻¹, above 0 |
| Log of a power | `log_pow` | log xᵐ = m·log x |
| The middle share | `middleShare`, `middleShare_factorials`, `centralBinomialRatio_mul_middle` | cₙ = (2n)!/(4ⁿ(n!)²) built step by step, and w(n) = 1/(n·cₙ²), the form both routes pin |
| The identity | `log_two_centralBinomialRatio` | log(2·w(n)) = 4·d(n) − 2·d(2n) |
| Its pins | `log_two_centralBinomialRatio_le`, `le_log_two_centralBinomialRatio` | within the Stirling staircases of 4C − 2C |
| Steps proved elsewhere, cited here since Dec 18, 2026 | `ToInfinity.inv_le_inv_of_le` ([9.2.5.4.17](../9_2_5_4_17__to-infinity/README.md)), `OrderedFieldFacts.eq_of_mul_eq_one` (shared) | 0 < p ≤ q gives 1/q ≤ 1/p, which turns n ≥ k + 1 into 1/n ≤ 1/(k + 1) in the pins; x · y = 1 and x · z = 1 give y = z (used on [9.2.5.4.44](../9_2_5_4_44__gamma-half-steps/README.md) to read w(n) off its pin). Picture: a rectangle of area 1 gets lower as it gets wider; of all rectangles with one side x, only one has area 1 |
| **The constant** | `exp_of_twice_stirling_constant_equal_two_pi` | from any pin of π between Wallis ratios along n ≥ k + 1, e^(2C) ≈ 2π |

The figure's printout checks the pin and the identity numerically ([`figures_output.txt`](figures_output.txt)).

## Assumptions

- The theorem takes the pin as a hypothesis: for every k, some N(k) ≥ k + 1 with π ≤ w(N(k)) ≤ (1 + 1/(k + 1))·π.
  The Gamma route proves it at N(k) = (k + 1)².
- log, exp and π are the bracket numbers of pages 9.2.5.4.6, 9.2.5.4.32 and 9.2.5.4.7; the gaps and C are page
  9.2.5.4.42's. No real-number type.

## Known vs new

- **Known:** Stirling's constant √(2π) (de Moivre and Stirling, 1730), Wallis' product (1656). Mathlib:
  `Stirling.stirlingSeq'_tendsto_sqrt_pi`, `Real.Wallis.W`.
- **Reframed (ours):** the exact identity log(2·w(n)) = 4·d(n) − 2·d(2n) used as the bridge, on brackets of fractions in
  core Lean. Not new math.

## Files

- [`Lean_9_2_5_4_43__StirlingConstant.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_43__StirlingConstant.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/stirling-constant.png`](figures/stirling-constant.png); its printout is
  [`figures_output.txt`](figures_output.txt).
