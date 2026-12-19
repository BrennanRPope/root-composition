# Watson's lemma with its error (Dec 17, 2026)

**Tree [9.2.5.4.51-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_51__WatsonError.lean`

## What this is

Rung 7 on the bound ladder toward Lee–Yang ([docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md)):
Watson's lemma, in the form that carries its error. A curve on t > 0 that stays within K·t^(λ+N−1)·e^(−xt) of the main
height Σ_{n<N} aₙ·t^(λ+n−1)·e^(−xt) has an area out to infinity, and that area is within K·x^(−(λ+N))·Γ(λ+N) of
Σ_{n<N} aₙ·x^(−(λ+n))·Γ(λ+n). It uses Γ with a rate ([9.2.5.4.47](../9_2_5_4_47__gamma-with-rate/README.md)) and Γ's
shells ([9.2.5.4.33](../9_2_5_4_33__gamma-of-number/README.md)), and adds one candidate move, the comparison test
`yield_area_to_infinity_within_dominating_area_to_infinity`. Status: working. Parent:
[9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_51__WatsonError.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_51__WatsonError.lean),
core Lean only, no `sorry`, no real-number type.

## The picture

![A curve inside the band main ± error, and the gap between its area and the main sum under the bound for N = 1, 2, 3](figures/watson-error.png)

- **A band around the main height** (left). Take h(t) = t^(−1/2)/(1 + t). Since 1/(1 + t) = 1 − t + t² − …, with a
  leftover after N terms of at most t^N for every t > 0, the curve e^(−xt)·h(t) stays inside the band
  main ± t^(N−1/2)·e^(−xt). That is the theorem's only hypothesis, and it holds at every t at once.
- **Areas follow the band** (right). Each term's area is x^(−(λ+n))·Γ(λ+n) (Γ's area, stretched by the ruler x), and the
  band's half-width has area Γ(λ+N)·x^(−(λ+N)). So the curve's area is within that of the main sum. The dots are the
  real gaps for N = 1, 2, 3 and x from 1 to 40; each sits under its line.
- **How the proof goes.** The remainder (curve minus main) is squeezed between minus and plus the error curve on
  every piece. The comparison test carries that squeeze out to infinity, and the main sum's area is the sum of its
  terms' areas, each a stretched Γ.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Comparison test (candidate move) | `yield_area_to_infinity_within_dominating_area_to_infinity`, `DominatedPieces` | pieces of any sign between ± a curve held by shell bounds settle out to infinity, between ± that curve's area |
| Stretched shells | `Stretch.stretch`, `Stretch.stretch_toInfinity` | M·f(cx) has f's shells with ends over c; its area to infinity is M times f's |
| Rate shells | `rateShells`, `rateShells_toInfinity` | k·t^(s−1)·e^(−xt) as stretched Γ shells, area k·x^(−s)·Γ(s) |
| Signed sums of box heights | `addHeights`, `negHeights`, `scaleHeights`, `smulHeights` and their `area_` lemmas | areas add, negate and scale with the heights |
| Closeness through sums | `Within`, `within_add`, `within_neg`, `within_mul` | two numbers within t stay within under sums and signed multiples |
| Curves on t > 0 | `HalfLineCurve`, `HalfLineCurve.piece_join` | heights and box heights on every piece [p, q], p > 0 |
| The setting | `LaplaceExpansionSetting`, `Hugs` | λ ≥ σ > 0, x > 0, coefficients aₙ, N terms, K ≥ 0; the curve within the error height of the main height |
| The remainder | `remainder` | curve minus main, on every piece, between ± the error curve's piece |
| The curve's area to infinity | `curveOutward`, `curve_toInfinity` | steps settle with tail a constant over j + 1, on the main sum plus the remainder |
| Watson's lemma with its error | `LaplaceExpansionSetting.yield_area_to_infinity_within_error_of_main_sum` | the area is within K·x^(−(λ+N))·Γ(λ+N) of Σ aₙ·x^(−(λ+n))·Γ(λ+n) |

The figure's printout ([`figures_output.txt`](figures_output.txt)) checks the example numerically: for x = 1 to 40
and N = 1, 2, 3, every gap is under its bound.

## Assumptions

- λ is a number with a fraction σ > 0 below it, x is a fraction above 0, the coefficients aₙ are fractions of any
  sign, and K ≥ 0 is a fraction.
- The curve is given by its heights and by box heights on every piece [p, q] with p > 0, and stays within
  K·t^(λ+N−1)·e^(−xt) of the main height at **every** t > 0. That global hypothesis is what gives an error bound for
  every x > 0; the usual asymptotic form, which only asks for closeness near t = 0 and growth control far out, is a
  later step (it splits the line at one point, where the two hypotheses change).
- Γ is page 9.2.5.4.33's, read through page 47's rate setting. The figure's numbers are floating-point illustrations,
  not part of the proof. No real-number type in the Lean.

## Known vs new

- **Known:** Watson's lemma (G. N. Watson, 1918) gives the asymptotic series of a Laplace integral; the form with an
  explicit error bound for a hypothesis holding at every t is standard (for example F. W. J. Olver, *Asymptotics and
  Special Functions*, 1974, chapter 3). The comparison test, linearity of the integral and the substitution t ↦ xt
  are textbook analysis (Mathlib: `MeasureTheory.norm_integral_le_of_norm_le`, `integral_add`,
  `Real.integral_rpow_mul_exp_neg_mul_Ioi`).
- **Reframing:** proved on brackets of fractions in core Lean, with every integral built from shell bounds; the
  comparison test is recorded as a candidate move. Nothing here is new math.

## Files

- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt), [`figures/watson-error.png`](figures/watson-error.png)
