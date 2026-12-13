# Γ at fractions, out to infinity (Dec 13, 2026)

**Tree [9.2.5.4.21-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_21__GammaAtFractions.lean`

## What this is

Step 3 of the road to Gamma at fractional points (Brennan, Dec 13, 2026: "Yes let's go!"): Γ(p/q) as a number, for
every fraction p/q, by Γ(p/q) = q · ∫₀^∞ u^(p−1) e^(−u^q) du, with the check that q = 1 gives back n!. Status:
working (step 3 of 4). Parent: [9.2.5.4 Limits](../README.md); builds on
[9.2.5.4.18](../9_2_5_4_18__gamma/README.md), [9.2.5.4.19](../9_2_5_4_19__number-curve-rules/README.md) and
[9.2.5.4.20](../9_2_5_4_20__chain-rule/README.md). Lean:
[`Lean_9_2_5_4_21__GammaAtFractions.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_21__GammaAtFractions.lean),
core Lean only, no `sorry`.

## The picture

Put t = u^q in Euler's integral. The curve t^(s−1) e^(−t), which blows up at 0 when s < 1, becomes
q · u^(p−1) e^(−u^q): whole powers only, flat and finite at 0. Its areas out to 1, 2, 3, … settle: past u = 1,
u^q ≥ u, so the curve sits between 0 and u^(p−1) e^(−u), whose far pieces shrink like 1/X (page 9.2.5.4.18). One
argument for every p and q, no case split, and no separate step near 0.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| u^n e^(−u^q), q = Q + 1 | `fracCurve`, `fracCurve_value` | as a number curve on [0, X], heights u^n · e^(−u^q) |
| e^(−y) ≤ e^(−x) for 0 ≤ x ≤ y | `exp_neg_antitone` | from e^(−x) = e^(−y) e^(y−x) and e^(y−x) ≥ 1 |
| The far pieces | `gammaPiece_le`, `fracPiece_between` | between 1 + j and 1 + m: at least 0, at most 2 D/(1 + j) |
| The areas settle | `fracArea`, `fracArea_settle`, `fracOutward` | areas out to 1, 2, 3, … within 2 D/(1 + j) of each other |
| **Γ((n + 1)/(Q + 1))** | `gammaAtFraction` | (Q + 1) times the area out to infinity |
| **Check: q = 1** | `gamma_at_fraction_over_one_equal_factorial` | Γ((n + 1)/1) = n!, the whole-number Γ of page 9.2.5.4.18 |
| Helpers | `value_equal_of_holds`, `timesFraction_value_equal`, `zeroCurve`, `scale_le_scale_of_nonneg`, `scale_one_equal`, `sub_le_ofRat`, `one_le_pow`, `le_pow_succ` | heights of products, the flat curve, scaling order |

## What is still open

- Γ(s + 1) = s Γ(s) at every fraction s, by parts: step 4.
- Γ(kp/kq) = Γ(p/q): the same fraction written two ways gives the same number. It needs a change of variables
  u = v^k; the chain rule move covers it, not built yet.
- The bridge to the t-form ∫₀^∞ t^(s−1) e^(−t) dt needs t^s for fractional s.

## Assumptions

- p and q are whole numbers with p ≥ 1 and q ≥ 1 (n = p − 1, Q = q − 1). The ends out to infinity are 1, 2, 3, ….
  Nothing here is checked only numerically.

## Known vs new

- **Known:** Euler's integral for Γ and the substitution t = u^q. Mathlib: `Real.Gamma`, `Real.Gamma_nat_eq_factorial`,
  `integral_comp_rpow_mul` style substitutions (on ℝ).
- **Reframed (ours):** Γ at fractions built on brackets of fractions in core Lean, with every rate written down, and
  the substitution used to keep whole powers and avoid the blow-up at 0. Not new math.

## Files

- [`Lean_9_2_5_4_21__GammaAtFractions.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_21__GammaAtFractions.lean): the theorems.
