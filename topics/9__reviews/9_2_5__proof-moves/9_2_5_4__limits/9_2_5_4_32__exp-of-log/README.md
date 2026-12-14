# e^(log t) = t (Dec 14, 2026)

**Tree [9.2.5.4.32-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_32__ExpOfLog.lean`

## What this is

e undoes log: for every fraction t above 0, e^(log t) = t, so t^1 = t for the power of a number of
[9.2.5.4.30](../9_2_5_4_30__power-of-a-number/README.md). Step 3 of Brennan's ask for t^s at every number s
("Build area log", Dec 14, 2026, then e^(log t) = t). Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_32__ExpOfLog.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_32__ExpOfLog.lean),
core Lean only, no `sorry`.

## The picture

Brennan, Dec 14, 2026: "The more geometric proofs, the better." The proof is two pictures and a chain.

- **Boxes under 1/x.** On a step from a to b the area under 1/x (that is, log b − log a, page
  [9.2.5.4.31](../9_2_5_4_31__area-log/README.md)) sits between the inner box (b − a)/b and the outer box (b − a)/a.
- **e above its tangent line.** e^u ≥ 1 + u, and for small u, e^u ≤ 1/(1 − u).
- **The chain.** Cut [1, y] into N equal steps of width Δ. On each step the two pictures pin e^(rise of log)
  between two ratios of cut points. Multiplied along the steps the ratios cancel, leaving
  (y + Δ)/(1 + Δ) ≤ e^(log y) ≤ (y − Δ)/(1 − Δ). More steps, closer to y.
- **Every t, no cases.** t = (t + 1)/(1 + 1/t), both parts at least 1, and log of a product is the sum of logs.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Inner and outer boxes | `yield_log_rise_between_inner_and_outer_box_areas` (candidate move) | (b − a)/b ≤ log b − log a ≤ (b − a)/a, 0 < a ≤ b |
| The chain | `expLogAt_floor`, `expLogAt_ceiling`, `expLog_between` | the telescoped bounds above |
| y ≥ 1 | `expLog_equal_of_one_le` | e^(log y) ≈ y |
| e undoes log | `yield_exp_of_log_of_fraction_equal_same_fraction` (candidate move) | e^(log t) ≈ t for every fraction t > 0 |
| t^1 = t | `powOfNumber_one_equal` | the power of a number at 1 is t |

## Assumptions

- t is a fraction above 0. Logs are the series log of [9.2.5.4.6](../9_2_5_4_6__log/README.md) (equal to the
  area log); e^ of a number is [9.2.5.4.30](../9_2_5_4_30__power-of-a-number/README.md)'s `expOfNumber`.
- Open, the next step: Γ's integral for any number s.

## Known vs new

- **Known:** exp(ln t) = t, e^u ≥ 1 + u and 1 − 1/t ≤ ln t ≤ t − 1 are textbook. Mathlib: `Real.exp_log`,
  `Real.add_one_le_exp`, `Real.log_le_sub_one_of_pos`, `Real.one_sub_inv_le_log_of_pos`, `Real.rpow_one`.
- **Reframed (ours):** proved on brackets of fractions in core Lean by boxes and a telescope, with no inverse-function
  theorem and no case split. Not new math.

## Files

- [`Lean_9_2_5_4_32__ExpOfLog.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_32__ExpOfLog.lean): the theorems.
