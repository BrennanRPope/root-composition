# The logarithm of any positive number (Dec 27, 2026)

**Tree [9.2.5.4.58-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_58__LogOfNumber.lean`

## What this is

The library had log y for a fraction y > 0 (page [9.2.5.4.6](../9_2_5_4_6__log/README.md)). This page gives log X for every constructive real X that
stays at or above some fraction, and proves e^(log X) = X. Built for [9.2.5.4.61](../9_2_5_4_61__one-minus-power-weight/README.md), where 1 − x^p is rarely a fraction. Status: working; proved in Lean. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_58__LogOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_58__LogOfNumber.lean), core Lean only, no `sorry`, no choice, no real-number type.

## The picture

![Left: the area under 1/x between two cuts of X. Right: that strip closing](figures/log-of-number.png)

log X is the area under 1/x from 1 to X. X is known only by its cuts. The area up to a lower cut is too small and the area up to
an upper cut is too large, and the strip between them is all that is open (left). On that strip 1/x is at most one over the floor,
so the strip is at most the distance of the cuts divided by the floor, and it closes when the cuts do (right).

The floor is needed: near 0 the curve 1/x has no bound, and a number that might be 0 has no log.

## What is proved

| Piece | Lean | What it says |
|---|---|---|
| The two logs close in | `exists_log_hi_sub_log_lo_le` | the gap goes below any fraction |
| log X | `logOfNumber` | the number between the logs of X's cuts |
| Between the cuts | `log_max_lo_le_logOfNumber`, `logOfNumber_le_log_hi` | log X is above the log of each lower cut and below that of each upper cut |
| e undoes it | `exp_of_log_of_positive_number_equal_same_number` | e^(log X) = X |

## Assumptions

- X is at or above a fraction τ > 0, and τ is handed over with it. The number log X doesn't depend on which τ, because e^(log X) = X
  and e keeps numbers apart; that last step is not stated in Lean.

## Known vs new

- **Known:** the logarithm of a positive real, and the bound on the strip.
- **Reframed:** on brackets of fractions, with no choice.

## Files

- [`Lean_9_2_5_4_58__LogOfNumber.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_58__LogOfNumber.lean): the theorems; worked values in
  [`FusedAlgebraTest`](../../../../../lean-library/FusedAlgebraTest/Lean_9_2_5_4_58__LogOfNumber.lean).
- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt): the picture and the checks on a grid.
