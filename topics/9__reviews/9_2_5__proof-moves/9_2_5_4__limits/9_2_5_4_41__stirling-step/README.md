# The Stirling step: Robbins' bound on (n + ½)·log(1 + 1/n) (Dec 15, 2026)

**Tree [9.2.5.4.41-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_41__StirlingStep.lean`

## What this is

The first rung of the bound ladder toward Lee–Yang (plan of Dec 15, 2026: build the bound moves, and first whatever they
depend on, working from the most fundamental up). The Lee–Yang peak bound rests on Stirling's formula with an explicit remainder (Robbins, 1955), and
Robbins' proof is one step repeated: the bound proved here, for every whole number n ≥ 1 at once. One new candidate
move, **yield partial sum at most geometric series by termwise bound**. Status: working. Parent:
[9.2.5.4 Limits](../README.md); the ladder is on [docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md). Lean:
[`Lean_9_2_5_4_41__StirlingStep.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_41__StirlingStep.lean), core Lean only, no `sorry`.

## The picture

![The step pinned between two fractions, and the steps adding up to Stirling's remainder](figures/stirling-step.png)

- **log y is a sum of odd powers.** With z = (y − 1)/(y + 1), log y = 2z + 2z³/3 + 2z⁵/5 + ⋯ (page
  [9.2.5.4.6](../9_2_5_4_6__log/README.md)). For y ≥ 1 every term is at or above 0.
- **A floor: keep two terms.** log y ≥ 2z + 2z³/3.
- **A ceiling: round every later 1/(2k + 1) up to 1/3.** What is left past 2z is (2z³/3)(1 + z² + z⁴ + ⋯), a
  geometric series, so log y ≤ 2z + (2z³/3)/(1 − z²). This rounding is the new move: a sum whose terms sit under a
  geometric series sits under its total.
- **At y = 1 + 1/n the ceiling telescopes.** There z = 1/(2n + 1), and (z²/3)/(1 − z²) is exactly
  1/(12n) − 1/(12(n + 1)). So (n + ½)·log(1 + 1/n) − 1 sits between 1/(3(2n + 1)²) and 1/(12n) − 1/(12(n + 1))
  (left panel: both as a share of the ceiling).
- **Why it matters.** That number is how much d(n) = log n! − (n + ½)·log n + n falls from n to n + 1. The ceilings
  add up to less than 1/(12n), which is Stirling's remainder (right panel, numerical).

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The recipe (was the move `yield_partial_sum_at_most_geometric_series_by_termwise_bound`) | yield aggregate bound by stepwise bound at dial 0 (`rsum_le`) with step limits c·rᵏ, then the geometric total `rsum_geometric`: | t k ≤ c·rᵏ with r < 1 gives ∑_{k<m} t k + c·rᵐ/(1 − r) ≤ c/(1 − r) for every m |
| Floor and ceiling | `log_between_two_terms_and_geometric_cap` | for every fraction y ≥ 1: 2z + 2z³/3 ≤ log y ≤ 2z + (2z³/3)/(1 − z²) |
| The Stirling step | `stirling_step` | for every n ≥ 1: 2z(1 + z²/3) ≤ log(1 + 1/n) ≤ 2z(1 + 1/(12n) − 1/(12(n + 1))), z = 1/(2n + 1) |
| Helpers | `atSum_le_cap`, `tail_ge_two_terms`, `atSum_mono`, `zOf_step`, `step_pos` | the series under its cap, the geometric tail above two terms, z at y = 1 + 1/n |
| Bigger number, smaller inverse (parked here until Dec 18, 2026; the one proof is on [9.2.5.4.17](../9_2_5_4_17__to-infinity/README.md)) | `ToInfinity.inv_le_inv_of_le` | 0 < p ≤ q gives 1/q ≤ 1/p, which the next two pages use to order the staircase steps 1/(12n). Picture: a rectangle of area 1 gets lower as it gets wider |

The figure's printout checks both panels numerically ([`figures_output.txt`](figures_output.txt)).

## What is still open

Done the same day: the telescope, on [9.2.5.4.42](../9_2_5_4_42__stirling-remainder/README.md).

The next rungs (on [docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md)): add the steps up (a telescope over
log n!, which needs log of a product of whole numbers, already a move) to get d(n) falling with d(n) − 1/(12n)
rising, so d(n) settles on a number C with C + 1/(12n + 1) < d(n) < C + 1/(12n); then C = log √(2π) from
Γ(1/2) = √π (page [9.2.5.4.40](../9_2_5_4_40__root-of-number/README.md)) through Wallis' product.

## Assumptions

- The move: r < 1 and t k ≤ c·rᵏ for every k (no sign condition on t; c·rᵏ/(1 − r) is the geometric tail).
- The floor and ceiling: y is a fraction with y ≥ 1, so 0 ≤ z < 1. The Stirling step: n is a whole number, n ≥ 1.
- log is page 9.2.5.4.6's bracket for log y. Nothing is checked only numerically; the right panel (Stirling's
  remainder, which is not yet proved here) is an illustration.

## Known vs new

- **Known:** the atanh series for log; comparison with a geometric series; Robbins' bounds,
  1/(12n + 1) < log n! − (n + ½)·log n + n − log √(2π) < 1/(12n) (H. Robbins, "A remark on Stirling's formula",
  *Amer. Math. Monthly* 62 (1955) 26–29). Mathlib: `Stirling.log_stirlingSeq_diff_le_geo_sum`,
  `geom_sum_Ico_le_of_lt_one`.
- **Reframed (ours):** the step proved on brackets of fractions in core Lean, with no real-number type. Not new math.

## Files

- [`Lean_9_2_5_4_41__StirlingStep.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_41__StirlingStep.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/stirling-step.png`](figures/stirling-step.png); its printout is
  [`figures_output.txt`](figures_output.txt).
