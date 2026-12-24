# Stirling's formula with Robbins' remainder (Dec 15, 2026)

**Tree [9.2.5.4.42-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_42__StirlingRemainder.lean`

## What this is

Rung 3 of the bound ladder toward Lee–Yang (plan of Dec 15, 2026: build the bound moves, and first whatever they
depend on, working from the most fundamental up). Robbins' step ([9.2.5.4.41](../9_2_5_4_41__stirling-step/README.md)) added up over every step: the
gap d(n) = log n! − (n + ½)·log n + n settles on one number C, and for every n ≥ 1,
C + 1/(12n + 1) ≤ d(n) ≤ C + 1/(12n). The falls are added up by **yield aggregate bound by stepwise bound** at dial 0
(this page's runs are a recipe in its doc comment; the page first built them as a move of their own, yield bound
across many steps by telescoping step bounds, which the general move replaced on review, Dec 23, 2026). Status: working. Parent: [9.2.5.4 Limits](../README.md); the ladder is on
[docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md). Lean:
[`Lean_9_2_5_4_42__StirlingRemainder.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_42__StirlingRemainder.lean), core Lean only, no `sorry`.

## The picture

![The gaps settling on one number, and the steps telescoping](figures/stirling-remainder.png)

- **One step on, log turns times into plus.** (n + 1)! = n!·(n + 1) and n + 1 = n·(1 + 1/n), so the gap falls by
  exactly (n + ½)·log(1 + 1/n) − 1 (`gapAt_fall`, for any fractions N > 0 and F > 0, not only whole numbers).
- **Each fall is pinned between two staircases.** Robbins' step puts it under the ceiling staircase's drop
  1/(12n) − 1/(12(n + 1)); its floor 1/(3(2n + 1)²) is over the floor staircase's drop 1/(12n + 1) − 1/(12n + 13),
  because 36(2n + 1)² ≤ (12n + 1)(12n + 13) is just 23 ≤ 24n.
- **The steps telescope.** Add up any run of falls and the staircases' inside steps cancel in pairs: the total fall
  from n to n + m stays between the two staircases' drops over that run (right panel). That is yield aggregate bound by stepwise bound at dial 0, read on the constructive reals.
- **So the gaps settle.** Past gap n every later gap stays within 1/(12n) of it, so they close in on one number C;
  the ceiling run puts d(n) at most C + 1/(12n), the floor run at least C + 1/(12n + 1) (left panel).

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The fall | `gapAt_fall`, `gap_fall` | gap(N) = gap(N + 1) + ((N + ½)·log((N + 1)/N) − 1), from the product rule of log |
| The fall's bounds | `fall_between`, `floor_drop_le` | floor drop ≤ fall ≤ ceiling drop, for every n ≥ 1 |
| Steps proved elsewhere, cited here since Dec 18, 2026 | `ToInfinity.inv_le_inv_of_le` ([9.2.5.4.17](../9_2_5_4_17__to-infinity/README.md)), core's `Lean.Grind.Semiring.natCast_succ` | 0 < p ≤ q gives 1/q ≤ 1/p, so the staircase drops 1/(12n) fall as n grows; the whole number k + 1 is the field's k + 1. Picture: a rectangle of area 1 gets lower as it gets wider; one more step along the counting line lands one unit further on the number line |
| Runs | `gap_run_above`, `gap_run_below` | if every fall is bounded (above or below) by a staircase's drop, every run of falls is bounded by the drop over that run: yield aggregate bound by stepwise bound at dial 0 on the constructive reals, through `NonnegPart.le_iff_nonneg` (a bracket inequality read as "not negative") and `NonnegPart.rise_le_of_step_le` (the two sums folded by `rsum_telescope`) |
| Stirling's constant | `logFactorialConstant` | the number the gaps settle on |
| **Stirling with remainder** | `stirling_with_remainder` | C + 1/(12n + 1) ≤ log n! − (n + ½)·log n + n ≤ C + 1/(12n), every n ≥ 1 |

The figure's printout checks both panels numerically ([`figures_output.txt`](figures_output.txt)).

## What is still open

- **C = log √(2π)** (rung 4) is proved through Gamma on [9.2.5.4.43](../9_2_5_4_43__stirling-constant/README.md) and
  [9.2.5.4.44](../9_2_5_4_44__half-gamma-steps/README.md).
- The settling run is built with the limit builder of page 9.2.5.4.17 (`OutwardAreas.toInfinity`), whose name speaks
  of areas though it takes any run of numbers that settle. A general name for it is a question for the move review.

## Assumptions

- The move: the step bound on the chosen side holds for every j. The fall: N > 0 and F > 0. Stirling with remainder:
  n is a whole number, n ≥ 1.
- log is page 9.2.5.4.6's bracket; the product rule is page 9.2.5.4.31's move. The figure's value of C is the
  known one, drawn for reference only (not yet proved here).

## Known vs new

- **Known:** H. Robbins, "A remark on Stirling's formula", *Amer. Math. Monthly* 62 (1955) 26–29; telescoping sums.
  Mathlib: `Stirling.stirlingSeq`, `Stirling.log_stirlingSeq_diff_hasSum`, `Finset.sum_range_sub`.
- **Reframed (ours):** proved on brackets of fractions in core Lean, with no real-number type, and with the fall proved for
  any fractions N and F. Not new math.

## Files

- [`Lean_9_2_5_4_42__StirlingRemainder.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_42__StirlingRemainder.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/stirling-remainder.png`](figures/stirling-remainder.png); its printout is
  [`figures_output.txt`](figures_output.txt).
