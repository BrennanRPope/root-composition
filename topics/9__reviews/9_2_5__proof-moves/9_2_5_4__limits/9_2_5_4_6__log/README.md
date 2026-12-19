# log for every positive fraction (Dec 12, 2026)

**Tree [9.2.5.4.6-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_6__Log.lean`

## What this is

log y for every fraction y > 0, as a number made of brackets of fractions, from one series with no case split:
past 2, below 1, anywhere. Started Dec 12, 2026, to take log past 2. Status: working. Parent:
[9.2.5.4 Limits](../README.md); the earlier log(1 + x), 0 ≤ x ≤ 1, is on
[9.2.5.4.1](../9_2_5_4_1__exp-log-cos/README.md). Lean:
[`Lean_9_2_5_4_6__Log.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_6__Log.lean),
core Lean only, no `sorry`.

![Left: the brackets of log y after 2 and 6 terms, between the proved bounds 1 − 1/y and y − 1. Right: the bracket width against terms kept, for y = 2, 10 and 100](figures/log.png)

## The picture

Squeeze y into a fraction between −1 and 1: z = (y − 1)/(y + 1). Every y > 0 lands strictly inside, y = 1 at
z = 0, large y near 1, small y near −1. Then

log y = 2 (z + z³/3 + z⁵/5 + …).

Each term is at most 2|z| (z²)ᵏ, a geometric series, so the rest after n terms is at most
2|z| (z²)ⁿ/(1 − z²). Partial sum minus that is the lower cut, plus it the upper cut (left). The bracket shrinks by
z² each step (right), so it closes for every y > 0, only more slowly the further y is from 1. That is the whole
argument for every y at once; the earlier series log(1 + x) stops at x = 1, this one has no edge.

Swapping y for 1/y flips the sign of z, so log (1/y) = −log y comes for free, cut by cut. log 1 = 0 because z = 0.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| log | `log y hy`, `LogAll.zOf`, `LogAll.atTerm`, `LogAll.tail` | the bracket: partial sum of 2z^(2k+1)/(2k + 1) ∓ 2\|z\|(z²)ⁿ/(1 − z²), for every fraction y > 0 |
| closing | `LogAll.pow_mul_le_one` | rⁿ · (1 + n(1 − r)) ≤ 1 for 0 ≤ r ≤ 1 (Bernoulli turned round), so (z²)ⁿ goes to 0 |
| log 1 | `log_one_equal_zero` | log 1 = 0 as constructive reals |
| log (1/y) | `log_inv_equal_neg` | log (1/y) = −log y as constructive reals, by yield equal by shared point at every step |
| upper bound | `log_le_sub_one` | log y ≤ y − 1 for every y > 0, by yield upper bound of limit by every lower bracket end |
| lower bound | `one_sub_inv_le_log` | 1 − 1/y ≤ log y for every y > 0, by yield lower bound of limit by every upper bracket end |
| checks | `log_two_four_places`, `log_ten_four_places` | 0.6931 ≤ log 2 ≤ 0.6932 (6 terms); 2.3025 ≤ log 10 ≤ 2.3026 (34 terms) |

The upper bound splits once, at y = 1, where z changes sign: above 1 every cut sits under the whole geometric bound
2z/(1 − z²) = (y² − 1)/(2y) ≤ y − 1; below 1 every term is negative, so every cut sits under the first term 2z,
and 2z ≤ y − 1. The lower bound is the upper bound for 1/y turned over.

## What is still open

- **exp (log y) = y.** exp is only defined at a fraction, and log y is a number, so exp of a number comes first.
- **Agreement with log(1 + x).** For 1 ≤ y ≤ 2 both series define log y; that they give the same number is not yet
  proved.
- **log (a · b) = log a + log b** is not proved either; it follows once exp (log y) = y is in.

## Assumptions

- y is a fraction with y > 0. The proofs show the brackets equal (≈ of page 9.2.5.4.3); the statements are plain
  `=` between the constructive reals of page [9.2.5.4.53](../9_2_5_4_53__constructive-reals/README.md) (Dec 17, 2026).
- No real-number type. The four-place checks are computed exactly by the Lean kernel.

## Known vs new

- **Known:** the series log y = 2 artanh((y − 1)/(y + 1)) (Gregory, 1668; it is how logarithm tables were computed),
  and 1 − 1/y ≤ log y ≤ y − 1. Mathlib: `Real.log`, `Real.log_le_sub_one_of_pos`, `Real.one_sub_inv_le_log_of_pos`,
  `Real.log_inv`.
- **Reframed (ours):** the proof in core Lean on brackets of fractions, with one series for every y > 0 and the
  tail bound as the cut. Not new math.

## Files

- [`Lean_9_2_5_4_6__Log.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_6__Log.lean): the definitions and theorems.
- [`figures.py`](figures.py) draws [figures/log.png](figures/log.png) with exact fractions; its output is in [figures_output.txt](figures_output.txt).
