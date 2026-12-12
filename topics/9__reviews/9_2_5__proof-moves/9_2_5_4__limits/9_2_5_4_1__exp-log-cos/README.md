# exp, log and cos as numbers (Dec 12, 2026)

**Tree [9.2.5.4.1-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_1__ExpLogCos.lean`

## What this is

exp, log and cos built as numbers in the Root Composition Language, out of brackets of fractions (page
[9.2.5.4](../README.md)). Brennan, Dec 12, 2026 (relayed): "Go on to exp, log, cos". Status: working. Parent:
[9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_1__ExpLogCos.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_1__ExpLogCos.lean),
core Lean only, no `sorry`. The gap it fills is listed on [docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md).

![exp, log(1 + x) and cos: the bracket at step 0 (shaded) and step 3 (lines) against the function](figures/exp-log-cos.png)

## The picture

Each function is a series, and each value is a number given by brackets. At step 0 the bracket is wide (shaded); by
step 3 the lower and upper cuts already sit on the curve at this scale, except log near x = 1, where the series is
slow. Two shapes of series cover all three:

- **All terms positive (exp x, x ≥ 0).** Past the step where k + 1 ≥ 2x, every term is at most half the one before,
  so everything still to come is at most twice the next term. Lower cut: the sum so far. Upper cut: the sum so far plus
  twice the next term.
- **Signs alternate (log(1 + x), cos t, exp x for x < 0).** Once the terms stop growing, adding one more term
  overshoots and the next one undershoots, each by less. So the cuts after an even number of terms climb and the cuts
  after an odd number come down. This is Leibniz's estimate, already proved in moves on page 9.2.5.3.14. For cos t and
  exp(−y) the terms grow at first when t or y is big, so the first 2K terms are added exactly (K at least t², or at
  least 2y + 2) and the brackets start there. That is what lets cos work at every fraction, not only small ones.

## What is proved

| Function | Where | Theorems (each by one limit move) |
|---|---|---|
| exp x | every fraction x | 1 + x ≤ eˣ for x ≥ 0 (`one_add_le_exp`, floor move); 2.718281 ≤ exp 1 ≤ 2.718282 (`exp_one_six_places`); 0.3678 ≤ exp(−1) ≤ 0.3679 (`exp_neg_one_four_places`) |
| log(1 + x) | 0 ≤ x ≤ 1 | log(1 + x) ≤ x (`log_one_add_le`, bound move); x − x²/2 ≤ log(1 + x) (`sub_half_sq_le_log_one_add`, floor move); 0.4054 ≤ log 1.5 ≤ 0.4055 (`log_three_halves_four_places`) |
| cos t | every fraction t | 1 − t²/2 ≤ cos t ≤ 1 − t²/2 + t⁴/24 for t² ≤ 2 (`cos_squeeze`); 0.5403 ≤ cos 1 ≤ 0.5404 (`cos_one_four_places`); −0.9900 ≤ cos 3 ≤ −0.9899 (`cos_three_four_places`, past t² = 2) |

Every bound here is **yield bound of limit by every cut** or **yield floor of limit by every cut** (page 9.2.5.4) on a
cut that Leibniz's estimate (**yield alternating tail between zero and first term**) or a plain sum bounds. No new
move was needed, which is the point: the two limit moves carried all of it.

The shared pieces in the file: `ofAlternating` (an alternating series as a number), `ofAlternatingFrom` (the same,
starting after 2K exact terms), `halving_to_zero` (terms that halve get as small as you like) and `addRat` (shift a
number by a fraction). These are building steps, not moves: each one is a definition or a fact Mathlib already has
under another name (the ratio test, `tendsto_pow_atTop_nhds_zero_of_lt_one`), so by the move set 2.0 rule they stay
plain lemmas.

## What comes next

- **Adding and multiplying numbers.** exp x · exp(−x) = 1, cos² + sin² = 1 and cos 2t = 2cos²t − 1 need the sum and
  product of two brackets. That is the next piece.
- **log past 2.** log(1 + x) is built for 0 ≤ x ≤ 1. Larger values come from log(ab) = log a + log b once numbers can
  be added.
- **sin**, by the same alternating builder.
- **Integrals and Gamma.** A Riemann sum with brackets on each side, then Gamma at a fraction. This is what the
  Lee–Yang peak and stretch bounds need.

## Assumptions

- The inputs are fractions. exp, cos and log are defined at fractional points only; their values are numbers given by
  brackets. Real inputs come later, once a number can be fed into a function.
- log(1 + x) needs 0 ≤ x ≤ 1 (the series' terms must not grow); `cos_squeeze` needs t² ≤ 2 for the same reason. The
  functions themselves are defined at every fraction in their stated range.
- The decimal checks are kernel computations of one cut each (`decide +kernel`).

## Known vs new

- **Known:** the Taylor series of exp, log(1 + x) and cos; Leibniz's alternating series estimate; the ratio test;
  1 + x ≤ eˣ and log(1 + x) ≤ x. Mathlib: `Real.exp`, `Real.log`, `Real.cos`, `Real.add_one_le_exp`,
  `Real.log_le_sub_one_of_pos`, `Real.cos_bound`.
- **Reframed (ours):** each function as brackets of fractions in core Lean with no real numbers underneath, with every
  bound carried from the cuts to the number by one of the two limit moves. Not new math.

## Files

- [`Lean_9_2_5_4_1__ExpLogCos.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_1__ExpLogCos.lean): the definitions and theorems.
- [`figures.py`](figures.py) draws [figures/exp-log-cos.png](figures/exp-log-cos.png) from the same definitions with exact fractions; its output is in [figures_output.txt](figures_output.txt).
