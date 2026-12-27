# A falling, concave weight has a cosine area with zeros only on the line (Dec 27, 2026)

**Tree [9.2.5.4.60-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_60__CosineAreaOffTheLine.lean`

## What this is

The theorem is Pólya's (1918): the cosine transform of a falling, concave curve on [0, 1] has only real zeros. [9.2.5.4.56](../9_2_5_4_56__falling-concave-weights/README.md) proves it for
totals in whole steps, with a margin. This page carries that margin to the curve itself. Status: working; proved in Lean. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_60__CosineAreaOffTheLine.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_60__CosineAreaOffTheLine.lean), core Lean only, no `sorry`, no choice, no real-number type.

## The picture

![Left: the size of the area along three lines, with its floors. Right: whole-step totals settling to the area](figures/cosine-area-off-the-line.png)

Take z = u − iv, so v is how far z is off the real line. On the line the area reaches zero again and again (grey). Off it, the area
stays above a floor that is written down, not only known to exist (dashed):

|2·∫₀¹ F(x)·cos(zx) dx| ≥ v·F(0)·(1 − e^(−v)) / |z|².

| Step | Equation | Shape |
|---|---|---|
| a wave is two arrows | 2·cos(zx) = e^(xζ) + e^(−xζ), ζ = v + iu | one arrow turns and grows, the other undoes it |
| the waves have a top speed | from x to x + d the pair moves at most 2·e^v·\|ζ\|·d | so weight times wave has an area (page 9.2.5.4.59) |
| the margin on a grid | (e^(v/N))²·\|ζ\|⁴·\|total\|² ≥ (v·F(0)·(1 − e^(−v)))² | page 9.2.5.4.56, at the arrow w = e^(ζ/N) |
| let the grid get finer | total → area and e^(v/N) → 1 | a bound that holds for numbers as close as you like holds for the numbers |

The weight's slope is never used, so it may drop straight down at x = 1.

## What is proved

| Piece | Lean | What it says |
|---|---|---|
| The margin on one grid | `whole_step_cosine_total_off_the_line_at_least_a_margin` | the third step, for any weights that end at 0 and bend down |
| The waves' speed | `squaredNorm_twoWaves_sub_le` | the second step |
| The cosine area | `cosineArea` | 2·∫₀¹ F(x)·cos(zx) dx, as a complex number |
| A bound survives the limit | `nonneg_sub_of_forall_exists_bounded` | the last step |
| The theorem | `cosine_area_of_falling_concave_weight_off_the_line_at_least_a_margin` | the floor, both sides squared |

## Assumptions

- The weight falls on [0, 1], ends at 0 and bends down: 2F(x + d) ≥ F(x) + F(x + 2d).
- v ≥ 0. The area is the same at z and −z, so this covers both sides of the line.
- The floor is stated with both sides squared, so no square root is taken.

## Known vs new

- **Known:** that the zeros are real is Pólya's (1918, *Über die Nullstellen gewisser ganzer Funktionen*, Math. Z. 2; quoted as
  Theorem B in [arXiv 2110.01885](https://arxiv.org/abs/2110.01885)).
- **Reframed:** a direct proof with no cited theorem, no slope and no choice.
- **Unsure:** the explicit floor. A short search didn't turn it up; Pólya's paper itself was not read.

## Files

- [`Lean_9_2_5_4_60__CosineAreaOffTheLine.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_60__CosineAreaOffTheLine.lean): the theorems; worked values in
  [`FusedAlgebraTest`](../../../../../lean-library/FusedAlgebraTest/Lean_9_2_5_4_60__CosineAreaOffTheLine.lean).
- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt): the picture and the checks on a grid.
