# A falling, concave weight that starts above 0 has a cosine area with zeros only on the line (Dec 27, 2026)

**Tree [9.2.5.4.60-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_60__CosineAreaOffTheLine.lean`

## What this is

The theorem is Pólya's (1918): the cosine transform of a falling, concave curve on [0, 1] that starts above 0 has only real zeros. [9.2.5.4.56](../9_2_5_4_56__falling-concave-weights/README.md) proves it for
totals in whole steps, with a margin. This page carries that margin to the curve itself. Status: working; proved in Lean. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_60__CosineAreaOffTheLine.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_60__CosineAreaOffTheLine.lean), core Lean only, no `sorry`, no choice, no real-number type.

## The picture

![Left: twice the size of the area along three lines, with its floors. Right: whole-step totals settling to twice the area](figures/cosine-area-off-the-line.png)

The weight drawn is √(1 − x²). Take z = u − iv, so v is how far z is off the real line. On the line the area reaches zero again and again (grey). Off it, twice the area
stays above a floor that is written down, not only known to exist (dashed):

|2·∫₀¹ F(x)·cos(zx) dx| ≥ v·F(0)·(1 − e^(−v)) / |z|².

| Step | Equation | Shape |
|---|---|---|
| a wave is two arrows | 2·cos(zx) = e^(xζ) + e^(−xζ), ζ = v + iu | one arrow turns and grows, the other undoes it |
| the waves have a top speed | from x to x + d the pair moves at most 2·e^v·\|ζ\|·d | so weight times wave has an area (page 9.2.5.4.59) |
| the margin on a grid | (e^(v/N))²·\|ζ\|⁴·\|total\|² ≥ (v·F(0)·(1 − e^(−v)))² | page 9.2.5.4.56, at the arrow w = e^(ζ/N) |
| let the grid get finer | total → twice the area and e^(v/N) → 1 | a bound that holds for numbers as close as you like holds for the numbers |

The weight's slope is never used, so it may drop straight down at x = 1.

The floor grows with F(0), the height the weight starts at. When F(0) is above 0 and v is too, the floor is above 0, so a zero of the
area has v = 0. The weight that is 0 everywhere falls to 0 and bends down too, and its area is 0 at every z, so the condition is needed.

## What is proved

| Piece | Lean | What it says |
|---|---|---|
| The margin on one grid | `whole_step_cosine_total_off_the_line_at_least_a_margin` | the third step, for any weights that end at 0 and bend down |
| The waves' speed | `squaredNorm_twoWaves_sub_le` | the second step |
| The cosine area | `cosineArea` | 2·∫₀¹ F(x)·cos(zx) dx, as a complex number |
| A bound survives the limit | `nonneg_sub_of_forall_exists_sizeAtMostFraction` | the last step |
| The floor | `cosine_area_of_falling_concave_weight_off_the_line_at_least_a_margin` | the floor for twice the area, both sides squared |
| Zeros only on the line | `cosine_area_of_falling_concave_weight_is_zero_only_on_the_line` | with F(0) apart from 0, area = 0 at z = u − iv with v ≥ 0 gives v = 0 |

## Assumptions

- The weight falls on [0, 1], ends at 0 and bends down: 2F(x + d) ≥ F(x) + F(x + 2d).
- For the zeros, F(0) is apart from 0: it has an inverse. The floor doesn't ask for this.
- v ≥ 0. The cosine is even, so the area is the same at z and −z and this covers both sides of the line; that last step is not
  stated in Lean.
- The floor is stated with both sides squared, so no square root is taken.

## Known vs new

- **Known:** the theorem is Pólya's (1918, *Über die Nullstellen gewisser ganzer Funktionen*, Math. Z. 2), read here in three later
  papers that report it, not in the paper itself. They give it in two forms.
  - *Where the positive zeros lie.* A positive, falling, concave curve has one simple zero strictly between kπ and (k + 1)π,
    k = 1, 2, …, and no other positive zero (Theorem B in [arXiv 2110.01885](https://arxiv.org/abs/2110.01885)). It leaves out curves
    whose slope is a step function with finitely many jumps, all at rational points. The straight line 1 − x is one: its transform
    (1 − cos z)/z² has a double zero at each 2kπ.
  - *All zeros are real.* A positive weight that never falls has a sine transform with only real zeros (Theorem 1.1 in
    [arXiv 2312.00426](https://arxiv.org/abs/2312.00426)). For a weight with a slope and F(1) = 0, one integration by parts,
    z·∫F(x)·cos(zx) dx = ∫(−F′(x))·sin(zx) dx, turns that into the statement for a falling, concave curve. Dimitrov and Rusev's
    survey (*Zeros of entire Fourier transforms*, East J. Approx. 17, 2011) lists that statement too, in section 3, where it goes
    through section 6 of the 1918 paper.

  This page proves the second form, by another road: no slope and no integration by parts, only 2F(x + d) ≥ F(x) + F(x + 2d). It
  doesn't say where the zeros lie on the line.
- **Reframed:** a direct proof with no cited theorem, no slope and no choice.
- **Unsure:** the explicit floor. A short search didn't turn it up.

## Files

- [`Lean_9_2_5_4_60__CosineAreaOffTheLine.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_60__CosineAreaOffTheLine.lean): the theorems; worked values in
  [`FusedAlgebraTest`](../../../../../lean-library/FusedAlgebraTest/Lean_9_2_5_4_60__CosineAreaOffTheLine.lean).
- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt): the picture and the checks on a grid.
