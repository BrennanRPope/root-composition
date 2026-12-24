# sinh(z)/z rises (Dec 17, 2026)

**Tree [9.2.5.4.46-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_46__SinhOverArgument.lean`

## What this is

Rung 5 of the bound ladder toward Lee–Yang ([docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md)): for
0 < x ≤ y, sinh x / x ≤ sinh y / y. On the ladder this is the fact that the weight ratio only grows, so the leash only
tightens. One global proof for every 0 ≤ x ≤ y, with one new candidate move, **yield power sum monotone in argument
for nonnegative coefficients**. Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_46__SinhOverArgument.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_46__SinhOverArgument.lean),
core Lean only, no `sorry`, no real-number type.

## The picture

![sinh(z)/z as the average of cosh, and its series rising term by term](figures/sinh-over-argument.png)

- **An average of a rising curve rises** (left). sinh z / z is the average height of cosh over [0, z]. cosh climbs as
  you walk out, so each new stretch you add is higher than the average so far, and the average goes up.
- **The series says the same thing with fractions** (right). sinh z / z = 1 + z²/3! + z⁴/5! + …, and every
  coefficient is at or above 0. Each term is a coefficient times a power of z, every power grows with z, so every
  partial sum grows, and so does the whole.
- **The Lean proof is the right panel.** The odd part of exp's partial sums is z times a power sum with coefficients
  (1 − (−1)ʲ)/j! ≥ 0. The new move says such a power sum rises with its argument. Multiplying by xy ≥ 0 gives
  y · sinh x ≤ x · sinh y at every partial sum, and the exp brackets carry that to sinh itself.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| The recipe (was the move `yield_power_sum_monotone_in_argument_for_nonnegative_coefficients`) | yield aggregate bound by stepwise bound at dial 0 (`rsum_le`), steps a_k·xᵏ under limits a_k·yᵏ: | a k ≥ 0 and 0 ≤ x ≤ y ⇒ Σ a k·xᵏ ≤ Σ a k·yᵏ, every partial sum |
| Odd coefficients | `oddCoeff`, `oddCoeff_nonneg` | (1 − (−1)ʲ)/j!, which is at or above 0 |
| The odd part | `expTerm_sub_neg`, `expSum_sub_neg` | expSum z (N + 1) − expSum (−z) (N + 1) = z · Σ_{k<N} oddCoeff (k + 1)·zᵏ |
| Partial sums | `odd_part_cross_le` | y · (odd part at x) ≤ x · (odd part at y) |
| sinh | `sinh`, `sinh_holds` | sinh z = ½(exp z − exp (−z)) as a bracket, with its partial odd sums inside |
| Rung 5 | `sinh_cross_le`, `sinh_over_argument_monotone` | y · sinh x ≤ x · sinh y for 0 ≤ x ≤ y; sinh x / x ≤ sinh y / y for 0 < x ≤ y |

The figure's printout checks the division-free form with exact fractions on a 13 × 13 grid at five cut points, and
that the partial odd sums reach sinh z / z ([`figures_output.txt`](figures_output.txt)).

## Assumptions

- exp is page 9.2.5.4.1's bracket of fractions, and its partial sums sit inside it (page 9.2.5.4.4). Brackets compare
  through `le_of_points` (page 9.2.5.4.22). No real-number type.
- The ratio form needs x > 0, since sinh z / z is 1 at z = 0 only as a limit; the division-free form covers x = 0 too.

## Known vs new

- **Known:** sinh z / z = Σ z^(2j)/(2j + 1)! and its monotonicity on z ≥ 0 are classical; a power series with
  coefficients at or above 0 is absolutely monotone on [0, R) (S. Bernstein, 1914). Mathlib has `Real.sinh`; we did not check it for
  this ratio as a lemma.
- **Reframed (ours):** the proof with sinh as a bracket of fractions and the comparison between brackets, through one
  move; core Lean. Not new math.
- **Future use:** page 0.2.2.1's stub needs "1/w − 1/(e^w − 1) grows with w" from the same fact, a second use of the
  move when that page is built.

## Files

- [`Lean_9_2_5_4_46__SinhOverArgument.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_46__SinhOverArgument.lean): the theorems.
- [`figures.py`](figures.py) draws [`figures/sinh-over-argument.png`](figures/sinh-over-argument.png) (256 colours); its
  printout is [`figures_output.txt`](figures_output.txt).
