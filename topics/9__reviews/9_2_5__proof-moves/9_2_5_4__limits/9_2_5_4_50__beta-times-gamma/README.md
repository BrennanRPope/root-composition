# B(a, b)·Γ(a + b) = Γ(a)·Γ(b) (Dec 17, 2026)

**Tree [9.2.5.4.50-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_50__BetaTimesGamma.lean`

## What this is

Stage 6c, part 2, of rung 6 (Beta moments) on the bound ladder toward Lee–Yang
([docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md)): Euler's relation between the Beta and Gamma
numbers, B(a, b)·Γ(a + b) = Γ(a)·Γ(b), for any fractions a, b above 0, proved on brackets of fractions. It finishes
rung 6. It uses the row-equals-column swap of [9.2.5.4.49](../9_2_5_4_49__swap-rising-falling/README.md), Γ with a
rate ([9.2.5.4.47](../9_2_5_4_47__gamma-with-rate/README.md)) and B(a, b) as a number
([9.2.5.4.48](../9_2_5_4_48__beta-of-number/README.md)). No new move: it is a setting of
`yield_equal_iterated_areas_by_swapping_order` ([9.2.5.4.38](../9_2_5_4_38__swap-order/README.md)). Status: working.
Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_50__BetaTimesGamma.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_50__BetaTimesGamma.lean),
core Lean only, no `sorry`, no real-number type.

## The picture

![The surface t^(a+b−1) w^(a−1) e^(−t(1+w)) with one row and one column, and the two products of steps climbing to the same number](figures/beta-times-gamma.png)

- **One surface, read two ways** (left). Over the quarter-plane of t and w, lay the height
  t^(a+b−1)·w^(a−1)·e^(−t(1+w)). A row (fixed t) is Γ(b)'s height at t times a piece of Γ(a), from stretching the ruler
  by t. A column (fixed w) is Beta's height at w times a piece of Γ(a + b), from stretching the ruler by 1 + w.
- **Pieces, not tails.** Each row and column holds a piece, not a whole number. A piece is at most the whole and at
  least any piece inside it, so on a rectangle the rows are pinned between Γ(a) times a piece of Γ(b) and the columns
  between Γ(a + b) times a piece of B(a, b). No tail ever has to be bounded the same way across a whole row.
- **Out to the corner** (right). Choose the rectangle so the inner piece is exactly one step of the shells that build
  a number. Then every step of B times every step of Γ(a + b) stays at most Γ(a)·Γ(b), and every step of Γ(b) times
  every step of Γ(a) stays at most Γ(a + b)·B(a, b). Both products climb, and each is capped by the other's limit, so
  the two limits are equal.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| Pieces and wholes | `piece_le_wider`, `piece_le_toInfinity`, `tail_anti` | a piece is at least any piece inside it and at most the area to infinity |
| Products of limits | `mul_toInfinity_le` | if every product of a step of one number and a step of another is at most C, so is the product of the two numbers |
| Shells reach everything | `ends_reach`, `outerEnd_le_doublingEnd` | the shells' inner end drops below any x > 0 and the outer end passes any X |
| The surface | `betaGammaSurface`, `swapFalling_falls` | rising t^(a+b)·w^a times falling e^(−t)·e^(−tw)/(tw) on any rectangle |
| Rows and columns as pieces | `row_area_equal`, `col_area_equal` | a row is Γ(b)'s height times Γ(a)'s piece from ty to tY; a column is Beta's height times Γ(a+b)'s piece from (1+w)x to (1+w)X |
| The four bounds | `rows_le`, `rows_ge`, `cols_le`, `cols_ge` | rows between products with Γ(a); columns between products with Γ(a + b) |
| Steps against wholes | `beta_step_mul_gamma_step_le`, `gamma_step_mul_gamma_step_le` | each product of steps is at most the other side's product of numbers |
| The relation | `gamma_mul_gamma_equal_gamma_of_sum_mul_beta` | Γ(a)·Γ(b) ≈ Γ(a + b)·B(a, b) |

The figure's printout ([`figures_output.txt`](figures_output.txt)) shows, for a = 2 and b = 3/2, both products of
steps climbing to Γ(2)·Γ(3/2) = √π/2 ≈ 0.886227.

## Assumptions

- a and b are fractions above 0, given as numbers with a whole fraction below them (the same inputs as
  `gammaOfNumber` and `betaOfNumber`). Nothing else.
- Γ is page 9.2.5.4.44's shells read through page 47's rate setting; B is page 48's halving and doubling shells. The
  swap on a rectangle is page 49's. No real-number type.

## Known vs new

- **Known:** B(a, b) = Γ(a)Γ(b)/Γ(a + b) is Euler's (1730s). The usual proof is Fubini on the quarter-plane plus the
  substitution t = u + v, v = u·w (Mathlib: `Complex.Gamma_mul_Gamma_eq_betaIntegral`).
- **Reframing:** proved on brackets of fractions in core Lean. The route compares each row and column with one fixed
  piece instead of bounding tails uniformly, and passes to the limit through products of shell steps; that
  arrangement is ours, the result is not new.

## Files

- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt), [`figures/beta-times-gamma.png`](figures/beta-times-gamma.png)
