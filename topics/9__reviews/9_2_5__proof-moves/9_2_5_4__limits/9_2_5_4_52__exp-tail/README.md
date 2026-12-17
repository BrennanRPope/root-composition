# The far end's sum: ∫ from X to infinity of e^(−t) is e^(−X) (Dec 17, 2026)

**Tree [9.2.5.4.52-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_52__ExpTail.lean`

## What this is

The far ends' sums on rung 7 of the bound ladder toward Lee–Yang ([docs/LEE-YANG-BOUNDS.md](../../../../../docs/LEE-YANG-BOUNDS.md)).
Far out along the Lee–Yang path each point adds at most e^(−x) (from log(1 + x) ≤ x, page
[9.2.5.4.1](../9_2_5_4_1__exp-log-cos/README.md)); adding them up is the area under e^(−t) from the far end X out to
infinity, and that area is exactly e^(−X), for every fraction X ≥ 0. Settings of existing moves only, no new move.
Status: working. Parent: [9.2.5.4 Limits](../README.md). Lean:
[`Lean_9_2_5_4_52__ExpTail.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_52__ExpTail.lean),
core Lean only, no `sorry`, no real-number type.

## The picture

![e^(−t) with the strip from X to X + j and the leftover past it; the gap to e^(−X) under the bound 2/(1 + j)](figures/exp-tail.png)

The strip from X to X + j has area e^(−X) − e^(−(X + j)), read off the antiderivative −e^(−t). What is left past
X + j is e^(−(X + j)), which is at least 0 and at most 2/(1 + X + j) ≤ 2/(1 + j) (because e^(−x)·eˣ = 1 and
eˣ ≥ 1 + x). So the strips close in on e^(−X) with a gap that shrinks below any fraction, and the area out to
infinity is e^(−X). One argument for every X; nothing is split by ranges.

## What is proved

| Lean | Statement | Moves |
|---|---|---|
| `expNegPiece` | e^(−t) on any piece [A, B] with 0 ≤ A ≤ B: the curve of [9.2.5.4.16](../9_2_5_4_16__number-curves/README.md) on [0, B], restricted | restrict ([9.2.5.4.19](../9_2_5_4_19__number-curve-rules/README.md)) |
| `area_under_exp_neg_on_piece` | ∫_A^B e^(−t) dt = e^(−A) − e^(−B) | setting of yield area equal by antiderivative |
| `tailArea_near` | the area out to X + j is within 2/(1 + j) of e^(−X) | — |
| `area_under_exp_neg_from_point_to_infinity` | ∫_X^∞ e^(−t) dt = e^(−X) for every fraction X ≥ 0 | setting of yield area to infinity equal by shrinking bound |

The case X = 0 is page [9.2.5.4.17](../9_2_5_4_17__to-infinity/README.md)'s ∫₀^∞ e^(−t) dt = 1, proved there first;
this page's theorem has it as a special case (e^(−0) = 1) through a different curve object, so the earlier proof is
kept as the first check of areas out to infinity.

## Assumptions

- X is a fraction at least 0; e^(−t) is the bracket-of-fractions exponential of page 9.2.5.4.1.
- Nothing is checked only numerically; `figures.py` draws the picture and prints the gaps (floating point, for the
  picture only).

## Known vs new

Known math: the tail of the exponential integral, ∫_X^∞ e^(−t) dt = e^(−X) (any calculus text; Mathlib
`integral_exp_neg_Ioi`, with real numbers). What is ours: proving it with numbers as brackets of fractions, as
settings of moves, for the Lee–Yang far ends.

## Files

- [`figures.py`](figures.py), [`figures_output.txt`](figures_output.txt), [`figures/exp-tail.png`](figures/exp-tail.png)
