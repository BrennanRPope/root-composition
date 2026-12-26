# i from the operation (Dec 12, 2026)

**Tree [9.2.5.4.8-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_8__I.lean`

## What this is

i found inside the work already done: the half turn the line can't halve, and the one step that cos's and sin's
sign patterns take. Question (Dec 12, 2026): complex numbers were not needed for the work so far, but can i be
derived as well? Status: working. Parent:
[9.2.5.4 Limits](../README.md); builds on [9.2.5.4.5 sin](../9_2_5_4_5__sin/README.md) and
[9.2.5.4.7 π](../9_2_5_4_7__pi/README.md). Lean:
[`Lean_9_2_5_4_8__I.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_8__I.lean), core Lean
only, no `sorry`.

![Left: on the line the lift of q∘q is (1 + q)², which never reaches −1. Middle: the quarter turn steps 1, i, −1, −i, and the pairs it visits are cos's and sin's signs. Right: the sums of exp's series at i·3.1416 walk round, each term a quarter turn on from the last, and land on −1](figures/i.png)

## The picture

**The line has a gap.** At dial 1 the operation done twice to q lifts to (1 + q)², which is never negative (left).
So no fraction, done twice, gives −2, the half turn whose lift is −1. The half turn has no half on the line.

**The sign patterns fill it.** Page 9.2.5.4.5 built cos and sin from exp's terms with two sign patterns: cos's
1, 0, −1, 0, … and sin's 0, 1, 0, −1, …. Read as one pair, they move one step at a time by the same rule,
(x, y) ↦ (−y, x): a quarter turn of the plane (middle). Done twice, that turn is −1. So it is the missing half of
the half turn. Call the pair (0, 1) **i**. Multiplying pairs so that multiplying by i is this turn gives i · i = −1,
and the n-th power of i is exactly (cos's n-th sign, sin's n-th sign).

**Euler's formula follows term by term.** exp's series at i·t has terms iⁿ · tⁿ/n!, so each term is cos t's term
plus i times sin t's term, and the sums land in the brackets of cos t and sin t: e^(it) = cos t + i sin t. At
t = π the sums land on −1 (right). Lean checks that to four places at both ends of π's bracket.

The integer version of the same i, the quarter step q = −1 + i lifting to i, is on
[3.1.5](../../../../3__quantum/3_1__why-i/3_1_5__e-i-pi/README.md). This page finds the same i a second way, from
the series, and ties it to e^(iπ).

## What is proved

A point of the plane `Pt` is the library's one complex record `ComplexNumber` of page [7.2.2](../../../../7__pure-math/7_2_2__complex-analysis/README.md)
with fraction parts (since Dec 17, 2026; before that the page had its own pair type), so its sums and products are
`ComplexNumber.add` and `ComplexNumber.mul`. Complex numbers whose parts are numbers are page [9.2.5.4.53](../9_2_5_4_53__constructive-reals/README.md).

| Piece | Lean | What it is |
|---|---|---|
| the gap | `no_fraction_halves_the_half_turn` | no fraction q has q + q + q·q = −2 |
| the quarter turn | `Pt.turn`, `Pt.quarter_turn_twice`, `Pt.quarter_turn_four`, `Pt.quarter_turn_keeps_length` | (x, y) ↦ (−y, x); twice is −1, four times is back, length kept |
| one pattern | `Pt.quarter_turn_steps_the_patterns` | the turn takes (cw n, sw n) to (cw (n + 1), sw (n + 1)) |
| i | `ComplexNumber.imaginaryUnit`, `Pt.mul_i_equal_quarter_turn`, `Pt.i_squared_equal_neg_one`, `Pt.i_pow_equal_signs` | i = (0, 1); i · u is the turn of u; i · i = −1 (page 7.2.2's `ComplexNumber.mul_imaginaryUnit_imaginaryUnit_eq_wall` at fractions); iⁿ = (cw n, sw n) |
| e^(it) | `expITerm_parts`, `expISum_parts`, `exp_i_t_lands_in_cos_sin` | each term and each sum splits into cos t's and sin t's; the sums land in their brackets |
| e^(iπ) | `exp_i_pi_four_places` | at 3.1415 and 3.1416 (π lies between), cos is within 0.0001 of −1 and sin crosses 0 |

## What is still open

- ~~**e^(iπ) = −1 exactly.**~~ Done Dec 13, 2026 on [9.2.5.4.13](../9_2_5_4_13__euler-identity/README.md): e^(iπ) + 1 = 0
  at the number π, as a limit of exp's series at fractions near π.
- **Why this multiplication.** The rule (a, b)(c, d) = (ac − bd, ad + bc) is chosen so that multiplying by i is the
  quarter turn and the line multiplies as before. That it is the only such rule is the classical fact that a
  turn-and-stretch of the plane is a complex number; it is not proved here.

## Assumptions

- Fractions and pairs of fractions only. cos and sin come from page 9.2.5.4.5 and π from page 9.2.5.4.7.
- The e^(iπ) row is a check at two fractions, not the identity.

## Known vs new

- **Known:** all of it. i² = −1 as the quarter turn (Wessel 1799, Argand 1806); e^(it) = cos t + i sin t
  (Euler 1748); the powers of i cycling 1, i, −1, −i. Mathlib: `Complex.I_sq`, `Complex.exp_mul_I`,
  `Complex.exp_pi_mul_I`.
- **Reframed (ours):** i read as the missing half of the operation's half turn, found as the step cos's and sin's
  sign patterns already take, with Euler's formula on brackets of fractions in core Lean. Not new math.

## Files

- [`Lean_9_2_5_4_8__I.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_8__I.lean): the definitions and theorems.
- [`figures.py`](figures.py) draws [figures/i.png](figures/i.png) with exact fractions and checks the sums; its output is in [figures_output.txt](figures_output.txt).
