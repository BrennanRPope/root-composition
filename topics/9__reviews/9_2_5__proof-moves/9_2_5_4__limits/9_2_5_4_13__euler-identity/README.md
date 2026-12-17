# Euler's identity at the number π (Dec 13, 2026)

**Tree [9.2.5.4.13-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_13__EulerIdentity.lean`

## What this is

e^(iπ) + 1 = 0, proved in Lean for π the number built from Gregory's sums, with cos, sin and i all built from
fractions on the earlier limits pages. Brennan asked for it on Dec 13, 2026 ("Build it") after cos (π/2) = 0 landed,
and called it "a major milestone ... that it's all derivable from root composition language". Status: working.
Parent: [9.2.5.4 Limits](../README.md); builds on [9.2.5.4.8 i](../9_2_5_4_8__i/README.md),
[9.2.5.4.10 cos and sin of a number](../9_2_5_4_10__cos-of-a-number/README.md) and
[9.2.5.4.12 cos (π/2) = 0](../9_2_5_4_12__cos-half-pi/README.md). Lean:
[`Lean_9_2_5_4_13__EulerIdentity.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_13__EulerIdentity.lean),
core Lean only, no `sorry`.

## The picture

Pick any fraction s close to π and add up exp's series at i·s: 1 + is + (is)²/2 + (is)³/6 + …, as points of the
plane (page 9.2.5.4.8 made i the quarter turn). The running sum spirals in toward a point. Term by term its first
part is cos s's series and its second part is sin s's series, so the point it spirals to sits inside the brackets of
cos π and sin π. Those brackets close on −1 and 0 (page 9.2.5.4.12). So the closer s is to π and the more terms you
take, the closer the sum is to −1: e^(iπ) = −1.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| e^(iX) = cos X + i sin X | `exp_i_series_lands_in_cos_sin_of_number` | for any number X, exp's series at i·s, s inside X's step-n bracket and taken far enough, lands inside cos X's and sin X's step-n brackets |
| Euler's identity | `exp_i_pi_add_one_equal_zero` | for every ε > 0 there are a step n of π and a length N0 so that for every fraction s inside π's step-n bracket and every N ≥ N0, the first N terms of exp's series at i·s are within ε of −1 |

The proof is one argument for every ε, with no case split: cos π = −1 and sin π = 0 put −1 and 0 inside the same
narrow brackets that hold the series' two parts, and two points inside one bracket are no farther apart than its
width.

## What is still open

- **π is the first zero of cos.** That cos has no zero between 0 and π/2 is not proved here (page 9.2.5.4.12).
- **exp of a complex number.** e^(iX) is reached through cos X and sin X; exp of a general point x + iy, and
  e^(a + b) = e^a e^b for points, are not built.

## Assumptions

- π is page 9.2.5.4.7's bracket number; cos and sin of a number are page 9.2.5.4.10's; exp's series at i·t and the
  split into cos and sin are page 9.2.5.4.8's; cos π = −1 and sin π = 0 are page 9.2.5.4.12's. Nothing here is
  checked only numerically.

## Known vs new

- **Known:** Euler's identity e^(iπ) + 1 = 0 (Euler 1748). Mathlib: `Complex.exp_pi_mul_I`.
- **Reframed (ours):** the whole route on brackets of fractions in core Lean with no real-number type, i read as the
  missing half of the operation's half turn (page 9.2.5.4.8), and the identity stated as a limit of brackets. Not new
  math. Other versions in the repo: the compound-interest proof on
  [0.3.4](../../../../0__trunk/0_3_4__euler-identity/README.md) and the discrete Gaussian-integer version on
  [3.1.5](../../../../3__quantum/3_1__why-i/3_1_5__e-i-pi/).

## Files

- [`Lean_9_2_5_4_13__EulerIdentity.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_13__EulerIdentity.lean): the theorems.
