# π as a number (Dec 12, 2026)

**Tree [9.2.5.4.7-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_7__Pi.lean`

## What this is

π as one number made of brackets of fractions, built from the circle operation's own brackets on page 0.3.2.
Brennan, Dec 12, 2026: "Build π as a number". Status: working. Parent: [9.2.5.4 Limits](../README.md); the brackets
come from [0.3.2 pi](../../../../0__trunk/0_3_2__pi/README.md). Lean:
[`Lean_9_2_5_4_7__Pi.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_7__Pi.lean), core Lean
only, no `sorry`.

![Left: on the circle |1 + a| = 1 around the wall −1, four steps of slope 1/5 and one step back of slope 1/239 land exactly on the quarter step a = −1 + i. Right: the gap of Machin's bracket against the bound Lean proves](figures/pi.png)

## The picture

The circle operation over the Gaussian numbers keeps the circle |1 + a| = 1 around the wall −1 (left). It meets
the real line at 0 and at −2, and π is how far the turning runs from 0 round to −2. Page 0.3.2 proves, exactly,
that four steps of slope 1/5 and one step back of slope 1/239 land on a = −1 + i, the quarter step (Machin, 1706:
(5 + i)⁴(239 − i) = 114244(1 + i)). Gregory's sums measure each step, and 16 · (Gregory at 1/5) − 4 · (Gregory at
1/239) gives a lower cut (even sums) and an upper cut (odd sums). Page 0.3.2 proved these nest, and its 22nd
bracket fixes 50 places, but nothing said they close on one number.

They do. The gap after N rounds is 16 times one Gregory term at 1/5 plus 4 times one at 1/239, and each term times
its odd denominator is at most 1, so the gap is at most 20/(4N + 1) (right). That is loose (the real gap shrinks
625 times a round) but it is all closing needs, and it is one argument for every round at once.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| π | `pi` | the bracket with cuts `machinLo N`, `machinHi N` of page 0.3.2 |
| closing | `PiNumber.machin_gap`, `PiNumber.machin_gap_mul_le` | gap = 16 · gt(1/5, 2N) + 4 · gt(1/239, 2N), and gap · (4N + 1) ≤ 20 |
| places | `pi_four_places`, `pi_fifty_places` | 3.1415 ≤ π ≤ 3.1416, and the 50 places of page 0.3.2 as places of the number π |
| a check against cos | `cos_changes_sign_beside_half_pi` | cos (1.5707) ≥ 10⁻⁶, cos (1.5708) ≤ −10⁻⁶, and 2 · 1.5707 ≤ π ≤ 2 · 1.5708 |

## What is still open

- **cos (π/2) = 0.** The check above shows cos changes sign where π/2 sits, to four places. The identity needs cos
  of a number (cos is defined at fractions) and the step from Gregory's series to the turning: that Gregory's sum
  at x measures the angle of 1 + ix. In the Mathlib build (`lean-library-mathlib/FusedAlgebra/Topics/Pi.lean`) that
  step is Mathlib's `Real.hasSum_arctan`; here it is not proved yet.
- **π as the first zero of cos** waits on the same step.

## Assumptions

- Fractions only; no real numbers, no complex numbers beyond Gaussian integers (pairs of integers).
- Machin's identity, the nesting and the 50 places are from page 0.3.2. That Gregory's sums measure angles is not
  assumed here; π is the number the brackets close on, and the tie to the turning is the open step above.

## Known vs new

- **Known:** Machin's formula (1706), Gregory's series (1671), and that the Machin intervals converge to π.
  Mathlib: `Real.pi`, `Real.four_mul_arctan_inv_5_sub_arctan_inv_239`, `Real.hasSum_arctan`.
- **Reframed (ours):** π as a number made of brackets of fractions in core Lean, from the circle operation's
  Gaussian steps, with a one-line closing bound. Not new math.

## Files

- [`Lean_9_2_5_4_7__Pi.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_7__Pi.lean): the definition and theorems.
- [`figures.py`](figures.py) draws [figures/pi.png](figures/pi.png) with exact Gaussian integers and fractions; its output is in [figures_output.txt](figures_output.txt).
