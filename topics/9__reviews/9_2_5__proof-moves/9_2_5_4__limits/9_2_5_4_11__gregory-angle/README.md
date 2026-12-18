# Gregory's sum is the angle of 1 + ix (Dec 13, 2026)

**Tree [9.2.5.4.11-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_11__GregoryAngle.lean`

## What this is

Twice Gregory's sum at x is the angle of (1 + ix)²: cos of it is (1 − x²)/(1 + x²) and sin of it is 2x/(1 + x²),
for 0 ≤ x ≤ 1/5. It is step 3 of 4 toward cos (π/2) = 0, the plan Brennan approved on Dec 13, 2026 ("Build it in
that order") after asking "Let's prove that pi is the turning point of cos". Status: working. Parent:
[9.2.5.4 Limits](../README.md); builds on [9.2.5.4.7 π](../9_2_5_4_7__pi/README.md),
[9.2.5.4.9 angle addition](../9_2_5_4_9__angle-addition/README.md) and
[9.2.5.4.10 cos and sin of a number](../9_2_5_4_10__cos-of-a-number/README.md). Lean:
[`Lean_9_2_5_4_11__GregoryAngle.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_11__GregoryAngle.lean),
core Lean only, no `sorry`.

## The picture

Walk from 0 to x in L equal short steps. Over one step of length h, two things turn by nearly the same amount:
Gregory's sum, x − x³/3 + x⁵/5 − …, grows by about h/(1 + a²), and the point (1 + ix)²/(1 + x²) on the circle turns
by about twice that. Both "about"s are off by at most a fixed number times h². So, measured against that point, the
angle 2·(Gregory's sum) barely moves on each step: by h² times a constant, plus the series' own leftovers.

L steps of size x/L add up to L · h² · constant = constant · x²/L, which shrinks as L grows. At the start both
angles are 0, so at the end they agree: cos and sin of twice Gregory's sum are the real and imaginary parts of
(1 + ix)²/(1 + x²). No derivative is taken anywhere; the short-step bounds are polynomial algebra.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| twice Gregory's sum as a number | `gregoryDoubleAngle` | even sums below, odd sums above; the gap after n rounds is at most 2/(4n + 1) |
| Gregory's short step | `greg_step_close` | for 0 ≤ a ≤ b ≤ 1/5, G(b) − G(a) is within h² + h·a²ⁿ of h/(1 + a²) |
| powers keep order (proved on [9.2.5.4.24](../9_2_5_4_24__fraction-powers/README.md), cited here since Dec 18, 2026) | `FractionPowers.pow_le_pow_of_le` | 0 ≤ a ≤ b gives aⁿ ≤ bⁿ, used in the short steps' bounds on a²ⁿ and b²ⁿ. Picture: the n-dimensional cube of side a fits inside the cube of side b, so its volume aⁿ is the smaller |
| the circle's short step | `turn_close` | the turn from (1 + ia)² to (1 + ib)² (as unit points) is 1 + 2ih/(1 + a²), up to 2h² |
| small angles | `series_past_two`, `cos_two_terms`, `sin_two_terms` | for \|w\| ≤ 1, cos w and sin w are 1 and w, up to 3w² |
| one step | `step_algebra`, `trig_step` | with angle addition (9.2.5.4.9): the angle measured against the circle point moves by at most 4·2ᴺ/N! + 16·(64h² + 2h·a²ⁿ) |
| adding up | `telescope`, `walk_start`, `walk` | L steps from 0 to x ≤ 1/5 add up to at most L times one step's bound |
| the limit | `walk_end` | L, n and N can be picked to make the total as small as asked |
| the angle of 1 + ix | `cos_gregoryDoubleAngle`, `sin_gregoryDoubleAngle` | cos (2·G(x)) = (1 − x²)/(1 + x²) and sin (2·G(x)) = 2x/(1 + x²) for 0 ≤ x ≤ 1/5 |

## What is still open

- **Step 4: done Dec 13, 2026** on [9.2.5.4.12](../9_2_5_4_12__cos-half-pi/README.md): cos (π/2) = 0.

## Assumptions

- A number is a bracket of fractions (page 9.2.5.4); cos and sin of a number are page 9.2.5.4.10's. Gregory's sums are
  page 0.3.2's. The range 0 ≤ x ≤ 1/5 is what Machin's formula needs (1/5 and 1/239); it keeps every short-step bound
  a plain constant. Nothing here is checked only numerically.

## Known vs new

- **Known:** arctan x = x − x³/3 + x⁵/5 − … (Gregory 1671; Madhava in Kerala earlier), cos (2 arctan x) =
  (1 − x²)/(1 + x²) and sin (2 arctan x) = 2x/(1 + x²) (the tangent half-angle formulas). Mathlib has `Real.arctan`,
  `Real.cos_arctan` and the series as `Real.hasSum_arctan`.
- **Reframed (ours):** the proof walks in short steps on brackets of fractions, with angle addition and polynomial
  bounds, and never differentiates. Not new math.

## Files

- [`Lean_9_2_5_4_11__GregoryAngle.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_11__GregoryAngle.lean): the theorems.
