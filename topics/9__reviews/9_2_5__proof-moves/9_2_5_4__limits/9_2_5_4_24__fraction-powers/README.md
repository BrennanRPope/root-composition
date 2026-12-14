# Powers t^s at fractions s (Dec 13, 2026)

**Tree [9.2.5.4.24-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_24__FractionPowers.lean`

## What this is

Powers t^(p/q) for a fraction t ≥ 0, the first part of the bridge from Γ at fractions to its usual t-form
(Brennan, Dec 13, 2026: "Build t^s next"). Status: working (powers at fractions ≥ 0 done; negative powers and the
t-form are next). Parent: [9.2.5.4 Limits](../README.md); follows [9.2.5.4.23 Γ same fraction](../9_2_5_4_23__gamma-same-fraction/README.md).
Lean: [`Lean_9_2_5_4_24__FractionPowers.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_24__FractionPowers.lean),
core Lean only, no `sorry`.

## The picture

The q-th root of t is found by halving: start with [0, 1 + t], test the midpoint (is its q-th power at most t?),
keep the half that still straddles t, and repeat. The kept intervals shrink to one number r, and r^q = t. Then
t^(p/q) is r^p. Only whole powers are ever taken, the same as on the Γ pages.

The rules all come from one move: two numbers at or above zero with equal q-th powers are equal. If one were above
the other, their q-th powers would be kept apart by a fixed gap, and brackets that narrow can't hide a fixed gap.

The plan said "from exp and log". That route needs exp(log t) = t, which isn't proved here yet, so the powers are
built from roots, which needs nothing new. The two should agree once exp(log t) = t is proved.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| A number to a whole power | `powNum`, `powNum_holds`, `powNum_add`, `powNum_mul`, `powNum_ofRat`, `powNum_nonneg` | x^k by repeated products; x^a x^b = x^(a+b), (x^a)^b = x^(ab) |
| **New candidate move** | `yield_equal_nonnegative_numbers_by_equal_positive_powers` | x ≥ 0, y ≥ 0 and x^q = y^q give x = y |
| The q-th root by halving | `rootNum`, `rootCuts`, `halveForRoot`, `rootCuts_inv`, `rootNum_pow` | a number r ≥ 0 with r^q = t |
| Roots are unique | `equal_root_of_pow` | any number ≥ 0 whose q-th power is t is that root |
| t^(p/q) | `fracPow` | (t^(1/q))^p |
| Depends only on the fraction | `fracPow_depends_only_on_fraction` | t^(kp/kq) = t^(p/q) |
| Exponents add | `fracPow_mul_same_denominator`, `fracPow_mul` | t^a · t^b = t^(a+b), over any two denominators |
| Whole powers come back | `fracPow_over_one` | t^(p/1) = t^p |
| Root to the q | `fracPow_root_to_the_q` | (t^(1/q))^q = t |
| Checks | `fracPow_four_half_equal_two`, `fracPow_four_three_halves_equal_eight` | √4 = 2, 4^(3/2) = 8 |

## What is still open

- Negative powers t^(−s), which the t-form needs for s < 1 (t^(s−1) near t = 0).
- The t-form Γ(s) = ∫₀^∞ t^(s−1) e^(−t) dt, by the substitution t = u^q back to the fraction form.
- t^s = exp(s log t): needs exp(log t) = t, not proved yet.
- t^s for t a number rather than a fraction.

## Assumptions

- t is a fraction ≥ 0; p ≥ 0 and q ≥ 1 are whole numbers. Nothing here is checked only numerically.

## Known vs new

- **Known:** roots by bisection (the intermediate value idea), uniqueness of nonnegative roots, and the power rules
  for rational exponents. Mathlib: `Real.sqrt`, `Real.rpow`, `NNReal.rpow`, `pow_left_injective`.
- **Reframed (ours):** built on brackets of fractions in core Lean with whole powers only. Not new math.

## Files

- [`Lean_9_2_5_4_24__FractionPowers.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_24__FractionPowers.lean): the theorems.
