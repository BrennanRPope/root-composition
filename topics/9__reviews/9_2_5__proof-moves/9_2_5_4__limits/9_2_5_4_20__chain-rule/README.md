# The chain rule, and e^(−u^q) as a curve (Dec 13, 2026)

**Tree [9.2.5.4.20-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_20__ChainRule.lean`

## What this is

Step 2 of the road to Gamma at fractional points (Brennan, Dec 13, 2026: "Yes let's go!"): the chain rule as a
candidate move, a number curve read along a rising curve, and e^(−u^q) as a number curve, with the check
∫₀^X q u^(q−1) e^(−u^q) du = 1 − e^(−X^q). Status: working (step 2 of 4). Parent: [9.2.5.4 Limits](../README.md);
builds on [9.2.5.4.18](../9_2_5_4_18__gamma/README.md) and [9.2.5.4.19](../9_2_5_4_19__number-curve-rules/README.md).
Lean: [`Lean_9_2_5_4_20__ChainRule.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_20__ChainRule.lean),
core Lean only, no `sorry`.

## The picture

Walk along u while a second walker moves along t = u^q. If F grows at rate f in t, then F read at u^q grows at rate
f times how fast u^q moves, q u^(q−1). That is the chain rule. Read backwards it is substitution: the area under
q u^(q−1) e^(−u^q) from 0 to X is the area under e^(−t) from 0 to X^q, which step 3 already knows is 1 − e^(−X^q).
Only whole powers of u appear, so there is no blow-up at 0, and one argument covers every whole q ≥ 1.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| **yield close antiderivative along rising curve** (candidate) | `yield_close_antiderivative_along_rising_curve` | the chain rule; read backwards, substitution |
| Rising, landing inside | `RisesOn`, `MapsInto`, `pow_rises`, `pow_mapsInto` | u^n rises on [0, X] and lands in [0, X^n] |
| Slope bounds compose | `slopeBound_comp` | f read along g has slope bound Lf · Lg |
| A number curve read along a rising curve | `NumberCurve.along`, `value_along` | its heights at g t (exactly c's heights there) |
| e^(−u^q), q = Q + 1 | `expNegPowCurve`, `expNegPowCurve_value_equal_exp` | as a number curve on [0, X], heights e^(−u^q) |
| q u^(q−1) | `slope_powRate`, `powRate_boundedBy` | its slope and size bounds |
| **First check** | `substCheckCurve`, `substCheck_close`, `area_under_substitution_check` | ∫₀^X q u^(q−1) e^(−u^q) du = 1 − e^(−X^q) |

The move is named "along", not "composition", because composition in this repo means the root composition a ∘ₖ b.

## What is still open

- Γ(p/q) = q ∫₀^∞ u^(p−1) e^(−u^q) du out to infinity, checked against whole-number Γ at q = 1: step 3.
- Γ(s + 1) = s Γ(s) at every fraction, by parts: step 4.

## Assumptions

- g rises on the interval and lands inside the interval where F is known; q is a whole number at least 1. Nothing
  here is checked only numerically.

## Known vs new

- **Known:** the chain rule and integration by substitution. Mathlib: `HasDerivAt.comp`,
  `intervalIntegral.integral_comp_mul_deriv` (on ℝ).
- **Reframed (ours):** the second-order form on fractions in core Lean, every constant written down. Not new math.

## Files

- [`Lean_9_2_5_4_20__ChainRule.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_20__ChainRule.lean): the theorems.
