# Rules for number curves (Dec 13, 2026)

**Tree [9.2.5.4.19-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_19__NumberCurveRules.lean`

## What this is

Step 1 of the road to Gamma at fractional points (Brennan, Dec 13, 2026: "Yes let's go!"): the rules for areas
under number curves (curves like e^(−t), whose heights are numbers): split at a point, add two curves, scale one, and
a higher curve has more area. These are the rules step 2 ([9.2.5.4.15](../9_2_5_4_15__integral-rules/README.md))
proved for fraction curves, now for number curves. Status: working (step 1 of 4). Parent:
[9.2.5.4 Limits](../README.md); builds on [9.2.5.4.16](../9_2_5_4_16__number-curves/README.md). Lean:
[`Lean_9_2_5_4_19__NumberCurveRules.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_19__NumberCurveRules.lean),
core Lean only, no `sorry`.

## The picture

A number curve is a run of fraction curves that close in on it, each step at least twice as close. Every rule here
is the fraction-curve rule applied to each curve in the run, with the closing gaps carried along. The gaps add
(for a sum), scale (for a multiple) or split (at a point), and they still halve, so the rule passes to the limit.
One argument for each rule, no case split.

## Road to Γ at fractions

Put t = u^q. Then Γ(p/q) = q · ∫₀^∞ u^(p−1) e^(−u^q) du: only whole powers, no blow-up at 0, one argument for every
fraction. Known math (a change of variables). Next steps: the chain rule and e^(−u^q) as a curve; Γ(p/q) out to
infinity, checked against whole-number Γ at q = 1; then Γ(s + 1) = s Γ(s) at every fraction, by parts.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| **yield area monotone in curve** (candidate; was yield area of number curve monotone in heights; fraction curves a setting) | `yield_area_monotone_in_curve` | a curve that is lower at every point has less area |
| **yield equal area and sum of areas split at point** (candidate; was yield equal area of number curve and sum of areas split at point; fraction curves and box heights settings) | `yield_equal_area_and_sum_of_areas_split_at_point` | ∫ₐᵉ = ∫ₐᵇ + ∫ᵇᵉ |
| **yield equal area of sum and sum of areas** (candidate; was yield equal area of sum of number curves and sum of areas; fraction curves a setting) | `yield_equal_area_of_sum_and_sum_of_areas` | ∫ (f + g) = ∫ f + ∫ g |
| **yield equal area of scaled curve and scaled area** (candidate; was yield equal area of scaled number curve and scaled area; fraction curves a setting) | `yield_equal_area_of_scaled_curve_and_scaled_area` | ∫ r·f = r · ∫ f |
| Curves on a piece, sums, multiples, shifts | `restrict`, `add`, `scale`, `shift`, `value_restrict`, `value_shift`, `area_shift` | the number-curve operations the rules talk about |
| Same heights, same area | `area_equal_of_values_equal` | two runs for one curve give one area |
| Bracket helpers | `le_of_points_with_slack`, `right_equal_sub_of_add_equal`, `value_lo_ge`, `value_hi_le` | order from close points; L + R = S and L = T give R = S − T |
| First check | `area_under_exp_neg_from_one_to_two` | ∫₁² e^(−t) dt = e^(−1) − e^(−2), by splitting ∫₀² at 1 |

Each number-curve rule is the same action as the fraction-curve rule on page 9.2.5.4.15 (a fraction curve is a number
curve with gap 0). Under the single-responsibility rule they could merge into one move per action later; kept apart
for now so each proof says which kind of curve it uses.

## What is still open

- The chain rule (composition with a whole-power map) and e^(−u^q) as a number curve: step 2.
- Γ(p/q) out to infinity, Γ(s + 1) = s Γ(s) at fractions: steps 3 and 4.

## Assumptions

- Ends of intervals are fractions. Nothing here is checked only numerically.

## Known vs new

- **Known:** additivity, linearity and monotonicity of the integral. Mathlib: `intervalIntegral.integral_add_adjacent_intervals`,
  `intervalIntegral.integral_add`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on` (on ℝ).
- **Reframed (ours):** the route on brackets of fractions in core Lean, with the halving gaps written down. Not new math.

## Files

- [`Lean_9_2_5_4_19__NumberCurveRules.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_19__NumberCurveRules.lean): the theorems.
