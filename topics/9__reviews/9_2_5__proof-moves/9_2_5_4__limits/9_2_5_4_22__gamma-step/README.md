# Γ(s + 1) = s · Γ(s) at every fraction (Dec 13, 2026)

**Tree [9.2.5.4.22-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.4 Limits · Lean: `Lean_9_2_5_4_22__GammaStep.lean`

## What this is

Step 4 of the road to Gamma at fractional points (Brennan, Dec 13, 2026: "Yes let's go!"): Γ(s + 1) = s · Γ(s) for
every fraction s = p/q, by parts, out to infinity. Status: working (steps 1 to 4 done; the bridge to t^s is later).
Parent: [9.2.5.4 Limits](../README.md); builds on [9.2.5.4.21 Γ at fractions](../9_2_5_4_21__gamma-at-fractions/README.md).
Lean: [`Lean_9_2_5_4_22__GammaStep.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_22__GammaStep.lean),
core Lean only, no `sorry`.

## The picture

Take the curve −(1/q) u^p e^(−u^q). How fast it rises is the difference of two curves: u^(p+q−1) e^(−u^q), whose
area gives Γ(s + 1), less s times u^(p−1) e^(−u^q), whose area gives Γ(s). So out to any end X the two areas differ
by exactly the end value (1/q) X^p e^(−X^q). That end value shrinks like 1/X, so out to infinity the gap closes and
Γ(s + 1) = s · Γ(s). One argument for every p and q.

## What is proved

| Piece | Lean | What it is |
|---|---|---|
| By parts out to X | `stepCurve_close`, `area_by_parts_at_fraction` | ∫₀^X u^(p+q−1) e^(−u^q) − s ∫₀^X u^(p−1) e^(−u^q) = −(1/q) X^p e^(−X^q), with the product rule and the chain rule move |
| The end term shrinks | `endTerm`, `endTerm_le_zero`, `endTerm_ge` | between −2 (p + 1)!/(1 + j) and 0 at X = 1 + j |
| **New candidate move** (now on page 9.2.5.4.17, merged with the tail-bound form, Dec 14, 2026) | `yield_area_to_infinity_equal_by_shrinking_bound` | if the areas out to farther ends close in on Y, with any shrinking gap, the area out to infinity is Y |
| Helper for it | `yield_area_to_end_within_tail_bound_of_area_to_infinity` | the area out to infinity sits within the tail of each area out to an end |
| **Γ(s + 1) = s Γ(s)** | `gamma_at_fraction_plus_one_equal_fraction_times_gamma` | for s = (n + 1)/(Q + 1): Γ((n + Q + 2)/(Q + 1)) = s · Γ((n + 1)/(Q + 1)) |
| Check | `gamma_three_halves_equal_half_gamma_half` | Γ(3/2) = (1/2) Γ(1/2) |
| Helpers | `le_of_points`, `le_of_le_add_small`, `scale_lo`, `scale_hi`, `scale_neg_equal_neg_scale`, `scale_scale`, `boundedBy_scale`, `overQ`, `frac`, `stepBound`, `stepBound_small`, `fracArea_step_within` | bracket order and scaling, the step's bound |
| Splitting a power (the shared fact in [OrderedFieldFacts](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__OrderedFieldFacts.lean), cited here since Dec 18, 2026) | `OrderedFieldFacts.pow_add` | u^(m + Q) = u^m · u^Q, used to split the height u^(n+Q) of the step curve. Picture: scaling a length by u m + Q times is scaling it m times and then Q more, so the stretched lengths multiply |

## What is still open

- Γ(kp/kq) = Γ(p/q): the same fraction written two ways gives the same number (change of variables u = v^k).
- The bridge to the t-form ∫₀^∞ t^(s−1) e^(−t) dt needs t^s for fractional s, from exp and log.
- Γ(1/2) = √π is not attempted here.

## Assumptions

- p = n + 1 ≥ 1 and q = Q + 1 ≥ 1 are whole numbers; the ends out to infinity are 1, 2, 3, …. Nothing here is
  checked only numerically.

## Known vs new

- **Known:** Γ(s + 1) = s Γ(s) by integrating by parts (Euler). Mathlib: `Real.Gamma_add_one`, `Complex.Gamma_add_one`.
- **Reframed (ours):** proved on brackets of fractions in core Lean, through the substitution t = u^q so that only
  whole powers appear. The shrinking-bound move is a restatement of a standard limit fact. Not new math.

## Files

- [`Lean_9_2_5_4_22__GammaStep.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_4_22__GammaStep.lean): the theorems.
