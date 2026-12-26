# The multiplicative period curve as a formal series

**Tree [7.4.2.2-W](../../../../docs/TREE.md)** · working · 7 Pure-math branches › 7.4 Numbers and primes › 7.4.2 Elliptic curves · Lean: `Lean_7_4_2_2__MultiplicativePeriodCurve.lean`

> **Names:** some words on this page (period) also mean something else in standard math, physics or computing. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

The multiplicative period curve, also called the Tate curve, over formal power series in q, with its invariants,
proved in the core library without Mathlib. Status: working; built and checked, with no `sorry`, no axiom of choice
and no real numbers. Parent: [Elliptic curves lead](../README.md). Lean:
[`Lean_7_4_2_2__MultiplicativePeriodCurve.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_7_4_2_2__MultiplicativePeriodCurve.lean).
The series are the library's one series object ([9.2.5.8](../../../9__reviews/9_2_5__proof-moves/9_2_5_8__formal-power-series/README.md)).
The Mathlib draft of the same curve stays in
[`MathlibCandidates/TateCurve.lean`](../../../../lean-library-mathlib/MathlibCandidates/TateCurve.lean); this page
proves its 23 statements that do not need Mathlib. Where the curve goes next, the uniformisation, is
[7.4.2.1](../7_4_2_1__tate-uniformisation/README.md).

## The picture

Fix a small period q. The nonzero numbers, with u and q·u counted as the same point, roll up into a torus, and that
torus is the cubic curve

y² + xy = x³ + a₄·x + a₆,  a₄ = −5·s₃,  a₆ = −(5·s₃ + 7·s₅)/12,  s_k = Σ_{n ≥ 1} σ_k(n)·qⁿ,

where σ_k(n) adds the k-th powers of the divisors of n. Setting q = 0 leaves y² + xy = x³, the nodal cubic, whose
chord-and-tangent rule is the circle operation itself
([2.2.8](../../../2__shapes/2_2_8__shape-dependencies/README.md), `nodal_collinear` to `nodal_negation`, with the core's
`CircleOp.slope_of_circ_equal_product_of_slopes`). So the curve is the operation's own curve, bent by q.

## Why twelve divides 5d³ + 7d⁵

![Square pyramids of sides 1 to 4, and d²·(d² − 1) next to twelve stacks of pyramids](figures/twelve-pyramid-stacks.png)

The division by 12 in a₆ has to be exact. The usual proof checks the twelve remainders of d mod 12 one by one. Here it
is one argument for every d:

- Six square pyramids of side d fill a d × (d + 1) × (2d + 1) box: 6·(0² + 1² + ⋯ + d²) = d(d + 1)(2d + 1).
- Going from d to d + 1 adds (d + 1)²·((d + 1)² − 1) − d²·(d² − 1) = 2d(d + 1)(2d + 1), which is twelve pyramids of
  side d. So d²·(d² − 1) is twelve times the stack T(d) of pyramids of sides 0 to d − 1 (right panel).
- Then 5d³ + 7d⁵ = 12d³ + 7d·d²(d² − 1) = 12·(d³ + 7d·T(d)).

So a₆ is defined with no division at all: its coefficients are Σ_{d ∣ n} (d³ + 7d·T(d)), and 12·a₆ = −(5s₃ + 7s₅) is
proved coefficient by coefficient.

## What is proved

| statement | equation | Lean |
|---|---|---|
| twelve divides 5d³ + 7d⁵ | 12·(d³ + 7d·T(d)) = 5d³ + 7d⁵ | `twelve_mul_twelfth_of_five_cube_add_seven_fifth_power`, `twelve_divides_five_cube_add_seven_fifth_power` |
| and so 5σ₃(n) + 7σ₅(n) | 12·t(n) = 5σ₃(n) + 7σ₅(n), t(0) = 0, t(1) = 1 | `twelve_mul_twelfth_of_divisor_power_sum_combination`, `twelve_divides_divisor_power_sum_combination` |
| the coefficients | 12·a₆ = −(5s₃ + 7s₅); a₄, a₆ have no constant term; the q-coefficient of a₆ is −1 | `twelve_mul_a_six`, `coeff_zero_a_four`, `coeff_zero_a_six`, `coeff_one_a_six` |
| the b's | b₂ = 1, b₄ = 2a₄, b₆ = 4a₆ | `curve_b₂`, `curve_b₄`, `curve_b₆` |
| the c's | c₄ = E₄ = 1 + 240s₃ and c₆ = −E₆ = −(1 − 504s₅) | `curve_c₄`, `curve_c₆` |
| the discriminant | 1728·Δ = E₄³ − E₆² | `curve_c_relation` (from `LongFormCubicCurve.c_relation`, every long-form cubic; the curve object is shared with the other elliptic pages in [`Lean_7_4_2__LongFormCubicCurve.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_7_4_2__LongFormCubicCurve.lean)) |
| E₄ is invertible | its constant term is 1 | `weight_four_modular_series_has_inverse` |
| Δ = q times a unit | Δ = q·u, u₀ = 1; q divides Δ, q² does not (when 1 ≠ 0) | `discriminant_equal_indeterminate_mul_invertible`, `indeterminate_divides_discriminant`, `indeterminate_squared_not_divides_discriminant` |
| q = 0 is the nodal cubic | the curve at q = 0 is y² + xy = x³ | `curve_at_zero_period` |

Each identity between series is one call of the ring prover once 12·a₆ = −(5s₃ + 7s₅) is in hand. For Δ: a
long-form cubic y² + xy = x³ + x·A·x + x·B has Δ = x·(−B + x·(A² − 64x·A³ − 432B² + 72A·B)), one ring identity
(`discriminant_of_multiple_coefficients`). With x = q, A and B are the tails of a₄ and a₆, and the unit's constant
term is minus the q-coefficient of a₆, which is 1.

## Moves and fields

No new move: the work is algebra on the series object, done by `constructive_ring`. The cubic curve is an object with
five fields a₁, a₂, a₃, a₄, a₆; its b's, c's and discriminant are read off them with dot notation, like fields.
Nothing here needed a move the language lacks.

## Assumptions

- Everything is over any commutative ring R (core Lean's `Lean.Grind.CommRing`). "q² does not divide Δ" asks for
  1 ≠ 0 in R, which is Mathlib's `Nontrivial`.
- "Invertible" is the existence of an inverse series, Mathlib's `IsUnit`.
- t(n) is defined as Σ_{d ∣ n} (d³ + 7d·T(d)) instead of (5σ₃(n) + 7σ₅(n))/12. The two agree by
  `twelve_mul_twelfth_of_divisor_power_sum_combination`.
- Not here, because they need Mathlib for now: minimal models and split multiplicative reduction over the Laurent
  series field, and the link to modular forms (the q-expansions of E₄, E₆ and the discriminant form). They stay in the
  Mathlib draft.

## Known vs new

- **Known:** the curve and every statement on this page (Tate, 1959, published 1995; Silverman, *Advanced Topics in
  the Arithmetic of Elliptic Curves*, chapter V). The Lean FLT project has the same series over ℤ⟦q⟧.
- **Ours:** the proof of 12 ∣ 5d³ + 7d⁵ through stacked square pyramids, one induction with no remainders, as far as
  we found not in the literature in this form (the identity d²(d² − 1) = 12·Σ_{j<d} Σ_{i≤j} i² is elementary); and a
  build of the curve's invariants that is constructive, free of the axiom of choice and free of Mathlib.

## Checks

The Lean file is part of the core library build (`bash lean-library/build.sh`). `figures.py` draws the picture (256
colours).
