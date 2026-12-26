# Tate's uniformisation: where the operation meets the Tate curve

**Tree [7.4.2.1-W](../../../../docs/TREE.md)** · working · 7 Pure-math branches › 7.4 Numbers and primes

> **Names:** some words on this page (Euler operator, invariant derivative, tangent) also mean something else in standard math, physics or computing. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** the plan for proving Tate's uniformisation (the Tate curve is the multiplicative group rolled up into a torus) with the circle operation doing real work in it, and its first step. Status: working. Step 1 and the operation's half of step 2 are built in Lean on main (Dec 15, 2026); steps 3 and 4 are future work. Parent: [Elliptic curves lead](../README.md). Lean: [`Lean_7_4_2_1__TateDifferential.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_7_4_2_1__TateDifferential.lean) (step 1), [`Lean_7_4_2_1__TateFormalLogarithm.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_7_4_2_1__TateFormalLogarithm.lean) (step 2, the operation's half), and the candidate field [`Lean_9_2_5_1__InvariantDerivative.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_1__InvariantDerivative.lean). The curve itself: [`MathlibCandidates/TateCurve.lean`](../../../../lean-library-mathlib/MathlibCandidates/TateCurve.lean).

Started Dec 15, 2026, on the pick: "Let's start with the Tate curve."

## The picture

![The operation multiplies slopes; the helix lift turns that into adding; one ring with its edges glued is the Tate curve](figures/tate_picture.png)

1. On dial 1 the operation's element a is the line with slope u = 1 + a, and composing elements multiplies slopes: turns add, sizes multiply.
2. The helix lift (log u) turns multiplying into adding. Fix a slope q smaller than 1. Then u and qu sit one fixed step apart, so the plane of slopes, read modulo q, is one shaded cell of a lattice.
3. The same thing drawn on the slopes: keep the ring between the circles of size |q| and 1, and glue the outer edge to the inner one by u → qu. The result is a torus.

Tate's theorem says that torus is an elliptic curve, the Tate curve E_q, and that the curve's chord-and-tangent addition is exactly the operation's multiplying of slopes, read modulo q. At q = 0 the ring becomes the punctured disc, the curve becomes the node, and the addition becomes the circle operation itself; the repo already proves that end ([shape dependencies](../../../2__shapes/2_2_8__shape-dependencies/README.md), `nodal_collinear` to `nodal_negation`, with the core's `CircleOp.slope_of_circ_equal_product_of_slopes`; [EllipticLead](../lean/Lean_7_4_2__EllipticLead.lean), `tate_q0_is_circ`).

## What exists

- **This repo:** the Tate curve over R⟦q⟧, with c₄ = E₄, c₆ = −E₆, Δ = q·(unit) and split multiplicative reduction ([Mathlib candidates](../../../../lean-library-mathlib/MathlibCandidates/README.md)). It stops before the uniformisation.
- **The Lean FLT project** (checked at commit d8c1937, Dec 13, 2026): defines Tate's series X(u, q), Y(u, q) over ℚ(u)⟦q⟧ and proves they satisfy the curve's equation (`TateCurve.weierstrass_equation`). Its proof goes through complex analysis (the ℘ function), so it rests on real and complex numbers. The uniformisation itself (`tateCurveEquiv`, `tateEquiv`) is still `sorry` there. A remark in its `TateCurve.lean` says the curve's invariant differential should pull back to du/u, unproved.
- **Mathlib:** has the ℘ function and the group of points of a Weierstrass curve, but no Tate curve (the FLT project defines its own). Not rechecked against Mathlib's newest version today.

So the step everyone is missing is the same one: the addition. That is where the operation lives.

## The route

Each step is one argument for every u, with no split into cases or ranges.

1. **The invariant differential (done, unbuilt).** u·dX/du = X + 2Y. In words: the curve's own way of measuring length along itself, dX/(2Y + X), becomes du/u, which is the operation's own measure da/(1 + a). The derivative u·d/du is "slope times d/da", the one derivative that composing with any element leaves alone.
2. **The formal groups match (the operation's half done, unbuilt; the curve's half next).** Near u = 1 (a near 0), the map from slopes to the curve carries the operation's formal group a + b + ab to the curve's formal group. Proof through the helix lift: both sides have a logarithm, step 1 says the curve's logarithm pulled back is log(1 + a), and two formal groups with the same logarithm are the same. This is where the operation does the work: the curve's addition near its zero *is* the circle operation, read through Tate's coordinates.
3. **The addition everywhere, as one identity.** φ(u) + φ(v) = φ(uv) is one identity in ℚ(u, v)⟦q⟧: every coefficient is a rational function of u and v. Step 2 says its expansion near u = v = 1 vanishes, and a rational function whose expansion vanishes is zero. How to handle the pole at u = 1 (the curve's zero) is the part still to work out.
4. **Points over a complete field.** For a field K complete for a non-archimedean size and 0 < |q| < 1: the series converge, X(qu) = X(u) (shift the sum by one; this is the gluing in picture 3), the map has kernel exactly the powers of q, and it is onto. This step is analysis over K, as in the FLT project.

The number check (`checks.py`, check 4b) already confirms the destination at sample points: the chord rule takes φ(u) and φ(v) to φ(uv), with Tate's sign (no minus).

## Step 1: the invariant differential

Tate's series are

X(u) = u/(1 − u)² + Σₙ qⁿ Σ_{d∣n} d·(uᵈ + u⁻ᵈ − 2),
Y(u) = u²/(1 − u)³ + Σₙ qⁿ Σ_{d∣n} (C(d,2)·uᵈ − C(d+1,2)·u⁻ᵈ + d).

The derivative u·d/du multiplies the monomial uᵉ by its exponent e. So u·dX/du = X + 2Y comes down to one line per monomial, the same at every power of q:

| monomial | u·d/du of X | X + 2Y |
|---|---|---|
| uᵈ | d·d | d + 2·C(d,2) = d + d(d − 1) |
| u⁻ᵈ | (−d)·d | d − 2·C(d+1,2) = d − d(d + 1) |
| u⁰ | 0 | −2d + 2d |
| q⁰ term (the node) | u(1 + u)/(1 − u)³ | (u(1 − u) + 2u²)/(1 − u)³ |

The Lean file proves each line (`scaling_derivative_on_divisor_share`), adds them over any list of divisors (`scaling_derivative_on_coefficient`, `scaling_derivative_on_period_curve_coefficient`), and proves the node's line twice, in the slope u (`nodal_scaling_derivative`) and in the operation's coordinate a = u − 1 (`nodal_scaling_derivative_in_operation_coordinate`). It is core Lean with integers only, so no real numbers anywhere.

What the Lean file does not yet do: state the identity for the series themselves (the sum over n inside ℚ(u)⟦q⟧). That is bookkeeping in `lean-library-mathlib`, next to the curve.

## Step 2, the operation's half

Picture: compose a number a with a tiny step ε, so small that ε·ε = 0. On dial k you get a + (1 + k·a)·ε: the point a, moving at its slope. So the derivative the operation itself sees is "slope times d/da", (1 + k·a)·f′(a). On dial 1 with u = 1 + a it is step 1's u·d/du.

Two facts about it, both one argument with no cases:

1. **It commutes with composing.** A tiny step taken before composing with b lands on the same point, moving at the same speed, as one taken after; that is just "slopes multiply". So the invariant derivative of a ↦ f(a ∘ₖ b) is the invariant derivative of f read at a ∘ₖ b (`tiny_step_commutes_with_composition`, `invariant_derivative_commutes_with_composition`).
2. **The helix lift is the one series with invariant derivative 1.** L(a) = log(1 + k·a)/k has derivative 1/(1 + k·a), the reciprocal of the slope, so its coefficients are (−k)ⁿ/(n + 1). Any series with constant term 0 and invariant derivative 1 is L, because the aⁿ coefficient of the invariant derivative fixes the next coefficient once the one before is known (`series_equal_of_equal_invariant_derivative`, `helix_lift_unique`). Fractions only.

What is left of step 2 is the curve's half: the curve's measure dX/(2Y + X) is unchanged by the curve's own addition (classical), and the curve's formal parameter along φ, as a series in a, has the curve's logarithm equal to L. Then φ(a ∘ b) = φ(a) ⊕ φ(b) near u = 1. That half needs series substitution, so it is the hard part.

## The journey so far

- The first idea was Tate's own route: theta functions and "a function that repeats under u → qu with no poles is constant". In a ring of formal series the shift u → qu pushes series out of the ring (it needs negative powers of q), so the argument needs the analytic setting of step 4. Set aside, not dropped.
- The FLT project's proof of the curve equation goes through complex analysis. It is a good proof but can't be redone in Root Composition Language, which has no real numbers. Its series and statements are reusable.
- The FLT file's remark about du/u pointed at step 1. Checking it showed the identity is one line per monomial, which is why it is short and global.
- For step 2 the first plan was the chain rule on polynomials. Composing with a tiny step (a dual number) turned out simpler: the invariance becomes "slopes multiply" with no chain rule to prove, and it is the same as forward-mode automatic differentiation.
- The helix lift has fractional coefficients, so the uniqueness proof first tried integers and then moved to fractions; the counting index is built by counting so its sign is one induction away.
- Lean couldn't be installed where this was written, so the files are unbuilt; they need the Mac build.

## Moves and fields

No new move. Step 1 uses the line's `slope` field (u is the slope of the element a on dial 1). One candidate field, added Dec 15, 2026 for the review: the operation's **invariant derivative**, (1 + k·a)·d/da on dial k ([`invariant_derivative`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_1__InvariantDerivative.lean), page 9.2.5.1, on the [review list](../../../../docs/MOVES-REVIEW.md)). It is read off the existing `slope` field and the dual number's `tangent` field, so it is written as a field, not a move. Standard terms: left-invariant vector field (Lie theory), Euler or theta operator u·d/du (number theory, q-series), homogeneity operator (algebra), forward-mode automatic differentiation with dual numbers (computer science). The step 2 file reads the same operator on series, coefficient by coefficient; a Lean bridge between the two readings is still to write.

## Assumptions

- Step 1's Lean proves the identity coefficient by coefficient, for each divisor and any list of divisors, and the node's term as an identity of numerators over (1 − u)³. Turning that into the statement about the full series is not yet in Lean.
- The derivative of u/(1 − u)² is computed by the quotient rule written as an integer identity; the quotient rule itself is not proved here.
- Step 2's Lean works with polynomials (the candidate field) and with formal series, the library's one series object ([9.2.5.8](../../../9__reviews/9_2_5__proof-moves/9_2_5_8__formal-power-series/README.md)), for the helix lift; there the slope's reciprocal is a true inverse, (1 + k·q)·Σ(−k·q)ⁿ = 1 (`slope_times_reciprocal_slope`). The two readings of the invariant derivative are not yet tied together in Lean.
- The checks are exact (sympy) up to q⁶ and numerical (40 digits) for the destination; check 4b is evidence for step 3, not a proof.

## Known vs new

- **Known:** all of it. Tate (1959, published 1995); Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, chapter V (the series, the uniformisation, φ*ω = du/u); the Tate curve's formal group is the multiplicative one. The invariant vector field of a Lie group and its invariance under translation; the formal logarithm and the uniqueness of formal integration in characteristic 0 (Silverman, *The Arithmetic of Elliptic Curves*, IV.5); derivatives through dual numbers (forward-mode automatic differentiation).
- **Ours:** the reading (the uniformisation as the circle operation's slopes rolled up; du/u as the operation's invariant differential), the per-monomial proof layout, and the route through steps 2 and 3, which we have not yet checked against the literature. Nothing here is new mathematics.
- **In Lean:** as far as we found, no one has proved φ*ω = du/u or the uniformisation in Lean; the FLT project states the uniformisation and leaves it open.

## Checks

`checks.py` (research check): 7 of 7 pass, including check 5 for step 2's operation half ([`checks_output.txt`](checks_output.txt)). `figures.py` draws the picture.
