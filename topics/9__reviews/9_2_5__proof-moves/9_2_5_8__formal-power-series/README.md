# Formal power series over any commutative ring

**Tree [9.2.5.8-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · Lean: `Lean_9_2_5_8__FormalPowerSeries.lean`

> **Names:** some words on this page (tail) also mean something else in standard math, physics or computing. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

The core library's one formal power series object: endless lists of coefficients over any commutative ring, with the
ring laws, the variable q, and inverses for series whose constant term has an inverse. Status: working; built and
checked, with no `sorry`, no axiom of choice and no real numbers. Parent: [9.2.5 Proof moves](../README.md). Lean:
[`Lean_9_2_5_8__FormalPowerSeries.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_8__FormalPowerSeries.lean).
First users: the multiplicative period curve, also called the Tate curve
([7.4.2.2](../../../7__pure-math/7_4_2__elliptic/7_4_2_2__period-curve-series/README.md)), and the formal logarithm of
[7.4.2.1](../../../7__pure-math/7_4_2__elliptic/7_4_2_1__tate-uniformisation/README.md).

## The picture

![The coefficient of q⁴ in f·g sums the products along the staircase i + j = 4; peeling off f's constant term leaves the same staircase one step lower](figures/staircase-and-peel.png)

A formal power series is c₀ + c₁·q + c₂·q² + ⋯, kept as its list of coefficients. Nothing is ever added up to a
number, so nothing has to converge. Two series add coefficient by coefficient. They multiply like polynomials: the
coefficient of qⁿ in f·g collects the products fᵢ·gⱼ along the staircase i + j = n (left panel).

One idea carries every law: **a series is its constant term plus q times its tail**, f = f₀ + q·(tail f), where the
tail is the list shifted one place down. In the staircase this is the right panel: the first step uses f₀, and the
rest is the staircase of (tail f)·g one level lower. Written as an equation, (f·g)ₙ₊₁ = f₀·gₙ₊₁ + (tail f · g)ₙ.
Peeling the last step instead gives (f·g)ₙ₊₁ = (f · tail g)ₙ + fₙ₊₁·g₀.

## What is proved

- **The ring laws.** Commutativity: peel f off the left of f·g and off the right of g·f; what is left agrees by the
  step before, so one induction on n covers every coefficient. Associativity: peel f off both sides; the tail of a
  product splits as tail(f·g) = f₀·(tail g) + (tail f)·g, and the step before finishes. Distributivity and the unit
  laws need no induction. So the series over a commutative ring form a commutative ring (`commRing`), and the
  choice-free ring prover `constructive_ring` proves identities between series as it does between numbers.
- **The variable.** Multiplying by q shifts the list up one place, f = f₀ + q·(tail f), and q divides f exactly when
  f₀ = 0 (`eq_indeterminate_mul_tail_of_coeff_zero`).
- **Inverses.** When f₀ has an inverse u, the series has one: build it one coefficient at a time, g₀ = u and
  gₙ₊₁ = −u·(tail f · g)ₙ, which only uses coefficients already built (`mul_inverse_equal_one`). One induction.

## Moves and fields

No new move. The object has one field, `coeff`. A peel or inverse move would be a copy of Mathlib's
(`PowerSeries.eq_shift_mul_X_add_const`, `PowerSeries.invOfUnit`) with nothing of the operation's in it, so neither is
added. The finite sums are `CircleOp.E.rsum` from page 0.3.1. Its ordered-field lemmas on page 9.2.5.4.4 (congruence,
sums of zeros) could be restated over any commutative ring, as this page restates the two it needs, so that there is
one copy of each. That consolidation is left for after the pending merge that also touches that file.

## Assumptions

- The coefficients lie in a commutative ring in the sense of core Lean's `Lean.Grind.CommRing`. No order, no division
  and no decidability are assumed.
- "Has an inverse" is stated as the existence of a series g with f·g = 1, which is Mathlib's `IsUnit` in a
  commutative ring.

## Known vs new

- **Known:** all of it. Formal power series and the Cauchy product are standard algebra (Mathlib `PowerSeries`). The
  inverse by long division is textbook.
- **Ours:** the proof layout, where every law is one induction on the peel f = f₀ + q·(tail f) with no reindexing of
  double sums, and a build that is constructive and free of the axiom of choice.

## Checks

The Lean file is part of the core library build (`bash lean-library/build.sh`), which checks it for `sorry`, choice
and real numbers. `figures.py` draws the picture (256 colours).
