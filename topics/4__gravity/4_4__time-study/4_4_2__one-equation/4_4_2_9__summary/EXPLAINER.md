# The one equation, step by step (DRAFT)

> DRAFT. The equation needs a lot of explaining.
> This page builds the equation from things every physics student meets,
> one step at a time, with a picture for each step. It marks what is
> standard physics and what is new here.

![eq1. The one equation in mathematical type.](figures/eq1_one_equation.png)

$$1 + k\,A \;=\; \exp\!\left(-\,\frac{k\,E\,t}{\hbar}\right),\qquad k = e^{i\theta}$$

![ex1. The equation in four steps.](figures/ex1_explainer_steps.png)

*ex1. Step 1: the standard phase S = 1 + iT on the unit circle. Step 2: the
same point read as A, on the circle of radius 1/|k| round −1/k. Step 3: one
tick multiplies the lift by 1 + k·a, which is the operation. Step 4: the dial θ
turns circling into spiralling. Drawn by [`explainer_figure.py`](explainer_figure.py),
which also checks every claim on the picture.*

## Step 1. What everyone already knows

A particle with energy E picks up a phase as time t passes:

$$S \;=\; e^{-iEt/\hbar}.$$

E is the energy (for a particle at rest, E = mc²), ħ is the reduced Planck
constant, and S is a point on the unit circle that turns as time runs.
Scattering theory writes the same thing as

$$S \;=\; 1 + i\,T,$$

where T, the T-matrix, measures how much happened: T = 0 means nothing
happened, and S stays at 1. **All of Step 1 is standard physics.**

## Step 2. Rename the "how much happened" part

Write the same point as

$$S \;=\; 1 + k\,A,\qquad A \;=\; \frac{S - 1}{k}.$$

At k = i this is exactly S = 1 + iT, so **A is the T-matrix**. A is the
running total of what has happened since the start.

Because S sits on the unit circle, A sits on a circle of radius 1/|k|
centred on −1/k:

$$\left|\,A + \tfrac{1}{k}\,\right| \;=\; \tfrac{1}{|k|}.$$

In scattering this is the unitarity circle (the Argand circle) that every
partial wave lies on. **Also standard physics**; only the letter k in place
of i is new.

## Step 3. How the running total adds up

Cut the time into ticks Δt. Each tick multiplies the lift 1 + kA by
e^{−kEΔt/ħ}. Call one tick's own contribution

$$a \;=\; \frac{e^{-kE\Delta t/\hbar} - 1}{k}.$$

Two ticks together give

$$(1 + k\,a)(1 + k\,b) \;=\; 1 + k\,(a \circ_k b),\qquad
a \circ_k b \;=\; a + b + k\,a\,b.$$

That is the operation. So the running total is

$$A \;=\; a_1 \;\circ_k\; a_2 \;\circ_k\; \cdots \;\circ_k\; a_n,$$

and multiplying the n lifts back together gives the exponential on the right
of the equation. **The algebra is standard** (it is how exponentials multiply);
**reading it as the operation a ∘ₖ b, the one way A combines, is new here.**

## Step 4. The dial and the special point

The number k = e^{iθ} is a dial:

- **θ = 90° (k = i):** ordinary quantum time. A runs round its circle forever.
- **θ = 0° (k = 1):** imaginary time, as used for temperature. A falls straight in.
- **In between:** A spirals in toward one point.

That point is

$$A \;=\; -\frac{1}{k},\qquad\text{where}\qquad 1 + k\,A \;=\; 0.$$

There the lift is zero, so everything multiplied onto it stays zero: it
erases. Ordinary steps never reach it exactly. It is the centre of the Argand
circle, which in scattering means total absorption (S = 0). It is also the
axis the time helix winds round ([time helix](README.md#the-time-helix-drawn-as-the-operations-own-chain)).

## The same equation in known objects only

Can A and k be restated as known objects? They can.

- **A** is the T-matrix, rescaled: T = (k/i)·A. At k = i they are the same.
- **k** is a Wick rotation. Write k·t = i·τ with τ = t·e^{−iφ} and φ = 90° − θ.
  So τ is time turned into the complex plane by the angle φ: φ = 0° is real
  time, φ = 90° is imaginary time.

With those two swaps the equation reads

$$1 + i\,T \;=\; \exp\!\left(-\,\frac{i\,E\,\tau}{\hbar}\right),\qquad \tau = t\,e^{-i\varphi},$$

which is the textbook time-evolution phase in rotated time. The operation becomes
the ordinary rule for chaining two S-matrices,

$$(1 + iT_1)(1 + iT_2) \;=\; 1 + i\,(T_1 + T_2 + i\,T_1T_2),$$

and the special point −1/k becomes T = i, which is S = 0, total absorption.

So written in known objects, **every term is standard**. What is new is not a
symbol but a reading: that this one chaining rule, with its dial and its point
of total absorption, is behind all five jobs below. (Checked numerically on
1000 random dials and times.)

If only the dimensionless parts are kept, it shrinks further to
1 + kA = e^{−kx}, with x = Et/ħ the phase angle in radians. The only constant
left in it is the dial k.

## The five jobs of −1/k

| Job | What −1/k does there | Where it is tested |
|---|---|---|
| Arrow of time | spiralling in toward −1/k only runs one way | [sign](../4_4_2_8__sign/README.md), [record arrow](../4_4_2_6__record-arrow/README.md) |
| Speed of light | the Doppler factors combine by the operation, capped at the point | [one-equation](../README.md) |
| Wick switch | turning the dial θ from 90° to 0° | [one-equation](../README.md) |
| Hawking temperature | the imaginary-time period set by the dial | [one-equation](../README.md) |
| Decoherence | record overlaps multiply, which is the operation at k = −1 | [decohere](../4_4_2_3__decohere/README.md) |

## What still comes from outside

The equation does not fix the sizes of ħ, c, G or one mass (unit choices),
the pure numbers such as α ≈ 1/137, or the blank past the arrow needs. See
[plug-ins](../4_4_2_4__plug-ins/README.md).

## Known and new

- **Known:** S = e^{−iEt/ħ}, S = 1 + iT, the Argand circle, total absorption at S = 0, Wick rotation, the Hawking temperature.
- **New here:** the dial k, the operation a ∘ₖ b as the way A combines, and −1/k as the one point all five jobs share.

This is not a unification of quantum mechanics and gravity. It is one
equation that puts five known effects round a single point.
