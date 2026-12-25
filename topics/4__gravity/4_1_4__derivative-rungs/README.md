# Does each derivative rung climb one hyperoperation under a boost?

**Tree [4.1.4-S](../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.1 Special relativity · also at 0.2 (the rungs) · follows [4.1.1](../4_1_1__relativity/) (velocity addition)

> **Names:** a **derivative rung** here is a time derivative of position (rung 1 velocity, rung 2 acceleration, rung 3
> jerk, rung 4 snap). The ladder's **rungs** are the hyperoperations of [0.2.1](../../0__trunk/0_2_1__hyperoperation-ladder/)
> (add, multiply, power, ...). This page is about whether the first follow the second. D = e^θ is a body's Doppler factor,
> B = e^φ a boost's, and w = dt/dt′ the lab clock's stretch. See [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md).

![The hunch against what a boost does, rung by rung](figures/3-hunch-vs-boost.png)

*Figure 3. Left: the hunch. Middle: what a boost does to each derivative, measured with each frame's own clock. Right:
the same, measured with the body's own clock. The red line is the wall a group can't cross.*

**Status: solid.** Dec 1, 2026. Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **15 of 15 pass** (exact, sympy, except one numeric limit). Lean:
[`Lean_4_1_4__DerivativeRungs.lean`](../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_4__DerivativeRungs.lean),
4 theorems, core Lean only. Claims C31 and C32.

## The result first

**Half right, then it stops.** Velocity composes by addition (rapidities add; it is the operation, claim C10), and
acceleration really does get multiplied under a boost, by w³ with w = dt/dt′. But jerk does not move up to power. It
gets multiplied by w⁴ and then shifted by an amount built from the acceleration, a map of the shape y = m·x + b. Every
higher rung is the same shape: rung n is multiplied by w to the power n + 1 and shifted by its lower rungs. The climb
goes into the exponent (2, 3, 4, 5, ...), which grows by adding one per rung, not into the operation.

**It can't climb, and that part is proved.** Boosts form a group, so whatever rule describes how two boosts' effects
on a rung combine has to be associative. The ladder is associative only at add and multiply (`lad_assoc_iff`, already
proved on 0.2.1), so power and everything above is ruled out for every derivative rung at once
(`DerivativeRungs.no_high_rung`).

**And the multiply is the clock, not the motion.** Measured with the body's own clock (proper time τ), acceleration,
jerk and every rung above are the same in every frame. Only the rapidity changes, and it adds. So in the body's own
terms the jet is "add, then nothing": the multiplying and shifting at rungs 2 and up come entirely from each frame
using its own clock.

**What was done before.** The repo had velocity addition as the operation (C10, page 4.1.1), the Nov 27 working rule
"wherever velocity addition shows up, consider the jet" (used for jets as layered numbers 1 + x·N on the Carnot page,
and for spatial jets, the velocity field and its tide, in the [jet river](../4_2_4__gravity-from-theory/4_2_4_2__jet-river/)),
and the full ladder with its associativity theorem (0.2.1). No page had worked out how acceleration and jerk change
under a boost. That is new to the repo here, though the physics itself is textbook.

## How it came up

The question: take the whole jet of a motion, not just its velocity. Perhaps velocity adds under a boost, acceleration
multiplies, jerk does something higher again, and so on all the way up the ladder. On that view velocity addition is
only one rung of a larger pattern. It is a fair question, and it has a clean answer.

## The steps, including the misses

### Step 1: pick coordinates where a boost is simple

A boost by v shifts the body's rapidity θ by a fixed φ (v = tanh φ) and leaves the body's own clock τ alone. So the
natural jet is θ(τ) and its derivatives dθ/dτ, d²θ/dτ², .... A boost adds φ to the first and touches none of the rest
(R2: proper acceleration γ³·a is the same in both frames). To keep everything exact we write D = e^θ, so a boost is
just D ↦ B·D, and cosh θ = (D² + 1)/(2D). All the checks are rational-function identities in D, B and the proper rungs.

![One worldline, two frames](figures/1-one-worldline-two-frames.png)

*Figure 1. A worldline whose proper acceleration wobbles. A: the path in both frames. B: proper acceleration against
proper time, the same curve in both. C and D: acceleration and jerk against each frame's own time, which differ.*

### Step 2: the first rungs, in each frame's own time

Rung 1 is Einstein's u′ = (u + v)/(1 + uv), and through d(u) = 2u/(1 − u) it is the operation at k = 1 (R1a, R1b). Rung 2:
lab acceleration a = α/cosh³θ, so a′ = w³·a exactly, with no shift (R4), where

  w = dt/dt′ = 1/(γ_v (1 + uv)) = B(D² + 1)/(B²D² + 1)   (`time_stretch`, denominators cleared).

So far the hunch holds: add, then multiply.

### Step 3: jerk, where the hunch was going to need power (miss)

The hunch says rung 3 should combine by something like power. What comes out is

  jerk′ = w⁴ · (jerk + 3a²(u − u′)/(1 − u²))   (R5c, exact)

which is multiply-and-shift, the y = m·x + b shape the whole repo is built on. It is not power, and not even on one
dial: for the operation's own maps the shift and slope are tied (m = 1 + k·b for a fixed k), and here (m − 1)/b changes with
the state (R6). In the language of [4.4.22](../4_4__time-study/4_4_22__written-dial/), which reads a whole map's
dial as k = (m − 1)/b, the jerk map carries a dial, but one that moves with the body's speed and acceleration. So rung 3
uses the whole affine group, of which the operation at a fixed dial is one line.

### Step 4: up the jet

Snap and crackle are the same story (R3, R5d): rung n has slope w^(n+1), and its shift is built only from lower rungs.
So the boost acts on the whole jet as one triangular map: powers of one stretch down the diagonal, lower rungs feeding
upward below it.

![Slopes are powers of one stretch](figures/2-slopes-are-powers-of-one-stretch.png)

*Figure 2. Each rung's slope against boost speed, for a body at rest in the lab (w = 1/γ). They are w², w³, w⁴, ...:
one multiplier raised one power higher per rung. Powers do appear, but as a count of rungs, not as how boosts combine.*

![The jet is triangular](figures/4-jet-is-triangular.png)

*Figure 4. How much each boosted rung depends on each lab rung, at one sample point. Nothing above the diagonal; the
diagonal is w², ..., w⁶; everything below is the shifts.*

### Step 5: two boosts make one (R7)

Boosting by B₁ then B₂ is boosting by B₁B₂. The stretch obeys w(D, B₁)·w(B₁D, B₂) = w(D, B₁B₂) (`stretch_cocycle`), and
the jerk maps compose exactly as y = m·x + b maps compose: slopes multiply, shifts go m₂b₁ + b₂ (R7b).

### Step 6: why it could never have climbed (the bound)

Step 5 is the key: rung effects combine the way boosts do, and boosts form a group, which is associative. Any rule for
combining labels that a group carries onto every label is associative (`assoc_of_surj_hom`). The ladder is associative
exactly at rungs 1 and 2 (`lad_assoc_iff`), so no derivative rung can combine by power, tetration or anything higher
(`no_high_rung`; R9 is the plain witness (2²)³ = 64 ≠ 256 = 2^(2³)). The same holds in the Galilean world, where
c → ∞ leaves "add, then nothing" (R8).

## What this means

The operation sits exactly where boosts can live. It is the bridge between adding and multiplying (the dial k), and those
are the only associative rungs. So a jet can never climb past the operation: the relativity of every derivative is the operation's
own y = m·x + b shape, at most. The picture of "add, then multiply" is right for velocity and acceleration in lab
time, and the reason it stops there is the same reason the ladder loses associativity at rung 3. This bounds the operation:
it says what the operation can't be asked to do for higher derivatives, and why.

## What's open

- 3 + 1 dimensions, where turning (Thomas rotation) enters and proper jerk is no longer just d²θ/dτ². The bound in
  Step 6 still holds there (boosts and rotations still form a group); the slopes w^(n+1) have not been checked.
- Whether the triangular jet map is one of the repo's layered jets (0.1.7) in disguise. Not looked at.

## Assumptions

- 1 + 1 dimensions, c = 1 (restored only in R8), smooth worldlines, |u| < 1.
- Physics premise, not proved here: a boost shifts rapidity by a constant and leaves proper time alone.
- The slope pattern w^(n+1) and the shifts are checked symbolically to rung 5 (R3, R5), not proved in Lean.
- The bound assumes the label for each rung's effect reaches every value (surjective); without that, only
  associativity on the labels actually reached follows.

## Known vs new

| Claim | Status |
|---|---|
| Rapidity adds; velocity addition is the operation at k = 1 | known (Einstein 1905; rapidity: Varićak 1910, Robb 1911); law reading is C10 |
| Proper acceleration and the proper-time jet are boost invariant | known (Rindler 2006) |
| a′ = a/(γ³(1 + uv)³) | known (Rindler 2006 and any relativity text) |
| Each lab rung n transforms as y ↦ w^(n+1)y + (lower rungs); the jet map is triangular | known in substance (prolongation of a group action to jets, Olver 1986); not found stated this way; checked here to rung 5 |
| No derivative rung can combine by power or higher, because the ladder is associative only at rungs 1 and 2 | reframing: the argument is elementary; tying it to the ladder is ours |

## Sources

- A. Einstein, "Zur Elektrodynamik bewegter Körper", Annalen der Physik 17 (1905).
- W. Rindler, *Relativity: Special, General, and Cosmological*, 2nd ed., Oxford (2006): acceleration transformation,
  proper acceleration, hyperbolic motion.
- P. J. Olver, *Applications of Lie Groups to Differential Equations*, Springer (1986): prolongation of group actions to
  jet spaces.
- R. L. Goodstein, "Transfinite ordinals in recursive number theory", J. Symbolic Logic 12 (1947): the hyperoperation
  sequence, via [0.2.1](../../0__trunk/0_2_1__hyperoperation-ladder/).

## Files

- [`rungs.py`](rungs.py): the exact model (lab rungs as rational functions of D and the proper rungs).
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): R1 to R9.
- [`figures.py`](figures.py) → [`figures/`](figures/): the four pictures.
- Lean: [`Lean_4_1_4__DerivativeRungs.lean`](../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_4__DerivativeRungs.lean)
  (`assoc_of_surj_hom`, `no_high_rung`, `time_stretch`, `stretch_cocycle`).
