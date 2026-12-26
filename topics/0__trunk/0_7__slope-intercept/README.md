# The operation in the letters of y = mx + b, and its polar view

**Tree [0.7-S](../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.7 The operation as y = mx + b (notation)

> **Names:** some words or symbols on this page (wall, lift, slope, m, b) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

*Nov 30, 2026.* Part of Root Composition Theory (repo: root-composition). Status: solid; every statement is known
mathematics or a reading of it, checked symbolically and proved in Lean at the number level. This page sets the repo's
letters: an element's line is y = m·x + b, with slope m and intercept b.

Decision (Nov 30, 2026): adopt the variables of y = mx + b all through the repo. If the operation ties into that form at the
most fundamental level, the familiar letters make it easy to see how it turns into everything else. A second question
came with it, on coordinate systems: at the root there is either an angle away from an origin or a set of fixed
orthogonal planes, so the polar equivalent should be shown too.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **36 of 36 pass** (about a second; sympy, numpy).
Lean: [`Lean_0_7__SlopeIntercept.lean`](../../../lean-library/FusedAlgebra/Foundations/Lean_0_7__SlopeIntercept.lean), 25 theorems, core Lean, no `sorry`. Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/). The end-to-end gallery has a matching test, entry 9, temperature scales
([known-math gallery](../0_5__known-math-gallery/README.md)).

## The result first

**Every element of the operation is a high-school line y = m·x + b, with slope m = 1 + k·a (the lift) and intercept b = a. Stacking two
lines gives slope m₁m₂ and intercept m₁b₂ + b₁, and for the operation's lines that intercept is exactly a ∘ₖ b.** (The intercept b is how far the line is shifted: where it crosses x = 0.) So the letters fit,
and they fit with a picture:

- **One dial is one line of lines.** Plot every line y = m·x + b as a point (b, m). The operation's elements at dial k all sit on one
  line through the identity (0, 1), and that line is itself m = k·b + 1. The dial k is its slope.
- **The wall is where that line crosses m = 0,** at b = −1/k: the one line with slope 0, which squashes everything onto a single
  point. It is also the centre every one of the operation's lines keeps: all their graphs cross at (−1/k, −1/k).
- **Order matters exactly when the dials differ.** Stacking two lines in the two orders changes the intercept by b₁·b₂·(k₁ − k₂).
  One dial's law always commutes; the full y = m·x + b family does not.
- **The polar view:** write the slope m as a radius and an angle. Stacking multiplies the radii and adds the angles, and the
  wall is the polar origin, the one point with no angle. With a second dial s = ε² there are three root kinds of angle: circular
  (s < 0, polar), a plain slope (s = 0, rectilinear) and hyperbolic (s > 0, rapidity).

All of this is known mathematics: the affine group of the line (the "ax + b group"), its one-parameter subgroups, and the three
kinds of plane numbers. What is new here is the bookkeeping: one set of letters for the whole repo, the dial read as the slope of
a line in the (b, m) plane, and an honest list of where the letters fit and where they strain.

![fig1](figures/1-mx-plus-b.png)

*Figure 1. A: two lines, double and add 1, stacked in both orders; the results differ. B: the operation's elements at k = 1, all
through (−1, −1); the flat one, slope 0, is the wall. C: every line as a point (b, m); each dial is a line through the identity
(the star), crossing m = 0 at its wall. D: the slope as a radius and an angle; stacking multiplies radii and adds angles.*

## Where we started

The repo already said, on its names page, that the operation is "composition of the affine maps T_a(x) = (1 + ka)x + a". That
sentence was right but easy to miss, and every page wrote the lift 1 + k·a, the order gap and the matrix law in its own letters.
The point of the change is that y = m·x + b is the one form of this everybody meets in school, and that if the operation ties
into it at the bottom, the same letters should run all the way up.

## Step 1: stack two lines

Do y = m₂x + b₂ first and then y = m₁x + b₁: y = m₁(m₂x + b₂) + b₁ = (m₁m₂)x + (m₁b₂ + b₁) (A1). Stacking is associative (A2),
y = 1·x + 0 does nothing (A3), and a line with m ≠ 0 has a way back, y = x/m − b/m (A4). That makes the lines a group. The
order matters: doubling then adding 1 is y = 2x + 1, adding 1 then doubling is y = 2x + 2 (A5). The slopes always agree; the
difference sits in the intercept, (m₁ − 1)·b₂ − (m₂ − 1)·b₁ (A6).

## Step 2: find the operation inside

Give each element a its line: slope m = 1 + k·a, intercept b = a. Then stacking a's line on b's line gives slope (1 + ka)(1 + kb)
and intercept (1 + ka)·b + a = a + b + k·ab, which is the line of a ∘ₖ b (B1, B2). So:

| The operation | In m and b |
|---|---|
| element a | the line y = (1 + k·a)·x + a: intercept b = a, slope m = 1 + k·a |
| the lift 1 + k·a | the slope m |
| a ∘ₖ b | the intercept of the stacked line, m₁b₂ + b₁ |
| the weighted lift 1 + k(a ∘ₖ b) = (1 + ka)(1 + kb) | slopes multiply |
| identity 0 | y = 1·x + 0 |
| way back −a/(1 + k·a) | the way back y = x/m − b/m (B7) |
| the wall −1/k | the line with slope 0, and the point all the operation's lines keep (B5, B6) |
| dial k | (m − 1)/b, the same for every line of one law (B3) |
| k = 0 | the shifts y = x + b (slope 1); the operation is plain adding (B8) |
| large k, with k·a held | the scalings y = m·x about 0; the operation is multiplying (B9) |

An element is its own intercept. When the operation and its lines appear together, write the second element's line with a subscript,
(m_b, b_b) = (1 + k·b, b), so that b the element and b the intercept are not mixed up.

**A miss on the way.** The first picture drawn for this page put the line in the (m, b) plane, slope on the horizontal axis.
The dial line was then b = (m − 1)/k, with slope 1/k, and the wall sat on the vertical axis. Turning the axes round, intercept
across and slope up, gives m = k·b + 1, a line whose own slope is k and whose own intercept is 1. That is the version kept.

## Step 3: the dial as a line in the (b, m) plane

Every line y = m·x + b is a point (b, m), with m ≠ 0. The operation's lines all satisfy m = k·b + 1 (B3), so one law is one straight
line through the identity (0, 1) in that plane (C3), and every such line through the identity is one law. Turning the dial
turns the line about the identity: flat at k = 0 (the shifts), steeper as k grows, upright as k → ∞ (pure scalings about 0),
and leaning the other way for k < 0. The line crosses m = 0 at b = −1/k (B4): the wall is the dial line's b-intercept. This is
the classical fact that the one-parameter subgroups of the affine group of the line are the shifts and the scalings about one
fixed point, drawn as lines.

## Step 4: when does order matter?

Two of the operation's lines with dials k₁ and k₂ give an order gap of a·b·(k₁ − k₂) (C1). So two lines that move anything commute
exactly when they have the same dial, (m₁ − 1)/b₁ = (m₂ − 1)/b₂ (C2), which is the same as keeping the same point fixed. The
gallery's new entry 9 shows it with real units: °F = 9/5 °C + 32 is the operation's element 32 at k = 1/40, its wall is −40, the one
temperature where the two scales agree, and Kelvin then Fahrenheit differs from Fahrenheit then Kelvin by exactly
32 × 273.15 × (1/40 − 0).

## Step 5: the polar view

The coordinate question asked for the other root picture: an angle away from an origin. Write the slope m as a radius
and an angle, m = r·e^(iθ) when a is complex, or a radius and a sign (θ = 0 or π) on the real line. Stacking multiplies the
radii (E1) and adds the angles (E2). Taking logs turns the operation into plain adding, L(a) = ln(1 + k·a)/k, which goes to a as
k → 0 (E3, E4); on the real line that works on the identity's side of the wall, where the log is real. The wall is the polar
origin, r = 0, the one point with no angle and no log (E5). On the real line, a slope past the wall has angle π, and two such
slopes stack back to angle 2π = 0, on the identity's side (E6).

**A miss on the way.** The first test of the log view used plain symbols and sympy refused to split the log, because it
cannot assume 1 + k·a > 0. That is the honest answer: the log view only covers one side of the wall. The kept test states
the side.

## Step 6: three root kinds of angle

Going from one number to two needs a rule for ε², and that rule is a second dial, s = ε² (round 3 of the levels page,
[0.4.4](../0_4_4__operation-at-levels/README.md)). A lift U + V·ε then has a size U² − s·V², which multiplies (F1), and a slope v = V/U, which stacks by
(v₁ + v₂)/(1 + s·v₁v₂) (F2). The sign of s picks the kind of angle:

| s | numbers | size = 1 is | what adds | picture |
|---|---|---|---|---|
| s < 0 | complex | a circle | the angle θ, v = tan θ (F3) | polar |
| s = 0 | dual | two lines U = ±1 | the slope v itself (F4) | rectilinear, a shear |
| s > 0 | split-complex | a hyperbola | the rapidity φ, v = tanh φ (F5) | hyperbolic, relativity |

This is the classical list of the three kinds of plane numbers and their three kinds of angle (Clifford 1873 for the dual
numbers; Yaglom's *Complex Numbers in Geometry*, 1968, for all three). It does not say there are only three coordinate systems.
There are many; these are the three root families this one dial gives.

The same three-way split was already on the polar coordinates page, [2.3.1](../../2__shapes/2_3_1__polar-coordinates/README.md),
for the plane law (a + b + k·ab)/(1 − d·ab): the sign of k² − 4d picks an angle, a plain slope or a radius for each axis,
and at d = 0 the radius is exactly the slope m = 1 + k·a. This page reaches it from the other end, through s, and the two
meet there.

![fig2](figures/2-three-angles.png)

*Figure 2. Lifts U + Vε with ε² = s, the size-1 set of each, and five equal steps of 0.3. Each step multiplies the size by 1
and adds the same amount of angle: circular for s = −1, a plain slope for s = 0, hyperbolic for s = +1. The wall (lifts with
size 0) is a point, a line and a light cone.*

## Where the letters fit and where they strain

| Where | Fit? | What happens |
|---|---|---|
| Numbers, one dial k | fits | m = 1 + k·a, b = a; the operation is the slice of the full y = m·x + b group through the identity on one line |
| The dial k | fits | k = (m − 1)/b, the slope of the dial line; k keeps its name |
| b, the intercept, and b, the operation's second element | strains | same letter; an element is its own intercept, so use subscripts (m_b, b_b) when both appear |
| m, the slope, and m elsewhere | strains | m is also mass on physics pages and an index in sums like Σ k^(m−1) e_m; those pages keep their m, and a slope there is written m with a word ("the slope m") |
| "Order matters" | strains | true for the full y = m·x + b family, never inside one dial's law, which always commutes; order enters only across dials, or with matrix values |
| The second dial d (plane law) | fits with a third letter | (a + b + k·ab)/(1 − d·ab) is x ↦ (m·x + b)/(c·x + 1) with c = −d·a: a bottom row, projective not affine (D1, D2) |
| Matrices | fits | X ↦ (I + kA)X + A: m and b are matrices, and the order gap is k[A, B] (D3, D4); every map fixes −I/k (D5), and the wall becomes a surface |
| Quaternions | fits | same letters; order matters (D6) |
| Tensors | fits once a product is chosen | joining two systems multiplies the slopes, (I + kA) ⊗ (I + kB) ([0.4.4](../0_4_4__operation-at-levels/README.md)); the joint intercept is A ⊗ I + I ⊗ B + k·A ⊗ B, not b ⊗ b |
| The polar view | fits with limits | needs m ≠ 0; the wall is the origin; on the real line the angle is only 0 or π |
| Higher rungs (rung 3 and up), fractional rungs, the ℓp shape dials, the q-deformation | does not apply | these are not affine maps of the line; their pages keep their own letters |

The Lean library keeps its names for the operation (`circ`, `circK`), because the new letters are about maps, not about
the operation. Its facts use the map's word, slope (`slope_of_circK_equal_product_of_slopes`; [the naming
rule](../../../docs/NAMING-RULE.md)). The new module adds the
map view beside them and Base's header points to it.

## What's open

- Whether the (b, m) picture helps with the matrix dial K of the levels page, [0.4.4](../0_4_4__operation-at-levels/README.md), where one dial grows into many.
- The plane law's polar form is on [2.3.1](../../2__shapes/2_3_1__polar-coordinates/README.md) (the sign of k² − 4d); what is
  open is drawing it in the (b, m) picture, where its maps x ↦ (m·x + b)/(c·x + 1) need a third letter c.

## Assumptions

- Values are numbers (or matrices, quaternions) in a commutative ring for the operation; the general y = m·x + b group needs m ≠ 0
  to have a way back.
- The wall statements need k ≠ 0 (at k = 0 the wall has gone to infinity).
- The log view needs 1 + k·a > 0; the polar view needs m ≠ 0.
- The matrix and quaternion checks (D3 to D6) are numerical, on random values; the rest are symbolic. The Lean module proves
  the number-level statements for any commutative semiring, ring or field, as each says, and the size and slope rules of the
  second dial.

## Known vs new

| Claim | Status | Source |
|---|---|---|
| Lines y = m·x + b stack to (m₁m₂, m₁b₂ + b₁) and form a group, the "ax + b group" | already known | standard |
| The operation is composition of T_a(x) = (1 + ka)x + a | already known | Jacobson 1945 (adjoint group); this repo's names page |
| One-parameter subgroups of the affine line are shifts and scalings about a fixed point | already known | standard |
| The three kinds of plane numbers and angles | already known | Clifford 1873; Yaglom 1968 |
| The plane law as one-parameter Möbius maps | already known | Coleman and McGuinness 1991 (rational formal group laws) |
| The dial k as the slope of the line m = k·b + 1, with the wall as its b-intercept | new here (a reading) | B3, B4 |
| The order gap of two dials written as b₁b₂(k₁ − k₂) | new here (a phrasing of a known commutator) | C1 |
| °F = 9/5 °C + 32 read as the operation at k = 1/40 with wall −40 | new here (a reading) | gallery entry 9 |
