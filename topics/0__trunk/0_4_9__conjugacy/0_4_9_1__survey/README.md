# The conjugacy survey: every kind of view change, and the space of dials (Nov 30, 2026)

**Tree [0.4.9.1-O](../../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.9 Conjugacy · round 2 of [0.4.9](../README.md) · follows [0.4.8, perspective maps](../../0_4_8__perspective-maps/README.md) · also at [2.2.11](../../../2__shapes/2_2_11__shape-space/README.md) (the shape space), [1.5.5.1](../../../1__dials/1_5_5__fractals-through-the-operation/1_5_5_1__mandelbrot/README.md) (Mandelbrot) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

Goal (Nov 30, 2026): a full study of every kind of conjugacy we could think of, and how each relates to view changes,
as in a graphics engine. Round 1 (0.4.9)
covered the views that turn a curved map into the axioms near a fixed point. This round lists every kind of conjugacy we
could think of, says what each one keeps, whether the view is itself a law element, and which view change in a
graphics engine it is.

Checks: `checks.py` → `checks_output.txt` (**19 of 19 pass**, numpy and sympy, 0.2 s). Pictures: `figures.py` →
`figures/1`–`4`. Notation: a ∘ₖ b = a + b + k·ab; the element a is the map y = mx + b with m = 1 + k·a, b = a.

## Result first

**Every kind of conjugacy is a kind of view change, and they line up from strict to loose. The operation's own views are the
strict end; past perspective the views are curved; at the loose end they stop being views of space at all** (figure 4):

![the survey](figures/4-the-survey.png)

Three things this round adds to round 1:

1. **The operation cannot change its own view.** On one dial the operation is abelian, so conjugating one element by another
   changes nothing (A1). Every view change comes from outside the dial: an affine view moves the wall and rescales k
   (scale s gives k·s, shift t gives k/(1 + kt)), so every nonzero dial is one law seen from different places (A2).
2. **The dials have a space, k one way and d the other** (figure 1). A 2×2 dial I + aX is set by the trace k and the
   determinant d of its generator X, and composes by the plane law (a + b + kab)/(1 − dab) (P1). The operation itself is the
   line d = 0 (P2). (k, d) is everything a change of view cannot alter (P4), and the parabola k² = 4d splits the
   kinds: below it two laws side by side (a stretch), on it plain addition (a shear), above it turning (P3). The same
   plane sorts the perspective maps of a line, by tr²/det (P5). This is Poincaré's trace–determinant diagram, read
   through the operation.
3. **Dimension runs a third way, and it adds no new kind** (figure 2). Past 2×2, one generator no longer closes on a
   line (D1). What closes is the algebra of all powers of X, and it splits into pieces of the three kinds: a copy of
   the operation for each real eigenvalue, a copy of turning for each complex pair, a shear block for each repeated root
   (D2). Counting them: 1, 3, 4, 9, 12, 23 kinds in dimensions 1 to 6 (D3).

The shape space (2.2.11) has the dimension running in one direction, k in another and d in the other. That was about
shapes. The dials of the operation turn out to have a space of the same shape: k one
way, d the other, dimension a third.

## How we got here

Round 1 sorted fixed points (Koenigs, Fatou, Siegel, Böttcher) and ended on a table of graphics analogues. The
plan for round 2 named the kinds still missing: inner automorphisms, flows, topological vs smooth vs
analytic, and whether each view is a law element. We went through them loosest-first in our heads and strictest-first
on the page. Two surprises: inner views turned out empty (the operation is abelian), and the classification of 2×2
generators drew the same plane as the classification of perspective maps.

## Step 1. Inner views and outside views (A1, A2)

A view change is f ↦ h⁻¹ ∘ f ∘ h. If h is on the same dial as f, nothing moves: b ∘ a ∘ b⁻¹ = a, because a ∘ₖ b =
b ∘ₖ a. In a graphics engine this is turning about one axis: two turns about the same axis commute, so neither
changes how the other looks.

Views from outside the dial do move things. Seen from a frame scaled by s, the element a on dial k becomes the element
a/s on dial k·s; seen from a frame shifted by t, it becomes a(1 + kt) on dial k/(1 + kt). The slope m never changes,
the wall and the dial do. This is the scene graph's frame change P M P⁻¹, and it says every nonzero dial is one law
in another frame. Only k = 0 (plain addition) is a different law, reached as a limit.

## Step 2. The slope view (E1, E2)

m = 1 + k·a turns the operation into multiplication, m(a ∘ b) = m(a)·m(b), and so the operation's squaring a ∘ a into u ↦ u².
Taking log m turns it into plain addition. This view is curved (it is not y = mx + b), but it is the operation's own: it is
how exposure works in a renderer, where gains multiply and stops add. The operation's halfway point between a and b, the c
with c ∘ c = a ∘ b, is the geometric mean of the gains, which is blending in log space (G1).

## Step 3. A view that folds (F1–F3)

A semiconjugacy is a view h with h ∘ f = g ∘ h that cannot be undone. The classic one: h(z) = z + 1/z carries z ↦ z²
onto x ↦ x² − 2, the tip of the Mandelbrot set (F1). It is 2-to-1, since z and 1/z land on the same x (F2). On the
unit circle z² doubles the angle; folded down, x² − 2 is chaotic on [−2, 2] at rate log 2, the same rate (F3).

![a view that folds](figures/3-a-view-that-folds.png)

In a graphics engine this is texture wrapping (UV mod 1): many points of the plane show the same texel, and the
pattern on the plane is carried onto the tile, but the tile cannot tell you where on the plane you were.

## Step 4. The (k, d) plane (P1–P5)

![the k-d plane](figures/1-the-k-d-plane.png)

Any 2×2 generator X obeys X² = kX − dI (Cayley–Hamilton), so the dial I + aX is closed: two steps give
(1 − dab)·I + (a + b + kab)·X, and dividing by the first factor is the plane law (P1). When X has rank one, d = 0 and
this is exactly the operation a ∘ₖ b (P2). So the operation is the horizontal axis of the plane.

What a view change keeps is (k, d): trace and determinant don't change under P X P⁻¹, and two non-scalar generators
with the same (k, d) are one generator seen from two frames (P4; the frame is built from (k, d) alone, through the
basis w, Xw). Rescaling the dial sends (k, d) to (sk, s²d), which keeps the sign of k² − 4d, so the kind is the sign
(P3):

- **k² > 4d:** two real eigenvalues, two copies of the operation side by side; the step is a hyperbolic turn with a stretch
  (familiar as a squeeze); it composes like velocities.
- **k² = 4d:** one repeated eigenvalue; plain addition; a parabolic turn (familiar as a shear).
- **k² < 4d:** a complex pair; an elliptic turn (tan addition, familiar as a rotation) with a stretch.

A graphics engine asks this question of every 2D transform: which kind of turn is it (elliptic, parabolic or
hyperbolic; familiar as a rotation, a shear or a squeeze), and what stretch rides with it? The answer ignores the frame (G2).

The perspective maps of a line, 2×2 matrices up to scale, are sorted by the same plane: tr²/det > 4 gives two fixed
points, where the map is the operation's scaling with multiplier m and m + 1/m + 2 = tr²/det; = 4 gives one (addition);
< 4 gives none (a turn) (P5). So one plane sorts both the dials of 0.4.8's plane law and its perspective maps.

## Step 5. The dimension direction (D1–D3)

![the dimension direction](figures/2-the-dimension-direction.png)

For a 3×3 generator, X² is no longer a combination of I and X, so I + aX is not closed (D1). What closes is the span
of I, X, …, X^(n−1), an algebra of dimension n (Cayley–Hamilton again). In the eigenbasis, I + aX is the list of
numbers 1 + aλ, one per eigenvalue, which is the slope view of the operation at dial λ (D2). So in n dimensions a
one-generator dial is a product of copies of the three kinds: the operation for each real eigenvalue, turning for each
complex pair, and a shear block (plain addition inside) for each repeated root. Up to a change of view there are 1, 3,
4, 9, 12, 23 of them in dimensions 1 to 6, and 1, 2, 2, 3, 3, 4 with no repeated roots (D3).

So dimension, the third direction, brings more coordinates (the coefficients of X's characteristic polynomial, of
which (k, d) are the first two) but no new kind of composition.

## Step 6. Time change is not a conjugacy (T1, T2)

Changing a flow's speed point by point keeps every orbit and changes the clock: a turning flow slowed on one side
still runs on circles, but its period goes from 4.833 to 5.581 (T1). A view of space alone can't do that, since a
conjugacy keeps periods. So time change (flow equivalence) is looser than every view above. The operation's own flow
x(t) = (e^(kt) − 1)/k is the exception that shows the difference: here a view of space, log(1 + kx)/k, straightens it
to x = t and keeps the clock (T2). In a graphics engine, time change is retiming an animation with an easing curve:
same path, different timing.

## The survey, row by row

| kind of view | what it keeps | is the view a law element? | graphics-engine view change |
|---|---|---|---|
| inner (one dial) | everything | yes, and it is trivial (A1) | turning about one axis commutes |
| affine | slope m, the kind | yes: the wall moves, k rescales (A2) | model/view matrix, P M P⁻¹ |
| perspective | cross-ratio, tr²/det | yes: law elements with the wall anywhere (0.4.8) | projection matrix, divide by w |
| similarity of generators | (k, d); in n dims the eigenvalue blocks | it sorts the dials (P, D) | which kind of turn (elliptic, parabolic, hyperbolic)? |
| slope (log) | the operation, as addition | no, curved, but the operation's own log (E) | exposure in stops, log-space blending |
| analytic (Koenigs, Böttcher, Fatou, Siegel) | the multiplier, near one point | no, curved; a limit of law steps (0.4.9) | a local frame per object, stops at a fold |
| smooth (Sternberg) | the multiplier if no resonance | no (0.4.9 N1) | a smooth warp |
| topological (Hartman–Grobman) | only how many directions go in and out | no | a rubber-sheet warp |
| quasiconformal (Beltrami) | a field of ovals | no; one view per field (0.4.9 N3) | free-form deformation, texture warp |
| time change | orbits, not the clock (T) | not a view of space | retiming, easing curves |
| semiconjugacy | what survives the fold (F) | not invertible | texture wrap, UV mod 1 |
| statistical (measure) | rates such as log 2 (F3) | not a pointwise view | noise matched by its statistics |

The line from round 0.4.8 holds here too: the finite views (inner, affine, perspective) are law elements; every view
past them is curved or not a view of space.

## Open

- **The third direction for real dials.** The shape space (2.2.11) has n as a direction. Here n adds coordinates
  but no kind. Is there a reading in which the dimension of the dial and the dimension of the shape are one axis?
- **The plane law in n dimensions.** The closed algebra in n dimensions has n parameters per step. Which of those
  composition laws have a geometric reading (a camera, a boost, a vortex) the way the 2×2 ones do?
- **The statistical end.** Ornstein's theorem says entropy is a full invariant for Bernoulli systems. Which of the
  law's maps (1.6.4, chaos) are Bernoulli, and what is their entropy in terms of k?

## Assumptions

- Real 2×2 and n×n matrices; "kind" means up to conjugation by an invertible real matrix and rescaling of the dial.
- A1, A2, E1, T2 are exact (sympy). E2 and P1–P5, D1, D2, G1, G2 are numerical on random matrices (50 to 200 each,
  fixed seed). F1, F2 use 200 random points; F3 is a 4000-step orbit average (tolerance 0.03). T1 integrates on 20,001
  points. D3 is a count from a formula (partitions of the real and complex root multiplicities), not a classification
  run by the computer.
- D2 is checked for generators with distinct eigenvalues; the repeated-root (shear block) case is the standard Jordan
  argument, cited.
- Hartman–Grobman, Sternberg, the Beltrami theorem and Ornstein's theorem are cited, not checked here.

## Known vs new

| claim | status |
|---|---|
| inner automorphisms of an abelian group are trivial; affine frames rescale the dial | known (elementary) |
| m = 1 + k·a makes the operation multiplication; log m makes it addition | known; the repo's own reading since 0.3 |
| z + 1/z semiconjugates z² to z² − 2; chaos rate log 2 | known (Chebyshev polynomials; Milnor 2006) |
| Cayley–Hamilton; (tr, det) classifies 2×2 non-scalar matrices up to similarity; trace–determinant diagram | known (Poincaré; any ODE text) |
| the operation is the d = 0 axis of that diagram | elementary; the reading is ours |
| tr²/det classifies Möbius maps; m + 1/m + 2 = tr²/det | known (Möbius classification) |
| R[X] ≅ product of R[ε]/εʲ and C[ε]/εʲ blocks (Chinese remainder theorem) | known |
| counts 1, 3, 4, 9, 12, 23 for n = 1..6 | computed here from the known structure; we have not looked for it in print |
| time change keeps orbits, not periods | known (flow equivalence) |
| the survey table: each kind as a view change, whether the view is a law element, its graphics analogue | new reading of known theorems |
| the dials' (k, d, n) space as a sibling of the shape space (2.2.11) | observation; open |

## Sources

- H. Poincaré, "Mémoire sur les courbes définies par une équation différentielle", J. Math. Pures Appl. (1881) (the
  trace–determinant picture). M. W. Hirsch, S. Smale and R. L. Devaney, *Differential Equations, Dynamical Systems,
  and an Introduction to Chaos*, 3rd ed., Academic Press (2013), ch. 4.
- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Princeton (2006) (Chebyshev, Möbius classes).
- A. F. Beardon, *The Geometry of Discrete Groups*, Springer (1983), ch. 4 (tr²/det).
- M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley (1969) (Artinian rings as
  products of local rings).
- D. Ornstein, "Bernoulli shifts with the same entropy are isomorphic", Adv. Math. 4 (1970) 337–352.
- Round 1's sources (Koenigs, Böttcher, Fatou, Siegel, Sternberg, Hartman, Grobman, Ahlfors–Bers) are on [0.4.9](../README.md).

## Files

- `checks.py`, `checks_output.txt`: 19 checks (A inner and outside views, E slope view, F fold, P the (k, d) plane,
  D dimension, T time change, G graphics).
- `figures.py`, `figures/1-the-k-d-plane.png`, `2-the-dimension-direction.png`, `3-a-view-that-folds.png`,
  `4-the-survey.png`.
