# Perspective maps and the operation: the top of the ladder of view changes (Nov 30, 2026)

**Tree [0.4.8-O](../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.4 The landscape of fused laws · follows [0.4.1, the plane of laws](../0_4_1__landscape/README.md), [0.4.4, levels](../0_4_4__operation-at-levels/README.md) and the [Lie map, 0.4.6](../0_4_6__lie-map/README.md) · also at [1.5.5.1](../../1__dials/1_5_5__fractals-through-the-operation/1_5_5_1__mandelbrot/README.md) (Mandelbrot), [6.2.8](../../6__big-problems/6_2_8__viscous-pins/README.md) (vortex ovals), [4.1.1](../../4__gravity/4_1_1__relativity/) (relativity) · next: [0.4.9, conjugacy](../0_4_9__conjugacy/README.md) · names: [collisions](../../../docs/NAMING-COLLISIONS.md)

Brennan, Nov 30, on a call: "This is getting really hard for me to know where to draw the line on the law." Told that
perspective maps close up as neatly as the operation's: "Yeah. I feel like it absolutely would." Then, asked to test it:
"Yes, and I'm kind of still curious about squaring and vortex maps." The line on the table was a candidate, not a
decision: *the operation is whatever family of view changes closes up exactly.* This page tests that line.

## Result first

**Perspective maps hold the operation exactly, and they are the top of the ladder.** A perspective map with one centre and
one axis is y = (1 + k·a)·x + a in disguise: such maps compose by the operation, with the dial k measuring how the centre
sits against the axis, and the wall is a perspective drawing (everything projected from the centre onto the axis). The
law's own maps are the case where the centre sits at infinity. What perspective adds is one more dial, which moves the
second wall in from infinity, and that dial is the d of the plane of laws (0.4.1): the plane law is the operation seen
through a perspective chart.

Above perspective there is nothing finite. On a line, the only families of view changes that close up in finitely many
numbers are translations (1 number), the operation (2) and perspective (3): that is Lie's theorem. In the plane the top is
perspective with 8 numbers. Past that every family that closes is infinite.

Placed on that ladder:

- **The vortex ovals are inside it.** y = m·x + n·x̄ + b is the real-affine family (6 numbers), between the operation (4) and
  perspective (8). A dial of ovals composes by the plane law. But the shapes past one oval (an oval per ring, the shift,
  filaments) are not: perspective adds nothing to them, because the only perspective maps that keep area are affine.
- **Squaring is off the ladder.** u ↦ u² is the operation's own x ∘ x, but it is 2-to-1 (it forgets which side of the wall a
  point was on), so it is not a change of view, and u ↦ u² + c does not close (degree 2, 4, 8, ...).

So the candidate line works, and it is sharp: *the view changes that can be undone and close up in finitely many
numbers are, at most, perspective maps.* Squaring and the vortex shapes past one oval are steps beyond it, and need
another kind of bridge; [0.4.9](../0_4_9__conjugacy/README.md) studies that bridge (a curved map made affine by
changing the view).

**Does it open a lead?** One, small and worth following: over one complex number the top of the ladder (perspective
maps of the complex line) is exactly the Lorentz group of 3 + 1 spacetime, and the operation's own maps are the Lorentz
transformations that keep one light ray. With the quarter turn i forced ([3.1.8](../../3__quantum/3_1__why-i/3_1_8__rotations-force-i/README.md)),
that is a route to signature (1, 3) that [0.4.4](../0_4_4__operation-at-levels/README.md) did not have. The isomorphism is
textbook; whether the route counts as a derivation is the open part.

![The ladder of view changes that close up](figures/1-the-ladder.png)

*Figure 1. The ladder. Each box closes up under composition; each arrow adds a dial. Red: nothing finite above.
Purple: off the ladder, because the step can't be undone (squaring) or needs infinitely many numbers (vortex shapes).*

## How we got here

1. We wrote the operation's element as a 2 × 2 matrix acting on the line through homogeneous coordinates, and noticed it is
   the identity plus a rank-one piece, I + a·v·wᵀ. That is the textbook form of a perspective map with a centre v and an
   axis w (P1, P2).
2. So we asked what happens when the centre and axis are anywhere, in any dimension: same law, k = w·v (P1), the wall
   is a projection (P3).
3. The plane of laws already had a second dial d. We tested whether d is new or just the operation seen differently: it is the
   law through a perspective chart (P7, P8).
4. Then the ladder: which families close up at all (L1 to L4).
5. Then the two things Brennan asked about, squaring and the ovals (Q1 to Q8).
6. Along the way, three places perspective maps live in the world: a camera (P9), the sky (P10) and a graphics card
   (P11).

## Step 1. A perspective map with a centre and an axis is the operation

In homogeneous coordinates the operation's element is

    [[1 + k·a, a], [0, 1]]  =  I + a·v·wᵀ,  v = (1, 0),  w = (k, 1).

v is the point the map pushes along (its centre, here infinity) and w is the hyperplane it fixes point by point (its
axis, here the single point x = −1/k, the wall). Projective geometers call such a map a central collineation: a homology
when the centre is off the axis, an elation when it is on it. Two of them with the same centre and axis compose as

    (I + a·v·wᵀ)(I + b·v·wᵀ) = I + (a + b + k·ab)·v·wᵀ,   k = w·v.

That is the operation, word for word, on the line, the plane and space (P1). So:

- **the dial k = w·v** says how the centre sits against the axis. k = 0 is the centre on the axis: an elation, which
  composes by plain addition (a shear or a translation);
- **the lift 1 + k·a is the cross-ratio** of a point, its image, the axis and the centre (P6), the classical invariant
  of a homology. Any perspective change of view keeps it;
- **the wall a = −1/k is a central projection** (P3): every point is sent along the line from the centre until it hits
  the axis. That is literally a perspective drawing, the painter's projection onto the picture plane;
- **a = −2/k, lift −1, is the harmonic homology** (P4), the projective reflection, which undoes itself;
- **a change of view H** moves the centre like a point (H·v) and the axis like a normal vector (H⁻ᵀ·w), and keeps k
  (P5). A graphics engine does the same with vertices and normals.

![Perspective maps with one centre and one axis](figures/2-centre-and-axis.png)

*Figure 2. A grid under four members of one dial (centre red, axis orange). Lift 0.6 pulls it toward the axis; lift −1
throws it across; at the wall (lift 0) every point slides along its line from the centre onto the axis.*

So the operation's affine maps are the perspective maps whose centre is at infinity (on the line) or whose axis is the line
at infinity (in the plane, where they are the scalings about a point and the translations). Perspective maps let the
axis come in.

## Step 2. The extra dial d is a change of view, not a new law

The plane of laws ([0.4.1](../0_4_1__landscape/README.md)) holds every law (a + b + k·ab)/(1 − d·ab), and
[7.1.3](../../7__pure-math/7_1_3__groups-lie/README.md) already noted that each is a one-parameter family of Möbius
(perspective) maps. What we checked is what d does. Let p and q be the roots of x² − k·x + d (so k = p + q, d = pq).
Then the plane law is the operation at dial k′ = p − q = √(k² − 4d), seen through the perspective chart u = a/(1 + q·a)
(P7):

    u(F(a, b)) = u(a) ∘_{k′} u(b).

The sign of k² − 4d sorts every perspective dial into three kinds (P8), the same three as README's three readings:

| k² − 4d | kind | walls | example |
|---|---|---|---|
| > 0 | the operation, k′ real | two real fixed points | a + b + k·ab |
| = 0 | plain addition | one double fixed point | translations, elations |
| < 0 | turning, k′ imaginary | none on the real line | tan addition (a + b)/(1 − ab) |

So perspective adds nothing new up to a change of view: d moves the second wall in from infinity, and a perspective
chart moves it back. On the complex line even the third row is the operation (at imaginary k′); on the real line it is the
circle group, which is not the operation's real line. That difference is the only one.

## Step 3. Three places perspective maps live

**A camera walking at a slanted wall (P9).** The image of a flat wall seen from two camera positions differs by the
plane-induced homography I − c·nᵀ/d (Hartley and Zisserman). Walk along one direction t and measure each step as a
fraction of the distance still left: the homographies are I + a·t·nᵀ, they compose by the operation with k = n·t, and the
lift is the ratio of distances to the wall. The wall a = −1/k is the camera touching the plane, where the picture
collapses to a line.

![A camera stepping toward a slanted wall](figures/3-camera-steps.png)

*Figure 3. A tiled floor seen as the camera closes the distance by lift 1, 0.75, 0.5, 0.25. Each step is one law
element; two steps compose by the operation.*

**The sky (P10).** A Lorentz transformation moves the directions of light rays, and in stereographic coordinates ζ that
motion is a perspective map ζ ↦ (aζ + b)/(cζ + d) with ad − bc = 1 (Penrose 1959). The operation's maps ζ ↦ mζ + b are exactly
the Lorentz transformations that keep one light ray fixed (here the one at ζ = ∞), a 4-parameter family that particle
physicists call SIM(2) (Cohen and Glashow 2006). A boost along that ray is ζ ↦ e^η ζ, and its lift e^η is the Doppler
factor (P10). The b part is a null rotation, plain addition (k = 0). Perspective maps give all 6 parameters: the whole
Lorentz group.

![The sky under the operation's maps](figures/4-the-sky.png)

*Figure 4. Lines of the sky (blue latitudes, green longitudes) at rest, under a boost toward the star, and under a null
rotation. The star, the ray the operation keeps, does not move.*

**A graphics card (P11).** A perspective camera sends lines to lines but does not keep ratios along them, so a texture
coordinate interpolated straight across the screen comes out wrong (here by 0.30 of the texture). Interpolating u/w and
1/w and dividing is exact: perspective is affine in homogeneous coordinates (Heckbert and Moreton 1991). That is P7 again,
in hardware.

## Step 4. The ladder: nothing finite above perspective

On the line, view changes are generated by vector fields f(x)·d/dx, and two fields bracket to f·g′ − g·f′. The fields 1,
x and x² (translation, the operation's scaling, perspective) close up (L1). Any field of degree 3 or more forces the next one
up, [x², x³] = x⁴, [x³, x⁴] = x⁶, ... (L2), so a family containing one is infinite. The full statement, that every
finite family of view changes of the line is locally translations, the operation or perspective, is Lie's theorem (Lie 1880;
see Olver 1995).

In the plane the same thing happens at 8: the perspective fields (6 affine plus 2 quadratic) close up (L3), and PGL(3)
is the largest finite family of view changes of the plane. In n dimensions it is PGL(n + 1), with n(n + 2) numbers.

**A bound, for fluids (L4).** A perspective map changes areas by det H/(c·x + e)³. That is constant only when c = 0,
so the perspective maps that keep area are exactly the affine ones that do. For an incompressible flow, perspective adds
nothing to affine.

## Step 5. Where squaring and the vortex ovals sit

**Squaring.** The operation's self-composition is squaring in lift units, 1 + k(x ∘ x) = (1 + kx)² (Q1). But x and its
mirror through the wall, −2/k − x, square to the same thing (Q2): squaring forgets which side of the wall a point was
on. It can't be undone, so it is not a change of view at all, and the Mandelbrot step u ↦ u² + c does not close: its
degree doubles every step (Q3). It is a labelled step beyond the ladder, as
[1.5.5.1](../../1__dials/1_5_5__fractals-through-the-operation/1_5_5_1__mandelbrot/README.md) proposed ("a step may mix
dials").

The ladder still tells us something about it. A change of view by the operation turns every quadratic az² + bz + e into
u² + c, with c = ae + b/2 − b²/4 (Q4): that is why the Mandelbrot picture needs exactly one complex number. Allowing
perspective views instead leaves two complex numbers, Milnor's space of quadratic rational maps (Milnor 1993), and the
Mandelbrot family is its slice where a critical point sits fixed at infinity, the k = 0 wall (Q5).

**The vortex ovals.** The oval maps y = m·x + n·x̄ + b close up (Q6): they are all the real-affine maps of the plane, 6
numbers, and the operation's maps are the slice n = 0. A dial of them, I + a·X, composes by the plane law with k = tr X and
d = det X (Q7), so by the operation through a perspective chart. The three kinds of Step 2 come back as shapes (Q8): a pure
stretch composes by velocity addition (a squeeze is a boost in light-cone coordinates), a turn by tan addition, a shear
by plain addition.

![Squaring and the ovals](figures/5-squaring-and-ovals.png)

*Figure 5. Left: squaring folds the line at the wall. Middle: the three kinds of oval dial. Right: the squaring step's
degree doubles, the ladder's stays 1.*

What 6.2.8 found past one oval (an oval per ring, the shift mode, filaments) is not on the ladder: those shapes need the
area-keeping maps of the plane, which are infinite (Arnold), and L4 shows perspective does not help.

## The candidate line, tested

"The operation is whatever family of view changes closes up exactly" survives, and the test makes it sharp. The families that
close up in finitely many numbers and can be undone form a short ladder that tops out at perspective. Every member holds
the operation (centre plus axis gives the operation; the extra dials are changes of view). Squaring is out because it can't be
undone, and the vortex shapes past one oval are out because nothing finite holds them. Where Brennan draws the line is
his call: at affine (the operation's letters m and b), at real affine (adding n for ovals), or at perspective (adding the
walls anywhere). All three are consistent and deterministic; perspective is the last one that is also finite.

## Open

- **Signature from the top of the ladder.** Over one complex number, the top is PSL(2, C), the Lorentz group of 3 + 1
  spacetime. Does "i is forced (3.1.8) and the operation closes up to its largest finite family" count as a derivation of
  (1, 3), or does it hide the choice in "one complex number"? The levels page (0.4.4) found the operation alone picks no
  signature.
- **Two centres.** Perspective maps with different centres or axes generate everything; is there a "dial plane" for
  them like README's rectilinear reading, where two maps commute exactly when they share a centre and an axis?
- **The camera's lift in vision.** Steps as fractions of the remaining distance compose by the operation; is the
  time-to-contact quantity of vision science the operation's log of this lift? Not checked.

## Assumptions

- Real or complex numbers; centres and axes in general position where a cross-ratio or a division is used; k ≠ 0 where
  the wall −1/k is used.
- P1 to P5, P7, L1 to L4, Q1 to Q5, Q7 and Q8 are exact (sympy). P6, P8 to P11 and Q6 are numerical checks on random
  samples (20 to 30 draws, tolerance 1e-7 or better).
- L2 checks only the easy half of Lie's theorem (degree ≥ 3 forces higher degrees); the classification itself is cited,
  not proved here. L3 checks closure of the 8 plane fields, not that 8 is the maximum (cited).
- The camera is a pinhole with the identity calibration; the plane is flat.

## Known vs new

| claim | status |
|---|---|
| homologies (elations) with a fixed centre and axis form a group like multiplication (addition) | known (Veblen and Young 1910; Coxeter, *Projective Geometry*) |
| the operation's element is I + a·v·wᵀ with centre at infinity and axis at the wall; k = w·v; wall = central projection; lift = cross-ratio | new reading of known facts (the algebra is one line) |
| rational composition laws are the multiplicative or additive law up to a change of parameter (three real forms) | known in substance (one-dimensional algebraic groups; Coleman and McGuinness 1991 for the plane) |
| the chart u = a/(1 + q·a) with k′ = √(k² − 4d) | worked here; likely in print in some form |
| finite families of view changes of the line: translations, affine, projective | known (Lie 1880; Olver 1995) |
| PGL(n + 1) is the largest finite family on n dimensions | known (Lie; Kobayashi 1972) |
| area-keeping perspective maps are affine | known (elementary) |
| plane-induced homography I − c·nᵀ/d | known (Hartley and Zisserman 2004); the operation reading of steps toward the wall is ours |
| PSL(2, C) acts on the sky as the Lorentz group; affine part = SIM(2), the stabiliser of a light ray | known (Penrose 1959; Penrose and Rindler 1984; Cohen and Glashow 2006) |
| perspective-correct interpolation | known (Heckbert and Moreton 1991) |
| squaring is 2-to-1 across the wall; u² + c does not close | known facts; the wall reading is ours |
| quadratics up to affine change: u² + c; up to perspective: Milnor's two-parameter space | known (Milnor 1993) |
| oval dials compose by the plane law (tr X, det X); squeeze = boost | known (2 × 2 algebra; textbook) |
| "the operation = view changes that close up, at most perspective" as a line for the operation | new proposal, Brennan's to accept |

## Sources

- O. Veblen and J. W. Young, *Projective Geometry*, vol. 1, Ginn (1910). H. S. M. Coxeter, *Projective Geometry*, 2nd
  ed., Springer (1987).
- S. Lie, "Theorie der Transformationsgruppen I", Math. Ann. 16 (1880). P. J. Olver, *Equivalence, Invariants, and
  Symmetry*, Cambridge (1995). S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer (1972).
- M. J. Coleman and D. McGuinness, on rational formal group laws (1991), as cited on [0.4.1](../0_4_1__landscape/README.md).
- R. Hartley and A. Zisserman, *Multiple View Geometry in Computer Vision*, 2nd ed., Cambridge (2004), ch. 13.
- R. Penrose, "The apparent shape of a relativistically moving sphere", Proc. Camb. Phil. Soc. 55 (1959) 137–139.
  R. Penrose and W. Rindler, *Spinors and Space-Time*, vol. 1, Cambridge (1984).
- A. G. Cohen and S. L. Glashow, "Very special relativity", Phys. Rev. Lett. 97 (2006) 021601.
- P. S. Heckbert and H. P. Moreton, "Interpolation for polygon texture mapping and shading", in *State of the Art in
  Computer Graphics*, Springer (1991).
- J. Milnor, "Geometry and dynamics of quadratic rational maps", Experiment. Math. 2 (1993) 37–83.
- V. I. Arnold, "Sur la géométrie différentielle des groupes de Lie de dimension infinie...", Ann. Inst. Fourier 16
  (1966) 319–361.

## Files

- `checks.py`: checks P1 to P11, L1 to L4, Q1 to Q8 (about 2 s, every check well under 1 s); saved run in
  `checks_output.txt`.
- `figures.py`: writes `figures/1-the-ladder.png` to `figures/5-squaring-and-ovals.png`.
