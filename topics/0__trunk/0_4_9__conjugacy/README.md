# Conjugacy: changing the view until a curved map is the operation (Nov 30, 2026)

**Tree [0.4.9-O](../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.4 The landscape of fused laws · follows [0.4.8, perspective maps](../0_4_8__perspective-maps/README.md) · also at [1.5.5.1](../../1__dials/1_5_5__fractals-through-the-operation/1_5_5_1__mandelbrot/README.md) (Mandelbrot), [6.2.8](../../6__big-problems/6_2_8__viscous-pins/README.md) (vortex ovals), [1.6.4](../../1__dials/1_6_4__chaos-composition/README.md) (chaos) · names: [collisions](../../../docs/NAMING-COLLISIONS.md)

Brennan, Nov 30, on a call, after hearing that the ladder of view changes stops at perspective (0.4.8): "Wow. I uh,
definitely want to study this bridge between curved maps and affine maps." Then: "I want to do a full study of all the
conjugacy that we could think of. And how it might relate to a graphics engine ... I guess really more like what how
could it relate to view changes?" Earlier on the same call: "it feels like we should join the two, but I don't really
know how", and, on conjugacy as finding the right view: "It is. Yeah, that's absolutely yes."

## Result first

**Conjugacy is exactly "find the right view": a map f is the operation's move g seen through a view h, f = h⁻¹ ∘ g ∘ h.
Near any fixed point, a curved map is the operation seen through a curved view, and the kind of fixed point picks which part
of the operation:**

| at the fixed point | the map becomes | the operation's part | the view |
|---|---|---|---|
| not fixed (a flow moving along) | plain addition | dial k = 0 | the operation's log, for the operation's own flow |
| slope m with \|m\| ≠ 0, 1 | scaling by m about the point | the operation's element, wall at the point | Koenigs |
| slope 1 (parabolic) | plain addition | k = 0 | Fatou coordinates |
| slope on the unit circle, irrational | a turn | the operation at imaginary dial | Siegel, only if the angle is far enough from fractions |
| slope 0 (superattracting) | squaring u ↦ u² | the operation's own x ∘ x | Böttcher |

So the bridge Brennan asked for exists, and it is the classical theory of linearisation. The view itself is not a law
element (for a curved map it is curved), but it is built from them: Koenigs' view is the limit of "do f n times, then
undo n law scalings", φ = lim m⁻ⁿ·fⁿ.

**Where every view stops is a bound on the operation, and the stops line up:** the straight view of a flow stops where the
flow stops (the wall); Koenigs' view reaches exactly to the critical point, where the map folds (measured: radius
0.09046 against |φ(critical point)| = 0.09046); Böttcher's view of z² + c covers the outside of the Mandelbrot and Julia
sets and stops at their edge; a smooth view is blocked by resonances (4 = 2²), and a turn needs a number-theory
condition (Siegel, Brjuno). For the vortex ovals, a field of ovals that changes ring by ring does have a view that makes
every oval round (Ahlfors and Bers), one-to-one, but curved: no affine view does it (best affine miss 0.15).

**In graphics-engine terms:** the operation's views are the model and view matrices, re-expressing a motion in another frame
(P·M·P⁻¹); perspective views are the projection matrix; linearising views are a local frame per object that works out to
a fold; quasiconformal views are free-form deformation. One bound carries over directly: blending two bone turns as
matrices (linear blend skinning) is not a turn, while blending their generators is (G1), the same rule 6.2.8 found for
merging vortex charts.

**Does it open a lead?** A narrow one. The table above is known mathematics (Koenigs 1884, Böttcher 1904, Fatou 1919,
Siegel 1942), but laid against the operation it says something about scope: the operation is not only the view changes that close
up (0.4.8); it is also the *local normal form* of every map near a fixed point. That suggests a definite next test,
already open on 1.5.5.1: the Mandelbrot step is "the operation's squaring, then a shift at another dial", and Böttcher's view
says the squaring part is exact near infinity; the open question is whether the dial difference k − k′ has a meaning in
Böttcher's coordinate (the external angle). Nothing here bears on a famous problem.

![The map of conjugacies](figures/5-map-of-conjugacies.png)

*Figure 5 (first, as a map). Each kind of view, what it turns a map into, where it stops, and its graphics-engine
analogue.*

## Curved shapes and curved maps are different things

Brennan, on the call: "I'm also not understanding this difference between curved and affine now because I feel like
we've got a lot of curved things." The answer is in Figure 1. Repeat one law element, a turn and a shrink about a point,
and a single point traces a spiral: a curved *path*. But every step is affine, and a straight grid stays straight after
any number of steps. A curved *map* is different: one step of z ↦ z² − 0.2 bends the grid itself. Spirals, circles,
helices and hyperbolas in the repo are curved paths of affine steps (orbits of the operation). Mandelbrot's squaring and the
vortex shapes past one oval are curved maps. Conjugacy is the bridge: a curved map, seen through the right (curved)
view, becomes an affine step, at least near a fixed point.

![Curved path from an affine step, curved map](figures/1-spiral-vs-bend.png)

*Figure 1. Left: one law element repeated (faint to dark: 0, 3 and 7 steps). The grid stays straight; one point's
orbit is a spiral. Right: z² − 0.2 applied once bends every grid line.*

## How we got here

1. Started from the cheapest views, the operation's own and perspective's, and asked what a view change keeps (V1, V2).
2. Flows first, because they are the simplest curved motion: away from a stop, every flow straightens to plain addition
   (S1 to S3).
3. Then maps at a fixed point, one case per kind of slope (K1 to K3, B1 to B3).
4. Then where smooth views fail (N1) and the ovals (N2, N3).
5. Last, the graphics-engine analogues, keeping only the one that gave a checkable bound (G1).

## Step 1. Views by the operation and by perspective: what a view keeps

Seen from a shifted or rescaled frame, a law element is still a law element with the same slope m = 1 + k·a; its wall
moves with the frame, so its dial k changes (V1). This is README's remark that one dial's maps and another's are
conjugate subgroups. For perspective maps the kept number is tr²/det = m + 1/m + 2, where m is the ratio of the two
fixed-point slopes (V2). Either way, **the slope m is all a view change keeps.** In engine terms: re-expressing a child's
motion in its parent's frame (P·M·P⁻¹) moves where it pivots, never how much it turns and scales.

## Step 2. Away from the wall: every flow is plain addition

Any flow moving through a point can be viewed so that it moves at constant speed: du/dt = 1, which is the operation at k = 0.
For the operation's own flow dx/dt = 1 + kx the view is u = log(1 + kx)/k, the operation's log (S1); for the turning flow
dx/dt = 1 + x² it is arctan (S2). The view breaks exactly at the wall x = −1/k, where the flow stops and u runs to
−∞ (S3). This is the flow-box theorem (straightening), and its engine analogue is reparametrising a curve by arc length.

## Step 3. At the wall: the operation's scaling (Koenigs)

At a fixed point where the map has slope m (0 < |m| < 1 or |m| > 1), Koenigs (1884) showed there is a view φ in which
the map is exactly z ↦ m·z: the operation's element with its wall at the fixed point. For z² − 0.2, φ = lim fⁿ/mⁿ satisfies
φ(f(z)) = m·φ(z) to 3.5e-18 (K1).

How far does the straight view reach? Its inverse ψ is a power series, and its radius of convergence is set by the
critical point, where z² folds the plane: radius 0.09046, |φ(0)| = 0.09046 (K2, ratio test on 400 terms). Past that
circle the view is no longer one-to-one: it covers the whole basin, but folded, and the basin's edge is the Julia set,
where no view of this kind exists.

![Koenigs' view and where it stops](figures/2-koenigs-view.png)

*Figure 2. Left: the basin of the attracting fixed point of z² − 0.2, shaded by |φ|. The red level is a figure 8
pinched at the critical point; its left lobe is the largest disc the straight view covers. Right: ψ carries straight
circles onto the basin; at the last circle it pinches at the critical point.*

At slope exactly 1 the view is Fatou's, and the map becomes plain addition. For a perspective map the view is itself a
perspective map: z/(1 + z) seen through w = 1/z is w ↦ w + 1 (K3). At a slope on the unit circle the map wants to be a
turn, and whether a view exists depends on how well the turning angle can be approximated by fractions (Siegel 1942;
Brjuno 1971; Yoccoz proved the condition sharp for quadratics in 1988). Not checked here, cited.

## Step 4. At a superattracting point: the operation's own squaring (Böttcher)

When the slope at the fixed point is 0, the map is not like a scaling; it is like squaring, and Böttcher (1904) gave
the view: z² + c near infinity is u ↦ u², the operation's self-composition x ∘ x in lift units. Two exact cases: z² − 2
seen through z = w + 1/w is w ↦ w² (B1), and the logistic map 4x(1 − x) seen through x = sin²θ is doubling (B2).

Douady and Hubbard (1982) used Böttcher's view of each z² + c at its own critical value to build Φ(c), a one-to-one view
of the outside of the Mandelbrot set onto the outside of a disc: winding number 1, Φ(c)/c → 1, log|Φ| = the escape
rate (B3). So outside the set, every z² + c is the operation's squaring in a curved view. The view stops at the set's edge:
the fine boundary that 1.5.5.1 kept as a bound is exactly where Böttcher's view gives out.

![Böttcher's view outside the Mandelbrot set](figures/3-bottcher-view.png)

*Figure 3. Blue: circles of Böttcher's straight view (equipotentials). Grey bands: its rays (binary decomposition).
Both crowd onto the set's edge, where the view stops.*

## Step 5. Where no smooth view exists, and the ovals' view

**Resonance (N1).** The map (2x, 4y + x²) has slopes 2 and 4 = 2². No polynomial change of view removes its x² term,
because the coefficient that would do it is multiplied by 4 − 2² = 0. Change the 4 to a 3 and the term goes away. This
is the Poincaré–Dulac obstruction: without resonance there is a smooth view to the linear part (Sternberg 1957); with
it, only a continuous one (Hartman 1960, Grobman 1959). In engine terms, a smooth warp versus one with creases.

**One oval (N2).** A constant stretch μ = n/m̄ is straightened by an affine view, f = z + μz̄: the oval map of 0.4.8
undone.

**A field of ovals (N3).** 6.2.8 found that a merging vortex is round in its core and oval in its skirt. Such a field of
ovals does have a view that makes every oval round: the Beltrami equation f_z̄ = μ·f_z has a one-to-one solution for
any |μ| < 1 (the measurable Riemann mapping theorem, Morrey 1938, Ahlfors and Bers 1960). We solved it on a grid with
the Beurling transform: residual 1e-16, Jacobian at least 0.54 (one-to-one), but the best affine view misses it by 0.15.
So the ovals' straightening view exists and is curved, and it is a new view for each field: it does not compose
finitely, and the flow does not keep it (6.2.8: a merged vortex winds its ovals into arms).

![The view that makes every oval round](figures/4-oval-straightening.png)

*Figure 4. Left: a vortex's ovals ring by ring (round core, oval skirt). Right: the grid under the view that makes them
all round: one-to-one, but curved.*

The same tool, quasiconformal straightening, is how Douady and Hubbard (1985) proved that the small copies of the
Mandelbrot set are copies: a polynomial-like map is straightened to a z² + c. The vortex ovals and the Mandelbrot copies
meet here, in one theorem.

## Step 6. The graphics-engine reading

| kind of view | engine analogue | the operation's part |
|---|---|---|
| the operation (affine) | model and view matrices; a scene graph's P·M·P⁻¹ | the operation itself |
| perspective | the projection matrix; divide by w; normals by the inverse transpose | the operation with walls anywhere (0.4.8) |
| straightening a flow | constant-speed parametrisation | k = 0 |
| linearising (Koenigs, Fatou, Böttcher) | a local frame per object, valid up to a fold | scaling, addition, squaring |
| smooth vs topological | a smooth warp vs one with creases | the linear part, or only its shape |
| quasiconformal | free-form deformation, texture warps | none finite |

One engine fact is a checkable bound (G1): linear blend skinning averages two bone turns as matrices, and the average of
a turn by 0 and a turn by 2.6 radians shrinks to determinant 0.072 (the "candy-wrapper" collapse), while averaging the
generators (the turning angles) gives a turn. That is 6.2.8's rule again: inside affine, generators add; the maps
themselves do not average.

## Open

- **Böttcher's angle and the dial difference.** On 1.5.5.1 the fractal is made by k − k′. Does k − k′ have a meaning
  in Böttcher's external angle? Not tried.
- **A view for the merger.** N3 gives one straightening view per instant. Is there a slowly changing family of views
  along a merger whose change is itself simple (say, one law element per step)? That would be a compact chart past one
  oval. Not tried; 6.2.8's numbers suggest it would need the shift mode.
- **Renormalisation.** Feigenbaum's period doubling is a conjugacy of f∘f to f by a law scaling (by −2.5029...). Its
  place in this table, as "a view that is a law element, applied to a map's square", is not checked here.

## Assumptions

- Complex dynamics of one variable; maps analytic near the fixed point; the quadratic family z² + c for K1, K2, B3.
- V1, S1 to S3, K3, B1, B2, N1 and N2 are exact (sympy). V2 is numerical on 30 random matrices. K1 and K2 are numerical
  (60 iterations; 400 series terms with a square-root singularity correction, tolerance 1%). B3 uses the product
  formula for Φ on circles |c| = 3 and 5 (400 points each), not near the set. N3 solves the Beltrami equation on a
  periodic 128 × 128 grid with a compactly supported μ (peak 0.35); the edge of the box is not part of the claim.
- N1 checks the second-order obstruction only. Siegel's condition, Hartman–Grobman and the measurable Riemann mapping
  theorem are cited, not proved.

## Known vs new

| claim | status |
|---|---|
| a law element in a moved frame keeps its slope; the dial is not kept | known (conjugate subgroups of the affine group) |
| tr²/det classifies perspective maps up to perspective views | known (Möbius classification) |
| flow-box theorem; the operation's flow is straightened by the operation's log | known; the log reading is the repo's own (0.3) |
| Koenigs linearisation; its inverse reaches to the critical point | known (Koenigs 1884; Milnor 2006, §8) |
| Fatou coordinates at slope 1 | known (Fatou 1919–20) |
| Siegel discs, Brjuno condition, sharp for quadratics | known (Siegel 1942; Brjuno 1971; Yoccoz 1988) |
| Böttcher coordinates; Douady–Hubbard Φ on the outside of the Mandelbrot set | known (Böttcher 1904; Douady and Hubbard 1982) |
| resonance blocks a smooth view; Sternberg, Hartman–Grobman | known (Poincaré 1879; Dulac 1912; Sternberg 1957; Hartman 1960; Grobman 1959) |
| measurable Riemann mapping theorem; straightening of polynomial-like maps | known (Morrey 1938; Ahlfors and Bers 1960; Douady and Hubbard 1985) |
| linear blend skinning collapses; blending generators does not | known (graphics folklore; Kavan et al. 2008) |
| the table "kind of fixed point → which part of the operation" | new reading of known theorems |
| a vortex's ring-by-ring ovals have a curved, one-to-one straightening view (N3) | known theorem applied to 6.2.8's oval field; the application is ours |
| curved paths from affine steps vs curved maps, as the answer to "we've got a lot of curved things" | exposition |

## Sources

- G. Koenigs, "Recherches sur les intégrales de certaines équations fonctionnelles", Ann. Sci. ENS 1 (1884) suppl. 3–41.
- L. E. Böttcher, "The principal laws of convergence of iterates and their application to analysis" (Russian), Izv.
  Kazan. Fiz.-Mat. Obshch. 14 (1904) 155–234.
- P. Fatou, "Sur les équations fonctionnelles", Bull. SMF 47 (1919), 48 (1920).
- C. L. Siegel, "Iteration of analytic functions", Ann. of Math. 43 (1942) 607–612. A. D. Brjuno, Trans. Moscow Math.
  Soc. 25 (1971). J.-C. Yoccoz, C. R. Acad. Sci. Paris 306 (1988).
- A. Douady and J. H. Hubbard, C. R. Acad. Sci. Paris 294 (1982) 123–126; "On the dynamics of polynomial-like
  mappings", Ann. Sci. ENS 18 (1985) 287–343.
- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Princeton (2006).
- S. Sternberg, "Local contractions and a theorem of Poincaré", Amer. J. Math. 79 (1957) 809–824. P. Hartman, Proc.
  AMS 11 (1960) 610–620. D. M. Grobman, Dokl. Akad. Nauk SSSR 128 (1959).
- C. B. Morrey, Trans. AMS 43 (1938). L. Ahlfors and L. Bers, "Riemann's mapping theorem for variable metrics", Ann. of
  Math. 72 (1960) 385–404.
- L. Kavan, S. Collins, J. Žára and C. O'Sullivan, "Geometric skinning with approximate dual quaternion blending", ACM
  Trans. Graph. 27 (2008).

## Files

- `checks.py`: checks V1, V2, S1 to S3, K1 to K3, B1 to B3, N1 to N3, G1 (under 1 s in all); saved run in
  `checks_output.txt`. It also writes `beltrami_view.npz` (the N3 solution, 0.24 MB) for the figures.
- `figures.py`: writes `figures/1-spiral-vs-bend.png` to `figures/5-map-of-conjugacies.png`.
