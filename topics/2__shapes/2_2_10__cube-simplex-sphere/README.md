# Cube, simplex and sphere on one dial: what each step gives up

**Tree [2.2.10-O](../../../docs/TREE.md)** · open · 2 Shapes › 2.2 Shape knobs and shape dials

> **Names:** some words or symbols on this page (wall) also mean something else elsewhere.
> [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) lists them.

*Nov 30 2026.* Asked for by Brennan on a call: "did we have smooth ways to dial between hyperspheres and hypercubes
because i don't remember if we did". Background he gave on the same call: you know what you're giving up when you go from
hypercube to simplex, and from simplex to hypersphere. Checks: `checks.py` → `checks_output.txt` (**12/12 pass**, numpy
only, about 0.5 s). Pictures: `figures.py` → `figures/fig1`–`fig3`. Notation: the operation is a ∘ₖ b = a + b + k·ab; as a map
in x it is y = mx + b with m = 1 + k·a, b = a, and its wall is at −1/k.

## The answer first

1. **Yes, we already had one.** The roundness dial p ([2.3.1 §7](../2_3_1__polar-coordinates/)) is the ℓᵖ ball
   |x₁|ᵖ + … + |xₙ|ᵖ ≤ 1: cross-polytope at p = 1, hypersphere at p = 2, hypercube at p → ∞, smooth in between.
   [2.2.4](../2_2_4__shape-dials/) aims the same p at any polytope's faces, the simplex included (face-power), and every
   shape it was tried on is exactly round at p = 2. So the sphere is the hub: cube → sphere → simplex is two runs of one dial.
2. **New this round: the operation's own k is a dial from the cube to the simplex.** In the corner [0, 1]ⁿ, the region
   x₁ ∘ₖ x₂ ∘ₖ … ∘ₖ xₙ ≤ 1 is the whole cube at k = −1 (the union rule a + b − ab never passes 1), the simplex
   x₁ + … + xₙ ≤ 1 at k = 0, and sags toward the cross of the axes as k → ∞ (fig 1 left, fig 2). The region itself was
   in [2.2.9 §5.2](../2_2_9__shape-set-operations/) as the cut behind E(k); reading it as a cube-to-simplex dial, with
   the ledger and the bounds below, is this page.
3. **What cube → simplex gives up: independent axes.** At k = −1 the axes are independent events (the OR rule); at
   k = 0 they are mutually exclusive (plain addition); in between, k is the overlap dial of 2.2.9 (P(A∩B) = −k·P(A)P(B)).
   In shape terms the cube's 2ⁿ − n − 1 far corners go, and its n far faces merge into one face (S3, S4; fig 3).
   Symmetry drops from 2ⁿn! to (n+1)! for the full shapes (S11).
4. **What simplex → sphere gives up: the flat face.** In the corner, the step is the square root on each axis, the
   Born map from shares to amplitudes (S10). The corners and faces stay the same (n + 1 of each); only the last face
   bends (fig 2 right). For the full shapes the flat faces and corners go and every rotation comes in.
5. **The operation's dial misses the sphere, and that is a bound, not a gap to patch.** The two dials agree only at the
   simplex (S6). The closest the operation gets to the circle in 2D is 1.7% (k ≈ −0.845, S7). In more dimensions it gets
   worse: the k that puts the region's diagonal on the sphere slides to −1 (the cube), and the miss grows to 22% at
   n = 10 and 41% at n = 100 (S12, fig 3). p = 2 is exact in every dimension.
6. **Why: the dimension step.** Adding an axis to the operation's region is one more law step, affine in each input
   (y = mx + b, S8). Adding an axis to the sphere is √(a² + b²), which is curved in a. A step with identity 0
   that is affine in each input is the operation (write it as c + αx + βy + γxy; x ∘ 0 = x and 0 ∘ y = y force
   c = 0, α = β = 1), so **no dial whose step is affine in the shape's own coordinates reaches the sphere**.
   The sphere needs a second dial (the ruler's power), as the Mandelbrot set needed two (1.5.5.1).

So the full path is two dials: cube —(law k from −1 to 0)→ simplex —(power p from 1 to 2, or the square root)→ sphere.

## How we got there

**Step 1, search.** The repo had the ℓᵖ dial (2.3.1 §7, with the reading that p → ∞ is the cooling limit where a sum
becomes a max), face-power at any polytope (2.2.4), three round-to-triangle routes on the simplex page (2.1.2 §7), and
the ∘ₖ cut of the cube (2.2.9 §5.2). Nothing put the three shapes in one ledger or asked whether the dial composes by
the operation.

**Step 2, one frame for all of them.** Each corner shape is one sum and one ruler per axis:
u(x₁) + … + u(xₙ) ≤ 1. Ruler x gives the simplex, ruler xᵖ the ℓᵖ ball, and ruler uₖ(x) = ln(1 + kx)/ln(1 + k) (the
law's flat coordinate, normalised so u(1) = 1) gives the operation's region (S1). This is the known frame of Orlicz balls.
The cube is the end where the ruler collapses to a step: it only notices whether you reached the wall.

**Step 3, a try that missed.** We hoped some k would land on the sphere, since the operation's curves bulge like p > 1 for
−1 < k < 0 (S5). In 2D the green curve of fig 1 touches the circle on the diagonal (k = 2 − 2√2) and stays within
1.7% everywhere at the best k. It looked close enough to be the sphere. The slope test (S6) says no: the operation's ruler
has a finite nonzero slope at 0, while x² has slope 0. And the higher-dimension run (S12) shows the near miss was a 2D
accident.

**Step 4, does the dial compose by the operation?** Moving along either dial is a one-parameter group: the operation's map from
setting k to k′ is x ↦ ((1 + kx)^λ − 1)/k′ with λ = ln(1 + k′)/ln(1 + k), and λ's multiply (S9); the ℓᵖ dial's
moves x ↦ x^(p/p′) multiply the same way. Every such group is the operation in disguise, so composing settings doesn't single
the operation out. What does is the dimension step (S8): the operation's region grows one axis at a time by the operation itself, the
sphere's by a curved rule.

![The two dials in the corner](figures/fig1-two-dials-in-the-corner.png)

*Figure 1. Left: the operation's own dial, x ∘ₖ y ≤ 1, from the cube (k = −1, red) through the simplex (k = 0) to the cross
(k → ∞, blue). The dashed red circle is not on it; the green curve meets it only on the diagonal. Right: the roundness
dial already in the repo, which does pass through the circle at p = 2.*

![Cube to simplex to sphere](figures/fig2-cube-simplex-sphere-path.png)

*Figure 2. The path in 3D, in the corner. The far corner of the cube rounds off as k rises from −1 and the three far
faces merge into one curved face; at k = 0 that face is flat (the simplex); the square root on each axis bends it into
the sphere's corner with the same four corners.*

![Ledger and bound](figures/fig3-ledger-and-bound.png)

*Figure 3. Left: corners and symmetries given up from cube to simplex, by dimension; the sphere has no corners and
every rotation. Right: the bound. Fit the operation's region to the sphere's diagonal and the 2D slice drifts off the circle
as the dimension grows.*

## The ledger

| step | dial | gives up | keeps | composes by |
|---|---|---|---|---|
| cube → simplex | law k, −1 → 0 | independent axes; 2ⁿ − n − 1 corners; n faces merge into one; symmetry 2ⁿn! → (n+1)! | the n unit points eᵢ (1 ∘ₖ 0 = 1) | the operation (dimension step is y = mx + b) |
| simplex → sphere | power p, 1 → 2 (or √ per axis) | the flat face (linear tie becomes quadratic); preferred axes | corners and faces in the corner region | the p-sum (a^p + b^p)^(1/p), not affine |
| cube → sphere direct | power p, ∞ → 2 | corners, faces, independent axes all at once | | the p-sum |

## Assumptions

- Everything is in the positive corner [0, 1]ⁿ, where the operation reads as probabilities; the full symmetric shapes are
  used only for the symmetry counts (S11). The operation's region for k > 0 is not convex (S5) and is shown only for shape.
- k ranges over (−1, ∞); k = −1 is reached as a limit of the region (S2, S3).
- "Affine step forces the operation" means a step of the form c + αx + βy + γxy with identity 0; S8 checks only that the
  sphere's step is curved. A step that is affine in each input after a change of ruler is a different question.
- The two ends of the dial are proved in Lean over the rationals (Dec 1, 2026, claim C21, `lean-library/FusedAlgebra/Topics/Lean_2_2_10__CubeSimplex.lean`): at k = −1 every point of the cube folds to a number in [0, 1] (`CubeSimplex.fold_cube`), and at k = 0 the fold is the plain sum, so the region is the simplex (`CubeSimplex.fold_simplex`). Everything in between (volumes, the sphere, the shapes for k > 0) is checked numerically only (Monte Carlo volumes, bisection, finite differences).

## Known vs new

- **Known:** ℓᵖ balls (Lamé curves, superellipses); Orlicz balls as one sum with a ruler per axis; the square-root map
  from the simplex to the sphere (Fisher–Rao, Wootters); the OR rule for independent events; symmetry orders of the
  cube (hyperoctahedral group) and simplex (S_{n+1}).
- **In the repo already:** the ℓᵖ dial (2.3.1), face-power (2.2.4), the ∘ₖ cut of the cube and the overlap dial (2.2.9).
- **New here (small):** reading the operation's own k as the cube-to-simplex dial; the give-up ledger; the bound that the operation's
  dial meets the ℓᵖ dial only at the simplex and that the sphere-fitting k runs to the cube as n grows (S6, S7, S12);
  the dimension-step argument for why no affine-step dial reaches the sphere.

## Open

- A two-knob ruler uₖ,ₚ(x) = ln(1 + k xᵖ)/ln(1 + k) holds all three shapes (cube at k = −1, simplex at (0, 1), sphere at
  (0, 2)). Whether its dimension step can be written as two law steps, like the Mandelbrot set's two dials, is not tried.
- The face-power version of the operation's dial: aim k at a polytope's faces as 2.2.4 aims p.

## Files

- `checks.py` → `checks_output.txt`: S1–S12.
- `figures.py` → `figures/fig1-two-dials-in-the-corner.png`, `fig2-cube-simplex-sphere-path.png`, `fig3-ledger-and-bound.png`.
