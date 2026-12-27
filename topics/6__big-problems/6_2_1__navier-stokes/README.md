# Navier–Stokes through the mult-add lens: spin, helices and the medium

**Tree [6.2.1-S](../../../docs/TREE.md)** · solid · 6 Big open problems › 6.2 Navier-Stokes

> **Scope of the Lean (Dec 8, 2026 review):** The Lean on the Navier–Stokes pages proves telescoping and conservation identities; nothing in it is about regularity or blow-up. The page's ideas go further than the proofs; read them as findings and leads, not as progress on the problem itself.

Nov 25, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from the author's earlier web page, so it can be read without access to that page. Written Nov 25, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁. Its pictures are the files in figures/.

## The short version

A 3D flow is the operation's cube. Its layers 1, 3, 3, 1 are exactly pressure, velocity, spin (vorticity) and helicity, and the whole hard part of Navier–Stokes is that spin lives on the cube's faces, one layer below the top. The log move only reaches the "landscape" part of a flow, which has no spin at all, so it stops exactly where the problem starts.

Three findings, in order of how much they give you:

1. **Spin lives on the faces, and faces can shrink (exact, known).** In 2D the flow is the square, spin is its top layer, and it can only be carried and smeared. 2D Navier–Stokes is proved smooth. In 3D the volume of a fluid cube is locked at 1 but its faces can shrink, and the spin through a face is locked too, so a shrinking face means growing spin. Blow-up would be a face shrinking to zero in finite time.
2. **The danger is the cross term between the two helices (strong fit, known, active research).** Every flow splits into right-handed and left-handed helical waves, the helix via i. A single helix solves Navier–Stokes exactly. A flow made of one handedness only is proved smooth (Biferale and Titi, 2013). In my simulations over 90% of the stretching came from right meeting left, and a right-handed-only flow never stretched its spin up. Writing u = a + b with a right-handed and b left-handed, the open problem lives in the ab corner.
3. **One product packs the whole obstruction (exact, mostly known).** The quaternion product of velocity and spin has a number part (minus the helicity) and an arrow part (the Lamb vector, the piece the log move cannot absorb). Every classic exact solution I tested is a flow where that arrow part is zero or a pure gradient.

Nothing here is as fresh as the soliton lead. The handedness cross term is the most promising: it is exactly mult-add shaped, it is a live research area, and people have already found that turning the cross term up from zero flips the flow's behaviour suddenly.

![2D flow as the square, 3D flow as the cube, each layer labelled](figures/f1_square_vs_cube.png)

## 1. Where the log move works, and the corner it cannot absorb

The log move works because the second derivative of a log makes the same square that the nonlinearity makes, and the two cancel.

```latex
(\log f)'' = \frac{f''}{f} - \left(\frac{f'}{f}\right)^2
```

With u = −2ν ∇ log φ, that minus-square cancels the |u|²/2 hidden in the nonlinearity, and Burgers becomes the heat equation for φ. I re-checked this in 3D: the Burgers residual is exactly −2ν ∇((φ\_t − νΔφ)/φ), and the curl of u is identically zero.

The catch is in the nonlinearity itself:

```latex
(u\cdot\nabla)u = \nabla\!\left(\tfrac12|u|^2\right) - u\times\omega
```

The first piece is a gradient, a landscape, and the log move (or Bernoulli's pressure) absorbs it. The second piece, u × ω, is called the Lamb vector. It is velocity crossed with spin, and nothing log-shaped can absorb it unless it happens to be a gradient too.

**The corners.** Split any flow into its landscape part (no spin) and its spinning part. The nonlinearity is a product, so it has three corners, like (1 + a)(1 + b):

| Corner | What it does | Who handles it |
| --- | --- | --- |
| landscape × landscape | pure gradient | absorbed by the log move / pressure |
| landscape × spin | stretches spin at a fixed rate | linear, solvable (the Burgers vortex lives here) |
| spin × spin | spin stretching itself | the open problem |

**What I checked.** For every classic exact solution, the spin × spin piece of the Lamb vector has zero curl, so pressure soaks it up. The 3D Taylor–Green start, the standard test case for possible blow-up, is the first one where it does not.

**A link back to the solitons.** For two Burgers fronts, φ = 1 + e^η1 + e^η2 and the far corner of the square is empty: its weight is 0, and the two fronts merge into one. KdV solitons have a far-corner weight between 0 and 1 and pass through each other with a jump. Weight 1 means no interaction at all. So "merge, pass through, ignore" is one dial on the same corner. This matches Kodama's resonant Y-junctions for KP solitons (known).

## 2. The exact flows, tested

Every known exact solution survives because its spin × spin corner is harmless. I checked each one symbolically with sympy: divergence, curl, the corners of the Lamb vector, stretching, helicity, and that a pressure exists.

| Flow | Why the cross term is harmless | Helicity | Stretching |
| --- | --- | --- | --- |
| Potential flow | no spin at all | 0 | 0 |
| Lamb–Oseen vortex | spin × spin Lamb vector is radial, a gradient | 0 | 0 |
| Taylor–Green (2D) | spin is a function of the stream function | 0 | 0 |
| Kolmogorov shear | Lamb vector is a gradient | 0 | 0 |
| ABC (Beltrami) | velocity parallel to spin, Lamb vector is 0 | maximal | nonzero but exactly cancelled by transport |
| Burgers vortex | spin × spin is a gradient; the stretching comes only from the outside strain (landscape × spin) | nonzero | nonzero, balanced by diffusion |
| 3D Taylor–Green start (not exact) | spin × spin has curl | 0 | nonzero, unbalanced |

**The helix flow.** ABC flow is made only of right-handed helical waves: its curl equals itself. That is the cleanest "spin parallel to velocity" case, and it decays smoothly as e^(−νt).

**The heat-equation echo.** Lamb–Oseen's spin is exactly the heat kernel, the same object φ is in the log move. The circulation inside a disk of area A is Γ(1 − e^(−A/A0)): adding area multiplies the leftover factor e^(−A/A0). That is a restatement, not a grip.

**The quaternion check.** I computed the quaternion product u ω for two flows. ABC gives a pure number (minus |u|²) and no arrow. Taylor–Green's start gives a pure arrow and no number. They are opposite extremes of the same product.

## 3. Spin in other branches of math

Each branch below sees spin as a different shape: an oriented area, a geodesic's twist, a quaternion, a helix, a link, a fibration. They agree on where the difficulty sits.

### Differential forms: the cube is literally the algebra of spin

Mult-add in variables that square to zero and anticommute is the exterior algebra:

```latex
(1+e_1)(1+e_2)(1+e_3) = 1 + (e_1+e_2+e_3) + (e_1e_2 + e_1e_3 + e_2e_3) + e_1e_2e_3
```

Degree by degree that is 1, 3, 3, 1: pressure (a number), velocity (a 1-form), vorticity (a 2-form, an oriented area) and helicity density (a 3-form, a volume). Spin is the derivative of velocity, ω = du. Kelvin's theorem says an ideal fluid carries its vorticity 2-form along unchanged.

**Picture.** In 2D, vorticity is a top form, so carrying it along can't amplify it. In 3D it is not the top form, so carrying it along can stretch it. This is the cleanest one-line reason 2D is solved and 3D is open. Known: this is standard topological fluid dynamics (Arnold and Khesin). New: only the phrasing as the cube.

![A fluid cube stretched at fixed volume: its face shrinks and its spin grows](figures/f2_stretching_cube.png)

### Arnold: the space of all flows is curved

In 1966 Arnold showed that ideal fluid flow is a geodesic, the straightest possible path, in the space of all volume-preserving shuffles of the fluid. Navier–Stokes is that geodesic plus friction. That space is negatively curved in many directions, so nearby flows spread apart exponentially. Arnold used this to argue that weather can't be forecast more than a few weeks out.

**The idea that the medium is what curves, made exact.** It is not the water that curves. It is the space of all possible arrangements of the water, and its curvature is what makes turbulence unpredictable. Known (Arnold 1966; extensions by Khesin and others).

### Quaternions and Clifford algebra: spin as an oriented area, and i

For two arrows, the quaternion product is mult-add's corner term:

```latex
u\,\omega = -(u\cdot\omega) + u\times\omega
```

The number part is minus the helicity density. The arrow part is the Lamb vector. So "the log move works" means "the arrow part of u ω is a gradient". Beltrami flows are where u ω is a pure number.

In Clifford (geometric) algebra the derivative of velocity splits the same way: ∇u = ∇·u + ∇∧u. For incompressible flow the first part is 0, so the derivative of velocity is pure bivector, which is spin as an oriented area. The unit volume element I squares to −1 and plays the role of i: rotating by it is the quarter turn.

Gibbon, Holm, Kerr and Roulstone (2006) built a quaternion that follows each fluid particle: its number part is the stretching rate (how fast the face shrinks) and its arrow part is the swing rate (how fast the spin axis turns). That one quaternion is the cube growth and the helix twist together. Known; the "exact solutions = arrow part is a gradient" phrasing is a restatement of what are called generalized Beltrami flows.

### Helical waves: the helix via i

Every incompressible flow splits, wave by wave, into a right-handed and a left-handed helical wave (Craya–Herring, Waleffe 1992). Each is a curl eigenmode: its curl is plus or minus its wavenumber times itself. Each helical wave is e^(ikz) times the complex direction e1 ± i e2, so the arrow turns a quarter turn every quarter wavelength.

![Right-handed and left-handed helical waves](figures/f3_helical_waves.png)

Write u = a + b, with a right-handed and b left-handed. The nonlinearity has corners aa, bb and ab:

- **A single wave:** an exact Beltrami flow; the cross term vanishes.
- **aa only (one handedness):** proved smooth for all time (Biferale and Titi 2013). Energy runs backwards, to big scales, like 2D (Biferale, Musacchio and Toschi 2012).
- **The ab corner:** Waleffe showed that the triads sending energy to small scales need opposite-handed small waves, and that this kind of triad exists only in 3D.
- **Turning ab up gradually:** Sahoo, Alexakis and Biferale (2017) weighted the cross-handed interactions by a dial and found the cascade flips from backwards to forwards suddenly, at a critical value.

**What I checked.** In a 64³ simulation of the 3D Taylor–Green vortex, 91 to 99% of the stretching at every time came from mixed-handed corners. From the same right-handed random start at 48³, full Navier–Stokes more than doubled its largest spin (7.3 to 16.1), while the right-handed-only version never went above 7.6 and its total spin squared fell steadily. This reproduces the known results; it is not new.

![Left: stretching split by handedness in the 3D Taylor-Green vortex. Right: full Navier-Stokes vs right-handed waves only](figures/f5_handedness.png)

**Why this is the best fit to this framework.** Its helix-via-i picture says curves come from quarter turns. Here, the two handednesses are the two directions of the quarter turn, the safe corners are a × a and b × b, and the open problem sits in a × b. That is the mult-add square with the danger in its ab corner. Known in substance; the corner phrasing is this project's.

### Knots: helicity is a linking number

The top corner of the cube, helicity, counts how vortex lines link and knot. For two thin closed vortex loops it equals their linking number times the product of their strengths (Moreau 1961, Moffatt 1969). Ideal flow keeps it fixed. Real fluids untie knots by reconnection: Kleckner and Irvine made knotted vortices in water in 2013 and watched them untie, and a follow-up found the helicity moves from the knot into twisted coils instead of disappearing.

### The Hopf fibration: every streamline linked with every other

On the 3-sphere, the flow along the Hopf fibration has circles for streamlines, each linked exactly once with every other. It is a curl eigenfield, so it is a steady ideal flow (cited from memory, not checked here). Kamchatnov (1982) used the same structure for a knotted magnetic soliton in plasma, where the Hopf invariant equals the linking number and the magnetic helicity. This is the purest picture of "all spin, all linking", and like ABC flow it is exactly solvable because velocity and spin align.

## 4. The fluid as a medium: light and sound through moving water

That intuition is right in a precise way: a moving fluid acts as a curved spacetime for anything that travels through it, and the fluid's spin shows up as frame dragging.

**Light (Gordon 1923).** Light in a moving dielectric follows straight lines of an effective curved metric built from the refractive index and the medium's velocity. The index plays the role of curvature, and Fermat's least time becomes "follow a geodesic".

**Fizeau's moving water, checked.** Light in still water travels at 224,900,568.6 m/s. In water moving at 7.06 m/s (Fizeau's 1851 speed), relativistic addition gives 224,900,571.7289 m/s. The water drags the light by a fraction 0.43722, which equals Fresnel's 1 − 1/n² for n = 1.333. Computing the same thing as mult-add of (Doppler factor − 1) gives the identical number. Known since Laue (1907); the mult-add form is from [page 5.5.1, Physical laws](../../5__fields/5_5_1__physical-laws/README.md).

**Sound (Unruh 1981, Visser).** Sound riding on a flowing fluid follows an acoustic metric built from the flow velocity and the sound speed. In a draining, swirling bathtub, the place where inflow beats the sound speed is a horizon at r = A/c, an acoustic black hole. The swirl adds an ergosphere out to r = √(A² + B²)/c, where the spin of the medium alone outruns sound, just like the region around a rotating black hole.

![Sound in a draining, spinning bathtub: acoustic horizon and ergosphere](figures/f4_acoustic_black_hole.png)

**Spin as curvature.** In the same spirit, vorticity is the curvature of the velocity, exactly as a magnetic field is the curvature of its vector potential: the circulation around a tiny loop equals the spin flux through it. Fluid helicity is the counterpart of magnetic helicity.

**Sonoluminescence.** Some proposals in the 1990s tied sonoluminescence to light made from the quantum vacuum by a moving boundary, close in spirit to Unruh's horizon radiation. The accepted explanation is heating of the gas by violent compression (from memory, not checked here).

**What the lens adds.** The medium picture gives the "curving" idea exact homes: the optical and acoustic metrics for waves on the flow, and Arnold's curvature for the flow itself. Mult-add enters only through how velocities compose. It is not a grip on the regularity question.

## 5. The 3D blow-up question, read geometrically

Every known criterion is a statement about the cube's faces or the helix's twist.

- **The cube (Cauchy, Kelvin):** a fluid cube keeps volume 1, its edges stretch, and spin grows exactly as much as its face shrinks. Blow-up would be a face collapsing to zero in finite time.
- **Beale–Kato–Majda (1984):** a smooth solution breaks down only if the largest spin, added up over time, becomes infinite. In cube terms, some face collapses.
- **Constantin–Fefferman (1993):** if the spin direction turns slowly wherever spin is large, there is no blow-up. In helix terms, blow-up would need vortex lines coiling ever more tightly. That is the arrow part of Gibbon's quaternion.
- **Tao (2016):** an averaged Navier–Stokes, with the same energy law but the geometry scrambled, does blow up. So any proof of smoothness must use the geometry, such as handedness and alignment, which averaging destroys. That supports the rule that the answer has to be geometric.
- **Chen and Hou (2022, published 2025):** a computer-assisted proof that 3D axisymmetric Euler, with no viscosity and a wall, blows up in a nearly self-similar way. **DeepMind and collaborators (2025)** found families of unstable singularities in related fluid equations with neural networks. Neither settles Navier–Stokes itself.

**In one sentence.** Smoothness would follow from showing that the ab corner between the two helices can never squeeze a face to zero faster than viscosity can smear it out. That restates the problem in the project's terms; it does not solve it.

## 6. Honest ratings

| Piece | Rating | Already known? |
| --- | --- | --- |
| Layers 1, 3, 3, 1 = pressure, velocity, spin, helicity | exact | yes, exterior algebra; the cube phrasing is new |
| 2D square vs 3D cube explains why 2D is solved | exact | yes, standard |
| Log move fails exactly at the Lamb vector | exact | yes (Ohkitani pushed furthest) |
| Exact solutions = harmless spin × spin corner | exact on all tested | yes, as generalized Beltrami flows |
| Quaternion u ω packs helicity and the Lamb vector | exact | the identity is elementary; Gibbon's quaternion is the deeper version |
| Danger lives in the right × left helix corner | strong, supported by proofs and simulations | yes, active (Waleffe, Biferale, Alexakis) |
| Fluid as a curved medium for light and sound | exact | yes (Gordon, Unruh, Visser) |
| Arnold curvature as "the medium curving" | exact | yes (Arnold 1966) |
| Any progress on regularity | none | open |

**What could make it new.** The most promising thread is the dial on the ab corner. Known: Sahoo, Alexakis and Biferale found a sudden flip in the cascade as the dial turns. Not found in my search: what happens to smoothness, not just cascade direction, as the dial moves from 0 (proved smooth) to 1 (full Navier–Stokes). That is a precise question, mult-add shaped, and checkable numerically.

**Files.** The scripts behind every check are in this page's folder: exact\_flows.py, quaternion\_corner.py, medium\_checks.py, taylor\_green\_helical.py and homochiral.py.

## Sources

Pages opened while checking:

- [Biferale and Titi 2013, helical-decimated Navier–Stokes](https://arxiv.org/pdf/1303.1215)
- [Biferale, Musacchio and Toschi 2012, inverse cascade in 3D](https://toschi.phys.tue.nl/wordpress/inverse-energy-cascade-in-three-dimensional-isotropic-turbulence/)
- [Sahoo, Alexakis and Biferale 2017, discontinuous transition](https://arxiv.org/abs/1701.07699v2)
- [Alexakis 2017, helically decomposed turbulence](https://arxiv.org/pdf/1606.02540)
- [Ohkitani 2024, interpolating Navier–Stokes and Burgers](https://arxiv.org/abs/2408.06529v1)
- [Gibbon, Holm, Kerr and Roulstone 2006, quaternions in Euler flow](https://arxiv.org/abs/nlin/0512034)
- [Tao 2016, averaged Navier–Stokes blow-up](https://www.ams.org/jams/2016-29-03/S0894-0347-2015-00838-4/)
- [Chen and Hou, Part II](https://arxiv.org/abs/2305.05660v2)
- [DeepMind 2025, unstable singularities](https://deepmind.google/blog/discovering-new-solutions-to-century-old-problems-in-fluid-dynamics/)
- [Kleckner and Irvine, the life of a vortex knot](https://arxiv.org/pdf/1310.3321)
- [Scheeler et al., helicity through reconnection](https://arxiv.org/abs/1404.6513v3)
- [Moffatt's helicity and Moreau's priority](https://www.wikipedia.org/wiki/Kinetic_helicity)
- [Thompson et al., Hopf fibration solitons](https://arxiv.org/pdf/1310.4229)
- [Barceló, Liberati and Visser, Analogue Gravity](https://arxiv.org/abs/gr-qc/0505065v3)
- [Optical metric (Gordon 1923)](https://en.wikipedia.org/wiki/Optical_metric)
- [Khesin et al., Arnold curvature and weather](https://arxiv.org/html/2501.06599v1)

Cited from memory: Waleffe 1992 (Physics of Fluids A), Constantin–Fefferman 1993, Beale–Kato–Majda 1984, Unruh 1981, Kamchatnov 1982, Laue 1907, Kodama's KP soliton webs, and the Hopf field being a curl eigenfield.
