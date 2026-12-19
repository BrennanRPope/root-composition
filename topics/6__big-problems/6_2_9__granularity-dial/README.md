# The granularity dial: Navier–Stokes and the graphics fluid as one system

**Tree [6.2.9-O](../../../docs/TREE.md)** · **forced fit** · open · 6 Big open problems › 6.2 Navier–Stokes · also at 1.2 (growth dial), 4.4 (time's arrow), 5.3 (fluids)

> **Names:** some words on this page (grain, wall, coherent, chart, dial) also mean something else in standard math,
> physics or computing. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**open (Dec 1, 2026).** Written as the journey, in the order the work happened, misses and a change of direction
included.

The question: "build a bridge between the actual Navier Stokes equations and this
graphics program abstraction over it and see if there's a way to have a granularity dial over the whole system." A
minute later he tied it to the vortex charts of [6.2.8](../6_2_8__viscous-pins/README.md): "the law has to identify the
larger systems ... there's an event that will be tracked that then tells the system to see that there's a new
coordinate system in play." Later on the same call he changed direction: "I really hate the Switch idea", he liked a
renormalization-style flow better, wanted it to be "math, a rule, not a computer program", and agreed to build the
dial on Marie Farge and Kai Schneider's wavelet split, crediting them, while still reworking the problem in the operation's
own terms to look for "other little neat finds".

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **30 of 30 pass** in about half a second
(numpy; every check under a second). Runs: [`runs.py`](runs.py) → [`runs_results.json`](runs_results.json) and
[`snapshots.npz`](snapshots.npz) (about 80 s on four cores), then [`runs2.py`](runs2.py) →
[`runs2_results.json`](runs2_results.json) (about 20 s). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/).
Solvers and helpers: [`grain.py`](grain.py). Lean: [`Lean_6_2_9__GranularityDial.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_6_2_9__GranularityDial.lean),
six identities, core Lean, no `sorry`.

Plain names, as on 6.2.8: a law element acts as y = m·x + b with **slope m = 1 + k·a** and **intercept b = a**; its
**wall** is −1/k. The **grain** h is the cell size of the grid a solver works on. On Burgers' equation (Navier–Stokes in
1D without pressure) the fluid lens of [5.3.2](../../5__fields/5_3_2__fluid-lens/README.md) makes the flow linear at the
**lens dial** k* = −1/(2ν), so its wall is −1/k* = 2ν.

## Result first

**The graphics fluid is Navier–Stokes with the grain turned up, and the grain is a viscosity: the graphics run is the
real equations at ν + C·U·h, with C between 0.17 and 0.33. In the operation's letters the grain turns the lens dial
k* = −1/(2(ν + C·U·h)) toward 0, and with no viscosity at all the operation's wall sits at about four tenths of a pixel.**

1. **The bridge, step by step (figure 1).** Stam's four steps (add force, trace back and read between grid points, an
   implicit diffusion solve, project out the divergence) are the four terms of Navier–Stokes. Only the read between
   grid points adds anything: on a parabola it overshoots by exactly a(1 − a)h²·c (Lean), which is one small step of
   heat flow. Those steps pile up by plain adding (the operation at k = 0; Lean), so the grain acts as a viscosity.
2. **Exact on Burgers.** Every coarse graphics run of Burgers (32 to 512 cells, ν = 0, 0.02 and 0.05) is the exact
   Cole–Hopf solution at some larger ν_eff to within 1.1% (figure 2), and ν_eff − ν grows like h^p with p = 0.91 to 1.11.
3. **Close in 2D, but one number is not enough.** On a rolling-up shear layer, each graphics run matches Navier–Stokes
   at a larger viscosity 3 to 5 times better than at the true one (11 to 14% field error against 37 to 67%), and the
   divergence stays at round-off at every grain. But the energy budget asks for about twice the viscosity the shapes
   ask for (1.7 to 2.4×): the grain is a viscosity plus higher terms, so the coefficients drift as the dial turns, the
   way a renormalization flow says they should.
4. **The dial as wavelet scale (Farge and Schneider's coherent vortex extraction, credited).** An orthogonal wavelet
   split with a threshold the flow sets itself keeps 8 to 10% of the coefficients and 99.89 to 99.95% of the enstrophy.
   Run as a dial (everything coarser than the grain, plus the coherent part below it), the field is within 1.8 to 3.4% at
   every grain from 32² to 128², where a plain cut is off 3 to 25% and the graphics run 47 to 71% (figure 5). The
   threshold is a stable fixed point of a smooth map, and it drifts with the flow, up 12-fold through the roll-up
   (figure 7): no switch, no chosen number.
5. **What the grain costs is the arrow of time.** With no viscosity anywhere, the exact solver runs to t = 4 and back
   to within 2×10⁻⁸; a coherent-only run, which drops 0.016% of the enstrophy along the way, comes back within 0.6%; the
   graphics runs come back only to within 26 to 40% (figure 6). Each setting of the dial is exactly as irreversible as
   what it throws away.

**Does this open a lead?** A modest one, for the operation rather than for the Navier–Stokes problem. The finds that are ours
are small and checked: the grain read as a turn of the lens dial with the wall at the pixel, the split of the graphics
error into "what the grid can hold" and "what the grain piles up in time" (3 to 17 times larger), and a clean
measured link between what each setting of the dial discards and how far it fails to run backwards, which is the
reading of time's arrow in [C25](../../../docs/CLAIMS.md) seen in a fluid. The mechanism (numerical viscosity of
semi-Lagrangian advection, implicit large-eddy simulation, wavelet coherent vortex extraction) is known, and the page
credits it. It does not touch the Clay problem: 2D Navier–Stokes is already known to stay smooth.

## 1. Which "graphics program abstraction"?

The repo had no graphics solver. The fluid lens (5.3.2) is a tool of ours, and 6.2.8's charts are a picture, not a
program. The "graphics program" that is an abstraction over Navier–Stokes is, almost certainly, Jos Stam's *Stable
Fluids* (SIGGRAPH 1999), the solver behind most fluids in films and games: it never blows up, at any step size, and it
looks right, but it is known to be too calm (graphics papers call it numerical dissipation). We built it as Stam wrote
it, with one change that matters only for honesty: Stam solves the implicit diffusion and the pressure by Gauss–Seidel
sweeps; we solve the same linear systems exactly by FFT, so the only coarse thing left is the grid itself.

![The bridge](figures/1-the-bridge.png)

## 2. First pass: on Burgers the grain is exactly a viscosity

Burgers' equation u_t + u·u_x = ν·u_xx is the one cousin of Navier–Stokes with an exact solution for every ν (Hopf 1950,
Cole 1951), and the fluid lens already carries it. So the cleanest test of "is the graphics run the real equations at
another setting?" is to run Stam's two steps on Burgers at a coarse grid and ask which exact solution it is closest to.
The answer is: one with a larger viscosity, and closely (worst error 1.04% of the wave's height over 15 runs).

![Burgers](figures/2-burgers-grain-is-viscosity.png)

The extra viscosity grows like the cell size h (fitted powers 0.91, 0.91 and 1.11 for ν = 0.05, 0.02, 0), with
ν_eff − ν = C·U·h and C = 0.17 to 0.33 here (U = 1 is the flow's top speed).

**A miss worth keeping.** The textbook account of semi-Lagrangian damping (Staniforth and Côté 1991) is the
interpolation alone: a(1 − a)h²/(2Δt), with a the fraction of a cell the trace lands past a grid point. Weighted by
where the flow is steep, that formula gets the h-scaling right but undercounts the fitted value 2 to 6 times. Tracing the
foot of the characteristic exactly (iterating x_d = x − Δt·u(x_d), which Burgers allows because its characteristics are
straight) brings it closer at large time steps but not all the way. So the grain's viscosity is "interpolation plus the
one-step trace", and neither piece alone accounts for it. We kept the measured C and did not chase the rest.

**The operation's reading (figure 4).** Through the lens the graphics run is exact Burgers at k* = −1/(2ν_eff), so turning the
grain coarser turns the lens dial toward 0: from the true equations' setting −1/(2ν) at fine grain toward k* = 0, where
the operation is plain adding and the lens is pure heat flow. With ν = 0 there is no true setting left, and the wall
−1/k* = 2ν_eff sits at 0.34 to 0.46 of a cell: **in the graphics fluid, the operation's wall is the pixel.**

![The operation's dial](figures/4-the-law-dial.png)

## 3. Second pass: in 2D the grain is a viscosity plus more

The 2D test is the doubly periodic shear layer (Bell, Colella and Glaz 1989; Brown and Minion 1995): two sheets of spin,
nudged, that roll up into vortices by t ≈ 7 and wind up by t = 12. The reference is the pseudo-spectral solver of
6.2.8 at 256² with ν = 0.0005; the graphics runs use seven grids from 32² to 256².

![Vorticity at each grain](figures/3-vorticity-at-each-grain.png)

- **Incompressibility is kept at every grain**, to round-off (projection is exact on the grid).
- **The energy budget gives a viscosity.** In 2D, dE/dt = −ν·∫ω², so ν_eff(t) = −(dE/dt)/∫ω² can be read off any run
  without a model. It falls from 0.030 at 32² to 0.0075 at 256² (power about 0.8 on the fine end).
- **The shapes match Navier–Stokes at a larger ν**, 11 to 14% field error at the best ν against 37 to 67% at the true
  one, at every grain.
- **But not at the same ν.** The energy budget asks for 1.7 to 2.4 times the viscosity the shapes pick. The grain
  damps the finest scales harder than a plain viscosity would, so a coarse run is Navier–Stokes with a viscosity and
  higher-order terms (hyperviscosity) whose sizes all drift with the grain. That is the renormalization picture Brennan
  asked for: as the dial turns, the coefficients flow.

**A second miss: the true flow of the viscosity.** Navier–Stokes itself says how much extra viscosity a coarse view
needs: the energy that crosses each scale (the flux) divided by the coarse enstrophy. Measured on the reference, it is
tiny and changes sign at the large scales (−0.008 to +0.002 at cutoffs 2 to 4, zero to five places from cutoff 16
down). Energy flows upscale in 2D (Kraichnan 1967), so the true coarse view sometimes needs a negative viscosity
(backscatter, Leith 1990). The graphics grain is always positive and is 10 to 1,000 times larger. So the graphics drift
is not Navier–Stokes' own scale flow; it is the lattice's. Kept as a bound.

**A third miss: a per-vortex push.** Graphics fixes the calm with vorticity confinement (Fedkiw, Stam and Jensen 2001),
a push toward every vortex core scaled by the grain. At ε = 6 on 64² it gets the energy exactly right (E/E₀ = 0.977
against 0.976) and the field wrong by 191%: it puts the spin back in the wrong places. A local fix that fires per vortex
restores the budget and loses the shape, which is one more reason to drop switches.

## 4. The trigger idea, and why it was set aside

The first plan followed the chart remark: find an event the operation can see that opens a new chart. There is a clean
one. At every point the flow's one-step map is affine, y = m·x + b with m = I + Δt·∇u. When det ∇u > 0 its slopes are
complex, a turn about a pin of its own (a chart, as on 6.2.8); when det ∇u < 0 they are real, a saddle with no pin. The
sign of det ∇u is the Okubo–Weiss criterion (Okubo 1970, Weiss 1991), so "a chart is born" would be "a patch where the
slope turns complex gains circulation". The code for it is in `grain.py` (`turn_share`, `charts`).

the maintainer set it aside on the call: it doesn't feel universal, and a dial should flow, not switch. The confinement result
above is the measured version of his worry. The idea stays here as a note; nothing below uses it.

## 5. The dial as wavelet scale (Farge and Schneider, credited)

Farge and Schneider's coherent vortex extraction (Farge, Schneider and Kevlahan 1999; Farge, Pellegrino and Schneider
2001) takes an orthogonal wavelet transform of the vorticity and keeps the coefficients above a threshold that the
field sets itself, ε = σ·√(2 ln N) (Donoho and Johnstone 1994), with σ² the variance of what falls below ε, iterated to
a fixed point (Azzalini, Farge and Schneider 2005). The kept part is the coherent vortices; the rest is close to noise.
Their coherent vortex simulation (Farge and Schneider 2001) runs the equations on the kept part only. We built it with
periodic Daubechies-4 wavelets, six levels.

![The wavelet dial](figures/5-wavelet-dial.png)

As a granularity dial: at grain N, keep every coefficient the grid can hold whole, plus the coherent ones finer than the
grid. Then

- 8.3% (t = 12) to 10.2% (t = 8) of all coefficients carry 99.89% to 99.95% of the enstrophy;
- the coherent dial is within 1.8 to 3.4% of the true field at 32², 64² and 128²;
- a plain cut at the same grain (only what the grid holds) is off 2.7 to 24.5%;
- the graphics run on that grid is off 47 to 71%, **3 to 17 times worse than its own grid's cut**. Most of the graphics
  error is not the grain itself but the grain piling up step after step (section 2's heat-flow steps adding plainly).

Two honest limits. The coherent dial at a coarse grain keeps more coefficients than the grid has (5,555 at the 32² grain,
about a 75² grid's worth), so part of its lead is that. And on this flow the incoherent part is not pure noise: its
kurtosis is 5 to 7 (Gaussian is 3), and it shows ringing along the filaments, because a laminar shear layer has little
true noise to strip.

![The threshold as a fixed point](figures/7-threshold-fixed-point.png)

**No switch.** The threshold is the stable fixed point of a smooth map (figure 7, right), and it moves with the flow:
near round-off while the sheets are smooth, rising steadily through the roll-up, from 0.011 at t = 5 to 0.14 at t = 8 and
0.21 by t = 10 (figure 7, left). The coherent
vortices appear as the pattern this fixed point settles onto, which is the "stable patterns, not switches" picture.

## 6. What each setting fails to bring back

The exact equations with no viscosity are reversible: run to t = 4, turn every velocity round, run 4 more, and you are
back. So whatever a dial setting fails to bring back is what that setting lost.

![Run it backwards](figures/6-run-it-backwards.png)

| setting (no viscosity anywhere) | back to the start within |
|---|---|
| exact, 256² | 2.3 × 10⁻⁸ |
| exact, 128² | 4.9 × 10⁻⁷ |
| coherent only, 128² (drops 0.016% of the enstrophy) | 0.62% |
| graphics, 256² / 128² / 64² / 32² | 26% / 33% / 39% / 40% |

The order is the order of what each setting throws away. This is the reading the repo already holds as a hypothesis
([C25](../../../docs/CLAIMS.md), [4.4.19](../../4__gravity/4_4__time-study/4_4_19__append-only-log/)): nothing is lost
by the operation itself, and time's arrow is how hard the scattered record is to read back. Here the scattered record is
exactly what the grain drops. It is a measured illustration, not a proof of C25.

## 7. What the operation adds, and what it doesn't

The maintainer asked for the problem reworked in the operation's terms, to see what small finds it turns up. What it adds:

- **The grain is a turn of the dial.** On Burgers, exactly: k* = −1/(2(ν + C·U·h)), and the wall is the pixel at ν = 0.
- **Spreads compose at k = 0, losses at k = −1** (Lean): each read between grid points adds a spread a(1 − a)h² (two
  reads give a(1 − a) + b(1 − b) exactly), and what a step keeps of a wave multiplies, so the lost parts compose by the
  law at k = −1. These are known identities; their use is to show why the grain piles up in time like a viscosity.
- **The growth dial gives the drift a number.** On the growth dial of [1.2.5](../../1__dials/1_2_5__growth-dial/), a
  quantity growing like h^p sits at k = 1/p. The graphics grain measures p ≈ 1, so it sits at k = 1 (the straight
  line). The known exponents of real eddy viscosity put 3D Kolmogorov turbulence at k = 3/4 (ν_t ∝ h^(4/3)) and the 2D
  enstrophy cascade at k = 1/2 (ν_t ∝ h²); those two are quoted, not tested here.

What it doesn't add: a new mechanism. The split into kept and dropped is Farge and Schneider's; the grain as viscosity
is implicit large-eddy simulation; the scale flow of coefficients is renormalization (Forster, Nelson and Stephen 1977;
Yakhot and Orszag 1986) and the dynamic subgrid model (Germano et al. 1991).

**the three-body parallel.** In the smooth-scale picture a bound pair in a three-body system becomes one object at
scales larger than its separation: its centre of mass (the Jacobi coordinate) carries it, and the pair's inside shows up
only as small corrections that fall off as (separation/distance)². That is the hierarchical expansion of celestial
mechanics, known, and it is the same move as a coherent vortex seen at a coarse grain. It is not tested here.

## Forced fit

- **Tuned:** An effective viscosity for each graphics run, chosen as the exact solution that best matches it, which gives ν_eff − ν = C·U·h with C = 0.17 to 0.33 measured, not derived. In 2D the larger ν was picked from seven trial viscosities.
- **Against:** The coarse graphics runs themselves: Burgers at 32 to 512 cells, and the 2D shear layer on grids from 32² to 256².
- **Where it broke:** The textbook interpolation formula undercounts the fitted C 2 to 6 times, and the page kept the measured C without accounting for the rest. In 2D one viscosity is not enough: the energy budget asks for 1.7 to 2.4 times the viscosity the shapes pick, and even the best match leaves 11 to 14% field error.

## Assumptions

- Periodic box, 2D for the vortex runs, 1D for Burgers. No 3D, so no vortex stretching: the page says nothing about the
  3D regularity question.
- Stam's implicit solves are done exactly by FFT instead of Gauss–Seidel; central-difference projection as in Stam's
  code. First-order backtrace (Euler), bilinear reads, time step half a cell per unit speed.
- The 2D reference is pseudo-spectral at 256² (2/3 dealiasing), ν = 0.0005, taken as the truth; its reversal error of
  2×10⁻⁸ says it resolves the flow to t = 4. One initial flow (the thick shear layer, δ = π/15, nudge 0.05).
- ν_eff in 2D is read two ways (energy budget, best field match over seven trial viscosities); the shape-matched values
  are only as fine as that grid of seven.
- Wavelets: periodic Daubechies-4, six levels, universal threshold iterated to a fixed point. Farge and Schneider use
  other wavelets (often Coifman's); the numbers here are for D4.
- The Lean file proves only the six identities in section 7; every other statement is numerical and checked in
  `checks.py`. The growth-dial exponents for real turbulence (3/4, 1/2) are quoted from the literature, not checked.

## Known vs new

| Statement | Status |
|---|---|
| Stam's solver and its steps | known (Stam 1999, 2003) |
| Semi-Lagrangian reads add a diffusion a(1 − a)h²/(2Δt) | known (Staniforth and Côté 1991); the exact parabola identity is a one-line rewrite, proved here in Lean |
| A coarse solver acts as Navier–Stokes at a larger viscosity | known in spirit (implicit large-eddy simulation: Boris et al. 1992; Grinstein, Margolin and Rider 2007); the measured C and the Burgers fits to 1.1% are ours |
| The grain read as the lens dial k* = −1/(2(ν + C·U·h)), wall at the pixel | new reading (ours), checked |
| Energy-budget viscosity ≈ 2× shape viscosity in 2D | ours, measured on one flow |
| True 2D eddy viscosity small and sign-changing at large scales | known (Kraichnan 1967; Leith 1990); measured here |
| Vorticity confinement restores energy, not shape | the method is known (Fedkiw, Stam and Jensen 2001); the measurement is ours |
| Okubo–Weiss sign as the complex-slope (chart) test | criterion known (Okubo 1970; Weiss 1991); the slope reading is ours |
| Coherent vortex extraction, self-set threshold, coherent vortex simulation | known (Farge, Schneider and Kevlahan 1999; Farge, Pellegrino and Schneider 2001; Farge and Schneider 2001; Azzalini, Farge and Schneider 2005; Donoho and Johnstone 1994) |
| Graphics error is 3 to 17× its grid's own cut error | ours, measured |
| Back-to-start error ordered by what each setting drops | reversibility tests of solvers are old; the side-by-side and its tie to C25 are ours |
| Growth-dial reading k = 1/p of eddy-viscosity exponents | reading ours; exponents known (Kolmogorov 1941; Smagorinsky 1963; Kraichnan 1967) |
| Bound pair as one object at coarse scale (three-body) | known (Jacobi coordinates, hierarchical expansions) |

## Open

- **Particles on the dial in [6.2.9.3](6_2_9_3__particles-on-dial/README.md):** the clock net's kept turns from the
  finest grain to coarse. Coarse views keep them exactly and drop close pairs smoothly, but under sync alone the finest
  grain sticks a lone pair more than about 12 cells apart, so the fine end has a floor.

- **Refined in [6.2.9.2](6_2_9_2__refine-to-ns/README.md):** how far the graphics end goes smoothly. All the way: from
  32² to 768² it closes on Navier–Stokes with no kink and no floor, at first order once past the smallest swirls.

- **Chased in [6.2.9.1](6_2_9_1__arrow-from-drops/README.md):** whether section 6's order holds as a rule. It does,
  within a factor of 2: back-to-start error is the drops added in squares, like spreads, for every filter tried.

- A smooth dial between the two ends: soft (Wiener-style) shrinkage instead of the hard keep-or-drop, so the kept
  weight of each coefficient changes continuously with the grain.
- A turbulent test (forced 2D turbulence, or 3D) where the incoherent part really is noise and the eddy viscosity has a
  cascade exponent to compare with the growth dial's k.
- Whether the energy-to-shape factor of about 2 has a closed form from the interpolation kernel.

## Files

- `grain.py`: Stam's solver (1D and 2D), exact Burgers (Cole–Hopf, log-sum-exp), the energy budget, wavelets, the
  self-set threshold, the set-aside chart test, vorticity confinement.
- `runs.py`, `runs2.py`: the runs; `runs_results.json`, `runs2_results.json`, `snapshots.npz`: their output.
- `checks.py` → `checks_output.txt`; `figures.py` → `figures/1` to `7`.

## Sources

Stam, J. (1999) Stable fluids, SIGGRAPH 99, 121–128; Stam, J. (2003) Real-time fluid dynamics for games, GDC.
Fedkiw, R., Stam, J. and Jensen, H. W. (2001) Visual simulation of smoke, SIGGRAPH 01. Staniforth, A. and Côté, J.
(1991) Semi-Lagrangian integration schemes for atmospheric models, Mon. Wea. Rev. 119, 2206–2223. Hopf, E. (1950) and
Cole, J. D. (1951), the Burgers linearisation. Bell, J. B., Colella, P. and Glaz, H. M. (1989) J. Comput. Phys. 85;
Brown, D. L. and Minion, M. L. (1995) J. Comput. Phys. 122. Farge, M., Schneider, K. and Kevlahan, N. (1999) Phys.
Fluids 11, 2187; Farge, M., Pellegrino, G. and Schneider, K. (2001) Phys. Rev. Lett. 87, 054501; Farge, M. and
Schneider, K. (2001) Flow Turb. Combust. 66, 393; Azzalini, A., Farge, M. and Schneider, K. (2005) Appl. Comput. Harmon.
Anal. 18, 177; Donoho, D. and Johnstone, I. (1994) Biometrika 81, 425. Okubo, A. (1970) Deep-Sea Res. 17; Weiss, J. (1991)
Physica D 48. Kraichnan, R. H. (1967) Phys. Fluids 10; Leith, C. E. (1990) Phys. Fluids A 2. Smagorinsky, J. (1963)
Mon. Wea. Rev. 91; Forster, D., Nelson, D. R. and Stephen, M. J. (1977) Phys. Rev. A 16; Yakhot, V. and Orszag, S. A.
(1986) J. Sci. Comput. 1; Germano, M., Piomelli, U., Moin, P. and Cabot, W. H. (1991) Phys. Fluids A 3. Boris, J. P. et al.
(1992) Fluid Dyn. Res. 10; Grinstein, F. F., Margolin, L. G. and Rider, W. J. (2007) Implicit Large Eddy Simulation,
Cambridge.
