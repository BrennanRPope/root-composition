# Fluid lens: a tool for the framework (Nov 29–30, 2026)

**Tree [5.3.2-S](../../../docs/TREE.md)** · solid · 5 Fields, matter, heat, flow › 5.3 Fluids and vortices · also at 9 (a tool)

*Names on this page that also mean something else (wall, lift, fluid lens) are listed on
[NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md). Built on the settled fluid page,
[Spacetime as a turbulent fluid the operation works on](../5_3_1__fluid-substrate/README.md).*

**Result first.** All four layers of the lens work as a tool, each with a stated place where it stops.

1. **Things that compose by the operation:** averaged through a churning setting from two numbers (example A).
2. **Swirl-free flows:** a forming shock is solved by plain heat flow, matching a direct solver to 7×10⁻⁸ (example B).
3. **Swirl:** carried by a crowd of 2π vortices. The match to a smooth Lamb–Oseen vortex is 3.8% with 100 vortices,
   1.9% with 400 and 0.8% with 1,600, and the same holds for a sharp-edged Rankine vortex and a shear layer. The
   catch: once there is swirl, the "ordinary math" in the lens is moving the vortices (a many-body problem), not
   linear heat flow (example 2).
4. **A churning dial:** short-range churn settles into one smooth dial, with the spread falling like 1/√L. The right
   smooth dial comes from averaging the lift, not the dial. Churn with structure at every scale settles slower, and
   barely once its spectrum is steep enough. When the flow reaches the slowest local sound, local walls open and no
   smooth dial exists (example 3).

Brennan's words (voice call, Nov 29): "a lens that we can provide that allows anyone to take the environment and twist
it and turn it and treat it as a fluid, and then standard math works on top of the environment and gets translated to
whatever it looks like ... I'm not trying to do a hypothesis. I'm more just wanting to build a tool."

Plain names: the **scaling dial** k (affine name: trace dial), the **wall** −1/k, the **lift** 1 + k·a. In the
sonic reading of the [fluid page](../5_3_1__fluid-substrate/README.md), k = −1/(local sound speed).

## The shape of the tool: three verbs

Every layer has the same three steps: **into** the fluid picture, **run** ordinary math there, **out_of** it back.

| Layer | What it carries | into | run (ordinary math) | out_of | Status |
|---|---|---|---|---|---|
| 1. Things that compose by the operation | redshifts, Doppler and growth factors | `into(a, k)` = ln(1 + k·a)/k | sums, means, spreads (`compose`, `average`) | `out_of(φ, k)` = (e^{kφ} − 1)/k | built |
| 2. Swirl-free fields | 1D flows; any flow with no swirl | `FieldLens(viscosity, nonlinearity).into(u)` = e^{k*ψ}, with u = ∇ψ and k* = −nonlinearity/(2 × viscosity) | heat flow, potential stirring as a growth rate (`.run`) | `.out_of(θ)` = ∇ln θ / k* | built |
| 3. Swirl | flows with vorticity | `into_vortices(ω, x, y)`: a crowd of 2π point vortices whose density follows the vorticity; between them the lift is a pure phase (the dial turned to i), `crowd_phase` | move the vortices with their own flow (`run_vortices`) | `crowd_velocity(…, blur)`: the crowd's velocity blurred over about 1.5 vortex spacings; `circulation` | built (example 2) |
| 4. Churning dial | k varying from place to place | `churn(…)`: k as a field (short-range, or structure at every scale) | average over growing patches (`settling`) | `effective_dial(k, flow)`: the one smooth dial with the same travel time, or None if `local_walls` are open | built (example 3) |

Every `into` checks first and says why it refuses: an element at or past the wall, or a flow with swirl (it reports
the share of the flow's energy that is swirl and points to layer 3). Layer 4 refuses to give a smooth dial once the churn has opened local walls.

## Worked example A: a growth factor through a churning setting

![Example A](figures/exA-churning-setting.png)

400 steps, each an element of the operation (k = 1), driven by a random setting correlated over about 30 steps, 20,000
paths. `average(paths, k)` uses two numbers (the mean and spread of the summed φ). At 400 steps it is off by 4.7%,
within about two of the truth's own sampling noise (±2.6%). Averaging the setting first and composing after is off by
82%, because it drops the operation's cross term k·Cov(a, b). This repeats Test 3 of the settled fluid page, now as a
function call.

## Worked example B: a shock, and the swirl check

![Example B](figures/exB-shock-and-swirl-check.png)

B1: forced viscous Burgers flow (viscosity 0.05), starting from sin x, with steady stirring 0.3·cos 2x, run to
t = 1.5 while a shock forms. `lens.into` → `lens.run` (heat flow) → `lens.out_of` matches a direct spectral solver to
7×10⁻⁸ (flow speed up to 1.36). The dial lands at k* = −10.

B2: three 2D flows on a 128² grid. With no swirl, the lens accepts it and the round trip is exact to 3×10⁻¹⁴. Adding
one swirl (7% of the energy) or making it mostly swirl (88%) is refused with the message "…% of this flow is swirl; one
real lift can't carry it (use the vortex layer)".

## Worked example 2: swirl as a crowd of 2π vortices

![Example 2](figures/ex2-swirl-vortex-crowd.png)

[`examples_swirl.py`](examples_swirl.py), [`swirl_results.json`](swirl_results.json). Targets: a Lamb–Oseen vortex
(smooth core), a Rankine vortex (solid core with a sharp edge) and a shear layer u = tanh(2y), repeating along x.
Each vortex carries exactly 2π. Error is the rms velocity error inside three core radii, relative to the target.

| 2π vortices | 25 | 100 | 400 | 1,600 | shrinks like |
|---|---|---|---|---|---|
| Lamb–Oseen, even placement | 14% | 3.8% | 1.9% | 0.8% | N^−0.68 |
| Lamb–Oseen, random placement (5 draws) | 18% | 11% | 7.5% | 3.8% | N^−0.35 |
| Rankine, even | 16% | 4.7% | 1.8% | 0.7% | N^−0.73 |
| Shear layer, even | 30% | 14% | 5.5% | 2.1% | N^−0.65 |

- **Into:** circulation round any loop is exactly 2π times the vortices inside (checked at four radii), and with 1,600
  vortices their density follows the vorticity to within 2% of its peak. Between the vortices the lift is a pure
  phase, smooth everywhere except at the dots (panel a).
- **Out of:** blurring over 1.5 vortex spacings was chosen from a small sweep at N = 400 (0.5 to 3 spacings; 1.5 and
  2 did about equally well against the raw vortex). Even placement (a low-discrepancy sequence) beats random
  placement by a factor of 2 to 5.
- **Run:** 400 vortices moving themselves for one turn of the core stay a Lamb–Oseen vortex, but the error doubles,
  1.8% to 3.7%, as the motion scrambles their even arrangement.

**Does it make the lens usable for swirl? Yes, as a way to carry swirl in and out.** Hundreds of vortices give a
match of a few percent, and the same code handles a smooth core, a sharp edge and a shear layer. **Where it stops:**
the ordinary math inside the lens is no longer linear. Moving the vortices is a many-body problem (point-vortex
motion), not heat flow, so the Cole–Hopf simplicity does not survive swirl; this is the same wall as before, now
handled rather than refused. The run step has no viscosity, so it can't follow a real vortex's core spreading, and
the error grows as the crowd moves.

## Worked example 3: a churning dial

![Example 3](figures/ex3-churning-dial.png)

[`examples_churn.py`](examples_churn.py), [`churn_results.json`](churn_results.json). In the sonic reading the scaling
dial is k = −1/(local sound speed), and sound going upstream against a flow v crosses a stretch dx in time
−k dx/(1 + k v). So a churning dial is a churning sound speed, like Wheeler's foam for this setting, and "smooth space
at large scales" means: over long enough stretches, one dial gives the right travel time. Line of 26,000 correlation
lengths; the sound speed churns by about 20%.

- **Short-range churn settles (panel d).** The spread of the effective dial over a patch of length L falls like
  L^−0.50 at flows 0, 0.2 and 0.35 (the central limit). The 2D picture (panels a to c) shows the same: 53% spread at
  fine grain, 25% over patches 16 wide, 8% over patches 64 wide.
- **The smooth dial is the lift's average, not the dial's.** With no flow it is the plain mean of k (−1.020). With
  flow it is set by the average of 1/(1 + k v): −1.031 at flow 0.2 and −1.046 at 0.35, against −1.020 for the plain
  mean. This is the operation's own correction, the same one that made "average first, compose after" fail in example A.
- **Churn at every scale settles slower (panel e).** With a power spectrum ∝ q^−b, the spread falls like
  L^−0.50, L^−0.26 and L^−0.15 for b = 0, 0.5 and 0.8 (expected −0.50, −0.25, −0.10), and only L^−0.06 for b = 1.2,
  where the biggest eddies never average out within the box.
- **Walls (panel f).** As the flow nears the slowest local sound (0.385 on this line), the plain average drifts (5%
  off at flow 0.38), and past it local walls open: pockets sound can't leave upstream, where no smooth dial exists.

**Does it make the lens usable for a churning dial? Yes,** for churn whose correlations die off: it settles at a known
rate, and the lens says which smooth dial to use and from what distance. **Where it stops:** churn with structure at
every scale (b ≥ 1) does not settle, and any flow that reaches the slowest local sound breaks smooth space. With
churn that has no floor on the sound speed (as here), a long enough line always holds a slow enough spot, so at any
flow smooth space holds only up to some length.

## Where it fails

- Swirl: layer 2 is exact only with no swirl. This is the known wall of the Cole–Hopf move, and layer 3 is the
  attempt to get past it.
- Layer 1 is exact when the summed φ is Gaussian; otherwise `average` keeps only the first two terms.
- The wall: anything at or past −1/k has no lift, so the lens can't see it.
- Swirl: layer 3 carries it, but its run step is many-body vortex motion, not linear, and has no viscosity.
- Churning dial: no smooth dial for churn with structure at every scale (b ≥ 1), or once the flow reaches the slowest local sound.
- Layers 1 and 2 use periodic boxes and spectral derivatives; layer 3 the open plane (or one direction repeating).

## Assumptions

- Periodic domain, smooth fields, spectral derivatives (numerical checks only, no Lean proofs).
- Layer 2 assumes Burgers-type flow (u_t + λ u·∇u = ν∇²u + ∇F) with constant viscosity, and potential stirring.
- Example A's setting is Gaussian in the lens coordinate; Test 3 on the fluid page also tried Gaussian-in-raw-form.
- Layer 3: 2D only; vortices are Gaussian blobs; the blur width was picked from a small sweep; the run step is inviscid.
- Layer 4: 1D travel along a line, lognormal sound speed, uniform flow; the 2D panels are a picture only.

## Known vs new

| Piece | Status | Source |
|---|---|---|
| ln(1 + k·a)/k turns the operation into a sum | known | Jacobson 1945 (adjoint group); the repo's lift ℓₖ |
| Averaging products of random factors from cumulants | known | R. Kubo, J. Phys. Soc. Japan 17, 1100 (1962) |
| The log move linearises Burgers (any dimension, no swirl) | known | E. Hopf 1950; J. D. Cole 1951 |
| Helmholtz split into swirl-free and swirl parts | known | Helmholtz 1858 |
| Swirl as many point vortices; blurred vortex blobs; periodic regularised kernel | known | Rosenhead 1931; A. J. Chorin, J. Fluid Mech. 57, 785 (1973); A. Leonard, J. Comput. Phys. 37, 289 (1980); R. Krasny, J. Fluid Mech. 167, 65 (1986) |
| Swirl comes in 2π quanta in a superfluid; vortex density = vorticity / quantum | known | L. Onsager, Nuovo Cimento 6 suppl. 2, 279 (1949); R. P. Feynman, Prog. Low Temp. Phys. 1, 17 (1955) |
| Even (low-discrepancy) placement beats random sampling | known | quasi-Monte Carlo, H. Niederreiter (1992); additive recurrence from the plastic number, M. Roberts (2018) |
| Spacetime foam | known, speculative | J. A. Wheeler, Ann. Phys. 2, 604 (1957) |
| Averages over correlated noise settle like 1/√L, slower with long-range correlations | known | central limit theorem; B. Mandelbrot and J. Van Ness, SIAM Rev. 10, 422 (1968) |
| Waves in a random medium; travel time from the average slowness | known | S. M. Rytov, Yu. A. Kravtsov, V. I. Tatarskii, Principles of Statistical Radiophysics (Springer, 1987–89) |
| All of these packaged as one tool with one dial and three verbs (into, run, out_of), with checks that name where each layer stops (the wall, swirl, local walls); the smooth dial read off the lift's average | new as a tool; no new mathematics | this page |

## Files

- `fluid_lens.py`: the module, four layers, numpy only.
- `checks.py` → `checks_output.txt`: seven light unit tests, under a second; run by CI on every push
  (tools/checks_framework.txt).
- `examples.py`, `examples_swirl.py`, `examples_churn.py` → `examples_results.json`, `swirl_results.json`,
  `churn_results.json` and the pictures in `figures/` (except example 2's, which `figures_swirl.py` draws after
  `examples_swirl.py`). Each runs in a few seconds; they are research checks (tools/extra_checks.txt), run by hand.
  `swirl_pictures.npz` is regenerated by `examples_swirl.py` and is not kept in the repo.

Run them through the repo's runner, e.g. `python3 tools/run_checks.py topics/5__fields/5_3_2__fluid-lens/checks.py`.
