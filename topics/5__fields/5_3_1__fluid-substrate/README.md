# Spacetime as a turbulent fluid the operation works on (Nov 29, 2026)

**Tree [5.3.1-S](../../../docs/TREE.md)** · solid · 5 Fields, matter, heat, flow › 5.3 Fluids and vortices

The question: can spacetime, the environment for these calculations, be treated as a fluid, so that the fluid itself
becomes the substrate for calculations to sit on top of? And not only a fluid but a turbulent one, so that regular
calculations can stay simple because the turbulence is part of the context or environment. The aim is to give the core
operation something actually new: not only a new lens, but one through which much of mathematics could be made
simpler.

Status: settled, not an open lead. Three rounds, all reproducing known results; the credits are in each round's
known-versus-new table. What is ours is the one-dial reading: at its real setting the dial is the Cole–Hopf trick, and
at its imaginary setting it is a superfluid whose vortex tangles, blurred, flow like an ordinary fluid. The lead named
at the end of round 1 (stretching Cole–Hopf) closed in round 2, and round 3 found nothing beyond known quantum
turbulence.

## The result in plain words

1. **The operation on a flow gives a sonic black hole (Test 2, passes).** Make the dial a field, k(x) = −1/(local sound
   speed), and let the flow speed be the element. The sonic horizon is exactly where the flow speed reaches the operation's
   special point −1/k. Composing the wave's redshift step by step along a sound ray with the operation (k = 1) grows at the
   rate κ = c · |slope of the lift 1 + k·v| at the horizon, which is the textbook surface gravity, and gives the
   Hawking temperature κ/2π. Matches to 9 digits. This reproduces known physics (Unruh 1981, Visser 1998); it
   predicts nothing new.
2. **A turbulent setting does keep the operation's calculations simple, for things that compose by the operation (Test 3,
   holds narrowly).** Push a quantity that composes by the operation (a redshift, a Doppler or growth factor) through 40,000
   random, correlated flows. Averaging in raw form needs 2^N − 1 terms; averaging first and composing after is wrong by
   78%, because the operation's own "Reynolds stress" k·Cov(a, b) is dropped. In the operation's own coordinate φ = ln(1 + k·a)/k
   the composition is a plain sum, the Reynolds stress is exactly zero whatever the correlations, and the whole
   turbulent background shrinks to two numbers (a mean and one correlation sum). That one closed formula matches the
   truth within sampling noise (1.3% and 2.6%). Folding the turbulence into a single renormalised element and running
   the bare law on top gets within 13 to 14% at this length, closing as paths get longer.
3. **Where it stops.** This works because the operation's nonlinearity (k·ab) can be undone by a log. Navier–Stokes' own
   nonlinearity (u·∇u) cannot, in general; averaging it adds unknown terms (the closure problem). So this round does
   not yet show "turbulent fluid makes all calculations simpler". It shows it for the operation's own kind of calculation.

**Is it a lead worth following? Yes, one specific one.** The log move that turns the operation into addition is the same
move as the Cole–Hopf transform, which turns Burgers' equation (Navier–Stokes' one-dimensional cousin) into the plain
heat equation, even with random forcing. If the dial can stretch that move to more of fluid dynamics than Cole–Hopf
reaches, that is real meat on the bone. If it can't, the obstruction (vorticity, which Cole–Hopf can't carry) will
show exactly where. Either way it is a sharp test.

## Known versus new

![Known vs new](figures/fig1-known-vs-new.png)

| Idea | Status | Sources |
|---|---|---|
| Sound in a moving fluid moves on a curved "acoustic metric"; sonic horizons | known | W. G. Unruh, "Experimental black-hole evaporation?", PRL 46, 1351 (1981); M. Visser, "Acoustic black holes", CQG 15, 1767 (1998), arXiv:gr-qc/9712010; Barceló, Liberati, Visser, "Analogue Gravity", Living Rev. Relativ. 8, 12 (2005; updated 14, 3, 2011) |
| Analogue Hawking radiation measured | known | Weinfurtner et al., PRL 106, 021302 (2011); J. Steinhauer, Nature Physics 12, 959 (2016); Muñoz de Nova et al., Nature 569, 688 (2019) |
| Vacuum as a superfluid; gravity and particles emerge | known, speculative | G. E. Volovik, *The Universe in a Helium Droplet* (Oxford, 2003); Berezhiani and Khoury, PRD 92, 103510 (2015) |
| Einstein's equations reduce to Navier–Stokes | known | Bhattacharyya, Hubeny, Minwalla, Rangamani, JHEP 02 (2008) 045, arXiv:0712.2456; Bredberg, Keeler, Lysov, Strominger, JHEP 07 (2012) 146, arXiv:1101.2451 |
| Spacetime itself can go turbulent | known | Adams, Chesler, Liu, PRL 112, 151602 (2014); Yang, Zimmerman, Lehner, PRL 114, 081101 (2015) |
| Gravity as a fluid's equation of state | known | T. Jacobson, PRL 75, 1260 (1995); E. Verlinde, JHEP 04 (2011) 029 |
| Turbulence folded into the background as effective numbers | known | Boussinesq (1877) eddy viscosity; O. Reynolds, Phil. Trans. A 186, 123 (1895); R. H. Kraichnan, Phys. Fluids 11, 945 (1968) |
| Averaging turbulence usually adds unknown terms | known (closure problem) | Reynolds 1895; Falkovich, Gawędzki, Vergassola, Rev. Mod. Phys. 73, 913 (2001) |
| Velocity addition is the operation; speed limit at −1/k | already in the repo | `time-study/tilt` (K28, U14); acoustic metric as the river in `gravity-from-theory/spinning-river`; Unruh T as the operation's flow in `gr-bridges` (J2) |
| Dial as a field k(x) = −1/c(x); horizon where flow hits −1/k; κ = c·|d(1 + k·v)/dx| | new reading (this round) | Test 2 |
| The operation commutes with averaging over a correlated background in its log coordinate | known math (cumulant expansion of products of random factors, R. Kubo, J. Phys. Soc. Japan 17, 1100, 1962), our framing | Test 3 |
| Cole–Hopf linearises Burgers | known | E. Hopf, Comm. Pure Appl. Math. 3, 201 (1950); J. D. Cole, Q. Appl. Math. 9, 225 (1951) |

Honest summary of what is ours: the idea of spacetime as a fluid substrate is well established in physics. The idea
that a turbulent background can be folded into a few effective numbers is old (eddy viscosity), and so is the warning
that this usually fails (closure). What is ours is the specific reading through the operation: the dial as a field, the
horizon as −1/k, and the operation's log coordinate as the place where turbulence drops out.

## Test 2: the operation on a flowing fluid

![Sonic horizon](figures/fig2-sonic-horizon.png)

Setup ([`check_horizon.py`](check_horizon.py)): a 1D flow that speeds up through a throat, v(x) = 0.95 + 0.4·tanh(x/1.5),
and a sound speed that also varies, c(x) = 1 − 0.1·tanh(x), so the dial is a genuine field.

- Dial field k(x) = −1/c(x). Upstream sound moves in the lab at v − c = −c·(1 + k·v), so it stands still where the
  lift 1 + k·v is zero, that is where v = −1/k. The acoustic metric's g_tt vanishes at the same place: all three
  agree at x = 0.13687.
- κ from the axioms: c·|d(1 + k·v)/dx| = 0.3626084683. Textbook: |d(v − c)/dx| = 0.3626084683.
- Along an upstream ray (Hamilton's equations), the wave's per-step redshifts composed with the operation at k = 1 grow at
  0.3626084696, and the composed chain equals the direct frequency ratio to 2×10⁻¹⁴.
- Hawking temperature T = κ/2π = 0.0577 (ħ = k_B = 1). That the exponential chain is thermal is already shown in
  `gr-bridges` (J2), so it isn't redone here.

## Test 3: turbulence as the setting

![Turbulent setting](figures/fig3-turbulent-setting.png)

Setup ([`check_turbulence.py`](check_turbulence.py)): N = 400 steps along a ray, each step an element of the operation (k = 1)
driven by a random velocity gradient that is correlated over about 30 steps (Ornstein–Uhlenbeck, like real eddies,
not white noise). Two versions: Gaussian in the operation's coordinate, and Gaussian in raw form (so the operation's coordinate is
not handed the answer).

| At N = 400 | Gaussian in law coordinate | Gaussian in raw form |
|---|---|---|
| Truth (40,000 flows) | 5.649 | 5.476 |
| Law's coordinate, one closed formula | 5.725 (1.3%) | 5.616 (2.6%) |
| Turbulence folded into one element, bare law on top | 6.358 (12.5%) | 6.240 (13.9%) |
| Average first, then compose | 1.261 (78% off) | 1.224 (78% off) |

The operation's "Reynolds stress" for one pair of steps, ⟨a∘b⟩ − ā∘b̄, equals k·Cov(a, b) to machine precision; in the operation's
coordinate the same quantity is identically zero. Sampling error on the truth is about 1.4%.

## Next test (run in round 2)

**The dial and Cole–Hopf.** Write Burgers' equation with random forcing (a turbulent 1D fluid) in the operation's coordinate
and check that it is the Cole–Hopf linearisation. Then ask whether a dial value other than the Cole–Hopf one reaches
equations Cole–Hopf can't, and in 2D find exactly where vorticity breaks it. This is a medium-sized numerical test
(a 1D solver, then a 2D check).

## Files

- `check_horizon.py`, `horizon_results.json`, `horizon_ray.npz`: Test 2.
- `check_turbulence.py`, `turbulence_results.json`: Test 3.
- `check_colehopf_1d.py`, `check_colehopf_2d.py`, `colehopf_*_results.json`: round 2. `check_quantum_turbulence.py`, `quantum_turbulence_results.json`: round 3.
- `checks_output.txt`: the runs. `figures.py`, `figures_colehopf.py`, `figures_qt.py` → `figures/`. The `.npz` files are regenerated by the checks and are not kept in the repo.

---

# Round 2: does the dial take Cole–Hopf past Burgers? (Nov 29, 2026)

This test could be the first piece of the work that is the project's own mathematics rather than an organization of
known results, though it may turn out to be an independent rediscovery. So this section is careful about what is
known.

## The result in plain words

**The operation's log move is exactly Cole–Hopf, and it can't be stretched to real fluids with swirl while staying
linear.** In one dimension, and in any flow with no swirl, the operation turns the fluid equation into the plain heat
equation at one dial setting, k* = −(nonlinearity)/(2 × viscosity), and random stirring then averages out exactly.
Swirl (vorticity) is the wall: a single real lift can never carry any. Turning the dial imaginary gives a superfluid,
where swirl comes only in whole 2π vortices. Smooth swirl needs two lifts, and then the motion is no longer linear.
Incompressible Navier–Stokes without swirl is only trivial potential flow, so all of real turbulence lives behind that
wall.

**Is it a lead worth following?** The Cole–Hopf stretch closes as a lead: every piece is in print, and the place it
stops is the known one. One thread is worth a look: with the dial turned to i, the setting becomes a superfluid whose
swirl is quantised in steps of 2π, the same 2π as the dial's rotation period in `gr-bridges` (J2). Classical
turbulence is known to emerge from tangles of such quantised vortices (quantum turbulence). That is a concrete,
testable version of "spacetime as a turbulent fluid substrate", and it ties to the existing spin-i and why-i work.
It is a bridge to known physics, not yet anything new.

## Known versus new

| Piece | Status | Source |
|---|---|---|
| Burgers becomes the heat equation by a log move | known | Hopf 1950; Cole 1951 |
| With random forcing it becomes a linear heat equation with random growth (KPZ, directed polymer) | known | Kardar, Parisi, Zhang, PRL 56, 889 (1986); Bertini and Giacomin, Comm. Math. Phys. 183, 571 (1997) |
| Works in any dimension for swirl-free flow only | known | standard (multi-dimensional Cole–Hopf) |
| Imaginary "viscosity" turns it into Schrödinger; fluid swirl only at zeros, quantised | known | E. Madelung, Z. Phys. 40, 322 (1927); Onsager 1949; R. P. Feynman, Prog. Low Temp. Phys. 1, 17 (1955) |
| Smooth swirl from two potentials; two-component wave functions for real fluids | known | Clebsch 1859; Chern, Knöppel, Pinkall, Schröder, Weißmann, "Schrödinger's Smoke", ACM Trans. Graph. 35(4) (2016) |
| Classical turbulence from tangles of quantised vortices | known | Vinen 1957; Barenghi, Skrbek, Sreenivasan, PNAS 111 suppl. 1, 4647 (2014) |
| All of the above as settings of one dial: k* = −λ/(2ν) real gives Cole–Hopf, imaginary gives the superfluid, and the operation's −1/k point is the viscous scale 2ν/λ | our framing, nothing new predicted | this round |

## The checks

![1D](figures/fig4-colehopf-1d.png)

[`check_colehopf_1d.py`](check_colehopf_1d.py): forced viscous Burgers (ν = 0.05) solved directly matches the operation route
(heat equation on the lift θ = e^{k*ψ}, then back) to 2.3×10⁻⁵ while a shock forms. A sweep of the dial shows the
leftover nonlinearity −(λ/2)k − νk² is zero only at k* = −10 = −λ/(2ν) (and trivially at k = 0). With white-in-time
random stirring, the average of 2,000 lifts matches e^{k²σ²t/2} × (heat flow of the start) within sampling noise
(1.8% gap, 2.1% noise).

![2D](figures/fig5-colehopf-2d-swirl.png)

[`check_colehopf_2d.py`](check_colehopf_2d.py): 2D Burgers (ν = 0.1, 64², to t = 0.8). Without swirl the operation route
matches to 6×10⁻⁵. With swirl added it is off by 0.49 (rms) and stays off, because its own swirl is zero to 3×10⁻¹⁴,
while the true flow keeps rms vorticity 0.68. Imaginary dial: four zeros, each with circulation exactly ±1 × 2π, and
zero circulation on a loop with no zero. Two lifts (α∇β) draw a smooth vortex with peak vorticity 4, but α and β then
move by transport, which is not linear.

## Next test (run in round 3)

Quantum turbulence through the dial: put many i-dial vortices in a box (the Gross–Pitaevskii equation, the superfluid
version of the operation's lift), let them tangle, and check whether averaging them gives classical-looking turbulence with
an effective viscosity set by the dial. Medium to heavy run.

---

# Round 3: do tangled 2π vortices average into ordinary flow? (Nov 29, 2026)

Next, the turbulence test.

## The result in plain words

**Partly.** Blurred over a few vortex spacings, a superfluid's 2π vortices do move like an ordinary fluid for about
one turn of the flow: two clusters drift together and merge, as two ordinary swirls do. Matched against an ordinary
fluid, the blurred tangle scores 0.91 after the first stretch, against 0.83 if nothing had moved at all. Later the two
drift apart (0.67 to 0.70, against 0.35 for nothing moving): the vortices stay clumped and a few wander off alone,
while the ordinary fluid smears into a band. The best-matching ordinary fluid has a small viscosity, about
0.2 = 0.03 × 2π (one vortex's circulation), and zero viscosity is clearly worse, but the best value is
poorly pinned (anything from 0.2 to 2.5 does about as well late on). With only 10 vortices per cluster the averaging
is coarse; more vortices would sharpen it, at a much higher cost.

**Is it a lead worth following?** Not as new math. This is the known picture of quantum turbulence (classical-looking
flow from many quantised vortices, with a small effective viscosity of order 0.01 to 0.1 × the circulation in
experiments and simulations), and the run reproduces it roughly. What it adds to the theory is a clean story, not a
prediction: one dial whose real setting is the Cole–Hopf trick (round 2) and whose imaginary setting is a superfluid
that, blurred, behaves like an ordinary fluid with a small viscosity. That makes "spacetime as a turbulent fluid
substrate" concrete, but the fluid substrate has not yet given the operation anything that isn't already in print. A bigger
tangle would only firm up a known result, so I wouldn't spend heavy runs on it unless a pretty demonstration is wanted.

## Known versus new

| Piece | Status | Source |
|---|---|---|
| Superfluid vortices are quantised; the superfluid is the Gross–Pitaevskii (nonlinear Schrödinger) wave | known | Onsager 1949; Feynman 1955; Gross 1961; Pitaevskii 1961 |
| Many quantised vortices, coarse-grained, behave like a classical fluid; effective viscosity ν′ | known | W. F. Vinen, Proc. R. Soc. A 240, 114 (1957); Barenghi, Skrbek, Sreenivasan, PNAS 111 suppl. 1, 4647 (2014); Walmsley and Golov, PRL 100, 245301 (2008) |
| Same-sign vortex clusters in 2D superfluids merge and form big clusters (Onsager vortices) | known | Gauthier et al., Science 364, 1264 (2019); Johnstone et al., Science 364, 1267 (2019) |
| That superfluid as the operation's lift at the imaginary dial | our framing, nothing new predicted | rounds 2 and 3 |

## The check

![Quantum turbulence](figures/fig6-quantum-turbulence.png)

[`check_quantum_turbulence.py`](check_quantum_turbulence.py): Gross–Pitaevskii in a 192 × 192 periodic box (256² grid,
units of the vortex core size and sound speed), split-step, to t = 1200. Two clusters of 10 same-sign vortices
(radius 25, centres 65 apart, so the flow at their edge is 0.4 of sound speed) balanced by two opposite clusters.
A first try with tighter clusters spun faster than sound and made new vortices (68 from 24), so it was discarded.
In the kept run the count went 40 → 42 (one pair born early from the starting sound) and then held. The ordinary
fluid is 2D Navier–Stokes on a 128² grid, started from the half-blurred vortex field; its output gets the other half
of the blur, so both sides pass through the same coarse-graining.

| Viscosity of ordinary fluid | match at t = 300 | t = 600 | t = 900 | t = 1200 |
|---|---|---|---|---|
| 0 | 0.89 | 0.79 | 0.62 | 0.53 |
| 0.2 | 0.91 | 0.80 | 0.70 | 0.67 |
| 0.6 | 0.91 | 0.78 | 0.70 | 0.70 |
| 1.2 | 0.89 | 0.77 | 0.69 | 0.68 |
| 2.5 | 0.86 | 0.75 | 0.70 | 0.70 |
| nothing moves (baseline) | 0.83 | 0.60 | 0.42 | 0.35 |

## Where the fluid-substrate direction stands

1. The operation on a flow reproduces sonic black holes (known physics, new reading).
2. A turbulent setting keeps the operation simple for things that compose by the operation (known math, our lens).
3. The operation's log move is Cole–Hopf, at dial −(nonlinearity)/(2 × viscosity); swirl is the wall (known).
4. The imaginary dial is a superfluid whose vortex tangles, blurred, act like an ordinary fluid with a small
   viscosity (known, reproduced roughly).

All four hang together as one dial story. None yet gives the operation a result that isn't already in print.
