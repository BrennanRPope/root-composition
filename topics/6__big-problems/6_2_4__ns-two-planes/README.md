# Navier–Stokes as two crossing flat flows (round 2: three perpendicular planes; round 3: how fast two planes feed each other; round 4: a 3D view of a 4D flow; round 5: a blow-up hunt; round 6: with a wall; round 7: viscosity and a sticky wall; round 8: the known Navier–Stokes candidate; round 9: parallel planes pushed together, the sheet as a plane-by-plane video, and a dial from plane to volume; round 10: Miller's proved blow-up as the far end of a map)

**Tree [6.2.4-O](../../../docs/TREE.md)** · open · 6 Big open problems › 6.2 Navier-Stokes

> **Names:** some words or symbols on this page (twist) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**Nov 27 2026.** Part of Fused Hyperoperation Algebra. The starting idea: Navier–Stokes might really be 2D, with the flows
living on two intersecting planes; the stable vortex stretching found in the Klein bottle work, and the idea that reality
itself is twisted, point the same way. Round 2 (section 8): might it be three orthogonal planes? Round 3 (section 9): is
there a limit on how fast two planes can feed each other's spin? Round 4 (section 10): could a limit come from seeing only a
cross section of the real three-dimensional behaviour, that is, is a 3D view of a 4D flow limited? Round 5 (section 11): look
for a counterexample where the flow clearly blows up in certain situations, with a dial from gravity's collapse to real
flow. Round 6 (section 12): a solver with a wall, to try the one setup where Euler blow-up is proved, with the same dial.
Round 7 (section 13): put the viscosity on the sticky wall, to look further into the "nothing in the box" result, then turn
the dial of stickiness lower and lower. Round 8 (section 14): would our box test catch the known Navier–Stokes candidate?
Round 9 (section 15): two parallel planes with the same starting conditions, pushed closer and closer together and talking
to each other via composition. Section 16: the problem set up like a 3D video, watching how fast neighbouring planes twist
apart. Section 17: a dial that makes a plane fractionally turn into a volume, using the fractional hyperoperation ladder,
with a line from the plane shown passing smoothly from 2D to 3D. Section 18: what to try next if it had to be something
never tried before; the answer was to check whether Miller's proved blow-up fits our solver, and to build it.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **74 of 74 pass** (seconds; reads the run files). Exact algebra:
[`algebra.py`](algebra.py) (sympy). Runs: [`twoplanes.py`](twoplanes.py) (solver, with the k setting on the crossing),
[`batch1.sh`](batch1.sh), [`batch2.sh`](batch2.sh), [`batch3.sh`](batch3.sh), [`klein_planes.py`](klein_planes.py) (Klein pair),
[`twist_sectors.py`](twist_sectors.py). Round 2: [`algebra3.py`](algebra3.py) (exact three-plane algebra),
[`threeplanes.py`](threeplanes.py) (solver with the 27 plane-by-plane stretching terms), [`batch4.sh`](batch4.sh). Round 3: [`feed.py`](feed.py) (search for the fastest-growing flow),
[`batch5.sh`](batch5.sh), [`batch6.sh`](batch6.sh), [`feed_summary.json`](feed_summary.json). Round 4: [`feedd.py`](feedd.py) (the same search in any
number of dimensions), [`batch7.sh`](batch7.sh), [`drain.py`](drain.py) (hidden 4th-direction motion), [`feedd_summary.json`](feedd_summary.json). Round 5:
[`hunt.py`](hunt.py) and [`hunt2.py`](hunt2.py) (solvers with the push-back dial), [`hunt_an.py`](hunt_an.py) (analysis), [`batch8.sh`](batch8.sh), [`batch10.sh`](batch10.sh),
[`hunt_summary.json`](hunt_summary.json). Round 6: [`wall.py`](wall.py) (cylinder with a wall), [`wall_dial.py`](wall_dial.py) (the dial there),
[`wall_an.py`](wall_an.py), [`batch11.sh`](batch11.sh), [`batch12.sh`](batch12.sh), [`batch13.sh`](batch13.sh), [`wall_summary.json`](wall_summary.json). Round 7:
[`wall_visc.py`](wall_visc.py) (viscosity and a stickiness setting), [`visc_an.py`](visc_an.py), [`batch14.sh`](batch14.sh), [`batch15.sh`](batch15.sh), [`visc_summary.json`](visc_summary.json). Round 8:
[`wall_visc.py`](wall_visc.py) with the `hou` start, [`batch16.sh`](batch16.sh), [`hou_summary.json`](hou_summary.json). Round 9:
[`layers.py`](layers.py) (parallel planes with the k setting on how they talk), [`batch17.sh`](batch17.sh), [`layers_summary.json`](layers_summary.json), [`batch18.sh`](batch18.sh) and [`video_summary.json`](video_summary.json) (the video and the twist), [`batch19.sh`](batch19.sh), [`dim_figs.py`](dim_figs.py) and [`dim_summary.json`](dim_summary.json) (the dimension dial). Round 10: [`miller.py`](miller.py) (Miller's restricted Euler: exact shell equations and our grid run), [`batch20.sh`](batch20.sh), [`miller_figs.py`](miller_figs.py), [`miller_summary.json`](miller_summary.json).
Pictures: [`figures.py`](figures.py), [`figures3.py`](figures3.py), [`feed_figs.py`](feed_figs.py), [`feedd_figs.py`](feedd_figs.py), [`hunt_figs.py`](hunt_figs.py), [`wall_figs.py`](wall_figs.py), [`visc_figs.py`](visc_figs.py), [`hou_figs.py`](hou_figs.py), [`layers_figs.py`](layers_figs.py), [`video_figs.py`](video_figs.py) → [`figures/`](figures/).
Everything is known mathematics unless marked **ours**; the "ours" items are readings, exact identities and runs, not
theorems about blow-up.

## The result in plain words

**Half of the idea is exactly true, and the other half is where all of 3D's difficulty lives.**

- **True, exactly:** every 3D flow in the periodic box is two flat flows on crossing planes, plus one plain 2D flow on
  the third plane. Here "flat flow" means the fluid moves only within the plane's direction, layer by layer
  (section 1). So 3D velocity really is two planes' worth of 2D motion.
- **The catch:** a flat flow that is the *same* on every layer is true 2D and stays smooth (proved). Two of those on
  crossing planes do not stay that way. The only thing they add to each other is one **crossing term**, and it lives
  entirely on the line where the planes meet (figure 1). All vortex stretching, the thing that could make 3D blow up,
  is that crossing term. It also makes brand-new spin along the shared line, which neither plane had.
- **Dial (ours):** putting k on the crossing (a ∘ₖ b = a + b + k·ab applied to the two flows) gives a family that
  keeps energy exact. At k = 0 the planes stay flat and spin never grows; growth rises smoothly with k (figure 4).
- **Runs (ours):** started as two crossing 2D flows, the 3D flow grows its total spin by 1.2–1.9× where each 2D flow
  alone only decays, and within one or two turnovers 53–75% of the energy has left the two planes (figure 3).
- **The twist (ours):** a quarter turn about the shared line, with a quarter shift along it, carries any flat flow on
  one plane onto a flat flow on the crossing plane. It is the only turning twist that makes exactly two planes, and
  they come out perpendicular. So "reality is twisted" and "two crossing planes" are the same picture: the two-planes
  flows are exactly the flows that live on the quarter-turn space (Conway–Rossetti's *tetracosm*, one of the ten
  flat 3D spaces). Over 9 seeds the twist trims the growth by only 3% on average (lower in 6 of 9, higher in 3), so
  it does **not** tame the crossing.
- **Round 2, three planes (section 8):** any 3D flow is exactly three flat flows on three perpendicular planes, with
  no plane singled out. A plane never stretches its own spin, so all stretching sits on the three crossing lines. In
  the runs every plane takes its full third, three planes grow more than two (2.1–2.3× vs 1.6–1.9×), the twist still
  does not help, and no flat twist of the cube cycles the three planes.
- **Round 3, a limit on two planes feeding each other (section 9):** there is none. The flow that grows total spin
  fastest at an instant is itself a two-plane flow (two colliding vortex rings, with no spin along their shared axis),
  so two planes can feed each other as fast as any 3D flow can grow. This route to a proof is closed.
- **Round 4, a 3D view of a 4D flow (section 10):** no limit comes from there either. In 4D the worst case is worse:
  the fastest possible growth roughly doubles every time the grid allows smaller swirls, so there is no finite worst
  case, while in 3D it settles. Hidden motion along the 4th direction can make the 3D view stop growing (4% as much
  hidden spin is enough), but the total then grows faster. It moves spin out of sight; it doesn't limit it.
- **Round 5, the blow-up hunt (section 11):** a dial runs from pressureless dust (gravity's collapse model, which
  folds at a known time) to real flow. With no push-back, finer grids close in on the exact blow-up time. As push-back
  rises the closing-in fades, and in real flow it is gone on both starts we can resolve. No counterexample, and the
  route gravity takes (folding) is closed by incompressibility. Any blow-up would have to come from stretching.
- **Round 6, with a wall (section 12):** in the one setup where Euler blow-up is proved (a cylinder with a wall, Luo
  and Hou's start), the same tests find it clearly. Finer grids close in, the singularity's distance plunges like a power
  of the time left, and the fit lands within 2% of the known time. The dial doesn't remove it: every setting blows up,
  and push-back only delays it. The wall gives the flow something to pile up against, and that is what the box lacks.
- **Round 7, viscosity and a sticky wall (section 13):** a sticky wall stops that blow-up. The peak spin grows only 3–5
  times, long past the time Euler blows up, and the finest grid follows it the whole way. Turning the stickiness down
  switches the growth back on; on a perfectly slippery wall with viscosity 0.001 it grows about 30 times and levels off.
  The blow-up needs the fluid to slide along a curved surface. The box's only slippery surfaces are flat mirror planes.
- **Round 8, the known Navier–Stokes candidate (section 14):** with a sticky wall far away and the spin running into the
  axis (Hou 2021), our box test flags it: finer grids close in, on a time near where Hou's own runs stopped. So the test
  that found nothing in the box does catch this kind of candidate, at grids like the box's. That makes "nothing in the
  box" firmer.
- **Round 9, parallel planes pushed together (section 15):** identical planes pushed together merge into one plane and
  grow like one plane. Mirror-image planes leave a thin sheet that spins one way on top and the other way below. At zero
  gap it is a well-behaved flow, and it grows fastest of all (×2.9 by t = 2 on the finer grid, against ×2.0 for one
  plane). Talking through composition matters only when planes are close, and there it is required: close mirror planes
  that ignore each other stop adding up to a real flow.
- **Section 16, the sheet as a plane-by-plane video:** in the sheet, neighbouring planes keep twisting apart until, by
  t ≈ 1.5, the spin direction flips completely from one grid plane to the next, more than the grid can show. That
  twist is exactly what a known theorem (Constantin–Fefferman) needs kept bounded. One plane alone keeps it level.
- **Section 17, a dial from plane to volume:** a dimension dial D keeps fewer and fewer of the flow's
  out-of-plane modes as it turns from 3 down to 2 (Frisch and others' "decimation"). Turning it up from 2, the sheet
  fills in smoothly from flat to 3D, with no sudden switch. Up to about D = 2.25 it acts like a flat flow (no growth);
  the growth and the twist pick up steadily and fastest near 3, and only at D = 2.75 and 3 does the twist outrun the grid.
- **Section 18, Miller's proved blow-up as the far end of a map:** Miller (2023) proved that Euler blows up if only a
  thin chain of waves is kept. We rebuilt it two ways: his shell equations, worked out here from the waves, and his flow on
  our grid. They agree. The blow-up is at t ≈ 2.06 in our units, but our grids hold only 4 to 6 of the layers it needs,
  so the far end of the map has to be done with the shell equations, not the grid.
- **Klein link:** the Klein antiparallel pair is one flat flow (the straight pair) plus a bend, and all its stretching
  comes from the bend crossing the flat part (figure 6). What settled there was the **total** spin across grids, never
  the peak.

## What this contributes, graded two ways

| | Verdict | Why |
|---|---|---|
| Worth following? | **Yes, as a lens.** It puts the whole 3D difficulty in one exact place: the crossing term on the shared line. | The split is exact, the crossing term is short and exact, and the twist gives the two-plane flows a home of their own. |
| Could it reach a proof? | **Not as it stands.** The crossing does not stay small in any run, and no setting short of switching it off keeps it bounded. | A proof would need a bound on the crossing that the runs do not show. Section 6 says what would make it a lead. |

## 1. The split is exact (fundamental, checked)

![two planes](figures/fig1-two-planes-and-the-crossing-term.png)

*Figure 1. Flat flow A on the xy-plane (spin points along z), flat flow B on the yz-plane (spin along x). They meet on
the y line. The box on the right lists what the algebra proves.*

Check A6 (numeric, exact to rounding): any incompressible velocity field in the periodic box splits as

  u = (layered flow in the xy-plane) + (layered flow in the yz-plane) + (plain 2D flow in the xz-plane).

The third piece is the y-average's motion in the xz-plane (9% of the energy for a random field). "Layered" means the
velocity lies in the plane but may change from layer to layer. This is the axial gauge of the vector potential (one of
its three components set to zero), known in substance; the two-planes reading is ours.

A *strict* flat flow is the same on every layer: true 2D. Two strict flat flows are functions of two variables each,
so they cover only a thin slice of all 3D flows. The interesting question is what happens when you start from two
strict ones.

## 2. The crossing term (exact, ours as a statement)

With A on the xy-plane and B on the yz-plane (sympy, checks A2–A4):

- A alone and B alone have **no** stretching (true 2D).
- Together, the only new piece of the motion is

  **crossing = (A's speed along the shared line) × (how B changes along the line) + (B's speed along the line) × (how A changes along the line).**

  Nothing else from either plane enters.
- All stretching is crossing: B's spin is stretched by A's strain, A's spin by B's, and both are tilted onto the
  shared line, where there was no spin at the start.
- The crossing is a harmless pressure push only when **both** flows are flat along the shared line, which makes them
  parallel shears and the whole flow one-directional. Otherwise it spins the fluid out of both planes.
- Layered flows can cross exactly: two waves of the ABC flow, one on each plane, are an exact solution (A5; Beltrami,
  known).

![wavenumber planes](figures/fig2-two-planes-in-wavenumber-space.png)

*Figure 2. In wavenumbers the two flat flows are two planes that share the ky axis. Three waves that interact all inside
one plane stay there (that is why 2D closes). A wave from each plane makes a third wave off both planes: that is the
crossing, seen as a triad.*

## 3. Does the crossing stay tame? (runs, ours)

![tame](figures/fig3-does-the-crossing-stay-tame.png)

*Figure 3. Two random 2D flows on crossing planes, run as full 3D Navier–Stokes on 64³. Top: total spin relative to the
start. Dashed grey: a flat flow alone, which only decays. Bottom: share of energy no longer in the two planes.*

| viscosity | peak total spin / start (3 seeds) | peak spin from ~6.7 | energy off the planes at t = 8 |
|---|---|---|---|
| 0.01, twisted | 1.04, 1.21, 1.26 | 11.1, 10.0, 15.4 | 64–72% |
| 0.01, untwisted | 1.16, 1.23, 1.23 | 14.5, 14.0, 13.9 | 53–65% |
| 0.005, twisted | 1.65, 1.75, 1.86 | 17.9, 16.9, 21.3 | 73–75% |
| 0.005, untwisted | 1.88, 1.84, 1.93 | 21.4, 19.2, 21.7 | 67–74% |

Six more seeds at viscosity 0.005 (`batch3.sh`, to t = 4): twisted 1.90× on average, untwisted 1.96×; the twisted run is lower
in 6 of 9 pairs (check NS5).

At the peak, spin along the shared line holds 24–35% of the total, close to the third it would have if the flow had
forgotten its planes entirely. The 64³ and 96³ grids agree on the peak total spin to 0.1% (figure 7), so these runs are
resolved; with ordinary viscosity nothing here comes near blow-up.

![where](figures/fig5-where-the-planes-interact.png)

*Figure 5. A slice across the shared line. At the start the spin is a plaid: stripes from plane A one way, stripes from
plane B the other. The new spin along the shared line (bottom) is born where the stripes cross and is pulled into thin
sheets.*

## 4. The k setting on the crossing (ours)

The Navier–Stokes nonlinear term splits exactly like a ∘ₖ b = a + b + k·ab: N(A+B) = N(A) + N(B) + crossing. Putting
the dial k on the crossing gives a family that keeps energy exact for every k (each piece conserves it); k = 1 is true
Navier–Stokes and k = 0 lets each plane talk only to itself (and through the modes of the shared line).

![k](figures/fig4-k-dial-on-the-crossing.png)

*Figure 4. Peak total spin against k (viscosity 0.005, seed 0). k = 0: the planes stay flat to within 4–11% and spin never
grows. Growth then rises smoothly: twisted 1.00, 1.00, 1.00, 1.06, 1.65 at k = 0, 0.1, 0.25, 0.5, 1; untwisted 1.01,
1.02, 1.04, 1.17, 1.88.*

There is no sharp threshold in these runs: where growth starts depends on the viscosity, so it is not a constant of
the equation. The same kind of dial on the handedness of the waves (Alexakis–Biferale, Sahoo–Alexakis–Biferale 2017)
is already in [`../6_2_5__ns-same-shape/`](../6_2_5__ns-same-shape/); this one is new to us as a dial on plane crossing.

## 5. The twist (exact, ours as a reading)

Check A7: the twist g = (quarter turn about the shared line) + (quarter shift along it) carries a flat flow on the
xy-plane onto a flat flow on the yz-plane; twice the twist brings it back. Four twists are a full shift, so the box
divided by g is a flat space with no fixed points, the quarter-turn space. Among the turning twists, a half turn keeps
one plane, a third or sixth turn makes three planes at 60°, and **only the quarter turn makes exactly two, at right
angles.** So the two-crossing-planes flows are exactly the flows on the quarter-turn space built from one flat flow,
and the run keeps that symmetry for all time (checked to 10⁻¹⁵).

How much of a general flow is twisted (`twist_sectors.py`): split any flow into four parts by how the twist acts (×1,
×i, ×−1, ×−i). A random flow has 27% of its energy in the fully twisted part. That part is closed under Navier–Stokes,
and the others feed it: the ×−1 part's self-interaction lands in the twisted part, and the ×i parts land in ×−1. So
the twisted part is where the rest of the flow pours its self-interaction.

As with the Klein bottle: a blow-up found on the quarter-turn space would be a blow-up in Clay's periodic box
(option D), but smoothness there would cover only twisted flows.

## 6. The Klein pair through the two-plane lens

![klein](figures/fig6-klein-pair-through-two-planes.png)

*Figure 6. The Klein-class antiparallel pair (same data as `../6_2_6__klein-flow/6_2_6_1__periodic-box/6_2_6_1_1__blowup/`, 96³, viscosity 0.002).
Left: total spin. Middle: share of spin in the flat part (the straight pair, a flat flow on the yz-plane). Right:
stretching split by which part supplies the spin and which the stretching.*

- The straight pair is one flat flow: 51% of the spin at the start sits in it, and it does no stretching at all
  (check NS10, exact to 10⁻²⁹). Every bit of stretching involves the bend.
- **ours:** the stretching comes in two phases. First the **crossing feed**: the straight pair's strain stretches the
  bend (73% of all stretching at t = 1). It peaks at t ≈ 1.4, just before the peak spin (t ≈ 1.9) and the peak total
  spin (t ≈ 2.1). After that the flat pair is mostly used up (its share falls to 13%, then 8%), the crossing feed runs
  down, and the bend stretching itself takes over while viscosity holds the total spin level.
- So in this run the pinch turns over after the crossing feed peaks. That is one run on one grid (96³, where the peak
  spin is a lower bound), a timing match and not a cause proved.

What "stable" meant there: the **total** spin agreed across the 128³, 192³ and 256³ grids to within 0.6–2.2%; the peak
spin did not settle (151, 233, 314) and is a lower bound. The two-plane lens explains where the stretching comes from,
not why it stays finite.

## 7. What would make this a lead to a proof

Known (verify before relying on it): Chae and Choe (1999, Electron. J. Differential Equations) proved smoothness from
conditions on **two** components of the spin, the ones across a fixed direction (scale-critical conditions; see
E. Miller's survey, arXiv:2111.00040). Take that direction to be the shared line: those two components are exactly the
two planes' own spins. So, in the two-planes picture, **the shared-line spin cannot cause blow-up by itself while the planes'
own spins stay controlled.** Any blow-up has to show up in the planes' own spins.

That turns the idea into a concrete target: show that the crossing can never feed the planes' own spins faster than
viscosity removes them. The runs say it does feed them (total spin grows 1.2–1.9×), so a proof would need a structural
reason the feeding stays bounded at every scale, which nothing here supplies yet. Two cheaper next steps:

1. **The twisted part as a sink.** Measure how much of the stretching in a general turbulent run lands in the
   quarter-turn-twisted part, and whether that part's spin stays bounded when the rest does.
2. **A crossing-only bound.** Since the crossing involves only shared-line speeds and shared-line changes, test whether
   a bound on the shared-line speed alone (a one-velocity-component condition, a known family of criteria) is
   reachable for two-plane data.


## 8. Round 2: three perpendicular planes

**Short answer: three planes is the cleaner picture, and it is exact, but it does not tame anything.** No plane is
singled out, every plane takes its full share of the stretching, and three planes crossing grow more than two.

**The split (exact, checked in `algebra3.py`, figure 8).** Apply the Biot–Savart law to one spin component at a time:
u = u⁽ˣ⁾ + u⁽ʸ⁾ + u⁽ᶻ⁾, where u⁽ᵐ⁾ comes from the m-th spin component alone. Each piece moves only within the plane
perpendicular to e_m, so it is a layered flat flow on that plane. Plane m's own spin is the m-th spin component plus a
gradient; the gradients cancel across the three planes and vanish for strict flat flows. Unlike round 1's two-plane
split, nothing is left over and no direction is special.

**Which plane stretches what (exact).** Total stretching splits into 27 terms ⟨ω_i ω_j ∂_j u⁽ᵐ⁾_i⟩. Every term with
i = m is zero, because plane m's flow has no speed along e_m. So **a plane never stretches its own spin**: every unit
of stretching is one plane's flow acting on another plane's spin, and planes i and m meet on the third axis. All
stretching therefore sits on the three crossing lines (checks NS11, NS12).

**Runs (ours, 64³, viscosity 0.005, 3 seeds each, same starting energy 0.5).** Four starts: two flat flows with and
without the quarter-turn twist (round 1's setup), and three flat flows with and without it.

| question | answer | numbers |
|---|---|---|
| Does the third plane carry its own share? | **Yes, its full share.** In two-plane starts plane y has no spin at first and ends holding a third of it | plane y takes 0.33–0.43 of the spin gain up to the peak; spin share 0.32–0.37 at t = 4 (NS13, figure 9) |
| Do the three crossing lines share the stretching? | **Yes, after a start on one line.** Two-plane starts stretch first on their shared line, then spread to all three | line y holds 0.73–0.87 at t = 0.4; every line ≥ 0.15 up to the peak (NS14). Three-plane starts: about a third each from the start |
| Do three planes grow more than two? | **Yes**, at the same energy | peak spin/start: three planes 2.13–2.30, two planes 1.64–1.93; every three-plane seed is above every two-plane seed (NS15, figure 10) |
| Does the twist help when all three planes are counted? | **No.** Twisted is slightly higher, within seed scatter | 2.24 vs 2.17, twisted higher in 3 of 3 seeds by +0.01 to +0.12 (NS16) |
| Does any plane stay quiet? | **No.** Every plane's own spin at least doubles in three-plane starts | each plane takes 1/3 ± 0.03 of the gain (NS17) |

**The twist with three planes (exact).** The quarter-turn twist swaps two of the planes and leaves the third (the
shared line's plane) in place, so it cannot treat all three alike. A twist that cycles x → y → z would need a
three-fold screw; on the cube box none acts freely (of 1728 shifts tested, 144 close up and none is fixed-point free),
so there is no flat cube space that cycles the planes. Three-fold twists need a hexagonal box (the tricosm), which
breaks the right angles. The half-turn space (Hantzsche–Wendt, the didicosm) fits the three-plane frame but keeps each
plane in place; it only flips signs. So "reality twisted" and "three equal planes" do not combine on the cube.

**Chae–Choe across the three planes (a reading, verify before relying on it).** Their 1999 theorem gives smoothness
when **two** spin components, taken in a fixed frame, stay controlled in a scale-critical norm. In the three-plane
picture those components are two planes' own spins (exactly so for strict flat flows; up to the cancelling gradient
otherwise). So it reads naturally: **if any two of the three planes keep their spin under control, the flow stays
smooth; a blow-up would need at least two planes' spins to blow up together.** Since a plane never stretches its own
spin, each plane's spin is fed only from the other two through the crossing lines. The runs show no free lunch here:
all three planes' spins grow together, at the same rate. Only the abstract of Chae–Choe was checked here; the
"across a fixed direction" reading comes from a summary of Miller's survey (arXiv:2111.00040).

**Grades.** The split, the zero own-plane terms and the no-cyclic-twist result are exact (known mathematics in
substance; ours as statements in this language). The shares and the two-versus-three comparison are runs at one
resolution and one viscosity with 3 seeds; the round-1 grid check (NS8) suggests 64³ is enough at this viscosity, but
it was not repeated for these runs. Nothing here bounds anything.

**What would make it a lead.** A structural reason why two planes cannot feed each other's spin without the third
plane's flow taking a cut, something like an inequality for the 27 terms that a scale-critical norm of two planes'
spins can close on. The runs show the three planes grow in lockstep, which is the opposite of what such a reason would
need, so this is a target, not a hint.

![figure 8](figures/fig8-three-planes-three-lines.png)
![figure 9](figures/fig9-third-plane-fills-in.png)
![figure 10](figures/fig10-two-vs-three-planes.png)


## 9. Round 3: is there a limit on how fast two planes feed each other's spin?

**Short answer: no. The flows that grow spin fastest are two-plane flows.** So no limit special to two planes exists
at the instant-by-instant level, and this route to a proof is closed. It is not a lead.

**The question, made exact.** Total spin Z grows at dZ/dt = 2(stretching − viscosity × |change of spin|²). In a
two-plane flow (no spin along the shared line), the stretching is two terms: each plane's flow stretching the other
plane's spin, both on the shared line (exact; check NS19). For any flow the classical bound is
dZ/dt ≤ 27/(8π⁴ν³) Z³, and it is sharp: Lu and Doering (Indiana Univ. Math. J. 57, 2008) found flows that come
close to it, pairs of colliding vortex rings (as later papers describe them; I have not read the original). A useful
limit would be a smaller bound for two-plane flows.

**The test (ours).** Search for the flow that grows total spin fastest at one instant, with total spin fixed at 1, in
the 2π box, the way Lu and Doering did. The search is a conjugate-gradient climb and its gradient matches finite
differences to 1e-9 (NS18). Four kinds of flow:

| kind of flow | what it means | fastest growth found, relative to any flow on the same grid |
|---|---|---|
| any 3D flow | no restriction | 1 |
| two planes sharing the box diagonal | no spin along (1,1,1) | 0.9987–1.0000 at three viscosities and two grids (NS22) |
| two planes sharing a box axis | no spin along y | 0.76, 0.93, 0.94 as viscosity drops (64³), 0.95 at 96³ (NS21, NS23); **cannot grow at all** at viscosity 0.1 and 0.07, where a box-sized 3D flow can (NS20) |
| one layered flat flow | no speed along x | can stretch (a strict flat flow cannot), but the best found is under 6% of two planes; a search result, not a bound (NS24) |

**The key finding (ours, figure 12).** The fastest-growing 3D flow has no spin at all along one fixed direction: the
smallest share of its spin along any direction is under 1e-4 (NS22). So it is a two-plane flow with its shared line
along that direction (at or near the box diagonal in most runs). The pictures show what it is: two colliding vortex rings
on a common axis. A swirl-free ring pair spins only around its axis, never along it, which is exactly "two planes
sharing the axis". Two planes on a box axis fall a few percent short only because the periodic box fits the ring pair
better along the diagonal. That is a fact about the box, not a limit from having two planes.

**What it means.** The danger is not how fast two planes feed each other; at an instant they feed each other as fast
as anything can. It is whether the flow **stays** a two-plane flow. If a flow is exactly axisymmetric with no swirl,
it keeps no spin along its axis forever and is known to stay smooth (Ladyzhenskaya; Ukhovskii and Yudovich, 1968).
Ayala and Protas (J. Fluid Mech. 818, 2017) followed these fastest-growing states in time and saw no sign of
blow-up. In general a two-plane flow makes spin along its shared line at rate (spin · gradient) of the shared-line
speed. That is the tilting term from round 1, and it is what separates the two-plane flows known to stay smooth from
the rest.

**Grades.** The two-plane stretching formula is exact. The search results are numbers at 32³–96³ with one to three
starts each. The fastest rate itself is not settled at viscosity 0.025: it moves 26% from 64³ to 96³. But the
comparisons between kinds of flow on the same grid hold within 2% (NS23). A climb can stop at a local best, so each
number is the best found, not a proved maximum.

**Is it a lead?** No. The limit we looked for does not exist. The one open direction is controlling the tilt onto the
shared line, and that is the vorticity-direction problem studied since Constantin and Fefferman (1993). Nothing here
adds to it yet.

![figure 11](figures/fig11-fastest-feeding.png)
![figure 12](figures/fig12-fastest-flows.png)

## 10. Round 4: is the 3D flow a limited view of a 4D one?

**Short answer: no limit comes from a 4th direction. In 4D the worst case is worse, and hidden 4th-direction motion
only moves growth out of sight.** It is not a lead.

**The question, made exact.** Take Navier–Stokes in a 4D periodic box (directions x, y, z, w) and look at it from 3D,
either as the slice or as the average over w. Two facts are exact and known. A 4D flow that doesn't change along w
*is* a 3D flow, and its 3D view obeys 3D Navier–Stokes. Any other 4D flow's averaged view obeys 3D Navier–Stokes plus
an extra stress from the hidden w-varying motion (the same kind of term as the Reynolds stress in turbulence). So the
idea can only help if that extra stress acts as a brake.

**Test 1 (ours, figure 13 left): the worst case in 4D.** Same search as round 3, written for any number of
dimensions (NS25; in 4D its formula matches growth computed straight from 4D Navier–Stokes, NS26). Total spin fixed at 1.

| | viscosity 0.1 | viscosity 0.05 |
|---|---|---|
| 3D | 0.0432 at 16³, 24³, 32³ and 48³ (settled) | 0.157, 0.188, 0.202, 0.208 at 16³ to 48³ (settling) |
| 4D | 0.300 (16⁴), 0.606 (24⁴) | 0.804 (16⁴), 1.67 (24⁴), at least 2.85 (32⁴) |

In 3D the worst case settles on a finite value. In 4D it roughly doubles each time the grid allows smaller swirls
(NS27), and the winning flow shrinks with the grid. That is what the known scaling says: in 3D stretching is at most
C·Z^{3/4}·D^{3/4}, which has a finite top, while in 4D it is at most C·Z^{1/2}·D (D = size of the spin's change), so
once spin passes a threshold, smaller swirls win without limit. The 4D winners vary along all four directions equally
(NS28, figure 14), so the extra direction is used, not ignored.

**Test 2 (ours, figure 13 right): can hidden motion brake the 3D view?** Start from the fastest-growing 3D flow (the
colliding rings) and add the motion along w that drains the 3D view's growth most per unit of hidden spin. That best
pattern comes from an exact eigenproblem (strongest drain λ = 5.04 per unit hidden spin at the longest w-wavelength).
The drain is exactly linear (NS29): hidden spin of 4% of the visible spin stops the 3D view from growing, and more turns
it negative. But the hidden part grows faster than the view slows, so the total 4D growth goes **up** (NS30). The
hidden motion acts like a pump that takes spin out of the 3D view and puts it where the view can't see it.

**What it means.** A 3D view of a 4D flow is limited only in the sense that some growth is out of view. Only flows
that don't vary along w project to real 3D Navier–Stokes, and those are 3D flows with the same open problem. The
4D problem itself is harder in the plain sense that its worst case is unbounded, so it can't supply a limit for 3D.

**Grades.** The projection facts and the scaling are known mathematics. The search numbers are best found at 16–48 grid
points per side with one or two starts. The 32⁴ climb was stopped at 150 steps, so it is a lower bound. The drain is
exact for the pattern found, and the eigenproblem gives the strongest such pattern at each w-wavelength.

**Is it a lead?** No. Neither a 4D picture nor a hidden direction brakes the growth.

![figure 13](figures/fig13-four-dimensions.png)
![figure 14](figures/fig14-fastest-4d-flow.png)

## 11. The blow-up hunt: turning a dial from gravity's collapse to real flow

**Short answer: the dial shows exactly where the blow-up disappears. With no push-back (dust, gravity's collapse model) the
grids close in on the exact blow-up time. As push-back rises the closing-in weakens, and at real flow it is gone on both
starts we can resolve.** That matches the known picture. It is not a counterexample, and it is not a new lead toward one.

**The question.** Can we find a counterexample where the flow clearly blows up in certain situations? Or, the other way,
find all the places it could blow up and prove that it doesn't. The tool: turn a dial from the "constant flow" of
gravitational acceleration turning into black holes, and see whether the same things happen in velocities when mapped back.

**The dial (ours as a setup).** Write the flow's self-push as (u·∇)u = ∇|u|²/2 − u×ω, which holds for any flow. Then let a
setting θ decide how much of the squeeze the pressure pushes back on: du/dt = −P_θ[(u·∇)u] + ν∆u, with P_θ = 1 − θ·(k kᵀ/|k|²)
on each Fourier mode.

- **θ = 0:** nothing pushes back. Each bit of fluid coasts, which is pressureless dust: Zel'dovich's model of matter
  falling into sheets and clumps under gravity. It folds at an exactly known time, 1 ÷ (fastest squeeze at the start):
  1.0 for Taylor–Green, 0.1105 for the colliding rings.
- **θ = 1:** full push-back. The flow can't be squeezed, and this is real Euler (ν = 0) or Navier–Stokes (ν > 0).
- In between the equation is a made-up bridge, not a physical fluid. It is only there to watch the fold fade.

**The test (figure 15).** A blow-up shows up as the distance δ from real time to the nearest complex-time singularity
shrinking to zero (Sulem, Sulem and Frisch 1983). It is read off the energy spectrum, E(k) ~ k^−n·e^(−2δk). A grid can follow
the flow only while δ spans at least 2 grid spacings. So each grid has a last time it can be trusted. If the flow blows up
at time T, finer grids crowd in toward T, and each doubling gains less than the one before: the step ratio
(256³ step) ÷ (128³ step) is below 1. A fold like dust gives about 0.63. If the flow stays smooth with δ shrinking
exponentially, each doubling buys the same extra time, and the ratio sits near 1.

| push-back θ | last trusted time on 64³ / 128³ / 256³ | step ratio | grids close in on |
|---|---|---|---|
| 0 (dust) | 0.75 / 0.85 / 0.91 | 0.53 | 0.98 (exact fold time 1) |
| 0.5 | 1.14 / 1.34 / 1.45 | 0.55 | about 1.6 |
| 0.8 | 1.44 / 1.77 / 2.00 | 0.72 | about 2.6 (3.4 at threshold 4), weakly |
| 0.9 | 1.60 / 1.99 / 2.30 | 0.80 | no trustworthy time (3.5 to 9.7 by threshold) |
| 0.95 | 1.72 / 2.11 / 2.47 | 0.91 | no (ratio 1.03 at threshold 4) |
| 1 (real flow) | 1.88 / 2.24 / 2.60 | 0.98 | no (ratio 1.14 at threshold 4) |

- **The test works:** dust closes in on 0.97–0.98 against the exact 1 (NS33). Rings dust stops just before its exact 0.1105 (NS35).
- **Half push-back** still closes in, on about 1.6 (NS34).
- **From 0.8 up** the closing-in weakens (Taylor–Green, threshold 2 in the table; 256³ was not run at 0.98). The ratio climbs steadily toward 1 (NS38). By 0.9 the answer swings with the
  threshold, from 3.5 to 9.7, which is not a finite time anyone could trust.
- **Real flow** does not close in: ratio 0.98 at threshold 2 and 1.14 at threshold 4 (NS37).

**Real flow, two starts (figure 16).**

- **Taylor–Green:** all three grids agree on δ while they can follow it, and δ shrinks at a steady exponential rate.
  1/peak spin falls steadily over this short window. On its own that can't tell a blow-up from steady growth, which is
  why the verdict rests on δ and the grids. This agrees with Brachet and coworkers, who followed the
  same flow on grids up to 4096³ and saw the same steady shrink (Brachet et al. 1983, 1992; Bustamante and Brachet 2012).
- **Bent antiparallel tube pair** (our Klein-style start): 256³ follows it 0.31 further than 128³, ten times the
  64³→128³ gain, so the grids spread apart rather than close in. On 256³ δ shrinks more and more slowly: its rate falls from
  2.9 to 1.1 (NS39). The 64³ grid can't hold this start properly (its δ runs above the finer grids'), so only 128³ and 256³
  count.
- **Colliding rings:** the start sits near grid scale, so the rings are support only. The dial times agree across 64³ and
  128³ up to θ = 0.95, and 128³ follows the real flow further than 64³.
- **Navier–Stokes, viscosity 0.005:** on 128³ all three stay resolved to the end. Peak spin rises to 11–16 and falls back
  (NS36).

**What it means.** Gravity's kind of collapse is a **fold**: fluid piles onto a sheet because nothing pushes back. The dial
shows that push-back kills it. The fold survives partial push-back and fades as θ nears 1. In real flow the squeeze is
exactly zero, so the only way left to blow up is **stretching** (vortex lines pulled thinner and thinner). Stretching is a
different mechanism, and these starts don't show it running away. The known theory points the same way:

- **Beale–Kato–Majda:** a blow-up needs the time integral of the peak spin to diverge.
- **Caffarelli–Kohn–Nirenberg:** any Navier–Stokes singular set is tiny (one-dimensional parabolic measure zero).
- **Ruled out:** Leray's self-similar blow-up (Nečas–Růžička–Šverák 1996; Tsai 1998), and the simplest ("Type I")
  axisymmetric blow-up (Chen–Strain–Tsai–Yau 2008; Koch–Nadirashvili–Seregin–Šverák 2009).
- **Where blow-up has been found:** with a wall. Chen and Hou proved (computer-assisted, 2022–23) that 3D Euler blows up
  for smooth data in a cylinder: the Luo–Hou scenario, with swirl pinched against the wall. Hou has also reported a
  numerical Navier–Stokes candidate in a related axisymmetric setting. That is not a proof. Squeezed fluid with
  compression, which is not our case, blows up too (Merle–Raphaël–Rodnianski–Szeftel 2022).

So "find all the places it could blow up" comes down to stretching-type scenarios like these. A periodic box with symmetric
starts is the least likely place to find one.

**Grades.**

- The dial is ours as a setup. At θ = 0 and θ = 1 it is exact known physics; in between it is a bridge.
- The δ method is known. The grid-closing test is a standard way to use it, applied by us here.
- All runs are on 64³–256³ grids with three starts.
- Power-law fits of δ(t) shift with how often δ is sampled, so they are not used for the verdict. On 256³ real flow they
  give exponents of 20–40, which can't be told apart from exponential.
- Solvers:
  - [`hunt.py`](hunt.py): double precision, the first version.
  - [`hunt2.py`](hunt2.py): single precision with threads, about 7× faster on 256³. It matches hunt.py to 4 digits (NS31)
    and keeps Euler energy to 2·10⁻⁶ (NS32).
- Analysis is in [`hunt_an.py`](hunt_an.py); runs are in [`batch10.sh`](batch10.sh) → `runs/hunt2/`.

**Is it a lead?** Not toward a counterexample. Our resolvable starts show no blow-up in real flow. What it does give is
a clear picture of why gravity's route is closed: the fold needs squeeze, and full push-back removes squeeze entirely.
A real hunt would have to target stretching. The best-studied place is the Luo–Hou wall scenario, which needs a different
solver (axisymmetric, with a wall). Section 12 builds it.

![figure 15](figures/fig15-push-back-dial.png)
![figure 16](figures/fig16-real-flow-candidates.png)

## 12. Round 6: the blow-up hunt with a wall

**Short answer: with a wall, the same tests find the known blow-up clearly, and the push-back dial doesn't remove it.
Every setting blows up; push-back only delays it.** So the test does see a real blow-up of fluid that can't be squeezed,
which makes section 11's "nothing in the box" more trustworthy. It is not a new blow-up: this one is Euler's (no
viscosity), already proved by Chen and Hou. It does show what the box is missing: something to push against.

**The setup (known; Luo and Hou 2014).**

- **Domain:** a cylinder of radius 1 with a solid wall, repeating every 1/6 along its axis. The flow is the same at every
  angle around the axis (axisymmetric).
- **Start:** a swirl hugging the wall, u_θ = 100·r·exp(−30(1 − r²)⁴)·sin(12πz). It turns one way in one band along the
  axis and the other way in the next.
- **What happens:** spinning fluid is flung outward, and the bands push on the wall unequally. That drives a flow along
  the wall into the point where two bands meet. There the fluid is squeezed against the wall, and spin is stretched into a
  thinner and thinner ring.
- **What's known:** Luo and Hou estimated blow-up at t = 0.0035056, using very fine adaptive grids. Chen and Hou later
  proved it with computer help (2022–23).

**The solver (ours, using Hou and Li's variables): [`wall.py`](wall.py).**

- Chebyshev points across the radius, which crowd toward the wall, and Fourier modes along the axis.
- The pieces are exact on a test function to 10⁻¹⁴ (NS40).
- Euler carries the spin around the axis along with the fluid, so its top value must stay at 100. It does, to 0.004% (NS41).

**Real flow (figure 17).**

| grid (radius × axis) | last trusted time (threshold 2) | power-law fit: blow-up at | power | misfit, power vs steady shrink |
|---|---|---|---|---|
| 64 × 128 | 2.7192 | (spectrum not yet in the fitted stretch) | | |
| 128 × 256 | 2.8534 | (spectrum not yet in the fitted stretch) | | |
| 256 × 512 | 3.0072 | 3.4176 | 2.44 | 0.0008 vs 0.085 |
| 384 × 768 | 3.0712 | 3.4360 | 2.52 | 0.0008 vs 0.081 |
| 512 × 1024 | 3.1071 | 3.4342 | 2.54 | 0.0006 vs 0.073 |

Times are in thousandths. Luo and Hou: 3.5056.

- **The width plunges like a power of the time left.** On every fine grid the power law fits about 100 times better than a
  steady (exponential) shrink. The fitted blow-up time stays at 0.00342–0.00344, within 2% of Luo and Hou's, and the power
  stays at 2.4–2.5 (NS43).
- **Finer grids close in.** From 128 to 256 to 512 points the step ratio is 0.65 (0.70 at threshold 4) (NS44).
- **A prediction came true.** The 256 fit said where the 512 grid would give out, and it was off by 1.5 millionths of a time
  unit (NS45).
- **The contrast with the box.** On Taylor–Green in the box, the same fits gave powers of 20 to 40, which can't be told
  apart from a steady shrink, and the step ratio was 0.98–1.14. Here the power is 2.5 and the grids close in.
- **Why we read 2% early:** our grids give out at t ≈ 0.0031, before the last stage that Luo and Hou followed. The operation
  may steepen in that last stretch, so our blow-up time is an estimate from earlier on.

**The dial with a wall (ours, [`wall_dial.py`](wall_dial.py); figure 18).**

- **How the dial works here:** it uses the same push-back setting θ, written for velocity (NS42: at θ = 1 it matches
  wall.py to 3.5·10⁻⁶).
- **The wall's own push stays on at every setting:** otherwise fluid would be flung straight through the wall.
- **What the dial scales:** only the push-back against squeezing inside the fluid. So θ = 0 is dust in a container: the
  wall holds it, but nothing in the dust pushes back.

| push-back θ | blow-up at (256 fit) | power | power law better by | grids 128/256/512 step ratio |
|---|---|---|---|---|
| 0 (dust in a container) | 2.324 | 1.54 | 634 to 1 | 0.49 (closes in on 2.292) |
| 0.5 | 2.738 | 1.75 | 186 to 1 | 0.54 (closes in on 2.691) |
| 0.8 | 3.087 | 2.09 | 410 to 1 | 0.59 (closes in on 2.992) |
| 0.9 | 3.241 | 2.27 | 1128 to 1 | not run on 512 |
| 0.95 | 3.330 | 2.37 | 653 to 1 | not run on 512 |
| 1 (real flow) | 3.429 | 2.50 | 464 to 1 | 0.65 (closes in on 3.293) |

Times are in thousandths. The grid-extrapolated time comes out below the fit's because the step ratios haven't settled
to their final value yet (2^(−1/power), about 0.76 for real flow): both point at a finite time, and the fit is the
better estimate.

- **Every setting blows up (NS46), and on 512 the grids close in at every setting run (NS47).** The blow-up time rises smoothly, from 0.0023 for dust to 0.0034 for real flow.
- **The blow-up also sharpens as push-back rises:** the power goes from 1.5 to 2.5.
- **This is the opposite of the box.** There, push-back made the grids stop closing in (figure 18, right). Here they close
  in at every setting.

**What it means.** In the box, the only way to blow up was folding, and push-back stops folding. With a wall, the wall gives
the flow something to pile up against and a fixed point where the flows meet. The wall's own push, which never turns off,
keeps feeding the squeeze, and the fluid's own push-back can slow it but not stop it.

In the gravity picture: a cloud with nothing to fall onto spreads out, but a cloud falling onto a surface piles up.

The Clay problem has no walls (it is set in all of space or in the box). With viscosity and a no-slip wall, whether this
blow-up survives is open. Hou has reported numerical evidence for a related Navier–Stokes candidate, which is not a proof.
Section 13 adds viscosity and a sticky wall.

**Grades.**

- The setup and the variables are known (Luo–Hou, Hou–Li). The solvers and the dial are ours.
- Grids are uniform along the axis, up to 512 × 1024. Luo and Hou's adaptive grids went far finer.
- The fits cover the stretch before t ≈ 0.0031, not the final approach.
- With the dial, below θ = 1 the equation is a made-up bridge, as in section 11.

**Is it a lead?** It is a lead about *where* to look, not a counterexample. Every blow-up we can see needs a wall to push
against. That points at boundaries, or something that acts like one, as the ingredient any blow-up in the open box would have
to make for itself. It also makes the "no blow-up in the box" result firmer, because the same test catches a real one.

![figure 17](figures/fig17-wall-blow-up.png)
![figure 18](figures/fig18-wall-dial.png)

## 13. Round 7: viscosity and a sticky wall

**Short answer: a sticky wall stops the blow-up.** With the wall gripping the fluid, the peak spin grows only 3–5 times
by t = 0.006, long past the time Euler blows up (0.0035), and the finest grid follows it the whole way. Turning the
stickiness down switches the growth back on. On a perfectly slippery wall with viscosity 0.001 it grows about 30 times and
then levels off.

The plan: put the viscosity on the sticky wall, to see whether the "nothing in the box" result can be investigated
further, then turn the dial of stickiness lower and lower, and then move the walls away or make them permeable or
semi-permeable. This round is the first step of that plan.

**Setup (ours, built from known pieces).**

- **Equation:** Navier–Stokes with viscosity ν in the same Luo–Hou cylinder (section 12).
- **Stickiness setting:** the slip length ℓ, from Navier's slip condition: the fluid slides along the wall by ℓ times the
  shear there. ℓ = 0 is a sticky wall (no slip, the condition Hou uses); ℓ = ∞ is perfectly slippery. In Hou–Li variables
  this is u1 + ℓ u1_r = 0 and psi1_r = ℓ w1 at the wall (derived in [`wall_visc.py`](wall_visc.py)).
- **Start:** Luo and Hou's spin, brought to the wall condition inside a layer of width 0.02, because a sticky wall
  can't hold spin at the wall itself.
- **Numerics:** viscosity handled implicitly (a second-order IMEX scheme), the wall vorticity set by the classic
  influence-matrix step, grids 64 to 256 points across the radius.

| slip length | viscosity 0.001: growth of peak spin by t = 0.006 | viscosity 0.0001 |
|---|---|---|
| 0 (sticky) | ×3.3 (256 grid, resolved throughout) | ×5.0 (256 grid, resolved throughout) |
| 0.001 | ×3.3 (128) | ×5.0 (128) |
| 0.01 | ×4.6 (256) | ×8.4 (256) |
| 0.1 | ×23.5 (128) | at least ×54 (128 grid gave out early) |
| ∞ (slippery) | ×28.7, then levels off (256, resolved) | at least ×90 (256 grid gave out at t ≈ 0.0033) |

Without viscosity and with a slippery wall (section 12), the same start blows up at 0.0035.

- **Sticky wall (NS51):** smooth all the way to t = 0.006 on the 256 grid, and grids 128 and 256 agree. The vorticity peaks
  in the thin layer the wall holds still.
- **Slippery wall, viscosity 0.001 (NS52):** the growth follows Euler's at first, then levels off by t = 0.005. Viscosity wins.
- **Slippery wall, viscosity 0.0001:** it tracks Euler's blow-up curve until the 256 grid gives out at t ≈ 0.0033. Whether it
  levels off needs a finer grid.
- **Where the growth switches on moves (NS53).** With a thinner spinning layer at the start (0.005 instead of 0.02), less
  slip is enough: slip length 0.01 gives ×9.2 instead of ×4.6. So "slippery enough" means slip length compared with the
  thickness of the spinning layer at the wall, not a fixed number.

**What it means.** The blow-up needs the fluid to slide along the wall. The spin is flung outward against the curved wall
and piles up where the flows meet on it. When the wall grips, the spin can't reach the wall, and that engine stops.

**What it says about the box.** A box has no walls, but it does have mirror planes, and a mirror plane acts exactly like a
perfectly slippery flat wall. Taylor–Green (round 5) has such planes and stayed smooth. The Luo–Hou wall is curved, and
the spin is flung against it. Our reading, which is an inference and not yet tested: what the box lacks is a *curved*
slippery surface for the spin to be flung against. The known Navier–Stokes candidate (Hou 2021, numerical, not a proof) moves
the action off the wall onto the axis, with the wall far away and sticky. That is the plan's "move the walls away" taken to
its end. It needed meshes near 10⁻⁸ to follow, far finer than our box grids. Section 14 runs it through our test.

**Grades.**

- Navier slip, no slip, the IMEX scheme and the influence-matrix step are known. The stickiness sweep, the start layer and
  the runs are ours.
- Grids go up to 256 × 512. The slippery case at viscosity 0.0001 outruns them.
- The start layer sets where the growth switches on, so that point belongs to this start, not to the equations.

**Is it a lead?** Yes, about the mechanism. A sticky wall turns the proved blow-up off, and slip turns it back on, so the
blow-up we can see needs the fluid to slide along a curved surface. It is not a step toward a counterexample in the box,
which has neither walls nor curved mirror surfaces. It sharpens what a box blow-up would have to build for itself.

![figure 19](figures/fig19-stickiness.png)

## 14. Round 8: does the box test catch the known Navier–Stokes candidate?

**Short answer: yes.** On Hou's Navier–Stokes candidate, finer grids close in on a time near where Hou's own runs
stopped, just as they did on the proved wall blow-up, and unlike the box. Our grids can't follow it to the end, but the
test flags it.

This round tries the known Navier–Stokes candidate. The question it answers: could the box hunt (round 5) have missed a real
candidate because our grids are too coarse?

**Setup (known start, our runs).** Hou (2021, published 2022) reported numerical evidence of a possible blow-up in real
Navier–Stokes: a cylinder of radius 1 with a sticky (no-slip) wall, period 1 along the axis, viscosity 0.0005, start
u1 = 12000 (1 − r²)¹⁸ sin(2πz) / (1 + 12.5 sin²(πz)). The spin runs off the wall onto the axis. Hou followed it to
t = 0.0022868 with adaptive meshes near 10⁻⁸ and fitted no blow-up time. It is evidence, not a proof. We ran it with the
round 7 solver on grids 64 to 384 points across the radius. Our spacing next to the axis is about 1/250 of the radius,
close to the box's 1/256 of its width.

- **The grids agree early (NS55):** 128, 256 and 384 agree within 1% until t ≈ 0.0019–0.0021. The peak spin grows 10
  times while they agree and over 200 times by t = 0.00227.
- **The spin heads for the axis (NS54):** its peak moves from radius 0.16 to about 0.01, three grid points from the
  axis. That is where the grids give out (figure 20, right).
- **Finer grids close in (NS56):** the time each pair of neighbouring grids stops agreeing moves out by less each
  doubling. The step ratio per doubling is 0.57 (1% agreement) or 0.14 (3%), closing in on 0.0026 or 0.0022. Those bracket
  Hou's last time, 0.0022868. For comparison, Taylor–Green in the box gave 0.98 (no closing in) and the proved wall
  blow-up gave 0.65.
- **Checks on accuracy:** the wall conditions hold to round-off. The circulation r²u1, which can never rise above its
  start in real flow, rises by less than 0.1% while the grids agree (NS57).

**What it means for the box.** The worry with "nothing in the box" was that our grids might be too coarse to see a real
candidate. Here is the best-known Navier–Stokes candidate, at a comparable resolution, and the same kind of test flags it.
So the box result is not just a blind spot. It doesn't prove nothing is there: a candidate that shrinks faster or starts
smaller could still slip past.

**Grades.**

- The start, the setup and the viscosity are Hou's. The runs and the test are ours.
- Three grid pairs only, and the 256 → 384 step is not a full doubling (the fit allows for that). The 512 run was
  skipped to keep this round lean.
- The two agreement levels give blow-up estimates that differ by 15%. Both say "closing in"; neither pins a time.
- The agreement test here stands in for the strip-width test of rounds 5–6, which gets noisy without the radial filter.

**Is it a lead?** It's a check on our own tool, not a new lead on the problem. It answers whether the box hunt could have
missed something like Hou's candidate: at these grids, probably not. The open question stays where round 7 left it: what
would a box flow have to build for itself to do what the wall and the axis do here.

![figure 20](figures/fig20-ns-candidate.png)

## 15. Round 9: parallel planes pushed together

**Short answer: identical planes pushed together make nothing new; mirror-image planes make the strongest grower of the
round.** Identical planes merge into one plane and grow like one plane. Mirror-image planes leave a thin sheet that spins
one way on top and the other way below. At zero gap that sheet is a perfectly good flow (so a Planck length or a molecule
spacing changes nothing), and its peak spin grows about ×2.9 by t = 2 on the finer grid, against ×2.0 for one plane.
**Not a new lead yet:** a sheet like this is a known strong grower, and whether finer grids close in on it is untested.

The question: what if two parallel planes with the same starting conditions are pushed closer and closer together? The
picture is an infinite stack of planes that talk to each other via composition, very close to each other, perhaps
infinitely close, or one Planck length apart, or the distance from one water molecule to the next.

**Setup (ours).** Two horizontal planes in the periodic box, each carrying the same flat cell flow
(sin x cos y, −cos x sin y, 0), which on its own as a 2D flow is steady: its whole push is pressure (NS58). Each plane is a
Gaussian layer of thickness 0.3, at heights π ∓ gap/2. *Same*: the same flow in both. *Mirror*: the cells turn the other way
in the second plane (the same cells shifted by π). Gaps 1, 0.5, 0.25 and the exact zero-gap limit. Every start is scaled to
top speed 1, so the gaps compare fairly. Euler (no viscosity), grid 128³, with 64³ and one 256³ check.

**Talking through composition (ours, as in section 4).** The push of the two planes splits as
N(u₁ + u₂) = N(u₁) + N(u₂) + C, where C is how they talk. The k setting scales C: k = 1 is the real flow (it keeps energy
exactly, NS59) and k = 0 lets each plane talk only to itself. Unlike the crossing-planes split of section 4, k = 0 here does
**not** keep energy, because the two planes overlap.

- **Same flow (NS60):** at every gap the peak spin grows ×2.05–2.25 by t = 2.08, against ×2.02 for one plane alone. As the
  gap goes to zero the two planes simply become one plane.
- **Mirror flow (NS61):** the closer the planes, the more spin the start has at the same top speed (2.1× one plane at gap
  0.5, 2.7× at zero gap), because the sheet between them shears. On 128³ growth is larger than one plane (×2.5–2.75 vs
  ×2.02 by t = 2.08) and stops changing as the gap shrinks: the zero-gap limit (×2.68) and gap 0.25 (×2.75) are within 3%.
  The 256³ check of the zero-gap limit agrees with 128³ within 5% until t = 1.24 and then grows more: ×2.91 by t = 2
  against ×2.53. So 128³ under-counts the sheet even while our trust rule says it is fine, and the true growth is at
  least ×2.9. (The first version of check NS61 asked the grids to agree until t = 1.5; that failed, and the check now
  states what the runs show.)
- **Talking (NS62):** at gap 1, switching the talk off moves the growth by 1% (mirror) and 13% (same). At gap 0.25 it decides
  everything: identical planes that ignore each other grow ×1.25 instead of ×2.05, and mirror planes that ignore each other
  stop adding up to a real flow (energy off by 143%), because each runs at its own strength instead of mostly cancelling.
- **Every case runs past the 128³ grid by t ≈ 2–2.5**, one plane alone included. One thick plane is itself a stack of thin
  planes with different strengths, so it already has layers sliding over layers.

**Infinitely close, a Planck length, a water molecule.** On any grid, a gap much smaller than the planes themselves acts
exactly like the zero-gap limit, so the limit run covers all three. Physically, Navier–Stokes stops being true below about
0.3 nanometres, the spacing of water molecules, so a blow-up would have to squeeze spin below a scale where the equations
no longer describe water. That is why the Clay problem is a question about the equations, not about water.

**What it means.** Infinitely many planes, infinitely close, is just a smooth 3D flow, and composition between neighbouring
planes is the sliding of one layer over the next. Identical planes stacked infinitely give a 2D flow, which stays smooth
(proved). All the action comes from neighbouring planes being *different*, the same answer as the crossing planes of
sections 2–4: there, all stretching was the crossing term; here, it is the difference between layers. The most different
neighbours, turning opposite ways right next to each other, grow fastest. That is a shear sheet, which is known to roll up
(the Kelvin–Helmholtz instability) and is a standard place to look for strong growth.

**Grades.**

- The setup, the k setting on the layer talk and all runs are ours. That a 2D flow stays smooth is known.
- One flat cell flow, one layer thickness, Euler only. Growth compared while trusted (smallest swirls well inside the grid);
  this is not a blow-up test.
- Grids 64 and 128 part ways early on the close mirror cases (from t ≈ 0.5–0.9), and 128 and 256 from t ≈ 1.24 on the
  zero-gap limit. Growth numbers for the close mirror cases on 128³ are low after t ≈ 1.2; only the zero-gap limit has a
  256³ run.

**Is it a lead?** Not yet. Closeness alone adds nothing: identical planes merge, and the zero-gap limit of mirror planes
is a well-behaved sheet, not a singular one. The sheet does grow faster than anything else this round, but shear sheets
are already known strong growers, and our grids run out on it by t ≈ 2 just as they did on Taylor–Green in the box. The
next test would be the box test on the sheet itself (do 128, 256 and 512 close in on a time?), which needs a 512³ run of
roughly 8–10 hours here. It does give a clean picture of the infinite stack: talk between neighbouring planes is the
whole of the 3D part, and it vanishes only when the planes are identical.

![figure 21](figures/fig21-parallel-planes.png)

*Figure 21. Left: the starts, plane strength across height. Middle two: peak spin over time for same and mirror planes
(solid while trusted); the dashed black line is the zero-gap limit on the finer 256³ grid. Right: growth with the planes talking (k = 1) and ignoring each other (k = 0); grey labels show how
far energy drifts at k = 0.*

## 16. The sheet as a plane-by-plane video, and the twist between neighbouring planes

**Short answer: in the mirror sheet, neighbouring planes keep twisting apart until the grid can no longer show how
sharply.** By t ≈ 1.5 on 128³ the spin direction flips completely from one grid plane to the next. One plane alone keeps
its twist level while its spin doubles. **Not a lead yet:** whether the twist truly runs away needs finer grids.

The setup: the problem as a 3D video. Each plane is connected to the next by the rule that a pixel shows up on one plane if it left the other at the same point. The video is made here.

**The connection rule is already in the equations.** "What leaves one plane at a point shows up on the next plane at the same
point" is incompressibility: whatever spreads out of a plane's flow must flow into its neighbours there. It keeps the frames
consistent but doesn't stop neighbouring frames drifting apart.

**What has to stay bounded (known).** Constantin and Fefferman (1993) proved that Navier–Stokes stays smooth as long as the
spin direction turns no faster than a fixed rate, wherever the spin is strong. In this picture that rate is the **twist
between neighbouring planes**. Nobody can show it always stays bounded; that is the open problem in another form.

**Setup (ours).** The zero-gap mirror sheet of section 15 on 128³ and 64³, and one plane alone on 128³, with the twist
recorded throughout: the largest rate at which the spin direction turns from one horizontal plane to the next, over points
with at least half the peak spin. A grid can show at most a full flip between neighbouring grid planes: 20.4 on 128³,
10.2 on 64³.

- **The sheet (NS63):** the twist grows from 4.2 to 14.1 by t = 1.4, then hits the 128³ limit at t = 1.47 and stays there.
  On 64³ it hits that grid's limit at t = 0.77, so the finer grid holds out longer, as it should. The frames (figure 22)
  show why: the flat sheet buckles into V-shaped folds, and the strong spin gathers in thin rings where the direction
  reverses over a grid spacing.
- **One plane alone (NS64):** the twist stays between 9.0 and 9.6 until t = 2.2 while the peak spin grows ×2.1. Its spin
  grows without the planes twisting against each other.

**Grades.**

- The theorem is Constantin–Fefferman's. The twist measure, the runs and the frames are ours.
- Two grids only. Hitting the grid limit says the true twist is sharper than 128³ can show, not that it is infinite.
  A blow-up would need the time of hitting the limit to close in on a fixed time as grids get finer (64³: 0.77, 128³:
  1.47 so far, which is not closing in yet).
- Euler only; the frames sit in /tmp while the figure is made and are not kept (about 30 MB), so redoing figure 22 means
  rerunning [`batch18.sh`](batch18.sh) (about 5 minutes).

**Is it a lead?** Not yet. It shows the danger exactly where the plane picture says it lives, neighbouring planes twisting
against each other, and that a single plane avoids it. To make it a lead, the time the twist outruns the grid would have to
close in as grids get finer; with 64³ and 128³ it moves out from 0.77 to 1.47, and a 256³ run (about 35 minutes) would show
the next step.

![figure 22](figures/fig22-sheet-video.png)

*Figure 22. Left: the sheet over time (rows), seen from the side and as five horizontal frames through it. Right: the twist
between neighbouring planes for the sheet on two grids and for one plane alone; dashed lines are each grid's limit.*

## 17. A dial from plane to volume

**Short answer: yes, there is a dial that turns a plane fractionally into a volume, and the sheet fills in smoothly as it
turns, with no sudden switch.** Up to about D = 2.25 it behaves like a flat flow. The growth and the twist pick up steadily
and fastest near full 3D. **Not a lead yet:** the smooth turn-on is the useful part; whether the top end runs away still
needs finer grids.

The question: can the operation turn a dial and have both, a plane fractionally turning into a volume, using the
fractional hyperoperation ladder? A line taken from the plane then shows how the flow looks as it passes smoothly from
2D to 3D, as a cross section. The hope is that a smooth transition is the key to probing the problem.

**The dial (known method, our use of it).** A flow on the grid is a sum of waves. A plane's flow uses only waves that don't
vary up and down. To make a space of dimension D between 2 and 3, keep all the plane's waves and all the long waves, and keep
each other wave with a chance that falls off with its size, so the number kept at size k grows like k^(D−1) instead of k².
The draw is fixed once per wave, the same on every grid. At D = 3 nothing is dropped; at D = 2 almost only the plane's waves
are left. This is Fourier decimation (Frisch, Pomyalov, Procaccia and Ray, 2012). The flow on what is kept is an exact flow of
its own and keeps energy (NS65), and a fitted dimension lands within 0.1 of D (NS66).

**The ladder link (a label, not the mechanism).** On the ladder, the height setting runs from plain adding, where two planes
don't talk, to full composition a + b + ab, where they do. Here D = 2 + s plays that role. The ladder names the dial; the
dropping of waves is what turns it. We have not derived the decimation from the ladder.

**Setup.** The zero-gap mirror sheet of section 15 at D = 2, 2.25, 2.5, 2.75 and 3, on 128³ and 64³, Euler (no viscosity),
to t = 2.4. Figure 23 is that cross-section: one vertical slice through the sheet, the same at every D, at
t = 0, 1, 1.6 and 2.

- **The cross-sections (figure 23):** at D = 2 the band stays flat and slowly fades. As D rises, finer folds appear above
  and below it, and at D = 3 the spin pulls into a bright, thin core with diamond-shaped folds around it. The change across
  the row is gradual at every time.
- **Growth by t = 2, 128³ (NS67):** ×0.88, 1.03, 1.14, 1.75 and 2.53 for D = 2, 2.25, 2.5, 2.75 and 3. It rises steadily
  with no jump, and fastest in the last step.
- **Flat at the bottom (NS68):** at D = 2 the spin doesn't grow and the twist between neighbouring planes stays at 8.1,
  well under the 20.4 the grid can show.
- **Twist outrunning the grid (NS69):** on 128³ only at D = 2.75 (t = 2.30) and D = 3 (t = 1.47). 64³ hits its limit for
  every D from 2.25 up, so it is too coarse to judge the twist.

**Grades.**

- The dial is Frisch and others' decimation. The ladder only labels it. The sheet runs, the cross-sections and the reading
  are ours.
- Two grids. The growth numbers agree in order between 64³ and 128³, but 128³ grows more at the top end (×2.53 vs ×1.83 at
  D = 3), so the top end is under-counted, as in section 15.
- The kept waves are a random-looking draw, so the in-between flows are not symmetric the way the plane and the box are.
  A second draw would show how much the numbers depend on it; we have not run one.
- Frames sit in /tmp while the figure is made and are not kept, so redoing figure 23 means rerunning the frames part of
  [`batch19.sh`](batch19.sh) (about 10 minutes).

**Is it a lead?** Not yet, but it gives the probe described above. The danger switches on gradually as the dial turns, so
there is a smooth path to follow from a flow known to be safe (D = 2) to the one in question (D = 3). It would become a lead
if some quantity, such as the twist, stayed bounded up to a definite setting D* and only ran away past it, and if that D*
held still as grids get finer. With two grids we see no such D*: the twist rises steadily and is cut off by the grid only
near 3. Finding D* would take 256³ runs at a few settings between 2.5 and 3 (about 40 minutes each).

![figure 23](figures/fig23-plane-to-volume.png)

*Figure 23. Left: the same vertical slice through the sheet (spin strength, side view) as the dial turns from D = 2 (flat)
to D = 3 (full 3D), at four times; each row shares one colour scale. Right: the twist between neighbouring planes over time
at each D on 128³, the growth by t = 2 against D on both grids, and when the twist outruns the grid.*

## 18. Round 10: Miller's proved blow-up as the far end of a map

**Short answer: Miller's proved blow-up fits our setup, and we have it running two ways that agree, but our grids are far too
coarse to show the blow-up itself.** The shell equations show it clearly, at t ≈ 2.06 in our units. **Not a lead by itself:**
this is a verified starting point for the map, not a result about real flow.

The question: what to try next if it had to be something never tried before. The answer taken up here: read Miller's
paper and build that end of the dial.

**The idea (ours).** Two ends with proofs: at dimension 2 the flow is proved smooth (section 17's dial); with only Miller's
waves kept, Euler is proved to blow up (Miller, *Finite-time blowup for the Fourier-restricted Euler and hypodissipative
Navier–Stokes model equations*, arXiv 2307.03434). A map between them, with real 3D in one corner, would show whether 3D sits
on the safe side, on the edge, or past it. This round builds and checks the blow-up end.

**Miller's flow (known).** He keeps one chain of waves, a few per layer, all close to the (1,1,1) diagonal, each layer twice as
fine as the last, and lets each wave move only in one direction. With a symmetric start the flow reduces to a chain of
equations, one per layer, where energy runs from each layer to the next. He proved it reaches infinitely fine layers in finite
time.

- **Shell equations (NS70):** we worked them out from his waves directly, summing every interaction. Each layer talks only to
  its two neighbours, and the coefficients match his printed ones exactly, over 24 layers.
- **Our grid (NS71):** his flow run on our periodic-box solver matches those equations to about a billionth on 64³ (to
  t = 2.4) and on 128³ (to t = 1), with energy kept.
- **The blow-up (NS72, NS73):** started with all energy in the first layer, the front of the energy reaches the finest layers
  at t ≈ 2.06 with 30 layers, and that time doesn't move as layers are added: the blow-up. Energy then drains away down the
  layers, a tenth of it by t ≈ 2.18. The time a tenth of the energy reaches the last layer kept settles on 2.18 as layers are
  added, each step about 0.64× the one before: closing in, the same test as our earlier rounds. Both sit well inside Miller's
  proved bound (about 41 in our units; his bound is loose).
- **What the grids can hold (NS74):** 64³ holds 4 of his layers, 128³ holds 5 and 256³ would hold 6, because his waves double
  in size each layer. With 6 layers a tenth of the energy piles into the last layer at 1.81, early, because it has nowhere further to go.

**Grades.**

- The flow, the shell equations and the proof are Miller's. Deriving the equations from the waves, the grid version, the
  closing-in curve and the map idea are ours.
- His blow-up needs a very special start (symmetric, one sign) and a very thin set of waves. It says nothing yet about real
  flow.
- The 128³ run was stopped at t = 1 to save time; 64³ covers the whole run.

**Is it a lead?** Not yet. It turns the map from an idea into something buildable, with one change of plan: the far end must
be explored with the shell equations, not the grid. The natural next step is to add 3D's other waves to the chain itself,
layer by layer, worked out exactly the way the coefficients were here, and see whether the run-down keeps to Miller's
schedule or gets thrown off. That would be the first slice of the map, and as far as we can find it hasn't been tried.

![figure 24](figures/fig24-miller-end.png)

*Figure 24. Top left: Miller's waves, coloured by layer. Top right: the shell equations with 30 layers; energy runs down the
layers faster and faster; its front reaches the finest layers at t ≈ 2.06, the blow-up. Bottom left: our grid on top of the shell equations. Bottom
middle: closing in, the time a tenth of the energy reaches the last layer kept, against how many layers are kept, with
what each grid can hold marked.*

## Checks

| check | result | numbers |
|---|---|---|
| NS1 exact algebra (algebra.py) | pass | 13 of 13 pass |
| NS2 a flat flow alone never grows its total spin | pass | largest peak/start over 12 flat runs = 1.000000; stays exactly flat |
| NS3 two crossing flat flows grow total spin in all 12 runs | pass | 0.01 twisted: 1.04, 1.21, 1.26; 0.01 untwisted: 1.16, 1.23, 1.23; 0.005 twisted: 1.65, 1.75, 1.86; 0.005 untwisted: 1.88, 1.84, 1.93 |
| NS4 most energy leaves the two planes by t = 8 | pass | off-plane share at t=8: 0.53 to 0.75 |
| NS5 the twist does not tame the crossing (9 seeds, viscosity 0.005, peak by t = 4) | pass | twisted lower in 6 of 9; differences -0.24, -0.09, -0.07, +0.15, +0.10, -0.16, +0.00, -0.09, -0.16; means 1.90 vs 1.96 |
| NS6 k setting on the crossing: peak spin rises with k (k = 0, 0.1, 0.25, 0.5, 1) | pass | twisted: 1.00, 1.00, 1.00, 1.06, 1.65; untwisted: 1.01, 1.02, 1.04, 1.17, 1.88 |
| NS7 k = 0: planes stay nearly flat and spin does not grow | pass | peak/start 1.000, 1.015; off-plane share 0.035, 0.112 (the leak is the out-of-plane part fed through the shared line) |
| NS8 grid check: 64³ and 96³ agree on total spin within 3% at every time | pass | peak 4.699 vs 4.697; largest gap 0.6%; peak spin 17.9 vs 18.0 |
| NS9 twisted part: about a quarter of a random flow, closed under the nonlinear term | pass | share 0.275; sector -1 self-interaction lands in twisted part: 1.000 |
| NS10 Klein pair: the flat part alone does no stretching; all of it involves the bend | pass | max \|P(flat,flat,flat)\| = 1.1e-29 vs max total 12.55; flat share of spin 0.51 -> 0.08 |
| NS11 three-plane algebra (algebra3.py): exact split, spins add up, all stretching on crossing lines, no cyclic twist on the cube | pass | 8 of 8 pass |
| NS12 runs: no plane stretches its own spin; all stretching sits on the three crossing lines (12 runs) | pass | largest own-plane term / total = 0.0e+00 |
| NS13 two-plane starts: the third plane (y, no spin at start) takes at least ~0.3 of the spin gain and ends with ~1/3 of the spin | pass | gain share of plane y: 0.35, 0.33, 0.40, 0.42, 0.43, 0.40; spin share at t=4: 0.34, 0.32, 0.37, 0.33, 0.34, 0.33 |
| NS14 two-plane starts: stretching starts on the shared line y (>0.7 at t=0.4), then spreads to all three lines | pass | line y early: 0.87, 0.82, 0.75, 0.73, 0.73, 0.74; smallest line share up to the peak: 0.21, 0.16, 0.21, 0.18, 0.15, 0.24 |
| NS15 three planes grow more than two at the same energy (every three-plane seed above every two-plane seed) | pass | two-tw: 1.64, 1.75, 1.86; two-un: 1.88, 1.85, 1.93; three-tw: 2.30, 2.29, 2.14; three-un: 2.18, 2.20, 2.13 |
| NS16 the twist does not lower growth with three planes counted (3 seeds) | pass | twisted minus untwisted: +0.12, +0.08, +0.01; means 2.24 vs 2.17 |
| NS17 three-plane starts: every plane's own spin grows (no plane stays quiet), each plane ~1/3 of the gain | pass | smallest per-plane growth at the peak: 2.1x, 2.1x, 2.0x, 2.0x, 2.1x, 2.1x; gain shares within 0.03 of 1/3 |
| NS18 fastest-growth search: its gradient matches finite differences in every class | pass | any 5e-10, two 9e-10, twod 4e-09, one 1e-09 |
| NS19 in a two-plane flow all stretching sits on the shared line (every two-plane optimum) | pass | largest stretching off the shared line = 1.1e-16 |
| NS20 at high viscosity no two-plane flow (shared line on a box axis) can grow its spin, while some 3D flow can | pass | 32³ visc 0.1: two -0.100, any +0.043; 32³ visc 0.07: two -0.017, any +0.086; 64³ visc 0.07: two -0.016, any +0.086 |
| NS21 at lower viscosity two planes on a box axis come close to the fastest 3D growth, closer as viscosity drops (64³) | pass | visc 0.05: 0.76, visc 0.035: 0.93, visc 0.025: 0.94 |
| NS22 the fastest-growing 3D flow has no spin along one fixed direction (a two-plane flow), and two planes sharing the box diagonal reach its growth within 0.2% | pass | smallest spin-direction share: 64³ visc 0.05 seed 0 3e-05, 64³ visc 0.025 seed 1 5e-05, 64³ visc 0.025 seed 0 4e-05, 64³ visc 0.035 seed 0 2e-06, 96³ visc 0.025 seed 0 9e-06; diagonal ÷ any: 64³ visc 0.025 0.9987, 64³ visc 0.035 1.0000, 64³ visc 0.05 0.9998, 96³ visc 0.025 0.9999 |
| NS23 grid check at viscosity 0.025: the two-plane ÷ any comparison holds at 96³ (the rate itself is not settled) | pass | two ÷ any 0.938 (64³) vs 0.954 (96³); fastest rate itself 1.122 vs 1.412, so 64³ is too coarse for the rate at this viscosity |
| NS24 one layered flat flow alone can stretch (a strict one cannot, NS2); best found growth is far below two planes | pass | stretching > 0 in all 19 one-plane optima; best found at visc 0.025: 0.060 vs two planes 1.053 (a search result, not a bound) |
| NS25 any-dimension search (feedd.py): gradient matches finite differences in 3D and 4D, and in 3D it gives the same growth as feed.py on the same flow | pass | gradient error 3D 5e-10, 4D 4e-09; growth feedd -0.4682291866 vs feed -0.4682291866 |
| NS26 in 4D the search formula equals the growth computed straight from 4D Navier–Stokes (Leray-projected advection) on the 4D winner | pass | formula 0.8041301613 vs direct 0.8041301574 (saved field) |
| NS27 the 3D worst case settles as the grid refines, while the 4D one keeps rising (at least 1.5x per refinement) | pass | 3D visc 0.1: 0.04317, 0.04317, 0.04317, 0.04317; 3D visc 0.05: 0.157, 0.188, 0.202, 0.208; 4D 16→24: x2.02 (0.1), x2.07 (0.05); 24→32 (visc 0.05, climb stopped at 150 steps, so a lower bound): x1.71 |
| NS28 every 4D winner is genuinely 4D: it varies along every direction (no direction carries over half its spin, and none is nearly constant) | pass | largest flat share 0.33; smallest share of variation along a direction 0.16 (7 runs) |
| NS29 hidden 4th-direction motion lowers the 3D view's growth exactly in proportion to its spin, at the rate the eigenproblem gives | pass | view growth +0.2022, +0.1517, +0.1011, +0.0000, -0.1011, -0.2022, -0.6067; largest gap from the straight line 1e-10; strongest drain λ = 5.042, hidden spin to cancel 0.0401 = 0.2022/λ |
| NS30 the hidden motion does not limit anything: total 4D growth rises as the 3D view's growth falls | pass | total growth 0.2022, 0.2070, 0.2119, 0.2215, 0.2311, 0.2408, 0.2793 |
| NS31 the faster solver (hunt2.py, single precision) matches the first solver (hunt.py) on Taylor–Green, 64³ | pass | how far the grid follows it: 1.8841 vs 1.8840; spin at t = 2: 1.148636 vs 1.148637; time 10s vs 26s |
| NS32 with full push-back and no viscosity (Euler) energy is conserved in every run, while the grid follows the flow | pass | largest energy drift 1.8e-06 over 8 runs |
| NS33 pressureless dust (no push-back): the three grids close in on the exact fold time 1 within 4% | pass | threshold 1: stops at 0.804, 0.894, 0.936 on 64³/128³/256³, step ratio 0.46, closes in on 0.972; threshold 2: stops at 0.747, 0.855, 0.912 on 64³/128³/256³, step ratio 0.53, closes in on 0.975 |
| NS34 half push-back: the grids still close in on one blow-up time (step ratio below 0.7) | pass | threshold 1: step ratio 0.47, blow-up at 1.60; threshold 2: step ratio 0.55, blow-up at 1.58 |
| NS35 colliding rings as dust: both grids stop just before the exact fold time 0.1105 (within 15%) | pass | stops at 0.104 (64³), 0.097 (128³) |
| NS36 Navier–Stokes (viscosity 0.005), 128³: all three candidates stay resolved to the end, peak spin rises and falls back | pass | Taylor–Green: to t = 10, peak spin 11.1, closest singularity 3.3 grid spacings; rings: to t = 4, peak spin 16.3, closest singularity 2.5 grid spacings; tube pair: to t = 6, peak spin 10.2, closest singularity 4.5 grid spacings |
| NS37 real flow (full push-back), Taylor–Green, Euler: the grids do not close in on a blow-up time (step ratio at least 0.95) | pass | threshold 2: stops at 1.88, 2.24, 2.60 on 64³/128³/256³, step ratio 0.98; threshold 4: stops at 1.46, 1.82, 2.24 on 64³/128³/256³, step ratio 1.14 |
| NS38 the closing-in fades as push-back rises: on Taylor–Green the step ratio (threshold 2) rises from dust to real flow | pass | θ 0: 0.53, θ 0.5: 0.55, θ 0.8: 0.72, θ 0.9: 0.80, θ 0.95: 0.91, θ 1: 0.98 |
| NS39 real flow, bent tube pair, Euler: 256³ follows it much further than 128³ (no closing in), and the singularity distance shrinks more slowly over time | pass | threshold 2: stops at 0.84, 0.88, 1.18 on 64³/128³/256³; δ shrinks at rate 2.91 early and 1.13 late on 256³ |
| NS40 wall solver pieces: the stream-function solve and the radial derivative are exact on a test function | pass | largest errors 3.3e-14 (solve), 1.3e-14 (derivative), 32 × 64 grid |
| NS41 Euler carries the spin around the axis with the fluid, so its top value stays 100 in every wall run while resolved | pass | largest change 0.004 over 5 runs |
| NS42 the dial solver at full push-back (velocity form) matches the first wall solver (Hou-Li form), 64 grid | pass | largest relative gap in peak spin up to t = 0.0025: 3.5e-06 |
| NS43 Luo-Hou start, real flow: the strip width fits a power of the time left far better than a steady shrink, pointing at the known blow-up time within 3% | pass | 256: T = 3.4176 (known 3.5056), power 2.44, misfit 0.0008 vs 0.085; 384: T = 3.4360 (known 3.5056), power 2.52, misfit 0.0008 vs 0.081; 512: T = 3.4342 (known 3.5056), power 2.54, misfit 0.0006 vs 0.073 |
| NS44 Luo-Hou start, real flow: grids 128, 256 and 512 close in on a blow-up time (step ratio below 0.8) | pass | threshold 2: stops at 2.8534, 3.0072, 3.1071 (thousandths), step ratio 0.65; threshold 4: stops at 2.6824, 2.8721, 3.0039 (thousandths), step ratio 0.70 |
| NS45 the 256 fit predicts where the 512 grid gives out (blow-up law: each doubling cuts the time left by 2^(-1/power)) | pass | predicted 3.10856, found 3.10708 (thousandths) |
| NS46 with a wall, every push-back setting blows up (power law beats steady shrink at least 50 to 1, 256 grid), and push-back only delays it | pass | θ 0: T = 2.324, power 1.54, misfit ratio 634, θ 0.5: T = 2.738, power 1.75, misfit ratio 186, θ 0.8: T = 3.087, power 2.09, misfit ratio 410, θ 0.9: T = 3.241, power 2.27, misfit ratio 1128, θ 0.95: T = 3.330, power 2.37, misfit ratio 653, θ 1: T = 3.429, power 2.50, misfit ratio 464 |
| NS47 with a wall, grids 128, 256 and 512 close in at every push-back setting run on 512 (step ratio below 0.75); at θ = 1 the two solvers agree on 512 | pass | θ 0: step ratio 0.49, closes in on 2.292, θ 0.5: step ratio 0.54, closes in on 2.691, θ 0.8: step ratio 0.59, closes in on 2.992, θ 1: step ratio 0.65, closes in on 3.293; last trusted time on 512, dial vs first solver: differ by 1.8e-10 |
| NS48 the same power-law fit in the box (real flow, 256³) gives powers so large they are a steady shrink in disguise, unlike the wall (power 2.4-2.6) | pass | Taylor–Green: power 20, blow-up time 13; tube pair: power 38, blow-up time 21 |
| NS49 viscous solver: a decaying spin mode at a sticky wall matches the exact answer, and halving the step cuts the error 4 times (second order) | pass | errors 1.4e-09, 3.5e-10; ratio 4.00 |
| NS50 the wall conditions (no flow through; spin and slide set by the slip length) hold to round-off in every viscous run | pass | largest misses 3.4e-08 (spin), 5.1e-12 (slide); the 64 grid at viscosity 0.0001 with a sticky wall diverged at t = 0.0019 and is left out |
| NS51 sticky wall: on the 256 grid the flow stays resolved to t = 0.006 (well past the no-viscosity blow-up time 0.0035), peak spin grows at most 5 times, and grids 128 and 256 agree within 1% past t = 0.0045 | pass | viscosity 0.001: smallest width 9.9, growth ×3.3, grids agree to t = 4.83 thousandths; viscosity 0.0001: smallest width 7.3, growth ×5.0, grids agree to t = 5.98 thousandths |
| NS52 slippery wall, viscosity 0.001: resolved on 256 to t = 0.006; the peak spin grows about 30 times and then levels off (viscosity wins) | pass | smallest width 8.3; peak at 0.005 → 0.006 changes by ×1.021; growth ×28.7 |
| NS53 turning the stickiness down switches the growth on (more slip, more growth, at both viscosities); where it switches on moves with how thin the spinning layer at the wall starts | pass | viscosity 0.001: growth ×3.3, ×3.3, ×4.6, ×23.5, ×28.7 (sticky → slippery); viscosity 0.0001: growth ×5.0, ×5.0, ×8.4, ×53.6, ×89.8 (sticky → slippery); thinner start layer (0.005 vs 0.02), viscosity 0.001: slip 0.01 ×9.2 vs ×4.6, slip 0.03 ×22.7 vs ×13.6 |
| NS54 Hou's Navier-Stokes start (sticky wall at radius 1, period 1, viscosity 0.0005): wall conditions hold to round-off, and the spin peak runs from radius 0.16 to the axis | pass | largest wall miss 3.6e-12; closest approach to the axis: 256 grid 0.0092, 384 grid 0.0102 |
| NS55 grids 128, 256 and 384 agree within 1% until t = 0.0019 and later, and the peak spin grows 10 times while they agree and over 200 times by t = 0.00227 | pass | 64/128: 1.450, 128/256: 1.932, 256/384: 2.111 (thousandths); growth ×10.0 while 256 and 384 agree, ×229 by 0.00227 |
| NS56 the box test flags it: finer grids close in (step ratio per doubling below 1 at both agreement levels), on times that bracket Hou's last time 0.0022868 (box Taylor-Green: 0.98, no closing in) | pass | 1%: ratio 0.57, closing in on 2.565; 3%: ratio 0.14, closing in on 2.227 (thousandths) |
| NS57 the circulation r² u1 obeys its maximum principle (never rises above its start) while the grids agree | pass | largest rise 5.6e-04 |
| NS58 the layer start is clean: each plane's flat cell flow is steady on its own as a 2D flow (its push is all pressure), and k = 1 run as two talking fields matches the single real flow | pass | 2D cell flow: leftover push 9.7e-17; two fields vs one at k = 1 (48³, t ≤ 0.3): peak spin differs by 2.2e-16 |
| NS59 every real-flow (k = 1) run keeps energy while trusted (no viscosity, so it must) | pass | largest energy change 6.1e-07 over 8 runs on 128³ |
| NS60 identical planes pushed together grow like one plane: peak-spin growth at the common time within 15% of one plane alone, at every gap | pass | one plane ×2.02; gap 1.0: ×2.25, gap 0.5: ×2.18, gap 0.25: ×2.05 (t = 2.08) |
| NS61 mirror planes pushed together leave a strongly growing sheet: the zero-gap limit starts with over 2.5× one plane's spin at the same top speed; grids 128 and 256 agree within 5% until t = 1 or later, and after that the finer grid grows more (128 under-counts) | pass | start spin 2.73× one plane; 128/256 agree until t = 1.24; growth by t = 2: ×2.91 on 256 vs ×2.53 on 128 (one plane ×1.95 on 128) |
| NS62 talking matters only when the planes are close: at gap 1 switching it off moves the growth by under 15%; at gap 0.25 mirror planes that ignore each other stop adding up (energy off by over 50%) | pass | 1.0/same: k = 0 ×2.14 vs k = 1 ×2.42, k = 0 energy -11%; 0.25/same: k = 0 ×1.25 vs k = 1 ×2.05, k = 0 energy -4%; 1.0/mirror: k = 0 ×2.70 vs k = 1 ×2.68, k = 0 energy -7%; 0.25/mirror: k = 0 ×1.48 vs k = 1 ×1.37, k = 0 energy +143% |
| NS63 in the mirror sheet, neighbouring planes keep twisting apart until the grid can no longer show it: the twist grows over 3× by t = 1.4 on 128³, and each grid hits its limit (a full flip between neighbouring grid planes), the finer grid later | pass | 128³ twist 4.2 → 6.6 → 10.5 → 12.9 → 14.1 (t = 0, 0.4, 0.8, 1.2, 1.4); hits its limit 20.4 at t = 1.47; 64³ hits 10.2 at t = 0.77 |
| NS64 one plane alone: the twist between neighbouring planes stays level (between 8.5 and 11) until t = 2.2 while its peak spin roughly doubles | pass | twist 9.0 to 9.6; peak spin ×2.10 |
| NS65 the dimension dial keeps energy: dropping modes leaves an exact flow of its own (no viscosity, so energy must stay put), at every setting below 3 on both grids | pass | largest energy change 9.6e-08 over 8 runs to t = 2.4 |
| NS66 the dial means what it says: the number of kept modes in a shell of radius k grows like k^(D−1), so a fitted dimension lands within 0.1 of D at every setting | pass | D 2: fitted 2.04, D 2.25: fitted 2.28, D 2.5: fitted 2.54, D 2.75: fitted 2.79 |
| NS67 the sheet's spin growth by t = 2 rises steadily as the dial turns from plane to volume (128³), with no jump bigger than the last step from 2.75 to 3 | pass | D 2: ×0.88, D 2.25: ×1.03, D 2.5: ×1.14, D 2.75: ×1.75, D 3: ×2.53 |
| NS68 at D = 2 the sheet behaves like a flat flow: no spin growth by t = 2 (×1 or less) and the twist between neighbouring planes stays well below what 128³ can show | pass | growth ×0.88; twist at t = 2 8.1 (128³ can show up to 20.4) |
| NS69 on 128³ the twist outruns the grid only near full 3D (D 2.75 and 3), and later at 2.75 than at 3; 64³ is too coarse to tell (it hits its limit for every D from 2.25 up) | pass | 128³ hits at t = 2.30 (D 2.75), 1.47 (D 3), never below; 64³ hits at 1.96, 1.22, 1.29, 0.77 |
| NS70 Miller's shell equations, derived here from his waves triad by triad: every layer talks only to its two neighbours, every wave in a layer gives the same equation, and the coefficients match his printed β_n·3^((n+1)/2) (24 layers) | pass | other terms: 0; spread across a layer 0e+00; vs Miller's formula 2e-16 |
| NS71 our grid run of his flow sits on the shell equations: 64³ (4 layers, to t = 2.4) and 128³ (5 layers, to t = 1) agree with them within 1e-6, and keep energy within 1e-6 | pass | 64³: off by 1e-09, energy 8e-10, 128³: off by 4e-11, energy 2e-11 |
| NS72 closing in: with 30 layers the front (a millionth of the energy) reaches the finest layers at a settled time (layers 24 to 29 within 0.001), the blow-up; and the time a tenth of the energy reaches the last layer kept rises as layers are added, each step smaller (4 to 8 layers), settling within 0.001 from 25 to 30 layers, after the blow-up | pass | front arrives 2.0591 (spread 0.0004); tenth of the energy: 4 layers 1.345, 5: 1.625, 6: 1.805, 7: 1.921, 8: 1.995 (each step 0.64× the last), 25–30 layers 2.1835 |
| NS73 the blow-up time respects Miller's proof: it comes before his upper bound κ/‖u0‖ (in our 2π box) | pass | blow-up ≈ 2.059; his bound 41.3 (κ = 22.77, ‖u0‖ = √12 on his unit box) |
| NS74 our grids alone cannot show it: 64³ and 128³ hold 4 and 5 layers (256³ would hold 6), and with 6 layers a tenth of the energy piles into the last layer at 1.8, well before the blow-up, because there is nowhere further to go | pass | 6 layers: 1.805 vs blow-up 2.059 |
