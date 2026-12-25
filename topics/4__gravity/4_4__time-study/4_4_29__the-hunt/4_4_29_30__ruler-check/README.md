# The ruler check: does whole-frame sync give the near-hole ruler stretch?

**Tree [4.4.29.30-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity)

> Brennan, Dec 2, 2026, 03:52: "Start the ruler check". Background: the spin check ([4.4.29.29](../4_4_29_29__spin-check/README.md), C79) found that the flagged exponential frame (C74) rings too low and fades too fast for GW250114, and that the miss sits in how far rulers stretch near the hole: the second-order term c in rulers e^(2U − cU²) must be at least 1/3, and the patch has 0. The question here is whether the frame-sync axiom we already have can supply that stretch, with nothing added.

**Result. Yes: whole-frame sync, kept fair to relabelling at every order, gives the near-hole stretch by itself, and it gives exactly Einstein's (c = 1/2). That frame rings exactly as GW250114 did; the exponential patch is the same frame with gravity's own energy counted a second time, as a negative source.**

- **What the sync gives (R1, panel 1).** The sync cost that charges nothing for sliding points around, the working assumption 4.4.29.21 already used at lowest order, has one field equation in four dimensions: Einstein's (Lovelock's theorem). For clock e^(−U) and rulers e^(U − cU²/2), empty space satisfies it at second order only when c = 1/2. Any other c needs an extra source of (2c − 1) times Newton's field energy.
- **To every order (R2, panel 2).** The exact empty-space solution is Schwarzschild's. Its clock agrees with the lift's e^(−U) through second order (so Mercury's 42.98″ stands). Its rulers have c = 1/2. Clock rate times ruler length is 1 − U²/4 exactly in these coordinates: the budget leaks, and it reaches zero at the horizon. The exponential's throat is gone.
- **The ringing (R3, panel 3).** The spinning solution is Kerr's, so no unproven recipe is needed, and the ringing's tone and length are Kerr's at every mass and spin. GW250114's fit allows that. Stopping at the c = 1/2 term with the exponential clock above it is not enough: that gives +2.6% at zero spin and about +10% at spin 0.68.
- **What the patch is (R4).** The exponential frame, fed into the same fair equation, needs an energy density of −(∇U)² e^(−2U)/8π with a field's stresses. That is gravity's own energy, which Einstein's equation already counts, added again with a minus sign (4.4.29.27 found the same source). Fairness alone doesn't forbid an added source, so the axioms don't rule the patch out. They just don't call for it.

![The extra source the fair sync cost needs in empty space, (2c − 1) times Newton's field energy: −1 for the exponential patch, 0 for frame sync's c = 1/2, inside GW250114's allowed c ≥ 1/3; the clock-ruler budget, held at 1 by the patch and leaking as 1 − U²/4 under frame sync down to zero at the horizon; the ringing at spin 0.68, −15% tone and 0.68 of the cycles for the patch, Kerr's exactly for frame sync](figures/rc1_ruler_check.png)

## On a finite grid (Dec 15, 2026)

> Brennan, Dec 15, 2026, after axiom 2a (finitely many points) was kept: "The ones we know have an issue,
> let's go ahead and start working on those." This page was one: it needs a sync cost fair to sliding the points
> around, and on a finite net that fairness was the open piece [4.4.29.31](../4_4_29_31__lovelock-assumptions/README.md)
> names (C81).

**Result. The open step is now split in two, and each half is settled. At first order, the rung Fierz–Pauli's cost
(C69) and Deser's route stand on, the loop-turn sync cost is exactly fair to sliding the points on any finite grid:
proved in Lean, one argument for every grid. Past first order it cannot be exact on a fixed curved grid (known), but
the whole sum of loop turns tends to the smooth, fair one as the cells shrink (known, Cheeger, Müller and Schrader
1984), so Einstein's equation is the field equation of the grid's limit and this page's results stand as limit
statements. Two pieces stay unproven: the convergence theorem is proved for curved space with no time direction
(Riemannian), not yet for spacetime, and it needs cells that don't flatten.**

![Left two: the curvature of a stretched patch on a grid, before and after every point slides by a wiggle, the same
square by square; third: the plain sync sum charges the slide; right: on a jittered sphere the cap's total loop turn
tends to the smooth curvature as cells shrink, while each cell's own curvature keeps its scatter](figures/rc2_grid.png)

**1. What exactly was missing.** Lovelock's theorem needs a cost that charges nothing for sliding points smoothly
(L3b on 4.4.29.31). On smooth space that is a symmetry; on finitely many points there is no smooth slide, only moving
each point a little, and the question the change log asked was: does a finite net's sync cost converge to a fair one?

**2. First order, exact on the grid (G1, Lean).** Moving every point by a small amount ξ changes the rulers' table
by the slide's strain Δᵢξⱼ + Δⱼξᵢ (Δ is the change over one cell). The curvature a loop of cells measures at first
order is built from second differences of the table. Every slide's contribution cancels, because one step along i then
one along j lands where j then i does, so the differences commute. That is the whole proof
([`curvature_of_slide_eq_curvature`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_30__SlideFairGrid.lean)),
for any grid, any size and any number of directions, finite or not. Checked on a 4D periodic grid with whole numbers:
all 256 components at all 625 points unchanged, exactly. The plain sync sum, Σh², goes from 749,018 to 2,179,190 under
the same slide (G2, the miss 4.4.29.31 kept). This is the grid form of Saint-Venant's compatibility, which
[`SpaceCurve.strain_flat`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_20__SpaceCurve.lean) proves for one
wave; linearised Regge calculus keeps the same symmetry on a flat lattice (Roček and Williams 1981).

**3. Past first order, not exact on a fixed grid (kept, known).** Once the cells are curved, moving a point changes
the loop turns round it a little, so the exact fairness is gone on any fixed grid (Bahr and Dittrich 2009). We didn't
look for a way round this: it is a property of finite nets, and it bounds what the theory can claim cell by cell.

**4. The whole converges (G3, known).** What survives is the sum. Cheeger, Müller and Schrader (1984) proved that the
loop-turn totals of piecewise-flat nets approximating a smooth curved space tend to its smooth curvature integrals as
the cells shrink, for cells that don't flatten, and that the cell-by-cell version is false. The check shows both on a
sphere: the total loop turn in a cap tends to 2π(1 − cos 1) (error 0.057 to 0.001 as cells shrink sixteenfold), while
each cell's own curvature keeps a scatter of about 0.045 around the smooth value at every size. The Regge action is the
total these theorems cover, so the net's cost tends to Einstein and Hilbert's, which is fair, and Lovelock's theorem
applies to the limit. Solutions follow too, to second order in the cell size in the cases tried (Brewin and Gentle
2001, Kasner), though not proved in general.

**What it means.** C80 holds again, read as a limit: exact on any finite grid at first order, and Einstein's equation
for the grid's limit at every order. Nothing here needs an axiom change. What is left open, for a later round: the
convergence theorem for spacetime (one time direction), and whether the axioms keep cells from flattening.

## The one fair field equation (Dec 17, 2026)

> Brennan, Dec 17, 2026: "Let's fix the physics models so they don't use axioms chosen so known physics comes out",
> then "Keep pushing on all open threads". The ledger on [PHYSICS-WITHOUT-TUNING.md](../../../../../docs/PHYSICS-WITHOUT-TUNING.md)
> listed γ = 1 as half done: the section above proves that loop turns are fair to sliding the points, but not that
> fairness picks them. The Fierz–Pauli uniqueness that would close it was cited, not proved.

**Result. Two plain rules pick the field equation, and γ = 1 follows, proved in core Lean with whole numbers. A
field equation with two derivatives, linear in the ruler table, has five coefficients. Being fair to sliding the
points ties three of them; keeping energy and momentum ties one more; one overall scale is left, and that equation is
the linearised Einstein equation. For any still mass, every solution of it stretches space across a wave exactly as
much as it slows clocks.**

![Left: five coefficient boxes a to e; fairness to sliding points ties b, c and e, leaving two; keeping energy and
momentum ties d, leaving one, the linearised Einstein equation. Right: in the Lean witness solution the clock's slowing
and the two rulers across the wave stretch by the same amount, γ = 1](figures/rc3_fair_equation.png)

**1. The miss that set this up.** The first try was to ask fairness alone to pick the equation. It doesn't. A slide
leaves three leftovers in the general equation, with coefficients a + b, b + c and d + e
([`FairFieldEquation.fieldEq_slide`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_30__FairFieldEquation.lean)), so fairness ties b = −a, c = a and e = −d and nothing more
(`fair_iff`). Two coefficients stay free: the curvature part and a pure trace part.

**2. The second rule.** A source that keeps its energy and momentum has no divergence, so its field equation must have
none for every ruler table. A fair equation's divergence is (a + d)·k_ν·(k²·tr h − khk) (`divergence_fair`), which
vanishes for every table exactly when d = −a (`conserved_iff`). One scale is left. Fierz and Pauli (1939) found the
same uniqueness for the cost; this is its field-equation form.

**3. γ = 1.** For a still mass (energy density only) and any wave that doesn't change in time, the time-time equation,
the trace and the equation read along a direction n across the wave together give h_nn = |n|²·h₀₀ for every solution
(`gamma_one`), and solutions exist (`gamma_one_witness`, the clock slowed by 1 and each ruler stretched by 1). That is
space stretching as much as clocks slow, γ = 1, the light-bending factor, with no constant chosen to match it.

**What it means.** C69's γ = 1 no longer leans on a cited uniqueness at first order: it rests on fairness to sliding
points, which the section above proves on any grid, plus energy and momentum kept, which is a plain principle and not a
tuned one. What stays assumed: that the five terms are the whole list (Fierz and Pauli), and that a still mass is a
source in the time-time entry only. This changes no axiom and no core result.

## Energy kept, derived (Dec 17, 2026)

> Brennan, Dec 17, 2026: "Keep pushing on all open threads". The one-job audit on
> [PHYSICS-WITHOUT-TUNING.md](../../../../../docs/PHYSICS-WITHOUT-TUNING.md) listed *energy and momentum kept* as one
> of the seven pieces under γ = 1, with axiom 7c (meetings lose nothing) as the hoped-for source.

**Result. Energy and momentum kept no longer has to be put in. If the field equation is the slope of one sync cost,
which is what the frame-sync page already uses, it is reciprocal, and fair plus reciprocal gives the same one equation
as before. Every source that equation can have then keeps its energy and momentum. Axiom 7c is not the route, and the
miss shows why.**

![Left: the five coefficient boxes; fairness ties three, reciprocity (c = e) ties the fourth, and an arrow says every
source then keeps its energy and momentum, as a consequence. Right, the miss: a slide and no table at all go into the
fair equation and come out as the same answer, so the equation forgets slides and can't be the place where nothing is
lost](figures/rc4_energy_kept.png)

**1. The miss: 7c first.** The plan was to read *kept* off axiom 7c, "different values leave different marks". It
can't work on the field equation, because a fair equation is built to forget: a slide and no table at all give the
same answer, though the slide is not the empty table
([`FairFieldEquation.fair_forgets_slides`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_30__FairFieldEquation.lean)). So the equation itself never keeps every difference, and 7c,
which is about a meeting's record, has nothing to say about a field equation's divergence. Kept had to come from
somewhere else.

**2. Reciprocity.** A cost gives a field equation by its slope, and a slope is reciprocal: what table h does along
table h′ equals what h′ does along h. Pairing the general five-term equation with a second table
(`pair_fieldEq`) shows reciprocity holds exactly when the c and e coefficients agree (`reciprocal_iff`). Fairness
already ties c = a and e = −d, so c = e forces d = −a, the conservation condition, and the four ties together are the
linearised Einstein equation again (`fair_reciprocal_iff`).

**3. Kept follows.** That equation's divergence is zero for every ruler table, so any source it equals has none:
energy and momentum kept (`source_kept`), the linear form of the Bianchi identity. It comes out, rather than going in.

**What it could become.** Reciprocity is one piece, but it is the cost's own shape, not a fact about matter. It would
be derived if axiom 3's pull (frames tend to agree) were shown to be going downhill on one cost, which is the same
question that would retire axiom 6, now core result 2.11 (a pull is a meeting). Reciprocity is also Newton's action equals
reaction, so the Newton work's open rung (law 3 from meetings) is the same lead from the other side. The *kept* that
redshift uses (round a loop, step 5) is a separate piece and is not covered by this.

## The journey

**1. Where 4.4.29.21 stopped.** The whole-frame sync page found the stretch at first order: sync a whole frame (a clock and three rulers), use the cheapest cost that doesn't charge for relabelling, and the cost is Fierz–Pauli's, which makes space stretch as much as clocks slow (γ = 1). Fierz–Pauli is the lowest-order piece. It says nothing about U², which is where the spin check found the miss. The axioms page already noted where the next order might come from: "frame sync's own self-coupling past first order (Deser's completion gives general relativity instead)". This page does that check.

**2. The same rule, one order up (R1).** The rule, a cost fair to relabelling, is stated without an order, so the natural reading is that it holds at every order. Lovelock (1971) proved that in four dimensions the only field equation built locally from the frames, with at most two derivatives and fair to relabelling, is Einstein's (up to a cosmological constant). Deser (1970) reached the same place from the other side, letting Fierz–Pauli's field feel its own energy until nothing changes.

So we took the family the spin check used, clock e^(−U) and rulers e^(U − cU²/2) with U = M/r, and computed Einstein's tensor symbolically to second order in M. All three components come out proportional to (2c − 1)M²/r⁴. Empty space needs c = 1/2, which is Einstein's value, inside GW250114's c ≥ 1/3. First order is empty for every c, which is why 4.4.29.21 couldn't see this.

**3. The whole solution (R2).** In these coordinates (isotropic), the round empty-space solution of the fair equation is Schwarzschild's, and it is the only one (Birkhoff). Its clock log is −M/r − M³/12r³, so the lift's e^(−U) holds through second order, which is all Mercury needs (β = 1). Its ruler log is M/r − M²/4r² + …, so c = 1/2. The clock-ruler budget is (1 − U/2)(1 + U/2) = 1 − U²/4, exactly. It runs to zero at U = 2, the horizon, where the clock stops. The patch held that budget at 1, and that is what removed the horizon and made the ringing fail.

**4. The ringing (R3).** With the fair equation the spinning hole is Kerr's (Kerr 1963), and with a horizon it is the only stationary one (Carter, Robinson). The spin check needed an unproven recipe for spin; this doesn't. Kerr's ringing is Kerr's: tone 0% and cycles 1.00 against what was seen. GW250114's joint fit gives δf₂₂₀ = 0.02 ± 0.02 and δτ₂₂₀ = −0.01 +0.10/−0.09, and zero sits inside both.

We also checked the shortcut, keeping the exponential clock but giving the rulers only the c = 1/2 term. From the spin check's curves, that rings +2.6% high at zero spin and about +10% at spin 0.68. The match needs the fair equation at every order, not one term.

**5. What the exponential is, in this light (R4).** Put the exponential frame into the fair equation exactly. It needs an energy density −M² e^(−2M/r)/8πr⁴, a radial stress of the same size and a side stress of the opposite sign. That is −(∇U)² e^(−2U)/8π with a field's stress pattern, Newton's field energy round a mass to leading order, with a minus sign. Einstein's equation already counts gravity's own energy in its nonlinear part. So the exponential is that frame plus gravity's energy counted a second time. The many-body page found the same source from the other direction. Fairness to relabelling doesn't forbid adding a source, so this doesn't rule the patch out. It says the axioms, as written, don't call for it.

## What it means

- The near-hole stretch doesn't need a new axiom. The frame-sync axiom with the fairness assumption it already carries gives it, and gives Einstein's value.
- Taken at every order, the frame sync reproduces general relativity in empty space. That is known math (Deser, Lovelock). What is ours is the route: the frames come from one complex dial (C47), and the sync from axioms 2 and 3.
- The cost is the throat. With Einstein's frame there is a horizon again. The pages built on the exponential's throat (4.4.29.26's tide past the throat, and 4.4.29.28's record held behind it, C77) assumed no horizon.
- The flagged exponential patch (C74) stays where it is until the maintainer decides. (Since retired, Dec 2, 04:28; see [AXIOMS.md](../../../../../docs/AXIOMS.md) section 6.) This page changes no axiom and no core result.

## Raw or unproven

| Comparison | What it stands on | Raw or unproven |
|---|---|---|
| Ringdown tone and cycles | LVK fits the signal with Einstein's equations, which are this frame's equations, so their reading is our reading | not unproven in the testing rule's sense; the values are still taken from their paper, not refitted from the strain |
| c ≥ 1/3 | 4.4.29.29's bound, from the same GW250114 values | as there |

## Assumptions

- Axioms 2 and 3 widened to frames, with the working assumption 4.4.29.21 lists: the sync cost charges nothing for relabelling. Here it is taken at every order, not only the lowest.
- Lovelock's conditions: the cost is local in the frames, has at most two derivatives, and lives in four dimensions. Higher-derivative costs would add terms that matter only at much higher curvature.
- Dec 17 section: a field equation with two derivatives, linear in the ruler table, with constant coefficients, is
  a sum of the five Fierz–Pauli terms (assumed, the standard list); a still mass is a source in the time-time entry
  only; the source keeps energy and momentum (since the second Dec 17 section, derived from reciprocity instead:
  the equation is the slope of one cost). Proved one wave at a time, with whole-number directions.
- Empty space outside the hole, no cosmological constant (it is far too small to matter here).
- The ringing of a Kerr hole is Kerr's by definition; the comparison with GW250114 uses the published δ values.
- Checked symbolically and numerically. On a finite grid (Dec 15): the first-order fairness is proved in Lean for any
  grid whose steps commute (square, cubic or periodic); the limit at every order rests on Cheeger, Müller and
  Schrader's theorem, which is proved for Riemannian (no time direction) piecewise-flat nets whose cells don't flatten.
  That it carries to spacetime, and that the axioms keep cells from flattening, are **unproven**. Convergence of
  solutions is checked in the literature (Kasner), not proved.

## Known vs new

- **Known:** Lovelock 1971 (Einstein's equation is the only fair two-derivative one in four dimensions); Deser 1970 (self-coupled Fierz–Pauli gives general relativity; also Gupta 1954, Kraichnan 1955, Feynman); Birkhoff, Kerr, Carter and Robinson; Schwarzschild's isotropic form; the exponential metric's source as a negative scalar-field energy (Papapetrou, Yilmaz, and later work on it as a wormhole).
- **Ours (reframing):** reading the fair cost as the frame-sync axiom's own working assumption carried to every order, so the near-hole stretch comes out of axioms 2 and 3 with nothing added; and the reading of the exponential patch as gravity's energy counted twice.
- **Known (Dec 15 section):** linearised curvature is blind to a slide (Saint-Venant 1864; on a flat lattice, Roček
  and Williams 1981); exact fairness breaks on curved fixed lattices (Bahr and Dittrich 2009); the whole loop-turn sum
  converges, cells don't (Cheeger, Müller and Schrader 1984); Regge solutions converge to second order in tested cases
  (Brewin and Gentle 2001). **Ours:** the Lean proof on any commuting grid, and sorting C80 into an exact first-order
  part and a limit under axiom 2a.
- **Known (Dec 17 section):** the uniqueness of the linear field equation (Fierz and Pauli 1939; Feynman, Lectures on
  Gravitation; Weinberg 1972) and γ = 1 in linearised general relativity. **Ours:** the core-Lean whole-number proof,
  and the miss that fairness alone leaves two coefficients, so conservation is the second rule needed.
- **Known (energy kept section):** a gauge-invariant equation from an action has identically zero divergence, so its
  source is conserved (Noether's second theorem, 1918; the linearised Bianchi identity, Weinberg 1972, ch. 7).
  **Ours:** the core-Lean whole-number proof, and the miss that axiom 7c can't supply it (a fair equation forgets
  slides).
- Row C80 in [CLAIMS.md](../../../../../docs/CLAIMS.md).

## Checks

`python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_30__ruler-check/checks.py` (about a minute) writes `checks_output.txt` and `results.json`; `python3 figure.py` in this folder redraws the figure.
`python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_30__ruler-check/checks_grid.py`
(a few seconds) runs the finite-grid checks G1 to G3 into `checks_grid_output.txt`; `python3 figure_grid.py` redraws
`figures/rc2_grid.png`.
The Dec 17 section is the Lean file `FairFieldEquation` (built with the library); `python3 figure_fair.py` redraws
`figures/rc3_fair_equation.png`. The energy-kept section is in the same Lean file; `python3 figure_kept.py` redraws
`figures/rc4_energy_kept.png`.

## Sources

- D. Lovelock, J. Math. Phys. 12, 498 (1971).
- S. Deser, Gen. Rel. Grav. 1, 9 (1970); S. N. Gupta, Phys. Rev. 96, 1683 (1954); R. H. Kraichnan, Phys. Rev. 98, 1118 (1955).
- R. P. Kerr, Phys. Rev. Lett. 11, 237 (1963); B. Carter, Phys. Rev. Lett. 26, 331 (1971); D. C. Robinson, Phys. Rev. Lett. 34, 905 (1975).
- J. Cheeger, W. Müller and R. Schrader, Commun. Math. Phys. 92, 405 (1984), "On the curvature of piecewise flat
  spaces" (doi:10.1007/BF01210729).
- M. Roček and R. M. Williams, Phys. Lett. B 104, 31 (1981); B. Bahr and B. Dittrich, Phys. Rev. D 80, 124030 (2009).
- L. C. Brewin and A. P. Gentle, Class. Quantum Grav. 18, 517 (2001), [gr-qc/0006017](https://arxiv.org/abs/gr-qc/0006017).
- LIGO–Virgo–KAGRA, [arXiv:2509.08099](https://arxiv.org/abs/2509.08099) (GW250114's ringdown bounds).
