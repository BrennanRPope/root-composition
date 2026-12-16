# Can the stretch come free from clock sync?

**Tree [4.4.29.21-S](../../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity)

> Brennan, Dec 1, 2026. 21:07: syncing two clocks puts both out of step with their neighbours, "they're all in this dance together". 21:31, "Yes, absolutely", to: can the stretching come for free from clock sync? Of the added rule of 4.4.29.20: "Yes, it feels like a patch." 21:35, on a fixed spacetime budget per cell: "probably correct", but it "could be reworded in a different way that ... hints more at the underlying mechanics". 21:36: "I don't think it's just bookkeeping. I think it's kind of like action ... where it's just going to do the thing that's the cheapest." 22:05, asked whether each point's clock should become a whole frame: "Make it a frame". Axiom 2 now says so (docs/AXIOMS.md).

**Result. Not from syncing rates, however the sync ripples. Yes, if what each point syncs is a whole frame, its clock and its three rulers together, and the sync cost is the cheapest-shape kind that doesn't charge for moving points.** Then space stretches by exactly as much as clocks slow (γ = 1). The cost form is chosen: the Fierz–Pauli kind, general relativity's own assumption, so γ = 1 is expected rather than a separate success; Lean checks the last step (`frame_sync_gamma_one`), with the field equation as a hypothesis. Brennan's fixed spacetime budget per cell comes out of it rather than going in: where nothing pushes on the rulers, the cheapest shape has rate × length = 1, and inside a star, where pressure pushes on them, the budget breaks, just as general relativity says. It needed one widening of axiom 2: each point carries its own rulers as well as its own clock, synced with the clock as one piece. Brennan said yes (22:05, "Make it a frame"), so this is now a core result. **With it, Mercury turns its full 42.98″ too, with no number fitted beyond that chosen cost:** frame sync sets space to first order, which is all Mercury needs of space, and the lift already sets the clock's second order (step 6). It is also known physics: it is the route Fierz and Pauli (1939), Feynman and Deser took to general relativity.

**Read this with one caution (two reviews, Dec 8, 2026).** "No number tuned" is true, but the cost that does the work, one that charges nothing for relabelling points, is general relativity's own defining assumption (diffeomorphism invariance; with a spin-2 field it gives Einstein's equation by the Fierz–Pauli and Deser route). So γ = 1, the 1.751″ and the 42.98″ are general relativity's numbers reached by general relativity's assumption: expected, and not a separate success for the theory. What is ours is the reading of that field as each point's synced frame.

![The dance ripples outward; rate sync gives a stretch far too small; frame sync's γ is free until the cost is fair to moving points; the fixed budget per cell; one cheapest cost over the net; three ways compared](figures/ss1_sync_stretch.png)

## The journey

**1. Brennan's dance (panel 1).** Hold one clock slow and let every other clock step toward its neighbours' average. The offset ripples outward, five cells after ten steps, thirteen after a hundred, and settles into Newton's 1/r. So his hunch about the dance is right: sync makes an effect far away. The question is whether it stretches anything.

**2. Syncing rates alone can't stretch space enough (panel 2).** Let every link's length be free too, with a spring holding it at 1 and a sync cost that weakens on longer links. The links do stretch, but by the square of the clock slope: U²/r⁴, where general relativity needs U itself, 1/r. The reason is one of the axioms. With no shared clock, only differences between clocks are real; add the same amount to every clock and nothing changes. So sync can only ever see slopes, never a clock's offset itself, and a stretch that follows U needs the offset (Lean: `shift_blind`). That is why the rule of 4.4.29.20 felt like a patch: it ties the length to the offset, which sync of rates can't see.

**3. Syncing whole frames (panel 3).** One complex dial is one time and three space directions (C47), so a "clock" at that level can be a whole frame: a clock and three rulers. Sync frames instead of rates, with the most general sync cost that every moving observer agrees on: four free numbers. With the four numbers free, γ comes out free too (0, 1/4, −1/6, 7/30 for different choices), so the test can tell. Then ask one thing only: the cost must not charge for moving points, because moving points is only relabelling (4.4.29.20 proved that moving points changes no shape). That fixes the cost's numbers (exact computer algebra), to the one known as Fierz–Pauli, and the static mass then gives ruler part = clock part: **γ = 1** (Lean: `frame_sync_gamma_one`). The mass pushes only on the clock part; the rulers come along because a frame's clock and rulers sync as one.

**4. The fixed spacetime budget (panel 4).** Schwarzschild's solution keeps rate × radial length fixed (g_tt·g_rr = −1, with r the radius read from sphere areas). As a rule on its own it works only with the right clock rate. With the rate the axioms give (e^(−M/r), from the lift), it bends light fully but turns Mercury only two thirds. With rate² = 1 − 2M/r it is exactly Schwarzschild, horizon and all. And it fails inside a star: at the centre of a dense uniform star it is 0.31, not 1, because it needs pressure equal to minus the density, which matter doesn't have (Jacobson, 2007). Applied in every direction it is the patch of 4.4.29.20. So the budget isn't a rule to add; it is a pattern that shows up where nothing pushes on the rulers.

**5. One cheapest cost over the net (panel 5).** Put clock jumps and cell-size jumps into one cost on the lattice: a·dΦ² + b·dΨ² + c·dΦ·dΨ, with the mass slowing clocks. Its cheapest shape has γ = −c/(2b) at every node, exactly. So "cheapest" alone does not fix γ; two numbers in the cost do (1, 0.5, 0, −1 for different choices). Frame sync's fair cost is the one with c = −2b and no clock stiffness of its own: 8Ψ(2Φ − Ψ) per wave, which gives γ = 1 (Lean: `cheapest_ratio`), and the budget then follows at first order wherever nothing pushes on Ψ. Its size term is negative, so the "cheapest" shape is a balance point rather than a bottom, the way mechanics' action and general relativity's own action work. Brennan's "kind of like action" is the right word.

**6. Mercury's full turn (panel 4, last bars).** Mercury needs space only to first order (γ) but the clock to second order (β). Frame sync supplies γ = 1. The clock's second order is already in the axioms: the lift composes many small slowdowns by multiplying them, so the clock rate is e^(−U), which has β = 1 (4.4.29.18). Put together, exact light paths and orbits give light bending 1.0000 and Mercury 1.0000 of measured: 1.751″ and 42.98″ a century. Swap the lift's exponential for a clock rate straight in U and Mercury comes out 4/3 of measured, so the lift is doing real work. The earlier "β = 2" came only from forcing the budget along the radius, which frame sync doesn't ask for: its stretch is the same in every direction.

## What the checks found (one-time run, saved)

| Test | Rule-it-out (written first) | Found | Verdict |
|---|---|---|---|
| T1: sync of rates only | Pass for free stretch only if cells stretch like U | Ripples to 1/r (Newton), but cells stretch like U² (second order) | **No** |
| T2a: frame sync, cost free | γ must be free, or the test can't tell | γ = 0, 1/4, −1/6, 7/30 for different costs | Test can tell |
| T2b: frame sync, cost fair to moving points | Must force γ = 1 with nothing tuned | Fierz–Pauli cost; ruler part = clock part, γ = 1 | **Yes** |
| T3: fixed budget per cell | Must give γ = 1 and β = 1 with nothing tuned | Along the pull with the lift's rate: Mercury 2/3. With rate² = 1 − 2M/r: exact Schwarzschild. Fails inside stars (0.31) | Not a rule; a consequence |
| T4: one cheapest cost, clocks and sizes | Must fix γ = 1 with nothing tuned | γ = −c/(2b); fixed only by frame sync's fairness | Cheapest + fair = yes |
| T5: Mercury with frames + the lift | Must give light and Mercury in full with nothing tuned; without the lift, Mercury must miss | 1.0000 and 1.0000; with a clock straight in U, Mercury 1.3333 | **Yes** |

Full printout: [checks_output.txt](checks_output.txt).

## Wordings for the budget, hinting at the mechanism

Brennan asked for a way to say it that hints at what's underneath. Three, tied to the theory's own words; none is added to anything:

1. **The log:** "Each cell writes its log at a fixed pace through spacetime: when its clock slows, the same entries spread over more room."
2. **The frame:** "A cell's clock and its rulers are synced as one piece: slow the clock and the rulers give by the same amount."
3. **The cheapest shape:** "The net settles where clock jumps and size jumps balance: a slowed clock is paid back by a stretched cell."

## What it means for the hunt

- The stretch comes for free once each point carries rulers as well as a clock. Brennan widened axiom 2 to say so (own clock → own frame, Dec 1, 22:05). With it, γ = 1, the budget, and its failure inside matter all follow, and the same cost predicts gravity waves at light speed with two polarisations. Its known completion, letting the frames' own sync count toward the cost (Deser, 1970), is full general relativity, with a horizon and GR's shadow, unlike the patch.
- β (Mercury's second-order piece) is not reached by a quadratic cost, but the lift gives it: with frames and the lift together, Mercury turns in full (T5). The β = 2 seen in step 4 belongs to the radial budget only, which frame sync doesn't impose. Open: whether frame sync's own self-sync (Deser's completion) agrees with the lift's e^(−U) at second order. General relativity's does.
- The patch of 4.4.29.20 is no longer needed for light or Mercury. Its own predictions (no horizon, a shadow 4.6% wider) come from its exact form past first order and stay a forced fit there; frame sync's known completion has a horizon instead.

## Assumptions

- Linear (weak) fields for T2 and T4; a static point mass that pushes only on the clock part (no pressure). Couplings to energy follow the unproven piece "every mass slows its clock the same way" (docs/AXIOMS.md, section 4).
- T1's spring and sync costs are one simple choice; the U² scaling follows from the shift symmetry for any cost built from differences.
- T2's "same for every moving observer" uses the dial's boosts (velocity addition is the operation, C10) and one complex dial = 1 + 3 (C47, checked numerically only).
- T2 is exact computer algebra (sympy); T3 is exact geodesics to 40 digits; T4 is a 25³ lattice solved directly.
- The frame step (a clock plus three rulers per point) is axiom 2 as widened on Dec 1 (Brennan's yes), not derived here. The cost's lowest-order (quadratic) form is a choice; Mercury's second order comes from the lift, not from the cost.
- T5 (Mercury) uses frame sync's first-order space part with the lift's clock rate e^(−U); the second-order space part does not enter Mercury at this order.

## Lean

`FusedAlgebra/Topics/Lean_4_4_29_21__SyncStretch.lean` (core Lean, no mathlib): `shift_blind`, `frame_sync_gamma_one`, `cheapest_ratio`. The γ = 1 of a rate × length = 1 rule to first order is `SpaceCurve.first_order_stretch` (4.4.29.20).

## Known vs new

- **Known:** Fierz–Pauli (1939), the unique fair quadratic cost for a symmetric tensor field; Feynman's *Lectures on Gravitation* (1962) and Weinberg (1964) on why a spin-2 field gives full light bending; Deser (1970), self-coupling gives full GR; frames as the variable (Kibble 1961; teleparallel gravity); g_tt·g_rr = −1 needs T^t_t = T^r_r (Jacobson, *Class. Quantum Grav.* 24, 2007); Schwarzschild's uniform-density interior (1916); the conformal-factor problem of GR's action (Gibbons, Hawking and Perry, 1978).
- **Reframing:** "only differences between clocks are real" as the reason rate sync can't stretch space; the budget as a consequence of the cheapest fair cost rather than a rule; local clocks becoming local frames at the complex-dial level.
- **New (to the theory, small):** the negative result for rate sync with its Lean form, the comparison of the three routes on one page, and Mercury's β from the lift rather than from the field's self-coupling. The exponential clock with γ = 1 at first order is known physics too (it is the first-order content of Yilmaz 1958 and of general relativity in isotropic form).

## Files

- [checks.py](checks.py) → [checks_output.txt](checks_output.txt), [results.json](results.json): the one-time run (about 40 seconds; numpy, scipy, sympy, mpmath).
- [figure.py](figure.py) → [figures/ss1_sync_stretch.png](figures/ss1_sync_stretch.png).
