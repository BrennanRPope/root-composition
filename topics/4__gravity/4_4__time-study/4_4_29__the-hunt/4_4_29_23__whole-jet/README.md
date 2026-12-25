# The whole jet on the gravity clock

**Tree [4.4.29.23-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity) · **forced fit**

> **Retired patch (Dec 2, 2026).** The strong-field part of this page rests on the exponential clock and rulers (C74), which the maintainer retired on Dec 2 at 04:28 after it missed GW250114's ringing ([4.4.29.29](../4_4_29_29__spin-check/README.md), C79) and frame sync kept fair at every order gave general relativity instead ([4.4.29.30](../4_4_29_30__ruler-check/README.md), C80). The first-order results stand; the rest is kept as a result about the patch.

> Brennan, Dec 1, 2026. 22:35: "not just titration, but again, like the whole jet. I wanna look at the whole the whole enchilada." Earlier on the same call: "this whole time I've been trying to say that I think it is like... strings in the sense that there's this infinite, um, dimensional view, that needs to be accounted for." 22:38: "how would ... the idea of strings map onto this concept we've already found? Like, if you look at the vector space of a string being plucked how does that map onto the phenomenon? Does it fit? Well, already at the lower levels?" 22:40: chain it on, "if the results come back in a favorable way".

**Result. The operation fixes the whole jet of the gravity clock, every order, with nothing chosen, and the tower stops there.** Composing many small clock slowdowns with the operation gives the lift, e^(−U), in any order of syncing; with the rulers composing the same way (e^(+U)) that is a clock and rulers known since Papapetrou (1954) and Yilmaz (1958) as the exponential metric. Its jet agrees with general relativity's at every order the solar system can see (the clock to U², the rulers to U¹) and parts from it from the clock's U³ and the rulers' U² on. Those differences are far too small to see near the Earth or Sun (a clock-rate gap of 10⁻³¹ at GPS, 0.7 micro-arcseconds of extra light bending at the Sun), about 10⁻⁶ of the double pulsar's periastron advance, and only become large in strong fields: a neutron star's redshift 1% higher, a black hole shadow 4.6% wider, and no horizon at all. **Every rung above the lift is ruled out**: as a rule for composing slowdowns because powers and towers depend on grouping (Lean), and as one more lift on the clock because each rung adds a sixth to Mercury's turn, 7″ a century, hundreds of times what is measured. **Strings:** frame sync on a chain of clocks has exactly a plucked string's shapes, and it rings 1 : 2 : 3 like a string at low levels, but only if a clock's rate of change carries momentum. The relaxing sync used so far for gravity's statics can't ring, so it can't carry gravitational waves, which the Hulse–Taylor pulsar's orbital decay shows gravity does.

![Each rung above the lift adds 7″ to Mercury; the clock's jet order by order against GR; how big the difference is, body by body; neutron star redshift and the black hole shadow](figures/wj1_whole_jet.png)

## The journey

**1. Can a higher rung compose clock slowdowns? (rule-it-out, J1a)** Frame sync builds a slow clock out of many small slowdowns from many links. Whatever rule joins them, the answer can't depend on the order the links were synced in. The operation passes (it is associative). Powers fail: (2³)² = 64 but 2^(3²) = 512; towers fail worse, 256 against 65536 for four 2s (Lean: `power_not_assoc`, `tower_grouping`). So no rung above multiplication can be the joining rule (as C31 found for jets in general).

**2. The operation's own limit is the lift (J1b).** Join 10, 100, 1000, 10000 small slowdowns adding up to U = 0.3, in random groupings: every grouping agrees to 10⁻¹⁵, and the total slope tends to e^(−U) = 0.7408. So the clock's whole jet, 1 − U + U²/2 − U³/6 + …, is fixed by the operation alone. The exponential already is an infinite jet: every Taylor coefficient is set by one number.

**3. Nesting the lift once more is ruled out by Mercury (J1c, panel 1).** The other way to read "the next rung" on the clock is one more lift: clock = exp of (e^U − 1) instead of exp of U, and so on up. The first nesting changes the clock's U² term, which is exactly what Mercury measures. Each rung takes ½ off β and adds a sixth to Mercury's turn: 42.98″, 50.1″, 57.3″, 64.5″ a century. Mercury agrees with 42.98″ to far better than a sixth (the perihelion bound alone holds |2γ − β − 1| below 3 × 10⁻³; Will 2014). So the tower stops at the lift: it doesn't wash out, it is ruled out.

**4. The whole jet against general relativity (J2, panel 2).** With rulers composing like clocks (stretches multiply, 4.4.29.16 Lean), the clock is e^(−2U) and the rulers e^(+2U) in the metric. Order by order:

| order | clock, lift | clock, GR | rulers, lift | rulers, GR |
|---|---|---|---|---|
| U¹ | −2 | −2 | 2 | 2 |
| U² | 2 | 2 | 2 | 3/2 |
| U³ | −4/3 | −3/2 | 4/3 | 1/2 |
| U⁴ | 2/3 | 1 | 2/3 | 1/16 |

The clocks agree exactly when n · n! = 4^(n−1), which holds for n = 1 and 2 only (Lean: `jets_agree_first_two`, `jets_split_from_three`). The lift's series converges for every U, however strong; GR's clock series stops converging at U = 2, the strength of a horizon. That is the same fact as "the lift has no horizon".

**5. Correcting the last report's baseline (J2).** The last report said a clock straight in U "misses Mercury by a third". It overshoots: the baseline was g_tt = 1 − 2U exactly, which has β = 0 and gives 4/3 of Mercury's turn. A clock rate of 1 − U (g_tt = (1 − U)²) has β = ½ and gives 7/6. The lift has β = 1 and gives 1, like GR.

**6. Where the two jets part: the spacetime budget (J3).** Clock rate times ruler length is exactly 1 for the lift at every order. In GR it is 1 − U²/4: GR spends a quarter of U² of the budget. Both are "sync across the stretched net": GR's own clock satisfies it exactly on GR's own stretched space, and if clocks sync across the stretched net with the budget kept, the rest state is again the lift (computer algebra). So the whole difference between the lift and GR past the solar system is one thing: whether the budget leaks at U².

**7. Sizes (J4, panel 3).** The clocks' rates differ by U³/12:

| place | U | rates differ by |
|---|---|---|
| GPS orbit | 1.7 × 10⁻¹⁰ | 4 × 10⁻³¹ |
| Earth's surface | 7.0 × 10⁻¹⁰ | 3 × 10⁻²⁹ |
| Mercury's orbit | 2.6 × 10⁻⁸ | 1 × 10⁻²⁴ |
| Sun's surface | 2.1 × 10⁻⁶ | 8 × 10⁻¹⁹ |
| white dwarf (Sirius B) | 2.6 × 10⁻⁴ | 1 × 10⁻¹² |
| neutron star surface | 0.17 | 4 × 10⁻⁴ |

Light bending (exact light paths): lift 4 M/b + 4π (M/b)², GR 4 M/b + 15π/4 (M/b)² (the same code recovers GR's known 15π/4). Grazing the Sun the gap is 0.73 micro-arcseconds.

**8. Strong fields (J4, panel 4).** Neutron star surface redshift, compactness M/R: 0.10 → +0.2%, 0.17 → +1.0%, 0.25 → +3.7%, 0.30 → +8.6% for the lift over GR. Black hole: shadow radius 2e M = 5.437 M against GR's 3√3 M = 5.196 M (+4.6%); last stable orbit at 6.34 M against 6 M; and no horizon: a throat at e M, a traversable wormhole (Boonserm, Ngampitipan, Simpson and Visser, 2018).

**9. Chained on: the binary pulsars (J5).** Written against orbital frequency, so no choice of coordinates enters, a nearly circular orbit's periastron advance per orbit is k = 3x + 13.5x² for GR (the same code recovers GR's known 27/2) and 3x + 14.5x² for the lift, x = (GMΩ/c³)^(2/3). At the double pulsar (x = 4.4 × 10⁻⁶) that moves the advance by 1.4 × 10⁻⁶ of itself, about 7% of GR's own second-order term, which Kramer et al. (2021) say the double pulsar's timing must include. But the advance is also what fixes the stars' total mass, so a change this size only shifts the inferred mass by 10⁻⁶, and the other mass measures cross-check GR at 1.3 × 10⁻⁴ (Kramer et al. 2021). **Too small to see today.** This is a test-mass estimate: the framework has no two-body law yet, so it can't predict the orbital decay itself, nor a gravitational-wave inspiral phase.

## Strings: modes, eigenvectors and the jet

![The shapes sync only rescales; the ringing frequencies against a string's 1 : 2 : 3; a plucked clock under relaxing and ringing sync; the exponential as the meeting point of jets and modes](figures/wj2_strings.png)

**What an eigenvector is, plainly.** Take an operation that acts on whole shapes, like "move each clock toward its neighbours' average". Most shapes come out changed. A few come out the same shape, only scaled up or down. Those are the operation's eigenvectors (own-shapes), and the scale factor is the eigenvalue. A plucked string's harmonics are exactly this for the string's stiffness: a sine with one hump, two humps, three humps. Any pluck is a mix of them, and the list of how much of each is a point in a space with infinitely many directions, one per harmonic: that is the "vector space of a string" Brennan asked about.

**Frame sync has the same shapes (panel 1).** On a chain of 120 clocks with the ends held, sync's own-shapes are the sines with 1, 2, 3, … humps, as on a string.

**Whether it rings like a string depends on how a clock moves (panels 2 and 3).** Three ways, all with the same rest shape (so gravity's static results, which come from the rest shape, can't tell them apart):

- **relax** (a clock moves toward its neighbours, the sync used for 4.4.29.18 and .21): each own-shape just fades, mode n at n² times the rate of mode 1. A plucked clock never swings: zero crossings, none.
- **rotate** (the complex dial, d/dt = i × sync): the own-shapes turn at n² times mode 1's frequency, 1 : 4 : 9. That is Schrödinger's particle in a box, not a string.
- **ring** (a clock's rate of change carries momentum): frequencies 1 : 2.000 : 2.999 : 3.998, a plucked string's series to 0.01% at n = 2, 0.1% at n = 6, 0.4% at n = 12. The net's grain bends the series only near the top (the highest mode is 77 times the first, not 120), which is where discreteness would show. A pluck runs off as a wave and echoes back.

So frame sync fits a plucked string at the lower levels exactly when it rings. **Chained on to the data:** the Hulse–Taylor pulsar's orbit shrinks at 0.9983 ± 0.0016 of the rate GR's gravitational waves predict (Weisberg and Huang, 2016), and GW170817 showed gravitational waves travel at the speed of light to about 10⁻¹⁵ (Abbott et al., 2017). Relaxing sync carries no wave at all, so gravity's sync must ring, at the speed of light. That fixes a gap in the axioms as they stand: they say frames tend to agree, but not whether agreeing has momentum. The data say it does.

**Jets and modes meet in the exponential (panel 4).** The jet is a list of Taylor coefficients at one point; the modes are a list of Fourier coefficients over the whole string. Both are infinite lists, and both are built from one shape: the exponential is the one shape that change (taking a derivative) only rescales, so it is change's own eigenvector. With a real rate, e^(−U) fades: that is the lift, gravity's clock. With an imaginary rate, e^(iks) turns: that is a string mode. Each has a whole infinite jet fixed by one number. So Brennan's "infinite-dimensional view" is already in the operation, through the lift, before any strings are added; whether the net's ringing modes are anything like string theory's tower of particles is a further question, untested here.

## What the checks found (one-time run, saved)

`checks.py` (output in `checks_output.txt`, numbers in `results.json`), all pass:

| test | what it rules out | came out |
|---|---|---|
| J1a | a rung above multiplication as the joining rule | ruled out: 64 vs 512, 256 vs 65536 |
| J1b | the operation's limit being anything but the lift | groupings agree to 10⁻¹⁵; total → e^(−U) |
| J1c | nested lifts (next rungs) on the clock | each adds 7.2″ to Mercury: ruled out |
| J2 | the whole jet differing from GR in the solar system | agrees to U² (clock), U¹ (rulers) |
| J3 | the budget and the stretched-net sync | lift 1, GR 1 − U²/4; feedback keeps the lift |
| J4 | sizes, light bending, neutron stars, black holes | as above; GR's 15π/4 and 6M recovered |
| J5 | the lift showing in binary pulsars | 1.4 × 10⁻⁶ of the double pulsar's advance |
| J6 | frame sync ringing like a string | rings 1 : 2 : 3 only with momentum |

Lean: `WholeJet.power_not_assoc`, `tower_grouping`, `jets_agree_first_two`, `jets_split_from_three` (CausalComposition/Topics/Lean_4_4_29_23__WholeJet.lean).

## What it means

- The higher rungs don't add a tower of corrections. The operation's own limit, the lift, already is the infinite jet, and anything stacked above it breaks Mercury.
- The lift with rulers to match is the exponential metric. It passes every solar-system test, binary pulsar periastron included, and differs from GR only where fields are strong: no horizon, a 4.6% wider shadow, neutron stars a few percent redder. The Event Horizon Telescope's Sgr A* shadow currently allows deviations of roughly ±10%, so the shadow doesn't rule it out yet.
- Whether the full exponential (rulers by the lift past first order) belongs in the core results is the maintainer's call. It would derive 4.4.29.20's patch and commit the theory to no horizons.
- Strings: the net's modes are a string's at low levels if and only if sync has momentum, and the pulsar and gravitational-wave data say it must.

## Assumptions

- The operation joins small clock slowdowns (axiom 1), each link a small step; the lift's limit is exact only as steps shrink.
- Rulers past first order compose like clocks (stretches multiply), giving e^(+U); frame sync itself fixes them only to first order (4.4.29.21). This is the step that makes the whole jet the exponential metric. Not proved.
- "The next rung on the clock" is read two ways (a joining rule; one more lift); other readings aren't tested.
- U is the Newtonian potential GM/(rc²) at the place named; sizes use public masses and radii (Sun, Earth, Sirius B 1.018 solar masses, 5900 km).
- Pulsar comparison: test-mass orbits only, nearly circular; no two-body law and no radiation law exist in the framework yet.
- The chain of clocks (J6) is one-dimensional with fixed ends; the three ways of moving are choices tested side by side, not derived.
- Numbers from the literature are as published: Hulse–Taylor 0.9983 ± 0.0016 (Weisberg and Huang 2016); double pulsar's GR test at 1.3 × 10⁻⁴ (Kramer et al. 2021); GW170817's speed bound (Abbott et al. 2017); the Mercury bound (Will 2014); EHT's ~10% shadow allowance (EHT Collaboration 2022).

## Forced fit

- **Tuned:** no number. One rule is added by hand: past first order the rulers compose like clocks, so rate × length = 1 at every order (4.4.29.20's patch, carried all the way up). On Dec 1, 23:48 the maintainer chose to flag it ("Flag."): it is listed with the core results as a patch and kept as unproven in [AXIOMS.md](../../../../../docs/AXIOMS.md) (C74) until it is checked against observation.
- **Against:** light bending, Mercury's turn and the binary pulsars, all passed with nothing chosen.
- **Where it broke:** nowhere yet. Its cost is the horizon: no horizon, a black hole shadow 4.6% wider, neutron stars about 1% redder. The tests that can break it are the Event Horizon Telescope shadows, LIGO–Virgo ringdowns and echo searches, and the missing surface glow from Sgr A*.

## Known vs new

- **Known:** the exponential metric (Papapetrou 1954; Yilmaz 1958) and its PPN values β = γ = 1; that it has no horizon and is a traversable wormhole with shadow 2eM (Boonserm et al., PRD 98, 084048, 2018); GR's isotropic Schwarzschild metric; second-order light bending 15π/4 (Epstein and Shapiro 1980, and others); the test-mass periastron series 3x + 27/2 x² (from Schwarzschild's (1 − 6x)^(−1/2)); a chain's normal modes and their lattice dispersion (Born and von Kármán); diffusion vs Schrödinger vs wave spectra; non-associativity of powers.
- **Reframing:** the exponential metric as the operation's lift applied to every clock and ruler; the gap from GR as one number, the budget's U²/4 leak; jets and modes as the exponential's real and imaginary faces.
- **New (ours, small):** the rung ladder on the clock (each nested lift adds a sixth to Mercury), ruling out a hyperoperation tower on gravity; the lift's test-mass periastron coefficient 29/2 against GR's 27/2 in frequency form (likely computed before in exponential-metric papers; not checked); that frame sync's statics can't tell relaxing, rotating and ringing apart, and the pulsar data pick ringing.
