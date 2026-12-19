# The throat: what sits where a black hole would be

**Tree [4.4.29.26-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity) · **forced fit**

> **Retired patch (Dec 2, 2026).** This page rests on the exponential clock and rulers (C74), which Brennan retired on Dec 2 at 04:28 after it missed GW250114's ringing ([4.4.29.29](../4_4_29_29__spin-check/README.md), C79). Frame sync kept fair at every order gives general relativity's horizon, not a throat ([4.4.29.30](../4_4_29_30__ruler-check/README.md), C80). Kept as a result about the patch.

> Brennan, Dec 1, 2026, 23:53, on the throat that the flagged exponential clock puts where a horizon would be: "Mm, let's look at that." Stored earlier on the same call: "I'm hoping that nothing goes to infinity is the answer. But I'd also like to know a little bit more about that." Background: five minutes before, he had the exponential clock and rulers added as a flagged patch ([AXIOMS.md](../../../../../docs/AXIOMS.md), C74). Its known costs were no horizon, a shadow 4.6% wider and neutron stars about 1% redder. This page asks what is there instead, and runs it against the telescopes and the detectors.

**Result. The throat is real, nothing blows up at any place, and the ringdown is the test that hurts.**

- **The throat:** the spheres round a dense body shrink to a smallest one and then grow again. The smallest sits where the clock has slowed by exactly one factor of e (U = 1), with area radius eM = 2.72 M, 1.36 times the horizon it replaces. The voice summary's "about half" was wrong; its "1.36" was right.
- **Nothing infinite at any place:** every curvature scalar, the clock and the rulers stay finite everywhere.
- **But one thing does go to infinity:** beyond the throat a body falls into a growing bag, and reaches its far end in finite time of its own, about one M. There the sideways tide on it grows without bound, while outside clocks see it freeze. No curvature scalar shows this; only a falling body's own stretch does. So the answer to "does nothing go to infinity?" is: nothing at a place, but the far end of the bag tears a faller apart. Kept.
- **The tests:**
  - The shadow comes out 4.6% wider. Sgr A* allows that at about 1.4σ, and M87* easily.
  - Echoes are none, as LIGO sees.
  - The tidal Love number is 0, as LIGO sees.
  - No surface glow, as Sgr A* demands.
  - **The ringdown tone comes out about 4% lower than general relativity's, where GW250114 allows about 2%.** This is a rough test-field number for a body that doesn't spin, so it is a warning rather than a kill, but it is the first strong-field test the patch fails on its face.

![The throat: area radius against r, smallest at eM; curvature scalars stay finite while the tide on a faller grows like 1/r⁴ at the far end; the wave barrier, which falls to zero inward so nothing echoes; the shadow, 4.6% wider than general relativity's](figures/th1_throat.png)

## The journey

The rule for this page: look first for whatever goes to infinity, because that is what Brennan hoped wouldn't, and keep it if it's there.

**1. Curvature (T1).** For the exponential metric ds² = −e^(−2M/r) dt² + e^(2M/r)(dr² + r² dΩ²), sympy gives the Kretschmann scalar 4M²(7M² − 16Mr + 12r²) e^(−4M/r)/r⁸. Its largest value anywhere is 0.733/M⁴, at r = 0.442 M, and it falls to zero both far away and as r → 0. The Ricci scalar is −2M² e^(−2M/r)/r⁴, also finite. The clock e^(−M/r) and the rulers e^(M/r) are finite and nonzero for every r > 0. On this test nothing goes to infinity at any place a body can be. Schwarzschild's Kretschmann, by contrast, is infinite at its centre.

**2. The throat (T2).** A sphere at r has area 4πR² with R = r e^(M/r). Its slope is e^(M/r)(1 − M/r), zero at r = M. That is where U = M/r = 1, so the clock runs at 1/e of a far clock. In the model's own words, the throat is the place where one step inward stretches the rulers by exactly as much as it shrinks the radius. Outside it, stepping in makes spheres smaller; inside, the stretch wins and spheres grow. R there is eM = 2.718 M. In this same r, Schwarzschild's horizon sits at r = M/2 with area radius 2M, so the throat is at twice that r and 1.36 times that size. A horizon's clock runs at 0; the throat's runs at 0.37. Boonserm et al. (2018) found the same throat and called it traversable.

**3. Beyond the throat (T3).** Inward of r = M the spheres grow again without bound, a second region turned inside out: a bag. Standing still, its far end (r → 0) is infinitely far away: the ruler distance from the throat to r = 0.05 M is already 1.4 million M. Falling in from rest far away, though, a body crosses from the throat to the far end in only 1.02 M of its own time, because near the end it moves at dr/dτ → 1 in this r. Seen from outside, the same fall takes forever: outside time to r = 0.3, 0.2, 0.15 M is 54, 580 and 8,300 M, and light from the body is redshifted by e^(M/r) without limit. The far end plays a horizon's part (clock rate 0, outside time infinite, surface gravity 0), but at infinite area instead of a finite one.

Then the rule-it-out test. The tidal stretch across a falling body, sideways, is R_tθtθ + γ²v²(R_tθtθ + R_rθrθ), with γ² = E² e^(2M/r). The bracket is −M² e^(−2M/r)/r⁴; in Schwarzschild it is exactly zero, which is why there the boost drops out. Here it doesn't, so the sideways tide on a body falling from rest grows like M²/r⁴: 0.86, 123, 10,000 and 1.2 million (in units of 1/M²) at r = 1, 0.3, 0.1 and 0.03 M. The curvature scalars miss this because they are averages that the boost leaves alone; a body's own stretch does not. **So something does go to infinity: the tide on a faller, at the far end, reached in finite time.** That is a singularity of the kind relativists call a tidal or "p.p." singularity, sitting on a horizon-like edge. It is honest bad news for "nothing goes to infinity" and is kept.

**4. Where infalling matter and its energy go.** Infalling gas meets no surface at the throat. It passes through, keeps falling, and piles up at the far end, where outside clocks see it frozen and infinitely dim. So there is no hot surface to shine. That is what Broderick and Narayan's argument for Sgr A* requires: a body that swallows gas, with less than 0.4% of the accretion power coming back out (Broderick, Loeb and Narayan 2009). The throat passes it the same way a horizon does. The EHT's own line that "a thermal surface can be ruled out" is aimed at surfaces, and we have none. The pile-up at the far end, and what its own weight would do, isn't modelled here.

The energy books balance in a familiar way. Feed this metric into Einstein's equations and the source they need is a field with negative energy density, −(∇U)²/(8π e^(2U)) (Boonserm et al. call it a phantom scalar). In the weak field that is exactly Newton's gravitational field energy, −(∇Φ)²/(8πG), the negative energy every textbook gives the field round a mass. So the "exotic matter" is gravity's own field energy, counted as a source. That was Yilmaz's reading from the start (his t^μν), not ours.

**5. The photon ring and the shadow (T4).** Light circles at r = 2M, area radius 3.297 M (general relativity: 3 M). The shadow's radius is the critical impact parameter, b = r e^(2M/r) at r = 2M, so 2eM = 5.437 M against 3√3 M = 5.196 M. That makes it **4.63% wider**, confirming 4.4.29.23. Against the telescopes:

- **Sgr A\*:** the EHT's deviation δ is −0.08 ± 0.09 (VLTI prior) or −0.04 ± 0.09 (Keck prior), 68% (EHT Paper VI, 2022). Our +0.046 is about 1.4σ and 1σ above them: allowed, leaning against us.
- **M87\*:** within about 17% (Psaltis et al. 2020): easily allowed.

A sharper picture of Sgr A* (ngEHT, a space baseline) could tell 4.6% apart.

**6. The ringdown (T5).** After a merger the new body rings at frequencies set by its light ring. For a test scalar wave, third-order WKB (Iyer and Will 1987) reproduces Schwarzschild's ℓ = 2 tone, M ω = 0.4832 − 0.0968i, against the known 0.4836 − 0.0968i. On the exponential metric it gives 0.4636 − 0.0924i: **tone 4.1% lower, damping 4.6% slower**. At ℓ = 10 and 30 both shifts settle at −4.4%, which is just 1/b, the shadow's 4.6% turned upside down. That eikonal limit doesn't depend on what kind of wave rings, only on the light ring.

Against the detectors:

| measurement | δf₂₂₀ (fractional shift of the tone) |
|---|---|
| GWTC-3 | 0.02 ± 0.07 (90%) |
| GWTC-4.0, joint | 0.00 +0.03/−0.02 |
| GW250114 alone | 0.02 ± 0.02 |

Our −0.04 sits outside the last two. Taken at face value, the ringdown rules the patch out.

Three things stand between face value and a verdict:

- The real remnants spin (about 0.7 for GW250114) and ours doesn't. A spinning exponential metric isn't settled.
- The real waves are spin-2, and the patch has no field equations of its own to give their equation.
- The detectors measure the shift against general relativity's prediction from masses fitted with general relativity's waveforms.

The eikonal argument says the shift tracks the light ring whatever the wave, so spin is the main hope. This is rough, and I'd want the maintainer's approval before building a real solver.

**7. Echoes (T5).** A horizonless body with a surface or a second barrier would send back echoes after the ringdown. Here the wave barrier falls to zero inward of its peak (2.8 × 10⁻⁵ at r = 0.3 M, smaller beyond), and the wave coordinate runs to minus infinity at the far end. So waves going in are swallowed as at a horizon, and nothing comes back. **No echoes**, which matches LIGO, Virgo and KAGRA, who find none (GWTC-3, GWTC-4.0). The 2016 claim of echoes (Abedi, Dykaar and Afshordi, about 2.5σ) faded in reanalysis (Westerweck et al. 2018).

**8. Tides in the inspiral (T6).** Because clock rate times ruler length is exactly 1 here, a static scalar field obeys flat space's equation, (r²φ′)′ = ℓ(ℓ+1)φ. The body's response, r^−(ℓ+1), has infinite energy at the far end, so a regular field has none. **The tidal Love number is 0, the same as a black hole's.** No inspiral fingerprint at this level. The best bound, Λ̃ < 35 from GW250114 (Andrés-Carcasona and Caneva Santoro 2025), can't tell us from general relativity. Exotic compact objects near the horizon have small negative Love numbers that fade logarithmically (Cardoso et al. 2017), but their formulas assume a surface just outside 2M and don't apply to a throat at 2.7 M.

## What the checks found (one-time run, saved)

[checks.py](checks.py), output in [checks_output.txt](checks_output.txt), numbers in [results.json](results.json), figure from [figure.py](figure.py). Run with `python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_26__the-throat/checks.py`.

| check | what it tests | finding | against data |
|---|---|---|---|
| T1 | curvature scalars, clock, rulers | all finite everywhere (Kretschmann ≤ 0.733/M⁴) | n/a |
| T2 | the throat | at r = M (U = 1), area radius eM = 1.36 × horizon, clock 1/e | n/a |
| T3 | beyond the throat | a bag; far end reached in 1.02 M of a faller's time; **sideways tide → ∞ like 1/r⁴** | kept as a miss |
| T4 | photon ring, shadow | ring 3.297 M, shadow +4.63% | Sgr A* ~1.4σ high; M87* fine |
| T5 | ringdown (test scalar, WKB-3), echoes | tone −4.1% (ℓ=2), −4.4% eikonal; damping −4.6%; no echoes | **tone outside GW250114 and GWTC-4.0**; echoes fine |
| T6 | tidal Love number (test scalar) | 0 | fine (Λ̃ < 35) |

## What it means

- Brennan's hope half holds. There is no infinite curvature at a centre, and no place where the clock or rulers break. But the patch moves the trouble rather than removing it: a faller is torn apart at the frozen far end of the bag, in its own finite time. A model that wants nothing infinite still has to say what happens there. Plausibly that is where the axioms, not the patch, take over: a cell cannot be stretched without limit.
- The throat is easy to say in the model's terms: it is where the clock has slowed by one e-fold. Every shift on this page (shadow, ring, ringdown) comes from the same place, the light ring sitting at U = ½, a little farther out than general relativity's.
- The sharpest test is the ringdown, not the shadow, and on its face it goes against the patch. That is useful: it is the patch, C74, that is on trial, not the axioms, because the axioms alone don't fix the strong field (4.4.29.20). If the spinning, spin-2 version still comes out 4% low, the exponential clock is ruled out as the strong-field completion, and the hunt has to look for one that matches general relativity closer to the light ring.

## Assumptions

- The exponential metric, as the flagged patch C74 gives it, is taken as the geometry; nothing here derives it.
- The body does not spin. Real remnants do.
- Ringdown and Love number use a massless test scalar on the fixed geometry, not the theory's own spin-2 waves (the patch has no field equations to give them). The ringdown uses third-order WKB, checked on Schwarzschild to 0.1%; it is a rough estimate.
- Infalling matter is followed as test bodies on geodesics; its back-reaction and the pile-up at the far end are not modelled.
- The energy reading (field energy = Newton's) uses the weak-field limit.
- The comparisons treat the detectors' δf₂₂₀ as a shift from general relativity at fixed mass and spin, which is how the analyses define it; our mass and spin inferred from the inspiral would match general relativity's at leading order.
- Everything here is checked numerically or symbolically (sympy); nothing new in Lean.

## Forced fit

- **Tuned:** nothing on this page; but it stands entirely on the exponential clock and rulers, the flagged patch C74, which was chosen to make curvature fall out and to match the weak-field tests, not derived from the axioms.
- **Against:** EHT shadows of Sgr A* and M87*; LIGO–Virgo–KAGRA ringdown (GWTC-3, GWTC-4.0, GW250114), echo searches and tidal bounds; Sgr A*'s missing surface glow.
- **Where it broke:** the ringdown. The tone comes out about 4% below general relativity's where GW250114 allows about 2% (test scalar, no spin; not yet a verdict). The shadow is allowed but leans 1.4σ high for Sgr A*. And a faller meets an unbounded tide at the far end of the bag.

## Known vs new

- Known: the exponential metric and its weak-field match (Papapetrou 1954; Yilmaz 1958); its throat at r = M, traversable, with no horizon, finite curvature, photon sphere at r = 2M, and its phantom-scalar source (Boonserm, Ngampitipan, Simpson and Visser 2018); the field-energy reading of that source (Yilmaz); WKB quasinormal modes (Schutz and Will 1985; Iyer and Will 1987); zero Love numbers for black holes (Binnington and Poisson 2009; Damour and Nagar 2009, not re-checked here) and Love numbers of exotic compact objects (Cardoso et al. 2017); the no-surface argument (Broderick and Narayan 2006; Broderick, Loeb and Narayan 2009) and its critique (Carballo-Rubio et al. 2018).
- Probably not in print (unsure): the numbers here for this metric's shadow against the EHT, its ringdown shift (−4.1%, −4.4% eikonal) against GW250114, its zero scalar Love number via AB = 1, and the unbounded tide on a radial faller at the far end. The search found no published EHT, gravitational-wave or Love-number test that names the exponential metric. Novelty: unsure; the methods are standard.
- Ours: reading the throat as "the clock slowed by one e-fold", and putting the patch on trial through its ringdown.

## Sources

Checked by a research pass on Dec 1–2, 2026; where a journal reference wasn't confirmed, the arXiv number is given.

- Boonserm, P., Ngampitipan, T., Simpson, A., Visser, M. (2018), "Exponential metric represents a traversable wormhole", arXiv:1805.03781. Papapetrou, A. (1954), Z. Phys. 139, 518. Yilmaz, H. (1958), Phys. Rev. 111, 1417.
- Event Horizon Telescope Collaboration (2022), "First Sagittarius A* EHT Results. VI. Testing the Black Hole Metric", ApJL 930, L17, doi:10.3847/2041-8213/ac6756. Psaltis, D. et al. (2020), Phys. Rev. Lett. 125, 141104. Vagnozzi, S. et al. (2023), arXiv:2205.07787.
- LIGO–Virgo–KAGRA (2021), GWTC-3 tests of general relativity, arXiv:2112.06861 (ringdown numbers via the review arXiv:2511.15890); (2026) GWTC-4.0 tests III, arXiv:2603.19021; (2026) "Black hole spectroscopy and tests of general relativity with GW250114", Phys. Rev. Lett. 136, 041403, arXiv:2509.08099.
- Abedi, J., Dykaar, H., Afshordi, N. (2017), Phys. Rev. D 96, 082004. Westerweck, J. et al. (2018), Phys. Rev. D 97, 124037.
- Cardoso, V., Franzin, E., Maselli, A., Pani, P., Raposo, G. (2017), Phys. Rev. D 95, 084014. Andrés-Carcasona, M., Caneva Santoro, G. (2025), arXiv:2512.01918. Chia, H. S. et al. (2023), arXiv:2306.00050.
- Broderick, A. E., Narayan, R. (2006), ApJ 638, L21. Broderick, A. E., Loeb, A., Narayan, R. (2009), ApJ 701, 1357. Carballo-Rubio, R., Di Filippo, F., Liberati, S., Visser, M. (2018), Phys. Rev. D 98, 124009.
- Schutz, B. F., Will, C. M. (1985), ApJ 291, L33. Iyer, S., Will, C. M. (1987), Phys. Rev. D 35, 3621.
