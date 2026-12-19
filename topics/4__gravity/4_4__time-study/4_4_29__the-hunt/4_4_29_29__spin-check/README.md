# The spin check: the throat's ringdown and shadow for a spinning body, and reading LIGO's signal with our metric

**Tree [4.4.29.29-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity) · **forced fit**

> Brennan, Dec 2, 2026, 03:12, on the throat page's ringdown coming out about 4% below Einstein's: "Yeah, let's do the spin check. I think that's a good plan." Then, at 03:18, "yes" to reading the signal with our own equations, since LIGO's mass was fitted with Einstein's and might be off. Then, at 03:20, a standing rule for every test: compare against what was observed, not against numbers another theory already inferred. Background: the exponential clock and rulers went in as a flagged patch (C74), and the throat page ([4.4.29.26](../4_4_29_26__the-throat/README.md)) tested it without spin. GW250114's remnant spins at 0.68, so the non-spinning number was only a first look.

**Result. Spin doesn't close the ringdown gap; it widens it, from about 4% to about 15%. Reading the signal with our metric can't rescue it either: our hole rings out about a third too fast whatever its mass and spin, and mass cancels out of that number.**

- **The tone (S3, panel 1).** At GW250114's remnant spin, 0.68, our (2,2) ringing tone sits about 15% below Kerr's at the same mass and spin. The published fit allows +2% ± 2%. Without spin the gap was 4%.
- **How long it rings (S6, panel 2).** The number of cycles before the ringing fades, Q = π f τ, doesn't depend on mass at all. GW250114's ringing lasts as long as a Kerr hole of spin 0.68 predicts. Ours lasts at most 0.68 of that, at any spin from 0 to 0.95; the fit allows down to about 0.90.
- **A lighter remnant only fixes the tone (S6).** To ring at the observed pitch, our remnant would have to weigh about 53 solar masses instead of 62.7. The two holes' masses come from the slow inspiral, where our clock and rulers agree with Einstein's through the first correction. So the merger would have to radiate 19% of the pair's mass instead of 4.7%. Even that leaves the short ringing unexplained.
- **The shadow stays allowed (S4, panel 3).** Spin shrinks our shadow, as it shrinks Kerr's: from +4.6% at zero spin down to between +1.9% and +5.2%, depending on the view. Sgr A*'s bound allows that at 1.5σ or less.
- **What it bounds (S5, panel 4).** The miss is in the rulers, not the clock. The exponential clock equals Einstein's to second order; the rulers part at the second-order term. Write the rulers as e^(2U − cU²): the patch has c = 0 and Einstein has c = 1/2. GW250114 needs c ≥ 0.33. That bound doesn't depend on the spinning construction, because the allowed range starts at zero shift. The solar system can't see c.

![Ringdown tone against spin, ours falling from −4% at zero spin to −15% at 0.68 while GW250114 allows 0 to +4%; ringing sharpness at any spin at most 0.68 of what was seen against an allowed 0.90; the shadow at 17° and 90° views, ours +2% to +5%, inside Sgr A*'s bands; the ringdown tone against the rulers' second-order term c, crossing zero at c = 0.33 with or without spin](figures/sc1_spin_check.png)

## The journey

**1. A spinning version of the metric (S1).** The axioms give the exponential metric for a body at rest. They don't yet give one for a spinning body: that would need the frame-sync equations solved with rotation, which nobody has done here. So this page borrows a recipe. Newman and Janis (1965) found that a complex shift of coordinates turns Schwarzschild into Kerr, and Azreg-Aïnou (2014) cleaned the recipe up so it works for any static metric and keeps light's paths separable. We applied his version to our clock e^(−U) and rulers e^(+U). Four checks:
- The same recipe on Schwarzschild gives Kerr exactly (difference 0, symbolic).
- At zero spin it gives our metric back.
- Far away it drags frames as Lense and Thirring's g_tφ → −2Ma sin²θ/r: the first-order frame dragging that Gravity Probe B and LAGEOS measured, with J = Ma.
- Light keeps a Carter constant, so the shadow can be traced exactly.

The recipe is a choice, not a derivation, so this page carries a forced-fit flag. Close to the hole it fixes how frames drag, and that part nothing here derives.

**2. Light rings (S2).** The ringing of a black hole is set by light orbiting it: the tone is the orbit's frequency times the mode's m, and the fading is how fast nearby orbits peel off, the orbit's Lyapunov exponent (Cardoso et al. 2009). The code finds the prograde and retrograde circular light orbits on the equator. For Kerr it matches Bardeen's formula to 4e-11. The zero-spin Lyapunov exponent matches 1/(3√3) to six digits.

Here is the difference spin makes. For Kerr, spin pulls the prograde orbit inward, from circumference radius 3.00 M to 2.27 M at spin 0.67. Ours barely moves: 3.30 M to 2.99 M. Our throat sits at eM = 2.72 M and has no horizon, so frame dragging has less to work with near it.

**3. Ringdown (S3).** At zero spin the eikonal tone comes out −4.42%, which matches the throat page (−4.4% eikonal, −4.1% at ℓ = 2 by WKB). At spin 0.68 it is −16.6% (−17.1 to −16.2 over the spin's 90% range), or about −15.3% scaled to ℓ = 2 by the zero-spin ratio. The damping time comes out −21%. The eikonal limit is the leading part: Kerr's eikonal tone is 0.553/M at this spin against the real (2,2,0) mode's 0.527/M (Berti, Cardoso and Will 2006). So the numbers here are good to a few percent of themselves, not to the last digit.

GW250114's joint fit gives δf₂₂₀ = 0.02 ± 0.02 (credible level read as 90%). Ours is 9 half-widths outside that; at zero spin it was 3. The earlier, wider GWTC-4.0 joint bound (0.00 +0.03/−0.02) misses it too.

**4. Reading the signal with our metric (S6).** a follow-up question: LIGO reads the remnant's mass with Einstein's equations, so read with ours, might it shift enough to close the gap? There are two numbers in a ringdown, the tone and how many cycles it lasts.
- **The tone** scales as 1/mass. A lighter remnant raises it. At spin 0.68 ours needs 0.847 of the mass: 53.1 instead of 62.7 solar masses.
- **The cycles**, Q = π f τ, don't depend on mass at all. The ratio cancels it. Q depends only on spin, so we scanned every spin. Kerr's Q rises with spin, because the prograde orbit nears the horizon and peels off slowly. Ours peaks at spin 0.45, at 0.68 of the observed Q. The fit allows 0.90 and up.

So no reading of mass and spin makes our ringing match. A lighter remnant can fix the pitch, but it can't make the ringing last longer. The pitch fix would cost a lot too: the two holes' masses are read from the slow inspiral, where our clock and rulers match Einstein's through the first correction (the same Newton term, the same first post-Newtonian terms; 4.4.29.27). That reading carries over, and 33.6 + 32.2 − 53.1 means radiating 19% of the pair's mass, four times Einstein's 4.7%.

**5. The shadow (S4).** For each light orbit in the photon region the code computes the two constants of motion and draws the image an observer at inclination i sees. Then it takes the radius of a circle of the same area. Kerr checks against 3√3 M at zero spin. Ours starts at 2eM (+4.63%). Spin shrinks both. Ours runs from +1.9% (spin 0.94, seen from 17°) to +5.2% (spin 0.94, seen edge on).

The EHT's Sgr A* paper (Paper VI, 2022) gives δ = −0.08 ± 0.09 (VLTI mass prior) or −0.04 +0.09/−0.10 (Keck), at 68%, across its spin range. Ours is at most 1.5σ high (VLTI) and 1.0σ (Keck). The shadow doesn't decide this.

**6. What it bounds (S5).** Which half of the exponential frame moves the light ring? Swap each half for Einstein's in turn. Our clock with Einstein's rulers gives a tone +1.45% off. Einstein's clock with our rulers gives −5.40%. So the rulers are the miss.

As logs, Einstein's clock is −2U − U³/6 and the exponential's −2U: they agree through U². Einstein's rulers are 2U − U²/2 + U³/6 and ours 2U: they part at U². Give the rulers a second-order term, e^(2U − cU²). The tone crosses zero at c = 0.33 with or without spin, since spin only multiplies the shift (×3.76 at 0.68). So GW250114 says c ≥ 1/3; the patch has 0 and Einstein 1/2. Light bending and the Cassini bound fix only the first-order term (the parameter γ), so the solar system is blind to c.

## What it means

- The exponential clock and rulers fail the strongest-field test we have. Spin makes the failure clearer, not smaller.
- The failure has an address: the rulers' second-order term. The clock is fine. Composing rulers exactly like clocks, which is what made the exponential "fall right out", is the step that breaks.
- That points at axiom 2's widening to frames: the rulers may need a sync that isn't a copy of the clock's. Keep deriving; change nothing yet.
- The throat page's unbounded tide past the throat, and now a too-short ringing, both come from the same place: no horizon, and orbits near the throat that peel off too fast.

## Raw or unproven: what each comparison stands on

the project's rule (Dec 2, 2026, 03:20): compare against observations, not against numbers another theory already inferred, and say so where we can't.

| Comparison | What it stands on | Raw or unproven |
|---|---|---|
| Tone, δf₂₂₀ | Kerr's prediction at the mass and spin LVK's Einstein-based fit reads from the whole signal | unproven |
| Cycles, Q = π f τ | the ringing's own pitch and fading, as LVK's fit reports them; mass cancels, and every spin is scanned, so the inferred mass and spin aren't used | nearly raw (still read through LVK's fit, not from the strain) |
| Remnant mass needed | the two holes' masses from the inspiral, read with Einstein's equations, which match ours through the first correction | unproven, likely safe |
| Remnant spin 0.68 | LVK's Einstein-based reading; used for the tone, not for the cycles test | unproven |
| Sgr A* shadow δ | the EHT's ring-to-shadow calibration, built from Kerr simulations | unproven |

The raw version is a fit of the public GW250114 strain itself: damped sinusoids after the peak, with no theory assumed, giving f and τ directly. That is a larger job and waits with the maintainer's approval.

## Assumptions

- The exponential clock and rulers (C74, flagged when this was written and retired on this page's result, Dec 2, 04:28), isotropic coordinates.
- **The spinning metric is the Newman–Janis recipe in Azreg-Aïnou's form**, applied in the coordinates where the exponential metric has g_tt g_rr = −1. It is not derived from the axioms, and a different spinning extension would change the numbers near the throat. It matches Kerr when fed Schwarzschild, and general relativity's frame dragging far away. The ruler bound c ≥ 1/3 doesn't use it.
- Ringdown in the eikonal limit (light-ring frequency and Lyapunov exponent), scaled to ℓ = 2 by the zero-spin WKB ratio. That is good to a few percent of the shift, not exact. No field equation for perturbations is used (the axioms don't give one yet). As on the throat page, the ringing is that of a test field.
- Equal treatment of mass in both models when comparing at "the same mass": the mass seen far away.
- GW250114 numbers from the LVK papers listed below. The remnant (M_f = 62.7 +1.0/−1.1 M☉, χ_f = 0.68 ± 0.01, 90%, NRSur7dq4) and the δ bounds were read through extracted text of the PDFs, not verbatim. The δ bounds' credible level is taken as 90%.
- Checked numerically only; nothing here is proved in Lean.

## Forced fit

- **Tuned:** the spinning extension is an unproven recipe chosen because it gives Kerr from Schwarzschild, not derived. The page also stands on the exponential clock and rulers (C74), flagged then and retired since. The scaling to ℓ = 2 borrows the throat page's zero-spin ratio.
- **Against:** GW250114's ringdown (δf₂₂₀, δτ₂₂₀, and the cycles they imply) and the EHT's Sgr A* shadow.
- **Where it broke:** the ringdown. Spin widens the tone gap to about 15%, and the ringing's length misses by about a third at any spin, so no reading of mass and spin repairs it. The shadow passes. The miss sits in the rulers' second-order term (c = 0 against c ≥ 1/3 needed).

## Known vs new

- **Known:** Newman–Janis (1965) and Azreg-Aïnou's version (2014); light rings and their link to ringdown (Cardoso et al. 2009); Bardeen's light ring (1973); Kerr ringdown fits (Berti, Cardoso and Will 2006); the exponential metric's static shadow 2eM. A rotating exponential metric built this way has likely appeared before (Makukov and Mychelkin's rotating exponential wormhole, 2018, not re-read here).
- **Likely new (unsure):** this rotating metric's ringdown against GW250114 at its measured spin; the mass-free cycles test applied to it; and the bound that the rulers' second-order term must be at least 1/3, against Einstein's 1/2.
- Row C79 in [CLAIMS.md](../../../../../docs/CLAIMS.md).

## Checks

`python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_29__spin-check/checks.py` (about 30 s) writes `checks_output.txt`, `results.json` and `curves.npz`; `python3 figure.py` in this folder redraws the figure.

## Sources

- LIGO–Virgo–KAGRA, "Black hole spectroscopy and tests of general relativity with GW250114", [arXiv:2509.08099](https://arxiv.org/abs/2509.08099) (δf₂₂₀, δτ₂₂₀).
- LIGO–Virgo–KAGRA, "GW250114: testing Hawking's area law and the Kerr nature of black holes", [arXiv:2509.08054](https://arxiv.org/abs/2509.08054) (the remnant's mass and spin; component masses as quoted in 2509.08099).
- Event Horizon Telescope Collaboration, "First Sagittarius A* results. VI", ApJL 930, L17 (2022).
- E. T. Newman and A. I. Janis, J. Math. Phys. 6, 915 (1965); M. Azreg-Aïnou, Phys. Rev. D 90, 064041 (2014).
- V. Cardoso, A. S. Miranda, E. Berti, H. Witek and V. T. Zanchin, Phys. Rev. D 79, 064016 (2009).
- J. M. Bardeen, in *Black Holes* (Les Houches 1972), 1973; E. Berti, V. Cardoso and C. M. Will, Phys. Rev. D 73, 064030 (2006).
- A. Papapetrou (1954); H. Yilmaz, Phys. Rev. 111, 1417 (1958): the exponential metric.
