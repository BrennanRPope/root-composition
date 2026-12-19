# What a coarse view drops sets its arrow of time

**Tree [6.2.9.1-O](../../../../docs/TREE.md)** · open · 6 Big open problems › 6.2 Navier–Stokes › 6.2.9 The granularity dial · follows [6.2.9](../README.md) · also at 4.4 (time's arrow)

> **Names:** "drop", "spread", "drift" and "grain" are plain words here, defined below. "Coherent" is Farge and
> Schneider's word for the wavelet coefficients a flow's own threshold keeps. See
> [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

**open (Dec 1, 2026).** Written as the journey, misses included.

The question: "Let's chase that lead." The lead was the last finding of 6.2.9:
with no viscosity anywhere, the exact equations run out and back come home, and every coarser setting of the dial
fails to come home by about what it throws away. The question here: is that a rule, or one lucky flow?

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **14 of 14 pass** in a hundredth of a
second (they read the saved runs). Runs: [`runs.py`](runs.py) → [`runs_results.json`](runs_results.json), about 70 s on
four cores. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/). Tools: [`arrow.py`](arrow.py), on top of
6.2.9's [`grain.py`](../grain.py) and the 6.2.8 solver.

Plain words. A **setting** is one way of coarsening the flow, applied every interval (0.25 time units unless said):
Farge and Schneider's coherent split (keep a wavelet coefficient if it clears λ times the flow's own threshold, drop
it otherwise), a **smooth shrink** (every coefficient c keeps the weight c²/(c² + θ²), so nothing is ever switched), a
**spectral cut** (keep wavenumbers below a cutoff), or Stam's graphics solver from 6.2.9. A **drop** dₙ is how much one
application removes, as a fraction of the field. The **back-to-start error** B is how far the run misses its start
after going out for time T, turning every velocity round, and coming back for T.

## Result first

**Yes, it's a rule: a coarse view's failure to run backwards is the sum of its drops added like spreads, in squares.
B ≈ D = √(Σ dₙ²), within a factor of 2, in all 27 filter cases tried, over a 250-fold range of D.**

1. **One line for every filter (figure 1, left).** Keep-or-drop at four thresholds, the smooth shrink at five, spectral
   cuts at five, on a laminar shear layer and on spun-up 2D turbulence, out and back for T = 2 to 16: B/D runs from
   0.49 to 1.73, and B grows like D to the power 1.08.
2. **Not a plain sum.** Each drop points much the same way as the one before (cosine 0.71 to 0.92 in turbulence), yet
   the drops do not pile up as a plain sum: B is only 11 to 39% of Σ dₙ.
3. **The coherent split loses like a spread (figure 4).** Act twice as often and each drop shrinks by √2, not by 2: a
   drop grows like the square root of the interval (powers 0.46 and 0.47), the way a spread's variance grows in
   proportion to time. So D hardly changes with how often the split acts (within 19% over an 8-fold change of interval)
   while Σ dₙ changes 3-fold. D is the setting's own number; Σ dₙ is not.
4. **The graphics solver is the exception, and the exception fits (figure 1, right).** Stam's losses are 3.0 to 4.6
   times beyond D, but 0.65 to 0.91 of the plain sum Σ dₙ: its loss is a drift (the same numerical diffusion every
   step), so it adds plainly in size, not in squares.
5. **The miss: stretching (figure 3).** Turbulence does stretch small errors, 16-fold by T = 16, and the exact solver's
   own return error grows with T from that. But predicting B by letting the flow stretch each drop (the operation at k > 0)
   overshoots 2 to 6 times. The drops don't ride the stretch; they just add.

In the operation's letters: each interval is the affine step e → m·e + d (slope m = how much the flow stretches, intercept
d = the drop), and n steps compose by the operation with element d on dial k = (m − 1)/d (check L1; the composition is C05).
What the runs say is that the right dial for what is dropped is **k = 0 on the variances**: spreads add plainly, exactly
the grain's rule proved in 6.2.9 (`GranularityDial.kernel_spread`). A drift instead adds at k = 0 on the sizes.

**Does this open a lead?** Yes, a narrow one for time's arrow, and it is the reading the repo holds as a hypothesis
([C25](../../../../docs/CLAIMS.md)): nothing is lost by the operation itself, and the arrow is what a view throws away. Here
that gets a number. A coarse view's irreversibility is set by the variance it discards, at a steady rate the way a
diffusion's is. That is testable on any flow and any filter with the tools in this folder. What it is not: a proof,
a 3D result (in 3D it fails, [6.2.9.1.1](6_2_9_1_1__in-3d/)), or new physics. That coarse-graining makes reversible laws look irreversible goes back to Gibbs (1902) and
the Ehrenfests (1911). The quantitative rule and the spread/drift split are what's ours, and only measured.

## 1. The question, and what 6.2.9 already had

On 6.2.9 the shear layer, run with no viscosity out to t = 4 and back, came home within 2 × 10⁻⁸ on the exact solver,
0.62% with only the coherent part kept, and 26 to 40% on the graphics solver. Three points in order. A rule needs more
settings, a second flow, and a way to tell "what it drops" from "how it drops it".

## 2. Make the dial smooth

The maintainer didn't want switches, and keep-or-drop is a switch per coefficient. The smooth shrink gives every coefficient
the weight c²/(c² + θ²), a Wiener-style filter, with θ = λ times the flow's own threshold. A 1% turn of λ moves the field
by 3 × 10⁻⁵ (check L2), and B and D both rise steadily as λ goes from ¼ to 4 (figure 2).

![The smooth dial](figures/2-smooth-dial.png)

## 3. Many settings, two flows

The second flow is decaying 2D turbulence: a random field peaked at wavenumber 6, run with a small viscosity until
coherent vortices form (t = 20; 8.6% of wavelet coefficients clear the threshold, and their kurtosis is over 100, so the
dropped part really is noise-like), then out and back with no viscosity.

![Back error is the drop](figures/1-back-error-is-the-drop.png)

Every filter lands within a factor of 2 of the line B = D. The first guess was the plain sum, since successive drops
point the same way; that guess was 2.5 to 9 times too high for every filter, and right only for the graphics solver.

## 4. Spread or drift

Why squares? Running the coherent split every 0.125, 0.25, 0.5 or 1 time units settles it: one drop grows like the
square root of the interval. The dropped part refills like noise, so what is lost has a steady variance rate, and D,
which adds the drops in squares, measures that rate times the time. The spectral cut sits between a spread and a drift
(powers 0.64 and 0.85): it cuts a fixed band that the flow fills partly by steady transfer. The graphics solver is a
drift, which is why it is the one setting that adds plainly in size.

![Spread or drift](figures/4-spread-or-drift.png)

## 5. The miss: letting the flow stretch the drops

The natural law reading was that each drop is a small error the flow then stretches, the affine step e → m·e + d with
m > 1, which composes at k = (m − 1)/d > 0. Turbulence does stretch: a small error put in at the turnaround grows 1.2×
by T = 2 and 16× by T = 16, and the exact solver's own return error (from its time steps, not quite reversible) grows
from 2.6 × 10⁻⁷ to 7.7 × 10⁻⁵ over the same range. But fed with the measured drops and the measured stretch, that reading
overshoots B by 2 to 6 times, while plain adding fits. The coarse setting keeps resetting the small scales, so its drops
are not passive errors carried along. Kept as a bound: the stretching dial is the wrong one for what a view drops.

![The stretching miss](figures/3-stretching-miss.png)

## Assumptions

- 2D, periodic, 128² grid, truncated (dealiased) Euler as the exact solver, RK4 at Δt = 0.02. RK4 is not exactly
  time-reversible; its own return error (under 10⁻⁶ to T = 4, 7.7 × 10⁻⁵ at T = 16) is far below every filter's B.
- Two flows only (one laminar shear layer, one decaying turbulent field with one seed). Settings act at fixed
  intervals; drops are measured as relative L2 norms of vorticity.
- "Within a factor of 2" is an empirical band, not a derived constant. Nothing here is proved; the one exact
  statement, that the error map e → m·e + d composes as the operation at k = (m − 1)/d, is C05's composition rule, checked
  numerically in L1.
- The stretch is read from random errors added at one moment and assumed to grow exponentially in the time left.

## Known vs new

| Statement | Status |
|---|---|
| Coarse-graining makes a reversible law look irreversible | known (Gibbs 1902; P. and T. Ehrenfest 1911) |
| Loschmidt's reversal test; echo decay from perturbations in chaotic flows | known (Loschmidt 1876; Peres 1984; Jalabert and Pastawski 2001) |
| Coherent vortex extraction and its self-set threshold; the incoherent part is noise-like | known (Farge, Schneider and Kevlahan 1999; Azzalini, Farge and Schneider 2005) |
| Wiener-style shrinkage of wavelet coefficients | known (Donoho and Johnstone 1994 and later shrinkage rules) |
| B ≈ √(Σ dₙ²) within a factor of 2 for every filter tried, over a 250-fold range | ours, measured |
| The coherent split loses like a spread (drop ∝ √interval); the graphics solver like a drift (B ≈ Σ dₙ) | ours, measured |
| Stretch-weighted prediction overshoots 2 to 6× | ours, measured (a bound) |
| The error map as the operation's element d on dial (m − 1)/d | the composition is C05; the reading is ours |

## Open

- A forced flow: does the spread rate match the flow's dissipation rate?
- 3D: run in [6.2.9.1.1](6_2_9_1_1__in-3d/). The squares rule fails there for small drops; the flow's stretch gets
  hold of them, so the rule above is 2D only.
- A derivation of B ≈ D: why the drops add in squares though they point the same way. A guess worth testing: the
  setting re-projects each interval, so only the part of a drop not already removed counts.
- What the graphics solver's drift rate is in the operation's terms (6.2.9's C·U·h would predict it).

## Files

- `arrow.py`: the settings, the out-and-back runs, the stretch measurement, the error-map composition.
- `runs.py` → `runs_results.json`; `checks.py` → `checks_output.txt`; `figures.py` → `figures/1` to `4`.

## Sources

Gibbs, J. W. (1902) Elementary Principles in Statistical Mechanics, ch. XII; Ehrenfest, P. and T. (1911) Begriffliche
Grundlagen der statistischen Auffassung in der Mechanik; Loschmidt, J. (1876) Sitzungsber. Akad. Wiss. Wien 73; Peres, A.
(1984) Phys. Rev. A 30, 1610; Jalabert, R. A. and Pastawski, H. M. (2001) Phys. Rev. Lett. 86, 2490; McWilliams, J. C.
(1984) J. Fluid Mech. 146, 21; Farge, M., Schneider, K. and Kevlahan, N. (1999) Phys. Fluids 11, 2187; Azzalini, A.,
Farge, M. and Schneider, K. (2005) Appl. Comput. Harmon. Anal. 18, 177; Donoho, D. and Johnstone, I. (1994) Biometrika
81, 425; Stam, J. (1999) SIGGRAPH 99.
