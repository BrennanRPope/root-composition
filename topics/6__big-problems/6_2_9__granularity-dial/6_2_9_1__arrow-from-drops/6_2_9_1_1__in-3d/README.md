# In 3D, the flow stretches what a coarse view drops

**Tree [6.2.9.1.1-O](../../../../../docs/TREE.md)** · open · 6 Big open problems › 6.2 Navier–Stokes › 6.2.9 The granularity dial › 6.2.9.1 Arrow from drops · follows [6.2.9.1](../README.md) · also at 4.4 (time's arrow)

> **Names:** "drop", "spread", "drift", "setting" and "back-to-start error" are as defined on
> [6.2.9.1](../README.md). "Stretch" here is how much the exact flow grows a small error over a given time. See
> [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md).

**open (Dec 1, 2026).** Written as the journey, misses included.

The question: "Run 3D turbulence." This answered the next step named on 6.2.9.1: a bigger run on 3D
turbulence, to see whether the rule found in 2D (a coarse view misses its start by its drops added in squares) still
holds where the flow really cascades.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **11 of 11 pass** in under a second (they
read the saved runs; two small live checks of the 3D tools). Runs: [`runs.py`](runs.py) →
[`runs_results.json`](runs_results.json), about 4 minutes on four cores. Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/). Tools: [`arrow3d.py`](arrow3d.py), a small 3D solver with 3D wavelets and a 3D graphics solver,
on top of 6.2.9's [`grain.py`](../../grain.py).

## Result first

**No, the 2D rule does not carry over. In 3D the flow stretches what is dropped, so a coarse view misses its start by
its drops grown by the flow, not by its drops alone. That is the operation at k > 0, the very reading that overshot in 2D.**

1. **The exact solver still comes home.** Run out and back with no viscosity on a 48³ grid, it misses its start by
   4 × 10⁻⁵ to 1 × 10⁻³ up to T = 2 (check X1). So any bigger miss is the setting's.
2. **Small drops leave the 2D line, and climb (figure 1, left).** A setting that drops little comes back 2× beyond D at
   T = 0.5, 6 to 8× at T = 1, and 30 to 48× at T = 2 (check R1). From T = 1 on it comes back beyond even the plain sum
   of its drops (R2). Nothing that only adds the drops can do that.
3. **The flow's stretch explains it (figure 1, right).** 3D turbulence grows a small error 2× by T = 0.5 and 170× by
   T = 2 (X2). Grow each drop by the stretch over the time it still has to run, add in squares, and the miss is
   predicted within a factor of 2.2 in all 10 small-drop cases, from T = 0.25 to 2 (R3).
4. **Big drops lose the field outright.** Every setting that drops a third of the field or more, the graphics solver
   included, misses by 0.5 to 1.05 of the field's size: saturated, so B/D sits at 0.68 to 1.6 and says little (R4, S1).
5. **Kept from 2D:** what is dropped is noise-like here too (X3), and D hardly depends on how often the coherent split
   acts (I1).

In the operation's letters: each interval is the error map e → m·e + d (slope m = the stretch, intercept d = the drop), and
the run composes those steps by the operation with element d on dial k = (m − 1)/d (C05's composition; checked on 6.2.9.1,
L1). In 2D the coarse settings kept resetting the small scales, the stretch never got hold of the drops, and the right
dial was k = 0 on the variances. In 3D the stretch gets hold, and the dial is k > 0.

**Does this open a lead?** It closes one more than it opens. The squares rule of 6.2.9.1 is a 2D rule, so it is not a
general law of time's arrow, and C51 comes down a step (its hinge said it would). What stands is a two-part reading:
a coarse view's irreversibility is its drops, carried by whatever the flow does to an error in the time left, plain
adding in 2D and exponential stretching in 3D. That a 3D flow amplifies small errors is known (Lorenz 1969; Leith and
Kraichnan 1972). What is ours is only the measured comparison: which composition of the drops matches the miss, flow by
flow.

## 1. Building it small

A 3D pseudo-spectral Euler solver in velocity form (rotational form u × ω, projection, two-thirds dealiasing, RK4 with
an integrating factor), 48³ points. Farge and Schneider's coherent split in 3D thresholds the vorticity vector's size
in each wavelet triple. The filtered vorticity goes back to a velocity through u = i k × ω̂ / k², which is
divergence-free by construction (check L1). The graphics solver is Stam's step in 3D: trace back, interpolate
trilinearly, project. The start is a random field at wavenumber 3, run with viscosity 0.01 until it has a cascade:
9.2% of wavelet triples clear the self-set threshold and hold 82% of the enstrophy.

## 2. The first miss: running too long

The first runs went out to T = 1 with steps of 0.02 and acted every 0.25. Every setting came back with an error the size
of the field, and even the exact solver missed by 0.8%. Nothing could be read from that. Halving the step brought the
exact solver to 10⁻⁴, and shorter runs (T = 0.25 and 0.5) and weaker settings brought the misses below saturation.

## 3. Many settings, two times

Keep-or-drop at four thresholds, the smooth shrink at four, spectral cuts at three, and the graphics solver, each out and
back for T = 0.25 and 0.5. Big settings land near B ≈ D, and it looked at first as if the rule held. But the weak
settings sat above the line, more so at the longer time, which is the wrong way round for a rule.

## 4. Longer runs, weak settings

Going out to T = 1 and 2 with the weakest settings settled it. The miss runs away from D, then from the plain sum, while
the exact solver still comes home. The flow's measured stretch over the same times (a small error put in on the way
back, grown by the rest of the return) accounts for the gap.

![Small drops ride the stretch](figures/1-small-drops-ride-the-stretch.png)

## Assumptions

- 3D, periodic, 48³ grid, truncated (dealiased) Euler as the exact solver, RK4 at Δt = 0.01. One start, one seed. At
  48³ the cascade is short: the drops live near the grid scale.
- Settings act every 0.125 time units (and every 1/16 and 1/4 in the interval check). Drops are relative L2 norms of
  vorticity; back-to-start error is the relative L2 of velocity.
- The stretch is read from random errors added at one moment of the return and interpolated in the time left. The
  stretched prediction treats each drop as a passive error; that it fits in 3D and overshoots in 2D is measured, not
  derived.
- "Small" means D < 0.15 and "big" means D > 0.3; the saturated band for big drops is empirical. Nothing here is proved.

## Known vs new

| Statement | Status |
|---|---|
| Small errors grow fast in 3D turbulence; finite predictability | known (Lorenz 1969; Leith and Kraichnan 1972) |
| Coherent vortex extraction in 3D by thresholding the vorticity vector's wavelet coefficients | known (Farge, Pellegrino and Schneider 2001; Okamoto et al. 2007) |
| Stam's stable fluids step (semi-Lagrangian advection, projection) | known (Stam 1999) |
| The 2D squares rule B ≈ √(Σ dₙ²) fails in 3D for small drops (2× to 48× by T = 2) | ours, measured (a bound) |
| In 3D the drops grown by the flow's stretch predict the miss within 2.2× | ours, measured |
| Big drops saturate the miss in 3D; the graphics solver sits on B ≈ D there, not on the plain sum as in 2D | ours, measured |

## Open

- Why the stretch gets hold of the drops in 3D and not in 2D. A guess worth testing: in 2D the setting resets the very
  scales the error lives in, while 3D stretching moves the error to larger scales the setting keeps.
- A finer grid (96³ or more), where the cascade is longer and the drops sit further from the grid scale.
- A forced flow, where the miss could settle to a steady rate.

## Files

- `arrow3d.py`: the 3D solver, 3D wavelets and coherent split, the settings, the out-and-back runs, the 3D graphics
  solver, the stretch measurement.
- `runs.py` → `runs_results.json`; `checks.py` → `checks_output.txt`; `figures.py` → `figures/1`.

## Sources

Lorenz, E. N. (1969) Tellus 21, 289; Leith, C. E. and Kraichnan, R. H. (1972) J. Atmos. Sci. 29, 1041; Farge, M.,
Pellegrino, G. and Schneider, K. (2001) Phys. Rev. Lett. 87, 054501; Okamoto, N., Yoshimatsu, K., Schneider, K., Farge,
M. and Kaneda, Y. (2007) Phys. Fluids 19, 115109; Stam, J. (1999) SIGGRAPH 99; and the sources on
[6.2.9.1](../README.md).
