# How far the graphics fluid refines smoothly toward Navier–Stokes

**Tree [6.2.9.2-O](../../../../docs/TREE.md)** · open · 6 Big open problems › 6.2 Navier–Stokes › 6.2.9 The granularity dial · follows [6.2.9](../README.md)

> **Names:** "gap" is the relative distance between the graphics fluid's velocity and Navier–Stokes'; "rate" is how fast
> the gap falls as the grid gets finer (1 means halving the grid spacing halves the gap); "smallest swirl" is the
> wavenumber k99 below which 99% of the flow's enstrophy sits. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

**open (Dec 1, 2026).** Written as the journey.

The question: "is there a smooth difference at the end? Like where you're
throwing no information away and it becomes an Navier Stokes", and "I'd like to explore at that finer grain to see if
we can figure out whether the graphics engine would be able to go smoothly, how far it can go down smoothly."

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **8 of 8 pass** in a hundredth of a second
(they read the saved runs). Runs: [`runs.py`](runs.py) → [`runs_results.json`](runs_results.json), about 10 minutes on
four cores. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/). Tools: [`refine.py`](refine.py), on top of
6.2.9's [`grain.py`](../grain.py).

## Result first

**Yes, it goes smoothly all the way down. On grids from 32² to 768² the graphics fluid closes on Navier–Stokes along one
smooth curve, with no kink and no floor; once the grid is finer than the smallest swirls, each halving of the grid
spacing halves the gap.**

1. **No kink, no floor (figure 1, left).** At two viscosities and four times, the gap shrinks at every one of nine
   refinements, from 17 to 47% at 32² (after the layers roll up) to 0.2 to 4% at 768² (checks G1). The rate never
   jumps by more than 0.17 from one refinement to the next (G2), and it is still rising at the finest step (G3).
2. **The rate climbs smoothly to first order (figure 2).** It starts at 0.56 to 0.83 on the coarsest grids and reaches
   0.84 to 0.98 on the finest. Plotted against grid points per smallest swirl, the curves roughly line up: about 0.65
   at 2 to 5 points per swirl, 0.85 near 10, and 0.95 by 30 or more.
3. **Thinner fluids get there later (G4).** The fluid with the smaller viscosity grows smaller swirls (at wavenumber 28
   by t = 8, against 16), and at 768² its rate is still 0.84 where the thicker fluid's is 0.93.
4. **The extra viscosity goes to zero in proportion to h (G5).** The graphics fluid always loses some energy Navier–Stokes
   keeps, and on the finest grids that loss falls like h to the power 0.87 to 0.98. That is 6.2.9's ν + C·U·h, with the
   C·U·h part fading smoothly.
5. **With no viscosity at all, it is smooth but slow (figure 1, right).** Out and back for t = 1, before the layers roll
   up, the miss shrinks to 0.3% at 512² at about first order (B1). Out and back for t = 4 it shrinks only like h to the
   power 0.3 to 0.5, leaving 5% at 512² (B2): with no viscosity the rolled-up sheets keep getting thinner, so there is no
   smallest swirl for the grid to get past.

![The graphics fluid closes on Navier–Stokes smoothly](figures/1-closes-smoothly.png)

In the operation's letters: 6.2.9 read the grain as a dial, k* = −1/(2ν_eff(h)) with ν_eff = ν + C·U·h. This page measures
that dial all the way to its end. The added viscosity C·U·h, and with it the gap, slides smoothly to zero as h → 0,
with no step where it jumps. The dial's end is Navier–Stokes itself.

**Does this open a lead?** No new lead. It settles the question that was asked: the graphics fluid is a smooth
coarsening of Navier–Stokes, so the granularity dial (C48) runs all the way to its fine end with no switch. That a
semi-Lagrangian scheme like Stam's converges at first order once the flow is resolved is expected from numerical
analysis. The measured curve, the slow rate after roll-up with no viscosity, and the reading as the dial's end are ours.

**Where the lossless end really is.** Navier–Stokes itself still loses information: its viscosity turns motion into heat,
which is why the viscous runs here can't be run backwards. So the end of this dial is Navier–Stokes, not a lossless
law. The truly lossless picture sits underneath, in the molecules whose averaged motion Navier–Stokes describes. The
no-viscosity runs (Euler's equations) are the lossless law at this scale, and there the graphics fluid gets close only
slowly once the sheets roll up.

## 1. The setup

The same doubly periodic shear layer as 6.2.9: two sheets of spin that roll up into vortices. The truth is
pseudo-spectral Navier–Stokes at 512² (two-thirds dealiasing, RK4, Δt = 0.005) at viscosity 0.002 and 0.0005. The
graphics fluid is Stam's stable fluids from 6.2.9 (trace back, interpolate, diffuse, project), on ten grids from 32² to
768², with time step half a grid spacing so that the time step shrinks with the grid. Each run is compared with the
truth read exactly on its own grid (L1) at t = 2, 4, 6 and 8.

## 2. Refining

Figure 1 is the whole answer: straight, parallel lines on a log-log plot, bending gently toward the first-order slope.
The thing to look for was a kink or a floor, a grid below which the gap stopped shrinking or changed its rate suddenly.
Neither shows. The rate's largest change between neighbouring grids is 0.17, and those wobbles go both ways.

## 3. When the grid passes the smallest swirls

Figure 2 plots the rate against how many grid points fit across the smallest swirl. While the swirls are only a few
grid points across, the rate is 0.6 to 0.75. It rises steadily as the grid gets finer than the swirls and is close to 1
by 30 points per swirl. The change is gradual: there is no particular grid where Stam's fluid "becomes" Navier–Stokes.

![The rate climbs](figures/2-rate-climbs.png)

## Assumptions

- 2D, periodic, one flow (the shear layer), two viscosities, four times. The 512² spectral run is taken as the truth;
  grids finer than 512² are compared with it read exactly on their grid, which is fair while the truth has nothing
  above wavenumber 170.
- Stam's linear solves are done exactly by FFT, as in 6.2.9, so the grid and time step are the only coarse things.
  The time step is tied to the grid (half a grid spacing); a fixed time step would change the rates.
- "No kink, no floor" is read from ten grids up to 768²; a floor finer than that is not ruled out. Nothing here is
  proved.

## Known vs new

| Statement | Status |
|---|---|
| Stam's stable fluids: semi-Lagrangian advection, implicit diffusion, projection | known (Stam 1999) |
| Semi-Lagrangian schemes with linear interpolation converge at first order with time step tied to the grid; their error acts as an added viscosity | known (Staniforth and Côté 1991; Falcone and Ferretti 1998) |
| Inviscid shear layers keep thinning, so a fixed grid never resolves them | known (Brown and Minion 1995 for this test flow) |
| The measured gap curve, smooth from 32² to 768², rate climbing from 0.56–0.83 to 0.84–0.98 | ours, measured |
| The rate lining up against grid points per smallest swirl | ours, measured (rough) |
| Out and back with no viscosity after roll-up converging only like h^0.3 to h^0.5 | ours, measured |
| The reading as the granularity dial's fine end | ours (dial from 6.2.9, C48) |

## Open

- The same refinement in 3D, where the swirls cascade further, and on a forced flow.
- Whether the slow h^0.4 rate after roll-up with no viscosity has a law reading (it looks like the rate of a thinning
  sheet, not of a fixed swirl).

## Files

- `refine.py`: the reference run, the graphics runs, the exact resampling, the gap and the out-and-back miss.
- `runs.py` → `runs_results.json`; `checks.py` → `checks_output.txt`; `figures.py` → `figures/1` and `2`.

## Sources

Stam, J. (1999) SIGGRAPH 99; Staniforth, A. and Côté, J. (1991) Mon. Wea. Rev. 119, 2206; Falcone, M. and Ferretti, R.
(1998) SIAM J. Numer. Anal. 35, 909; Brown, D. L. and Minion, M. L. (1995) J. Comput. Phys. 122, 165; Bell, J. B.,
Colella, P. and Glaz, H. M. (1989) J. Comput. Phys. 85, 257.
