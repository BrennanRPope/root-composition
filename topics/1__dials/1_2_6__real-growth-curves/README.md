# Real growth curves on the growth dial: where they ride it, where they leave, and whether k turning explains it

**Tree [1.2.6-S](../../../docs/TREE.md)** · **forced fit** · solid · 1 Dials › 1.2 Trace dial k · also at 6.8

> **Names:** some words or symbols on this page (wall, growth dial, E) also mean something else elsewhere.
> [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) lists them.

*Dec 1 2026.* Asked for by Brennan after the growth dial page ([1.2.5](../1_2_5__growth-dial/)) kept a miss: world
population rides the dial's blow-up side from 1750 to 1960 and then leaves it. On a call he added that Moore's law "is
going to be susceptible to that as well", and agreed to a page that puts real data next to the dial's curves, finds
where each one leaves, and tests whether the break is just k slowly turning. He worried the piece is neither pure math
nor physics; it is applied mathematics, and it is here because it tests where the operation stops. Checks: `checks.py`,
`checks_population.py`, `checks_moore.py` → `*_output.txt` (**12/12 pass**, numpy, scipy and sympy, under a second
each). Pictures: `figures.py` → `figures/1` to `figures/6`. Data: `data/` (sources in
[data/SOURCES.md](data/SOURCES.md)). No Lean: everything here needs real numbers (see Assumptions).

## The answer first

- **The dial gives every growth curve one number you can read off it, and that number is k.** Write E for the
  e-folding time, the time a thing takes to grow by a factor e at its present pace (E = 1/(growth per head)). On the
  growth dial E is a straight line in time and **k is its slope**: dE/dt = k (check D1). Flat is exponential growth,
  falling to zero is the doomsday wall, rising is growth that slows (Figure 1). So for any curve, k(t) = dE/dt is "the
  dial read off the data", and a curve leaves a fixed k exactly where E stops being straight.
- **World population: k did turn, but it held first and then turned.** For two centuries k sat near −1 (−1.00 on
  average, 1775 to 1955), von Foerster's doomsday curve with a wall in 2038. The data leave that curve by 1965, the
  e-folding time bottoms out at 48 years around 1967, and k has been positive in every decade since, rising from about
  0.3 to about 2 (Figures 2 and 3). The break is k crossing zero: the demographic transition, seen as a turn of the dial.
- **Does a k that turns earn its keep? Against a fixed k, yes. Against what demographers already have, no.** Letting k
  move linearly in time (one more number) cuts the error over the whole record from 7.1% to 4.2%, a large win by
  Akaike's criterion. But Kapitza's 1996 population model does as well with three numbers, and on held-out years it
  forecasts slightly better (Figure 4). And **Kapitza's model is itself a turning dial**: read off it, k = 1 − 2x·arccot x
  with x = (T − t)/τ, which sits at −1 for most of history and then turns and rises without end (check D3). So the turning
  reading doesn't beat the known model; it explains why the known model works.
- **No model saw the turn coming.** Fitted to the record up to 1970, 1980 or 1990, every curve that can bend misses
  badly, and the dial curves run into their wall; only after 2000, once the turn is in the data, do the turning models
  forecast within 15 to 27%. Fitted to the level of N, both turning models also place the turn 17 to 26 years late
  (1984 and 1993, against 1967 in the data).
- **Moore's law, counted as transistors per chip, has not left its curve.** Through 2021 the best chip so far sits on
  k = 0 to within 0.003, doubling every 2.0 years, and a plain exponential forecasts better than every curve with more
  knobs (Figure 5). the working conjecture is right for a cousin of it: **clock speed** rode k = 0 (doubling every 2.7 years)
  until 2003 and then stopped dead at 4.7 GHz; by 2021 the old line is 51 times too high. That is the known end of
  Dennard scaling.
- **A ceiling needs k to turn without end (Figure 6).** If k stays below some bound, E grows at most like a line, and
  growth never stops (check D5). Clock speed's flat top, and the peak the UN projects for world population (about 10.3
  billion in the mid-2080s), both need a k that keeps rising. That is why a fixed k can't make a plateau, and why the
  turning dial fits clock speed far better than any fixed k (Akaike −83.5 against −32.1), though the logistic curve, built
  for a ceiling, still fits best.
- **Is it earning its keep or curve fitting with an extra knob?** For population, the extra knob earns its place against
  a fixed k but adds nothing that Kapitza didn't have. For transistors it is only an extra knob: in-sample it helps
  a little, out of sample it hurts. For clock speed it is the best of the dial's curves and forecast the plateau better
  than the logistic did from 2000 and 2005 (still off by a factor of 2 to 5), but the logistic wins once the plateau
  is in view. **This is a bound we keep:** the dial with one k describes growth only between turns; across a turn it is
  a language, not a forecaster.

## What was already here

Nothing below is redone; this page builds on it.

- **The growth dial** ([1.2.5](../1_2_5__growth-dial/)): Z_k(t) = (1 + k·t)^(1/k) solves dy/dt = y^(1 − k), with the wall
  at −1/k, and world population 1750–1960 fits k ≈ −1.01 (check R2 there). Its Open section asked for a k that moves.
- **Where k moves** ([1.2.2](../1_2_2__where-k-moves/)): a drifting k means a forgotten hidden state, and drifting
  with what (frozen or running) decides whether the operation survives. Here k drifts in time, the "running" case.
- **The written dial** ([4.4.22](../../4__gravity/4_4__time-study/4_4_22__written-dial/)): a k that evolves by the operation itself.
- **Real-world uses** ([6.8](../../6__big-problems/6_8__medium-problems-and-uses/)): where the operation is used on real
  problems. This page is the growth entry.

## How we got there

### Step 1. Find a picture where one fixed k is a straight line

![Reading k off a curve](figures/1-reading-k-off-a-curve.png)

*Figure 1. A: the e-folding time E against time. On the dial E is a straight line with slope k: flat at k = 0, falling
to the wall at k < 0, rising at k > 0. A turning k bends the line. B: the same four curves as size, on a log scale.*

We first tried to read k straight off plots of size, which is how 1.2.5 did it: fit N = C·(T − t)^(1/k) and look at the
exponent. That works for one segment but gives no picture of a change. The way through was to look at the growth rate
per head, ρ = d(ln N)/dt, and its reciprocal E = 1/ρ. For the growth dial, N = (1 + k·r·t)^(1/k), and

  E(t) = 1/r + k·t,  so  dE/dt = k        (check D1, symbolic)

The dial is a line in the (time, E) plane and k is the slope. Two things fall out at once. The wall is where the line
hits E = 0: growth infinitely fast, the size infinite. And for any curve at all, dE/dt = 1 − N·N″/N′² (check D2), which
we can measure from data; a power law t^α reads k = 1/α, matching 1.2.5's "degree m at k = 1/m". A curve sits on the
dial where its E is straight, and leaves it where E bends.

### Step 2. Ride the curve: population 1750–1960

![World population](figures/2-population-leaves-its-curve.png)

*Figure 2. World population. Dots: the UN's rounded estimates (1750–1950) and the World Bank's yearly series (from 1960).
Blue: one fixed k fitted to 1750–1960. Red and green: the turning dial and Kapitza's model, fitted to the whole record.*

Fitting one fixed k to 1750–1960 gives k = −1.005 with the wall in 2038, the same answer as 1.2.5 with the newer 1960
value (check P1). This is von Foerster, Mora and Amiot's "doomsday" curve (1960), whose wall they put on Friday 13
November 2026. The data leave it by 1965 (5.5% off, first above it, then far below as the curve runs to its wall): the curve says 8.1 billion in 2010,
the world had 7.0.

### Step 3. Read the dial off the data

![Population in the e-folding plane](figures/3-population-e-folding-plane.png)

*Figure 3. A: population's e-folding time, from the UN points (50-year steps) and the World Bank series (10-year
windows), with the fixed k = −1 line and the two turning models. B: the dial k = dE/dt read off the data, against the
turning dial's straight-line k(t) and Kapitza's k = 1 − 2x·arccot x.*

In the e-folding plane the story is plain (check P2). E fell from about 236 years (1750–1800) to 56 years (1950–1960),
on average one year per year, k = −1.00. It bottomed out at 48 years around 1967, the year world growth peaked near
2.1% a year, and has risen since, to about 100 years now. The slope k has been positive in every 10-year window after
that, from about 0.3 in the 1970s and 1980s to about 2 in the last decade. So k did turn, from −1 to positive, but not
steadily from the start: it held for two hundred years and then turned, and it is still turning.

### Step 4. Test a turning k against the ordinary alternatives

We let k move linearly in time, k(t) = k0 + k1·(t − 1960), one number more than a fixed k. Then E is a parabola and
ln N has a closed form (an arctangent or a log; check D4). We fitted it, a fixed k, Verhulst's logistic and Kapitza's
1996 model to the whole record, all by least squares on ln N.

| Model | numbers | error, whole record | Akaike (lower is better) |
|---|---|---|---|
| fixed dial | 3 | 7.1% | −94.6 |
| turning dial (k linear in time) | 4 | 4.2% | −112.1 |
| logistic | 3 | 17.6% | −60.0 |
| Kapitza 1996 | 3 | 4.2% | −114.6 |

The turning k earns its extra number against a fixed k by a wide margin. It does not beat Kapitza, who gets the same
error with one number fewer (check P3). The logistic fails outright: its growth rate per head can only fall as N rises,
and for two centuries the real one rose. The best it can do is a plain exponential.

Then we hid the later years and asked each model to guess them (check P4):

![Held-out test](figures/4-population-held-out.png)

*Figure 4. A and B: each model fitted up to 1980 and up to 2000, then extended. C: the error on the hidden years for
every cut; "wall" means the curve blew up before 2025.*

| Fitted up to | fixed dial | turning dial | logistic | Kapitza |
|---|---|---|---|---|
| 1970 | wall | wall | 45% | 45% |
| 1980 | wall | wall | 38% | 64% |
| 1990 | wall | 151% | 33% | 72% |
| 2000 | 50% | 27% | 28% | 25% |
| 2005 | 36% | 18% | 25% | 15% |

Before 2000 nothing forecasts well, and the logistic "wins" only because it is too slow everywhere. Up to 1990 the
record is mostly the hyperbolic phase, and a curve that bends has no way to know which way it will bend; the turn isn't
in the data yet. Once it is, the turning dial forecasts better than a fixed k and the logistic, and a little worse than
Kapitza.

### Step 5. Why Kapitza works: it is a turning dial

Read k off Kapitza's model, N = (C/τ)·arccot((T − t)/τ). With x = (T − t)/τ,

  k(t) = 1 − 2x·arccot x        (check D3, symbolic)

Long before T this goes to −1, von Foerster's k. It passes 0 at x ≈ 0.43, is 1 at t = T, and after T rises by about 2π
every τ years, without end. That is the hockey-stick shape of Figure 3B: hold at −1, then turn. Our linear k can't hold
and then turn, so it has to start turning back in 1750, and pays for it with an extra number. So the dial doesn't beat
Kapitza, but it says in one line what his formula is: **von Foerster's dial, made to turn.**

One miss both models share (check P5): fitted to the level of N, they put the turn (k = 0) in 1984 (turning dial) and
1993 (Kapitza, T = 2012, τ = 44 years), while the data turn in 1967. Fitting levels hides rates: a few percent in N over
two centuries buys a 20-year error in when growth peaked. Fitting in the e-folding plane would fix the timing and is left
open.

### Step 6. Moore's law and clock speed

![Moore's law and clock speed](figures/5-moores-law-and-clock-speed.png)

*Figure 5. A, C: transistors per chip and clock speed, the best chip so far (Rupp's data), with k = 0 fitted to 1971–2003
and the turning dial and logistic fitted to everything. B, D: the same in the e-folding plane.*

Transistors per chip sit on k = 0 from 1971 to 2021 (check M1): the fixed-k fit gives k = −0.003, the doubling time is
1.98 years, and in the e-folding plane the points scatter around a flat line with no trend. Hiding the years after 2005
or 2010, the plain exponential forecasts better than every model with more numbers:

| Fitted up to | exponential (2) | fixed dial (3) | turning dial (4) | slowing exponential (3) | logistic (3) |
|---|---|---|---|---|---|
| 2000 | 81% | 74% | 77% | 75% | 81% |
| 2005 | 36% | 147% | wall | 107% | 36% |
| 2010 | 33% | 146% | 188% | 126% | 33% |

(The logistic finds no ceiling and turns into the exponential.) In the transistor count, then, there is no break to
explain yet, and the turning dial is just a knob.

Clock speed is different (check M2). It rode k = 0, doubling every 2.7 years, until 2003, then stopped at 4.7 GHz in
2007 and hasn't moved: by 2021 the 1971–2003 line is 51 times too high. In the e-folding plane E shoots up to infinity.

| Fitted up to | exponential | fixed dial | turning dial | slowing exponential | logistic |
|---|---|---|---|---|---|
| whole record (Akaike) | −9.5 | −32.1 | −83.5 | −49.2 | −88.8 |
| 2000 (error after) | 185% | 350% | 71% | 312% | 185% |
| 2005 | 235% | 338% | 164% | 325% | 235% |
| 2010 | 245% | 226% | 97% | 221% | 65% |

The logistic fits best over the whole record. The turning dial is a close second and, interestingly, guessed the
plateau better than the logistic from 2000 and 2005, when the logistic couldn't yet see a ceiling; but it was still off
by a factor of 2 and 5. Once the plateau is in the data (2010), the logistic wins.

### Step 7. Why no fixed k can level off

![A ceiling needs k without end](figures/6-a-ceiling-needs-k-without-end.png)

*Figure 6. A: E for a fixed k = 1/2 and k = 2 (straight lines), a k that keeps rising (E a parabola) and the logistic.
B: the sizes. Only the curves whose k grows without bound level off.*

Since ln N grows by ∫ dt/E, the size stays bounded only if that integral converges. If k never exceeds some K, then
E(t) ≤ E(0) + K·t, the integral diverges, and N grows forever, like a power of t for k > 0 (check D5: ln N keeps adding
about 9.2 every factor of 100 in time at k = 1/2). A k that rises linearly makes E a parabola, the integral converges,
and the size levels off (to 20.1 in the example). So **a plateau is not a large k; it is a k that never stops growing**.
The logistic does it by k running off to infinity as N nears its ceiling, Kapitza by k rising linearly forever. This is
elementary calculus, but it says something about the dial we didn't know: no single setting of it can describe
anything that stops.

## What it explains that it wasn't built for

The dial was built as one operation's family of growth curves. Read on real data, it ties together three things that
are usually told separately:

1. **The doomsday curve, the demographic transition and Kapitza's model are one dial, turning.** Von Foerster's
   k = −1, the turn of k through zero around 1967 (the peak of world growth), and Kapitza's k = 1 − 2x·arccot x are three
   moments of one picture (Figure 3B).
2. **Why plateaus need more than the dial.** A ceiling, in clock speed or in population, requires k to grow without
   bound (Step 7). That is why fixed-k curves can't stop, and why the logistic and Kapitza curves, which can, both hide a
   runaway k.
3. **"Moore's law is slowing" has a precise meaning:** k > 0, the doubling time itself growing. In the transistor data
   through 2021 it isn't, to within 0.003; in clock speed it went from 0 to effectively infinite in a few years.

## The ledger

| Step | Tried | Result |
|---|---|---|
| 1 | Read k off plots of size | works on one segment, shows no change; replaced by the e-folding plane, where k is a slope (proved symbolically) |
| 2 | One fixed k on population 1750–1960 | k = −1.005, wall 2038; the data leave by 1965 |
| 3 | The dial read off the data | k ≈ −1 for two centuries, through zero near 1967, positive and rising since |
| 4 | k turning linearly in time | beats a fixed k (7.1% → 4.2%); ties Kapitza with one more number; no model foresaw the turn |
| 5 | Read k off Kapitza's model | k = 1 − 2x·arccot x: von Foerster's dial, made to turn (checked symbolically); both models time the turn 17–26 years late (a miss we keep) |
| 6 | Moore's law | transistors: k = 0, no break through 2021, extra knobs only hurt (negative result kept); clock speed: leaves k = 0 after 2003, logistic best, turning dial second |
| 7 | Can a fixed k make a ceiling? | no: a ceiling needs k without bound |

## Forced fit

- **Tuned:** The growth dial's k, fitted by least squares on ln N: one fixed k (k = −1.005 on population 1750 to 1960), and a turning dial whose k moves linearly in time, one more number.
- **Against:** World population (UN estimates before 1960, the World Bank series after), and transistor count and clock speed of the best chip so far from Rupp's tables.
- **Where it broke:** Population leaves the fixed-k curve by 1965, and fitted to the record up to 1970, 1980 or 1990 every curve that can bend misses badly, while the turning models time the turn 17 to 26 years late. For transistors the turning k hurts out of sample, and for clock speed the logistic wins once the plateau is in view.

## Assumptions

- **Data.** Population before 1960 is five rounded UN estimates, so the early dial rests on five points and is noisy
  point to point (−0.2 to −1.4 between neighbouring 50-year steps); only its average, −1.00, and its sign are claimed.
  From 1960 the World Bank series is thinned to every fifth year for the fits, so the last 65 years don't outweigh the
  two centuries before; the local dial uses the yearly series in 10-year windows. Chip data are the best chip so far in
  each year with data (Rupp's tables list one row per chip; clock is "typical clock frequency").
- **Fits.** Every model is fitted by least squares on ln N with equal weights, from a handful of starting points; a
  curve that has hit its wall inside the range scores as a failure. Akaike's criterion assumes independent Gaussian
  errors in ln N, which these series don't have (neighbouring years are correlated), so it is used to rank models, not
  as a test. Hold-out errors are the root-mean-square error in ln N on every year after the cut.
- **The turning dial** is one choice of how k moves: linearly in time. Other choices (k linear in ln N, a hockey stick)
  were not tried; the page's verdict is about this one.
- **What is proved and what is checked.** D1 to D3 are symbolic identities (sympy); D5's ceiling argument is a two-line
  proof written in Step 7 and checked on examples. Everything about data is a numerical check. There is no Lean file:
  core Lean has no real numbers, and every statement here is about real powers, logarithms or arctangents.

## Known vs new

| Claim | Status | Sources |
|---|---|---|
| The growth dial dN/dt = r·N^(1 − k) as a growth model | known | Viboud, Simonsen & Chowell 2016 (the "generalized-growth model", with p = 1 − k), Epidemics 15, 27–37; Tsallis 1988 |
| On it, the e-folding time is linear in time, slope k; dE/dt = 1 − N·N″/N′² for any curve | known (elementary calculus; our use of it as "the dial read off the data") | — |
| World population 1750–1960 hyperbolic, k ≈ −1, wall near 2026 | known | von Foerster, Mora & Amiot 1960, Science 132, 1291–1295; Kremer 1993 |
| World growth rate peaked in the late 1960s (the demographic transition) | known | UN World Population Prospects; Kapitza 1996 |
| Kapitza's model dN/dt = C/(τ² + (T − t)²) fits the hyperbolic phase and the turn | known | S. P. Kapitza, "The phenomenological theory of world population growth", Physics-Uspekhi 39(1), 57–71 (1996) |
| Kapitza's model read as a turning dial, k = 1 − 2x·arccot x | reframing (a one-line computation; not found stated) | this page |
| A turning dial (k linear in time) against fixed k, logistic and Kapitza, in sample and held out | new measurement, modest | this page |
| Transistor count per chip doubling every ~2 years through 2021; clock speed flat after the mid-2000s | known | Moore 1965 and 1975; Rupp's data; the end of Dennard scaling (Dennard et al. 1974 for the scaling rule) |
| A ceiling needs k unbounded: bounded dE/dt means unbounded growth | known in substance (divergence of ∫ dt/E); stated for the dial here | this page |

Nothing here is new mathematics. What is ours is the reading: k as the slope of the e-folding time, measured on real
data, and the honest score of a turning k against the models people already use.

## Open

- **Fit rates, not levels.** Fitting in the e-folding plane would time the population turn correctly (Step 5's miss);
  whether a hockey-stick k (hold, then turn) beats Kapitza there is the next test.
- **What sets k?** The operation itself doesn't say why k turned in the 1960s; 1.2.2 says a drifting k means a forgotten hidden
  state, and the obvious one is the share of people past the transition. That would make k a mixture, which 1.2.2 can
  test.
- **The UN's projected peak** (about 10.3 billion in the mid-2080s, World Population Prospects 2024) needs k to keep
  rising; reading k off the UN's projection would show how fast they assume it turns.

## Files

- `README.md` (this page), `realgrowth.py` (loaders, the curve families, fits, the dial read off data),
  `checks.py`, `checks_population.py`, `checks_moore.py` → `*_output.txt`, `figures.py` → `figures/`.
- `data/population.csv`, `data/transistors.csv`, `data/frequency.csv`, with sources in `data/SOURCES.md`.
- Claim C43 in [docs/claims.csv](../../../docs/claims.csv).
