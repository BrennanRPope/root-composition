# The growth dial: exponential growth as one turn of the operation's dial

**Tree [1.2.5-S](../../../docs/TREE.md)** · solid · 1 Dials › 1.2 Trace dial k

> **Names:** some words or symbols on this page (wall, rung, growth dial, Tsallis q) also mean something else
> elsewhere. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) lists them.

*Dec 1 2026.* Asked for by Brennan on a call: he wanted to look at exponential growth, and asked whether we already have
dials that show different functions as you turn them. He sees his old high-school idea tying together zero, one, infinity
and time as a very simple example of such a dial (he'd rather not keep its old name). Later on the same call he added:
"if we leave out dynamics and only keep geometry, I feel like we're missing half or more of math", so this page shows
both views side by side. Checks: `checks.py` → `checks_output.txt` (**15/15 pass**, numpy, scipy and sympy, about 1 s).
Lean: [`Lean_1_2_5__GrowthDial.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_1_2_5__GrowthDial.lean) (12
theorems, core Lean, no `sorry`). Pictures: `figures.py` → `figures/1` to `figures/6`. Notation: the operation is
a ∘ₖ b = a + b + k·ab; as a map in x it is y = mx + b with m = 1 + k·a, b = a, and its wall is at −1/k.

## The answer first

![One dial, many growth curves](figures/1-one-dial-many-curves.png)

*Figure 1. The growth curve Z_k(t) = (1 + k·t)^(1/k) at seven settings of the dial. Every curve passes 1 at t = 0. For
k > 0 the curve starts from zero at the wall t = −1/k (dots); for k < 0 it blows up at the wall (dotted lines). At k = 0,
e^t, zero and infinity have both run off to t = ±∞.*

- **Yes, the operation already has a dial that shows different functions, and it is k itself.** Read the operation's own weight
  (1 + k·t)^(1/k) as size against time t and turning k sweeps the familiar growth curves in order: a **line** at k = 1, a
  **parabola** at k = 1/2, a **cubic** at k = 1/3 (degree m at k = 1/m), **exponential growth e^t** at k = 0, and curves
  that **blow up in finite time** for k < 0 (1/(1 − t) at k = −1). The same function was already in the repo as the
  repetition dial's weight (1.2.3, "1/k cells"); what is new here is reading it as growth in time.
- **Zero, one, infinity and time sit on this one dial (Figure 2).** One is the start: every curve is 1 at t = 0, the operation's
  identity 0 lifted by m = 1 + k·0. The wall −1/k is a moment in time. For k > 0 it lies in the past and is where the size
  was zero; for k < 0 it lies in the future and is where the size becomes infinite. As k → 0 both walls run off, to −∞
  and +∞, and that is exactly what makes e^t special: it is the one curve with neither a beginning nor an end.
- **Geometric and dynamic, side by side (Figure 3).** Geometrically, one step of the operation is a stretch about the wall by
  m = 1 + k·a, and at k = 0 the centre is at infinity so the stretch becomes a slide; at a point, the curve's rungs
  (height, slope, bend, ...) are ∏(1 − j·k). Dynamically, many steps compound (the distance from the wall multiplies by
  m each step), and the curve is the flow dy/dt = y^(1 − k): speed is size to the power 1 − k.
- **Where they meet (Figure 4).** Differentiating the flow once more brings down the factor 1 − n·k, which is exactly how
  the geometric rungs are built. And the Taylor series written from the rungs at t = 0 reaches exactly as far as the flow
  runs: its radius is the distance to the wall, 1/|k|. The geometry at one point knows when the dynamics will break.
- **Exponential growth is the k = 0 member of the operation's exponentials.** Each curve is exponential in its own clock,
  Z(s ∘ₖ t) = Z(s)·Z(t) (proved for k = 1/m), but only k = 0 is exponential in a clock whose ticks simply add. Compounding
  more often closes on that member: r in N slices gives (1 + r/N)^N − 1 → e^r − 1, with a gap of about r²e^r/(2N)
  (Figure 5; this answers GitHub issue #20).
- **It explains two things it wasn't built for (Figure 6).** Decay of reaction order n is the dial at k = 1 − n, and the
  wall is when the reactant runs out (only orders below 1 ever empty). World population from 1750 to 1960 sits on the
  blow-up side with k ≈ −1.01 and a wall this century, which is von Foerster's 1960 "doomsday" curve; after about 1970
  the curve misses, and the dial read off the data turns positive. That miss is kept: one fixed k does not describe
  people.
- **A name instead of the old one:** we suggest **the growth dial** for k read this way, and **the zero-one-infinity
  map** for Figure 2, the picture of where zero and infinity sit in time as you turn k.

## What was already here

Nothing below is redone; this page builds on it.

- **The circle power** a^(∘ₖ n) = ((1 + ka)ⁿ − 1)/k, the "compound growth" row of the operations catalog
  ([0.1.3](../../0__trunk/0_1_3__operations-catalog/)), with the k-log (xᵏ − 1)/k and k-exp (1 + kx)^(1/k) named there
  (Box–Cox; Tsallis's q-logarithm and q-exponential with q_T = 1 − k).
- **e from the circle operation** ([0.3.1](../../0__trunk/0_3_1__e/)): one unit in n slices builds the n-cube, whose
  layers settle on 1/k!. That is Figure 5A here at k = 1.
- **The repetition dial** ([1.2.3](../1_2_3__repetition-dial/)): the same weight (1 + kx)^(1/k), read as counts, with k > 0
  copies avoiding each other and k < 0 bunching. On this page k > 0 is growth that slows as it crowds and k < 0 growth
  that speeds up as it grows: the sign of k means the same thing in both places.
- **Compound growth in the gallery** ([0.5](../../0__trunk/0_5__known-math-gallery/), entry 2) at k = 1, and now entry 11,
  compounding more often (issue #20).
- **The jet solver** ([7.2.9](../../7__pure-math/7_2_9__jet-solver/)): solving y′ = λy at step k gives the operation's power
  (1 + kλ)^i, and stability is the wall. Figure 3C here is the same staircase.
- **Reaction rates** ([8.1.9](../../8__applied/8_1__chemistry/8_1_9__09-rates/)): order n is Tsallis's q-exponential
  with q = n, and orders below 1 empty in finite time. Here that is the dial at k = 1 − n, with the run-out time read as
  the wall.
- **Shape dials** ([2.2.10](../../2__shapes/2_2_10__cube-simplex-sphere/), [2.2.11](../../2__shapes/2_2_11__shape-space/))
  turn k between shapes (cube to simplex), and the levels page ([0.4.4](../../0__trunk/0_4_4__operation-at-levels/)) turns it
  across number systems. Those are dials between shapes; this one is a dial between functions of time.

## How we got there

### Step 1. Geometric: one step is a stretch about the wall

![Geometric and dynamic side by side](figures/3-geometric-and-dynamic.png)

*Figure 3. A: one step x ↦ a ∘ₖ x drawn between a "before" line and an "after" line. At k = 1 every arrow, run backwards,
passes through one centre, the wall. At k = 0 the arrows are parallel: a slide, with the centre at infinity. B: the
curve's rungs at t = 0. C: many steps of a = 1/4 at k = 1, 0, −1. D: the flow, speed against size.*

Write the wall as w = −1/k, so k·w = −1. Then for every a and x,

  a ∘ₖ x − w = (1 + k·a)(x − w)        (Lean: `GrowthDial.stretch_about_wall`)

so one step of the operation is a stretch about the wall by the factor m = 1 + k·a, the slope of y = mx + b. At k = 0 the
factor is 1 and every point moves by the same amount a (`translate_at_zero`): the stretch has become a slide, because
its centre −1/k has run off to infinity. This is the old projective fact that a slide is a stretch about a point at
infinity, and it is the whole difference between adding and compounding.

### Step 2. Dynamic: many steps compound

Take the same step n times. The distance from the wall is stretched n times:

  a^(∘ₖ n) − w = (1 + k·a)ⁿ·(0 − w)        (Lean: `wpow_from_wall`)

which is compounding (Figure 3C). At k = 0 the n steps add up to n·a (`wpow_at_zero`): a line. So **a line is
exponential growth seen from infinitely far away**: the growth is measured from a wall that is no longer anywhere.

The first thing we tried, and it was a miss worth keeping: we expected the dial to change the *kind* of growth along n.
It doesn't. Lift by the curve and every k gives the same thing, Z(a^(∘ₖ n)) = Z(a)ⁿ (`periods_pow`): n equal periods
always multiply the size by the same factor each period. In the number of periods, everything is exponential. The dial
does its work in how the clock reads, which is Step 4.

### Step 3. The growth curve and its flow

Spend a total time t in N equal slices and let N grow (the build of e on 0.3.1). At dial k the slices add up to
(e^(k·t) − 1)/k (check D4), and at k = 1 that is e^t − 1 (Figure 5, issue #20). Now read the operation's own weight as size:

  Z_k(t) = (1 + k·t)^(1/k),  so  dZ/dt = Z^(1 − k),  Z(0) = 1        (check D1, symbolic k)

This is the growth curve. Its per-head growth rate is Z^(−k): for k > 0 growth slows as the size crowds, for k < 0 it
speeds up as the size grows, and at k = 0 the rate is the same at every size, which is what "exponential" means. The
named stops (Figure 1): k = 1 is constant speed (a line), k = 1/m is m equal factors (1 + t/m)^m, the m-cube of side
1 + t/m (check G3), k = 0 is e^t, k = −1 is speed = size², 1/(1 − t).

![The zero-one-infinity map](figures/2-dial-map-zero-one-infinity.png)

*Figure 2. The zero-one-infinity map. Horizontal: the dial k. Vertical: time. The black line t = 0 is "one". The grey
curve is the wall for k > 0, where the size is zero, with "no size yet" before it. The red curve is the wall for k < 0,
where the size is infinite. As k → 0 both walls leave the picture.*

The wall t = −1/k is the moment where 1 + k·t = 0. For k > 0 the size there is 0 (`size_zero_at_wall`); on the blow-up
side the size is 1/(1 + |k|t)^m and has no finite value there (`no_size_at_wall`). So zero and infinity are not two
separate things on this dial: they are the same wall, met in the past when the dial crowds and in the future when it
helps. At k = 0 the wall is at ∓∞ and e^t is never zero and never infinite.

### Step 4. Each curve is exponential in its own clock

Lift the operation by the curve:

  Z_k(s ∘ₖ t) = Z_k(s)·Z_k(t)        (Lean: `clock_pow`, for k = 1/m; check D5 for real k)

Each curve turns the operation into multiplication, exactly as e^t turns adding into multiplication. So every curve on the dial
is "exponential", in a clock whose ticks combine by the operation at its k. Only at k = 0 is that clock the ordinary one, where
ticks just add, and only there does Z(s + t) = Z(s)·Z(t) hold (check D5 measures the miss for the others). That is the
precise sense in which exponential growth is special: **it is the member of the operation's family that is exponential in
plain time.** This is known as the q-algebra of Tsallis's q-exponential (Nivanen, Le Méhauté and Wang 2003; Borges
2004), whose q-sum is our operation.

### Step 5. Geometric again: the rungs at a point

Standing at t = 0, the curve's height, slope, bend and higher rungs are

  Z_k⁽ⁿ⁾(0) = ∏_{j<n} (1 − j·k)        (check G4, symbolic k; Lean: `rung`)

At k = 0 every rung is 1 (`rung_at_zero`): the Taylor series of e^t. At k = 1 the line stops after its slope
(`rung_line_stops`). At k = −1 the rungs are n! (`rung_at_neg_one`), so the series is 1 + t + t² + …, the geometric series
1/(1 − t). Figure 3B shows the bars: positive k cuts the tower down, negative k makes it grow.

## Where the two views meet

![Where they meet](figures/4-where-they-meet.png)

*Figure 4. A: at k = −1/2 the series built from the rungs at t = 0 (2, 4, 12 and 300 rungs) rebuilds the flow's curve
inside |t| < 2 and fans out past the wall at t = 2. B: for every k the series reaches a distance 1/|k|, the distance to
the wall; at k = 0 and at k = 1/m it reaches everywhere.*

There are three places where the geometric picture and the dynamic picture are visibly the same thing.

1. **The flow builds the rungs.** If dy/dt = y^(1 − k), then differentiating once more brings down 1 − n·k:
   d⁽ⁿ⁾y/dtⁿ = ∏_{j<n}(1 − j·k)·y^(1 − n·k) (check M1). The factor that the geometry puts on rung n is exactly what one more
   step of the dynamics produces. The Lean file proves the rung recursion and its stops; the derivative step needs real
   powers, so it is checked symbolically.
2. **The jet at one point knows the wall.** The Taylor series from the rungs at t = 0 has radius exactly 1/|k|, the
   distance to the wall (check M2), and past the wall it diverges (check M3). So the local, geometric data tell you how
   long the dynamics can run before it hits zero or infinity. At k = 0 there is no wall and the series converges
   everywhere; at k = 1/m the series stops after m + 1 terms.
3. **Steps close on the flow.** Euler steps of dy/dt = y with step h multiply by 1 + h each time, which is the operation's power
   at dial h, and close on e (check M4; the jet solver's Step 5 on 7.2.9). Compounding more often is the same move
   (Figure 5): the discrete, stepping view of the dynamics turns into the continuous flow as the step goes to 0.

| | Geometric view | Dynamic view |
|---|---|---|
| One step | a stretch about the wall by m = 1 + k·a; a slide at k = 0 | one period of compounding |
| Many steps | the distance from the wall scales by mⁿ | the staircase a ∘ₖ a ∘ₖ … ; n·a at k = 0 |
| The curve | (1 + t/m)^m: the m-cube of side 1 + t/m | the flow dy/dt = y^(1 − k) |
| At a point | rungs ∏(1 − j·k): height, slope, bend | one more derivative brings down 1 − n·k |
| The wall | the centre of the stretch | the moment the size is zero or infinite |
| k = 0 | centre at infinity, every rung 1 | per-head rate constant: e^t |
| Where they meet | the series' radius 1/|k| | how long the flow runs |

![Compounding more often](figures/5-compounding-to-e.png)

*Figure 5. A: one unit at 100%, compounded 1, 2, 4, 12 and 365 times, against e^t. B: at r = 5% the gap to continuous
growth e^r − 1 shrinks like r²e^r/(2N); monthly and daily marked. GitHub issue #20 asked for this.*

## What it explains that it wasn't built for

![Reactions and population](figures/6-reactions-and-population.png)

*Figure 6. A: decay of order 0, ½, 1 and 2 (dy/dt = −yⁿ) is Z_k(−t) with k = 1 − n; the dots are the walls, where the
reactant runs out. B: world population, a fit of the blow-up side to 1750–1960 (black dots), and the decades after
(open dots), which miss. Inset: the dial read off the data from three neighbouring points at a time.*

**Reaction order (check R1).** For dy/dt = −yⁿ with y(0) = 1 the solution is Z_k(−t) at k = 1 − n, checked against a
numerical integration. Order 0 (k = 1) runs out at t = 1 and order ½ (k = ½) at t = 2: those are the walls 1/k. Orders 1
and up have k ≤ 0, their wall is in the past or at infinity, and they never empty. This is already on the rates page
(8.1.9) as "order n is a Tsallis q-exponential with q = n"; what the dial adds is why the run-out time is what it is.

**World population (check R2).** Fitting N(t) = C·(T − t)^(1/k) to the UN's rounded estimates for 1750 to 1960 gives
k = −1.009 with a wall at T ≈ 2038 and a 2.3% scatter. So for two centuries world population grew like speed = size²,
on the blow-up side, as von Foerster, Mora and Amiot found in "Doomsday: Friday, 13 November, A.D. 2026" (Science 132,
1960, 1291–1295; their data put the wall in 2026, ours in 2038). Then the curve misses: by 2010 it predicts 8.2 billion
against 6.9. The dial read off the data, k = −d ln(per-head rate)/d ln N, averages −1.06 up to 1960 and is between +0.2
and +1.5 since 1970: growth now slows as numbers rise. **This is a negative result we keep:** one fixed k does not
describe people. The dial is the right language for the change (k crossing zero is the turn from speeding up to
slowing down, the demographic transition), but a k that moves is a model with more in it, the question asked on
[1.2.2](../1_2_2__where-k-moves/).

## The ledger

What we tried and what came of it, in order.

| Step | Tried | Result |
|---|---|---|
| 1 | One step of the operation as geometry | a stretch about the wall; a slide at k = 0 (proved) |
| 2 | Does the dial change the kind of growth along n steps? | no: n periods are exponential at every k (proved); a miss we keep |
| 3 | Read the operation's weight as size in time | the growth curve, the flow dy/dt = y^(1 − k), the walls as zero and infinity (proved and checked) |
| 4 | Which curve is exponential in plain time? | only k = 0; each curve is exponential in its own clock (proved for k = 1/m) |
| 5 | The rungs at a point | ∏(1 − j·k); stops at k = 1/m, n! at k = −1 (proved) |
| 6 | Do the two views meet? | yes: the flow builds the rungs, and the series reaches exactly to the wall (checked) |
| 7 | Compounding more often (issue #20) | (1 + r/N)^N − 1 → e^r − 1, gap ≈ r²e^r/(2N) (checked) |
| 8 | Real growth: reactions, population | reactions fit exactly; population fits to 1960 and then misses (kept) |

## Assumptions

- The Lean theorems hold over any commutative ring (the last one over a field). `stretch_about_wall`, `wpow_from_wall`
  and `size_zero_at_wall` assume a wall exists, k·w = −1, which needs k to be a unit (any k ≠ 0 over a field).
- `clock_pow` and `periods_pow` are about (1 + k·t)^m with m a whole number. That is the growth curve when k = 1/m; the
  Lean file does not need k·m = 1, but the reading as Z_k does. For other k, and for e^t as the k → 0 limit, Lean is
  silent: core Lean has no real numbers, so those are checked numerically or symbolically.
- The flow dy/dt = y^(1 − k) is taken on 1 + k·t > 0, before the wall, where real powers are defined.
- The population check uses rounded estimates (the UN 2015 column of Wikipedia's "Estimates of historical world
  population", read Dec 1, 2026), not measurements, and fits a three-number curve to six points. The local dial uses
  finite differences over gaps of 10 to 50 years and is noisy; only its sign is claimed.
- Which settings are proved and which are only checked numerically: proved, Steps 1, 2, 4 (k = 1/m) and the rung stops;
  checked, the flow, the k → 0 limits, the series radius, compounding, reactions and population.

## Known vs new

| Claim | Status | Sources |
|---|---|---|
| (1 + kt)^(1/k) solves dy/dt = y^(1 − k); line, polynomial, exponential, finite-time blow-up | known | Tsallis 1988 (q-exponential, q = 1 − k); Box & Cox 1964; the equation y′ = yᵖ is textbook |
| Each curve turns the operation into multiplication, Z(s ∘ₖ t) = Z(s)Z(t) | known | Nivanen, Le Méhauté & Wang 2003; Borges 2004 (the q-sum and q-product) |
| A step of the operation is a stretch about −1/k; a slide when the centre is at infinity | known | homotheties of the line (the ax + b group); already used on 1.6.4 (chaos and composition) |
| Rungs ∏(1 − jk) at t = 0; radius of the series 1/|k| | known | the binomial series (Newton); radius from the nearest singularity |
| (1 + r/N)^N → e^r; gap ≈ r²e^r/(2N) | known | Bernoulli, Euler |
| Reaction order n as the dial at k = 1 − n, run-out at the wall | known (the reading of the run-out time as the wall is ours) | integrated rate laws; repo page 8.1.9 |
| World population 1750–1960 on the hyperbolic side, k ≈ −1 | known | von Foerster, Mora & Amiot 1960; Kremer 1993 |
| Zero, one, infinity and time as one wall that moves with k (the zero-one-infinity map) | reframing | this page; Brennan's high-school idea |
| The geometric view and the dynamic view on one table, meeting at the wall | reframing | this page |

Nothing here is new mathematics. What the page adds is one picture that ties these known facts to the operation, and the Lean
proofs of the ring-level pieces.

## Open

- A k that moves with the size (logistic and Richards curves, the demographic transition) is a second dial or a dynamic
  dial; see 1.2.2 and the written dial on 4.4.22.
- The repo elsewhere is mostly geometric; which other pages need their dynamic side drawn is listed in the report for
  this page, not fixed here.

## Files

- `README.md` (this page), `growth.py` (shared helpers: the operation, the curve, the rungs, the fits, the population data),
  `checks.py` → `checks_output.txt`, `figures.py` → `figures/`.
- Lean: `lean-library/FusedAlgebra/Topics/Lean_1_2_5__GrowthDial.lean`.
- Claims C40 (theorem) and C41 (checked result) in [docs/claims.csv](../../../docs/claims.csv).
