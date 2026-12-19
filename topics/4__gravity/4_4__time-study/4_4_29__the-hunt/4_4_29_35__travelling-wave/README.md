# A travelling wave on one row: does a bump hold its shape?

**Tree [4.4.29.35-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 5.4 (waves and solitons)

> **Since then:** Axiom 5, which this page uses, was folded into axiom 6 on Dec 4, 2026 (a frame's tick is one of axiom 6's turns, C113), so read "axiom 5" below as axiom 6's tick. The page is kept as it was written. Current axioms: [docs/AXIOMS.md](../../../../../docs/AXIOMS.md).

> **Names:** a "bump" here is a bump in the *clock step*, the difference between two neighbouring clocks (the
> quantity sync sees, C69); "the row" is one line of cells of the clock net; a "soliton" is a wave that travels without
> changing shape; "tore" means a link between two cells slipped by a whole turn. See
> [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md).

*Dec 2, 2026.* Brennan, Dec 2, 21:20: "I think particles are like waves on the lattice", then "A knotted wave", then
"We should probably start with just solitions though ... See what [you] figure out". The open question it answers to is
C99's (page [0.8](../../../../0__trunk/0_8__knock-out/README.md)): what makes a particle last? This page is the first
step only: plain solitons on one row, no knots, no 2D or 3D. It changes no axiom. His hunch is logged in
[INTUITIONS.md](../../../../../docs/INTUITIONS.md).

Runs: [`runs.py`](runs.py) → [`runs_results.json`](runs_results.json), [`runs_output.txt`](runs_output.txt) (about
3 minutes). Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **10 of 10 pass** (a second).
Pictures: [`figures.py`](figures.py) → [`figures/`](figures/).

## Result first

**No. On a row built from the axioms, no travelling bump keeps its shape.** Small bumps travel at the sound speed but
spread, as a wave does on any grain. Bigger bumps spread faster. Bumps past about 1.5 radians tear a link by a whole
turn. Nothing in between holds.

**The reason is simple, and it bounds the theory.** A soliton needs two effects that pull opposite ways: the grain makes
short waves run slow, so something else has to make big waves run fast. On the clock row, the only thing that cares how
big a wave is turns out to be the clock's wrap (the cost 1 − cos of the clock step), and it makes big waves run
*slower*. Both effects push the same way, so nothing balances. The dial k gives no help: through the lift it is only a
change of units, and it drops out exactly.

**Two unproven rows show what a lasting wave would need.** A stiffening spring (a cost that grows faster than the
square) makes true solitons at once. A shared clock (axiom 2 swapped out, as in 0.8's knock-out) makes the classic 1D
soliton, a whole-turn kink that travels intact. The axioms forbid the second and don't give the first.

**Verdict on the lead:** plain solitons are a dead end on one row, and that is worth knowing, because it says what a
lasting wave needs: something that stiffens, or a turn the wave can't shed. In one row a turn can always be shed, since
there is no loop for it to be held around. In 2D and 3D there are loops, and that is where the knotted wave would
live. So the lead isn't closed. The next step has a sharp question, set out at the end.

![Four rows of snapshots. Small bump: travels 400 cells and loses about a tenth of its height, with a small ripple behind. Middle bump: leans back, sheds a long train of ripples and is about half as tall. Big bump: one link at the start spikes off the scale (a whole-turn slip) and the rest leaves as a smaller leaning pulse with ripples. Unproven stiffening spring: the bump breaks into a row of sharp pulses, tallest in front, that each keep their shape.](figures/1-bump-along-the-row.png)

*Figure 1. One bump sent along the row at the sound speed, heights scaled to the start. Grey t = 0, blue t = 200, red
t = 400. The three clock rows lose shape; only the unproven stiffening spring makes pulses that hold.*

## The journey

**1. Look first.** The repo had met solitons twice. [5.4.1](../../../../5__fields/5_4_1__solitons-rungs/README.md)
found that KdV's two-soliton formula is the operation's cube. [4.4.29.9](../4_4_29_9__solitons-and-tangles/README.md)
found dark solitons on the coil rope and showed they decay into tangles in 2D, but its motion (the Gross–Pitaevskii
equation) was put in by hand. So the question still open was whether the axioms' *own* motion carries a soliton. That
is what this page tests.

**2. The row from the axioms.** One line of cells. Each cell has its own clock θ (axiom 2), a turn, a unit complex
number (axioms 1, 6 and 7). Each link costs 1 − cos(θₙ₊₁ − θₙ), the sync cost of axiom 3, the same net as C75 and 0.8.
For motion:

- **x = 1 (axiom 5 off), the plain read.** Each step reads only the last state, so sync only relaxes. **The bump
  doesn't travel at all** (T1): after t = 100 it has moved 0 cells and sagged to 27 % of its height. A travelling wave
  needs momentum.
- **x = 2 (flagged axiom 5, memory dial μ = 1, no loss).** Now θ̈ = sin(θₙ₊₁ − θₙ) − sin(θₙ − θₙ₋₁). This is the
  only way the axioms let a wave travel, and axiom 5 is a flagged patch, so the page is flagged as a forced fit (see
  below). Long waves move at speed 1 cell per time unit, the sound speed.

**3. The test.** A bump A·sech²((n − 600)/w) in the clock step, given the rates of a right-moving sound wave of speed v,
on a ring of 4096 cells. After 400 cells, two scores: how much of its height it kept, and how well its start shape
matches the end profile anywhere on the row (1 = unchanged).

**4. The sweep (figure 3).** Five sizes, four speeds, width 5 cells.

- **Small (A = 0.05):** keeps 97 % of its shape, but its height falls to 88 %. A straight spring, cost ½(step)²,
  gives the same 88 % (T5). So at this size the loss is the grain alone.
- **Middle (A = 0.3, 0.8):** worse, and worse with size at every speed (T2). The bump leans back and sheds ripples
  (figure 1, middle).
- **Big (A = 1.5):** below the sound speed it falls to a third of its height; at or above it, it **tears**: one link
  slips by a whole turn (its clock step jumps to about 2π) and the rest leaves as a smaller pulse (T3).
- **Biggest (A = 2.5):** tears at every speed, and the torn link keeps spinning: by t = 400 its step has wound
  past a thousand radians.
- **Speed changes little.** No speed rescues a bump; a bump sent slower than sound just splits, part going each way.

![A grid of scores, rows bump height 0.05 to 2.5, columns speed 0.6 to 1.1. Small bumps score 0.94 to 0.97, then 0.91, then about 0.7, then 0.56 and 0.52 below the sound speed and tore at and above it; the top row tore at every speed.](figures/3-size-and-speed.png)

*Figure 3. How well the start shape survives 400 cells. No cell is 1.*

**5. The lasting test (figure 2).** A soliton might take a while to form, shedding ripples first. So I followed the
leading bump to t = 1200. On the clock row it never stops shrinking (T4): between t = 600 and 1200 it loses 10 %, 15 %
and 19 % of its height at A = 0.05, 0.3 and 0.8, and the A = 0.8 bump falls as t^(−1/3), the textbook rate for a wave
spreading on a grain. On the unproven stiffening spring the A = 0.3 bump settles by t = 200 into a narrow soliton whose
height then holds to 0.2 % (T6).

![Height of the leading bump against time on log axes. The straight spring and the small clock bump fall slowly together; the A = 0.3 and A = 0.8 clock bumps fall faster, the last one along a t^(-1/3) line. The two stiffening-spring bumps rise to about 1.4 and 1.2 and stay there, wobbling as they cross cells.](figures/2-height-over-time.png)

*Figure 2. Only the unproven stiffening spring keeps a bump's height. The wobble is the soliton passing from cell to
cell.*

**6. A miss, kept: the wide gentle bump.** Widen the bump to 20 cells and keep it small, and it keeps 99.9 % of its
height over 400 cells. That looked like a soliton. It isn't: computed exactly on the same row, it is down to 72 % by
t = 100 000 (T9). The grain spreads a bump of width w on a time that grows like w³ (a 5-cell bump at t = 1200 matches a
20-cell bump at about t = 77 000, a factor of 64), so wide bumps only spread slowly. They still spread.

**7. Why nothing balances (figure 4).** Two things set how fast a piece of wave moves:

- **The grain.** A wave whose crests are a few cells apart moves slower than a long one (speed cos(q/2) at q radians
  per cell). This is true of every lattice.
- **The size.** On a link already stretched by a step r, a small extra wave moves at √(cos r), slower the bigger the
  step. The clock's wrap softens the link.

A soliton forms when big moves fast and short moves slow, so that the front of a pulse runs ahead as fast as the grain
holds it back. That is the stiffening spring (speed √(1 + 3r²), red). The clock row has both slowing, so every pulse
leans back, sheds its short parts as ripples and spreads. In the language of the literature: the row is a
Fermi–Pasta–Ulam–Tsingou chain with a softening link, whose long-wave limit is the defocusing modified KdV equation,
which has no bright solitons.

![Left: speed against how short the wave is, falling from 1 to 0. Right: speed against clock step. The clock row's curve falls below 1 as the step grows; the unproven stiffening spring's curve rises above 1.](figures/4-why-nothing-balances.png)

*Figure 4. Left, the grain slows short waves. Right, the clock row slows big ones too (blue). A soliton needs the
red curve.*

**8. Sweeping k: it drops out.** The coordinator's plan asked for a sweep over the dial. Put the clocks as real elements
a on dial k and write both the link cost and the motion through the lift, u = ln(1 + k·a)/k (C02): the row in u is the
straight spring exactly, whatever k is. I ran the row directly in a for k = −1, 0.5, 1 and 2 and read it back through
the lift; it matches the k = 0 row to 3 × 10⁻¹⁰ (T8). This is the content of C03 (every nonzero dial is multiplication
in other units), seen in motion: **the dial can't supply the size effect a soliton needs.** The only size effect left on
the row comes from the clock's wrap (axioms 6 and 7), and that one softens. On the complex dial itself, k only sets the
units of a (a = (e^{iθ} − 1)/k), so there was nothing further to sweep.

**9. What a lasting 1D wave needs: the shared clock (figure 5).** The best known 1D soliton is the sine-Gordon kink: the
clock reading climbs one whole turn across a short stretch, and the turn can't be shed because far away on both sides
the clocks sit at the same zero. That needs a pull of every clock toward one shared zero, h(1 − cos θ), which is
exactly 0.8's knock-out of axiom 2. With it the kink travels intact: height within 1 to 6 %, speed within 3 % (T7). With
own clocks (the axioms), the same start breaks into two sound pulses going opposite ways, each of which then spreads as
in figure 2. 0.8 found the price of the shared clock already: it screens gravity past 1/√h cells. So the one 1D
soliton that lasts by its shape costs the long-range pull.

![Left: with a shared clock, a one-turn step moves from cell 600 to 800 keeping its shape. Right: with own clocks, the same step leaves a quarter turn behind going left and three quarters going right at the sound speed.](figures/5-shared-clock-kink.png)

*Figure 5. A whole turn travels intact only when every clock is pulled to one shared zero (left). With own clocks the
turn is no longer one thing (right).*

## What it tells us

- **On one row the axioms carry waves but no solitons.** Every bump either spreads or tears.
- **The only size effect is the clock's wrap, and it softens.** k is a change of units (C03) and adds none.
- **A turn on one row can't be kept.** With own clocks there is no zero to hold a whole turn against, and no loop to
  hold it around; the torn link's whole-turn slip costs nothing at all, so nothing feels it.
- **So a lasting wave needs a turn held around a loop.** That is the kept turn of 4.4.29.18, which needs two or more
  dimensions, and the knot is one way to hold a turn in 3D without a shared clock: the wave's shape itself would
  be the thing that can't be shed.

**The sharp question for the next step (known math, not ours).** In two or more dimensions a kept shape has a second
hurdle, Derrick's theorem (1964): with a cost built only from neighbour differences, as ours is, a static lump in 3D
can always lower its cost by shrinking. Knotted solitons (Faddeev and Niemi 1997) get round it by adding a
four-neighbour term, the Skyrme term, that resists shrinking. So the question for a knotted wave on the net is: does
anything in the axioms play the Skyrme term's part? On a grain the cell size stops the shrinking (0.8's freeze is that
stop), but then the knot is pinned. Whether a knotted wave can move freely is the open part.

## Negative results, kept

- **No soliton on the row from the axioms** at any size or speed tried (A from 0.05 to 2.5, v from 0.6 to 1.1, widths 2
  to 20).
- **x = 1 doesn't travel.** Without axiom 5's memory, there are no travelling waves at all.
- **The wide gentle bump** looked like a soliton over 400 cells and isn't (T9).
- **Big bumps tear**, leaving a whole-turn slip on one link that costs nothing and goes nowhere.
- **The dial adds nothing** (T8).

## Forced fit

- **Tuned:** axiom 5 at x = 2 with μ = 1 (no loss), a flagged patch, so every use is a forced fit; it is the only way
  the axioms let a wave travel at all. The two comparison rows, the stiffening spring and the shared clock, are
  unproven for contrast, not tuned to a target.
- **Against:** a soliton, a travelling bump that keeps its shape.
- **Where it broke:** even with the patch, no bump holds its shape; the patch makes waves travel but supplies no size
  effect, and the clock's wrap pulls the wrong way.

## Assumptions

- One row of cells, periodic, 4096 cells; each cell a clock θ (unit complex number); link cost 1 − cos of the clock
  step, as on C75 and 0.8. Worked in clock steps and clock rates, which sync sees (C69).
- Motion from flagged axiom 5 at x = 2, μ = 1: θ̈ equals the sync pull, stepped by velocity Verlet at Δt = 0.05
  (energy kept to 3.4 × 10⁻⁴ or better, T10). x = 1 for the no-memory run.
- Start: a sech² bump in the clock step with the rates of a sound wave of speed v. Other starting shapes weren't tried.
- Unproven for comparison: the cost ½r² + ¼r⁴ (stiffening, FPU-β), and a pull h(1 − cos θ) to one shared zero (h = 0.01,
  0.04), the knock-out of axiom 2.
- The k sweep writes both the cost and the motion through the lift u = ln(1 + k·a)/k; a cost written another way in a
  would be a different, hand-chosen rule.
- Checked numerically. No Lean.

## Known vs new

| Piece | Status |
|---|---|
| A wave on a lattice spreads; height falls as t^(−1/3) | known: lattice dispersion, Airy asymptotics |
| A chain with a stiffening link (FPU-β) carries solitons; a softening one has no bright solitons | known: Zabusky and Kruskal 1965; Friesecke and Wattis 1994 (solitary waves need a link that stiffens); long-wave limit mKdV |
| A chain of turns with cost 1 − cos and no shared zero is a softening FPU chain | known (the classical XY / rotor chain) |
| The sine-Gordon kink; discrete kinks move nearly freely when wide | known: Frenkel and Kontorova 1938; Peyrard and Kruskal 1984 |
| Derrick's theorem; the Skyrme term; knotted solitons | known: Derrick 1964; Skyrme 1961; Faddeev and Niemi 1997 |
| The dial drops out of the motion through the lift | follows from C02 and C03; the check in motion is ours |
| Reading: on the axioms' row no wave lasts, the only size effect is the wrap and it softens, so a lasting wave needs a turn held around a loop | ours (a bound, claim C100) |
