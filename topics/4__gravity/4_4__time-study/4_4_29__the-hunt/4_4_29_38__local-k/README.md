# Local k: what if each cell carries its own dial?

**Tree [4.4.29.38-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · follows [4.4.29.36](../4_4_29_36__vortex-ring/README.md) · also at 4.2 (gravity bridges) and 5.4 (waves and solitons)

> **Since then:** Axiom 5, which this page uses, was folded into axiom 6 on Dec 4, 2026 (a frame's tick is one of axiom 6's turns, C113), so read "axiom 5" below as axiom 6's tick. The page is kept as it was written. Current axioms: [docs/AXIOMS.md](../../../../../docs/AXIOMS.md).

> **Names:** "local k" means a **dial field**: every cell of the clock net has its own k instead of one k for the whole
> net. The **slope** of a value a on dial k is m = 1 + k·a (axiom 1's lift). A **rate reading** takes k = iκ, so κ is the
> cell's turn per entry, its clock rate. A **price reading** takes κ as the price of one more unit of a kept amount n at
> that cell, as C70 found for energy; "price" is the shadow price of optimisation, not money. In physics a dial field
> that only changes units is a **pure gauge**. The "borrowed fluid net" is the Gross–Pitaevskii equation, put in by hand
> for contrast, as on 4.4.29.36. See [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md).

*Where it sits:* C107 is listed in [docs/AXIOMS.md](../../../../../docs/AXIOMS.md)'s Limits section, next to the core results
and not among them.

*Dec 3, 2026.* After the smoke ring died on the clock net (4.4.29.36), the next idea on the table was to let k vary from
place to place, each cell carrying its own k, and see whether that gives the net a curve and gives particles something
to hold on to. Brennan: "Try local k". This page asks three things: (1) how two cells with different k combine, and
whether that rule is forced or picked by hand; (2) whether k should move with the clock, and how; (3) whether rings,
grey dips and waves last when k is local. It changes no axiom. The axioms are listed only on
[AXIOMS.md](../../../../../docs/AXIOMS.md).

Runs: [`runs.py`](runs.py) → [`runs_results.json`](runs_results.json), [`runs_output.txt`](runs_output.txt) (about
5 minutes on four cores), on the tools in [`localk.py`](localk.py), which reuses 4.4.29.36's
[`ring.py`](../4_4_29_36__vortex-ring/ring.py) unchanged. Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **10 of 10 pass** (about 20 seconds). Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/). Lean: [`Lean_4_4_29_38__LocalK.lean`](../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_29_38__LocalK.lean),
14 theorems, no `sorry`. Claim [C107](../../../../../docs/CLAIMS.md), a bound.

## Result first

**Local k gives no curve, and on its own it doesn't help a particle last.** How two cells on different dials combine
is not a choice: the lift forces it. They multiply slopes, and a value moved to another dial must keep its slope
(proved in Lean). Then a dial picked cell by cell is only a change of units cell by cell. Carry a value round any loop
of dials and it comes back unchanged, so nothing is held round the loop and there is no curvature (proved). On the net,
a ring run with every cell's dial redrawn at random every tick matches a run with one fixed dial to 1.6 × 10⁻¹⁴.

**Read as a clock rate (k = iκ), a fixed field of rates doesn't save the ring either.** Random rates, small or large,
and a smooth wave of rates along the ring's axis all let it die; the wave kills it sooner. But let κ move with the sync
pull, and it is exactly axiom 5's momentum (proved in Lean; equal to the last digit on the net). So axiom 5's "rate"
can be read as a dial that each cell carries and the sync pushes. That is a new reading of a flagged axiom, not a
derivation of it.

**Read as the price of a kept amount, local k turns into a fluid, and then a cost per cell decides everything.** C70
found that the price of energy at a place is its clock rate. Give each cell an amount n with κ as its price, write
ψ = √n·e^{iθ}, and move it by C61's path weight at k = i: the result has the form of the borrowed fluid net (the
lattice Gross–Pitaevskii equation), with the per-cell cost left open. With **no** cost, the ring and the grey dip die. With the
**borrowed** cost (n − 1)², both last: the ring travels and keeps about its size, the dip keeps its speed. With the
**lift's own** cost (ln n)² (C87), the cost of an empty cell is infinite, because n = 0 is the wall, where the slope is
zero. So a ring's core doesn't empty (its smallest amount stays above 0.08 on the radius-12 ring, against 2 × 10⁻⁴ for the borrowed cost), and the ring shrinks while it travels
(radius 12 → 4 by t = 100; radius 8 gone by t = 70). On one row the same cost keeps a shallow dip that moves near sound speed and holds its shape.

**This is the same motion 4.4.29.36 found in its round 2, reached another way.** While this page was running, the
ring thread gave each cell a size through the lift and moved it by C61's path weight, and got the same answer: the
borrowed cost holds the ring, the lift's own cost lets it die, and what decides it is whether the core can empty and
spread over about half a cell (C101, widened). The price reading lands on that motion from C70 instead of from the
slope's size, and the two runs agree. So local k read as a price adds no new freedom either: it is C101's sized cells.

**Is it a lead?** Not on its own. Every reading of local k I tried collapses onto something already on the tree:
units (C03, C13), axiom 5's momentum, or C101's sized cells. That is worth keeping as a bound: it closes local k as a
place for curvature or for a lasting particle to come from. One small thing is new and useful: two independent routes
(C70's price and the lift's slope size) give the same sized-cell motion, which makes that motion look less like a
choice. The lead that is left is C101's, now reached twice: **does the theory give a size cost that is finite at zero
size, so a core can empty?** The lift's own cost says no. The cost's knob g is still borrowed, so the price runs are
marked as a forced fit.

![A value carried round a loop of dials](figures/fig1_gauge.png)

*Figure 1. Left: eight cells, each with its own dial. The value changes from cell to cell; the slope does not. Right: a
value carried round loops of 3 to 50 random complex dials comes back unchanged to rounding.*

## The journey

### 1. How do two cells with different k combine?

Axiom 1 gives one thing that doesn't depend on the dial: the slope m = 1 + k·a, because the lift turns the operation
into multiplication of slopes, 1 + k(a ∘ₖ b) = (1 + k·a)(1 + k·b). So a cell on dial k and a cell on dial k′ can only
be compared through slopes. Moving a value from k to k′ while keeping its slope gives a′ = (k/k′)·a, and this is the
only such move (`transport_keeps_slope`, `transport_unique`). It carries the operation on k to the operation on k′
exactly (`transport_hom`), so it is C03's change of units, done cell by cell.

Two values on different dials combine by multiplying slopes, and the answer's value depends on which dial it is read on
while its slope does not (`mixed_lift`, `mixed_unique`; on one dial it is the operation itself, `mixed_same_dial`).
This is **forced**: any rule that keeps the lift is this one. Nothing is chosen by hand here.

Carrying a value along a path of dials depends only on the two ends (`transport_compose`, `carry_slope`), so round
any closed loop it comes back unchanged (`loop_trivial`, `carry_loop`). That is what "no curvature" means: nothing is
held round a loop. It is the same answer 4.2.2 found from the other side, where a weight field d ln k is pure gauge
(S7) and a dial that varies only by place can't give a curve in 3D or 4D (C13, Schur). And the sync never sees the dial
at all: the pull between two cells reads their relative slope, which doesn't change when either cell changes dial
(`relative_slope_regauge`; numerically, T2).

**Test A.** I ran the 4.4.29.36 ring (radius 6 and 10, axiom 5's momentum) twice: once on one dial, once with every
cell's dial redrawn at random every tick and each value carried to its new dial by its slope. The two runs agree to
1.6 × 10⁻¹⁴ in every clock. The ring shrinks exactly as before (radius 10 → 7.3 by t = 8). A static or jumping dial
field is units, nothing more.

### 2. Should k move with the clock?

If the dial is only units, the next place it could matter is if it is something the cells *do*. The natural reading is
k = iκ: then a value a gives slope 1 + iκa, and with every cell writing the same step, κ is how far the cell's clock
turns per entry, its clock rate. Two choices follow.

**B1, a fixed field of rates.** Each cell has its own rate and the net syncs as usual (θ̇ = κ + pull). This is the
Kuramoto model with spread natural frequencies, known math. It changes nothing a ring needs:

| rate field, ring radius 10 | quarter radius at | gone at |
|---|---|---|
| one rate everywhere | t = 42 | t = 44 |
| random, spread 0.1 | t = 40 | t = 44 |
| random, spread 0.3 | t = 40 | t = 42 |
| random, spread 1.0 | t = 56 | t = 60 |
| wave along z, 0.05 | t = 30 | t = 32 |
| wave along z, 0.2 | t = 20 | t = 22 |

Big random spreads slow the death a little (the cells stop agreeing, so the pull is weaker), and a smooth rate wave
kills the ring sooner: it twists the clocks along the axis and shears the loop.

![Rate fields don't save the ring](figures/fig2_rates.png)

*Figure 2. Ring radius over time with fixed rate fields. Every ring dies (×).*

**B2, a rate that moves with the sync current.** Let κ change by the pull: κ̇ = pull, θ̇ = κ. That is exactly axiom 5's
momentum (x = 2, μ = 1). With memory, κ_next = μ·κ + pull, it is axiom 5's two-entry write with memory dial μ
(`rate_dial_is_axiom5`, which states it as 4.4.30's `AppendOnly.write`). On the net the two runs agree to the last digit
(clock difference 0.0, T4).

So the answer to "should k move with the clock" is: if it does, in the simplest way, it *is* axiom 5. That gives axiom
5 a reading it didn't have, "each cell carries its own dial, and the sync pushes it", but it doesn't take axiom 5's
flag off: the choice to let κ move with the pull, and with this μ, is still made by hand.

### 3. The price reading: local k as the price of a kept amount

C70 found that the price of one more unit of energy at a place is its clock rate there. So take that literally: each
cell holds an amount n of something kept (its total over the net doesn't change) and κ is its price there. The lift
already says how size and turn sit together in one value: a cell's slope is √n·e^{iθ}, and the link between two cells
reads Re(m̄ᵢmⱼ) = √(nᵢnⱼ)·cos(θⱼ − θᵢ). C61 says the operation at k = i is the path weight, which gives motion of the
first order in time. Put these together and the motion is

  i·ψ̇ = −½·(lattice Laplacian)ψ + V′(n)·ψ, ψ = √n·e^{iθ}, κ = −θ̇,

the lattice Gross–Pitaevskii equation, with the per-cell cost V(n) left open. This is the kind of motion 4.4.29.36 said
a smoke ring needs: phase and size pushing on each other. It keeps energy and the amount (T5). I tried three costs:

- **none**, V = 0: nothing gives a core a thickness;
- **borrowed**, V = (g/2)(n − 1)², the textbook fluid's cost (g = 0.5);
- **the lift's own**, V = (g/2)(ln n)², the size cost fair to multiplying slopes (C87, g = 0.5). It is infinite at n = 0,
  which is the wall: an empty cell has slope 0 and no way back.

**The ring (radius 8, box 48³; and radius 12, box 56³).**

| cost | what the ring did by t = 100 |
|---|---|
| none | wobbled (radius 7 to 10.5), drifted 11 cells and broke up by t = 70; the core empties but nothing gives it a thickness |
| borrowed | **lasted**: radius between 7.1 and 8.5 the whole time, travelling steadily, 23 cells in 100 (0.23 per unit time) |
| lift's own, radius 8 | shrank steadily, 8 → 2.2 by t = 60, gone by t = 70, travelling faster as it shrank (27 cells) |
| lift's own, radius 12 | shrank steadily, 12 → 4.0 by t = 100, travelling 30 cells; its core never emptied (smallest n 0.08) |

![The ring under the price reading](figures/fig3_price_ring.png)

*Figure 3. Left: ring radius over time for the three costs. Right: the smallest amount anywhere on the net. With the
borrowed cost the core empties (n near 0) and the ring lasts; with the lift's own cost the core never empties and the
ring shrinks.*

The difference is the core. A vortex core is where the turn has no direction, so the amount there must fall to zero.
The borrowed cost lets it, at a finite price, and the ring is then a proper fluid ring: it travels on the flow it makes
and its forward push holds its size. The lift's own cost makes an empty cell infinitely dear. The core stays partly full,
the turn can't settle on one line, and the ring loses size while it travels. In the slices (figure 4) the borrowed ring
has two clean holes where it cuts the slice; the lift ring's holes are shallow and smeared.

![Slices through the ring](figures/fig4_slices.png)

*Figure 4. A slice through the ring: the amount n at the start and at the end, and the local dial κ at the end, for the
borrowed cost (top) and the lift's own cost (bottom).*

**The grey dip on one row (1024 cells).** A grey soliton is a travelling dip in the amount, the 1D cousin of the ring.
It started at half the sound speed c = √g.

| cost | measured speed (to t = 250) | dip |
|---|---|---|
| none | 0.03 | stopped and spread into wide waves |
| borrowed | 0.348 (started at 0.354) | **kept its speed and depth** (smallest n breathing between 0.24 and 0.32) |
| lift's own | 0.69 (sound 0.71) | reshaped into a shallower dip (smallest n 0.52 → 0.56 from t = 100 to 250), holding its shape |
| lift's own, fast start (0.8c) | 0.72 | a shallow near-sound dip (smallest n 0.78 → 0.82), slowly filling |

On one row the lift's cost doesn't need to empty a cell (a grey dip never reaches n = 0), so it keeps a dip; it just
reshapes it into a shallower one that moves close to the sound speed. This is the 1D analogue of a lasting wave that
4.4.29.35 couldn't find on the clock net, and it lasts here only because of the cost.

![The grey dip on one row](figures/fig5_row.png)

*Figure 5. Left: the dip's depth over time. Right: its shape at t = 200.*

### 4. Does local k give a curve?

Not as a dial field: section 1 proves a static or jumping dial field is units, and loops hold nothing. In the price
reading κ is not a free field anymore, it is set by the amount n and its flow. Small waves on such a fluid move as if on
a curved spacetime set by the flow (the acoustic metric, Unruh 1981). That is known math and could be a way for the
price reading to give waves a curve, but I did not test it here, and it would be a curve for sound in the net, not yet
gravity.

## What it tells us

- **A dial chosen cell by cell is units.** The rule for combining different dials is forced by the lift, and with it
  nothing is held round a loop. Local k can't be the source of curvature (agrees with C13 and C03).
- **A dial that moves with the sync pull is axiom 5.** Its "rate" is a local dial. That is a reading of axiom 5, which
  stays flagged.
- **A dial read as a price gives first-order motion with a size per cell,** the thing 4.4.29.36 said a smoke ring needs,
  from C61 and C70. It is the same motion as 4.4.29.36's round 2, which got there from the slope's size, and the two
  agree run for run. What neither gives is the cost per cell. With the lift's own cost the wall forbids an empty core,
  and rings shrink; with the borrowed cost they last.
- **So local k adds nothing new, and the hunt's question stays C101's:** does the theory set a size cost that is finite
  at zero size, so a core can empty?

## Negative results, kept

- **A dial field changes no motion** (T1, T2, T6): every run with local k matches one fixed k.
- **Fixed rate fields don't save the ring** (T7), and a rate wave kills it sooner.
- **Letting the rate move with the pull adds nothing new** (T4): it is axiom 5's momentum, under which rings collapse at
  light speed (4.4.29.36).
- **The price reading with no cost per cell holds nothing** (T8, T9): the ring grows and breaks up, the dip stops and
  spreads.
- **The lift's own cost doesn't hold a ring** (T8): the wall keeps the core from emptying and the ring shrinks. My
  expectation was that a cost from the theory itself would do at least as well as the borrowed one; it doesn't.

## Forced fit

- **Tuned:** in the price reading, the cost per cell and its knob g = 0.5 are put in by hand. The borrowed cost
  (n − 1)² is chosen because it is the one known to hold rings; the lift's shape (ln n)² comes from C87, but its knob is
  still borrowed (C87 says the theory gives the shape, not the knob). Motion in the rate tests uses flagged axiom 5.
- **Against:** a lasting ring of turn in 3D, and a lasting dip on one row.
- **Where it broke:** with no cost, nothing lasts; with the lift's own shape, the ring shrinks because the wall forbids
  an empty core. Only the borrowed cost holds a ring.

## Assumptions

- The lift 1 + k(a ∘ₖ b) = (1 + k·a)(1 + k·b) (axiom 1) and a field of dials k with k ≠ 0 at every cell. The Lean
  theorems hold over any field (the rate theorem over any commutative ring) and carry those hypotheses.
- Test A and B: one clock θ per cell on a periodic cubic net (40³ for A and B1, 32³ for B2), link cost 1 − cos of the
  clock step, as on 4.4.29.36. Plain sync θ ← θ + Δt·(κ + pull) with Δt = 0.4/6; axiom 5 at x = 2, μ = 1, velocity
  Verlet at Δt = 0.05. Ring start: 4.4.29.36's solid-angle field.
- Rate fields: random κ with a normal spread of 0.1, 0.3 or 1.0 (seed 3), or κ = A·sin(2πz/L) with A = 0.05 or 0.2.
- Price reading: ψ = √n·e^{iθ} per cell, motion i·ψ̇ = −½·Δψ + V′(n)·ψ with the 6-neighbour lattice Laplacian, RK4 at
  Δt = 0.05 (0.0125 for the lift's cost, which is stiff near n = 0; at 0.05 the radii were the same but energy drifted
  by 5 × 10⁻³). The ring starts from 4.4.29.36's fluid start with core thickness 1/√(2g); the dip from two grey solitons
  of opposite sign half a row apart, so the row is periodic.
- The identification of κ with a price (C70) and of the motion with C61's path weight is a reading, not a theorem.
- "Gone" is the first time no face shows the ring; the dip's position is a parabola fit to its lowest cell.
- Everything about rings, dips and costs is checked numerically; only section 1 and the rate theorem are proved.

## Known vs new

| Piece | Status |
|---|---|
| A dial field that only rescales is a pure gauge: a connection d ln k is flat, nothing held round loops | known: pure gauge, Weyl's scale field with zero curvature; the repo's 4.2.2 S7 and C13 |
| The only way to compare values on different dials that keeps the lift is to keep slopes | follows from C02 and C03; the Lean statement is ours |
| Fixed natural frequencies on a synced net | known: Kuramoto 1975; Strogatz 2000 |
| A rate that moves with the pull is second-order motion (axiom 5) | known as mechanics; the reading of axiom 5's rate as a local dial is ours (a reframing) |
| Size and phase with first-order motion give the Gross–Pitaevskii equation; vortex rings travel and keep their size | known: Gross 1961; Pitaevskii 1961; Jones and Roberts 1982 |
| Grey and dark solitons of the defocusing equation | known: Zakharov and Shabat 1973 |
| Small waves on a flowing fluid see an acoustic metric | known: Unruh 1981; Visser 1998 (not tested here) |
| A logarithmic cost (ln n)² forbids nodes; a core can't empty | known as a property of logarithmic nonlinearities (Białynicki-Birula and Mycielski 1976 study a related one); its tie to the wall is ours |
| Reading: local k is units (no curve); moving with the pull it is axiom 5; as a price it gives the fluid net, whose cost per cell decides whether rings last, and the lift's own cost forbids empty cores | ours (claim C107, a bound; the price route agrees with C101) |
