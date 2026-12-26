# Looking for the log's writer by its signatures

**Tree [4.4.26-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study · also at 3.3 (quantum odds) · follows [4.4.19](../4_4_19__append-only-log/), [4.4.20](../4_4_20__grown-helix/) and [4.4.21](../4_4_21__written-edge/)

> **Names:** "log" is the append-only record of [4.4.19](../4_4_19__append-only-log/), not a logarithm (a logarithm is
> written ln). "Writer" is this page's word for whatever writes the log's next entries; it is a role, not a claim that
> anyone or anything is there. A "signature" or "trace" is something a writer would leave in the record. "Birth order"
> is causal-set theory's word for the order in which events are added. See
> [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![The scorecard: eight traces a writer would leave, and which ones show](figures/ws1_scorecard.png)

**Status: open.** Dec 1, 2026. Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **8 of 8 pass** (exact fractions and integers mod a prime, three labelled
floating-point runs; about five seconds). Numbers in [`results.json`](results.json). Pictures:
[`figures.py`](figures.py) → [`figures/`](figures/) ws1 to ws5. Hashes: [`SHA256SUMS`](SHA256SUMS). Proved in Lean
(core Lean, no mathlib) in
[`Lean_4_4_26__WriterSignatures.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_26__WriterSignatures.lean)
(7 theorems): birth order can't change what the scalar law writes, the matrix law's order can, the wall is the operation's
only eraser, and a local writer stays within Bell's bound. Claims C55 and C56 in
[CLAIMS.md](../../../../docs/CLAIMS.md).

## The result first

**A writer of the operation's log would show itself by its rules and hide its hand.** Of eight traces a writer could leave, the
two that describe the record show up from the axioms alone: a top write speed (a light cone, the same in every frame) and a
record that is never erased. Two more show up only with an input the operation doesn't supply: a direction of writing (needs a
write rule that looks back unevenly) and a cell count equal to spacetime volume (needs randomly placed cells). The four
that would describe the writer itself are hidden from inside the record:

1. **Its order (S5).** The scalar law commutes, so whatever order the events are written in, the record is the same:
   1 field from 40 birth orders on 150 events. The matrix law doesn't commute and shows its order: 40 fields from 40.
2. **Its tick (S8).** In 1+1 no wave sees it at all. On a 2+1 grid it would show as short waves slowing along the axes,
   by (1/48)(cell/wavelength)²; at the Planck length that is about 10⁻³⁶ for the highest-energy photon we've timed
   across the universe, far below anything measurable.
3. **Its cost (S6).** Composing with any element keeps every record, except with the wall −1/k, where all records merge.
   So Landauer's heat can only be paid at the wall.
4. **Its dice (S7).** A deterministic writer that writes only inside its light cone can't give quantum odds (Bell). One
   that writes a single bit outside its cone can, exactly (Toner and Bacon). But that bit can't be used to signal, and
   writing the other side first gives the same odds, so its order still can't be seen.

**So the spinning twist bubble isn't the writer, and nothing inside the record can be:** what the operation hides is precisely
the writer's sequence. The one place a writer leaves a mark of its own is the wall, where it pays heat. Every piece of
this is known physics in other words (causal sets' discrete general covariance, Landauer, Bell, Toner–Bacon, lattice
dispersion); what is ours is that one property of the operation, that its writes commute and undo, does the hiding for order and
cost at once, and the wall is where both fail.

**Does it open a lead? Yes, a sharp one.** The same thing that hides the writer's order (writes that commute, made from
what lies below) makes a writer local, and a local writer can't make quantum odds. So if the log reproduces quantum
physics, its writes must fail to commute somewhere, or reach outside the cone, and either way the question is whether
that failure can stay hidden. That is open (see [What's open](#whats-open)).

## How it came up

The question started from the Bartnik–McKinnon soliton of the November 27 round, the spinning twist bubble: is it
reality's writer? The answer was that it is an object in the log, written like everything else. The follow-up: look for a
writer by its signatures.

That turns a question nobody can answer directly (is there a writer?) into ones the operation can test: if something writes the
log one entry at a time, what would it leave behind that a reader inside the log could find? A good detective list asks
what the writer can't help leaving: how fast it writes, in what order, on what grid, at what cost, and whether its
randomness is real.

## Step 1: the list

Eight traces, each something a writer would leave and something we could, in principle, see:

| Trace | A writer would leave | We would see |
|---|---|---|
| S1 | a top write speed | a light cone, maybe tied to a frame |
| S2 | a fixed write order | an arrow of time |
| S3 | a count of written cells | number of cells = spacetime volume, maybe a grid |
| S4 | a record that is only added to | nothing ever erased (Liouville, unitarity) |
| S5 | the order of the writes themselves | a record that depends on the order |
| S6 | a cost per write | heat, at least kT ln 2 per erased bit (Landauer) |
| S7 | dice that are deterministic underneath | randomness from a hidden rule, Bell's odds |
| S8 | a tick | a speed that depends on wavelength and direction |

The first four are about the record; the last four would be about the writer. That split turned out to be the result.

## Step 2: the traces that show

**S1, the top write speed.** The operation's self-writing log of [4.4.20](../4_4_20__grown-helix/) writes each new entry from
its neighbours and the undo of the entry before. Change one cell and the change reaches exactly t cells each way after t
writes, never further (checked for t up to 31; proved in Lean as C28). On the speed rung, c ∘ v = c for every v, so the
top speed is the same in every frame (4.4.20, H9). The operation fixes that a top speed exists; it doesn't fix its value.
The reading that the speed of light is how long it takes to write the log holds in this sense.

**S4, a record never erased.** On a ring of three cells mod 7, exhaustively, every state that never meets the wall goes
to a different next state (46,656 of 46,656), and the same rule run backward returns the row before. Records merge only
where a write composes with the wall. That is the operation's version of Liouville's theorem and of unitarity (C27).

![Composing with w keeps every record except at the wall](figures/ws5_heat_only_at_the_wall.png)

## Step 3: the traces that need an input

**S2, the write order as an arrow.** The operation alone gives no arrow (C27). A rule that looks back unevenly does: a record
of "next = last ∘ the one three back" read backward obeys its rule under none of four sign patterns, while "next = last
∘ the one before" read backward obeys its own rule again (C29). Which rule nature uses is not something the operation chooses.

**S3, the cell count.** Counting cells in boosted boxes of fixed spacetime area: random cells give the area within 1.5%
at rapidity 0, 2 and 3, with about 10% scatter (the √N of a Poisson count); a regular grid scatters 0%, 35% and 105%,
so it shows its frame. Count = volume is causal-set theory's founding bet, and it works only for random cells. This
repeats in miniature what the length-unit page ([4.4.25](../4_4_25__cell-unit/), claims C52 and C53) found
in full.

## Step 4: the traces that are hidden

**S5, the writer's order. This is the centre of the page.** Sprinkle 150 events in a causal diamond. The value written
at each event is its seed composed, by the operation, with the values of the events just below it, in the order they were
written. Pick 40 random birth orders (each one a way a writer could have added the events without breaking causality).
The scalar law writes the same field all 40 times, exactly. The 2×2 matrix law writes 40 different fields.

![Two birth orders of the same events; the scalar law can't tell them apart](figures/ws2_order_is_hidden.png)

The reason is one line: the scalar law commutes and associates, so a reshuffle of what's below changes nothing (proved
in Lean, `writeAt_perm`). Rideout and Sorkin built this in by hand for their growth models and called it discrete general
covariance: the birth order is gauge, and only the causal order is physical. Here it comes from the axioms. A matrix write
breaks it (`TwoByTwoMatrix.circ_not_comm`), so a writer whose writes don't commute would leave its sequence in the record.

**S8, the tick.** In 1+1, at one cell per tick, every wavelength moves at exactly the write speed (error 10⁻¹⁵), so no
wave sees the tick. On a 2+1 square grid at the largest stable step, waves move exactly at light speed along the
diagonal and slow along the axes by (1/48)(q·cell)². That is the grid showing its axes. For a Planck-length cell and the
31 GeV photon from GRB 090510, it is a delay of about 10⁻²⁰ seconds after 7 billion years of travel, against a
measurement good to about a second. Not seen, and not yet testable. (A random grid would avoid the axes; it brings its
own non-locality, which causal-set work studies.)

![A Planck-scale tick would show as direction-dependent slowing, far below what we can measure](figures/ws4_tick_dispersion.png)

**S6, a cost per write.** Landauer: erasing a bit costs at least kT ln 2 of heat; a write that loses nothing need cost
nothing (Bennett). Mod 101, for every dial and every element w, composing with w is one-to-one except at the wall, where
101 inputs land on one (6.66 bits erased). Proved for every commutative ring and field in Lean (`wall_erases`,
`off_wall_reads_back`, `erasure_only_at_wall`). So a writer using the operation pays heat at the wall and nowhere else.

A note of caution, kept because it bounds the operation: earlier rounds read the wall as a horizon (the sonic horizon at −1/k).
If that reading holds, this says horizons are where records are lost. Today's black-hole physics leans the other way
(information comes back out in Hawking radiation, the Page curve). So either the operation's wall is not a physical horizon,
or the reading needs care. We don't know which.

**S7, deterministic dice.** The hunch is that randomness looks random but has determinism underneath. A writer
that is deterministic and writes only inside its light cone (each outcome fixed by its setting and its past) is a local
hidden-variable model: all 16 ways of fixing four ±1 outcomes give CHSH = ±2 (proved, `chsh_local`), so no mixture beats
2. Quantum odds reach 2√2. So a deterministic writer has three ways out: correlate the settings with the hidden rule
(superdeterminism, 't Hooft's cellular-automaton view), let writes fail to commute in a way that isn't a local fold, or
write outside its cone.

The third is easy to test. Toner and Bacon (2003) showed that one bit sent from one side to the other reproduces the
singlet exactly. Our run, 400,000 rounds: correlation −cos θ within 0.003 at seven angles, |CHSH| = 2.831. Then the two
facts that matter for a writer: the far side's odds are 0.499, 0.499, 0.498 whatever the near side chose (no signal), and
writing the far side first instead gives the same joint odds to within 0.002. So even a writer that reaches outside its
cone can't be caught by its order.

![A deterministic writer matches quantum odds only with one write outside the cone, and that write can't be seen](figures/ws3_deterministic_dice.png)

## What this means

The idea in one sentence: **the record shows the writer's rules (a speed limit, nothing erased) and hides its hand (its
order, tick, cost and dice)**. That is why we see relativity and no absolute "now", even if reality is written in some
order: the order is gauge wherever the writes commute.

This explains something the operation wasn't built for, in a modest way: the operation was built to keep information (every step
undoes) and to compose without caring about order. Those two properties were not chosen to hide a writer, and they turn
out to be exactly what hides one's order and cost. Where the operation fails them, at the wall and in the matrix law, a writer
would show.

It also fits the time study's earlier rounds: the arrow needs one extra input (C27); the dial written by the log runs one
way (C30); the dial that pushes back gives none (C35). The writer can't be found by its arrow either, unless its rule is
uneven.

What it does not do: it doesn't show there is a writer, or that there isn't. A writer that can't be seen from inside is
not ruled out; it is just not testable from inside. That is an honest edge of the idea, and it matches the project's own
caution that the append-only universe is a hypothesis (C25).

## Journey: what we tried and missed

- **First try at S4 failed.** The first exhaustive check (mod 5) counted 8,000 states going to only 4,301. The write was
  erasing. The cause was the wall again: a pair of neighbours can compose to the wall and swallow whatever was undone
  under them. Moving those states out (and mod 7, so there were enough states left) gave a clean one-to-one count. The
  miss is the result in small: the only eraser is the wall.
- **The diagonal surprise in S8.** The plan was "the grid slows waves everywhere, a bit less on the diagonal". At the
  largest stable step the diagonal is exact, slowing zero. The grid still shows itself, through the axes.
- **The bubble.** The question started with the Bartnik–McKinnon soliton. It is a solution written in the log, so it
  can't be the log's writer, and nothing on this page made it one.

## What's open

1. **Can a hidden writer make quantum odds?** A scalar writer composes what lies below, so it is local and stays within
   Bell's bound. Quantum odds need writes that fail to commute or reach outside the cone. Is there a write rule, from the
   law at the matrix level (where the repo's quantum results live: one mixing turn for the Born square, [3.3.1](../../../3__quantum/3_3_1__born-from-operation/)),
   whose order is still gauge for everything a reader can measure? That would be a writer that is hidden and quantum at
   once. Narrowed on [4.4.26.1](4_4_26_1__hidden-order-bell/): not as a hidden writer of the scalar law (a finite-speed
   bit shows its speed); what's left is the operation's matrix form commuting across sites and not within one.
2. **The wall as a horizon.** If the wall is a horizon, S6 puts the writer's heat at horizons, while the Page curve says
   records come back out. Which reading of the wall survives?
3. **A random grid's tick.** S8 is for a regular grid. Causal sets avoid a frame but bring non-locality; how the operation's
   self-writing log behaves on random cells is 4.4.25's open item too.
4. **Superdeterminism as a dial.** The third way out of Bell (settings correlated with the hidden rule). Tested on
   [4.4.26.1](4_4_26_1__hidden-order-bell/): it costs 0.046 bits, and the operation's log from a typical start gives 0.

## Assumptions

- **The operation and its log.** An element a on dial k is the map y = (1 + k·a)x + a. The writer writes by the self-writing
  log of 4.4.20 (S1, S4) or by composing the values just below an event (S5). Calling whatever does this a "writer" is a
  reading, not a result.
- **Exact and floating point.** S1, S2, S4, S5, S6 are exact (integers mod a prime, fractions). S3 (counts), S7 (Monte
  Carlo, 400,000 rounds, fixed seed) and S8 (a dispersion formula and rough astrophysical numbers) are floating point.
- **Small models.** S4 is exhaustive on a 3-cell ring mod 7; at small primes the wall is hit often, so the share of
  merging states there says nothing about large systems. S5 uses one sprinkle of 150 events and links (events just
  below), and a 2×2 matrix law on dial 3.
- **S7.** The local model is Bell's: outcomes fixed by setting and past. The nonlocal writer is Toner and Bacon's
  protocol, with one bit per round outside the cone. Superdeterminism is not tested.
- **S8.** Leapfrog on a square grid, step 1/√2, cell at the Planck length; the timing reach (1 s over about 7 Gyr) is
  order-of-magnitude. The quadratic bound actually published from that burst is weaker than linear-order bounds and
  stronger than this grid needs.
- **What is proved.** The Lean file proves S5's commuting and non-commuting cases, S4 and S6's wall theorems, and the
  local CHSH values, over any commutative semiring, ring or field as stated. Everything else is checked.

## Known vs new

| Claim | Status | Where |
|---|---|---|
| Birth order is gauge in causal-set growth; only the causal order is physical (discrete general covariance) | known (Rideout and Sorkin 1999) | S5 |
| Number of elements = spacetime volume; works for random (Poisson) sprinklings, not regular grids, if Lorentz invariance is kept | known (Bombelli, Lee, Meyer and Sorkin 1987; Bombelli, Henson and Sorkin 2009) | S3 |
| Erasing a bit costs at least kT ln 2; reversible computing can be free in principle | known (Landauer 1961; Bennett 1973, 1982) | S6 |
| Local deterministic models obey CHSH ≤ 2 | known (Bell 1964; Clauser, Horne, Shimony and Holt 1969) | S7 |
| One bit of communication simulates the singlet exactly | known (Toner and Bacon 2003) | S7 |
| A lattice wave equation slows short waves by direction (numerical dispersion); at Courant 1 in 1+1 there is none | known (numerical analysis; Taflove and Hagness for the FDTD case) | S8 |
| Lorentz violation from Planck-scale discreteness is bounded by photon timing from GRB 090510 | known (Abdo et al. 2009) | S8 |
| The writer's order hidden by the operation's own commutativity, its cost hidden by the operation's undo, both failing exactly at the wall and in the matrix law; the scorecard as one reading ("rules show, hand hides"); the lead that a hidden writer must stop commuting to be quantum | new here, as a framing of the known pieces | C55, C56 |

## Sources

- D. P. Rideout and R. D. Sorkin, "A classical sequential growth dynamics for causal sets", Phys. Rev. D 61, 024002
  (1999), gr-qc/9904062.
- L. Bombelli, J. Lee, D. Meyer and R. D. Sorkin, "Space-time as a causal set", Phys. Rev. Lett. 59, 521 (1987).
  L. Bombelli, J. Henson and R. D. Sorkin, "Discreteness without symmetry breaking: a theorem", Mod. Phys. Lett. A 24,
  2579 (2009), gr-qc/0605006.
- R. Landauer, "Irreversibility and heat generation in the computing process", IBM J. Res. Dev. 5, 183 (1961).
  C. H. Bennett, "Logical reversibility of computation", IBM J. Res. Dev. 17, 525 (1973).
- J. S. Bell, "On the Einstein Podolsky Rosen paradox", Physics 1, 195 (1964). J. F. Clauser, M. A. Horne, A. Shimony
  and R. A. Holt, Phys. Rev. Lett. 23, 880 (1969).
- B. F. Toner and D. Bacon, "Communication cost of simulating Bell correlations", Phys. Rev. Lett. 91, 187904 (2003),
  quant-ph/0304076.
- G. 't Hooft, *The Cellular Automaton Interpretation of Quantum Mechanics* (Springer, 2016).
- A. A. Abdo et al. (Fermi LAT and GBM), "A limit on the variation of the speed of light arising from quantum gravity
  effects", Nature 462, 331 (2009).
- A. Taflove and S. C. Hagness, *Computational Electrodynamics: The Finite-Difference Time-Domain Method* (Artech House,
  3rd ed. 2005), ch. 4 (numerical dispersion).
- In this repo: [4.4.19](../4_4_19__append-only-log/), [4.4.20](../4_4_20__grown-helix/),
  [4.4.21](../4_4_21__written-edge/), [4.4.22](../4_4_22__written-dial/), [4.4.23](../4_4_23__two-way-dial/),
  [3.3.1](../../../3__quantum/3_3_1__born-from-operation/).

## Files

| File | What it is |
|---|---|
| [`checks.py`](checks.py) | the 8 checks, S1 to S8 |
| [`checks_output.txt`](checks_output.txt) | their saved output |
| [`results.json`](results.json) | the same, as data |
| [`figures.py`](figures.py) | draws the pictures |
| [`figures/`](figures/) | ws1 scorecard, ws2 order is hidden, ws3 deterministic dice, ws4 tick dispersion, ws5 heat only at the wall |
| [`SHA256SUMS`](SHA256SUMS) | hashes of the files above |
