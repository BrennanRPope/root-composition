# Joining the wedges: do ties follow the gap when signals can cross between places? (Dec 25, 2026)

**Tree [4.4.34-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.33](../4_4_33__strands-and-frames/README.md) (near-light signals and rest frames)

> **Names:** "log" is the append-only record of [4.4.19](../4_4_19__append-only-log/README.md), not a logarithm. A "strand" is a value
> on its way from one event to the next. A "wedge" is the part of the future between two neighbouring golden units. A "tie" between a
> stretch of the present and the rest is the fewest strands that must be cut to part them. The "gap" between two places is how fast
> one moves away from the other, as a rapidity; one wedge is 0.96. The "age" of an event is here the time since the beginning on a clock
> that came straight from there; squared, it is the counted age of [4.4.33](../4_4_33__strands-and-frames/README.md), step 5, times √5. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Two views of the same dots after a beginning. On the left the red signal bends up and never leaves its wedge; on the right it runs beside the orange light ray through wedge after wedge](figures/jf1_joined.png)

**What this is.** Page 4.4.33 ended with a history that has a beginning, a rest frame at each place, none shared by all, and finitely many
strands. Its flaw: a signal could never leave its wedge. Here the wedges are joined, and the join is put to a test that was set before
the run. Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **9 of 9 pass** in about half a minute (plain
Python). One of them records a miss. Pictures: [`figures.py`](figures.py). No Lean.

## The test, set before the run

1. Every event has finitely many strands.
2. Ties follow the gap between places at every distance, wedge edges included.
3. Say what shared rest frame, if any, the joining brings back.

## The answer first

**Two of the three pass, and the second passes in part.**

1. **Finitely many strands: pass.** Two in, two out, and the history still undoes exactly.
2. **Ties follow the gap: in part.** They cross the wedge edges at the value worked out from the rule, with nothing fitted, up to
   a gap of 1.5, about one and a half wedges. Then they stick. Closer marks take them further (see step 3).
3. **Shared rest frame: none comes back.** Each place keeps its own. But some *places* are favoured: the wedge edges, where new
   strands start in step.

What gets lost is easy to name: **the earliest part of the past**. If two places last shared something in the first half of the
history, the tie no longer shows it. With four marks a wedge in place of one, only the first fifth is lost.

| Step | Relativity: every observer reads the same | Quantum: waves, and a pair read in either order |
|---|---|---|
| Joined wedges | **Passes** for the golden family of observers who leave from the beginning. Wedge edges differ from other places, so not every *place* reads the same | **Open.** It is an ordinary circuit that undoes exactly. The pair test to run is written out below |
| Ties across wedges | **Passes** up to a gap of 1.5 with one mark, further with more | **Open**: a tie counted in strands is a ceiling on entanglement, not entanglement itself |

**Is it a lead worth following? Yes.** Signals cross, no frame comes back, and the one shortfall has a dial that shrinks it.

## The journey

### 1. Aim one wedge further

In 4.4.33 every event sent its strands along the two edges of its own wedge. A runner who always aims at the next lamp post never passes
it. So aim one post further: the right strand runs along the next golden unit, *boosted once more*, and the left strand is the mirror
image. *Equation:* between units φ^(2n) and φ^(2n+2), send the right strand by φ^(2n+2+2k) with k = 1.

Three things could have broken, and none does. No event receives two strands from the same side (J1), the golden boost still carries the
history onto itself (J2), and everything undoes exactly (J3).

A signal now crosses each wedge while its age grows by the same factor every time. The factor is a ratio of Fibonacci numbers (J4): 3 to 1
for k = 1, then 8 to 3, then 21 to 8. Light takes φ² = 2.618. So k is the dial from slow to light speed, and k = 1 already gives 88% of
light's rate of crossing places.

### 2. No shared frame comes back

Add up an event's two outgoing strands. The arrow still points straight away from the beginning, to within half a wedge (J5). It would have been easy
to lose this: laying one fast circuit over everything, as in step 1 of 4.4.33, brings one frame back for all.

### 3. Do ties follow the gap?

Take a stretch of the present and find the cheapest cut that parts it from the rest. The cut starts at both ends of the stretch and runs
into the past. If it's cheapest to run inwards until the two sides meet, the tie knows how long the stretch is. That is the known way
to read distance from a network (min-cut; Ryu and Takayanagi's idea in the setting of networks).

![Ties against the gap. Dots for the joined histories follow lines worked out beforehand, then level off; the unjoined history stays flat and low](figures/jf2_ties.png)

- **It works across wedge edges** (J6). At gaps 0.5, 1 and 1.5 the tie is 94% to 101% of the value worked out from the rule alone. The unjoined
  history never gets past 112 strands at any gap; the joined one passes 240.
- **A miss, kept (J7).** Past a gap of about 1.5 the tie levels off. The cheapest cut has found a wedge edge and runs down it, all
  the way to the beginning. New strands start there in step, so few cross the edge: 4 per unit of age for both ends together.
  *Shape:* wood splits along the grain, and the wedge edges are the grain.
- **More marks, less grain (J8).** Put two marks in each wedge, so that new strands start in twice as many places, and the tie follows
  the gap further. With one, two and four marks the part of the past that stays hidden is the first 48%, 31% and 20% of the age (J9).

So the limit isn't in the joining. It is in *where strands start*. A history whose new strands start evenly everywhere would have no
grain to split along. This asks for a rule about where the log writes new events.

## A pair to read in either order

What the two-target check ([3.3.3.4](../../../3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/README.md)) should run on this history:

1. Start one tied pair at one event: two strands leave it, one left, one right.
2. Let the rule carry them to two different wedges, at least two edges apart. At k = 1 that takes the age up by about 9.
3. Read the two ends at events that no signal joins, in both orders, and compare every count.
4. Repeat after a golden boost of the whole history. By J2 the counts must be the same numbers.

The answer to 3 should be "the same" for any circuit in which the two readings touch different strands. What would be new is step 4: the
same answer for an endless family of observers, on a history with finitely many strands.

## Assumptions

- One direction of space, and flat spacetime: this is the expanding view of it, with nothing curved yet.
- Put in by hand: the beginning, the golden grid, the aiming rule, k, and the number of marks.
- A tie is counted in strands, each worth the same. A strand that starts inside the history is a free end, tied to nothing earlier.
- J1 to J3 are exact in whole numbers on the events listed. J4 to J9 use ordinary decimals. The histories run from age 3 to 60, so very
  long gaps are only seen through the rule's own prediction.
- "Follows the gap up to 1.5" is read off these runs, not proved.

## Known vs new

| Piece | Status |
|---|---|
| The fewest strands cut as a ceiling on entanglement, and distance read from it | Known (Swingle 2012; Pastawski and others 2015; Ryu and Takayanagi 2006) |
| The expanding view of flat spacetime | Known (Milne 1935) |
| Ratios of Fibonacci numbers closing in on φ² | Known |
| **A golden log whose signals cross every wedge, with finitely many strands and no shared frame** | Not found in a short search |
| **Ties across wedges, and the loss of the earliest shared past along the grain** | Not found in a short search |

## Sources

- B. Swingle, "Entanglement renormalization and holography", Phys. Rev. D 86 (2012) 065007.
- F. Pastawski, B. Yoshida, D. Harlow, J. Preskill, "Holographic quantum error-correcting codes", JHEP 06 (2015) 149.
- S. Ryu, T. Takayanagi, "Holographic derivation of entanglement entropy", Phys. Rev. Lett. 96 (2006) 181602.
- E. A. Milne, *Relativity, Gravitation and World-Structure* (1935).

These are cited from general knowledge, not reread for this page.

## Files

- [`joined.py`](joined.py): the aiming rule, the history, the cheapest cut, and the predicted tie.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): J1 to J9. `python3 checks.py 150` prints the ties for a longer history and takes a quarter of an hour or more.
- [`figures.py`](figures.py) → [`figures/`](figures/): jf1 and jf2, drawn with [`tools/draw_small.py`](../../../../tools/draw_small.py).
