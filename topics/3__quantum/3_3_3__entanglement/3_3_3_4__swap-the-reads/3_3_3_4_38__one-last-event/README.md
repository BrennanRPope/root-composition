**Tree [3.3.3.4.38-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md) · also at [4.1.7.4](../../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_4__turns-make-the-tick/README.md)

# Every path has one last event

**What this is.** On [3.3.3.4.37](../3_3_3_4_37__counted-once/README.md) a clock's tick comes out on every page of what it shares, if its reading counts every event behind it once. That was assumed. This page asks why anything would count so. Parent: [3.3.3.4](../README.md).

**The answer: arrows do, and nobody has to say so.** An arrow goes through a log from event to event, in every way it can. Each of its paths has exactly one last event. Sort the paths by it, and each event is counted once. Proved in Lean for any finite log. **For a clock's time it isn't so:** on an even log, the events a straight clock has heard of are its ticks *squared*. Why clocks that pull each other would tick on every page stays open.

## The picture

![Left: three paths from a start to a reading, each through a few events, its last event ringed. Right: a straight clock with six ticks inside a diamond of thirty-six events](figures/le1_one_last_event.png)

*Left:* three of the many paths an arrow can take. However long a path is, one event on it is the last.

*Right:* a clock has ticked six times, and has heard of 36 events since its start.

## The steps

**1. The piece.** Each event has a weight, and so does the news from one event to another. A path's arrow is these weights, multiplied. The arrows of all paths are added. That is quantum theory's own rule. Then (`every_path_has_one_last_event`):

> **total arrow = the arrow that came straight + for each event, once, the news of what it sends on.**

What an event *sends on* is its weight times all the arrows that came in there. The log only has to be in an order in which nothing has news of itself or of what is written later.

*Shape:* a river at its mouth, sorted by the last bridge the water went under.

**2. Where news arrives whole.** Let the news of every event behind a reading arrive in full, and none of the others. Then the total is one of 3.3.3.4.37's totals, with what an event sends on as its action (`arrows_added_equal_straight_add_action_behind`). So the theorem of that page holds for arrows **in any log and on every page** (`arrow_at_next_reading_on_every_page`):

**next = left + right − before + own − extra.**

*Own* is what the new event sends on, unless the far reading has it already. *Extra* is what those events send on that stand behind both neighbors, and neither behind the reading before nor behind the far one. To carry this, the definitions of 3.3.3.4.35 and that theorem now take amounts in any commutative ring, and not only whole numbers.

**3. On a line, own is the wave's corner term.** Take the four corners of a little square of light. What is left over round it is what the event inside sends on: its weight times the arrow at the near corner (`arrow_goes_round_little_square_of_events`). With no event inside, nothing is left over. It holds for any log on a line, even or not.

[4.1.7.4](../../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_4__turns-make-the-tick/README.md) found that corner term for zigzags at light speed, where it is the mass at work. On an even log, with one event in every little square, the two are one (`zigzags_add_up_as_paths_through_little_squares`): the zigzags to a corner, with a weight for each turn back, add up as the paths through the events. **So the wave with mass is a total over the events behind, each once.** That zigzags go round a little square is still 4.1.7.4's own count, and it is used here.

**4. Relativity: the ticks, squared.** Give each event one. On an even log, a straight clock of whole ticks has then heard of as many events as its ticks, squared (`straight_clock_has_heard_of_its_ticks_squared`). Every observer whose light readings are whole steps finds the same number. The count itself comes from the line of 3.3.3.4.37, and not from the last event.

The last event ties it to the arrow. Let events be so light that two of them together weigh nothing. Then a path through two events adds nothing, and the total arrow is **one, and the weight for each event heard of.**

*So one log has two counts.* The events a clock has heard of go as its ticks squared. The arrow over a long wait turns by the same amount for every tick (check N1, not proved). The events don't measure a clock's time. Through the arrow, they make it tick.

## Both sides

| | What the piece gives | Proved |
|---|---|---|
| **Arrows (quantum)** | round a little square of light, what is left over is what the event inside sends on | `arrow_goes_round_little_square_of_events` |
| **Clocks (relativity)** | a straight clock has heard of its ticks squared, and with light events the arrow at its end is one and the weight for each | `straight_clock_has_heard_of_its_ticks_squared` |

*Thin on the clocks' side:* the count comes from the page before. The piece only says that the arrow holds it.

## A clock that doesn't count so

Computing has two famous ways to keep time in a log. One counts events. The other takes the latest number it has heard and adds one (Lamport 1978). Call it the *latest-number clock*. Everyone agrees on it in whatever order the log was written. On an even line it even keeps a clock's tick, on its own page. **On the pages of a far clock it fails** (check W4). So a hidden order doesn't force the count.

What tells them apart: with a count, a new event adds its own. With the latest-number clock, what it adds depends on events that it can't have heard of. Of all amounts one could give to the states of a small log, only totals pass that test (check W5). *It isn't the reason looked for:* it says "total" again, one write at a time.

## Why a line

On a line news arrives whole. Let a line of clocks tick with a straight pull of strength one, and push one of them: every place that the news reaches gets exactly one. In a plane and in space the news thins out and leaves echoes (check W6). Step 1 still holds there, and each event counts by *how strongly its news arrives*, and no longer once.

## What stays assumed

| On 3.3.3.4.37 | Here, for arrows |
|---|---|
| A reading is the total of the actions behind it, each event once | **Comes out** |
| Arrows of different ways add | Still assumed: quantum theory's rule |
| | A path's arrow is its events' weights, multiplied: quantum theory's rule |
| | News arrives whole from every event behind: true of legs at light speed on a line |
| | How much an event weighs: put in, and it goes with the mass |

**For arrows that is less.** Nothing is used that a sum over paths doesn't have. **For clocks nothing is gained yet.** Core result 2.11 speaks of clock readings that pull each other, and this page doesn't give their tick.

## What was tried besides

- **Clocks kicked at random by every event they hear of.** What two of them share is then the kicks behind both, each once. But that a clock adds up its kicks was put in: a circle.
- **Averages of clock readings** step from page to page when the pull is straight. That is ensemble additivity again: a circle.

## What it could become

- **From arrows back to clocks that pull each other.** The middle of a crowd of arrows could be the bridge. Worked out on paper for straight pulls only, so it can't be the reason for one.
- **A clock's rate from the events it hears of.** In logs scattered at random, the average arrow goes by the weight times the number of events (known; check N3). So where events are denser, such a clock should tick faster. Not followed here.
- **More directions,** with the strength of the news in place of *whole*.

## Assumptions

- A finite log, written in an order in which no event has news of itself or of a later one. Arrows are values in any commutative ring.
- The arrows of different paths add, and a path's arrow is a product of weights: one for each event, one for the news between two events, and one for the arrow from the start.
- *Steps 2 to 4:* news from an event behind arrives whole, and none from the others. *Step 2:* also the four conditions of 3.3.3.4.37 on the new event and its two parents.
- *Steps 3 and 4:* the events lie on a line. An event sits in a little square of light and is behind a corner if the whole square is. The arrow from the start is one everywhere. For the zigzags and for the ticks: one event in every little square.
- *Step 4:* the clock's ticks and its two light readings are whole numbers of steps.
- Not used: a pull, a hidden order, core result 2.11, ensemble additivity. No axiom is added or changed.

By numbers only: checks W4 to W6 and N1 to N3.

## Known vs new

| Piece | Status |
|---|---|
| A sum over paths, taken apart at its last step | known: a standard step in quantum theory; for events in a log, [Johnston 2008](https://arxiv.org/abs/0806.3083), read in extracts |
| Zigzags at light speed, and the weight of a turn as the mass | known: Feynman's checkerboard |
| The number of events as a power of the time, and the longest run of events as the time | known: causal sets |
| The latest number heard, plus one; counters that merge without counting twice | known: Lamport 1978, and distributed computing |
| News that arrives whole on a line and not in a plane or in space | known: how waves spread |
| That the wave's corner term and the new event's own part on 3.3.3.4.37 are one fact, on every page and for any log | ours as statements and Lean proofs, short. Three short searches found none. Not new physics |

Names and years without a link are from general knowledge.

## Set down before trying

**Yes:** a reason that never says "total", "each once" or "it adds up", from something that the theory or quantum theory has already, on both sides, and that says why it stops at a line or carries further. **No:** a clock in the same log that breaks nothing and doesn't count so. **Miss:** the total put in under another name, or a reason for something that isn't a clock, with nothing to tie the two.

*How it came out:* a yes for arrows. A no for a clock's time: the latest-number clock. The two are tied by the ticks squared.

## Files

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_38__OneLastEvent.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_38__OneLastEvent.lean), worked values in [`CausalCompositionTest`](../../../../../lean-causal-composition/CausalCompositionTest/Lean_3_3_3_4_38__OneLastEvent.lean). Trials: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), about a second. Picture: [`figures.py`](figures.py) → [`figures/`](figures/) le1.
