# Where does the log write its next event? Where an account fills up (Dec 25, 2026)

**Tree [4.4.37-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.36](../4_4_36__content-in-the-tick/README.md) (one slot in the tick)

> **Names:** An "account" is two whole numbers an event keeps: its "room", and its "gain", what the room grows by each row. A "place" is bookkeeping for reading the result; no rule about growth looks at it. "Strand", "start",
> "patch", "bend", "pull" and "turn" are as on [4.4.35](../4_4_35__content-sets-growth/README.md). See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Rows of dots shaded by how full they are. Blue lines zigzag upward from dot to dot; three times a deep blue dot is followed by a pair of pale ones ringed in orange](figures/we1_accounts.png)

**What this is.** On 4.4.35 new events were spread over each place by hand, from outside. This page lets the history decide for itself, from nothing but what arrives at each event. Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt),
**8 of 8 pass** in about half a minute (Python and numpy); two record misses. Pictures: [`figures.py`](figures.py). No Lean yet.

**What it isn't.** One direction of space, a consistency test, and a rule put in by hand. It makes 4.4.35's rule local; it doesn't derive it.

## The answer first

**Every event keeps an account, and splits when it has room for two.**

1. Two strands meet: there is an event. That needs no rule.
2. The event takes over an account from one of its two parents, from the left and from the right by turns, and adds the gain to the room.
3. When there is room for two events, it becomes two neighbours and shares the account between them.

Nothing else is needed for space to grow evenly and stay flat. Let content turns take a little off the gain where they happen, and it bends:

| History | Measured over expected, nothing fitted |
|---|---|
| Nothing there | bend 0.00 on average, scatter 0.02 |
| Content everywhere | 1.03 ± 0.01 |
| On a clump | 0.95 ± 0.03 and 1.06 ± 0.02, from two different starts |
| Beside the clump | flat, −0.01 and 0.00 |

| Step | Relativity: every observer reads the same | Quantum: waves, and a pair read in either order |
|---|---|---|
| Accounts that split | **In part.** The bend is read from order and counts, the same for all. But the account stays at a place, so each place has its own rest frame ([axiom 2c](../../../../docs/AXIOMS.md) allows that), and the rows are shared | **Open.** Two strands in and out as before, so it is still a circuit that undoes; the accounts are definite numbers, never averages |

**Is it a lead worth following? Yes.** The growth of space no longer needs anyone to look at the whole.

## The journey

### 1. Passing leftovers along the strands: a miss

The first idea was to let each strand carry its leftover, and each event add up what arrives and pass on half to each side. Within a few hundred rows neighbours had averaged each other out. Then everybody was full at the same moment, and space grew in jumps.
*Shape:* people who keep splitting the bill evenly all run out of money on the same day. Differences are what keep the growth smooth, so an account must not be mixed.

### 2. Keep the account whole

So hand the whole account to one later neighbour. To which? If always along the right-hand strand, the account leaves at light speed, and takes with it the memory of what content did here: a clump's pull is smeared (W8, 0.77 of what it should be). By turns, right then left, it
zigzags and stays. **That is just how content at rest moves.** A place that lasts is an account at rest.

### 3. Splitting shares everything

When an event splits, room and gain are shared, and nothing is made or lost, in whole numbers (W1). So the gain a place earns stays the same however often its events split, and steady gain is flat space. This is where 4.4.35's "for good" comes from here: a gain that is lowered once stays lowered, because it is handed on.

### 4. Not everybody at once

![Left, a straight blue line and an orange one that swings around it. Right, dots along a straight line, green at its upper end](figures/we2_even_and_bent.png)

A second miss (W7). Start the accounts as often nearly full as nearly empty, and the count swings in waves, once for every doubling. Empty space then looks bent. The cure is known from dividing cells: after a split there are two small ones, so in steady growth small ones are always
more common, in the proportion 1/room². Start from that, and the count follows the room to a fraction of an event, though no event knows the count (W2). *Whether a history finds that proportion by itself* is open.

### 5. It looks only at what arrives

Change the accounts far to the right, and nothing changes left of the light ray from there (W3). There is no list of places, no count, no outside hand.

## What it could become

1. **One account, not two rules.** The room is a count, and [4.4.36](../4_4_36__content-in-the-tick/README.md)'s size is its number of doublings. Show that an account at rest obeys the size tick, and the two pages are one.
2. **Ties without a grain.** On [4.4.34](../4_4_34__joined-wedges/README.md) cuts ran down the wedge edges, where strands started in step. Here no place is special. Do ties follow the gap all the way now? That is the next run.
3. **Let the gain be the place's own motion.** Neighbouring places move apart by as much as the gain between them, so the gain is not a new thing but how places move, which axiom 2c already gives each of them.
4. **A turn that pays.** Here a turn lowers the gain of all accounts at its place in step with their room, which is the one thing still shared out over a place. A mark that pays only from the account it sits on would empty it; what it needs is a way to draw on its neighbours.

## Assumptions

- One direction of space. Put in by hand: the account and its gain, handing it on by turns, the split at room for two, the first row, and how full the first accounts are.
- The pull is shared over a place of 40 first events; only the growth rule is local event by event.
- Rows are shared by all. The bend doesn't depend on them, but which event splits when does.
- W1 and W3 are exact. The bends are counts from histories of about ten million events; the bars were set by eye before the final run, and the bar in W2 (half an event) after a first one.

## Known vs new

| Piece | Status |
|---|---|
| In steady growth by splitting, small rooms are more common, as 1/room² | Known (dividing cells; Powell 1956) |
| Everything averaged falls into step | Known |
| **A grown history whose next event is set only by what arrives, flat when empty and bent by content as the 1+1 stand-in says** | Ours, put in by hand; not found in a short search |

## Sources

- E. O. Powell, "Growth rate and generation time of bacteria", J. Gen. Microbiol. 15 (1956) 492 (from general knowledge).
- The 1+1 stand-in for gravity: see [4.4.35](../4_4_35__content-sets-growth/README.md).

## Files

- [`accounts.py`](accounts.py): the history with accounts; the net, the light rays and the bend are read from 4.4.35's `growth.py`.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): W1 to W8.
- [`figures.py`](figures.py) → [`figures/`](figures/): we1 and we2, drawn with [`tools/draw_small.py`](../../../../tools/draw_small.py).
