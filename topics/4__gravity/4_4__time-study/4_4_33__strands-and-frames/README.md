# Can a history of events carry near-light signals and still have no rest frame? (Dec 25, 2026)

**Tree [4.4.33-W](../../../../docs/TREE.md)** · working · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.32](../4_4_32__fair-grid/README.md) (a whole-number grid fair to every observer)

> **Names:** "log" is the append-only record of [4.4.19](../4_4_19__append-only-log/README.md), not a logarithm. A "strand" is a value
> on its way from one event to the next. A "circuit" is a set of events joined by strands, two in and two out at each. "Fair" is as on
> 4.4.32. A "rest frame" is the view of one particular moving observer. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![One history seen by two observers: the dots are equally dense in both, but the strands' average direction, an orange arrow, points up in one and leans over in the other](figures/sf1_number_and_arrow.png)

**What this is.** Two results met at one obstacle. Counting events is fair to every observer on the golden grid, but the log's signals
run well below light speed there. Entanglement gives a good distance only when strands run at light speed. So: is there a set of
events that counts fairly for everyone, has two strands in and two out at each event, sends signals arbitrarily near light speed, and
favours no observer? One direction of space. Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **17 of 17
pass** in about 12 s (plain Python). Pictures: [`figures.py`](figures.py). No Lean yet.

## The answer first

1. **Three of the four can be had together.** A history on the golden grid counts fairly, has two strands in and two out at every
   event, and runs signals as near light speed as you like. It has one rest frame.
2. **The fourth can't be added.** With finitely many strands per event, no history that is alike everywhere looks the same to every
   observer. A count is a number, and a number can be the same for everyone. Strands add up to an arrow, and an arrow can't.
3. **One way past it fits the axioms.** Let the log have a beginning. Then every place gets a rest frame of its own, and none is shared
   by all. On the golden grid this comes out exactly, and the space expands. It still lacks signals that cross from place to
   place at nearly light speed.

| Step | Relativity: every observer reads the same | Quantum: waves, and a pair read in either order |
|---|---|---|
| Nested circuits (step 1) | **Passes for counting, fails for strands**: one rest frame | **Open**: it is an ordinary circuit that undoes exactly, so standard quantum gates could run on it; none were run here |
| Same for everyone, finitely many strands (step 2) | **Can't exist** | – |
| Endlessly many strands (step 3) | **Passes** for the golden family of observers | **Not tested**: endlessly many values cross each unit of space |
| A log with a beginning (step 4) | **Passes** for the golden family of observers who leave from the beginning | **Doesn't pass yet**: two places in different wedges never share anything |

**Is it a lead worth following? Yes, the fourth row.** It asks for less than the obstacle did, and for just what the axioms say.

## The journey

### 1. Near light speed, two in and two out

On the golden grid the steps φ^(−2k) and φ^(2k) make a circuit: two strands in, two out, signals at the speed tanh(2k·ln φ). For k = 1
that is 75% of light speed, for k = 3 it is 99.4%, for k = 9 it is 99.999994%. A faster circuit has longer strands and needs fewer
events: one in 144 for k = 3, one in 14,930,352 for k = 9.

![The golden grid with a dense slow circuit in blue and a sparse, nearly light-speed circuit in red](figures/sf2_nested_circuits.png)

So put nearly every event on the slow circuit, one in 144 on the next, and so on. The slow strands run straight through the events that
belong to a faster circuit. *Shape:* a wide net laid over a fine one. Every event has exactly two strands in and two out (N1, N2), the
speeds climb towards light's (N3), and all levels together put only 2.8 strands across a unit of space (N4). Values carried along the
strands and mixed at each event undo exactly (N5).

So near-light signals cost very little. What this history lacks is a fair share for every observer: left and right balance in one frame
only. The circuits also don't talk to each other yet; a few shared events would join them.

### 2. Why no history like it can be the same for everyone

*Shape:* look along one direction of light. A faster observer sees every strand stretched along it by the same factor.

Line the strands up by that length and take the middle one. If the history looked the same to all observers, the middle length would be
the same for all. But it is also multiplied by e for each unit of rapidity (A1). A length that multiplying doesn't change is 0 or endless.
It isn't 0 along both light directions, since strands lead somewhere. So it would have to be endless: for every observer, half of all strands
longer than any length you name. The same goes for the shortest tenth, or any other share. **So some observers see shorter strands than others,
or else nearly every strand is, for everyone, longer than any length you name.** That is one argument for every number of space directions, and for
grids and random events alike.

There is a second way to see it when strands have a finite average length. Add up the steps an event's strands make. The average is an
arrow pointing into the future, and **the arrow is a rest frame**: in that frame the fewest strands cross a unit of space, and everyone
else counts more (A3). An arrow that every observer sees alike must be zero, and arrows into the future can't add up to zero. Links without a
direction don't escape, since the average *square* of their length along a light ray is stretched just the same.

For random events this is known. Bombelli, Henson and Sorkin proved that no graph with finitely many links per event can be tied to a
random sprinkling without breaking the symmetry. Here the same bound is stated for any history, fixed or random, and read as a number against an
arrow.

What it means for the quantum side: ties of finite strength per unit of space, carried by strands, always come with a rest frame. An
empty state that looks the same to everyone needs endlessly many strands.

**What the argument assumes.** Take one of these away and it doesn't hold:

- every event has at least one strand and finitely many;
- the history is alike everywhere, so that "the share of strands shorter than this" means something for the whole;
- "no rest frame" means that these shares are the same for observers at an endless ladder of speeds, not just for a few;
- strands join events of the set, and observers' readings are related by boosts.

### 3. A way past it: endlessly many strands

Give every event a strand for *every* golden unit φ^(2n). The golden boost turns the set of strands into itself, so none of its endless
family of observers is favoured. In a region of size 10,000 an event has only 19 strands that end inside it. But the strands across one unit of
space number about 10, 70, 1,200 and 8,400 in regions of size 10, 100, 1,000 and 10,000 (E1): they grow with the region and never settle.
This is the known nonlocality of causal sets (Moore 1988) in whole numbers.

### 4. Another way past it: a beginning

The argument needs the history to be alike everywhere. A log that starts somewhere isn't.

![The golden grid after one beginning, divided into wedges, each with its own strand directions and its own arrow pointing away from the beginning](figures/sf3_a_beginning.png)

After a beginning, the golden grid falls into wedges between one unit φ^(2n) and the next. *Equation:* every later event is
i·φ^(2n) + j·φ^(2n+2), with whole i > 0 and j ≥ 0, in exactly one way (G1; known, as the geometry of units). Let each event send its strands
along the two edges of its wedge. Then:

- **Speed favours nobody in the golden family.** The golden boost about the beginning turns wedge n into wedge n + 1, strands and all (G2).
- **Each place has its own rest frame:** the one moving straight away from the beginning, to within half a wedge (G3). Our own universe
  has such frames: at each place, the one in which the oldest light looks alike all round.
- **It expands, without being told how fast.** Each row of a wedge is one event longer than the row before. New strands start on the
  edges, where one comes in and three go out (G4). What is put in is the beginning and the choice of strands along the edges.

This is close to what the axioms already say. [Axiom 2c](../../../../docs/AXIOMS.md) gives every point its own state of motion. No axiom
says that all points share one, or that there is none. So the thing to ask of a history is not "no rest frame" but **"no shared rest
frame"**, and that can be had with finitely many strands.

**A miss, kept.** Signals stay in their wedge for ever, because its strands run along its edges (G5), while light crosses every wedge. Two
places in different wedges share nothing. And the spacetime is flat (it is the expanding view of flat spacetime, known as Milne's), so
there is no curvature in it yet.

### 5. The age of an event

A history with a beginning lets every event have an age without choosing an observer. **The age of an event is how many events lie in its past.** It is a whole number and it is read from order alone, so it means the same on a grid, on a
curved history, and in a log that keeps only its strands. This is the one meaning of "age" to use where pages share the word.

- It grows along every signal, so putting events in order of age never contradicts one (T1). *Shape:* the past of the later event holds the whole past of the earlier one, and the earlier event too.
- The golden family of observers all count the same (T1).
- On the golden grid it is the time on a clock that came straight from the beginning, squared, over √5, to within two events (T2). Page [4.4.34](../4_4_34__joined-wedges/README.md) uses that clock time.

**A bound (T3).** Many events share an age, and an event always shares it with its golden boosts. So age puts most far-apart pairs in order and leaves some level. A rule that needs an order for *every* pair must add something, and
nothing that treats left and right alike, and all observers of the family alike, can add it.

## What it could become

1. **Join the wedges.** Lay the nested circuits of step 1 over the wedges, each balanced about its own place, so that signals cross from
   wedge to wedge. The test: do ties then follow the gap at every distance, as they do on a light-speed row?
2. **Let the content set the expansion.** How many strands start on an edge sets how fast the space grows. If that number depended on
   what is written there, the growth would respond to the content. This is the smallest version of the missing gravity rule, and one
   direction of space is enough to try it.
3. **Mix the levels** of step 1 a little, to see whether a tie can climb from the slow circuit to the fast ones.

## Assumptions

- One direction of space. The argument of step 2 holds in any number; the constructions are for one.
- The nested history was checked with three levels. An endless tower needs the shifts chosen so that no event is on every level; any
  finite tower stops short of light speed.
- No quantum state was run here.
- In step 4 the beginning itself would send out endlessly many strands. The history can start instead from the row of units, one tick after it.
- Everything is exact in whole numbers except speeds, sizes along light rays and the counts in A1 to A3, N4 and E1.

## Known vs new

| Piece | Status |
|---|---|
| No graph with finitely many links per event on random events without breaking boost symmetry | Known (Bombelli, Henson and Sorkin 2009; their proof is that no fair share-out over all speeds exists) |
| Any flow of a finite density picks a frame | Known |
| The nonlocality of links | Known (Moore 1988) |
| The volume of the past as a time that grows along every signal | Known (Geroch 1970); counted by events, standard for causal sets |
| The expanding view of flat spacetime; a local rest frame at every place | Known (Milne 1935; standard cosmology) |
| Units dividing the future into wedges | Known mathematics |
| **The bound for any history, by the middle strand; fair counting is a number, ties are an arrow** | A short extension of the known bound; not found stated this way in a short search |
| **Nested circuits: two in, two out, fair count, signals towards light speed, finitely many strands per unit of space** | Not found in a short search |
| **The golden grid after a beginning, as an expanding log with a local rest frame at every place** | Not found in a short search |

## Sources

- L. Bombelli, J. Henson, R. Sorkin, "Discreteness without symmetry breaking: a theorem", Mod. Phys. Lett. A 24 (2009) 2579, [arXiv:gr-qc/0605006](https://arxiv.org/abs/gr-qc/0605006) (read online).
- C. Moore, "Comment on 'Space-time as a causal set'", Phys. Rev. Lett. 60 (1988) 655.
- R. Geroch, "Domain of dependence", J. Math. Phys. 11 (1970) 437 (from general knowledge).
- E. A. Milne, *Relativity, Gravitation and World-Structure* (1935).

## Files

- [`strands.py`](strands.py): units, circuits, levels and wedges in whole numbers.
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): N1 to N5 (nested circuits), A1 to A3 (the arrow), G1 to G5 (a beginning), E1 (endless strands), T1 to T3 (the age of an event).
- [`figures.py`](figures.py) → [`figures/`](figures/): sf1 to sf3, drawn with [`tools/draw_small.py`](../../../../tools/draw_small.py).
