# Special relativity from which event happened before which (Dec 24, 2026)

**Tree [4.1.6-W](../../../docs/TREE.md)** · working · 4 Gravity and spacetime › 4.1 Special relativity · follows [4.1.5](../4_1_5__speed-ruler/README.md) (the speed ruler) and [4.4.24](../4_4__time-study/4_4_24__down-set-growth/README.md) (down-sets, consistent cuts)

> **Names:** some words on this page (event, concurrent, cut, frame, log, gap, move) also mean something else in standard
> math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which
> meaning is in play.

**What this is.** Special relativity along one line of space, told and proved in the words of distributed systems:
events, messages, happened before, concurrent, consistent cut. Question: how much of relativity is already in the order
"which event could have sent a message to which"? Parent: [4.1](../README.md). Main file:
[`Lean_4_1_6__CausalOrder.lean`](../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_6__CausalOrder.lean). Checks:
[`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), exact fractions. Pictures: [`figures.py`](figures.py).

**Status.** Every statement named below is proved in core Lean, with no `sorry`, no real numbers and no choice, and the same
statements pass [`checks.py`](checks.py) in exact fractions. The page stays W while its names and next steps are open.

## The answer first

**Along one line of space, all of it up to units, once every place and moment is treated alike.** The order and the
speed rule each give the other:

1. **What everyone agrees on.** All observers slower than light put event e before event f exactly when a message from e
   could have reached f. If no message could go either way, some observer sees e first, another sees f first, and one in
   between sees them at the same moment.
2. **The converse.** Start with nothing but that order. Take any change of readings that keeps it, both ways, and that
   treats every place and moment alike. It has to be a change of frame of special relativity: slower than light, with
   speeds composing as (v + w)/(1 + v·w/c²), up to a plain change of units and possibly a left-right mirror.

So the order "who could have told whom" is not a consequence tacked on to relativity. Along one line it carries the
speed limit and the rule for adding speeds, and with it the operation: the frames' one-number names compose by
a ∘ₖ b = a + b + k·a·b.

The physics and the mathematics are known (see [Known vs new](#known-vs-new)). What is done here is the proof in core
Lean on fractions, with no real numbers and no choice, in one language for both fields.

![The V of one event: everything in the orange V is later for every observer; events outside it come first or second depending on the observer](figures/shared_order.png)

*A message can go no faster than c, so the events that e can still reach open up like a V. Inside the V every observer
says "later". Outside it, tilt the now-line and the order turns round.*

## The same thing in two languages

| Distributed systems | Relativity | Here (Lean, `CausalOrder`) |
|---|---|---|
| event | point of spacetime | `Event`: a tick and a place |
| message | signal no faster than light | |
| happened before, causal order | in or on the forward light cone | `HappenedBefore` |
| concurrent | spacelike separated | `Concurrent` |
| two-entry vector clock | light-cone (null) coordinates t + x/c, t − x/c | `happened_before_iff_both_readings_rise` |
| observer's or node's view | inertial frame | `IsFrame` |
| no global clock | relativity of simultaneity | `concurrent_iff_clocks_disagree` |
| consistent cut, snapshot | everything up to one observer's now | `IsConsistentCut`, `now_is_consistent_cut` |
| log of messages sent | causal chains that did happen | `LoggedBefore` |

## The steps

**1. Two stamps decide the order.** Write the two sides of the V as two readings of each event, t + x/c and t − x/c (4.1.5's
`plus` and `minus`). Then e happened before f exactly when both readings rise or stay. *Shape:* f lies in the corner
between the two sides. That is a vector clock with two entries, and it makes happened-before a partial order at once. The
finite c is needed: with instant messages, two events at one tick could each reach the other, and the order has a loop
(`instant_messages_break_the_order`).

**2. A change of frame stretches one side and shrinks the other.** By 4.1.5 it multiplies the readings by two positive
numbers. *Shape:* squares between light lines become rectangles; the V stays a V. Multiplying by a positive number never
changes which of two numbers is larger, so the order is kept both ways (`every_frame_keeps_happened_before`).

**3. Outside the V, some observer disagrees.** A frame's clock is a weighing of the two readings, and any two positive
weights are some frame (`clock_weighs_light_readings`). If one reading falls from e to f, put enough weight on it and the
clock falls too. The weights are written down, not just shown to exist: M² + 1 on the falling reading and the size of its
fall, −P, on the other, which gives P·(M² − M + 1), below 0 whatever M is. So

> every observer's clock agrees that e is not after f **⟺** a message from e could have reached f
> (`every_clock_agrees_iff_happened_before`).

**4. In between, the same moment.** One frame sees e first and another sees f first. Slide from one to the other, a mix of
frames being again a frame, and the difference passes through zero at a mix that is written down
(`concurrent_events_share_a_moment`).

**5. The converse.** Let L be any change of readings that keeps happened-before both ways and turns equal steps into
equal steps wherever they start (`SameEverywhere`).

- *L is straight.* On fractions this needs no further assumption. Equal steps go to equal steps, so half a step goes to
  half, a third to a third, and every fraction follows (`additive_fraction_map_is_scaling`).
- *L keeps the V's two sides.* A straight map that lands a corner exactly on itself can only stretch its two sides. If a
  side leaned inward, a step from outside would land inside. In the matrix ((α, β), (γ, δ)) of the two readings, the two
  steps (δ, −γ) and (−β, α) land on the sides, so they were in the corner to begin with, and that forces β = γ = 0
  (`corner_keeping_map_stretches_the_sides`). The one alternative is a change of shape with a name, the mirror, where the
  sides trade places; it is the same argument with the readings exchanged.
- *So L is a squeeze,* and a squeeze with two positive stretches is a frame slower than light
  (`order_keeping_change_is_frame_change`, `isFrame_iff_slower_than_light`). Its speed is c·(α − δ)/(α + δ). No speed rule
  was put in.

**6. Speeds compose.** Two such changes in a row multiply their stretches, so their speeds go by Einstein's rule, stay
below c, and their names compose by the operation (`order_keeping_changes_compose`, which reuses 4.1.5's `einstein` and
`ruler_is_operation`).

![A grid of light lines, squeezed and kinked](figures/three_changes.png)

*Three pictures of the same four events. The squeeze and the kink both keep who came before whom. Only the squeeze treats
every step alike.*

## What it needs, and its edges

- **"Every place and moment alike" can't be dropped on one line.** Kinking each reading, twice as steep above zero as below,
  keeps the order both ways and is no change of frame (`kinked_change_keeps_happened_before`). Any two rising curves would
  do. With two or more directions of space the assumption isn't needed: that is Zeeman's theorem, not proved here.
- **Does the theory supply it?** [Axiom 2b](../../../docs/AXIOMS.md) says each point reads everything against its own zero and
  that moving the zeros changes nothing that can be compared. Read a step between two events as something that can be
  compared, and `SameEverywhere` is that statement for the zero of the clock and the ruler. That is a reading, not a proof.
  It asks for less than page 4.1.5 does, where the zero also covers a state of motion (axiom 2c, C119). No axiom was added
  or changed.
- **Order can't see the scale.** Counting every tick and every place s times over keeps the order
  (`plain_stretch_keeps_happened_before`). What fixes the scale is 4.1.5's "no time direction"
  (`size_one_of_no_time_direction`). Speeds don't need it.
- **c is put in.** The V's slope is the message speed in the definition. The order fixes everything except that one number
  and the units.
- **No limit on messages gives one shared clock.** If "not earlier" is all that has to be kept, every observer's clock
  agrees up to units (`instant_order_keeps_one_clock`): Galileo's and Newton's shared time.

## Messages sent, and messages that could be sent

Relativity's order counts every signal that could be sent. A log knows only the messages that were.

- The log's order always sits inside the order of signals, as long as no recorded message beat light
  (`logged_before_implies_happened_before`), and it can be strictly smaller (`log_can_miss_an_order`).
- Every observer's "everything up to now" is a consistent cut: no event in it is missing part of its past
  (`now_is_consistent_cut`). Observers cut differently, and every cut is a possible snapshot. A cut that is consistent for
  signals is consistent for every log (`consistent_cut_for_signals_is_for_log`).

![Three nodes, the messages sent, one event's V and one observer's now](figures/log_and_signals.png)

*Blue arrows are messages that were sent. The orange V is what could have been sent from a1.*

## How we got here, misses included

1. **First idea: only the forward direction.** That a boost keeps light cones is a one-line consequence of 4.1.5's stretches.
   True, but it takes the speed rule as given. The question worth asking is the converse.
2. **"Some frame disagrees" started as cases,** one for each side of the V and each direction. Weighing the two readings
   turned them into one lemma about two numbers, with the weights written down.
3. **"At the same moment" also started as cases.** Mixing the two disagreeing frames replaced them: slide from one to the
   other.
4. **Straightness looked like an extra assumption.** Over the real numbers it would need some regularity. On fractions it
   comes free once every place is treated alike, so the finite, fraction-based setting asks for less here.
5. **A tempting overclaim: "order alone gives relativity".** On one line it doesn't. The kinked map is kept as the
   counterexample.

## Other distributed systems: what each would add

Nothing here is built. Best first.

| Idea | What it says | What it would add here |
|---|---|---|
| **Vector clocks** | stamps, one entry per process, that decide happened-before exactly | **Worth following.** Along one line two entries are enough, and they are the light readings. With more directions of space there is one reading for each direction, and the V's no longer meet in a V (Mattern notes that the light cones stop forming a lattice). Which finite set of stamps is enough for finitely many nodes is the way toward the page's result in three directions. |
| **Data types that merge in any order** (CRDTs) | copies agree in the end if concurrent updates commute, or if merging is a "latest of both" | **Worth following.** Elements on one dial commute and group, so logs kept on one dial agree whatever order concurrent entries arrive in, provided each arrives once: a ∘ₖ a = a holds only for 0 and the wall −1/k. Elements on different dials don't commute, so there the order of concurrent entries would show. Page [1.6.1](../../1__dials/1_6_1__order-dial/README.md) has the merge as a semilattice. |
| **Caches and leases** | a cached copy may be stale; a lease keeps it valid for a time without a message | **One idea to keep.** Every reading of a distant place is a cached one, at least distance/c old, and no "this has changed" message can beat that. A lease needs a bound on how far clocks drift apart, and for moving clocks 4.1.5's rate r² = 1 − v²/c² is that bound. A small exact example, not a new result. |
| **Snapshots and rehydration** | replay a log to rebuild any state; a snapshot saves the replay | **Already here.** The log and its snapshots are on [9.2.5.9.1.5](../../9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_5__full-structure/README.md); what this page adds is that each observer's now is a snapshot that can't be caught halfway. |
| **Gossip** | nodes average with random neighbours until they agree, at a speed set by an eigenvalue | **A contrast, not a model.** Averaging forgets the differences it removes. [Axiom 3b](../../../docs/AXIOMS.md)'s pull keeps a quantity and makes waves, so gossip would need a loss the axioms don't have. |
| **Consensus** | nodes agree on one value or one order; with no bound on delays, one stopped node can block it forever | **A warning.** Any single order of all events consistent with causes, such as one frame's clock with a rule for ties, is a choice added on top of what everyone can know. It adds nothing to relativity itself. |
| **Two-phase commit** | all nodes commit or none, with a wait that a failure can make endless | **Nothing here.** It is about failures, which this page doesn't have. |

## Next steps

- Two and three directions of space, where "every place alike" should become a result instead of an assumption. The vector
  clock row above is the way in.
- Whether `SameEverywhere` as a reading of axiom 2b, together with "every observer agrees on who could have told whom", could
  stand in for the reading 4.1.5 rests on. That is a decision for the maintainer.
- Events that are only finitely many. The order part works on any set of events; the converse uses steps at every fraction.

## Assumptions

- **One line of space.** One clock and one ruler, both read in fractions.
- **A top speed c > 0 for messages,** the same both ways and from every event. It is in the definition of happened-before.
- **An event counts as before itself,** so the order is reflexive; Lamport's and Zeeman's are strict. The V's edge counts as
  reachable: a message at exactly c is allowed. Zeeman's order uses the inside only.
- **For the converse only:** the change keeps the order both ways, and equal steps go to equal steps (`SameEverywhere`). Not
  assumed: that it is straight, that it can be undone, or that it reaches every event.
- **Frames** are values of 4.1.5's plane with both light readings positive. `isFrame_iff_slower_than_light` shows this is the
  same as a clock running forward and a speed below c. They include a plain change of units.
- **For logs:** each recorded link is one a signal could have made.
- `checks.py` tests the statements on a repeatable sample of fractions. It is evidence, not proof.

## Known vs new

**Known.**

- Happened before, concurrent, and the clock condition: L. Lamport, "Time, Clocks, and the Ordering of Events in a
  Distributed System", *Comm. ACM* 21 (1978) 558–565. He takes the idea from special relativity, where the order is defined
  "in terms of messages that could be sent", and chooses to count only the messages that are sent. The history is in
  [INTUITIONS.md](../../../docs/INTUITIONS.md#the-universe-as-a-distributed-system).
- Causal order gives the Lorentz group: E. C. Zeeman, "Causality implies the Lorentz group", *J. Math. Phys.* 5 (1964)
  490–493. Maps that keep the order both ways are Lorentz maps, shifts and changes of scale, with no straightness assumed.
  He says that it depends on space having more than one dimension and gives the nonlinear counterexamples on one line.
  A. D. Alexandrov and O. S. Ovchinnikova are usually credited with earlier forms (1950, 1953; from memory, not checked).
- All the order-keeping maps on one line, two rising curves and a swap: A. García-Parrado and E. Minguzzi, "Product posets and
  causal automorphisms of the plane", *Class. Quantum Grav.* 28 (2011) 147001.
- Vector clocks decide the order exactly, consistent cuts form a lattice, and both compared with light cones in one space
  direction: F. Mattern, "Virtual Time and Global States of Distributed Systems" (1989). C. Fidge (1988) for vector clocks, and
  K. M. Chandy and L. Lamport (1985) for snapshots (from memory, not checked).
- Additive maps of fractions are scalings (Cauchy). A nonnegative invertible matrix with nonnegative inverse is monomial
  (standard linear algebra).
- For the survey: M. Shapiro, N. Preguiça, C. Baquero and M. Zawirski, "Conflict-free Replicated Data Types" (2011); C. Gray and
  D. Cheriton, "Leases" (1989); S. Boyd, A. Ghosh, B. Prabhakar and D. Shah, "Randomized gossip algorithms" (2006); M. Fischer,
  N. Lynch and M. Paterson, "Impossibility of Distributed Consensus with One Faulty Process" (1985). R. Landers and K. Kramer,
  "Light Cone Consistency" (arXiv 2605.09114, 2026), sorts consistency models by light cones and doesn't derive relativity.

**Ours (a reframing, no new mathematics or physics claimed).**

- Both directions as theorems in core Lean on fractions, with no real numbers and no choice, with the disagreeing frame and
  the same-moment frame written down. One search turned up formal work on Minkowski space and on speeds below light, in
  Isabelle and Lean, and none of the causal-order theorem or of happened-before in relativity; that is one search, not a
  proof of absence.
- That on fractions "every place alike" already gives straightness, so the one-line converse needs no continuity. Elementary;
  not seen stated this way in the sources above.
- The tie to the operation: order-keeping changes compose by a ∘ₖ b.

## Files

- [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt): the statements in exact fractions.
- [`figures.py`](figures.py), [`figures/`](figures/): the three pictures (needs Pillow).
