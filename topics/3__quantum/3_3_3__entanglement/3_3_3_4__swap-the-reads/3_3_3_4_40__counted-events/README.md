**Tree [3.3.3.4.40-W](../../../../../docs/TREE.md)** · working · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md) · also at [4.1.7](../../../../4__gravity/4_1_7__ticks-along-a-path/README.md)

# What a clock does if its time is a count of shared events

**What this is.** The axioms ([AXIOMS](../../../../../docs/AXIOMS.md)) use the word *clock* and don't say what one is. This page tries one answer: a point's time is how many events it has shared in. It works out what that does to the pull between clocks. Status: working, by hand and by exact checks, nothing in Lean. Parent: [3.3.3.4](../README.md). That an event is shared by two or more neighboring points, and is the same event for each, was adopted Dec 29, 2026, as the reading [*what an event is*](../../../../../docs/AXIOMS.md#1-the-physics-axioms). The rest is a [proposal under review](../../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted) that rests on this page: that time is the count, and that a pull changes how often.

**The answer: such clocks can pull on each other, but it takes three.** A shared event adds the same to each of its clocks, and a pull has to move two clocks opposite ways. So two clocks alone never close a gap. With a third, the two that are behind can share more events with each other. Then the pull is a matter of *how often*, and for three linked clocks it is core result 2.11's straight pull, exactly.

## The picture

![Left: two clocks at 5 and 3, after four shared events at 9 and 7. Right: a clock at 5 shares few events with two clocks at 3, which share many with each other](figures/ce1_shared_events.png)

*Think of counting handshakes.* Two people alone in a room always gain the same number. With a third in the room, the two with the lower counts can shake hands more often, and catch up.

## The steps

**1. Two clocks alone.** Each event they share adds the same to both, whatever its amount. The gap never changes (T1).

**2. Nets in two colors.** Color the points of a line, a square grid or a cubic grid black and white, so that each link joins the two colors. An event between a pair adds the same to black and to white. So the black total less the white total stays, whatever the rule and the amounts (T2). The straight pull changes it from most starts (T3). So no rule for events between pairs gives the straight pull there from every start.

**3. Three clocks, each linked to each.** Let a and b share more events by 2c − a − b, and the other pairs likewise. Then a gains

> (2c − a − b) + (2b − a − c) = (b − a) + (c − a),

which is the straight pull of strength one (C1). The two clocks that are behind the third share more events.

**4. No shared now is needed.** Step 3 counts events "from one update to the next". What is an update, if nobody shares a now? For three linked clocks the log says it. Any two events have a clock in common, so one comes before the other, and the two clocks in an event have together heard of every earlier one (C2). So take the counts at events a fixed number apart. If the straight pull holds at one event, it holds at the next exactly when the events that stand that far apart are *ab*, *ac* and *bc* in some order (C3). The reason: from one event to the next the pull keeps holding exactly when the three events together add two to each clock, and only *ab*, *ac* and *bc* do that. For each such pattern at most one choice of starting gaps fits in whole numbers, and with it the straight pull holds at every event (C4).

**5. How often, against a neighbor.** On any net, take two events that a point shares with a neighbor, one after the other, and count what each of the two shared with others in between. Those two numbers don't depend on the order in which far events are written (B1). In most runs of step 4 they change along the way (C5). But they don't carry the straight pull by themselves: measured by one neighbor's count, the same gaps and last steps can be followed by different steps (N0). In one run of 2.11's pull in shared updates, read by one neighbor's count, the gap between the two comes nearer to a straight pull of three times the gap as the events get more (N1). That is a pull on the gap of two clocks, and not 2.11's pull on one.

## What doesn't work

- **A count can't fall,** and the straight pull can ask for that (G3).
- **Bigger nets.** The rule of step 3, added over common neighbors, gives a straight pull on a flat net of triangles, but of strength two (G1). Axiom 3c allows at most four ninths there (G2).
- **A traveling particle's age.** The count is a point's. Let all points count at one rate, and let a particle be at one point at each update. Then the events of the points it passes add up to the same number at every speed. In known physics the traveler ages less. So a particle needs a time of its own, and this page doesn't give one.
- **The floor gets looser.** With counts that never fall, 3c's kept quantity stays at nought or up for strengths of three halves and two on three clocks, which 3c forbids when any step is allowed (G4).

## Both sides

- **Clocks (relativity).** Two clocks that part and meet again can have counted differently between, and everyone finds the same two numbers (B1). By how much they differ is not derived here.
- **Arrows (quantum).** Two ways to one end add and cancel only if nothing on record tells them apart. So the neighbors' counts must be the same in both ways, and the count mustn't be something that the thing carries along (B2).

Not offered as a [shared piece](../../../../../docs/BOTH-SIDES.md).

## Assumptions

- Finitely many points, with links that don't change. An event is shared by two linked points and adds one to each of the two counts. Events among three or more points aren't tried.
- A neighbor that is only read doesn't share in the event.
- The log has no loops: no event comes before itself.
- The rule of step 3 and the pattern of step 4 are put in, chosen to give 2.11's pull. Nothing says that events come so; the page shows only that they can.
- Steps 1 to 4 are short arguments by hand, and the checks agree on small cases. Step 5 and the list of what doesn't work are exact checks on small cases; N1 is one run at three sizes.

## Known vs new

| Piece | Status |
|---|---|
| Each event between two adds one to both, so counts add up to twice the events | known: the handshake lemma of graph theory (Euler 1736) |
| On a net in two colors, pair events keep black less white | known in kind: a conserved quantity of a two-colored graph |
| Clocks as counts of events, with an order and no shared now | known in kind: Lamport 1978 in computing; causal sets in physics (Bombelli, Lee, Meyer and Sorkin 1987) |
| Ways add only if no record tells them apart | known: standard quantum theory |
| The straight pull on three clocks from how often pairs share events, and the pattern of step 4 | ours as a statement. Not searched for in print, so it may be known in other words. Not new physics |

Names and years are from general knowledge, not reread for this page.

## Next steps

- Say what a traveling particle's own time counts. [4.1.7.7](../../../../4__gravity/4_1_7__ticks-along-a-path/4_1_7_7__a-particles-age/README.md) takes a first look.
- More than three clocks with no shared now. Events that share no point have no order there.
- Say what an *update* is in 2.11 and 3c when one event moves each of its clocks by one.

## Files

[`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt) (a second or two; exact, but for the sizes shown in N1), [`figures.py`](figures.py) → `figures/ce1_shared_events.png`.
