**Tree [3.3.3.4.18-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# One tick for two paths

**What this is.** [3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md) found the turn of one path in the clock's own tick. A tie between two paths needs one more thing: a meeting, a birth that both share, after which what one is found to do hangs on the other. Until now a meeting was taken as given. This page draws it from the same tick. (A *path* is a path through time: one thing followed from tick to tick, with an arrow in each cell it may run through.)

**Dec 25, 2026. Proved, in Lean, for every pair of strengths under the floor.** If a birth that two paths share is *one* tick of their record, and not one tick each, the pair ends up tied. No rule says what the thing on one path does to the thing on the other. In space of two directions or more, every shared tick ties. And no list of answers fixed beforehand fits the tie.

![Top left, four cells for the ways the things on two paths can stand, linked where one moves and the other stays. Top right, the hand for both paths: after two ticks apart it has turned 37 and 37 degrees, 74 in all; after one shared tick it has turned only 53 degrees, and the gap between the two is the tie. Below, bars show the tie growing from 0.18 after one shared tick to 0.999 after nine, then loosening](figures/ot1_one_tick_for_two.png)

*The picture:* two dancers. Let each take a turn alone, and the two turns add up. Let them take one turn together, pulled both ways at once, and they come round less far than the two turns added. That gap belongs to neither of them. It is the tie.

Lean, 340 lines, with no real numbers and no choice: [`Lean_3_3_3_4_18__OneTickForTwo.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_18__OneTickForTwo.lean). Checked besides: 6 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about three seconds).

## The statement in full

**Given** two paths, the thing on each *here* or *there*, with one record: a cell for each way both can stand (core result 2.10). Two cells are neighbours if the thing on one path moves and the other stays (axiom 3a). A shared birth is one tick of the four cells (`SharedTick`): next = 2·now − before + the pulls of both paths, with strengths a/N and a′/N.

**Then**
1. `wave_ticks`, `hand_turns`, `shared_tick_turns`: the four cells swing in four ways, each a hand that turns by its own strength: 0, a, a′ and a + a′. So the tick turns the four arrows;
2. `tie_size`: for two things that stood here, the tie is 4·(w − u·v), where u and v are the turns of each path alone and w the turn of both at once. Two ticks apart give u·v and no tie (`apart_never_ties`);
3. `no_tie_only_at_the_edges`: if there is no tie, then a·a′·(N − a − a′) = 0: one path isn't pulled, or the strengths add up to 1, the floor's edge;
4. `every_shared_tick_ties`: with two directions of space or more, axiom 3c's floor keeps the strengths under that edge, so there is always a tie;
5. `every_shared_tick_beats_every_list`: under the edge, each end has two questions at which no answers fixed beforehand fit what the record allows and forbids. It rests on `no_list_fits`, which holds for any tied record whose rows aren't square to each other;
6. `meeting_turns`, `meeting_record`: for whole numbers with k² = m² + 2r², such as 3, 1, 2, the shared tick is a turn of the log. So everything proved about logs on the pages before holds for it.

## How it was done

**1. Look at how four cells swing.** They can move all alike, first path against itself, second against itself, or both. Each way ticks on its own, pulled only by the paths that take part.

**2. Each way is a hand.** As on the page before, a value that swings is the shadow of a hand going round. The strength says how far it turns.

**3. Ask when the pair is *not* tied.** The turn of both must then be the two turns, one after the other. But strengths add, and turns don't add the same way. The two agree only at the edges. One line of algebra says so for all strengths at once.

**4. Aim the questions.** Let one end ask "are you there?". Turn the other end's question so that yes and yes can't happen. Turn the first end's second question so that yes can't meet the other's no, and the same the other way round. Three doors are shut. A list of answers would need the fourth shut too, and it is open (Hardy's argument, here for any tie that isn't even).

## What the script adds

| Tried | Found |
|---|---|
| all strengths in steps of 1/40 | no tie exactly at the edges; the largest tie after one tick is 0.272 of a full one, at 0.325 each |
| strength 1/10 each, in exact fractions | yes and yes behind the fourth door in 121 of 15275 runs; an agreement score of 2.0317, where no list passes 2 |
| staying together for more ticks | the tie grows to 0.999 after nine ticks (score 2.827), then loosens |

## What is still assumed

| | |
|---|---|
| **No longer put in** | what the thing on one path does to the thing on the other when they meet; how strong the tie is |
| **A reading, not yet part of the theory** | a birth that two paths share is one tick of their record, by both pulls at once. Apart, each path ticks alone. This is the smallest thing the meeting needs. Whether to take it up is the maintainer's decision |
| **From the page before** | a path's answers can be places, and a cell's value now and before is the arrow for being there |
| **The strengths** | any under the floor. [AXIOMS](../../../../../docs/AXIOMS.md) doesn't pick them |

**What each theory gives.** Relativity: far-apart births share no tick, so nothing passes between them, and no tie is made there. Quantum theory: one record for the pair. The tie comes from asking both: *one record, one tick*.

## What came of it

**A lead worth following? Yes.** The growing log now makes its turns and its ties from one step, the tick that syncs clocks. What is left are readings, not rules.

**What it could become**
- *A line of any length.* Done for one path on [3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md), with parts that a tick passes no further than the next cell. For two paths it is open.
- *One reading in place of several.* "A birth is one tick of the record it touches" would cover both one path and two. What it would take: the same wording for the pages on how often answers come.
- *A tie one could look for.* The strength of the tie follows from the strengths of the pull. What it would take: a reason that picks the strength.

## Set down before the proof

[3.3.3.4.17](../3_3_3_4_17__the-tick-mixes-arrows/README.md) found the turn of one path in the clock's own tick. A tie needs a meeting: a birth that two paths share, after which what one is found to do hangs on the other. So far a meeting is taken as given. This page asks whether the same tick already makes one.

**Given,** for two paths, where the thing on each can stand *here* or *there*:
- *one record (core result 2.10):* the pair has a cell for each way both can stand, four in all;
- *neighbours (axiom 3a):* two such cells are neighbours if the thing on one path stands elsewhere and the other stays;
- *a shared birth is one tick (axiom 3, core result 2.11):* the four cells tick once, by the pulls of both paths, with strengths n and n′. Two births apart are two ticks, one on each path.

**Then,** for every pair of strengths that the floor allows:
1. one tick turns the four arrows among themselves and keeps squares;
2. started at rest, the pair ends up tied exactly when both paths are pulled and the floor is not at its edge, n + n′ < 1. Two ticks apart never tie;
3. with two directions of space or more, the floor's edge is out of reach, so every shared tick ties;
4. the tie is a real one: turned settings exist at which no answers fixed beforehand fit.

*Pass:* one argument for all strengths, with no rule that says what the thing on one path does to the thing on the other. *Miss:* the pull on one path has to be made to hang on where the thing on the other stands; a strength has to be picked; the tie can be matched by a list.

**What each side supplies.** Relativity: far-apart births are two ticks, and only a shared birth is one. Quantum theory: one record for the pair.

**Said beforehand.** The new reading is "a shared birth is one tick of the pair's record". In known physics, two particles with one energy under one root are not two particles with an energy each; whether that alone ties them is what the proof must show. If it fails, the smallest missing thing is a pull on one path that hangs on the other.

## How the bars came out

A pass on all four points. The way out named beforehand, a pull on one path that hangs on the other, was not needed. The whole-number log needs strengths of a special shape (k² = m² + 2r²); the statements on ties and lists do not.

## Assumptions

- Both paths started *here*, with no tie. Each has both its neighbours alike, the pattern on which the floor was found.
- The pull on a cell with neighbours in two ways is the sum of both pulls, as 4.4.29.32.1.4 has it for two directions of space.
- `every_shared_tick_beats_every_list` is for values in any ordered field, such as fractions; all hands turn the same way round.

## Known vs new

| Piece | Status |
|---|---|
| Two particles on a line move like one particle in a plane | known, standard |
| Every tied pair that isn't evenly tied beats lists without counting | known: Hardy 1993, Goldstein 1994 |
| One energy for both under a single root differs from an energy each, and so acts on both together | known in relativistic quantum mechanics |
| A shared tick of the clock-sync pull as the meeting that ties; no tie exactly at the floor's edge | ours as a reading; not found in general knowledge, not searched for |

## Sources

- L. Hardy, "Nonlocality for two particles without inequalities for almost all entangled states", Phys. Rev. Lett. 71 (1993) 1665.
- S. Goldstein, "Nonlocality without inequalities for almost all entangled states for two particles", Phys. Rev. Lett. 72 (1994) 1951.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) ot1.
