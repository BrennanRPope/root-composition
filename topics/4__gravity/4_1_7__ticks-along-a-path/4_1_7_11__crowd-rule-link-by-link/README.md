# The crowd rule, link by link

**Tree [4.1.7.11-O](../../../../docs/TREE.md)** · open · 4 Gravity and spacetime › 4.1 Special relativity › [4.1.7 the ticks along a path](../README.md) · also at 3.4

![Top: six places read one arrow, each against its own zero, and the readings differ. Middle: carried along the links between them, each arrow matches the one it finds. Below: the same thing running past is out of step from place to place](figures/cl1_carried_along_links.png)

*Picture:* two houses, each with its clock set to its own town's time. To see if the clocks agree, carry one over.

**What this is.** New words for the crowd rule, the rule that says what a thing left alone is, and a proof of how they go with the old ones. The old words compared arrows at different places outright. But each place has a zero of its own (axiom 2b), so nobody can do that. The new words carry one arrow to the other, along links. The rule is proposed, [under review](../../../../docs/AXIOMS.md#under-review-proposed-axioms-not-adopted) and not adopted, as it was before, and it is put in and not derived. The physics is known. The main file is [`Lean_4_1_7_11__ArrowsAlongLinks.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_11__ArrowsAlongLinks.lean). Parent: [4.1.7](../README.md).

> **Names:** an *arrow* is quantum theory's phase with its size, an amplitude. A *link* joins a place to a neighbor and says how the two zeros are turned against each other: physics calls it a gauge connection. What is *left over* when an arrow is carried round a loop is the holonomy. *Tick* is as on [4.1.7](../README.md).

## 1. The words

| Before, from Dec 29, 2026 | Now, from Jan 1, 2027 |
|---|---|
| **The crowd rule.** A thing left to run on a level is a crowd of arrows, one at every place, all alike for whoever goes along with it. | **Arrow.** A thing has an arrow at each place and moment, read against the zero there. |
| | **Alike.** Take a thing left alone on a level, and two places at one moment for whoever goes along with it. Carried by any way of links from one to the other, its arrow matches the one there. |
| *Beside it:* a tick turns the arrow. | **Tick.** Carried along the road that a thing goes, its arrow turns with its own ticks. |

The crowd rule is now two sentences, *Arrow* and *Alike,* since the old one did two jobs. *Tick* is a companion and no part of it.

- *Zero:* a turn and a size, one for each place, and a place may choose again at each moment.
- *Level:* one height, where carrying round any loop of links brings an arrow back as it was. That is what the word means here, and not a claim.
- *Matches:* in angle and in size.

What carries an arrow along a link was already in the theory: the link turn of [4.4.29.15](../../4_4__time-study/4_4_29__the-hunt/4_4_29_15__rope-from-operation/README.md) (`RopeFromLaw.link_covariant`), on which new zeros act as on [4.4.29.18](../../4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md) (`ClockSync.relink`). What is a reading here is that a *thing's* arrow is read against the place's zero.

## 2. What is proved

| | Picture | In Lean |
|---|---|---|
| **New zeros change nothing that is compared along links** | only the zeros at the two ends of a way are felt, and both readings feel them alike | `carried_arrow_turned_alike_from_any_zeros`; so for *Alike* `alike_along_links_unchanged_by_new_zeros`, and for *Tick* `tick_along_links_unchanged_by_new_zeros` |
| **The old words don't survive new zeros** | arrows that all point one way; turn some zeros, and they no longer do | `alike_without_links_lost_by_new_zeros` |
| **Without links, arrows say nothing about one another** | by a choice of zeros alone, a running crowd reads as one at rest | `arrows_read_as_any_arrows_by_new_zeros` |
| **On a level, zeros can be chosen from which no link turns, and only there** | carry one place's zero to all the others | `zeros_that_fit_exist_if_and_only_if_level` |
| **Read from those zeros, the new rules are the old ones** | nothing has to be carried any more | `alike_along_links_if_and_only_if_alike_from_zeros_that_fit`, `turns_with_ticks_along_links_if_and_only_if_turns_from_zeros_that_fit` |
| **An electron's stripes, for any zeros** | step aside, carry the arrow back: it is behind by the stagger | `stagger_along_links_on_a_level` |

So what [4.1.7.8.2](../4_1_7_8__two-target-test/4_1_7_8_2__most-ticks-from-arrows/README.md) and [4.1.7.9](../4_1_7_9__level-ground-test/README.md) prove from the old words stands, word for word, for arrows read from zeros that fit. Their proofs are as they were.

The proof along a way is one move, [intertwine](../../../9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_2__where-order-matters/README.md): two chains side by side, the links as read before and after, with the zeros as the rungs between them. What is in between cancels, and the two ends stay.

*In Lean* the three rules are hypotheses: `AlikeAlongLinks`, `TurnsWithTheTicksAlongLinks`, and the arrows themselves. Which places are neighbors is left open, so it may be any net. For zeros that fit, every place must be reachable from one and lead back to it, and for *Tick* there must be a way that keeps to the road.

## 3. Which test needs which

| Test | *Arrow* | *Alike* | *Tick* |
|---|---|---|---|
| [Two heights](../4_1_7_8__two-target-test/README.md): the quantum half | yes | on each of two levels by itself; it gives the reason for the road taken | yes |
| [Level ground](../4_1_7_9__level-ground-test/README.md): the electron's stripes | yes | yes | yes |
| Level ground: the slow clock | no | no | no |
| [Spinning Earth](../4_1_7_10__spinning-earth-test/README.md): the quantum half | yes, only along each road | no | yes, along each road |
| Spinning Earth: the clocks | no | no | no |

*Two heights, by hand:* zeros are set to fit on each level by itself. That the ramp is the same at every moment is then said from those zeros. On one level two choices of zeros that fit differ by one fixed factor, the same at every place and moment, so this has a clear meaning.

## 4. What is settled, and what stays open

| Open before | Now |
|---|---|
| How is an arrow here compared with one there, when no zero is shared? | **Settled on a level, for plain turns:** by carrying it along links. Which zeros are chosen, and which way is taken, makes no difference |
| *At every place* holds only as a limit, if there are finitely many points (axioms 1a and 2a) | **Half.** The rule speaks of two places at a time, so it can be *said* on finitely many points. But two points of a net are at one moment for the runner only when its speed is a fraction that fits the net. And it still means one exact speed and no edge. A smooth crowd a hundred stripes wide has its stripe spacing spread by about one part in a thousand (by hand, known) |
| How does a particle pass from point to neighbor, if it has an arrow at each place? | **Open,** as before |
| Why would the arrows be alike? | **Open,** as before. This is what would earn the rule |
| | **New: whose link?** Round a magnet a charged thing's arrow comes back turned, and a neutral one's doesn't (known). So a link's turn can depend on the thing. On a level, as defined here, that makes no difference |

**Where *Alike* doesn't apply:** round a magnet, for a charged thing, since something is left over round loops there. And all the way round a spinning Earth, since "one moment" for those who ride along doesn't close on itself.

**Arrows with several parts** (spin) aren't covered by the proofs, which are for plain turns. There a loop's turn would need only to leave *that* arrow as it is, which is how the word *level* is put above.

## Known vs new

| Piece | Status |
|---|---|
| Phases compared along links, and that only what is left over round loops counts | Known: Weyl 1929, Wilson 1974 |
| No leftover round any loop means that zeros can be chosen to blank every link | Known: a flat connection is a pure gauge |
| The wave of a moving thing | Known: de Broglie 1924 |
| The wording, and that it is the old rule read from zeros that fit, in Lean without real numbers or choice | Ours at most in form. Not searched for in print |

## Assumptions

- *Arrow, Alike* and *Tick,* all three proposed and under review. Nothing adopted rests on them.
- Plain turns: a link multiplies an arrow by a number, and numbers commute. New zeros can be undone.
- One line of space, flat, with the assumptions of 4.1.7 and 4.1.7.9, for the stripes and for the match with the old words. The rows on zeros and links hold for any net of places.

## Future work

- A reason why the arrows of a thing left alone come to be alike.
- Arrows with several parts, where links needn't commute. The move that carries the proof already allows it.
- A crowd that is bounded, on finitely many points: how nearly the rule then holds.

## Files

- Lean: [`Lean_4_1_7_11__ArrowsAlongLinks.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_1_7_11__ArrowsAlongLinks.lean), worked values in [`CausalCompositionTest`](../../../../lean-causal-composition/CausalCompositionTest/Lean_4_1_7_11__ArrowsAlongLinks.lean).
- [`figures.py`](figures.py) → [`figures/`](figures/): cl1.
