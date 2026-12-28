**Tree [3.3.3.4.9-O](../../../../../docs/TREE.md)** · open · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Height, not arc

**What this is.** A second road to quantum odds, with no arrows put in. It checks [3.3.3.4.8](../3_3_3_4_8__split-far-away-squares-here/README.md), where the squares come from arrows that are given. Here a circle comes out instead.

**Dec 25, 2026. Proved, in Lean, for every whole number of tilts.** Tilt a question step by step away from what it asks about. The yeses could fall off evenly with the tilt, like the length of an arc. On a lopsided tie, that would show which end was written first. If the order never shows, the yeses must follow the *height* of a point turning on a circle.

![Left: a point turning by equal tilts, and the heights it reaches. Right: how often the answer is yes. By height the curve bends; by arc it is a straight line, and there the order shows](figures/ha1_height.png)

Lean, with no real numbers and no choice: [`Lean_3_3_3_4_9__HeightNotArc.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_3_3_3_4_9__HeightNotArc.lean). Checked besides, by a script: 6 checks ([`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), about a second).

## The statement in full

`height_not_arc`. **Given** one tie between two far-apart ends, with tilts counted in whole steps:
- the far question "along" leaves the thing here pointing up, or else down; "across" leaves it one tilt to the right, or else one to the left. The shares of these far answers may be anything;
- a question here, k tilts from the way it points, gets yes with share f(k) = f(−k). Its own question is sure, f(0) = 1, and a thing turned upside down swaps yes and no. One tilt is neither sure yes nor sure no;
- for each k, a finite list of runs and a deterministic log with these shares, whose write order never shows.

**Then,** with height h = 2f − 1:
- "across" comes out right and left equally often;
- h(k + j) + h(k − j) = 2·h(j)·h(k), for all whole k and j. That is how the heights of a point turning by equal steps behave;
- the share at a doubled tilt is a square, f(2k) = h(k)² (`doubled_tilt_is_a_square`);
- misses never just add up: 1 − f(2) = 4·f(1)·(1 − f(1)) (`misses_never_add_up`).

## How it was done

**1. One equation for each question.** If the order never shows, the count of yes here can't depend on the far question. That was proved on [3.3.3.4.1](../3_3_3_4_1__write-order/README.md). So "along" and "across" agree: (2·up − 1)·h(k) = right·h(k − 1) + left·h(k + 1) (`one_equation`).

**2. Even left and right.** Ask at 0, at 1 and at −1. The first gives 2·up − 1 = h(1). The other two are mirror images, and they can only both hold if right and left are equally frequent.

**3. One step gives every step.** So h(k + 1) + h(k − 1) = 2·h(1)·h(k). *Shape:* turn a point one step on and one step back; the middle of the two heights is its own height, shrunk by h(1). Stepping on from there gives the rule for any j.

## What each theory gives, and what is put in

| | |
|---|---|
| **From relativity** | the readings have no order, so the far question can't show here. Without it, arc is allowed |
| **From quantum theory** | a lopsided tie where *both* far questions leave a sure answer here. An even tie isn't enough: a clock read by arc hides its order there |
| **Put in by hand** | that lopsided tie; shares that depend on the tilt only; a thing turned upside down swaps yes and no |
| **What comes out** | the circle, the square at a doubled tilt, and an even left and right |

**It agrees with 3.3.3.4.8.** There an arrow of length 1 at half the tilt has height h along the question, and the count is its square. Here f(2k) = h(k)², from no arrows at all. The heights are those of a turning whole-number arrow, checked for (4, 3) (A3).

**It pushes past Bell.** For answers fixed ahead, two tilts miss at most twice as often as one. Here they miss 4·f(1) times as often, which is more than twice as soon as one tilt gets yes more than half the time. For this tie the four-question score is 2 + 2x(1 − x), where x is the height after one tilt (A6). So hiding the order of a lopsided tie *forces* it past 2.

**What it could become.** The lopsided tie is handed in. *What it would take:* a source for ties, one that says which far question leaves what here. [3.3.3.4.10](../3_3_3_4_10__shared-path/README.md) starts there: no tie without a shared path (through time), and one meeting can make any two-by-two tie.

## Set down before the proof

[3.3.3.4.8](../3_3_3_4_8__split-far-away-squares-here/README.md) gets the squares from arrows that are put in. This page asks for the same shares with no arrows and no squares put in.

**Given** one lopsided tie between two far-apart ends, and tilts counted in whole steps, k = 0, ±1, ±2, …
- The far end may ask one of two questions. "Along" leaves the thing here pointing up or down. "Across" leaves it one step to the left or one step to the right. The two far answers may come in any shares.
- A question here, k steps from the way it points, gets yes with share f(k). It depends on the size of k only. Its own question is sure: f(0) = 1. Turned the opposite way, it swaps yes and no. One step is neither sure yes nor sure no.
- For each question here, a finite list of runs and a deterministic log with these shares, whose *write order never shows*.

**Then,** with height h(k) = 2f(k) − 1: for all whole j and k, h(j + k) + h(j − k) = 2·h(j)·h(k). That is the rule for the height of a point turning on a circle. So the share at a doubled tilt is a square, f(2k) = h(k)². And the two answers of "across" are fifty-fifty.

*Pass:* one Lean theorem for all whole j and k, from the write order of a log; no choice, no real numbers. *Miss:* a circle, a square or a cosine hidden in a given; only one doubling, or tilts gone through one by one.

**What each side supplies.** Relativity: the two readings have no order, so the share of yes here can't tell which question was asked there. Quantum theory: a lopsided tie where both far questions leave a sure answer here.

**Said beforehand.** The rule for heights is d'Alembert's functional equation, and that nonlinear rules can signal is known (Gisin 1990; Simon, Bužek and Gisin 2001). The lopsided tie, and that shares depend on the tilt only, are put in by hand.

## How the bars came out

A pass. The first plan had one doubling only; asking at every whole tilt turned it into one rule for all of them.

## Assumptions

- Tilts are whole multiples of one step. The step can be any size, so finer steps come closer to any angle.
- A log for each question here. One finite list of runs can't serve every tilt, because the shares get finer without end.
- The shares of the far answers belong to the tie: they are the same in all these logs.

## Known vs new

| Piece | Status |
|---|---|
| h(k + j) + h(k − j) = 2·h(j)·h(k) | known: d'Alembert's functional equation, the Chebyshev recursion |
| A rule other than quantum theory's signals on a lopsided tie | known in kind, that such rules can signal: Gisin 1990; Simon, Bužek and Gisin 2001; checked by numbers in claim C72 on [3.3.3](../../README.md) |
| The heights and the squares agree | known: the double-angle formula |
| The rule for every whole tilt from the write order of finite logs, in core Lean without choice | ours as a statement and a Lean proof |

## Sources

- N. Gisin, "Weinberg's non-linear quantum mechanics and supraluminal communications", Phys. Lett. A 143 (1990) 1–2.
- C. Simon, V. Bužek and N. Gisin, "No-signaling condition and quantum dynamics", Phys. Rev. Lett. 87 (2001) 170405.

Cited from general knowledge, not reread for this page.

## Files

[`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json), [`figures.py`](figures.py), [`figures/`](figures/) ha1.
