# Height, not arc

## Set down before the proof

[3.3.3.4.8](../3_3_3_4_8__split-far-away-squares-here/README.md) gets the squares from arrows that are put in. This page asks for the same shares with no arrows and no squares put in.

**Given** one lopsided tie between two far-apart ends, and tilts counted in whole steps, k = 0, ±1, ±2, …
- The far end may ask one of two questions. "Along" leaves the strand here up or down. "Across" leaves it one step to the left or one step to the right. The two far answers may come in any shares.
- A question here, k steps from the strand, gets yes with share f(k). It depends on the size of k only. Its own question is sure: f(0) = 1. The opposite strand swaps yes and no. One step is neither sure yes nor sure no.
- For each question here, a finite list of runs and a deterministic log with these shares, whose *write order never shows*.

**Then,** with height h(k) = 2f(k) − 1: for all whole j and k, h(j + k) + h(j − k) = 2·h(j)·h(k). That is the rule for the height of a point turning on a circle. So the share at a doubled tilt is a square, f(2k) = h(k)². And the two answers of "across" are fifty-fifty.

*Pass:* one Lean theorem for all whole j and k, from the write order of a log; no choice, no real numbers. *Miss:* a circle, a square or a cosine hidden in a given; only one doubling, or tilts gone through one by one.

**What each side supplies.** Relativity: the two readings have no order, so the share of yes here can't tell which question was asked there. Quantum theory: a lopsided tie where both far questions leave a sure answer here.

**Said beforehand.** The rule for heights is d'Alembert's functional equation, and that nonlinear rules signal is known (Gisin 1990; Simon, Bužek and Gisin 2001). The lopsided tie, and that shares depend on the tilt only, are put in by hand.
