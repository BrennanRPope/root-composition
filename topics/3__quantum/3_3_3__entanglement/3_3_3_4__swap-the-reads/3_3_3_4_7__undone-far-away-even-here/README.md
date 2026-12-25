**Tree [3.3.3.4.7-W](../../../../../docs/TREE.md)** · working · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Undone far away, even here

**What this is.** Why each end of an evenly tied pair comes out fifty-fifty. [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md) puts that in by hand, as an even coin. Here it is to come out of a write order nobody can read.

## Set down before the proof

**Given** a log of finitely many runs and two events, neither before the other: a reading here with N possible answers, and one far away. Whichever is written second may look at the first one's setting and answer. A setting is a *turn*: a whole-number matrix whose rows, and whose columns, are at right angles and equally long. The pair is tied by a table t that is itself a turn ("evenly tied"),
and the settings g here and f there make it g·t·fᵀ. A clock may pick, for each two settings, which legal order is used. Three things are asked of the log:
1. *the order never shows:* at any two settings, both write orders give every yes-or-no question about the two answers the same count;
2. *only the table counts:* settings that make the same table, up to its scale, give the same counts;
3. *names don't matter:* swapping two rows of the setting here swaps the two answers' counts.

**Then** every answer here has the same count: N times it is the number of runs, whatever is chosen at both ends.

*Pass:* one Lean theorem for any N; the far turn that undoes a swap here is built, not assumed; no choice, no real numbers. *Miss:* evenness hidden in a given; a proof that goes through the answers or the sizes one by one; a given the proof doesn't use.

**What each side supplies.** Relativity: the two readings have no order, so the answer here can't show what was chosen there. Quantum theory: signed arrows that turn, so that any swap here can be undone there.

**Said beforehand.** The idea is known: swapping here and undoing it there (Zurek 2003), with no signalling (Barnum 2003). Givens 2 and 3 name no odds, but 2 is heavy: it says the log keeps nothing but the table that matters to a count. This gives the even coin of a tied pair, not yet the squares.
