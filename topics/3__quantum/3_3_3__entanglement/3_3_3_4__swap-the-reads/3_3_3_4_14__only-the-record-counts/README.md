# If only the record counts, the odds are the squares

## Set down before the proof

[3.3.3.4.13](../3_3_3_4_13__one-record-nothing-reaches/README.md) took away the rule that one end reads the other. The log now keeps one record for all strands, an arrow for each way they can stand. How often each answer comes is still put in by hand. This page asks how much of that is forced.

**Given**
- a log of steps on one record: turns (which keep squares, up to a scale), fresh strands at rest, and readings that write an answer and keep the arrows that agree with it;
- each log has a *share*, how large a part of the runs go that way. A reading splits the share of a log among its answers. A step that writes no answer leaves the share as it is;
- **only the record counts:** two logs with the same record, up to its scale, have the same share. Whatever else was done or written along the way makes no difference.

**Then**
1. the share of a log is the sum of the squares of its arrows, over its scale. For every log: any number of strands, readings and ties;
2. so a zero arrow never happens, equal arrows are equally likely, and the order in which far-apart ends are read never shows. All three were inputs on earlier pages;
3. and the squares do obey the three rules, so the rules aren't empty.

*Pass:* one Lean argument for every log, with no case by case on sizes, no continuity, no order and no "chances are positive" assumed; no choice, no real numbers. *Miss:* a square, an even coin or a dead zero arrow anywhere in the givens; an answer for one tie or one size only.

**What each side supplies.** Quantum theory: arrows that turns can mix. Relativity: which far end is read first makes no difference; here that comes out instead of going in.

**Said beforehand.** "Only the record counts" is the one input left, and it isn't derived here. It is close to locality read on records (axiom 3a), which says that an update reads only the record; but it says more, since it speaks of how often runs get there. That squares follow once the odds depend on the arrows alone is an old idea: Everett (1957), Gleason (1957), Zurek (2003). What is wanted here is the finite, whole-number form, joined to the growing log.
