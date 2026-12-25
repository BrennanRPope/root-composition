# Two mirrors: the tick in every direction of space

## Set down before the proof

[3.3.3.4.19](../3_3_3_4_19__hands-on-a-line/README.md) takes the clock's tick on a line apart into turn, step, turn back, with parts that reach one cell. Space has more directions than one. This page asks for the same with any number of them.

**The guess.** On a line a cell has two parts, *moved* or *not moved* along that line. With more directions, give a cell one part for each *set* of directions: two on a line, four in a plane, eight in space, like the corners of a cube. And build the tick from two mirrors, flips that undo themselves. A mirror leaves a part where it is, or passes it to the set with one direction more or less. The first mirror does that inside the cell. The second takes a step along that direction on the way.

**Given,** for any number of directions whose steps can be taken in any order:
- *the tick (axiom 3, core result 2.11):* next = 2·now − before + for each direction, its strength × what the two neighbours along it are ahead together;
- strengths s₁², s₂², … out of N, and what is left over, c² = N − s₁² − s₂² − …

**Then,** for any number of directions and any such strengths:
1. each mirror done twice gives everything back, N times over;
2. one mirror after the other is a step whose every part ticks by the pull above;
3. it reaches one cell, along one direction, in one tick;
4. on a finite world it is a step of the log, so it keeps squares;
5. a strand moves along a direction with odds equal to that direction's strength, and stays with the odds left over, c² out of N.

*Pass:* one argument for any number of directions. *Miss:* a different trick for two and for three directions; a part that reaches further; strengths that the floor allows but the mirrors don't.

**What each side supplies.** Relativity: one cell a tick, along any direction. Quantum theory: parts that turn into each other and keep squares.

**Said beforehand.** The leftover c² must not be below zero. That is the floor of axiom 3c, which allows strengths that add up to 1 at most. If the mirrors work exactly up to there, the floor and the mirrors say the same thing. Eight parts may be more than space needs: 4.4.20.1 gets by with four in the smooth limit.
