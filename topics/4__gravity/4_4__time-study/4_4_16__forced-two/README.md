# Does the operation force 2 states per step?

**Tree [4.4.16-S](../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study

![Forced two](figures/fo1_forced_two.png)

**Question:** does the operation itself make each step carry the 2 states of what moves at light speed, or is that only assumed?

**Answer:** mostly forced. The operation allows only 2 or 1, and 1 gives no area steps at all. So any stepped horizon carries 2. What's left to assume is that horizon steps wind, rather than "states = what moves at c".

- **P1:** the chain's speed limit is a fixed point. c composed with any speed is still c.
- **P2:** a horizon step sits on a line that moves at c. The Unruh clock's boost has zero length on the horizon.
- **P3:** the only moves that keep that line fixed are the twist about it plus 2 null shifts. Together they are the plane's motions, E(2).
- **P4:** a finite set of states can't feel the shifts. A nonzero shift would need a whole circle of values. So each state is just one twist value h.
- **P5:** the d-flip turns h into −h. Any winding step (h = ½, 1, 3/2, 2, …) carries exactly 2 states. A step with no winding carries 1. The count doesn't depend on which twist, which makes it robust.
- **P6:** 1 state gives an area step of 4 ln 1 = 0, meaning no steps and no lines. A stepped horizon therefore needs winding, and then 2: α = 4 ln 2 = 2.77.

## Already known vs new here
- **Already known:**
  - Massless states are labeled by the plane's motions E(2), and finite states see only the twist (Wigner 1939).
  - Parity pairs ±h.
  - The Rindler horizon and the Unruh boost.
  - Velocity addition as the chain (Wilson 2006).
  - Tally row K39.
- **New here (U26):** reading the horizon step through the chain's speed-limit fixed point. On that reading, the time helix's winding is what turns "1 or 2" into 2.

## Caveats
- "Horizon steps wind" is still an assumption, though a smaller one than before. It is the helix's own winding, applied at the horizon.
- Counting one twist-pair per area step assumes one kind of step. If many field kinds each added their own states, as in induced gravity, the count would sum instead.
- Not lit-checked for whether someone has tied the area-step count to this E(2) argument before.
- This is not unification.

Checks: `python3 checks.py` gives 6 of 6. Figure: `python3 figures.py`.
