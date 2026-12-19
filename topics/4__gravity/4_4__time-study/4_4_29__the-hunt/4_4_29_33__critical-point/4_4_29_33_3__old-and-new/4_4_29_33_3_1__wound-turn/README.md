# A kept turn wound round the box: warmth unsticks it, nothing keeps it

**Tree [4.4.29.33.3.1-O](../../../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../../README.md) › [4.4.29.33 the critical point](../../README.md) › [4.4.29.33.3 old and new](../README.md) · also at 6.2 (the granularity dial)

> Brennan, Dec 2, 2026, answering the offer to "wrap one kept turn around the whole 3D box and see whether a warm net carries it past the old 12-cell limit": "Run it". The 12-cell limit is C75: in the cold 2D net, an opposite pair of kept turns 12 or more cells apart froze in place, and that freeze "really disturbed" him (Dec 2).

**Result. Warmth unsticks them, but nothing keeps them. In a 96 × 96 × 8 lossless 3D net, a pair of opposite kept turns wound once round the box, 16 cells apart (past the old floor), stays exactly in place when the net is cold. Give the net any heat tried (0.5, a fifth of its critical point, or 1.0) and the pair meets and is gone within 80 time units. Even a pair set half the box apart, where the two pulls cancel, closes in and meets by t ≈ 570. So the freeze that disturbed Brennan is a cold-net effect, which the lossless reading of axiom 5 never forces. But no lasting particle comes out of the warm net either: an opposite pair always finds each other.**

![Two panels. 1: distance between the two wound lines against time, for a pair starting 16 apart. With no heat it stays at 16 for the whole run; at heat 0.5 it falls to 0 by t = 80; at heat 1.0 it falls to 0 by t = 50; at heat 1.5 the reading wanders between 10 and 26, the same as a net with no pair at all (a dashed grey line), so it is noise. A dashed line at 12 marks the cold floor. 2: a pair half the box apart (48) at heat 1.0: the distance falls slowly and unevenly from 48 to 0, meeting near t = 570.](figures/wt1_wound_turn.png)

## The journey

**1. Why wind it round the box.** On [4.4.29.33.3](../README.md) every kept turn in the warm 3D net was gone within 20 time units, but those were small loops, which can shrink away by themselves. A line that wraps the periodic box can't shrink: it can only move, or meet a line of the opposite turn. So the test is two straight lines along the short side, +1 and −1, set a distance apart, settled at rest in their dips (as the cold nets of C75 were), then given random rates and run with no loss.

**2. A miss: the first box had no floor (W6).** The first try used a 36-cell cube with the pair 14 apart. Even with no heat at all, the pair met within 40 time units. A long settle in 2D showed why: in a box that small the pull between the lines is stronger than the grid's bumps, so there is no floor to get past. A 96 × 96 grid in 2D brought the floor back (10 apart meet, 12, 14, 16 and 20 stay stuck over 4 000 time units), so the box became 96 × 96 cells across and 8 deep along the lines.

**3. Cold: stuck (W1).** Released with no heat, the pair 16 apart doesn't move by a cell in 600 time units, in any of the 8 slices. The floor of C75 holds in 3D too.

**4. Warm: unstuck (W2, W3).** At heat 0.5 (0.22 of the 3D critical point 2.2018) the lines drift together and meet at t = 80; nothing is left afterwards. At heat 1.0 they meet at t = 50. The band measure picks up a little thermal noise at that heat, but no more than a net with no pair shows.

**5. Balanced: they still meet (W4).** Half the box apart (48 cells), each line is pulled equally both ways round. At heat 1.0 the distance wanders down unevenly, 48 to 32 by t = 300, then faster, and the lines meet near t = 570. The pair's middle stays within about 2 cells of where it started: both lines walked in.

**6. A miss: too hot to read (W5).** At heat 1.5 the reading sits near 10 cells for the whole run. A control net with no pair at all, at the same heat, reads the same: thermal loops cross the measuring line so often that the measure is noise. That run says nothing either way, and is kept as a miss.

## What it means

The comparison page left one gap seen from both sides: cold kept turns are stuck, warm ones are fleeting. This page closes the cold side. With any warmth, even a fifth of the critical heat, the grid's bumps no longer hold a kept turn in place, so the old 12-cell freeze is not something the axioms as now read produce. The warm side stays as it was: nothing in the plain clock net holds an opposite pair apart, so the warm net has kept turns that move but never last. Whatever would make a lasting particle is not in the plain net.

Followed up on [4.4.29.33.3.1.1](4_4_29_33_3_1_1__swapping-threads/README.md): tangles that gain and lose threads as they move (a hand-added rule) live longer when the threads roll, but every pair still meets.

This page changes no axiom and no core result, and adds no claim row: it bounds C75 (the freeze needs a cold net) and repeats in 3D the attraction of opposite kept turns.

## Raw or unproven

No observations are used. The yardstick 2.2018 is the 3D cubic clock net's own known critical point (Campostrini et al. 2001). Nothing is read through another physical theory.

## Assumptions

- The net is as on [4.4.29.33](../../README.md): unit clocks on a periodic cubic grid, cost 1 − cos per link, unit inertia, lossless (x = 2, step 0.05). Axiom 5 allows loss; with loss the net cools and the cold result applies.
- The pair is built from image sums of two straight opposite lines, settled with heavy loss for 4 000 time units in 2D, then copied along the 8-cell depth. Random rates are then drawn with mean square twice the target heat, which settles near it.
- "Distance between the lines" is the width of the band where the winding along y is 1, per depth slice, median over slices; "met" is when fewer than half the slices show a band.
- One run per setting, one seed each; the box is 8 cells deep, so the lines are short and can't bend much.
- Nothing here is proved in Lean.

## Known vs new

- **Known:** in the 3D XY model below its critical point, opposite vortex lines attract and annihilate; vortices are pinned by the grid when cold (Lobb, Abraham and Tinkham 1983) and depinned by thermal motion.
- **Ours (a check, not a new claim):** that C75's freeze is a cold-net effect, absent under the lossless reading of axiom 5 at any heat tried; that a wound pair past the floor meets at a fifth of the critical heat.

## Checks

`python3 runs.py` (about 4 minutes) writes `runs_results.json`; `python3 control.py` (about 90 seconds) writes `control_results.json`. `miss_small_box_log.txt` is the saved log of the 36-cell try. `python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/4_4_29_33_3__old-and-new/4_4_29_33_3_1__wound-turn/checks.py` (under a second) writes `checks_output.txt` and `results.json`: 6 of 6 pass. `python3 figure.py` redraws the picture (Pillow only).

## Sources

- M. Campostrini, M. Hasenbusch, A. Pelissetto, P. Rossi and E. Vicari, Phys. Rev. B 63, 214503 (2001).
- C. J. Lobb, D. W. Abraham and M. Tinkham, Phys. Rev. B 27, 150 (1983).
