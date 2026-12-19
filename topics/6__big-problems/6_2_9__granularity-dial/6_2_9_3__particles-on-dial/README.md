# Particles on the granularity dial: kept turns at every grain

**Tree [6.2.9.3-O](../../../../docs/TREE.md)** · open · 6 Big open problems › 6.2 Navier–Stokes › 6.2.9 The granularity dial · follows [6.2.9.2](../6_2_9_2__refine-to-ns/README.md) · also at 4.4 (the hunt's clock net)

> **Names:** a "kept turn" is a turn held around a loop of the clock net, the particle of
> [4.4.29.18](../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md) (charge +1 or −1);
> a "coarse view" averages the clocks over b × b blocks; a "coarse engine" runs the same sync rule on cells b times
> bigger; "stuck" means a pair that stops moving before it meets. See
> [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) ("pin" already means something else here).

**open (Dec 1, 2026).** Written as the journey, misses included.

Asked for by Brennan (Dec 1): "can we add a dial that would allow us to view particles at the most infinite
versus a coarser grain or a finer grain versus a coarser grain", tied to the same dial as Navier–Stokes (6.2.9 to
6.2.9.2). Then "Yeah." to putting the theory's particles on that dial, finest grain to coarse.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **8 of 8 pass** in a tenth of a second
(they read the saved runs, plus a small live check). Runs: [`runs.py`](runs.py) → [`runs_results.json`](runs_results.json),
about 12 minutes on four cores. Pictures: [`figures.py`](figures.py) → [`figures/`](figures/). Tools:
[`particles.py`](particles.py).

## Result first

**A coarse view keeps the particles exactly and drops only close pairs, along one smooth curve. But the finest grain
itself has a floor: with sync alone, a lone pair more than about 12 cells apart never meets, so the whole net freezes.
Sync alone cannot carry a particle further than about 12 cells.**

1. **Kept, exactly (the rule-it-out test passed).** A coarse view's kept turn in a block equals the fine kept turns
   inside it, in all 35,775 blocks where no particle sat within half a block of the edge (check R1). The only misreads
   (a quarter of the rest) come from particles sitting on a block's edge, which the averaging smears (R2).
2. **Dropped: close pairs, smoothly (figure 2a).** What share of the particles a coarse view still sees depends only on
   block size over the spacing between particles: all of them at 0.1, half at 0.5, a fifth at 1, a twentieth at 2
   (D1). One curve across 8 nets, 10 times and 6 block sizes, with no kink. A +1 and a −1 inside the same block cancel,
   which is the drop.
3. **The floor is at the fine end (figure 2c).** A lone +/− pair started 11 cells apart meets; started 12 or more apart,
   it stops dead and never meets (P1). The cells themselves hold it: the cost of moving a kept turn across one cell has a
   bump, and far apart the pull is too weak to climb it. The finest net loses 31% of its particles from t = 40 to 80 and
   under 3% from t = 1280 to 2560, leaving about 114 frozen in the 225 × 225 net (F1, figure 1).
4. **Every grain is the same net in bigger cells (figure 2b).** The sync rule has no length of its own, so the stuck
   distance is 12 cells at every grain (cells of 1 and of 3 agree exactly). A coarse engine behaves like the finest net
   with lengths times b and times times b²: at t = 2560 the engines hold 14.5, 7.8 and 3.5 particles at b = 3, 5 and 9,
   against 16.3, 8.2 and 4.7 from that rule (E1). So a coarse engine is not a coarse view: it lets particles meet that
   the fine net holds apart, and it never matches the fine net short of b = 1.
5. **Own turns or a shared tick: no difference (A1).** Cells updating on their own turns and all at once give counts
   within 4%.

![Kept turns seen at three grains as the net settles](figures/1-frame-strip.png)

In the operation's letters: each clock is a turn on the unit circle (the complex level, m = e^{iθ}), sync pulls each
toward its neighbours, and a kept turn is a loop the lift can't undo (`ClockSync.loop_invariant`). The coarse view
multiplies those turns over a block and keeps the angle; a loop's kept turn is the product of its links, which is why it
survives the averaging whenever the loop runs clear of particles.

**Does this open a lead?** Yes, a bounding one. On the fluid side the dial ran smoothly all the way down (6.2.9.2). On
the particle side it runs smoothly in the coarse direction, but the fine end has a floor: under the sync axiom alone,
particles more than about 12 cells apart are stuck. If cells are real and tiny, any two particles we know of are far more
than 12 cells apart, so something beyond sync must move them: momentum (the hunt already found that clock sync "needs
momentum to ring", 4.4.29.18), or a jiggle. That is a sharp test for whichever comes next. The sticking itself is known
lattice physics (the Peierls–Nabarro barrier for vortices in Josephson-junction arrays, Lobb, Abraham and Tinkham 1983).
What is ours is the reading: the theory's particles sit on the same dial as the fluid, and the dial's fine end is where
they get stuck.

## 1. The finest grain

A 225 × 225 periodic net of cells. Each keeps its own clock θ (axioms 2 and 3: no shared clock, neighbours tend to
agree). At each log step every cell updates on its own with chance ½ and moves toward its neighbours by 0.2 × Σ sin(θ_y −
θ_x), the cos form of 4.4.29.18's sync cost, with the link turns already synced away. A kept turn is read off each
square of four cells as the sum of its four wrapped differences over 2π. The start is a net that has not synced at all
(random clocks), which holds about 1,400 kept turns.

## 2. The rule-it-out test

The test that could have killed the idea: if averaging the clocks over blocks changed how many kept turns a region
holds, the particles would not survive a coarse view at all, and there would be nothing to put on the dial. It held:
zero misreads away from block edges. Misreads near edges are the price of averaging, not a failure of the count.

## 3. The miss that became the result

The first plan was to compare the finest net with coarse engines, as 6.2.9.2 compared Navier–Stokes with the graphics
fluid, and expected the gap to close smoothly as the cells shrank. A check run of one pair showed the finest net would
not finish: a pair 12 cells apart stopped moving within a few hundred steps and stayed put. A small jiggle (0.02 and 0.05
in the sync's units) did not free a pair 20 cells apart in 400 time units. Measured across grains, the stuck distance is
a number of cells, the same at every grain, and the whole net freezes once its particles sit that far apart.

![What a coarse view keeps and drops, and where every grain freezes](figures/2-keeps-drops-freezes.png)

## 4. Familiar behaviour at each end

- **Coarse end:** a coarse view of a settled net is a smooth clock field with charges in it, +1 and −1, that cancel in
  pairs. While they move, close pairs attract and meet, like 2D charges with a logarithmic cost.
- **Fine end:** particles stuck on the grain, like dislocations in a crystal held by the lattice.
- **Not seen: a fluid.** Sync is a downhill rule. Under it a +/− pair can only move toward each other, never sideways
  together the way a pair of fluid swirls does, because the rule is unchanged when every turn is reversed and the
  picture mirrored. Swirls that drift like a fluid's need momentum; sync alone gives charges, not swirls.

## Assumptions

- 2D, square net, periodic, 225 × 225 cells; 8 random starts. The sync cost is the cos form (1 − cos of the clock
  difference); 4.4.29.18's quadratic form with link turns is expected to stick too (any lattice of this kind has the
  bump), but it was not run.
- No noise and no momentum: pure sync, which is what the axioms as they stand give. A jiggle large enough would free
  stuck pairs; only two small ones were tried, on one pair.
- The stuck distance is measured for a lone pair lined up along the net; at cells of 5 the box is only 45 cells across
  and the pair's periodic images pull it on to 13 cells. In a crowd, other particles can hold even close pairs apart
  (figure 1 shows some).
- The coarse engine starts from a coarse view at t = 20 and uses time steps b² larger, so its rule is the fine rule in
  bigger cells. All results are numerical. Nothing here is proved in Lean.

## Known vs new

| Statement | Status |
|---|---|
| Vortices of a lattice phase field (XY model) carry integer winding kept under smooth changes | known (Kosterlitz and Thouless 1973; any text on topological defects) |
| Phase-ordering after a quench: defect pairs annihilate and the number falls | known (Yurke, Pargellis, Kovacs and Huse 1993; Bray 1994) |
| A lattice vortex must climb a barrier to move one cell (Peierls–Nabarro), so weakly driven vortices stay put | known (Lobb, Abraham and Tinkham 1983) |
| Block-averaging a phase field keeps the winding of every loop that runs clear of defects | known in spirit (real-space renormalisation; winding is a homotopy invariant) |
| The share of particles a coarse view keeps falls along one smooth curve in block size over spacing | ours, measured |
| Under sync alone a lone pair more than about 12 cells apart never meets, at every grain, so the finest net freezes | ours, measured (the barrier is known; the 12 and the reading are ours) |
| A coarse engine is the finest net in bigger cells (lengths × b, times × b²) and so frees pairs the fine net keeps stuck | ours, measured |
| The reading: the granularity dial's particle side is smooth toward coarse and has a floor at the fine end, so motion over many cells needs more than sync | ours |

## Open

- **Tried in [6.2.9.3.1](6_2_9_3_1__with-momentum/README.md): momentum.** It does not unstick a pair at rest; it
  stretches the reach from 11 cells to 18, and only motion stored in the net moves particles far (no loss boils, light
  loss anneals to 20 kept turns, then freezes).
- A jiggle scan: the smallest noise that frees a stuck pair, and whether it scales with the bump.
- The same test with 4.4.29.18's quadratic cost and link turns, and in 3D, where kept turns are lines, not points.

## Files

- `particles.py`: the net, own-turn sync, kept turns, the coarse view, the count inside each block, the coarse engine,
  the lone-pair test.
- `runs.py` → `runs_results.json`; `checks.py` → `checks_output.txt`; `figures.py` → `figures/1` and `2`.

## Sources

Kosterlitz, J. M. and Thouless, D. J. (1973) J. Phys. C 6, 1181; Lobb, C. J., Abraham, D. W. and Tinkham, M. (1983)
Phys. Rev. B 27, 150; Yurke, B., Pargellis, A. N., Kovacs, T. and Huse, D. A. (1993) Phys. Rev. E 47, 1525; Bray, A. J.
(1994) Adv. Phys. 43, 357.
