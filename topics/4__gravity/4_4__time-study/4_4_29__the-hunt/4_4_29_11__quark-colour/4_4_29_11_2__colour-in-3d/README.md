# Colour, round 3: does the cell grid give a quark three places?

**Tree [4.4.29.11.2-O](../../../../../../docs/TREE.md)** · open · **forced fit** · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../README.md) › [4.4.29.11 quark colour](../README.md) · also at 3.3 (quantum odds)

> Brennan, Dec 2, 2026, "Run it", to: "Should I run the 3D test next, looking for three fixed places whose
> clock hands sum to zero? A few minutes of computing."

**Result.** No. In 3D the cells do pin the odd strand's row, but strands run cheapest along a grid axis, and there the
row has **two** best directions, not three. Three best directions appear only when the strands run along the cube's
body diagonal, which costs more per unit length (about 0.5% at the middle cell size) and pins about 350 times more
weakly, so a quark never picks it. The same holds at all three cell sizes tried. The clock-hand side gives nothing
either: turning the row by a third gives each place's hand a fixed phase, and the three hands' product is 1 for
any arrangement, so "the hands sum to zero" comes out automatically and picks out nothing.

![Panel 1: the cubic grid seen down three strand directions (axis, face diagonal, body diagonal), with 4-, 2- and 3-fold turns. Panel 2: extra energy against the row's angle; the axis curve has two minima (45 and 135 degrees), the body-diagonal curve (magnified 100 times) has three (30, 90, 150). Panel 3: the body diagonal's extra cost per unit length at three cell sizes (34, 77, 214 thousandths) dwarfs its three-way pin. Panels 4a and 4b: the relaxed held quark seen down an axis and down the body diagonal, with the best row directions dashed](figures/c3d1_colour_in_3d.png)

## The journey

**1. What we were looking for.** Round 2 ([4.4.29.11.1](../4_4_29_11_1__colour-rule-out/README.md)) sorted the kinds
of "three" colour could be. One survivor stays close to the hunt's pictures: three distinct places for the odd strand,
each with its own clock hand, with the three hands' turns summing to zero. Neither part is in the axioms. In 2D
([4.4.29.11](../README.md)) the row of three strands could point any way, so its three places were one state turned.
The cubic grid of cells has three axes and a three-fold turn about its diagonal, so the first thing to try was whether
the cells themselves pin the row to three directions.

**2. Making the 3D run cheap and exact.** Straight strands along one grid direction, with the fields the same all
along them, turn the 3D grid into a flat grid of columns exactly, with no approximation: a square grid down an axis,
a rectangular one down a face diagonal, a triangular one down the body diagonal (panel 1). Each column carries the
cells' links that its strand crosses, with weights from the grid's geometry, so energy per unit length of strand
compares directly between directions. The crowd is round 1's: the same two coils (one stiff, one stretchy), one shared
link turn, a held quark of two full strands and one odd strand, relaxed by gradient flow inside a frozen edge
(`grain.py`).

**3. Which way strands run (K1).** Per unit length, a held quark costs least down an axis (15.726), more down a face
diagonal (15.780) and most down the body diagonal (15.803), at cell size 0.5. The extra cost of the body diagonal over
the axis grows with the cell: 0.034, 0.077 and 0.214 at cell sizes 0.35, 0.5 and 0.7 (panel 3).

**4. Where the row points (K2, K3; panel 2).** Turning the row through twelve starting angles and relaxing each:

- **Down an axis**, the row settles at 45° or 135° to the axes: two places. Pointing along an axis costs 0.008 more.
  At the coarsest cell (0.7) the best direction moves near the axes instead, about 14° off, which the grid's mirrors
  copy to four directions. Two or four, never three.
- **Down a face diagonal**, the grid has only a two-fold turn; the row prefers about 45° and 135°: two again.
- **Down the body diagonal**, the row settles at 30°, 90° or 150° (or 0°, 60°, 120° at cell 0.7): three, as the
  three-fold turn promises. But the pin is tiny: 0.0000236, under a three-hundredth of the axis grid's (K4).

**5. Why three never wins (K5).** A quark running along the body diagonal pays 0.077 per unit length to gain a
three-way pin worth 0.0000236: over three thousand times more cost than pin. So the cheapest held quark runs down an
axis with a two-way choice. The cells break the free angle of 2D, but into the wrong number.

**6. The clock hands (worked by hand, not a check).** Even on the body diagonal, the three places don't carry the
clock-hand rule round 2 asked for. Turning the row by a third of a turn moves each strand to the next place; the stiff
coil, which winds twice in all, picks up a phase ω² = e^(4πi/3) per place, and the stretchy coil, which winds three
times, picks up none. The three hands' product is then ω⁶ = 1 whatever the arrangement, so the "sum to zero" holds
automatically and selects nothing. And this turn moves the places; it is not the turn round 2 needs, which advances
all three slots by a third at once and leaves them where they are.

## What it means

- **A bound:** the cell grid alone doesn't give quark colour. It pins the row, but to two directions where strands
  prefer to run, and its three-fold direction is too costly and too weak to be chosen.
- **What's left from round 2's list:** the triplet's joined ends and the full twist of three strands (a single number on
  the moving dial, so it acts on every place at once). Neither is tried here.
- **Binding** (the 15 states held together) is still untested. Round 1 saw the odd strand's cost rise with distance
  (about 0.14 per unit), a hint worth rechecking in 3D.

## Forced fit

- **Tuned:** Round 1's coil stiffnesses (λ = 8 and 1/4), link turns and odd-strand winding, chosen there to stand for a
  quark; the row's half-spacing 1.8.
- **Against:** Three colours as three distinct places.
- **Where it broke:** Strands prefer the grid axis, where the row has two places (K2, K5); three appear only along the
  body diagonal, which is never chosen.

## Assumptions

- The two-coil lattice crowd of 4.4.29.10–11 (costs (λ/8)(|ψ|² − 1)², λ = 8 and 1/4, one shared link turn, charge
  1), on a cubic grid of cell size h = 0.5 (also 0.35 and 0.7), relaxed by flat gradient flow with no noise or motion.
- Strands straight and infinitely long, fields constant along them, so the 3D grid reduces exactly to a flat grid of
  columns. Bent, helical or finite strands are not tried.
- Frozen edge at radius 15 (in units where the cell is 0.5); energy measured within 16.5. Twelve starting angles, each
  relaxed; the pinned angles are where the relaxations settle, energies to five decimals.
- The cell grid is taken to be cubic. The axioms give local frames, not a cubic grid, so the grid itself is a modeling
  assumption taken from the earlier lattice runs.
- Everything is numerical (`checks.py`, K1–K5, about 75 s); nothing here is in Lean. The clock-hand step (6) is a hand
  calculation.

## Known vs new

- **Known:** Lattices pin vortex arrays and line defects to their symmetry directions (Peierls–Nabarro pinning;
  vortex-lattice orientation locking in superconductors, such as the square-to-hexagonal vortex lattice transitions);
  that a vortex line costs least along some lattice directions is lattice anisotropy, textbook in lattice gauge
  theory. Colour from three places with their own phases is not standard physics.
- **Ours (a negative result, reframing known pinning):** testing the cubic grid as the source of quark colour, and
  finding that the cheapest direction gives two places, the three-fold direction loses by over three thousand times its
  pin, and the clock-hand rule comes out empty.

## Files

- `grain.py`: the reduced flat grid for each strand direction, the energy, the relaxation and one run.
- `checks.py`: checks K1–K5 (about 75 s); writes `results.json` and `checks_output.txt`. Run through
  `python3 tools/run_checks.py`.
- `scan.py`: the full twelve-angle scans and the three cell sizes (about 10 min, by hand); writes `scan_results.json`.
- `figures.py`: draws `figures/c3d1_colour_in_3d.png` from `scan_results.json` plus two fresh relaxations.
