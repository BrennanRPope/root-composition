# Colour, round 6: does a bent strand make a string?

**Tree [4.4.29.11.5-O](../../../../../../docs/TREE.md)** · open · **forced fit** · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../README.md) › [4.4.29.11 quark colour](../README.md) · also at 3.3 (quantum odds)

> **Question (Dec 2, 2026).** With bent or looped strands, does a string form? This is a longer, full 3D run.

**Result.** Only in a weak sense. In full 3D a strand can never end, so pulling the red strand away from green and
blue drags out two legs as well as the part you pull. Every bit of red that is apart from its partners pays the same
cost per length as in the flat case of round 5, which rises only like a log of the distance. Summed along the legs,
the total rises about in step with the distance, so it looks like a string, but the string is the red strand itself,
with no separate tube of field. And bending the whole neutral bunch the same way costs even more, so a cost that rises
with distance isn't special to colour here.

![Panel 1: side views across the strands; in 1a the red strand bulges out 6 cells from the green and blue pair, with two sloping legs; in 1b the whole bunch bends out the same way. Panel 2: extra cost against distance pulled; the red points (10, 29, 47 at 2, 4, 6) sit on the line from summing the flat colour cost along the strand, well above the top-of-the-bulge-alone curve; the whole bunch bent costs 7, 27, 64. Panel 3: the flat cost per length of holding red apart from green and blue, levelling off like a log](figures/bs1_bent_strands.png)

## The journey

**1. Why bend a strand.** Rounds 4 and 5 ([4.4.29.11.3](../4_4_29_11_3__binding-in-3d/README.md),
[4.4.29.11.4](../4_4_29_11_4__three-coils/README.md)) used straight, endless strands, so the 3D grid reduced to a flat
one and every cost was per unit length. There, holding a quark apart from its partners cost a log of the distance per
unit length, not a cost per unit distance: no string. In real 3D a quark can't be held apart along its whole endless
length. The question was whether bending changes that.

**2. A full 3D grid (`cube.py`; G0).** Round 5's crowd in three dimensions: three equal coils (λ = 1), one shared link
turn, cell h = 0.5, a box of radius 12 and length 24, repeating along the strands with a frozen rim around them. Its
gradient was worked out by hand and checked against a finite difference (G0, error 4 × 10⁻⁸).

**3. Holding a bent shape.** Rounds 4 and 5 found that fixing a coil's values on a few cells doesn't hold a winding: it
slips off just outside. Here the wound coil is kept at zero on every cell within one cell of the chosen path, a hole
along the strand. A winding can't leave a hole without the turn around the hole changing, so the shape holds. The
holes cost energy of their own, so each run is paired with a reference with the same holes and no winding, and only
the difference is used.

**4. Red pulled out (panel 2; G2).** The red strand runs with green and blue, then bulges out to distance d over a
smooth ramp of length 3, runs along at d for 6, and comes back. The extra cost is 10.4, 28.7 and 47.3 at d = 2, 4, 6: it
keeps rising about in step with the distance, 18.3 then 18.6 for each further 2 cells.

**5. Where that comes from (panels 2 and 3; G1, G3).** Holding a straight red strand at distance x from a straight
green and blue pair costs, per unit length, 1.04, 2.78 and 3.70 at x = 2, 4, 6: rising, but more slowly each time, like
a log (panel 3). Summing that flat cost along the bulge, top and legs by arc length, gives 9.2, 28.9 and 47.8: within
1.2 of every measured value (panel 2, solid line). So nothing extra appears in 3D, no tube of field between the
strands. The top of the bulge alone (dotted) rises like a log, as in rounds 4 and 5; the legs, whose length grows with
d, turn it into a cost rising about in step with d. In the smaller box of the checks, the summed cost is 85% of the
measured one; the rest is small.

**6. The whole bunch bent (panel 2, grey; G4).** Bending red, green and blue together into the same bulge costs 6.8,
27.1 and 64.4: as much or more, though nothing is separated. Its cost per added length of strand grows with how steep
the legs are (about 5 to 8), which isn't studied further. So in this crowd a cost rising with distance comes from
strands being lines that cost more when bent and stretched, colour or not. What colour adds is the log per length.

## What it means

- **No colour string.** The cost of pulling colour apart is the flat log per unit length, summed along whatever stretch
  of strand is apart. A red strand can't escape its partners, since separating any stretch of it costs something and
  separating all of an endless strand costs without limit, but the pull at a distance doesn't become a constant force.
- **A quark is never a point here.** In 3D a strand can't end, so the hunt's quark is a stretch of line, not a particle
  at a place. The string picture of physics, a tube between two point quarks, has nothing to attach to.
- **What would change it:** strands that can end (on something the axioms don't have yet, like a monopole of the
  shared turn), or a crowd whose colours turn into one another (SU(3)) so the field between separated colours is forced
  into a tube. Neither is tried.

## Forced fit

- **Tuned:** Round 5's three equal coils (λ = 1) sharing one link turn, chosen to give colour; the bulge's shape (ramps
  of 3, top of 6).
- **Against:** A string: a cost rising in step with the distance between separated colours, special to colour.
- **Where it broke:** The cost does rise about in step with distance, but only because the pulled-out legs lengthen;
  per unit length it is round 5's log, and bending a neutral bunch costs as much or more.

## Assumptions

- Round 5's crowd: three coils with costs (λ/8)(|ψ|² − 1)², λ = 1 each, one shared link turn of charge 1, link-field cost
  (1/h)(1 − cos) per plaquette; cell h = 0.5; flat gradient relaxation, 3000 steps (references 1000), no noise or motion.
- Box of radius 12 and length 24 (checks: 9 and 18), repeating along the strands, frozen rim; energy measured to 1.5
  beyond the rim. The repeat means the strands are anchored at both ends of the box's length.
- Shapes held by holes (the wound coil at zero within one cell of its path), with the holes' own cost removed by a
  paired reference with no winding. The summed flat cost interpolates the straight-strand costs between the distances
  run (0 to 6).
- The bulge's legs are steep (slope up to 3 at d = 6), so on the grid they run partly as short sideways steps.
- All numerical (`checks.py`, G0–G4, about four minutes on four cores; `scan.py` and `side.py` for the full runs).

## Known vs new

- **Known:** fractional vortices in multicomponent superconductors (Babaev 2002; Babaev, Faddeev and Niemi 2002): a
  fractional vortex line separated from its partners costs a log of the separation per unit length; vortex lines can't
  end in the bulk without a monopole; a bent vortex line costs its tension times its extra length (textbook).
- **Ours (a negative result, reframing known physics):** testing the three-coil crowd's binding with bent strands in
  full 3D, and finding that the pull at a distance is the flat log summed along the separated stretch, with no colour
  string, and that bending a neutral bunch costs as much.

## Files

- `cube.py`: the full 3D grid, the energy and its hand-worked gradient, holes, relaxation, the bulge path, the flat
  separation cost and the summed prediction.
- `checks.py`: checks G0–G4 (about four minutes on four cores); writes `results.json` and `checks_output.txt`. Run
  through `python3 tools/run_checks.py`.
- `scan.py`: red pulled out and the whole bunch bent at d = 0, 2, 4, 6 in the big box (about 20 minutes on four
  cores); writes `scan_results.json`.
- `side.py`: the flat separation cost in the big box (added to `scan_results.json`) and the side views (`snapshots.npz`).
- `figures.py`: draws `figures/bs1_bent_strands.png`.
