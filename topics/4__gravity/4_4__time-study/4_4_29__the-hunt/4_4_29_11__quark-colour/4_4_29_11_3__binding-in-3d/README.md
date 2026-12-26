# Colour, round 4: what holds a quark together?

**Tree [4.4.29.11.3-O](../../../../../../docs/TREE.md)** · open · **forced fit** · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../README.md) › [4.4.29.11 quark colour](../README.md) · also at 3.3 (quantum odds)

> **Question (Dec 2, 2026).** Does anything bind the 15 states in 3D?

**Result.** Something does bind, but it's the wrong kind. The odd strand carries a leftover turn between the two
coils. Alone, that turn costs more the bigger the space, without limit, so a quark can never stand alone. An
antiquark's opposite turn pulls it in and the two cancel. But three quarks add their turns
instead of cancelling, so a proton isn't held as a neutral whole. The crowd's binding counts quarks minus antiquarks,
the "hands free" kind round 2 ruled out because it has no neutral three-quark state. And round 1's hint of a string
was short-range: pulling the odd strand out of its quark costs a little at first, then nothing more.

![Panel 1: extra cost of one strand alone as the box grows; a full strand stays flat, an odd strand climbs along the log of the box size close to (pi/2) log, three odd strands climb about nine times as fast. Panel 2: a quark and an antiquark let go 6 apart; the cost falls to almost nothing as they pull together and cancel. Panel 3: pulling one strand out of a held trio; the odd strand's cost rises then levels off by about 8 cells, a full strand settles near 4 cells and levels off too](figures/b3d1_binding_in_3d.png)

## The journey

**1. The question.** The particle list's 15 states ([4.4.29.7](../../4_4_29_7__particle-list/README.md)) are bunches
of strands. Round 1 ([4.4.29.11](../README.md)) held a quark (two full strands and one odd strand) in the flat crowd
and saw the odd strand's cost rise about 0.14 per unit as it was moved, before the box got in the way: maybe a string,
the way quarks are held in physics. Round 3 ([4.4.29.11.2](../4_4_29_11_2__colour-in-3d/README.md)) showed straight
strands in 3D run cheapest along a grid axis, where the 3D grid reduces exactly to a flat square grid. So the 3D
binding test for straight strands is a flat test done carefully: hold strands at chosen places, relax everything else,
and see how the cost changes with distance and with the size of the space.

**2. A miss first.** The first run held each strand by setting its coils to zero at one cell. That doesn't hold the
turn: a quark and antiquark unwound through the field around them and the cost fell below one lone strand's, which is
impossible for two real strands. The fix holds each strand's cell and its four neighbours at their starting values.
A second miss, found while working on round 5: that hold still can't keep a quark and antiquark apart. Their windings
slip off just outside the hold and cancel, and the first version of this page read the windings too close in to see
it, so its "pair cost rising slowly with distance" was the hold, not a binding. Now the windings are read on a loop
beyond the hold (B0), and the quark and antiquark are let go instead of held (B4).

**3. One strand alone (panel 1; B1, B2).** A full strand costs the same in boxes of radius 12 and 18 (6.70135 and
6.70134). An odd strand costs more in every bigger box: its cost climbs with the log of the box size, at 1.31, 1.41,
1.47 per unit log as the box grows, closing on π/2 ≈ 1.571. That is the known cost of a leftover turn between two
coils sharing one link turn: the shared link can soak up the coils' average turn but not their difference. So an odd
strand alone in an endless space costs without limit.

**4. A quark and an antiquark (panel 2; B4).** Let go 6 apart, they pull together and cancel: the cost falls from
10.5 to 0.12 and no winding is left, in boxes of radius 12 and 18. That attraction is a binding. Held apart, the known
continuum answer is a cost rising with the log of the distance at rate π (twice a lone strand's), so pulling them fully
apart costs without limit, though much more gently than a string. That rate is quoted, not checked here, since the
hold can't keep them apart.

**5. Three quarks (panel 1; B3).** Three odd strands' turns add up to three, and the cost grows with the square of the
leftover turn: about nine times a lone strand's rate (8.1 at these sizes, still rising). The hold can't keep the three
in place either: they push each other apart, and the box's frozen edge is what keeps all three turns inside. So three quarks are not
neutral in this crowd; they're three times as "coloured" as one. Only quarks minus antiquarks equal to zero is
neutral.

**6. Is the odd strand tied to its own quark? (panel 3; B5, B6).** Holding the two full strands and pulling the odd
strand out: the cost rises 0.51 over the first 3 units (round 1's slope), then flattens, changing only 0.03 between 8
and 12. No string. For comparison a third full strand settles about 4 cells from the pair (the held electron's
favourite distance) and comes free at a small fixed cost. The cost of a held quark as a whole still grows with the box,
because its odd strand's leftover turn is still there.

## What it means

- **A binding, but abelian.** The crowd confines leftover turns the way charges in a flat world are confined (cost
  growing with the log of distance, the known continuum answer), with neutral meaning quarks minus antiquarks equal zero. Quark plus antiquark is
  held; a proton is not. That is the "places with free hands" candidate in round 2's sorting
  ([4.4.29.11.1](../4_4_29_11_1__colour-rule-out/README.md)), which passes the fractional-charge test but has no
  neutral three-quark state.
- **Rounds 1 to 4 agree.** Colour and binding in this crowd both come from one number per strand (its leftover
  turn), and one number can't give a shared third of a turn. Getting three quarks to cancel needs the turns to add to
  zero in threes, which nothing in the two-coil crowd does.
- **What would change it:** a crowd where leftover turns live in a group with a third-of-a-turn centre (three coils
  with turns tied together, or the full twist of three strands acting on every place at once). Neither is tried.

## Forced fit

- **Tuned:** Round 1's coil stiffnesses (λ = 8 and 1/4), shared link turn and odd-strand winding, chosen there to stand
  for a quark.
- **Against:** Quarks held in threes (a neutral proton) and never alone.
- **Where it broke:** "Never alone" comes out (B2), but three quarks don't cancel (B3); only quark with antiquark does
  (B4), and there is no string (B5).

## Assumptions

- The two-coil lattice crowd of 4.4.29.10–11 (costs (λ/8)(|ψ|² − 1)², λ = 8 and 1/4, one shared link turn, charge
  1), cell h = 0.5, flat gradient relaxation with no noise or motion.
- Straight, endless strands along a grid axis, fields constant along them, so the 3D grid reduces exactly to a flat
  square grid of columns; energies are per unit length. Bent or finite strands are not tried; a finite string could
  close into a loop, which this doesn't test.
- Strands held at chosen places by fixing their wound coils on five cells each; B0 reads each winding on a loop
  1.5 beyond each strand (strands closer than 3 are read together on one loop round the group). The hold adds a fixed cost per strand that cancels in every comparison. It can't hold a
  quark and antiquark apart, so that pair is let go (B4) and its cost at a distance is the known formula, unchecked;
  nor three odd strands, which push apart (B3 counts on the frozen edge to keep their three turns).
- Disk-shaped box of radius 8 to 27 with a frozen edge set by the starting fields; energy measured to 1.5 beyond.
- All numerical (`checks.py`, B0–B6, about 90 s; `scan.py` for the full runs). The rates π/2 and π are the known
  continuum values for this kind of leftover turn, quoted as what the numbers approach, not checked to the end.

## Known vs new

- **Known:** fractional vortices in two-component superconductors with one shared field: a leftover turn between the
  components costs with the log of the system size, and opposite ones bind logarithmically (Babaev 2002; Babaev,
  Faddeev and Niemi 2002); log confinement of charges in a flat world (2D Coulomb gas, Kosterlitz–Thouless); abelian
  confinement gives only charge-anticharge neutral states (textbook).
- **Ours (a negative result, reframing known physics):** reading the two-coil crowd's binding as the hunt's quark
  binding, and finding that it is abelian: quarks can't be alone, quark–antiquark pairs are held, three quarks aren't,
  and the odd strand has no string to its own quark. This ties round 1's charge, round 2's sorting and round 3's grain
  into one statement: one leftover number per strand can't make colour.

## Files

- `grain.py`: the flat grid for a strand direction, the energy and its relaxation (copied from 4.4.29.11.2).
- `binding.py`: holding strands in place, reading windings back, and the configurations.
- `checks.py`: checks B0–B6 (about 90 s); writes `results.json` and `checks_output.txt`. Run through
  `python3 tools/run_checks.py`.
- `scan.py`: the full runs, more box sizes and distances (about 10 min, by hand); writes `scan_results.json`.
- `let_go.py`: the quark and antiquark let go, cost against relaxation steps (adds to `scan_results.json`).
- `figures.py`: draws `figures/b3d1_binding_in_3d.png` from `scan_results.json`.
