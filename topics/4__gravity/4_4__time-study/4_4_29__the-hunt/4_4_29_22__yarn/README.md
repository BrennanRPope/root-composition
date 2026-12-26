# Twist and writhe: when does a twisted rope have to coil?

**Tree [4.4.29.22-S](../../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 2.2 (shapes)

> **Question (Dec 1, 2026).** What do yarn's twist and writhe, Lk = Tw + Wr, say about the rope: a stiff coil and a loose coil, and a black hole as a tangle reeling in slack? The whirl page (4.4.29.19) found the rope's charge is its linking count, which no whirl can change. Since the frame was added the same day, each point carries a whole frame, so a rope's twist is its frames turning about it and its bending is its frames turning across it.

**Result. A rope whose frames sync charges bending and twist alike (B = C), so a closed rope holds one turn of twist as a flat ring and must coil once it holds two.** The threshold is Michell's (1889) √3 · B/C, here √3 = 1.73, which the checks reproduce to 0.2% and which moves when B/C is changed by hand, so the test can tell. As the rope coils, twist turns into writhe and their sum, the linking count, never changes: 1.97 + 0.03 = 2, 2.48 + 0.52 = 3. Lean proves the counted form of Lk = Tw + Wr, that a curl can be swapped for a full twist without changing the count, and that the count adds when ropes are spliced. So in the hunt's picture, the charge (the held turn) is fixed, and a held turn of two or more can't stay flat: a stiff, twisted coil has to supercoil, the stiff coil and loose coil of the question.

![The flat ring gives way at Lk = √3; the cheapest shapes for held turns 1, 2, 3; twist plus writhe equals the held turn every time](figures/yn1_yarn.png)

## The journey

**1. What frame sync charges a rope for (Y1).** Along a rope, neighbouring frames differ by a small turn. Turning across the rope is bending; turning about it is twist. A sync cost with no preferred axis can only charge for the size of the turn, so it charges bending² + twist², the same per unit: B = C. Checked on five ribbons, from pure bending to pure twist: the cost equals bending² + twist² every time. (A real elastic rod has B/C = 1 + ν with Poisson ratio ν, 1.3 to 1.5 for most materials; frame sync's rope is the ν = 0 case.)

**2. When a flat ring gives way (Y2, panel 1).** Hold a closed ring with Lk full turns of twist. Coiling it out of plane costs bending but lets some twist out. The ring's stiffness against its softest bend falls as Lk grows and crosses zero at Lk = 1.729 (Michell's √3 = 1.732). With B/C set by hand to 1.3 and 0.8 the crossing moves to 2.248 and 1.383, against Michell's 2.252 and 1.386. So the frame-sync rope reproduces the known result, and for B = C a flat ring holds at most √3 turns.

**3. One turn stays flat, two coil (Y3, panels 2 and 3).** The cheapest shape within Michell's first mode: a held turn of 1 stays a flat ring; 2 coils slightly (energy 15.708 → 15.678); 3 coils clearly (31.416 → 29.710). Twist plus writhe is the held turn every time. These shapes are the best within a two-number family, so the energies are upper bounds; the yes or no is exact, because the flat ring is already unstable past √3.

**4. The exact pieces (Lean).** Draw a framed rope flat as a list of events, each a curl of its centre line or a full twist of the ribbon, each sign ±1. Both make the ribbon's two edges cross twice. Proved: twice the linking count is twice twist plus writhe (`Yarn.lk_split`), a curl can be swapped for a full twist of the same sign without changing it (`curl_to_twist`), the swap moves one turn from writhe to twist (`swap_moves_turn`), and the count adds on splicing (`lk_append`), the way the operation adds at k = 0.

## What the checks found (one-time run, saved)

`checks.py` (output in `checks_output.txt`, numbers in `results.json`), all pass:

| test | what it rules out | came out |
|---|---|---|
| Y1 | frame sync charging bending and twist differently | cost = bending² + twist², 5 of 5 |
| Y2 | the frame-sync rope missing Michell's threshold | 1.729 vs √3 = 1.732; moves with B/C |
| Y3 | a held turn of 2 staying flat | 1 flat; 2 and 3 coil; Tw + Wr = Lk |

## What it means

- The charge of a rope (its held turn) is fixed, and the rope's shape is not: one turn stays flat, two or more must supercoil. A loose rope (small B/C) coils sooner; frame sync fixes B/C = 1.
- This gives the hunt's tangles a rule for when a knot must coil, with no number chosen. Whether a supercoiled rope is a heavier particle, or the black hole's "tangle reeling in slack", is untested.

## Assumptions

- The rope is thin, unstretchable and closed, with energy bending² + twist² per unit length (frame sync with no preferred axis). Stretching, self-contact and the net around the rope are left out.
- Y3 searches shapes in Michell's first mode only (two numbers), so energies are upper bounds.
- Lean works with the counted, flat-drawn form of the linking number, not with smooth curves.

## Known vs new

- **Known:** Lk = Tw + Wr (Călugăreanu 1959–61, White 1969, Fuller 1971); the twisted ring's threshold √3 · B/C (Michell 1889; Zajac 1962); the counted ribbon form of the linking number; supercoiling of DNA and cables.
- **Reframing:** bending and twist as frames turning across and about the rope, so frame sync fixes B = C; the held turn as the hunt's charge.
- **New (ours, small):** that the hunt's frame-sync rope sits at ν = 0 and so holds exactly one turn flat. Probably implicit in rod mechanics; not checked.
