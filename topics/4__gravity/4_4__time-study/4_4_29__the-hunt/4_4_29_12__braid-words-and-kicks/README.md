# Braid-word orbits of three held tangles, and kicking them out of their happy valley

**Tree [4.4.29.12-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 6.4 (three bodies)

> Brennan, Dec 1, 2026, 18:56: "I'd also like to use the topology that we were using for three body problem like the um words if, if that is something we could do to determine stable orbits of particles". 18:59: "yeah let's take a look at it", on his happy-valley hunch: particles "stay in a happy valley ... something could knock it off of its happy valley and it would then fall apart."

**Result.** The held electron's three tangles do sit in a happy valley, but its edge is energy, not topology. No kick below a sharp edge breaks them, however it is aimed; just above the edge they wander for a long time and then one leaves; well above, they fly apart at once. The braid words don't help pick stable orbits here: the figure-eight (aBAb) dies before the tangles' pull is even a tenth switched on, and the orbits that do close never change order (empty word) and are unstable. And nothing topological locks the electron shut: the bodies that leave are whole tangles, and the edge is only the binding energy, about 3% of the tangles' own energy.

![Figure-eight, its death, what closes instead, and the kick test](figures/bk1_braid_words_and_kicks.png)

## How we set it up

The motion of whole tangles in the field is expensive, so we used the standard shortcut: treat each of 4.4.29.10's three tangles as a point body and let them pull on each other with the pair energy measured there. A Morse curve fits it, V(r) = D[(1 − e^{−a(r − r_e)})² − 1] with D = 0.144, a = 0.50, r_e = 3.745, to within 0.05 at the measured points (check B1). Masses are equal and only set the time unit.

Orbits are named the way the three-body pages [6.4.1](../../../../6__big-problems/6_4_1__three-body/README.md) and [6.4.2](../../../../6__big-problems/6_4_2__three-body-word-formula/README.md) name them, after Montgomery and Li & Liao: each time the three line up, write the letter of the body in the middle, in capitals when it crosses the other way. Our reader gives Newton's figure-eight its known word, aBAb (B1). Starts are Li & Liao's: in a line, outer bodies pushed alike, the middle one twice as hard back.

## What happened

1. **The figure-eight dies (miss, B2).** We took Newton's figure-eight and slowly swapped Newton's pull for the tangles' pull. At 5% the orbit still closes with word aBAb, but two bodies already pass within 0.3 of each other (in Newton's pull, 2.6). By 10% it runs into a head-on meeting and can't be closed. The tangles' pull has no deep pit at short range to whip bodies around each other, which is what the figure-eight needs.
2. **What closes never changes order (B3).** The periodic orbits that do close in the tangles' pull keep the middle body in the middle, so their braid word is empty. Both we refined are unstable (largest Floquet multipliers 9.4 and 1.7). The words label orbits by how bodies swap places, and these bodies don't swap.
3. **The happy valley (B4).** At rest the held electron is an equilateral triangle with energy −0.432. For one body to leave, the other two must be left at best as a bound pair, energy −0.144. So any kick that adds less than 0.288 can never break it: energy alone shuts the valley. We kicked it 120 ways at each strength. Below the edge, none broke. Just above (0.31), 89% broke, but only after a long wander (half of those by t = 480). Well above, all broke within t ≈ 20 to 35.
4. **No topological lock (miss, B5).** The bodies that leave are whole tangles, each still carrying its turn. The total turn count is the one thing no kick can change, but nothing stops the three coming apart. The valley's edge is just the binding energy, 0.43 against about 16 for the three tangles.

## Where this leaves the hunt

the picture holds in one part: a bound cluster sits in a valley with an edge, small kicks wobble it, big kicks break it, and just over the edge it leaks out after a random delay, which is the shape of a decay. That delay is the bridge to the radioactivity run next. What fails is the lock: the electron in this model isn't kept by its topology. Kept is the count of turns, which is how the real electron stays stable (it is the lightest charged thing, so it has nothing to decay into). For our electron to be stable the same way, it would need to be one tangle that can't split, not three held together.

## Forced fit

- **Tuned:** A Morse pull V(r) = D[(1 − e^(−a(r − r_e)))² − 1], D = 0.144, fitted to 4.4.29.10's relaxed pair energies.
- **Against:** The held electron's measured pair energies, so its tangles can move as point bodies.
- **Where it broke:** The fit misses the data by up to 0.05 and its tail runs long; in this pull Newton's figure-eight dies (B2) and nothing locks the three together topologically (B5).

## Assumptions

- Tangles moved as point bodies with a pair pull fitted to 4.4.29.10's relaxed energies (no three-body force, no field radiation, no change of shape while moving). The pair data come from static relaxation, not motion.
- The Morse fit misses the data by up to 0.05 and its tail runs slightly longer than the measured one (the data were zeroed at distance 7).
- Equal masses, flat plane, no noise; kicks are random pushes with zero total momentum; "broken" means a body more than 12 from the centre by t = 2000.
- All results are numerical checks, not proofs.

## Known vs new

- Known: braid words and the figure-eight (Moore 1993; Chenciner & Montgomery 2000; Li & Liao 2017), Morse potentials (Morse 1929), and that three-body clusters above their break-up energy disintegrate after a random delay (Valtonen & Karttunen, *The Three-Body Problem*, 2006). The energy edge for break-up is the standard Hill-type bound.
- New here (small, numerical): in the held electron's pull the figure-eight dies between 5% and 10% of the way from Newton's pull; the closing orbits have empty words; the kick edge of the held electron is 0.288 and nothing topological adds to it.

## Files

- `checks.py`: checks B1–B5, writes `results.json` and `checks_output.txt`. Run through `python3 tools/run_checks.py`.
- `figures.py`: draws `figures/bk1_braid_words_and_kicks.png` from `results.json`.
