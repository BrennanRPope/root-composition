# Tangles that gain and lose threads as they move, sliding or rolling

**Tree [4.4.29.33.3.1.1-O](../../../../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../../../README.md) › [4.4.29.33 the critical point](../../../README.md) › [4.4.29.33.3 old and new](../../README.md) › [4.4.29.33.3.1 the wound turn](../README.md) · also at 6.2 (the granularity dial) · **hand-added rule**

> Brennan, Dec 2, 2026, 20:04 UTC, after the wound-turn test showed that warm kept turns get past the old 12-cell freeze but always meet: "I think we need a way for the tangles to gain and lose threads as they move", then "Test it now", and at 20:04:52, "And they can roll".

**Result. Nothing lasts, and the test needs a hand-added rule. The axioms give threads (a meeting leaves one, it carries no sync, an outside trade breaks it: C98, C95), but a clock net has no records, so nothing in the axioms says which links are threads at a given moment. With the simplest such rule put in by hand (a tangle's core cuts the sync on the 4 links round it), letting threads slide along with the core changes almost nothing: the pairs meet within 1.5 times the baseline's time. Letting them roll (picked up ahead, dropped behind) makes each tangle drag a trail of cut links that holds it back: a pair 16 apart lives 2 to 2.4 times longer, and a pair half the box apart, which met at t ≈ 570, lasts until t ≈ 1 500. But the pull between opposite kept turns isn't touched, so every pair still meets. Cold, threads don't unstick a pair either.**

![Four panels. 1: the rule drawn on a small grid: a dark pierced face with its 4 ring links marked as threads; sliding marks only the current ring, rolling also keeps the ring of the face just behind. 2: distance between the two lines against time for a pair 16 apart at heat 1.0: no threads meet at 50, sliding at 80, rolling at 120. 3: a pair half the box apart at heat 1.0: no threads and sliding fall from 48 to 0 by about 580; rolling falls slowly, about 38 at t = 600 and 25 at t = 1 200, and meets near 1 500. 4: threads per pierced face while the pair lives: sliding about 4 (the ring itself), rolling about 7 to 8 with wander of about 1 (its trail).](figures/st1_swapping_threads.png)

## The journey

**1. Do the axioms already let a tangle gain and lose threads?** Partly. Since this evening threads are a result, not a patch: a meeting beyond local turns leaves a thread, the thread carries no sync, and a trade with an outsider takes it over (C98 on [3.3.3.2](../../../../../../../3__quantum/3_3_3__entanglement/3_3_3_2__threads-from-products/README.md); no sync from C95). So gaining threads at meetings and losing them to outside trades is in the axioms. What isn't there is a way to say it in the clock net used here: that net is classical, it keeps no joint records, so it can't tell which links are tied at a given moment. The part that is used from the axioms is "a thread carries no sync"; the part that says when a link becomes a thread and when it stops is **hand-added**.

**2. The simplest rule, written as tests first (S0).** A tangle's core is a face that a kept turn pierces, in one xy slice. *Gain:* the core meets the 4 links of its face's ring, and each becomes a thread (its sync is cut). *Loss, sliding:* a thread breaks as soon as no core touches it, so the threads move with the core as one block. *Loss, rolling:* like a wheel, a thread picked up at the front stays on while the core is still beside it and is dropped behind, once no core is within one face. Nine small tests pin this down before any run (`test_rules.py`): one core, 4 threads; one step on, sliding still holds 4 and rolling holds the new ring plus the old (7 per core); two more steps and rolling's trail is gone; with threads off, the force is exactly the wound-turn force, and the force is the slope of the cost with threads cut. One of the first tests was wrong (it expected the whole trail gone after two steps, but one old link borders a face beside the core); the test was fixed, not the rule.

**3. Threads off gives back the baseline (S1).** Same settled starts, same seeds, same steps: with no threads the first 100 time units match 4.4.29.33.3.1 row for row, meeting at t = 80.

**4. Cold: still stuck (S2).** With no heat, the pair 16 apart stays exactly 16 apart for 400 time units, sliding or rolling. Cutting the links round a core doesn't free it from the grid.

**5. Sliding: almost no change (S3).** Pair 16 apart: met at 110 (baseline 80) at heat 0.5, 80 (baseline 50) at heat 1.0. Balanced pair 48 apart: 580 (baseline 570). Each tangle carries about 4 threads, its ring, wandering by about half a thread.

**6. Rolling: a drag, not a stop (S4, S5).** Pair 16 apart: met at 180 at heat 0.5 and 120 at heat 1.0, 2.2 and 2.4 times the baseline. The balanced pair is the clearest: at t = 900 it was still 30 apart, so the run went on to t = 3 000; it met at t = 1 500, 2.6 times the baseline. The trail is why: each core sits in a pocket of cut links behind it, about 8 threads per tangle instead of 4 (S6), and the cheapest place for a core is where its sync is already cut, so it is held back. The count settles to a level and wanders by about one, creeping up a little as the pair closes; it never runs away.

**7. A cost of the rule, kept (S7).** Cutting a link drops its cost and mending it adds the cost back at whatever mismatch it has then, so the rule doesn't keep the total. With threads off the total holds to 0.2%; sliding loses 1.9% over 900 time units and rolling 6.2% over 3 000, so the warm net cools a little (heat 0.95 to 0.89 rolling). That doesn't explain the drag: at heat 0.5 the rolling run kept its total to 0.1% and still met 2.2 times later.

## What it means

Taking threads on and shedding them, by the simplest local rule, changes how fast a kept turn moves but not whether its partner reaches it. Rolling is the only version that matters, and it acts as friction. The pull between opposite kept turns comes from the whole net's turns between them, far from the cores, and a rule that only touches the links next to a core can't switch it off. So the warm net still has no lasting kept turn. A tangle that lasts would need something that acts on the far field, or a pair that isn't opposite.

This page changes no axiom and no core result and adds no claim row. The rule is hand-added (unproven until derived), not tuned to any target, so it isn't a forced fit.

## Raw or unproven

No observations are used. The thread rule is hand-added: the axioms give threads and their no-sync property, not which links of a classical net are threads at a given moment.

## Assumptions

- The net, starts, seeds and band measure are those of [4.4.29.33.3.1](../README.md): 96 × 96 × 8 periodic cubic grid, unit clocks, cost 1 − cos per link, unit inertia, lossless leapfrog with step 0.05, a wound pair settled with heavy loss and then given random rates.
- A thread is a link with its sync cut (coupling 0). Threads are updated every 5 steps (0.25 time units) from the cores of every xy slice, thermal ones included. Only xy links can become threads; links along the lines' direction never do.
- Sliding and rolling are the two rules of step 2, exactly as `threads.py` writes them and `test_rules.py` checks them. Other rules (a delay before a thread forms, threads that tie the two partners, threads that sync weakly) are not tried.
- One run per setting, one seed each. The rule does not keep the total cost (S7).
- Nothing here is proved in Lean.

## Known vs new

- **Known:** in the XY model a vortex is drawn to places where couplings are weak or missing (pinning by defects), and a vortex dragging a cloud of changes behind it moves as if under friction; opposite vortex lines attract through the field between them. The thread facts used (no sync; made by meetings, broken by outside trades) are C95 and C98, built on textbook entanglement.
- **Ours (a check, not a new claim):** the test of the working conjecture in this net: sliding thread exchange changes little; rolling acts as friction (2 to 2.6 times longer lives); no version stops an opposite pair meeting.

## Checks

`python3 test_rules.py` runs the rule tests (9 of 9). `python3 thread_runs.py none`, `slide`, `roll` and `long` (about 2, 6, 6 and 6 minutes; the first run of each builds the settled starts, about 70 seconds each, cached in `settled_16.npy` and `settled_48.npy`, which are not committed) write `runs_none.json`, `runs_slide.json`, `runs_roll.json` and `runs_long.json`. `python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_33__critical-point/4_4_29_33_3__old-and-new/4_4_29_33_3_1__wound-turn/4_4_29_33_3_1_1__swapping-threads/checks.py` (a few seconds) reads them with the parent page's runs and writes `checks_output.txt` and `results.json`: 8 of 8 pass. `python3 figure.py` redraws the picture (Pillow only).

## Sources

- C. J. Lobb, D. W. Abraham and M. Tinkham, Phys. Rev. B 27, 150 (1983).
- V. Coffman, J. Kundu and W. K. Wootters, Phys. Rev. A 61, 052306 (2000).
