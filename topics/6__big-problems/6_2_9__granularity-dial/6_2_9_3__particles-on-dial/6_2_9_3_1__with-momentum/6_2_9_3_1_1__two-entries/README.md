**Tree [6.2.9.3.1.1-O](../../../../../../docs/TREE.md)** · open · 6 Big open problems › 6.2 Navier–Stokes › 6.2.9 The granularity dial › [6.2.9.3 particles on the dial](../../README.md) › [6.2.9.3.1 with momentum](../README.md) · also at 4.4 (the hunt)

# Two entries from no time direction: does axiom 5 follow?

> Brennan, Dec 3, 2026, 20:38 UTC: "Let's keep hammering away at the law from a purely mathematical approach. No
> picture". At 20:53: "if we've identified something as central and not proven, I think we can just keep working on it
> until we run into an answer." At 21:23: "the guideline is both central and low."

**Folded (Dec 4, 22:42, Brennan: "Fold it in"): axiom 5 is no longer an axiom of its own. Axiom 6 now counts a
frame's tick as one of its turns, and the two-entry, no-loss tick follows from it (rounds 4 and 5). Axiom 6's flag
stays and now carries the clock too ([AXIOMS.md](../../../../../../docs/AXIOMS.md),
[change log](../../../../../../docs/AXIOM-CHANGELOG.md)).**

**Round 5 (Dec 4, 22:30): yes, if a frame's tick counts as a turn of the kind axiom 6 names. A turn by a two-part
value, done twice, is a mix of once and not at all; every two-entry tick does that and no tick reading three or more
entries does (Lean). So "two entries" is axiom 6 applied to the clock, and with round 3 that is all of axiom 5.
Counting the tick as such a turn is a reading, so the flag stays until the maintainer decides.**

**Round 4 (Dec 4, 22:18): the operation alone doesn't force axiom 5, but it forces all of it except one choice: that a
frame reads two entries, its reading and its last step. A three-entry rule built by the operation alone passes every
other test and lets a free frame speed up (Lean). On the way: the pull picks the number system, dual numbers with no
pull, complex while the frames ring, split past the grain's edge.**

**Round 2 (Dec 3, 22:20): "fewest entries" comes down to "every motion of a frame is set by the pull": a three-entry
rule with no time direction always carries a motion the pull doesn't set (Lean).**

**Result (round 1). Mostly yes. If a frame's update has no time direction (a run read backwards obeys the same rule, as C35 makes
time directionless), then reading only the last entry can't hold a sync pull at all, and reading the last two entries
can, but only with the memory dial at μ = 1, no loss (Verlet). All of this is in Lean. So "no time direction" gives
axiom 5's form with x = 2 as the smallest window, and fixes μ = 1.** Two things stay open: why the window isn't three or
more, and the cost: with no loss the frames ring forever and never settle, while particles on the grain moved only
with a small loss (6.2.9.3.1). Axiom 5's flag stays.

## The question

[Axiom 5](../../../../../../docs/AXIOMS.md) says each point's next entry is written from its last x entries, with
x = 2 and a memory dial μ = e^(−γΔt) used so far, chosen because results needed it. The axioms already say time has no
direction (C35: a dial that pushes back gives time no direction, proved in Lean). Does that pick x and μ?

## What was found

1. **One entry can't hold a pull** (`one_entry_undoes`, `one_entry_no_pull`). A one-entry rule a ↦ g(a) with no time
   direction must undo itself: g(g(a)) = a. A linear sync pull a ↦ a − c·a then needs (1 − c)² = 1, so c = 0 (no
   pull) or c = 2 (a flip). Neighbours that tend to agree (axiom 3) pull for real, so one entry is out.
2. **Two entries can, and only without loss** (`two_entry_undoes`, `verlet_undoes`, `undoing_forces_no_loss`). A
   two-entry rule with no time direction satisfies G(a, G(a, b)) = b, where a is the last entry and b the one before.
   The momentum rule a + μ·(a − b) + F(a) does this for every pull F when μ = 1, and for no other μ once F isn't zero.
   checks.py runs a ring of 20 frames 500 steps forward and back: μ = 1 returns to the start, μ = 0.95 doesn't.
3. **The price: no settling** (checks.py C). With μ = 1 the spread of the frames' angles keeps its size over 4000
   steps. Agreement shows up as ringing about the shared value, not as settling into it.
4. **Round 2: three entries are allowed, but carry a motion no pull sets** (`three_entry_conditions`,
   `three_entry_exists`, `three_entry_ghost`, `verlet_still`, `verlet_flip`; Dec 3, 22:20, on the standing direction to
   keep going). No time direction alone doesn't stop at two: a three-entry linear rule a·θ + b·θ_prev + c·θ_prev2 has
   no time direction exactly when c² = 1 and a = −c·b, and such rules exist for any pull b. But every one of them
   carries the motion θ_n = cⁿ whatever its pull: a value that stays put (c = 1) or flips every tick (c = −1). The
   two-entry rule with a pull w has neither, unless w = 0 (no pull) or w = 4 (the flip at the edge of stability).
   Beyond three, standard linear algebra gives the same picture: a rule reading x entries has x independent motions,
   one pull sets one frequency (two motions), and the other x − 2 are motions the pull doesn't set.

5. **Round 3: a steady clock with no pull** (`one_entry_not_steady`, `steady_two_entry`, `steady_forces_no_loss`,
   `verlet_free_steady`, `second_difference_is_pull`, `three_steady_geometric`, `geometric_steady`,
   `three_steady_squares`; Dec 4, 03:25, Brennan: "Yeah, that's what I want"). Ask only this of a frame: with no pull,
   its clock runs steady, its reading changing by the same amount each tick, and any steady rate is allowed (Newton's
   first law, in ticks). One entry can't do it, since the reading alone doesn't tell the rate. A two-entry linear rule
   that does it must be θ + (θ − θ_prev), the Verlet step, so μ = 1 comes out with no other reading, and no time
   direction (C35) comes free (Verlet undoes itself). With a pull, the second difference θ_next − 2θ + θ_prev is the
   pull exactly, so every departure from steady is the pull's. A three-entry rule that keeps steady clocks also runs
   1, c, c², … (steady only if c = 1) or, when c = 1, the squares 0, 1, 4, 9, …: motions no pull set, unless it ignores
   its oldest entry (c = 0, two entries after all). So "every motion is set by the pull" and "a free clock runs steady"
   say the same thing, and the second is about axiom 2's clock alone.

6. **Round 4: from the operation alone** (`TwoEntries.FromOperation`, `TwoEntries.PullSystem`; Dec 4, 22:10, Brennan
   picked axiom 5 next). Rounds 1 to 3 worked with linear rules. This round asks the operation itself, for any rule at
   all, using only that it groups, commutes, has a do-nothing value and an undo (axiom 6).

   ![Round 4: with no pull, steady clocks against a frame that speeds up; with a pull, the number system the pull picks](figures/pullsystem.png)

   *Left: with no pull, a two-entry frame can only run steady (blue, any rate), but a three-entry rule built by the
   operation alone also runs frames that speed up (orange). Right: with a pull w, the step's moving part squares to
   w(w − 4), so the pull picks the number system.*

   - **Fair to zeros makes an update the operation** (`fair_one_entry`, `fair_one_entry_one_rate`). If relabelling
     every reading by composing with c relabels the result the same way (each frame's zero is its own, axiom 2), a
     one-entry update is y ↦ y ∘ a for one built-in a. So one entry gives every frame the same rate: a shared clock rate.
   - **Two entries: one rule, and every run steady** (`steady_forces_verlet`, `verlet_keeps_step`, `verlet_reverses`,
     `verlet_fair`). Ask only that every steady run goes on steadily, at every rate. Then the update must be
     y ∘ (y ⊖ y'), the operation's own Verlet step: no linearity, memory dial or fairness assumed. Since any two
     entries start some steady run, every run of it is steady; it has no time direction and treats every zero alike.
   - **Three entries: the operation doesn't stop them** (`speedup_fair`, `speedup_keeps_steady`, `speedup_reverses`,
     `speedup_runs_faster`, `faster_not_steady`, `squares_on_dial0`). The rule y ∘ (y ⊖ y') ∘ ((y ⊖ y') ⊖ (y' ⊖ y''))
     is built by the operation and its undo alone. It treats every zero alike, keeps every steady run steady, and read
     backwards obeys itself, so every step can be undone. Yet with no pull it runs a frame whose step grows by the same
     d each tick, for any d; on the plain dial, 0, 1, 4, 9, 16, 25. So the operation, axiom 2's own zeros, axiom 6's
     undo and C35's no time direction together don't force axiom 5. Axiom 5 is the same as "a frame reads two
     entries": its reading and its last step, nothing older.
   - **The pull picks the number system** (`moving_squares`, `tick_keeps_area`). With a linear pull w per tick², the
     two-entry step keeps area (no loss) and its moving part squares to w(w − 4) times what it acts on. That is the
     number-system rule ([0.4.4.1](../../../../../0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md)) read
     off the step: square 0 is dual numbers, a steady clock (no pull) or a steady flip (w = 4, the grain's edge,
     `verlet_flip`); negative is complex, frames that ring (0 < w < 4); positive is split, frames that run away
     (w < 0, a push) or flip and run away (w > 4, a pull too strong for the grain). The free clock is the dial-0 member
     of the family, the plain sum a + b. [pullsystem.py](pullsystem.py) checks all of this numerically on dial 1
     (saved output [pullsystem_output.txt](pullsystem_output.txt)).

   What it leaves: the flag stays. The choice is now as small as it can be stated in the operation's terms: **a frame
   carries its reading and its last step, nothing more.** Whether that already follows from what a cell holds (axiom 6:
   turns are multiplications by values of the same kind; a value has two parts, so a frame's turn acts on two
   entries) is the next thing to try; it is a lead, not a proof.

7. **Round 5: do two-part values force two entries?** (`TwoEntries.TwoPart`; Dec 4, 22:27, Brennan: "Yes, test
   that"). The number-systems rule ([0.4.4.1](../../../../../0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md),
   C115) asks one thing of a move u: doing it twice is p·u + q, a mix of once and not at all. That is what makes u a
   value of one of the operation's two-part planes, and the sign of p² + 4q picks the plane. So test each tick.

   ![Round 5: doing a two-entry tick twice stays in its plane; a three-entry tick leaves it](figures/twopart.png)

   *Left: for a two-entry tick, twice is always a mix of once and the start. Right: for the three-entry speed-up,
   starting from the oldest entry, start and once are both 0 in the middle entry but twice isn't, so no mix of them
   can give it.*

   - **Every two-entry tick is a move** (`two_entry_is_move`): (a, b) gives p = a, q = b. With a pull w that is
     p² + 4q = w(w − 4) (`pull_sign`), round 4's plane again.
   - **No tick reading three or four entries is** (`three_entry_not_move`, `four_entry_not_move`,
     `speedup_not_move`), unless it ignores every entry past the second. Start from the oldest entry alone and tick
     twice: the second-newest slot fills, which no mix of once and the start can do. The same start works for any
     window, so this holds beyond four by the same argument (not in Lean). [twopart.py](twopart.py) checks it on 200
     random starts (saved output [twopart_output.txt](twopart_output.txt)).
   - **So the remaining choice is axiom 6's.** Rounds 3 and 4 showed axiom 5 is "a frame reads two entries" plus
     steady free clocks, and that the operation alone doesn't pick two. If a frame's tick is itself a turn of the kind
     axiom 6 names (multiplication by a value of a two-part plane), the tick reads two entries, and round 3 then gives
     the Verlet step with no loss. The steady tick sits in the dual plane, so the frame's turns can't all be complex:
     the pull picks the plane, as in round 4.

   What it leaves: counting a frame's tick as one of axiom 6's turns is a reading, not something axiom 6's words
   already say. If Brennan takes it, axiom 5 stops being an axiom of its own and becomes axiom 6 applied to the clock;
   that is an axiom change and his call. He took it (Dec 4, 22:42, "Fold it in"): axiom 5 is folded into axiom 6.

So "fewest entries" has a plainer reason behind it: **every motion of a frame is set by the pull.** With no time
direction, that gives exactly two entries (Lean for three; linear algebra beyond).

## What it means

Axiom 5's "read the last x entries" is no longer a free patch: "no time direction" forces x ≥ 2 and, at x = 2, μ = 1.
What remains is a reading, not a choice of numbers: **the update reads as few past entries as it can.** With that, x = 2
exactly. Two tensions are now in plain view. Lossy runs (μ < 1), which helped particles move off the grain (6.2.9.3.1)
and anneal kept turns (C78), carry a time direction, so they are forced fits by this test. And axiom 7's derivation
reads axiom 3 as settling to exact agreement (AXIOMS.md, axiom 7), which a lossless update never does; with no time
direction, "tend to agree" has to mean "pulled toward", not "settles at". On the maintainer's approval (Dec 3, 22:05, "Yes,
reword them"), axiom 5's note on [AXIOMS.md](../../../../../../docs/AXIOMS.md) now rests on "fewest entries"; its flag stands. On his "Swap it" (23:57) it now rests on round 2's
reading instead: every motion a frame's update allows is set by the pull. Round 3 shows that reading is the same as
"with no pull, a frame's clock runs steady", a statement about axiom 2's clock; whether axiom 2 already says it is
the maintainer's call.

## Assumptions

- The update reads a fixed window of past entries and is the same at every step (deterministic, as the log is).
- No time direction is read as: every run, read backwards, obeys the same rule (C35's two-way rule is of this kind).
- Section A's pull is linear; section B's pull F is any function of the last entry; values in a commutative ring with
  no zero divisors where a step needs it.
- Checks: a ring of 20 frames with a linear pull, numerically only.
- Round 4: the operation is used only through grouping, commuting, a do-nothing value and an undo, so it holds on any
  dial where 1 + k·a isn't 0; "fair to zeros" reads axiom 2's own zero of turn as relabelling by composition; part F's
  pull is linear in the reading with a fixed tick; pullsystem.py's dial-1 runs are numerical.
- Round 5: ticks are linear on the window; "a two-part turn" means doing it twice is p·(once) + q, as in C115; windows
  of five or more rest on the same one-start argument, not Lean.

## Known vs new

- Known: a 2×2 real matrix generates complex, dual or split numbers by the sign of its discriminant (Harkin and
  Harkin, Math. Magazine 77 (2004) 118); the leapfrog step is stable for ω²Δt² < 4 (standard). Translation-equivariant
  maps on a group are translations (standard).
- Ours (round 4): that the operation and the other axioms leave axiom 5 open (the three-entry rule built by the
  operation, in Lean), that for any rule "every steady rate" pins the two-entry step, and reading the pull's strength
  as the choice of number system.
- Known: a linear recurrence's step (its companion matrix) satisfies no polynomial of lower degree than its window
  (standard linear algebra). Ours (round 5): reading this through C115's rule, so that axiom 5's two entries are axiom
  6's two-part turns applied to the clock.
- Known: time-reversible integrators and the Verlet (leapfrog) step are reversible; one-step reversible maps are
  involutions (standard; Hairer, Lubich and Wanner, *Geometric Numerical Integration*, 2006, ch. V).
- Ours (reframing): reading axiom 5 through C35's "no time direction", the Lean proofs that one entry can't hold a pull
  and that two force μ = 1, and the tension this puts on the lossy runs and on "settling".

## Checks

`python3 tools/run_checks.py` runs [checks.py](checks.py); saved output in [checks_output.txt](checks_output.txt).
Lean: [Lean_6_2_9_3_1_1__TwoEntries.lean](../../../../../../lean-library/FusedAlgebra/Topics/Lean_6_2_9_3_1_1__TwoEntries.lean).

## Sources

- A. A. Harkin, J. B. Harkin, Geometry of generalized complex numbers, Mathematics Magazine 77 (2004) 118.
- E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, Springer 2006, chapter V (symmetric methods).
- L. Verlet, Phys. Rev. 159 (1967) 98, for the step.
- 6.2.9.3.1 (momentum on the clock net), 4.4.23 (C35, the two-way dial) in this repo.
