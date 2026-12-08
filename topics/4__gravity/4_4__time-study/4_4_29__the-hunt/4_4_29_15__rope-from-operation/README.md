# What the operation gives the rope, and the coils-on-links picture

**Tree [4.4.29.15-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.5 (spin networks)

> Brennan, Dec 1, 2026, 19:25: "Yes, try it" (the coils-on-links version, from a picture he made with Gemini). 19:35: "I'd like to try to encompass those in the law. and see if we can figure out a way to derive those." (the rope's hand-added pieces). 19:36: once a theorem is proved, "how can that be incorporated into the law, or should it be incorporated in the law? And I do want to be asked if it should be."

**Result.** Two of the rope's three unproven pieces come out of the operation, and one does not. The **link turn** is forced as soon as each point may set its own zero of turn: that is the gauge principle, and it is proved in Lean here. The **second coil** comes from running the operation on quaternions instead of complex numbers. A quaternion is exactly two of the operation's coils, and a turn applied from the left turns both by the same amount: two coils with one shared turn and equal charge, which is the rope's structure. This is proved in Lean too. But the quaternion's width treats the two coils alike, so it gives them **equal stiffness**. With equal stiffness the held electron has no size of its own: it merges into one lump, or it stays wherever it started. Only the rope's two different stiffness values (one coil that pushes, one that pulls) bring it back to one size from any start. So **the stiffness pair stays unproven**. Taken literally, the coils-on-links picture is a miss: coils on the links alone can't hold a tangle, because the flux just spreads out. The picture's other two ideas test out. The three tangles do share arms, which is their stretchy coil. And a stiff-one-way, stretchy-the-other grid splits the three colours into one plus two, so three equal colours need a grid with three equal directions.

![Links alone, the electron's size with and without two stiffnesses, shared arms, and the direction rule](figures/rl1_rope_from_law.png)

## What is the operation now, and what is still unproven

| Piece of the rope | Status | Where it comes from |
|---|---|---|
| The coil at each point (width and turn) | **operation** | the operation at k = i: 1 + i·a = w·e^{iθ} (4.4.28, 4.4.29.4) |
| The turn on every link | **operation** (local clocks, folded in Dec 1) | each point may re-zero its own turn (compose with its own unit element); then comparing neighbours needs a link element that re-zeros at both ends. Lean: `link_covariant`, `no_link_breaks`. Known: Weyl 1929, Wilson 1974. |
| A second coil sharing that turn, with equal charge | **operation** (its quaternion level, 0.4.4) | the operation on quaternions; a turn from the left turns both coils alike. Lean: `left_turn_shared`, `right_turn_opposite`, `shared_turn_keeps_width`. The quaternion level is already part of the operation (0.4.4); the rope uses it because one coil can't hold a knot in 3D and a pair can (4.4.29.6). Known: Hamilton 1843; Cayley–Dickson. |
| Two different stiffness values (8 and 1/4) | **unproven** | the quaternion's width can't tell the coils apart (Lean: `right_j_swaps`, `swap_keeps_width`), so the operation gives one stiffness. C2 and C3 show the electron needs two. |
| The width cost's shape, (w² − 1)² | **unproven** | the standard choice (Ginzburg–Landau). Not tested here. |

A lead, untested: the dial k = i commutes with the first coil and anticommutes with the second (i·j = −j·i). So anything built from the operation's own dial can tell the two coils apart, even though the quaternion's width can't. That is the one place inside the axioms where a stiffness split could come from.

## What the checks found (one-time run, saved)

`checks.py` is run once by hand and its output is saved (Brennan, Dec 1: numerical checks are one-time runs, not CI). All five pass.

| | Question | What came out |
|---|---|---|
| C1 | Coils on the links only: does a tangle hold? | No. A whole turn of flux, seeded tangle-sized (radius 1.3), spreads to radius 11.6 with the box's edge at 15, and its energy falls from 0.34 to 0.006. The result is the same for the compact (Wilson) and non-compact costs, and with the link widths free. |
| C2 | Equal stiffness (the quaternion's one width): does the electron keep one size? | No. At λ = 1/2 the three tangles merge into one (3,3). At λ = 2 and 8 they stay three, but the final size depends on the start: 4.0 from close and 6.3 from far at λ = 8; 5.2 and 6.0 at λ = 2. For (1,1) tangles, one width with λ is the same as equal separate stiffness 2λ (energy difference 0 to rounding). |
| C3 | The rope's two stiffness values? | Yes: back to spread 4.0 from both starts. |
| C4 | The picture's direction rule (links stiff one way, stretchy the other, weights 1.5 and 0.5)? | Each tangle stretches (stretchy core 5.5 by 3.5 against 4.5 by 4.5). The odd strand's three slots split into 0.42, 0, 0, against 0.07, 0, 0 for the same grid without the rule. The electron's turn picks a direction with period 60°. |
| C5 | Do the three tangles share arms? | Yes, through the stretchy coil. At the centre it is 0.18 deep; one tangle's tail there would be 0.74, and three tails multiplied 0.41. The stiff coil is back to 0.99 at the centre: three separate cores. |

## What it means for the hunt

- **The rope is mostly the operation.** Coils, link turns and a shared second coil all come out once two things are allowed: points set their own zero of turn, and the operation runs on quaternions. One thing is still hand-picked: the electron needs one coil that pushes and one that pulls, and the operation doesn't say why.
- **The picture is a lattice gauge theory.** Coils (or turns) on the links between points is how lattice gauge theory (Wilson 1974) and Penrose's spin networks are built. Our rope already carries its turn on the links. With the quaternion law, the link could carry a unit quaternion (SU(2)) instead of a plain turn. That is the spin-network and loop-quantum-gravity structure (4.5.5). It is a lead, not tested.
- **Colour needs three equal directions.** On a square grid, any direction rule splits the three colour slots into one plus two. Three locked, equal colours need three equivalent directions: a triangular grid in 2D, or the triple helix's three strands in 3D. The 3D quark run should test exactly this.
- **Shared arms are real but aren't colour.** The stretchy coil merges into one dip for all three tangles. 4.4.29.11 still found the odd strand's three places to be one state turned, so sharing arms doesn't make colour on its own.

## Brennan's question: should any of this go into the axioms?

Brennan asked to be asked. These are questions for him, not changes made:

1. **Points set their own zero of turn (local turns). Decided, Dec 1, 20:08: folded in.** Brennan: "let's move it to local uh, local turns. And no shared clocks. But a synchronization process that that tends for them to be shared", then "it tends for them to be the same, not shared." So the link turn is now derived from the axioms (local clocks), and the operation states a sync process whose form is still open. [docs/AXIOMS.md](../../../../../docs/AXIOMS.md) has the operation as it now stands; [4.4.29.18](../4_4_29_18__clock-sync/README.md) tests the sync.
2. ~~The operation runs on quaternions.~~ Not a new fold: Brennan pointed out (20:03) that the operation already runs on quaternions. The [law at levels page (0.4.4)](../../../../0__trunk/0_4_4__operation-at-levels/README.md) runs it unchanged on reals, complex numbers, quaternions, matrices and tensors, and finds the half turn (spin ½) there. So the second coil follows from the axioms as it stands, at its quaternion level. What is still thin is the proving: Base's Lean definition is over commuting numbers, 0.4.4's quaternion results are numerical checks, and the two-coil facts here are proved with quaternions written as pairs of coils.

## Assumptions

- 2D grid, 61 × 61, spacing 0.5, edge held fixed. The relaxed, static rope is used throughout.
- C1's link cost is per plaquette, weighted by the product of the four link widths, plus (λ/8)(w² − 1)² per link, with λ from 0.002 to 1 tried in scratch runs. Other link costs weren't tried.
- C2 compares sizes after 10,000 relaxing steps. Size is read on the grid, so spreads come in steps (4.0, 4.5, 5.0, 5.2, 6.0, 6.3), and some runs were still drifting slowly. The point is that the equal-stiffness runs land in different places from different starts, while the rope doesn't.
- C4's slots and turns use pinned cores. The square grid alone splits the slots by 0.07, which is grid rounding; the direction rule gives 0.42.
- Lean proves algebraic identities in any commutative ring, with a conjugation obeying the stated rules. It does not prove anything about the numerical rope.

## Known vs new

- **Known:** the gauge principle (Weyl 1929; Yang and Mills 1954); lattice gauge theory with variables on links (Wilson 1974); quaternions as pairs of complex numbers (Hamilton 1843; Cayley–Dickson); two-component abelian Higgs models and semilocal strings (Vachaspati and Achúcarro 1991); type I attract and type II repel (Abrikosov 1957); pure compact U(1) in 2D has no stable flux lumps; spin networks (Penrose 1971).
- **New (here):** reading the link turn and the second coil as coming from the axioms (local re-zeroing, and the operation on quaternions), and finding that the stiffness pair is the one piece the operation doesn't give. This is an organising result for the suspect, not new mathematics.

## Files

`checks.py`, `checks_output.txt`, `results.json`, `figure_data.json`, `figures.py`, `figures/rl1_rope_from_law.png`, `SHA256SUMS`. The Lean is `lean-library/FusedAlgebra/Topics/Lean_4_4_29_15__RopeFromLaw.lean`; the stability counts from 4.4.29.14 are in `Lean_4_4_29_14__KeptTurns.lean`.
