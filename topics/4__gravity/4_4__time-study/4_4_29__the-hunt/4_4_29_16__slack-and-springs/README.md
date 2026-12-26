# Slack and springs: does a net of springs pull, and what does a twisted knot do to it?

**Tree [4.4.29.16-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity)

**The question.** Think of the fabric as springs, and of the coils as pieces that carry spring tension: what does a net like that do? Does it pull, and does a twisted knot drag it around, as in the earlier work on frame dragging (page [4.2.4](../../../4_2_4__gravity-from-theory/README.md))?

**Result.** A plain net of springs doesn't pull: two knots that each draw in slack barely feel each other, as Eshelby found for point defects in 1956. A pull appears in one place only: the loose coil's width, treated as a spring mattress, gives every pair of knots a 1/r² attraction, in proportion to how deep each knot dents it, but only if the coil has no spring of its own. Give it one and the pull is screened to a short range (Yukawa). The held electron's loose coil has one, so its pull is short range, as 4.4.29.5 found. A knot that keeps winding draws the width to zero over a region that grows in step with the slack it holds, the way a horizon grows with mass. And a twisted knot drags a 3D spring net around it in the pattern of frame dragging (Lense–Thirring): the same way along the spin axis, the other way at the equator, falling as 1/r³. That joins page 4.2.4: the slack field supplies the static pull, and 4.2.4's boost of it supplies the drag. One check misses: the drawn-in shape around one knot fits 1/r only to 8%, not the 5% asked.

![A plain spring net doesn't pull; the loose coil's width does; its own spring screens it; a horizon-like region; frame dragging](figures/sp1_slack_springs.png)

## What the checks found

`checks.py` runs K1 to K5 in about 50 s. 9 of 10 pass, and K1a records a miss. The script runs with the research checks, which are started by hand ([CI-COVERAGE.md](../../../../../docs/CI-COVERAGE.md)). K1a is listed in [checks_known_misses.txt](../../../../../tools/checks_known_misses.txt), so the run shows it as MISS and still fails if any other check does.

| | Question | What came out |
|---|---|---|
| K1 | **Rule-it-out:** a plain Hooke spring net (2D triangular, edge held), knots that draw in slack | One knot draws the net in as B/r with radial strands tightening as r^−1.88 (elasticity: r^−2). **Miss (K1a):** the 1/r fit is off by 0.076 (asked 0.05), from lattice scatter far from the knot. Two knots interact by less than 0.5% of one knot's energy at every distance from 4 to 14, with no growth: no pull (Eshelby). |
| K2 | The loose coil as a 3D spring mattress, knots pin its width to zero | With no own spring the dip is a/r + b (a·4π/C₀ = 1.02); two knots attract, E = −A/d + c (A = 28.8 against C₀²/4π = 40.5, the box's images take the rest); the pull scales as the product of the dents (0.48 for a half-depth knot); a knot pushing the width up would repel, but tangles only pull it down. With its own spring k0 the pull is screened: E(14)/E(6) = 0.381, 0.225, 0.082 for k0 = 0, 0.01, 0.05. |
| K3 | A knot that keeps winding | The fully drawn region grows linearly with the slack it holds: R = 0.0641 Q + 0.61 (continuum Q/4π, slope 0.0796). |
| K4 | The rope itself (2D) | The loose coil's dip around a tangle decays over 1.75 at λ = 1/4 (the held electron's value) and 3.19 at 1/16: a screened spring. |
| K5 | A twisted knot in a 3D isotropic spring net (simple cubic, equal nearest and face-diagonal springs) | The local turn falls as r^−3.03 on the axis; the equator turns the other way at −0.58 of the axis value; 45° gives 0.24. Lense–Thirring's 3(J·r̂)r̂ − J gives r^−3, −0.5, +0.25. Doubling the twist doubles the drag. |

## How it joins page 4.2.4 (frame dragging)

Page 4.2.4 boosted Newton's static pull U with the dial's boost and got a drag term 2(1 + γ)U·u/c² whose curl is Lense–Thirring (Gravity Probe B, LAGEOS). It put U in by hand. Here the slack mattress supplies U = C/r from the net, and a twisted knot in an elastic net drags with the same pattern. The scalar mattress alone carries no turn, so the drag needs the net's shear, as K5 has. Taken together: the slack gives the static pull, and twist (or 4.2.4's boost) gives the drag. Whether they come out with the right ratio is not tested.

## What it means for the hunt

- **Plain springs are ruled out as gravity.** The rule-it-out test held: a spring net with knots that draw in slack has no long-range pull.
- **The pull lives in a field with no spring of its own.** The loose coil's width gives 1/r² only when nothing ties it to a fixed rest width. The same split shows up for clocks (4.4.29.18): a shared clock screens, neighbour-only sync reaches far. Gravity's weakness reads as G ∝ 1/(the net's stiffness), as in Sakharov's induced gravity.
- **The electron's loose coil isn't that field.** At λ = 1/4 its pull is screened. A separate, massless mode of the rope would be needed. That is unproven for now (docs/AXIOMS.md, section 4).
- **A horizon-like edge.** A knot that keeps winding draws a region to zero whose radius is linear in what it holds, as the Schwarzschild radius is linear in mass. Only the shape is tested, not any number.
- **A scalar field is not enough.** As the literature check (4.4.29.17) and 4.4.29.18 found, a scalar pull bends no light. Space has to stretch with it.

## Forced fit

- **Tuned:** A loose coil with no spring of its own, chosen so the slack field reaches far.
- **Against:** A long-range 1/r² pull, as Newton's gravity has.
- **Where it broke:** The held electron's loose coil does have a spring (λ = 1/4), so its pull is screened; a plain spring net doesn't pull at all; the misfit test K1a missed by 0.076.

## Assumptions

- K1: 2D triangular net of radius 40, unit springs, edge held, linear elasticity; a knot draws in slack by shortening its six springs' rest length by 0.05.
- K2, K3: 3D cubic box 63³ with a held edge; a knot pins the width to zero over a ball of radius 2; fits avoid the core and the edge. The 1/d fits use the box-corrected model −A/d + c.
- K3: "fully drawn" means width at or below zero; lattice balls are jagged, so R comes in steps.
- K4 uses the 2D rope of 4.4.29.13 on an 81² grid.
- K5: 3D simple cubic net 30³ with nearest and face-diagonal springs of equal stiffness (isotropic for these, Lean `cubic_net_isotropic`), a 3×3×3 core turned by 0.01 rad, edge held. The cube core and the box shift the equator ratio to −0.58.
- All of this is numerical except the identities in Lean below.

## Lean

`lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_16__Springs.lean` (core Lean, no `sorry`): strains compose by the operation (stretch ratios multiply, `stretches_compose`); the coil-spring stiffness formula k = G d⁴/(8 D³ n) from wire twist (`helix_stiffness`); when a cubic net is isotropic (`cubic_net_isotropic`); the dragging pattern's axis and equator values 2 and −1 (`drag_axis`, `drag_equator`).

## Known vs new

- **Known:** point defects in an isotropic solid don't interact at long range (Eshelby 1956); Yukawa screening by an on-site spring; capacitance and Laplace in 3D; a coil spring's stiffness from its wire's twist (Wahl, any spring handbook); frame dragging and Lense–Thirring (1918; Gravity Probe B 2011); Sakharov's induced gravity (1967); Kleinert's world crystal (1987).
- **New (here):** that the rope's loose coil gives a universal 1/r² pull only without its own spring, and that the held electron's coil has one; the linear horizon-like region; and the join with page 4.2.4. These are checks on the suspect, not new physics.

## Files

`checks.py`, `rope2d.py`, `k5_drag.py`, `checks_output.txt`, `results.json`, `figure_data.json`, `figures.py`, `figures/sp1_slack_springs.png`, `SHA256SUMS`. The literature check is on [4.4.29.17](../4_4_29_17__literature/README.md).
