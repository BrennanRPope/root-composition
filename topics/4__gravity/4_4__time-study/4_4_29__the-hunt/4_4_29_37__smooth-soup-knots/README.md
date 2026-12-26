# Knots in a smooth soup: does the operation give a field the tension a knot needs to keep its size?

**Tree [4.4.29.37-O](../../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · follows [4.4.29.36.1](../4_4_29_36__vortex-ring/4_4_29_36_1__trefoil/README.md) · also at 5.4 (waves and solitons)

> **Names:** the **soup** is the word for the smooth field at the lowest level, with no grid. A **knot** here is
> a Hopf knot (a *hopfion*): a field of directions in which any two lines of one direction link once. The **stretch
> cost** charges neighbours for disagreeing (axiom 3's sync, written for a smooth field); the **twist cost** charges
> two steps for giving different answers in the two orders. In the literature the twist cost is the **Skyrme term**
> (Faddeev term on a 2-sphere). A **hit rate** and a **tear chance** are this page's names for the two factors of a
> decay rate in the soup picture. See [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md).

*Dec 3, 2026.* On a call, the maintainer put the lattice line on the shelf: "let's go with this approach. for now. and leave
the other approach with the lattice on its, on the shelf for a little while." The approach: particles are knots in a
smooth "quantum soup", they interact only where they are frayed, soup grains grab frayed ends like enzymes, and "the
soup itself needs to have the spring tensions". Two later asks joined the round: what the scientists who thought of
particles as knots got to ("it's okay if things are borrowed as long as we get a full picture by the end"), and
whether radioactive decay could be soup hits tearing a knot, with the hit rate telling us how dense the soup is and how
thick its threads are. These hunches are logged in [INTUITIONS.md](../../../../../docs/INTUITIONS.md). Nothing here
changes an axiom.

Tools: [`knots.py`](knots.py). Runs: [`runs.py`](runs.py) → `runs_*.txt`, `runs_*.json` (four runs, 5 to 35 minutes
each on one core; the saved logs come from an earlier copy of the script with the same columns, so they have no header line; the final fields are large and stay out of git, [`slices.py`](slices.py) cuts them to
[`knot_slices.npz`](knot_slices.npz)). Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt),
**6 of 6 pass** (under a second). Decay scoping: [`decay/decay_scope.py`](decay/decay_scope.py) →
[`decay/decay_scope_output.txt`](decay/decay_scope_output.txt). Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/). Lean: [`Lean_4_4_29_37__TwistCost.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_37__TwistCost.lean).

## Result first

**Yes, in part. Comparing neighbours through the operation gives a smooth field two tensions: a stretch cost, which
is sync, and a twist cost, which is the square of the operation's order gap. With both, a knot holds one size of its
own; with the stretch cost alone it shrinks away.** The twist cost is exactly the Skyrme term that particle physicists
have used since 1961, and it is zero whenever values commute, which is why every ring and knot on the clock net
shrank (4.4.29.36, 4.4.29.36.1). Its strength is a free knob, so the size it sets is a forced fit, and whether the
operation should charge its order gap at all is a new reading, not in the axioms. With finitely many points (axiom 2a), the soup is a
grid, and the result holds as a grid limit: the knot's size stays put as the grid refines ([below](#as-a-grid-limit-dec-15-2026)).

A hot soup's pressure cannot be the push-back: pressure squeezes, so it only shrinks a knot faster. And decay as soup
hits fits well with one hit rate, about 10²¹ per second, but that is the same number as the standard picture of a
particle rattling inside the nucleus, so the data can't tell the two apart, and they don't fix the soup's density or
thread size on their own. Entanglement forming in attoseconds and nuclear decay don't share one clock; both tick at
Planck's constant over their own energy, about five decades apart.

![The knot: two linked lines, held with the twist cost, collapsed without it](figures/fig1_knot.png)

## As a grid limit (Dec 15, 2026)

The points are finitely many (axiom 2a kept "finitely many" on Dec 15; since Dec 17 it comes from 1a, as the points are a collection), so the smooth soup is a limit of grids. Restated that
way, the result holds and gets sharper.

- **The grid spacing is the stretch that balances the two costs.** For fixed lattice data, the page's own energy at
  spacing h is h·S + T/h, with S the stretch sum and T the twist sum. Doubling the spacing doubles the stretch cost
  and halves the twist cost, exactly. So the spacing plays the part of Derrick's dilation, and `derrick_balance` and
  `no_twist_shrinks` apply on every grid with the scale read as h. Proved in Lean over fractions
  (`stretch_cost_scales_with_grid_spacing`, `twist_cost_scales_inverse_with_grid_spacing`,
  `grid_spacing_is_dilation`), and checked to 12 digits on the page's own energy (K1).
- **The knot keeps one size as the grid refines.** In the same box (side 8, k₂ = k₄ = 1), relaxed at five spacings
  from 0.2 down to 0.08, the core radius stays between 1.20 and 1.22 (within 1.5%, about what two different starts at one spacing
  give), and the energy settles toward
  about 279.7, each refinement moving it less, roughly as h² (K2, K3).
- **Without the twist cost it shrinks to the grain on every grid.** At spacings 0.2, 0.133 and 0.1, the knot's core
  falls under two cells and its charge goes to zero (K4). On a grid the shrinking stops only at the grain, where the
  knot unwinds.

What this does not prove: that the grid minimum converges to a smooth minimum as h → 0. That is a Γ-convergence
question, open here; the five spacings are a check, not a proof. The box is held fixed, so its own effect on the
virial balance (about 15%) is the same at every spacing and is not a grid effect.

![Core radius steady over five spacings, energy settling as h² falls, and the knot collapsing without the twist cost](figures/fig5_grid.png)

## The journey

**1. What does the operation charge a smooth field?** Write each cell's value through its lift, u = 1 + k·a (its slope
in y = mx + b). Two neighbouring cells a distance dx apart differ by the element c that the operation needs to carry one
to the other: u(x)·u_c = u(x + dx), so u_c = u⁻¹u(x + dx) ≈ 1 + dx·L, with L = u⁻¹∂u. That L is the step from cell to
cell (in the literature, the Maurer–Cartan current). Sync (axiom 3) wants neighbours to agree, so it charges the size
of the step: **stretch cost = |L|²**. On complex values u = r·e^{iθ} this is (∂ ln r)² + (∂θ)², the clock net's own
cost; on unit quaternions it is the principal chiral model.

**2. What does it charge for twisting?** Take two steps from one point, one along x and one along y, in the two
orders. The operation's lifts give different answers when values don't commute, and the gap is exactly k²·(ab − ba)
([`lift_order_gap_sq`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_37__TwistCost.lean), Lean). Charging
that gap, **twist cost = |[L_x, L_y]|²**, gives a cost with four derivatives in it. This is Skyrme's term, written as a
commutator just as Skyrme wrote it. On real or complex values the gap is zero
([`commuting_no_twist`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_37__TwistCost.lean)), so the
clock net never had it. On quaternion values held to a quarter turn from 1, u = n₁i + n₂j + n₃k with n a unit
direction, the step is L = −(n × ∂n)·(i, j, k), the stretch cost becomes |∂n|², and the twist cost becomes
4·(n·∂_x n × ∂_y n)², which is the Faddeev–Niemi model's term. Holding u to that 2-sphere is a choice borrowed from
Faddeev and Niemi, marked below.

**3. Why the second cost sets a size (Derrick's count).** Blow a field up by a factor s. In 3D a cost with two
derivatives grows like s and a cost with four shrinks like 1/s, so E(s) = s·E₂ + E₄/s has a lowest point at
s² = E₄/E₂, where the two costs are equal. With E₄ = 0 the energy falls all the way to s = 0: no size of its own. The
balance and its tight point are proved in whole numbers
([`derrick_balance`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_37__TwistCost.lean),
[`derrick_equal_iff`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_37__TwistCost.lean),
[`no_twist_shrinks`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_37__TwistCost.lean)).

| Cost | Derivatives | Grows with size as | What it does to a knot |
|---|---|---|---|
| stretch (sync) | 2 | s | pulls it smaller |
| twist (order gap squared) | 4 | 1/s | pushes it larger |
| pressure of a hot soup, P·volume | 0 | s³ | squeezes it smaller |
| a mass-like cost for leaving the vacuum | 0 | s³ | squeezes it smaller |

![Energy against size: stretch alone runs to zero; stretch plus twist has a lowest point; pressure moves it inward](figures/fig3_derrick.png)

**4. The test.** A Hopf knot of charge one on an 80³ periodic grid (spacing 0.1 in units of √(k₄/k₂)), relaxed by
arrested Newton flow, which only ever lowers the energy. The first tries failed, and the failures are kept in the
scratch logs of the round:
- *The energy blew up* (to 6·10⁴): the flow kept steps that raised the energy. Fixed by refusing any such step and
  shortening the next one.
- *The twist force was three times too small:* the textbook formula assumes steps tangent to the sphere, which grid
  differences aren't. Fixed by using the exact gradient of the grid energy, checked against finite differences to six
  digits (checks 1 and 2).
- *A seam at the box edge* from a slowly falling start profile. Fixed with a start that falls off fast.
- *The knot leaked away even with the twist cost on* (charge −0.97 to −0.14 in 100 steps, at every resolution): near
  the centre some neighbours point opposite ways, and the cross-product area misses that, so the knot could untie
  through a gap the grid couldn't see. Fixed with the Berg–Lüscher solid angle of each grid square, which counts every
  way the field wraps the sphere (check 4). After that the charge held at −0.998.
- *A false alarm in the checks:* a random, rough phase field read a twist cost, because a flat triangle of three
  far-apart directions can be read as a half sphere. On a smooth field it reads zero, as it should (check 3); the
  area form is for smooth fields.

**5. What came out.** With the twist cost on, two different starts (core radius 1.15 and 1.54) both settled to the same
knot: energy 279.6, core radius 1.21 to 1.22, charge −0.998 throughout, unchanged over the last thousand steps. With it
off, the same start shrank to a few grid cells in 400 steps and the charge drained away once the core was smaller than
the grid. At the end the stretch and twist costs were 129.9 and 149.7, within 15% of equal; rescaling to make them
exactly equal would save only 0.25% of the energy, less than the grid's own error. Doubling the twist cost should make
the knot √2 larger and its energy √2 higher. It came out 1.35 times larger (core 1.63) and 1.43 times higher (energy
400.9, still falling slowly when stopped at 800 steps): close to √2, with the larger knot pressed by the box.

![Core size and knot count over the relaxation for each run](figures/fig2_size.png)

## What the knot people got to (the literature)

| Line | Furthest point | Main open problem | What we borrow |
|---|---|---|---|
| Kelvin's vortex atoms (1867; Kragh, arXiv:1702.05648) | atoms as knotted vortex rings in the ether; a knot table (Tait) | dropped: no stable ether vortices, no spectra | the picture only |
| Skyrme model (1961) | nucleons as twisted fields; Adkins–Nappi–Witten got masses within about 30% (g_A about 50% low); rational maps (hep-th/9705151); carbon-12 states (Lau–Manton, arXiv:1408.6680); spin ½ from Finkelstein–Rubinstein (hep-th/0210310) | binding energies about 10 times too large (Naya–Sutcliffe, arXiv:1811.02064); fixes add terms (Gillard–Harland–Speight, arXiv:1501.05455; BPS Skyrme) | the twist cost's form, as a commutator squared (Sutcliffe, arXiv:1003.0023) |
| Faddeev–Niemi knots (hep-th/9610193) | stable knotted solitons computed up to charge 16 (Battye–Sutcliffe, hep-th/9808129, hep-th/9807069; Sutcliffe, arXiv:0705.1468); energy grows as the charge to the ¾ (Vakulenko–Kapitanski bound, not read here) | whether the model comes out of Yang–Mills: not simply (Gies, hep-th/0102026); no particle spectrum | the 2-sphere target, the Hopf start, the solid-angle charge |
| Knots in the lab | hopfions in liquid crystals (Ackerman–Smalyukh, arXiv:1704.08196) and magnets (Kent et al. 2021); knotted light (Kedia et al., arXiv:1310.3321); condensate knots (Hall et al., arXiv:1512.08981); water vortex knots untie in about half a second (Kleckner–Irvine, arXiv:1302.0342) | lasting knots need a stiff small-scale cost or a boundary; free fluid knots untie | evidence that the shape is physical |
| Particle-zoo knot models | braids for the Standard Model (Bilson-Thompson, hep-ph/0503213); glueballs as tight knots (Buniy–Kephart, hep-ph/0209339) | no dynamics behind the assignments | nothing yet |

Every line that kept a knot alive did it the way step 3 says: a cost with more derivatives than the stretch cost
(Derrick 1964). The new part here is only where that cost comes from: the operation's order gap.

**Could pressure do it instead?** the question was whether the soup's grains, "moving around a lot... they're hot... like a
temperature that has pressure", could push back. No: pressure times volume grows as s³, so it squeezes, and the table
above shows it can only move the size inward. The literature search found no paper in which thermal pressure holds a
soliton up; temperature tends to shorten lifetimes instead (Wild et al., arXiv:1705.01719).

## Decay as soup hits (light scoping)

the picture: grains hit a knot at random spots, and a hit sometimes tears off a piece. Then **decay rate = hit
rate × tear chance**. Labels: unproven (borrowed whole), adapted (borrowed and bent to fit), partly derived, derived.

![One hit rate fits 30 decades of alpha decay; the clocks of entanglement and decay are five decades apart](figures/fig4_decay.png)

- **One hit rate fits** (adapted). Sixteen even-even alpha emitters, half-lives from 10⁻⁷ s to 10²³ s, fit with one
  hit rate of 10^21.2 per second and a tear chance shaped by the Coulomb barrier (Gamow 1928), scatter 0.25 decades,
  worst 0.87. The tear chance carries all 30 decades; the hit rate is one number. The tear chance's shape is
  **unproven** here: it is Gamow's tunnelling factor, not derived from the operation, and its one radius (1.16 fm per
  A^⅓) was fitted.
- **The data can't tell outside hits from inside rattling** (derived, from the fit). The standard picture has the alpha
  bounce inside the nucleus, about v/2R ≈ 10^20.9 per second. The fitted 10^21.2 sits on top of it. A soup reading
  works as well as the textbook one, but the decay data alone don't prefer it.
- **What the hit rate fixes** (unproven). If the hits come from outside, hit rate = density × target area × speed.
  Only that product is fixed. With hitters at light speed and the nucleus's own area as the target (R ≈ 8.8 fm), the
  grains must be at least 2·10⁻⁵ per fm³, no more than about 35 fm apart. Slower hitters need a denser soup. The thread
  size is not fixed separately: it trades against the density.
- **The fastest decays push the hit rate up** (partly derived). Strong decays near 10⁻²³ s need a hit rate of at least
  10²³ per second with a tear chance near one, so one soup hit rate for everything doesn't work: it would have to rise
  with the energy.
- **One clock?** (derived, from the numbers). Entanglement forming in about 232 attoseconds (a simulation of helium
  photoionisation from TU Wien, not a measurement) matches an energy of about 2.8 eV by ħ/t. The fitted nuclear hit
  period, 6·10⁻²² s, matches about 1.1 MeV. They are five decades apart. Both follow the same rule, time ≈ ħ/energy,
  which is ordinary quantum mechanics, so they share a rule, not a speed. A single soup clock would have to scale with
  the local energy.

## What it tells us

- The operation already holds the stiff small-scale cost a lasting knot needs, if its order gap is charged; it is
  absent exactly where values commute, which explains the earlier collapses with one stroke.
- The size it sets is √(k₄/k₂) times a pure number, so the theory gives the knot's shape but not yet its size in
  metres: the ratio k₄/k₂ is the open knob.
- The soup's grains can't hold a knot up by pressure. Whatever they do, it is about
  tearing, not holding.
- Decay is compatible with soup hits but not evidence for them yet. A test that could separate the two: a hit rate
  that depends on the surroundings (soup density), which the inside-rattle picture doesn't have.

## Negative results, kept

- With commuting values (real or complex cells) no knot or ring holds a size, from scaling alone (Lean, and the
  collapse run). This sharpens C101 and C103.
- A hot soup's pressure cannot stop a knot shrinking.
- One soup hit rate can't cover both alpha decay and strong decays; the decay data don't fix grain density and thread
  size separately; attosecond entanglement and nuclear decay don't share one clock.

## Forced fit

- **Tuned:** the twist cost's strength k₄ is free (only the ratio k₄/k₂ matters, and it sets the size); the 2-sphere
  target (u held a quarter turn from 1) is borrowed from Faddeev and Niemi; in the decay fit the tear chance is
  Gamow's shape with a fitted radius and the hit rate is fitted.
- **Against:** a knot with a size of its own; measured alpha half-lives.
- **Where it broke:** nothing in the axioms says to charge the order gap, so the twist cost is a reading added on top;
  without it the knot dies. The decay fit can't separate the soup reading from the textbook one, and fails for strong
  decays with one hit rate.

## Assumptions

- The soup is written on a periodic grid (spacing 0.1 for the first runs, 0.2 to 0.08 for the grid-limit check of
  Dec 15; box 8 to 9.6 in units of √(k₄/k₂)); under axiom 2a the grid is the real thing and the smooth field is its
  limit, checked at five spacings but not proved to converge; the box and the grid shift the virial balance by about 15% and the energy by well under 1%, checked only
  by the two-start agreement.
- Values are unit quaternions held to the 2-sphere u = n·(i, j, k) (borrowed), so each cell carries a direction n.
- Only the static energy is minimised (arrested flow); how a knot moves, and the grains, are not modelled.
- The Lean file proves the algebra (the order gap of two lifts, its vanishing for commuting values, the Derrick
  balance in whole numbers); the continuum scaling and the knot's existence are checked numerically, not proved.
- The decay data are measured energies and half-lives (masses and lifetimes), not numbers inferred with another
  theory; the table was read from a summary of arXiv:2004.00964 and agrees with standard values as far as checked.

## Known vs new

- **Known:** the Skyrme term as a squared commutator (Skyrme 1961); the Faddeev–Niemi model and stable hopfions
  (Faddeev–Niemi 1997; Battye–Sutcliffe 1998); Derrick's scaling (Derrick 1964); the Berg–Lüscher lattice charge;
  Gamow's tunnelling factor (1928) and the assault frequency; time ≈ ħ/energy.
- **Reframing:** reading the stretch cost as sync and the twist cost as the operation's order gap, so that the clock
  net's collapses and the Skyrme term are one fact seen from two sides; reading decay as soup hits.
- **Known:** reading the lattice spacing as Derrick's scale (standard in lattice Skyrme and Faddeev–Niemi work).
- **New (as far as we found):** none of the mathematics. The labelled scoping of the soup-hit picture is ours.

## Files

- [`knots.py`](knots.py): the field, the two costs, the solid-angle charge, the flow
- [`runs.py`](runs.py), `runs_*.txt`, `runs_*.json`: the relaxations (the first four, and the grid-limit runs of Dec 15)
- [`slices.py`](slices.py) → [`knot_slices.npz`](knot_slices.npz): cuts of the final fields for the pictures
- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt)
- [`checks_grid.py`](checks_grid.py) → [`checks_grid_output.txt`](checks_grid_output.txt): the grid-limit checks K1 to K4 (Dec 15)
- [`figure_grid.py`](figure_grid.py) → [`figures/fig5_grid.png`](figures/fig5_grid.png)
- [`decay/`](decay/): the decay scoping script, output and fit
- [`figures.py`](figures.py) → [`figures/`](figures/)
