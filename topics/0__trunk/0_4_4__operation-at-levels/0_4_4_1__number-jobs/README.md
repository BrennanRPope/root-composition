# Number jobs: the problem's moves pick the number system (Dec 4, 2026)

**Tree [0.4.4.1-S](../../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.4 The operation at more levels · round 1 of [0.4.4](../README.md) · core result (C115) · also at [7.1.4](../../../7__pure-math/7_1_4__clifford/README.md) (Clifford) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

Brennan, Dec 4, on a call: "I wanna look at the numbering systems, the Quaternions and the Octonians and all of that.
And see ... why we'd wanna use a different numbering system. For everything, or if we wanna use a hybrid, where we can
just switch between the different numbering systems at will." Then: "I know that all the different numbering systems
fall out of the theory. We already have that determined. But what I'm curious is what would they all be good for?"
And: "picking the right number system should be pretty much like, ... something that falls out of doing the work. In
other words, like, part of the main workflow." On adding the p-adic, Grassmann, tropical and surreal numbers: "Great.
Yeah, let's add all of those." On core results (15:30): "Number systems are extremely core."

Lean: [`Lean_0_4_4_1__NumberJobs.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_1__NumberJobs.lean)
(20 theorems, no `sorry`). Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **15 of 15
pass** (exact integers). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/).

## The result first

**You don't choose a number system; the problem's moves choose it.** Write down a move u the problem makes twice and
see what doing it twice gives, u² = p·u + q. The sign of Δ = p² + 4q settles the plane the operation runs in
(Lean, `move_complex`, `move_dual`, `move_split`):

- **Δ < 0: complex.** Nothing but zero multiplies to zero, and the wall is one point. Job: clocks, waves, amplitudes.
- **Δ = 0: dual.** Something non-zero squares to zero. Job: rates and derivatives (first order and nothing after).
- **Δ > 0: split.** Two non-zero things multiply to zero, so the wall is a light cone. Job: speed, boosts, the light wall.

![The selection rule](figures/selection_rule.png)

**And you never have to leave home to switch.** The four-part join the theory already built (findings 15 to 19 of
[4.4.20.1](../../../4__gravity/4_4__time-study/4_4_20__grown-helix/4_4_20_1__leaning-helix/README.md): three speed
flips and a mass turn) holds every associative system we use, each as a slice along a different move (Lean,
`split_in_join`, `complex_in_join`, `dual_in_join`, `quaternions_in_join`, `space_i`, `grassmann_in_join`). So the
"hybrid" Brennan asked about is real and exact: one home, many views, and switching systems is looking along another
move. The one system that can't come in is the octonions: no grouped home of any size holds a faithful copy
(Lean, `no_grouped_home`). That is a limit, kept below.

![One home, many slices](figures/one_home.png)

This also answers an open question from the pure-math thread, why the theory has both circular turns (complex) and a
hyperbolic lean (split): they are two different moves in the same home, the mass turn (squares to −1) and a speed flip
(squares to +1).

## Each system's job

What each is for, where our results already use it (credited, not redone), when to switch to it, and its label.
Labels are the repo's: **derived** (proved in Lean from the axioms), **partly derived** (proved in Lean, resting on a
flagged axiom or a hand-built piece), **unproven** (used, not proved here).

| System | Its job | Where we already use it | Switch to it when | Label |
|---|---|---|---|---|
| Reals | amounts and readouts; the order-free slice | every readout; C88 and C96 (the order-free slice is the operation); C23 | you report a number | derived (C01, C88) |
| Complex | clocks, waves, amplitudes | C82 (values are complex, 4.4.29.32); C61 (Feynman's weight at k = i, 4.4.28); C109 (Fourier, 7.2.11); C47 (one complex dial = 1 time + 3 space, 4.5.5.1) | a move done twice turns you round (Δ < 0) | derived (`move_complex`, `complex_in_join`); reading it as a cell's mass turn is C144 |
| Split | speed, boosts, the light wall | C10 (velocity addition, 4.1.1); C114 (the wall is light speed, 4.4.20.1) | a move done twice puts you back (Δ > 0) | derived (`move_split`, `split_in_join`); reading it as a speed flip is C144 |
| Dual | rates, derivatives, first-order change; Galileo at s = 0 | C33 (jets, 7.2.9); the light ray s1 + mt | a move done twice is nothing (Δ = 0) | derived (`move_dual`, `dual_in_join`); reading it as a light ray is C144 |
| Quaternions | spin, turns in 3D, the half turn | `LawNonComm` (0.4.4); the Dirac four-part form (4.4.20.1, findings 16 to 19); 3.2 | moves stop commuting but still group | derived (`quaternions_in_join`); its spin job is a reading (C144) |
| Grassmann | matter that can't share a state (Pauli exclusion); anticommuting rays | new here: two rays in the join, each squares to zero, they anticommute | swapping two moves flips the sign and repeating one kills it | derived (`grassmann_in_join`), new here; the exclusion job is a reading (C144); core since Dec 4, 16:04 (Brennan: "Add Grassmann") |
| Biquaternions | the quaternions with a central i: Pauli matrices, 2×2 complex matrices, Lorentz boosts and turns together | new here: the quaternions plus space's central quarter turn (0.4.4.2) | you need turns and an i that commutes with everything | derived (`biquaternions_in_join`); its boost-and-turn job is a reading (C144); core since Dec 8 (Brennan: "Add both") |
| Vectors | directions in space; their product is dot plus wedge | the space flips s1, s2, s3 (4.4.20.1); C23 | you multiply two directions | derived (`vector_product`, `dot_part`, `wedge_part`); reading them as space's directions is C144; core since Dec 8 |
| Octonions | the operation runs on them and groups two at a time; the last exceptional Jordan home (Albert algebra); outside it, 9 + 1 directions (G3 in 0.4.4) and Hopf invariant one (7.3.1) | 0.4.4 N1; 0.4.4.2 (doubling: they lose grouping because quaternions don't commute) | only two values meet at a time | bound, proved (`no_grouped_home`, `Doubling.oc_alt_left`, `Doubling.oc_not_assoc'`); as cell values they would need axiom 7 loosened |
| Sedenions | extra walls: two values off the wall compose onto it, both at its real level | 0.4.4 N3; 0.4.4.2 | never inside the operation | proved (`Doubling.se_zero_divisor`, `se_zero_divisor_imaginary`) |
| Tropical | the coldest view: sums become max or min | 9.3.2 (Maslov dequantization: ∘ₖ with a + b + 1/k is a semiring at every k); 8.3.4 (Liebig's law of the minimum); 3.4.1 | only the biggest term matters | derived for tropical integers: proved in Lean on 0.4.4.6 (Dec 15, 2026: the operation is a tropical line with its corner at the wall), with valuations in place of Maslov's limit (credit: Maslov, Litvinov) |
| p-adic | graininess and divisibility; values that wrap round | 2.5 §4 (height of the formal group, Lubin–Tate); 1.1.5 (ping-pong valuations) | divisibility by a prime is the question | unproven here; axiom 6 says values don't wrap round, so mod-p values sit outside it |
| Surreal | ordered infinities and infinitesimals | 0.2.3 (rung shape table), 0.3.5 (hyperexponentials in print) | you need sizes beyond every real | unproven, cited only; the dual unit is the operation's cheaper infinitesimal |

## The workflow step

This is one step of the main workflow (CONTRIBUTING.md): **before you calculate, let the moves pick the system.**

1. **Write the moves.** What does the problem do to a state: turn it, boost it, nudge it, swap two things?
2. **Square each.** Do the move twice and write it as p·u + q.
3. **Read Δ = p² + 4q** (for many moves, read the signs of their squares: +1, −1 or 0).
4. **Pick the slice.** Δ < 0 complex, Δ = 0 dual, Δ > 0 split; non-commuting moves that still group, quaternions or the
   whole join; moves that anticommute and square to zero, Grassmann.
5. **If a move fails to group**, you are in octonion territory and outside the operation: say so and stop. If it
   still groups two at a time, the operation runs there on octonions ([0.4.4.2](../0_4_4_2__doubling/README.md)).
6. **Read results back as reals** (the size x² + p·x·y − q·y² multiplies, `psize_mul`, so a readout is just a number).

Worked examples, all from results we already have:

- **Fourier (C109).** The move is "advance a wave by one step"; done twice it turns further round: Δ < 0, complex. That
  is why Fourier's transform needs the complex slice and why waves χ(a) = φ(1 + k·a) turn the operation into a product.
- **Velocity (C10, C114).** The move is "boost"; two equal boosts in a line give back a boost of the same kind with a
  light-cone wall: Δ > 0, split. The light wall is the split plane's zero divisors.
- **Jets (C33).** The move is "step by ε and keep first order"; ε² = k·ε, and at k = 0 it squares to nothing: Δ = 0,
  dual. That is why the jet carries one derivative and no more.
- **Spin and Dirac (4.4.20.1).** Three speed flips (squares +1) and a mass turn (square −1), all anticommuting: no single
  plane holds them, so the whole join (Cl(3,1), real 4×4) is the right home, with the quaternions inside as turns of
  space.

## How we got here

- **First wrong turn: re-deriving.** The first plan was to show each system falling out of the operation again.
  Brennan stopped that: the systems already fall out (0.4.4, C23); the question is what each is *for*. So the page
  credits the existing uses and only proves what was missing: the rule that picks a system and the home that holds them.
- **The rule.** Any plane where a move squares to p·u + q carries the operation with a real dial, grouped and with the
  lift intact (`plane_assoc`, `plane_lift`). The shifted move w = 2u − p squares to Δ (`move_square`), so Δ's sign is
  all that tells the planes apart. This is the classical sorting of two-dimensional algebras; ours is that the
  operation's own lift runs through each, and that it ties to C07's wall split k² = 4d.
- **The hybrid.** Brennan wanted to switch systems at will. The join of 4.4.20.1 turned out to already be that: its
  16 products are all real 4×4 matrices (checked), and each system is a slice along a move inside it.
- **A miss on Grassmann.** The first witness for "the two rays multiply to something non-zero" gave zero: the product
  lives only in one column. A different test value fixed it; the theorem checks the column where the product lives.
- **Octonions stay out.** The operation at k = 1 on octonions fails to group on e1, e2, e4 (by `decide`), so any
  faithful, product-keeping map into a grouped home gives a contradiction. That bounds the hybrid: everything up to the
  quaternions, plus Grassmann, plus their joins, and nothing past them.
- **Tropical, p-adic, surreal.** These do real jobs in pages we have, but nothing here proves them from the axioms.
  They stay labelled unproven until a round does. p-adic looks hardest: axiom 6 says values don't wrap round, and
  mod-p arithmetic does.

## Open

- Prove a tropical slice in Lean (Maslov's semiring at the cold end of the dial, 9.3.2) so it can move to derived. Done on [0.4.4.6](../0_4_4_6__tropical/README.md) (Dec 15, 2026), with valuations in place of the limit.
- The surreal numbers have no route from the operation yet; say so wherever they come up.

## Assumptions

- **Section A** (`plane_*`, `move_*`, `psize_*`) holds over any commutative ring for the plane algebra; the three
  `move_*` theorems are over the integers (the sign test needs an order).
- **Section B** (`*_in_join`, `space_i`) works in 4.4.20.1's join on pairs of Gaussian rationals. As math the join's
  four maps are witnesses, written out by hand and built from fractions, so the slices are derived from axiom 1
  (relabelled Dec 17, 2026, Brennan: "Split it"; until then this said "partly derived"). Reading the slices as
  physics (the mass turn as a cell's mass, the join as space's) rests on flagged axiom 6's reading and on the join not
  yet being derived from the tensor product (3.3.3.3) in Lean: that reading is the separate result *Number systems in
  physics* (C144, page 4.4.20.1), whose Lean file imports this one.
- **Section C** (`oct_not_grouped`, `no_grouped_home`) uses the Cayley–Dickson product on integer octonions with k = 1;
  it shows no faithful copy exists, not that octonions are useless elsewhere.
- That the join's 16 products span all real 4×4 matrices is checked numerically (rank 16), not in Lean.
- The job column cites earlier pages; those pages' own labels stand.

## Known vs new

- **Known:** the sorting of two-dimensional real algebras into complex, dual and split by a discriminant (classical;
  e.g. Kantor and Solodovnikov, *Hypercomplex Numbers*, 1989); Cl(3,1) ≅ M₄(ℝ) (Lounesto, *Clifford Algebras and
  Spinors*, 2001); Frobenius (1878) and Hurwitz (1898) on division and composition algebras; octonions are not
  associative (Cayley 1845, Graves 1843); Maslov dequantization and tropical semirings (Litvinov 2005); p-adic formal
  groups (Lubin and Tate 1965); surreal numbers (Conway 1976).
- **Reframing:** the operation's lift runs unchanged through each plane, and the discriminant sorting is the same split
  as C07's walls.
- **New (as far as we know):** reading "which number system" as a workflow step picked by the problem's moves, with the
  theory's own built join (findings 15 to 19) as the single home holding every system we use, Grassmann included, and
  the octonion bound stated as "no grouped home holds them".

## Files

- [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt): the numeric mirror of the Lean file.
- [`figures.py`](figures.py), [`figures/selection_rule.png`](figures/selection_rule.png),
  [`figures/one_home.png`](figures/one_home.png): our own drawings (matplotlib).
