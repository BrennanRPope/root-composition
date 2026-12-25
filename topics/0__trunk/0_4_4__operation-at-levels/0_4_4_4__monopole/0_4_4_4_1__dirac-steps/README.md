# Dirac's steps: grouping allows magnetic charge only in whole turns (Dec 8, 2026)

**Tree [0.4.4.4.1-S](../../../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.4 The operation at more levels › 0.4.4.4 The monopole test · round 1 of [0.4.4.4](../README.md) · result (C132, C133) and bound (C134) · also at [5.1.1](../../../../5__fields/5_1_1__electromagnetism/README.md) (electromagnetism) · names: [collisions](../../../../../docs/NAMING-COLLISIONS.md)

This page (Dec 8, 2026) chases the Dirac idea, after the monopole page left open whether axiom 7's
grouping could be Dirac's rule that magnetic charge comes in fixed steps.

## The result first

Yes, grouping forces Dirac's steps, and it rules out a uniform charge. But it is not axiom 7's grouping that does it.

- **What does it.** Read a move between two neighbouring records as a turn from one record's frame to the other's
  (axiom 2 gives each record its own zero of turn; axiom 6 multiplies the turns). Then the two ways round a triple,
  (ab)c and a(bc), read the four faces of a small tetrahedron, and they agree exactly when the turn round its closed
  surface is 1. Turns built from frames always do (the Bianchi identity), and turns that group always come from
  frames (a discrete Poincaré lemma). So grouping, frames existing and "no turn left round a closed surface" are one
  statement, and the frame's own zero of turn never shows in a face (C132).
- **What it forces.** A charge q whose flux grain turns a record by w leaves w^q round any surface that encloses it.
  If w has a smallest power N with w^N = 1, grouping allows exactly the charges N divides: Dirac's steps. If the gap
  adds instead of turning (no wrap), only charge 0 groups. A uniform charge groups on smooth space only if it is 0.
  On whole-grain steps the three steps span a tetrahedron of volume det/6, with det any whole number, so a uniform
  charge groups exactly when each smallest tetrahedron holds a whole turn: allowed, not zero, but only down to a
  smallest cell; if the grains keep shrinking the allowed density runs off (C133). The octonion charge is a direction,
  not a turn, so it can't wrap and still needs to be 0.
- **What doesn't.** Axiom 7's "meetings group" is about joining two cells' records (ρ(ρ(a)) = ρ(a), C120), not about
  chaining moves, and the one-line swap J(a, e) = a is a rule about meeting the unit. Neither touches charge: the
  octonions have a unit on both sides and still carry the charge 2e7 (C134).

![The two ways round a triple read the four faces of a tetrahedron](figures/two_ways_round.png)

*(ab)c reads faces 012 and 023; a(bc) reads 123 and 013. They agree exactly when the turn round the closed surface
is 1.*

## The pieces, proved

All in [`Lean_0_4_4_4_1__DiracSteps.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_0_4_4_4_1__DiracSteps.lean),
over any commutative ring (so over fractions), core Lean 4 only.

| piece | theorem | what it says |
|---|---|---|
| grouping is a closed turn of 1 | `groups_iff_closed_one` | with each face's turn invertible, (ab)c = a(bc) ⇔ the closed-surface turn is 1 |
| frames give grouping | `bianchi` | face turns built from link turns between corner frames always group |
| grouping gives frames | `links_from_groups`, `groups_iff_links` | face turns that group come from link turns (links out of corner 0 set to 1) |
| own zero invisible | `face_ignores_own_zero` | re-zeroing a corner's frame changes its links but no face |
| whole turns allowed | `whole_turns_allowed` | if w^N = 1 then every charge that N divides groups |
| only whole turns | `only_whole_turns` | if N is w's smallest such power and w^q = 1, then N divides q |
| half turn | `half_turn_steps` | (−1)^q = 1 ⇔ q is even |
| point charge | `point_charge` | round the charge the turn is w^g; beside it, 1 |
| no wrap | `no_wrap_no_charge` | a gap that adds (e·q = 0, e ≠ 0, no zero divisors) allows only q = 0 |
| uniform, smooth | `uniform_needs_zero` | a gap det × Q that groups on every triple has Q = 0 |
| uniform, grains | `uniform_on_grains` | w^(ρV) = 1 for every whole volume V ⇔ w^ρ = 1 (V counted in smallest tetrahedra, 1/6 of a cell) |
| unit but charged | `oc_unit_but_charged` | the octonion unit works on both sides, yet the gap on (e1, e2, e4) is 2e7 ≠ 0 |

## The pictures

![Grouping holds only at whole turns; with no wrap only at zero](figures/dirac_steps.png)

*How far round a charge the two groupings miss, |1 − exp(i·4πeg)|, against 2eg. It is zero only at whole values of
2eg (eg = 0, ½, 1, 3/2): Dirac's steps. A gap that adds (dashed) is zero only at no charge.*

![A uniform charge on smooth space and on grains](figures/uniform_on_grains.png)

*Left: on smooth space a uniform charge misses by a turn that grows with the volume, so some triple always breaks
grouping. Right: on grains at least one whole turn per cell is needed, so the smallest allowed density, one turn per
cell volume, runs off as the grains shrink.*

![Charges on a lattice of frames](figures/lattice_charges.png)

*A 10³ lattice of random frames. Every cell's closed turn is 1, and the charge each cell holds (its face angles summed
over a full turn) is a whole number: DeGrand and Toussaint's lattice monopoles.*

## Checks

[`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): 22 of 22 pass. Exact Gaussian-fraction
tetrahedra (Bianchi, frames from grouping, the miss at one face equal to the closed turn, the own zero invisible); an
8³ lattice of frames (closed turn 1 everywhere, whole-number charges summing to 0); a point charge by solid angles
(turn 1 only at Dirac's steps, always 1 beside it); whole turns and no wrap exactly; the octonion uniform charge;
whole-grain steps (det takes every whole value, so a whole turn per smallest tetrahedron is exactly what groups); the
unit that doesn't forbid it.

## How we got here (misses kept)

- The monopole page's candidate was that axiom 7's grouping is the quantization. Testing it split "grouping" in two:
  axiom 7 groups record joins, Jackiw's grouping chains moves. The first doesn't reach charge at all, so the candidate
  as written is false (C134). The second does, and that is the result.
- A fixed multiplication table can't do it. Its gap is the same at every triple, so it can carry only a uniform
  charge (the octonions, C129), never a point charge, whose gap depends on where the triple sits (check C4). Dirac's
  steps need moves that change from place to place: frames and link turns.
- The fraction wrinkle. With the axioms read over fractions (C123), a turn with Gaussian-fraction parts has finite order
  only at ±1 and ±i (Niven's theorem, borrowed; check D4). So on exact fractions a flux grain can turn a record by a
  quarter, a half or a whole turn, or charge can't group at all. Dirac's steps for an arbitrary coupling appear only
  in the real-number limit. Kept as open, not hidden.
- A lead from the monopole thread: on whole-grain steps a uniform charge need not be zero, only a whole step per
  smallest tetrahedron, and the octonion charge, a direction, can't wrap. Checked and it holds (check E4, with
  `uniform_on_grains` read with V counted in sixths of a cell). It fits the project's grainy-space view (space is grainy
  underneath) as long as the grains have a smallest size.

## Bounds

- Axiom 7 (either reading, or the one-line J(a, e) = a) does not force or forbid magnetic charge (C134).
- The result needs moves to be frame-to-frame turns. That is a reading of axioms 2 and 6, not proved from them.
- exp(ieΦ) as the turn a flux gives a charge is borrowed physics; the whole-number arithmetic is ours to prove and is.

## Open

- **Fractions and the coupling.** On exact fractions only quarter and half turns per grain have finite order. Does a
  finite, fraction-only world force the coupling eg into steps of ¼ (the Gaussian units), and is that a real
  constraint or an artefact of choosing Gaussian fractions? Novelty unsure.
- Whether "a move is a turn between two records' frames" can be derived from the axioms instead of read into them.
- Whether the grain splitting in `uniform_on_grains` meets the project's grainy-space picture: a uniform charge survives
  only down to a smallest cell.

## Assumptions

- Lean theorems hold over any commutative ring; `only_whole_turns` takes N as w's smallest power with w^N = 1;
  `no_wrap_no_charge` takes a ring with no zero divisors; `groups_iff_closed_one` takes each face turn invertible.
- Modelling reading (flagged): a move between neighbouring records is the turn from one frame to the other, and the
  two groupings read faces 012, 023 and 123, 013 of a tetrahedron, as in Jackiw's 3-cocycle. Not derived.
- The lattice and point-charge checks use floats; the tetrahedron, whole-turn and octonion checks are exact.
- Niven's theorem (rational angles with rational cosine) is borrowed; check D4 tests it only up to denominator 60.
- No forced fit: nothing was tuned to make Dirac's steps appear.

## Known vs new

| claim | status | source |
|---|---|---|
| grouping of magnetic translations ⇔ closed-surface turn 1 ⇔ Dirac's steps | known | Jackiw 1985; Grossman 1985; Wu and Zee 1985 |
| charge comes in whole steps for a point monopole | known | Dirac 1931; Wu and Yang 1975 |
| link turns, Bianchi identity, lattice monopoles in whole numbers | known | Wilson 1974; DeGrand and Toussaint 1980 |
| link turns as axiom 2's frame zeros joined by axiom 6 | reframing | ours |
| axiom 7's grouping and J(a, e) = a don't reach charge; the octonions have a unit and a charge | unsure (likely new as stated) | ours, with C120, C129 |
| on exact fractions only quarter and half turns per grain have finite order | known (Niven 1956), reading ours | Niven 1956 |

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt): the 22 checks.
- [`figures.py`](figures.py) → [`figures/`](figures/): the four pictures (our own drawings, matplotlib only).
- [`Lean_0_4_4_4_1__DiracSteps.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_0_4_4_4_1__DiracSteps.lean): the 16 theorems.
