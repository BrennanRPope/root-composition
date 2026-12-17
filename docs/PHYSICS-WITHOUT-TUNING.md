# Physics without tuned axioms: what each model could rest on

**What this is.** A ledger of the physics models, the piece each one was tuned with so that known physics comes out,
and the plain principle that could replace that piece, with what it would take. Started Dec 17, 2026, on Brennan's
word: "Let's fix the physics models so they don't use axioms chosen so known physics comes out", and, for how to
report, "I would rather hear constructive criticism. What something is now is not the same as what it could be."
Status: working; nothing here changes an axiom. Parent: [AXIOMS.md](AXIOMS.md) (section 2, section 4, Limits);
the parked physics leads are in [PARKED-LEADS.md](PARKED-LEADS.md).

<p align="center"><img src="physics-without-tuning/tuned_map.png" width="96%" alt="Eleven physics models in rows: what each rests on now and the plain principle it could rest on, green for already resting on a principle or a measured number, amber where a principle is found and the proof is still to do, red for the particle rope with no principle yet"></p>

*Each row is one model. Green rows already rest on a principle or a measured number. Amber rows have a plain principle
in view and a proof still to do. The one red row, the particle rope, has none yet. Redraw with
`python3 docs/physics-without-tuning/tuned_map.py`.*

## The picture in one paragraph

A measured number is honest: c, ħ and G are read off the world, and nothing is lost by saying so. What weakens a
model is a *form* chosen to match a target. The fix is the one the speed ruler already went through (Dec 6, 2026):
velocity addition used to rest on a chosen ruler; once axiom 2c said plainly that no frame can tell it is moving, the
form came out and only c's value stayed a choice of units (Ignatowski 1910, Lévy-Leblond 1976). Each amber row below
is a candidate for the same move: one plain principle in, the form out.

## The ledger

| Model (claim) | Rests on now | What it could become | What it would take | Odds |
|---|---|---|---|---|
| Speeds and the wall (C10, C122) | Axiom 2c, the relativity principle; c measured | Already principled along one line | Boosts in different directions (L3): read "no preferred direction" off axiom 2a's neighbours and build the 3D turns | high |
| Clock rate e^(−U) (4.4.29.23) | The lift: pulls compose by multiplying | Already principled | Nothing new | done |
| ħ and G (C53) | Measured | Measured numbers, stated as such; one ratio between them could become a prediction | A cell count that fixes one ratio (C53's area bound is a start) | low |
| Complex values (C82) | Flagged axioms 6, 7b, 7c, and the quarter turn read from C70 | Complex values from one plain rule, *a pair is read locally*, which is axiom 1b's picture applied to readings | Proved today for every size and kind (below); still to do: rule out plain tallies without axiom 6 | high |
| Two cells as a product; threads (C120, C98) | Flagged axioms 7b and 7c | The product from *a pair is read locally*, so 7b and 7c become results | A Lean route from local reading to C120's statement (every adding record is a mix of products) | medium |
| Space stretches as clocks slow, γ = 1; light bending, Mercury (C69, C80) | The cheapest sync cost that doesn't charge for sliding points, which is general relativity's own assumption | Weak-field gravity derived from frames, with *sliding points is only relabelling* as the principle | The fair half is proved on any finite grid (4.4.29.30). The other half: show loop turns are the only fair cost at lowest order (the Fierz–Pauli uniqueness, now cited) | medium |
| Redshift: energy priced by clock rate (C70) | An unproven coupling of energy to clocks | Redshift from *energy is counted in turns* plus *nothing is lost round a loop* (the repo's append-only log and `loop_invariant`) | Rebuild Bondi's photon cycle (1964; Einstein 1911) on two cells in fractions | medium |
| Every mass pulls the same way (4.4.29.18) | A chosen sign: every mass slows its clock alike | Attraction from *the cheapest state can't decay* (`KeptTurns.cheapest_cannot_decay`), which would make kept turn counts one sign | Show a kept count of the other sign could decay, untested | medium |
| A pull is a meeting (axiom 6, C121) | Flagged reading; a cubic pull and sine sync pass every other rule | Linear pulls from *nothing outruns the wall*: with threads, a nonlinear update would let a far reading send a signal (Gisin 1990; Polchinski 1991) | Rebuild that argument on two cells; it is circular until threads rest on local reading (row 5) and not on axiom 6 | medium |
| One time, three space (C47) | Three requirements held, not derived | A result, once complex values and the wall are | Rows 4 and 1 | follows |
| Particle rope: stiffnesses 8 and 1/4, the loose coil, colour (4.4.29.4 to 4.4.29.14) | Tuned to the particle list | A model whose particle list is an output | A principle fixing the stiffness ratio. One lead: k = i commutes with one coil and anticommutes with the other, so the ratio might be algebra, not a knob. Landau's lowest-order rule gives the width cost's shape (w² − 1)², but not its knob | low |

The odds column orders the work: the most likely first, per Brennan's rule for try lists. Newton's rungs have their
own thread (Law 1 and Galilean frames from axiom 2c on the dual plane; mass is the open rung) and are not repeated
here.

## First step taken: a pair is read locally, and that picks complex values

**The journey.** The repo already had the pieces: C82 argues complex values from flagged axioms 6 and 7 and a quarter
turn read from the clock axioms, then notes that local tomography "comes out" (checked). The parameter counts were
checked only for two cells of two states (EIPi's `two_rebits`, `two_quaterbits`), and the general count was listed as
not proved. Turning the arrow round asks less: start from the plain rule that whatever can be told about a pair can be
told by reading each cell and the one-of-each correlations. That is axiom 1b's picture (from the first, from the
second, or one of each) applied to readings, and it is the counting form of local tomography.

<p align="center"><img src="physics-without-tuning/local_reading.png" width="96%" alt="Left: the parabola n(2 − n) against n, zero at n = 0 (plain tallies) and n = 2 (complex), positive at n = 1 (real), negative at n = 4 (quaternion). Right: bars for two cells of two states each, joint record against products of local reads: 4 and 4, 10 and 9, 16 and 16, 28 and 36"></p>

*Left: the sign of (joint count − product of local counts) for every size at once. Right: the two-state case the repo
already checked. Redraw with `python3 docs/physics-without-tuning/local_reading.py`.*

**The result (Lean, core, integers only; build pending on the Mac).** Let n be the number of fraction parts per
entry: 0 plain tallies, 1 real, 2 complex, 4 quaternion. A d-state cell's self-adjoint values have
d + n·d(d − 1)/2 fraction coordinates. For an x-state cell and a y-state cell,

> joint count − product of local counts = x·y·(x − 1)·(y − 1)·n·(2 − n) / 4

(`EIPi.local_reading_gap`). One argument for every size and every kind: the size factor is positive once both cells
have two states, so the sign is n·(2 − n), a parabola with roots at 0 and 2. Real values always hide a record no
local read sees (`real_hides_record`); quaternion values never have room for all the local reads
(`quaternion_lacks_room`); complex values and plain tallies fit exactly (`complex_reads_exact`,
`tally_reads_exact`). In the operation's words, a pair's normalised counts compose at dial 1 exactly when n is 0 or
2 (`counts_circ`).

**The miss, kept.** Plain tallies pass too. Local reading alone gives "complex or classical", not "complex". What
rules out classical today is that a frame's tick turns through readings that never repeat (complex while frames ring,
C113, C121), and that route goes through axiom 6. So complex values would rest on local reading plus axiom 6's tick,
not on local reading alone. Closing that needs a reason a cell has more than finitely many readings it can turn
between, from axiom 2b's turns without the pull.

**What it changes, if it holds up.** C82 stops needing the quarter turn read from C70 (the energy coupling that is
itself on this ledger), and the flagged axioms 7b and 7c could become results of one unflagged rule. That rule is
single-purpose, finite and free of real numbers.

## Assumptions

- The count of fraction coordinates of a self-adjoint d-by-d value is taken as the size of a cell's record; that
  records are self-adjoint values is the standard reading of states (known), not derived here.
- "Products of local reads" spanning at most K_A·K_B directions, and the joint record needing exactly that many for
  local reading, is the linear-algebra step of local tomography (Hardy 2001), argued, not in Lean.
- Every principle in the "could rest on" column is a candidate, untested unless the row says otherwise. Results from
  outside the repo (Fierz–Pauli, Bondi, Gisin) are unproven here until derived from the repo's own work.

## Known vs new

- Known: local tomography picks complex (and classical) theories among real, complex and quaternionic ones
  (Wootters 1990; Hardy 2001; Masanes and Müller 2011; Chiribella, D'Ariano and Perinotti 2011). The parameter
  counts are standard.
- Reframing: the gap as one identity, x·y·(x − 1)·(y − 1)·n·(2 − n)/4, for every size and kind at once, proved in core
  Lean on integers; reading local reading as axiom 1b applied to readings. We have not found the identity in this
  form in print, but it is a short calculation and may well be known.
- New, unsure: using it to replace flagged axioms 7b and 7c.

## Proposed axiom change, for Brennan's yes (not made)

Replace flagged axioms 7b (meetings group) and 7c (meetings lose nothing) with one plain rule: **a pair is read
locally** (whatever can be told about two cells can be told by reading each one and their one-of-each correlations).
The swap would be made only once Lean shows 7b's and 7c's results (C120) follow from it; until then the axioms stay
as they are.
