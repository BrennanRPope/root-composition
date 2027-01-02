# Physics without tuned axioms: what each model could rest on

**What this is.** A ledger of the physics models, the piece each one was tuned with so that known physics comes out,
and the plain principle that could replace that piece, with what it would take. Started Dec 17, 2026, by the
maintainer's decision, so that no physics model rests on an axiom chosen to make known physics come out. Each gap is
reported as what the model could become and what that would take.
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
| Complex values (C82) | Turns as multiplications (axiom 6 until Dec 15, 2026; C119, from 2b), core results 2.14 and 2.15 (axioms 7b and 7c until Dec 18, 2026), and the quarter turn read from C70 | Complex values from one plain rule, *a pair is read locally*, which is axiom 1b's picture applied to readings | Proved today for every size and kind (below); still to do: rule out plain tallies without turns as multiplications | high |
| Two cells as a product; threads (C120, C98) | Axioms 7b and 7c, now core results 2.14 and 2.15 | 7c as the *nothing lost* half of local reading; 7b as *composing systems doesn't depend on order of gathering*, the structure every operational theory assumes | Second step below: local reading does 7c's job but not 7b's (conjugation passes it and fails grouping). The mix-of-products part never needed either | medium for 7c, low for 7b |
| Space stretches as clocks slow, γ = 1; light bending, Mercury (C69, C80) | The cheapest sync cost that doesn't charge for sliding points, which is general relativity's own assumption | Weak-field gravity derived from frames, with *sliding points is only relabelling* as the principle | Both halves proved at first order (4.4.29.30): loop turns are fair on any finite grid, and fairness plus energy and momentum kept leave one field equation, which gives γ = 1 for any still mass (Lean, Dec 17); kept itself now follows from reciprocity (step 7). Still assumed: the five-term list, reciprocity and the still mass's source | medium |
| Redshift: energy priced by clock rate (C70) | An unproven coupling of energy to clocks | Redshift from *energy is counted in turns* plus *nothing is lost round a loop* (the repo's append-only log and `loop_invariant`) | Bondi's photon cycle is proved in Lean on two cells (4.4.29.25, Dec 17): nothing lost round a loop forces the light factor 1/(1 + g), and stacked drops compose by the operation. Still assumed: energy falls like mass (energy has weight) | medium |
| Every mass pulls the same way (4.4.29.18) | A chosen sign: every mass slows its clock alike | Attraction from *the cheapest state can't decay* (`KeptTurns.cheapest_cannot_decay`), which would make kept turn counts one sign | Proved in Lean (4.4.29.18, Dec 17): a pair of negative rest energy leaves no cheapest state, so a cheapest state for every kept count forces mass ≥ 0. Still assumed: one energy floor for every size of world (what "a cheapest state exists" becomes for finite worlds, Lean), the antiparticle's equal mass, energy has weight | medium |
| A pull is a meeting (axiom 6, C121) | Was a flagged reading (unflagged Dec 18); a cubic pull and sine sync pass every other rule | Linear pulls from *nothing outruns the wall*: with threads, a nonlinear update can let a far reading send a signal (Gisin 1990; Polchinski 1991 on the price of keeping the signals out) | Proved, steering included (`OwnZeroTick.steeredNoSignal_iff_noSignal`, eighth step); flag narrowed Dec 18; left flagged: only the pull built from meetings; its three reading rules were derived and taken off Dec 18 (`readingNoSignal_iff_expectedValue`); the build from meetings derived Dec 18 from locality, own zero and no signal on the pair (`OwnZeroTick.pull_is_meeting`), that last built from one shared record (`OwnZeroTick.pull_is_meeting_steered`); flag off Dec 18; derived from 1b, 2b and 3a on every dial (rounds 10 to 12) and moved to the core results as 2.11 (Dec 18); since Dec 29, 2026 it rests on 2b, 2c, 3a and the named reading *a hidden order* | medium |
| One time, three space (C47) | Three requirements held, not derived | A result, once complex values and the wall are | Rows 4 and 1 | follows |
| Particle rope: stiffnesses 8 and 1/4, the loose coil, colour (4.4.29.4 to 4.4.29.14) | Tuned to the particle list | A model whose particle list is an output | A principle fixing the stiffness ratio. One lead: k = i commutes with one coil and anticommutes with the other, so the ratio might be algebra, not a knob. Landau's lowest-order rule gives the width cost's shape (w² − 1)², but not its knob | low |

The odds column orders the work: the most likely first, per the project's rule for try lists. Newton's rungs have their
own thread (Law 1 and Galilean frames from axiom 2c on the dual plane; mass is the open rung) and are not repeated
here.

## First step taken: a pair is read locally, and that picks complex values

**The journey.** The repo already had the pieces: C82 argues complex values from axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15, and a quarter
turn read from the clock axioms, then notes that local tomography "comes out" (checked). The parameter counts were
checked only for two cells of two states (EIPi's `two_rebits`, `two_quaterbits`), and the general count was listed as
not proved. Turning the arrow round asks less: start from the plain rule that whatever can be told about a pair can be
told by reading each cell and the one-of-each correlations. That is axiom 1b's picture (from the first, from the
second, or one of each) applied to readings, and it is the counting form of local tomography.

<p align="center"><img src="physics-without-tuning/local_reading.png" width="96%" alt="Left: the parabola n(2 − n) against n, zero at n = 0 (plain tallies) and n = 2 (complex), positive at n = 1 (real), negative at n = 4 (quaternion). Right: bars for two cells of two states each, joint record against products of local reads: 4 and 4, 10 and 9, 16 and 16, 28 and 36"></p>

*Left: the sign of (joint count − product of local counts) for every size at once. Right: the two-state case the repo
already checked. Redraw with `python3 docs/physics-without-tuning/local_reading.py`.*

**The result (Lean, core, integers only; built Dec 17).** Let n be the number of fraction parts per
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
itself on this ledger). The hope that axioms 7b and 7c, now core results 2.14 and 2.15, would both become results of this one rule did not
hold up; the second step shows what it gives and what it doesn't.

## Second step: what local reading gives back of axioms 7b and 7c

**The journey.** The first step proved the gap's sign for four kinds. The next question (Dec 17) was
this: if local reading stood in for axioms 7b and 7c, now core results 2.14 and 2.15, which of their consequences would come back? The
plan was a Lean route from local reading to C120's product result. Reading the Lean behind C120 first changed the
plan: the product part of C120 (every reading that adds in each cell is a mix of the 2^n products,
`ManyCells.multi_is_mix`) uses neither 7b nor 7c. What 7b and 7c do is narrower: with 2b and 7a they make a cell's
placement in a record the value itself, so the joint is the operation (`OneJointZero.split_both_iff`).

<p align="center"><img src="physics-without-tuning/what_local_reading_gives.png" width="100%" alt="Left: a pair is read locally splits into nothing hidden, which rules out real values, and nothing lost, which is axiom 7c's job and rules out n of 3 or more; a dashed box says axiom 7b is not reached, because conjugation passes both halves and fails grouping. Right: a circle with a cell turning by i upward and its record turning by minus i downward"></p>

*Left: the two halves of local reading and what each reaches. Right: the witness that 7b is left over. Redraw with
`python3 docs/physics-without-tuning/what_local_reading_gives.py`.*

**The result (Lean, core, integers only, built Dec 17).** One argument now covers every whole number n of parts at
once, not just the four kinds: the pair fits its cells' reads exactly only at n = 0 and n = 2
(`EIPi.local_reading_exact_iff`), hides a record only at n = 1 (`local_reading_hides_iff`), and lacks room for every n
from 3 on (`local_reading_lacks_room_iff`). The two earlier cases, `real_hides_record` and `quaternion_lacks_room`,
are now one-line instances of these. So local reading is two single-purpose halves, one for each sign of n·(2 − n):

- **Nothing hidden** (the pair holds no more than its cells' reads fix) rules out real values. No axiom does this job
  today; C82 does it with an argued step and the quarter turn read from C70.
- **Nothing lost** (the pair keeps every product of its cells' reads) rules out n ≥ 3. It is axiom 7c's job, read on
  counts instead of on marks.

**The miss, kept.** Neither half gives grouping (7b). Conjugation, i ↦ −i, multiplies, keeps every value, real and
size, and fits every count, yet fails grouping (`OneJointZero.conj_mult`, `conj_keeps`, `conj_reals_sizes`,
`conj_not_idem`, all proved before today). What 7b really says, for complex cells, is that a record turns the same
way its cells do. Local reading can't see that, because a mirror image has the same counts.

**What 7b could become.** Grouping is the order-free gathering of systems, (A with B) with C the same as A with
(B with C). Every operational theory assumes it as part of what composing means (Hardy 2001; Chiribella, D'Ariano and
Perinotti 2011), so it is a framework assumption rather than one tuned to make known physics come out. It would still
be unproven here. Taking it off the flag list would take a reason, from the operation, that a record and its cells
share one turning sense; C82's shared quarter turn is the closest thing the repo has.

## Third step: where the count of a record comes from

**The journey.** Both steps so far took one thing as given: a d-state cell's record has d + n·d(d − 1)/2 parts, the
count of a self-adjoint d-by-d value with n fraction parts per entry. The maintainer's decision (Dec 17) not to
add *nothing hidden* as an axiom yet set this step: try to get that count from the operation first. Read slowly, the count
makes three separate claims:

1. **Pairs only.** A record has one entry for each state and one for each pair of states, and none for sets of three
   or more.
2. **Backwards is the mirror.** Reading a pair (j, i) is reading (i, j) backwards, which is conjugation.
3. **A state's own entry is its own mirror,** so it keeps only the mirror-fixed part: one part.

**The result (Lean, core, integers only, built Dec 17).** The third claim is now a theorem: a complex or quaternion
value equal to its mirror has no imaginary parts (`EIPi.plane_mirror_fixed_iff`, `quaternion_mirror_fixed_iff`).
The second is the conjugation the repo already has. For the first, the test was to let a record also carry n₃ parts
for each set of three states and ask local reading to choose. One argument covers every whole n₂ and n₃: the pair
fits its cells' reads at every size exactly when (n₂, n₃) is (0, 0), (2, 0) or (6, 6), counts d, d² and d³
(`EIPi.local_reading_with_triples_iff`, `triples_count_is_cube`). Cells of sizes 2 and 2, and 2 and 3, already force
n₂·(n₂ − 2)·(n₂ − 6) = 0.

<p align="center"><img src="physics-without-tuning/which_records_read_locally.png" width="100%" alt="Left: bars for a 2-state cell with a 3-state cell, joint count against products of the cells' counts, for tallies (fits), real (hides), complex (fits), quaternion (no room) and a record with entries for triples (fits, 216 parts). Right: dots showing a record with one entry per state, plus one per pair, plus one per set of three, counts d, d squared and d cubed"></p>

*Left: who reads locally, for a 2-state cell beside a 3-state cell. Right: the three records local reading allows.
Redraw with `python3 docs/physics-without-tuning/which_records_read_locally.py`.*

**The miss, kept.** Local reading doesn't force pairs only. A record with six parts for every set of three states
reads locally just as well as the complex one; its count is d³. This is known from the other side: Hardy (2001) found
that local reading allows counts N^r and picked r = 2 with a separate "simplicity" axiom, and pairs only is Sorkin's
(1994) condition of no third-order interference. So claim 1 is not derived, and the count of a record still rests on
it.

**What claim 1 could become.** The operation joins two things at a time. If an entry in a record is one meeting, and a
meeting is of two, a record has entries for single states and for pairs and none for triples. That reading would
stand where Hardy's simplicity axiom stands, and it comes from the operation's shape, not from a target. It is a
reading, not a theorem: it would need a proof that a meeting of three always splits into meetings of two in the
record, which the operation's grouping suggests but doesn't yet give. If it held, claims 1 to 3 together would give
the count, and local reading would then pick tallies or complex values on its own, real values included out.

## Fourth step: γ = 1 from two plain rules

**The journey.** The ledger had γ = 1 half done: loop turns are fair to sliding points on any grid, but the converse,
that fairness picks the loop-turn equation, was cited from Fierz and Pauli. The first try asked fairness alone to do
it. It doesn't: it leaves a curvature part and a pure trace part free. The second rule needed is that a still mass keeps
its energy and momentum, which is a plain principle and not tuned to anything.

**The result (Lean, core, whole numbers, built Dec 17).** Of the five coefficients of a two-derivative field equation,
fairness ties three (`FairFieldEquation.fair_iff`) and conservation one more (`conserved_iff`), leaving the linearised
Einstein equation. For any still mass, every solution stretches space across a wave as much as it slows clocks
(`gamma_one`), and solutions exist (`gamma_one_witness`). Write-up, figure and assumptions:
[4.4.29.30](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_30__ruler-check/README.md), section "The one
fair field equation".

**What it could become.** The two assumptions left are both checkable here. The five-term list is a finite count that
Lean could do outright. Energy and momentum kept could come from the operation's own "nothing lost" reading (axiom 7c),
which would tie this model to the quantum side's step 2.

## Fifth step: redshift from a loop

**The journey and the result.** The redshift model priced energy by clock rate through a chosen coupling. Bondi's
(1964) loop replaces the choice: send energy up as light, turn it into mass, drop it, turn it back. Proved in core Lean
(`BondiCycle.cycle_closes_iff`, `closing_factor_unique`, `laps_eq`, `stacked_cycle_closes`): the loop keeps energy only
for the light factor 1/(1 + g), any other factor runs away lap by lap, and stacked drops compose by the operation.
Write-up and figure: [4.4.29.25](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_25__budget-price/README.md),
section "Bondi's photon cycle".

**The miss, kept.** The loop needs energy to fall like mass (energy has weight). That stays an assumption, but it is
one plain statement for every kind of energy, not a coupling chosen to fit.

**What it could become.** Energy having weight is the equivalence principle in its oldest form. If the repo's frames
show that a still frame can't tell gravity from acceleration (4.4.29.21's frame sync is the nearest candidate), the
last assumption would be derived too.

## Sixth step: why every mass pulls the same way

**The journey and the result.** The clock-sync model chose that every mass slows its clock the same way, because
opposite offsets repel. The ledger's candidate was the kept-turn rule, a cheapest state can't decay. Proved in core
Lean (`OneSignMass.negative_pair_runs_away`, `pair_energy_nonneg`, `mass_nonneg`): a pair of negative rest energy
can be added without touching any kept count and lowers the energy with no floor, so a cheapest state for every set of
kept counts forces every mass to be at least zero. With the fifth step, energy is what slows clocks, so every mass slows
them the same way. Write-up and figure: [4.4.29.18](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md),
section "Why one sign".

**The miss, kept.** The rule bounds the sign and picks no mass. The chain also leans on a cheapest state existing,
on the antiparticle weighing what the particle does, and on energy having weight.

**What it could become.** The antiparticle's equal mass is the mirror of the third step (reading backwards is
conjugation); a proof that the mirror keeps energy would remove one assumption. The cheapest state's existence could
come from the operation's finite counts (axiom 2a): with finitely many states per kept count, a cheapest one always
exists. Tried the same day (second pass on the page): it does, but only because a finite world runs out of room, and
then a cheapest state exists for either sign (`OneSignMass.packed_world_has_cheapest`); a finite world where pairs
never run out has free pairs (`finite_world_free_pairs`). The sign comes back from *one energy floor for every size of
world* (`uniform_floor_iff`), so that is what the assumption becomes: one job, finite, and known as stability of matter.
Deriving the floor from axiom 3's pull is the next step there. Third pass (Dec 19, 2026): axiom 3c's floor is this
floor for the tick's own pairs (a kink and an antikink in the stretch), one bound for a line of any length exactly
when the pull's strength is at least zero, and the kink and antikink cost the same (`OneSignMass.field_floor_iff`,
`field_pair_mass`); open: these pairs are waves, so whether massive matter is made of them, and energy's weight.

## Seventh step: energy kept, from the cost's shape

**The journey.** The one-job audit below hoped *energy and momentum kept* would come from axiom 7c. It doesn't, and
Lean shows why: a fair field equation sends a slide and no table at all to the same answer
(`FairFieldEquation.fair_forgets_slides`), so the equation is built to forget, and 7c's "nothing lost" is about a
meeting's record, not an equation's divergence. The route that works is the cost itself. A field equation that is the
slope of one cost is reciprocal (what one table does along another equals the reverse), which holds exactly when two
coefficients agree (`reciprocal_iff`). Fair and reciprocal is again the linearised Einstein equation
(`fair_reciprocal_iff`), and every source it can have keeps its energy and momentum (`source_kept`), the linear
Bianchi identity. Write-up and figure: [4.4.29.30](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_30__ruler-check/README.md), section "Energy kept, derived".

**What it could become.** γ = 1 still has seven pieces, but *kept*, a claim about matter, is replaced by
*reciprocal*, a claim about the cost's shape that the frame-sync page already carries. It would be derived outright if
axiom 3's pull is shown to be going downhill on one cost, the same step that would retire axiom 6, now core result 2.11; and it is
Newton's action equals reaction, the Newton work's open rung. Redshift's *kept* (round a loop) is a separate piece
still to do.

## Eighth step: a pull that sends no signal is linear

**The journey.** Axiom 6 reads a pull as a meeting, which makes it linear; rounds 2 and 3 of the own-zero-tick page
showed that every other rule there lets a cubic pull through. The plain principle that rules it out is that a far
reading can't send a signal (Gisin 1990;
Polchinski 1991 on the price of keeping the signals out). Lean now proves the whole-number core of it: a pull sends
no signal, meaning any two collections with the same size and sum keep the same total, exactly when it is a straight
line (`OwnZeroTick.noSignal_iff`), and with no pull at rest it is linear (`noSignal_linear`). One comparison, n beside
zeros against n ones, does every n at once. The cubic pull fails on {2, 0} against {1, 1}, 8 against 2
(`cubic_pull_signals`). Write-up and figure: [4.4.29.32.1.4](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md), section "Round 5".

**The miss, and what it could become.** The argument needs a far reading that can leave a cell in either of two
collections with the same mix (steering; Hughston, Jozsa and Wootters 1993), and that is assumed here. On a plain tally
it fails, since a classical mix splits only one way. Building one steering pair on the product of two cells (C120) with
complex values would make axiom 6's linearity a consequence of *nothing outruns the wall*, so its flag could be
proposed for retirement, with the maintainer's approval.

**Steering built (Dec 17, 2026).** One shared record of two cells, [[1, 0], [0, 1]], read far
away in a flat or a turned frame, leaves this cell in {(1, 0), (0, 1)} or {(1, 1), (1, −1)}, the same mix, with
displacements {c, c} and {c + 1, c − 1} (`OwnZeroTick.readings_turned`). No signal through that one record already
makes the pull a straight line (`steeredNoSignal_iff_noSignal`), and any far frame leaves the near mix unchanged
(`far_reading_keeps_mix`). What is still assumed is three standard reading rules (the update after a far reading, the
displacement as an expected value, each member pulled by its own reading). Axiom 6's flag was narrowed to what is still
unproven on Dec 18, 2026: the straight-line pull is listed as proved, and how a pull is
built from meetings stays flagged with the three reading rules ([AXIOMS.md](AXIOMS.md), [change log](AXIOM-CHANGELOG.md)).

**The reading rules derived (Dec 18, 2026).** All three now follow from plainer starting points, in
core Lean and free of choice. Each member pulled by its own reading follows from totals adding over side picks
(`OwnZeroTick.sidePicks_member_by_member`); the update after a far reading follows from records adding up and a far
reading touching only the far cell (`far_update_is_contraction`); and the displacement as an expected value follows
from no signalling itself, through the parallelogram law (`readingNoSignal_iff_expectedValue`; a quartic reading
signals). What these rest on is smaller: the mix as all a reading here can see, locality on unlinked records, and no
signalling as a principle. The rules came off axiom 6's flag the same day, so only the
pull's build from meetings stays flagged ([own-zero tick, round 7](../topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md)).

**The pull built from meetings (Dec 18, 2026).** The last flagged piece follows too, in core Lean and
free of choice: a pull that reads only the cell and its neighbours, keeps the frame's own zero (axiom 2) and sends no
signal on the pair of differences is the frame's rest plus a whole-number meeting of the two differences
(`OwnZeroTick.pull_is_meeting`); favouring neither neighbour makes it n times their sum. Each principle does one job:
own zero rules out an on-site spring, no signal on the pair rules out the cross term (l − x)(r − x), which passes every
rule taken one at a time. Round 12 below checks every dial.

**No signal on the pair from a shared record (Dec 18, 2026).** Round 9 builds round 8's
one assumed principle the way round 6 built the single case: one shared record of the two neighbours and a far cell,
read in the flat far frame or in one that joins the ++ and −− values, gives every midpoint, which is all of no signal
on the pair (`OwnZeroTick.steeredPairNoSignal_iff_pairNoSignal`, `pull_is_meeting_steered`). Miss kept: frames that
steer one neighbour at a time let the cross term through; only a frame that ties the two together catches it. Axiom 6's
flag came off the same day; it is still listed as an axiom because no signalling
is not yet among the axioms.

**No signalling from locality (Dec 18, 2026, round 10).** A tick worked out from the cell's own record, which a far
reading leaves unchanged (locality, axiom 3a), and counted member by member over the far frame (axiom 1b), gives one
total in every far frame, which is the no signalling rounds 6 and 9 used (`OwnZeroTick.localTick_iff_noSignal`,
`pull_is_meeting_local`). So the pull rests on own zero, locality and additivity. Miss kept: locality read on the
members instead of the record gets nothing, since the members differ by frame. Still open: round 7's rule 2 assumes
no signalling for every collection with one mix, and axiom 6 moved to core result 2.11 with the maintainer's approval
(Dec 18). *Since Dec 29, 2026* 2.11 rests on the named reading *a hidden order* in place of counting by members.

**The form of a reading from locality (Dec 18, 2026, round 11).** One shared record of the cell and a far cell with
four values, read in two far frames with the same mix, leaves {u, u, v, v} or {u + v, u − v, 0, 0}, so a local
reading keeps the parallelogram rule, which with an empty slot reading nothing is all of rule 2
(`OwnZeroTick.localReading_iff_readingNoSignal`). Miss kept: a constant reading passes every steering and still fails
rule 2, so "an empty slot reads nothing" was left; the maintainer read it into locality (into 3a, Dec 18, 2026; the far
cell's unlinked values are not an input, `unlinked_far_values_read_nothing`), so no signalling is no longer a separate
assumption.

**Every dial (Dec 18, 2026, round 12).** On dial k the whole numbers are the
multiples of a step under a + b + k·a·b, and they add their counts for every k (`OwnZeroTick.dialMultiple_meet`), so
the whole derivation moves over unchanged to values counted in steps, by one argument (`pull_is_meeting_on`). Miss
kept: if totals add the dial's values instead, the dial-k meeting's pair-pick term k·d₁·d₂ is the cross term and
signals for every k ≠ 0 (`dialMeet_noSignal_iff`). Round 6's reading, a step up and a step down the same size, is the
count in steps, since dial-k values along a step are evenly spaced only when k·g² = 0
(`dialMultiple_evenly_spaced_iff`).

## Standing on the math side: number systems

The question (Dec 17, 2026): is there a standard name for the analysis of number systems in physics, and does the physics
work here rest on the math side?

**Names in the literature.** Which number system a physical theory's values live in has three standard names, each for
one part of the question:

- **Dyson's "threefold way"** (Dyson 1962): quantum theory comes in a real, a complex and a quaternion form, and which
  one a system uses is fixed by its symmetries. The repo's real, complex and quaternion slices of the join (core result
  2.3) are these three.
- **Local tomography** (Wootters 1990; Hardy 2001): a pair is fully read from its parts' reads and their correlations.
  It is what rules out the real form and keeps the complex one; the first step above calls it *local reading*, and its
  two halves are 7c (*nothing lost*) and the held *nothing hidden*.
- **Hypercomplex numbers and Clifford algebras** (Study, Clifford): the planes picked by the sign of a move's square,
  complex (−1), split (+1) and dual (0), which is the rule of core result 2.3 and of the math page 7.1.4.

**Which physics results now stand on the math side.** The rule: where a physics result uses a number-system fact, it
imports the math core result in Lean and cites it, and does not prove the fact again.

| Physics result | Number-system fact it uses | Math result it now stands on | Status |
|---|---|---|---|
| Complex, not real or quaternion values (step 1, 4.4.29.32) | the octonions don't group | `NumberJobs.oct_not_grouped`, `no_grouped_home` (2.3) | imports, already |
| Records read locally have count d² (step 3) | a value equal to its mirror has one part | `CliffordW.tconj` (7.1.4) and `NumberJobs.qc` (2.3); `EIPi.plane_mirror_fixed_iff` now holds for every plane, complex, split and dual at once | imports, Dec 17 |
| Speeds compose, wall at light speed (4.1.5) | the split plane | `NumberJobs` (2.3) | imports, already |
| Redshift by stacked drops (step 5) | climbs compose by the operation | `CircleOp.slope_of_circ_equal_product_of_slopes` (2.1) | imports, Dec 17 |
| γ = 1 (step 4) | one time and three space directions, the sign pattern (−, +, +, +) | none yet | **can't yet**: the math side allows every sign pattern (C23); which one holds comes from C82, a physics result on axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15. It would take C82 resting on the math side's join alone. |
| One sign of mass (step 6) | none: whole numbers and counts only | axiom 1a's counts | nothing to import |
| The wave rule with a mass gap (4.4.20.1, `space_wave`) | the mass turn done twice is −1 (the complex slice) | `NumberJobs.complex_in_join` (2.3), in `Lean_4_4_20_1__MassReading.lean`; reading it as a mass is *Number systems in physics* (C144) | imports, Dec 17 |
| The rope particle (4.4.29.15) | the dial k = i for one stiffness (a lead) | the operation (`Base`) | the lead, if it lands, would import the complex slice of 2.3 |

Core result 2.3 is now split (Dec 17): the math result C115 (the number systems, derived from
axiom 1's three parts) and the separate physics reading *Number systems in physics* (C144), which carries turns as
multiplications (C119), a frame's tick as a turn (C121) and the other physics supports ([AXIOMS.md, 2.3](AXIOMS.md)). The rows above point at the math part.

## One job each: every physics axiom and named assumption

The rule (Dec 17, 2026, [decisions](DECISIONS.md)): physics axioms are single-purpose, simple and composable, like the
math axioms, and several assumptions holding up one axiom are a sign that it should be split or derived.

**The picture.** Each box on the left should do one job. Where an older name did several (a bracket), it is now
listed as its parts. Each result on the right shows how many pieces hold it up; more than one is a sign that the result
should be split or its pieces derived, not a finished state. The same count for the math axioms and core results is on
[AXIOMS.md](AXIOMS.md#one-job-each-what-holds-up-the-math-axioms-and-core-results).

![Physics axioms and named assumptions on the left, one job each, with brackets where an old bundle was split; lines
to the five results they hold up, each with its count](physics-without-tuning/one_job_each.png)

**The pieces.** Axioms are listed on [AXIOMS.md](AXIOMS.md) and change only with the maintainer's approval; the named assumptions
below are this page's and the model pages' working assumptions.

| Piece | Kind | One job? | Note |
|---|---|---|---|
| 2b own zero (clock and rulers) | axiom | yes | "a turn and a size together" reads like two jobs, but it is one zero, one complex value; γ = 1 needs them as one frame |
| 2c own motion | axiom | yes | the relativity principle |
| 6 a pull is a meeting | core result 2.11 since Dec 18 (axiom until then) | yes, held up by three | proved from 2b, locality (3a, read on records) and counting by members (1b), no signalling now derived (rounds 8 to 11), on every dial with readings counted in steps (round 12); moved to the core results as 2.11 (Dec 18); since Dec 29, 2026 from 2b, 2c, 3a and the named reading *a hidden order* ([axiom review](axiom-review/README.md)) |
| a reading here sees only the cell's mix | named | yes | rounds 7 to 9 |
| locality: a pull reads only the cell and its neighbours, a far reading touches only the far cell | axiom 3a since Dec 18 | yes | split out of axiom 3 |
| no signalling | named | yes | for the pull, derived Dec 18 from locality read on the record (3a) and counting by members (1b) (`OwnZeroTick.localTick_iff_noSignal`, round 10); the form of a reading too (`localReading_iff_readingNoSignal`, round 11), from a four-value far cell; the empty slot, which steering can't see, is read into axiom 3a (Dec 18); no longer a separate assumption |
| 7b meetings group, 7c meetings lose nothing | axioms, flagged | yes | independent of each other (Lean) |
| records are self-adjoint arrays | named | **no, two** | split: *a record is a square array*; *a record equals its mirror* (the mirror is the repo's conjugation, step 3) |
| a meeting is of two | named | yes | pairs only, no entries for sets of three |
| nothing hidden | proposed axiom | yes | held: the maintainer's decision is not yet |
| the five-term field equation | named | **no, three** | split: *the field is a two-index array*; *the pull is linear in the field*; *at most two slides (derivatives)* |
| fair to sliding points | named | yes | |
| energy and momentum kept | named | yes | for γ = 1, derived since step 7 from *reciprocal*; still a piece under redshift (round a loop) |
| reciprocal (the field equation is one cost's slope) | named | yes | step 7; the cost's shape, which the frame-sync page already uses |
| energy has weight | named | yes | |
| every mass slows its clock alike | forced fit | **no, three** | step 6 split it: *one energy floor for every size of world* (first written as "a cheapest state exists"); *the antiparticle weighs the same*; *energy has weight*, plus a proved chain |
| the sizes ħ and G | measured | **no, two** | two measured sizes, listed apart |
| the rope's two stiffnesses | fit | **no, two** | two fitted numbers, listed apart |

**The results and what holds them up.**

| Result | Under it | What a split or derivation would take |
|---|---|---|
| Complex values, record count d² (steps 1 to 3) | 6: axioms 6, 7b, 7c; square array, own mirror, a meeting is of two | *A meeting is of two* could come from axiom 1b, which combines exactly two collections; *a square array* from a record holding one entry per pair of a cell's choices (1b again). That would leave the three axioms. |
| γ = 1 (step 4) | 7: axioms 2b, 2c; two-index field, linear, two slides, fair to slides, reciprocal (step 7 put this in place of *energy and momentum kept*, which now follows) | *Fair to sliding points* is axiom 2c said for fields and should be derived from it. *At most two slides* could come from axiom 2a (a point sees only its neighbours, so at most two steps meet in a loop). *Kept* was tried from 7c and can't come from it (step 7); it follows from *reciprocal*, which could come from axiom 3's pull if that is a cost's slope. *Linear* is the weak-field limit and stays an assumption until the strong field is done. |
| Redshift (step 5) | 2: energy and momentum kept, energy has weight | *Kept* from 7c as above; *energy has weight* from the frame sync of 4.4.29.21, if a still frame can't tell gravity from acceleration. |
| One sign of mass (step 6) | 3: one energy floor for every size of world, the antiparticle weighs the same, energy has weight | *A cheapest state exists* was tried from finite counts (axioms 1a and 2a): a finite world always has one, for either sign, so it became *one energy floor for every size of world* (Lean); since Dec 19 axiom 3c's floor is this floor for the field's own pairs, with their equal masses (4.4.29.18, third pass); open: whether massive matter is made of those pairs. *The antiparticle weighs the same* from the mirror of step 3, if the mirror keeps energy. |
| The rope particle (4.4.29.15) | 4: ħ, G, two stiffnesses | ħ and G are sizes to measure, not derive. The two stiffnesses are fits; the dial k = i giving one of them is the nearest lead. This result is the weakest held. |

The lone axiom most results lean on is 2a (through finite counts and neighbours); 7c turned out not to reach
*kept* (step 7), and axiom 3 is the better source for *reciprocal*. If those derivations land, γ = 1 drops to five
pieces, redshift to one and one sign of mass to one or two.

## Assumptions

- The count of fraction coordinates of a self-adjoint d-by-d value is taken as the size of a cell's record. That
  records are self-adjoint values is the standard reading of states (known), not derived here; it does two jobs and is
  listed as two pieces in "One job each": a record is a square array, and a record equals its mirror. The third step splits
  it into three claims: the mirror-fixed diagonal is proved, the mirror is the repo's conjugation, and pairs only
  (no entries for sets of three) stays an assumption.
- "Products of local reads" spanning at most K_A·K_B directions, and the joint record needing exactly that many for
  local reading, is the linear-algebra step of local tomography (Hardy 2001), argued, not in Lean.
- The named assumptions of every step are listed one job each, with their counts, in "One job each".
- Every principle in the "could rest on" column is a candidate, untested unless the row says otherwise. Results from
  outside the repo (Fierz–Pauli, Bondi, Gisin) are unproven here until derived from the repo's own work.

## Known vs new

- Known: Dyson's threefold way (Dyson 1962) names the real, complex and quaternion forms. Local tomography picks complex (and classical) theories among real, complex and quaternionic ones
  (Wootters 1990; Hardy 2001; Masanes and Müller 2011; Chiribella, D'Ariano and Perinotti 2011). The parameter
  counts are standard.
- Reframing: the gap as one identity, x·y·(x − 1)·(y − 1)·n·(2 − n)/4, for every size and kind at once, proved in core
  Lean on integers; reading local reading as axiom 1b applied to readings. We have not found the identity in this
  form in print, but it is a short calculation and may well be known.
- Reframing: splitting local reading into its two halves by the sign of n·(2 − n), with each half's job among the
  axioms. The witness that 7b is not reached (conjugation) is the repo's own, from Dec 8.
- Known: local reading allows counts N^r (Hardy 2001), and pairs only is no third-order interference (Sorkin 1994).
  Reframing: the exact list (0, 0), (2, 0), (6, 6) for entries up to sets of three, in one core Lean argument.
- New, unsure: reading pairs only as "a meeting is of two", in place of Hardy's simplicity axiom.
- New, unsure: reading 7c as local reading's *nothing lost* half, and adding the *nothing hidden* half as an axiom.

## Proposed axiom change, for the maintainer's approval (not made)

The first step proposed swapping axioms 7b and 7c, now core results 2.14 and 2.15, for one rule, *a pair is read locally*. The second step
shows that swap would lose 7b's job, so it is withdrawn. In its place, two smaller changes, each single-purpose:

1. **Add "nothing hidden"** as its own axiom: whatever can be told about a pair can be told from its cells' reads and
   their one-of-each correlations. It would turn C82's argued step (complex rather than real) into a proved one and
   drop C82's reliance on the quarter turn read from C70. It would be flagged as unproven (the local-tomography
   principle, from Hardy 2001), not as tuned.
2. **Reword 7c's note, not its rule:** say that 7c is local reading's *nothing lost* half, with its count
   consequence (no n ≥ 3). No change to what 7c says.

7b stays as it is, flagged, with this page's note on what it would take. Plain tallies (n = 0) still pass both halves,
so ruling them out still goes through axiom 6's tick (C113, C121). Nothing here changes an axiom without the maintainer's approval.
