# Is collapse the operation writing a new entry in the log, with energy still balanced? And Feynman's paths as "the path it will probably take"

**Tree [4.4.28-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study · also at 3.3 (quantum odds) · follows [4.4.26.1](../4_4_26__writer-signatures/4_4_26_1__hidden-order-bell/README.md) and [4.4.2.3](../4_4_2__one-equation/4_4_2_3__decohere/README.md)

> **Names:** "log", "write" and "writer" are as on [4.4.26](../4_4_26__writer-signatures/README.md). A "write" here is
> one new record cell in the log. The "payer" is whatever takes up the energy a write moves (a scattered partner, or a
> big reservoir). "Collapse", "decoherence", GRW, CSL and Diósi–Penrose are the literature's terms. "Virtual particle"
> is the physicists' name for an internal line of a Feynman diagram. See
> [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

![Where each piece of collapse comes from, if collapse is the operation writing a new entry](figures/cw1_ledger.png)

**Status: open.** Dec 1, 2026. Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **9 of 9 pass** (floating point, numpy only, about a second). Numbers in
[`results.json`](results.json). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/) cw1 to cw6. Hashes:
[`SHA256SUMS`](SHA256SUMS). Claims C60 and C61 in [CLAIMS.md](../../../../docs/CLAIMS.md). No new Lean.

## The result first

**Yes, collapse fits as the operation writing a new entry, but only as bookkeeping. The operation doesn't pick the outcome or say
when a write happens, and energy balances at a write only if something pays for it.**

- **Collapse needs no extra event (C3).** Sum only the paths that pass through what the log has already written, and
  the odds for the next write come out exactly as "collapse, then evolve" (to 6×10⁻¹⁷). So collapse is the path sum
  filtered by the log's own past. With no record, a cross term stays and the odds differ.
- **Feynman's path weight is the operation (C1, C2).** Each step's weight e^{iΔS/ħ} is the operation's lift 1 + k·a at k = i,
  composing steps by the operation gives e^{iS/ħ} exactly, and the action is the operation's flat coordinate log(1 + k·a)/k. So
  the path the next write will probably take, based on previous writings, is the path sum weighted by the operation and
  restricted to the written record. The next write peaks on the classical line (within 0.4 sites here).
- **The write is an append, undoable only whole (C4).** Interference goes when the record is written, comes back
  when every copy is used to undo it, and stays gone if one copy is missing. That is "where it finally ends up": final
  in practice once the record spreads, never erased.
- **Energy balances at a write only with a payer (C4 to C6).** Writing a reading that commutes with energy is exact.
  Writing one that doesn't (position, say) puts energy into the system. GRW's collapse does this with no payer and
  heats matter slightly (about 10⁻¹³ K a year per nucleon at its usual settings). A write by a scattered partner
  heats the system by the same amount while the partner loses it, to 10⁻¹⁵. And an exactly energy-balanced write needs
  a reservoir: it fails with chance 1/M for a flat reservoir of M levels, about 1/M² at best, and always with none
  (the Wigner–Araki–Yanase theorem).
- **"Popping in and out" is not energy being unproven (C0).** In the model, the "virtual" level is never more than
  about 1% full, total energy never moves (to 4×10⁻¹⁵), and the system only gets to the end state when start and end
  energies match.
- **The future still leans only in hindsight (C8).** Sorted by a later outcome, the odds of a middle write can move by
  0.92, but averaged over that later outcome they are Born's odds again (to 8×10⁻¹⁶). This matches 4.4.26.1.

**What this costs the idea:** the operation's version of collapse is ordinary decoherence, with the log as the record and
something that pays the energy. That makes it safe (no new heating, so nothing experiments rule out) but it also
predicts nothing new. The two things a real collapse theory would add, which outcome and when, are still outside the
law. The one rule in the literature that sets "when" from ħ and G alone (Diósi–Penrose, C7) is the natural thing to
test against the log's cell next, since 4.4.25 found the cell's size needs exactly ħ and G.

## How it came up

The starting picture: conservation of energy and mass is respected overall, but at the lower levels things pop in and
out. How are those supposed to work, and where does it finally end up? That end point is probably the collapse of the
wave function. So the question is whether collapse could be the operation writing a new log entry while energy balances
overall. A second hunch: Feynman's path integrals look promising, read as the path the next entry will probably take,
based on previous writings. Both are in [INTUITIONS.md](../../../../docs/INTUITIONS.md).

The open question this page was aimed at comes from the append-only log pages (4.4.19 to 4.4.26.1): where is each new
entry of the log born?

## Step 1: what quantum mechanics actually says about "popping in and out" (C0)

![A virtual middle level stays nearly empty, and the energy books never move](figures/cw4_popping.png)

The popular picture is that particles borrow energy, pop into existence and vanish again. In the maths, that picture
is a way of reading perturbation theory. A "virtual particle" is an internal line of a Feynman diagram: a term in a
sum, not a thing that is there for a while. Energy is conserved at every vertex of a covariant diagram, and the total
energy of a closed system is exactly constant at all times. What does fluctuate is the value of a field in the vacuum,
not the energy.

C0 shows this in the smallest model: a start level, an end level, and a far-off middle level (the "virtual" one) that
links them. The middle level is never more than 1.3% full (the textbook estimate is (g/Δ)² ≈ 1%), the total energy
doesn't move, and the transfer from start to end is complete when their energies match and stalls at 10% when they are
0.3 apart. So the books balance all the time, and the end state has to match the start. Nothing is unproven.

Collapse is a different question: the measurement problem. Nobody agrees on what it is yet.

## Step 2: the known answers to "what is collapse", briefly

| view | what collapse is | energy | credit |
|---|---|---|---|
| decoherence | records in the surroundings stop the alternatives interfering; no outcome is picked | conserved (the surroundings pay) | Zeh 1970; Joos and Zeh 1985; Zurek 1981, 2003 |
| GRW | a spontaneous hit localises each particle at a rate λ | rises slowly (no payer) | Ghirardi, Rimini and Weber 1986 |
| CSL | a continuous noise field localises mass | rises slowly; a dissipative version balances it on average | Pearle 1989; Ghirardi, Pearle and Rimini 1990; Smirne and Bassi 2015 (dCSL) |
| Diósi–Penrose | gravity settles a superposition in τ ≈ ħ/E_G | rises (parameter-free version ruled out) | Diósi 1987, 1989; Penrose 1996; Donadi et al. 2021 |
| consistent histories, quantum measure | odds belong to histories that don't interfere; the measure is pairs-only | conserved | Griffiths 1984; Gell-Mann and Hartle 1990; Omnès; Sorkin 1994 |
| two-state vector | a state from the past and one from the future; odds by the ABL rule | conserved | Aharonov, Bergmann and Lebowitz 1964; Aharonov and Vaidman |
| QBism, relational | collapse is an update of what an agent, or a system relative to another, knows | conserved | Fuchs, Mermin and Schack; Rovelli 1996 |
| Bohm | no collapse: the particle always has a place, guided by the wave | conserved | Bohm 1952 |
| many worlds | no collapse: every outcome happens | conserved | Everett 1957 (the theory rejects it) |

The log idea sits closest to decoherence plus consistent histories: a write is a record, and a record is what makes
histories stop interfering. The tests below check whether the operation adds anything to that, and what it costs.

## Step 3: Feynman's path weight is the operation (C1, C2)

![Feynman's weight is the operation's lift at k = i, and the lattice path sum converges](figures/cw3_feynman_is_the_law.png)

Feynman's rule: the amplitude to go from one place to another is the sum over every path of e^{iS/ħ}, where S is the
path's action. The operation already has this shape. Each lift 1 + k·a reads "nothing happens" plus "the step happens", and
multiplying lifts writes out a sum over every history (4.4.2.1, P1).

- **Exact match (C1).** Give step j the element a_j = (e^{iΔS_j/ħ} − 1)/i. Its lift at k = i is 1 + i·a_j = e^{iΔS_j/ħ}.
  Composing the steps by the operation multiplies lifts, so 1 + i·(a₁ ∘ a₂ ∘ … ∘ a_n) = e^{iS/ħ} (worst miss 1.4×10⁻¹⁵ over
  200 random paths), and each step's flat coordinate log(1 + i·a_j)/i is exactly ΔS_j/ħ. The action is the coordinate
  in which the operation becomes plain adding: Hoffman's log map from 0.1.5.
- **The plain small step works too.** With a_j = S/N, the composite misses e^{iS} by about S²/2N, falling as 1/N.
- **On a lattice (C2).** One time step is the lift 1 + i·(−εH). Multiplying N of them is, written out, the sum over
  every path on the lattice of the product of its step weights (625 enumerated paths match to 7×10⁻¹⁸). On a 40-site
  ring it converges to the exact e^{−iHt} at rate 1/N.

This match is known maths (the product integral, and Feynman's own derivation from short-time steps). What is ours is
reading it as the operation at the dial i, with the action as the operation's flat coordinate.

## Step 4: collapse is the path sum restricted to what the log has written (C3)

![Sum only the paths through the record, and you get collapse-then-evolve exactly](figures/cw2_paths_through_record.png)

The idea is that the path sum, weighted by previous writings, gives the path the next entry will probably
take. Here it is on a ring of 121 sites, a packet moving right. At time t1 the log writes one fact: the particle is on
the left side. At t2 we ask the odds of the next write.

- **Paths through the record = collapse (C3a).** Sum only the paths that pass through the left side at t1, square,
  normalise: the odds at t2 equal "collapse onto the left side at t1, then evolve" to 6×10⁻¹⁷. No separate collapse
  event is needed. The log's past writes act as a filter on which paths are summed.
- **No record keeps the cross term (C3b).** If nothing is written at t1, all paths add, and the odds differ from the
  record-weighted mixture by a total of 0.45: that is interference between paths on the two sides.
- **Pairs only (C3c).** Split the t1 slice into three windows: two-window interference I₂ = 0.38, three-window
  I₃ = 8×10⁻¹⁷. Sorkin's quantum measure is exactly this, a measure on histories that is pairs-only, and the operation's
  adding gives the same.
- **The path it will probably take (C3d).** The centre of the next write's odds stays within 0.4 sites of the classical
  line x₀ + v·t. The paths far from it cancel (stationary phase).

**What still comes from outside:** the square. Odds = |amplitude|² is forced by a mixing turn plus one assumption
(3.3.1), not by the operation on its own.

## Step 5: a write is an append, and its energy needs a payer (C4, C5, C6)

![Undo needs every copy; an energy-exact write needs a reservoir; GRW heats; Diósi–Penrose's clock](figures/cw5_write_energy.png)

**The append (C4, panel A).** A qubit in an equal superposition; the log writes its reading into n cells, one after
another. Interference drops from 1 to 0. Run the writes backward using all n copies and it comes back to 1. Leave out
one copy and it stays at 0, for every n from 1 to 4. The write erases nothing, but the more it spreads the harder it
is to undo: the hard-reading arrow of 4.4.19. Records compose by the operation at k = −1, and a full record lands on −1/k,
which nothing later moves (4.4.2.3).

**Energy at one write (C4).** If the reading written commutes with energy (energy itself, here), the write conserves
energy exactly, in every branch. If it doesn't, the write moves energy: writing the "sideways" reading of a qubit in
its ground state raises its mean energy by ω/2, and nothing in the zero-energy cells pays for it. So collapse alone
can't keep energy balanced, even on average.

**The theorem behind it (C5, panel B).** Wigner (1952), Araki and Yanase (1960): a reading that doesn't commute with a
conserved quantity can't be written perfectly by a process that conserves it exactly. Here the log cell carries a
ladder of M energy levels, and the write is built to conserve total energy exactly (commutator 0). It is then wrong
with chance exactly 1/M for a flat reservoir, about 1/M² for the best one (0.146 at M = 4, 0.0006 at M = 64), and
always wrong with no reservoir (M = 1). So the log can write any reading with energy balanced exactly, but only if the
cell holds a big, well-spread store of energy, a reference frame in the sense of Aharonov and Susskind or Bartlett,
Rudolph and Spekkens. The operation doesn't supply that store.

**GRW heats; a write with a payer doesn't (C6, panel C).** A GRW hit multiplies the wave by a Gaussian of width r_C.
On average it adds ħ²/(2r_C²) to ⟨p²⟩ (checked on a grid to 10⁻³), which in 3D is 3ħ²λ/(4m r_C²) per second: about
5×10⁻⁴⁴ J/s for a nucleon at λ = 10⁻¹⁶ s⁻¹, r_C = 10⁻⁷ m, of order 10⁻¹³ K a year. Small, but experiments now bound
it (Carlesso et al. 2022 review the non-interferometric tests). The same map on the system is made by handing a partner
a random momentum kick: the system's state matches GRW's to 10⁻¹⁰, total momentum is conserved, and if the kick is an
elastic collision energy balances event by event to 10⁻¹⁵, the partner losing what the system gains. That is
decoherence by scattering (Joos and Zeh). So the operation's write can have GRW's effect on the system with the books
balanced, because the log's cell is the partner.

## Step 6: when would a write happen? Diósi–Penrose (C7)

The operation says nothing about when the log writes. The one known rule that sets this from fundamental constants alone is
Diósi–Penrose: a mass in two places settles in about τ = ħ/E_G, with E_G the gravitational self-energy of the
difference. For a sphere of density 2200 kg/m³ moved by its own diameter, τ falls like R⁻⁵ and crosses one second at
R ≈ 0.48 micron (panel D): an atom-sized blob stays unsettled for longer than the age of a star, a grain of sand
settles at once. The parameter-free version heats matter too much and was ruled out underground (Donadi et al. 2021);
a version with a smearing length survives.

Why it matters here: 4.4.25 found that one cell of the log can be a unit of spacetime but its size needs ħ and G.
Diósi–Penrose is exactly a clock built from ħ and G. That is a lead, not a result: does the log's cell give
τ ≈ ħ/E_G, and if so, which smearing length?

## Step 7: the future leans only in hindsight (C8)

![ABL odds lean far from Born, but average back to Born exactly](figures/cw6_hindsight.png)

The two-state vector picture gives odds for a middle reading given both the start and a later reading (the ABL rule).
Sorted by the later outcome, those odds lean far from Born's, by up to 0.92 in 2000 random cases. Averaged over the
later outcome with its own odds, they are Born's again, to 8×10⁻¹⁶. So before the later write, the log's future has no
say; after it, the earlier writes look as though they leaned toward it. This is the same finding as 4.4.26.1 (H6), now
for the writes themselves, and it fits the growing-block reading the theory holds: the future hasn't been written yet.

## What this means

The question was whether collapse could be the operation writing a new entry while energy balances overall. The answer has
three parts.

1. **The bookkeeping fits exactly.** Feynman's weights are the operation at k = i, alternatives add by the operation, records
   compose by the operation at k = −1, and collapse is just the path sum restricted to what is written. That answers "where
   is each new entry born?" in one sense: it is born where a record is written, and from then on only paths through it
   count.
2. **Energy balances only with a payer.** GRW-style collapse breaks the balance slightly; a write by a partner or into
   a reservoir keeps it exactly. The operation's version is the second kind, which is decoherence.
3. **Two things stay outside the operation: which outcome, and when.** The dice were already hidden (4.4.26). The clock might
   come from ħ and G, as in Diósi–Penrose, which ties to the cell size of 4.4.25.

So the log picture of collapse is consistent and safe, but it is not yet a collapse theory. It becomes one only if the
log's cell supplies a clock, and then it would make a testable prediction (heating and settling times like
Diósi–Penrose's).

## Journey: what we tried and missed

- **First run: three checks failed, each for a reason worth keeping.** (1) Sorkin's I₂ came out tiny because the three
  windows were placed where the packet wasn't: interference only shows where paths actually overlap, so the windows
  had to straddle the packet. (2) The energy check said writing the sideways reading *lowered* the energy, because the
  ground state had the wrong sign; with the ground state right it raises it by ω/2, as expected. (3) The kick-written
  state matched GRW's to 10⁻¹⁰, not 10⁻¹², because the kicks were summed on a grid of 241 values; the tolerance now
  says so.
- **Hoped: the operation would balance energy on its own.** It doesn't. Energy balance at a write is a property of the
  coupling to whatever records it, not of the operation, and the WAY theorem puts a price on it.
- **Hoped: the operation's collapse would differ from decoherence somewhere testable.** It doesn't, as tested. That is a
  bound: the operation adds the language (paths, lifts, records at −1/k) but no new physics at this step.
- **Kept:** the virtual-level model, though it only confirms textbook physics, because it answers the "popping in and
  out" picture directly.

## What's open

- **Does the log's cell give a Diósi–Penrose clock?** 4.4.25's cell needs ħ and G; does one write per cell of spacetime
  give τ ≈ ħ/E_G, and with which smearing length, inside the bounds of Donadi et al.?
  **Followed up on [4.4.28.1](4_4_28_1__cell-clock-helix/README.md):** yes as a rewriting (one write per 8π of squared
  clock-slope mismatch per Planck cell per tick), but a Planck-cell mass smear is out by 10⁷⁴; the smear must be about
  3×10²⁴ Planck lengths.
- **Who pays in the log?** The WAY reservoir is outside the operation. Could the log's own earlier cells be the reservoir, so
  that the precision of a write grows with how much has been written?
- **Which outcome?** Still the dice of 4.4.26: hidden from inside, as Bell requires.

## Assumptions

- Units ħ = 1 in C0 to C5 and C8; SI in C6's nucleon numbers and C7.
- C0 is a three-level model of a virtual intermediate state, not a field theory. C2 and C3 are tight-binding lattices
  (a free particle on a ring), not continuum paths. C3's record is an ideal projector at one time.
- C5 uses the energy ladder w·n for the reservoir and a zero-energy pointer; the 1/M and ~1/M² rates are for this
  construction (the theorem says only that the error can't be 0 at finite size).
- C6's partner kick is Gaussian; the elastic check is classical 3D kinematics. The GRW numbers use λ = 10⁻¹⁶ s⁻¹ and
  r_C = 10⁻⁷ m, the original proposal's values.
- C7 uses a uniform sphere moved by its diameter; real proposals use smeared mass densities.
- Odds = |amplitude|² is taken as given (3.3.1 says what of it the operation forces).
- Every claim here is checked numerically, none proved in Lean.

## Known vs new

| item | status | source |
|---|---|---|
| virtual particles as perturbation terms; energy conserved | known | standard QFT texts |
| path integral from short-time steps, product integral | known | Feynman 1948; Feynman and Hibbs 1965 |
| Feynman's weight as the operation's lift at k = i, action as the operation's flat coordinate | reframing (ours) | builds on Hoffman's log map (0.1.5) |
| collapse = conditioning histories on records; pairs-only measure | known | Griffiths; Gell-Mann and Hartle; Sorkin 1994 |
| the same, as the path sum restricted to what the operation's log has written | reframing (ours) | this page |
| undo needs every copy of a record | known | decoherence, quantum Darwinism (Zurek) |
| WAY theorem; 1/M and ~1/M² rates in this construction | known theorem; the numbers are this model's | Wigner 1952; Araki and Yanase 1960; Ozawa 2002 |
| GRW heating rate; dissipative CSL | known | Ghirardi, Rimini and Weber 1986; Smirne and Bassi 2015 |
| Diósi–Penrose τ = ħ/E_G and its experimental status | known | Diósi 1987; Penrose 1996; Donadi et al. 2021 |
| ABL rule and averaging back to Born | known | Aharonov, Bergmann and Lebowitz 1964 |
| the log's cell as a possible Diósi–Penrose clock | open lead (ours) | ties to 4.4.25 |

## Sources

- R. P. Feynman, "Space-time approach to non-relativistic quantum mechanics", Rev. Mod. Phys. 20, 367 (1948);
  Feynman and Hibbs, *Quantum Mechanics and Path Integrals* (1965).
- G. C. Ghirardi, A. Rimini, T. Weber, Phys. Rev. D 34, 470 (1986) (GRW).
- P. Pearle, Phys. Rev. A 39, 2277 (1989); G. C. Ghirardi, P. Pearle, A. Rimini, Phys. Rev. A 42, 78 (1990) (CSL).
- A. Smirne, A. Bassi, "Dissipative continuous spontaneous localization (CSL) model", Sci. Rep. 5, 12518 (2015).
- L. Diósi, Phys. Lett. A 120, 377 (1987); R. Penrose, Gen. Rel. Grav. 28, 581 (1996).
- S. Donadi et al., "Underground test of gravity-related wave function collapse", Nature Physics 17, 74 (2021).
- M. Carlesso et al., "Present status and future challenges of non-interferometric tests of collapse models", Nature
  Physics 18, 243 (2022).
- E. Joos, H. D. Zeh, Z. Phys. B 59, 223 (1985); W. H. Zurek, Rev. Mod. Phys. 75, 715 (2003).
- R. B. Griffiths, J. Stat. Phys. 36, 219 (1984); M. Gell-Mann, J. B. Hartle (1990); R. D. Sorkin, "Quantum mechanics as
  quantum measure theory", Mod. Phys. Lett. A 9, 3119 (1994).
- E. P. Wigner, Z. Phys. 133, 101 (1952); H. Araki, M. M. Yanase, Phys. Rev. 120, 622 (1960); M. Ozawa, Phys. Rev.
  Lett. 88, 050402 (2002).
- Y. Aharonov, P. G. Bergmann, J. L. Lebowitz, Phys. Rev. 134, B1410 (1964).
- Y. Aharonov, L. Susskind (1967) and S. D. Bartlett, T. Rudolph, R. W. Spekkens, Rev. Mod. Phys. 79, 555 (2007), on
  reference frames.

## Files

- [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt), [`results.json`](results.json)
- [`figures.py`](figures.py) and [`figures/`](figures/): cw1 ledger, cw2 paths through the record, cw3 Feynman is the
  law, cw4 popping in and out, cw5 the write and its energy, cw6 hindsight
- [`SHA256SUMS`](SHA256SUMS)
