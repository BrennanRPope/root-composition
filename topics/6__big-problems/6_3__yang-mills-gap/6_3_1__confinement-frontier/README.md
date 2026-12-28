# Yang–Mills and quark confinement: what is proved, what is seen, what is open (Dec 20, 2026)

**Tree [6.3.1-O](../../../../docs/TREE.md)** · open · 6 Big open problems › 6.3 Yang-Mills mass gap · also at 4.4 (time study, the quark pages)

> **Names:** some words on this page (centre, vortex) also mean something else in standard math, physics or
> computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is.** A literature review of the Yang–Mills problem and quark confinement, written because the
free-and-bound reading of Koide's cone (round 63 of [4.4.29.32.1.4](../../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/4_4_29_32_1_4__own-zero-tick/README.md))
takes confinement as a reading rather than a result. It sorts what is **proved**, what is **seen in simulation or
experiment**, and what is **conjecture**, then ranks which of these the theory could use to derive confinement instead
of assuming it. Open: the leads in section 7 are not yet tried. Parent: [6.3](../README.md), the Yang–Mills mass gap
read through the theory. Figures: [figures.py](figures.py) → `figures/` (256-colour PNGs, saved as made). No checks:
nothing here is computed; every claim is a citation, listed under Sources.

## The short answer

- **Nobody has proved that quarks stay bound.** Not in the full theory, not in four dimensions, not on the lattice at
  the couplings that matter. It is an open problem, tied to the Clay Millennium problem.
- **Everything we can measure or simulate says they do.** No free fractional charge has ever been found, and lattice
  simulations of the theory show the force between a quark and an antiquark settling into a constant pull, like a
  rope, about one GeV per femtometre.
- **The other half of the Clay problem moved in autumn 2026.** Two AI-produced constructions of four-dimensional
  Yang–Mills appeared in October and November 2026. A review committee accepts the short-distance part. Neither
  claims a mass gap or confinement.
- **The best lead for Root Composition is the colour centre.** The colour centre (round 65 of 4.4.29.32.1.4: the
  element by which clock-then-shift and shift-then-clock differ) is the centre of SU(3) acting on states, and its result (left alone exactly when the charge is whole) is a known fact of the Standard Model. The
  proved theorems that come closest to confinement are stated in exactly those centre terms. That gives the theory a
  concrete, finite target.

Experimentally, "confined" means no free quark has been found, with very strong limits. Theoretically it is not an
input to QCD's equations but a consequence everyone expects and no one has proved. The free-and-bound round is right to
label it a reading.

---

## 1. The map

![What is proved where: rows for continuum Yang–Mills in two, three and four dimensions and for lattice versions; columns for exists, mass gap, area law; most four-dimensional cells are blue, meaning open but seen in simulations](figures/status_grid.png)

Three things are asked of the theory, and they are different questions:

1. **Exists:** is there a well-defined quantum theory (in the precise sense of the Wightman or Osterwalder–Schrader
   axioms) that is pure Yang–Mills?
2. **Mass gap:** is the lightest thing in it heavier than zero (correlations die off exponentially with distance)?
3. **Area law (confinement):** does a Wilson loop, the cost of carrying a quark around a closed path, shrink with the
   *area* the path encloses rather than its length? Area law means a quark and antiquark pulled apart cost energy in
   proportion to distance: a rope that never breaks without new matter.

The Clay problem (Jaffe and Witten, 2000) asks for 1 and 2 in four dimensions for any compact simple gauge group.
Confinement (3) is not formally part of it, but the two are closely tied (section 3).

## 2. What is proved

### Two dimensions: done, but easy

Continuum two-dimensional Yang–Mills was constructed in the late 1980s and 1990s (Driver; Sengupta; Lévy), and on the
lattice the area law holds at every coupling. The catch: in two dimensions the gauge field has no waves of its own,
so the theory is nearly solvable by gauge fixing. It is the proof-of-concept, not the hard case.

### The lattice at strong coupling: confinement is a theorem there

Put the theory on a grid (Wilson, 1974). When the coupling is strong (small β, coarse grain), it is proved in every
dimension and for every gauge group that:

- the area law holds (Osterwalder and Seiler, 1978);
- there is a mass gap (series expansions; Dobrushin and Shlosman, 1985; later stochastic-analysis proofs).

The picture behind the proof is geometric and countable: expand the Wilson loop as a sum over surfaces of plaquettes
spanning the loop; each plaquette costs a small factor, so the cheapest surfaces (the minimal area) dominate, and the
answer falls like (small factor) to the power of the area. **That is a counting argument, the kind Root Composition
likes.**

Recent work widens this region but stays at strong coupling: Cao, Nissim and Sheffield (arXiv:2505.16585, 2025) extend
the area-law region for U(N), especially at large N; Nissim (arXiv:2510.22788, 2025) proves a mass gap and a unique
infinite-volume limit for U(N) in the 't Hooft regime, again for couplings below a fixed bound. Neither reaches the
weak coupling where real QCD lives at short distances.

### Theorems that tie confinement to other things

These are the closest the field has come, and they are stated in terms of the **centre** of the gauge group (for
SU(3), the three phases 1, ω, ω², where ω is a third of a turn):

- **Fröhlich (1979):** confinement in SU(n) follows from confinement in the matching Zₙ theory (the finite theory of
  just the centre).
- **Durhuus and Fröhlich (1980):** confinement follows from exponential decay in a lower-dimensional sigma model.
- **Chatterjee (2020):** in any dimension, for a gauge group with a nontrivial centre, a *strong* mass gap (decay
  that holds whatever the boundary condition) implies the area law. So for SU(3), proving the strong mass gap at all
  couplings would prove confinement. Whether that strong gap holds at weak coupling is unknown, with no particular
  reason to expect either answer (Chatterjee's lectures).

### Cases where the answer is proved, and it is "no confinement"

- **Four-dimensional U(1), weak coupling:** no mass gap, perimeter law, deconfined (Guth, 1980; Fröhlich and Spencer,
  1982). This is ordinary electromagnetism, and it is good that the theorems say so.
- **Finite Abelian groups in four dimensions at weak coupling:** deconfined as well (Kotecký and Shlosman; Borgs).
- **Three-dimensional U(1):** confined at every coupling (Göpfert and Mack, 1982), by a gas of monopoles.

These are worth keeping as bounds: they show the same lattice machinery gives both answers, and that the group's
structure (Abelian or not, centre or not) decides.

### Four dimensions: existence moved in autumn 2026; the gap did not

Every claim below was checked against its source on Dec 20, 2026.

- **26 Oct 2026:** OpenAI announced that its model proved the existence of interacting four-dimensional quantum field
  theories including pure Yang–Mills, with a Lean formalization. A committee (Douglas, Gross as chair, Jaffe,
  Klebanov, Nekrasov) took custody at OpenAI's request. Its first statement (KITP, Oct 2026) said the manuscripts run
  to 1,147 pages, were not yet verified, and that **"confinement and the mass gap ... remain very important open
  challenges."** It credits Wilson's lattice and Balaban's renormalization-group papers of the 1980s as what made the
  continuum limit possible.
- **10 Nov 2026:** the committee's assessment (posted in the `yang-mills-group/YM` repository) says the submission
  constructs a theory satisfying the Wightman axioms as a scaling limit of four-dimensional Wilson lattice gauge
  theory, for any simple compact gauge group, and **"does not prove that the infinite-volume limit is unique or that
  there is a mass gap."** The group says it does not yet fully understand the proof.
- **30 Nov 2026 status note** (nLab copy): requirements 1, 2 and 3a marked shown; 3b (agreement with perturbation
  theory) under review; requirement 4, the mass gap, **not claimed**.
- **Nov 2026, second construction:** Sussman and Alpöge posted a roughly 1,400-page proof, largely drafted with
  Claude, with a Lean certification on Nov 20; Quanta reports it also builds a unique field at short distances but
  not at long distances.
- **9 Dec 2026, Quanta's expert round-up:** the short-distance step is "quite substantial" (Dybalski); the long-distance
  part is "a bit of a cop-out" (Imbrie) and "soft" (Kupiainen); the proof "made no progress" on the mass gap, which
  "will likely require a deeper understanding of the field over long distances."
- **Also live:** Nair, "Towards a proof of mass gap in 3d Yang–Mills" (arXiv:2608.10133, Aug 2026), an outline of a
  proof via an eigenvalue inequality for the Laplacian on gauge-invariant configurations; and Dybalski, Tanimoto and
  Stottmeister (arXiv:2612.00046, Dec 2026), arguing the Clay problem is the least precisely stated of the seven and
  proposing a sharper formulation. Several self-published "complete proofs" of the mass gap exist (Zenodo, PhilArchive,
  a 2025 arXiv preprint); none has been accepted.

**Reading it plainly:** the UV half (building the theory at short distances) is now probably done, with the usual
caution for a result two months old. The IR half (what happens at long distances: uniqueness, the gap, confinement) is
exactly where nothing has moved, and that is the half round 63 leans on.

## 3. What is seen but not proved

![The energy between a quark and an antiquark against their distance: a steep Coulomb-like drop at short range, then a straight rising line, the rope; with light quarks the line goes flat at about a femtometre, where the rope snaps into two mesons](figures/static_potential.png)

- **The rope.** Lattice simulations of pure SU(3) measure the energy of a static quark and antiquark. It rises in a
  straight line at long distance, the string tension, about (440 MeV) squared, roughly one GeV per femtometre. With
  light quarks in the simulation, the rope snaps: past about a femtometre it is cheaper to make a new quark–antiquark
  pair, and you get two mesons instead of two free quarks (string breaking, seen in two-flavour lattice QCD by Bali
  and others, 2005). **This is why "confined" does not mean "infinitely strong glue": it means every attempt to pull
  one out makes new hadrons first.**
- **The mass gap.** Lattice simulations find the lightest glueball of pure SU(3) well above zero (around 1.7 GeV).
- **Deconfinement when hot.** Pure SU(3) has a first-order deconfinement transition (near 290 MeV on the lattice,
  Meyer's 2015 review), and its order parameter, the Polyakov loop, measures whether the **centre symmetry** is broken.
  With real light quarks it becomes a smooth crossover near 155 MeV, and strictly there is no order parameter for
  confinement any more. Quark–gluon plasma (RHIC, LHC) is deconfined matter, but no quark leaves it alone.
- **The top quark** decays before it can form a hadron, so it is seen as a "free" particle in that narrow sense.

### Free-quark searches

- **Particle Data Group (2026 review):** "Experiments have produced no evidence for free propagating quarks."
- **Bulk matter:** the best Millikan-style searches (Kim, Lee, Lee, Perl, Halyo and Loomba, SLAC, 2007) put the
  concentration of particles more than a quarter of a charge from a whole number below 1.3 × 10⁻²¹ per nucleon in
  meteoritic material and below 1.9 × 10⁻²³ per nucleon in mineral oil.
- **Positive claims:** LaRue, Fairbank and others reported fractional charges on niobium balls (1977–81); a larger
  repeat (Smith and others, 1986) found none, and the claim is not supported. A cosmic-ray claim (McCusker, 1969/1983)
  was not confirmed.
- Accelerator searches since about 1950: all null.

So "we haven't found one" is the honest phrasing, but it is a strong null across six decades and many methods.

## 4. Proposed mechanisms, and how each stands

All of these are **conjecture** in the sense that none is a theorem in four dimensions. Ordered from the best
supported to the least:

1. **Centre vortices** (from 't Hooft's 1978–79 work; developed on the lattice through the 1990s). The vacuum is full
   of thick sheets, each carrying a centre element (a third of a turn for SU(3)). A Wilson loop picks up that phase
   each time a sheet pierces it; random piercings make the loop shrink with area. **Strongest lattice evidence:**
   remove the vortices from SU(2) configurations and the string tension goes away, chiral symmetry is restored and
   topology becomes trivial (de Forcrand and D'Elia, 1999). For SU(3) the evidence is good but less clean, and a 2024
   review (Dehghan and Faber, arXiv:2412.10767) still calls vortices "a key candidate". Its weak point: locating
   vortices needs a gauge choice and a projection, with some arbitrariness.
2. **Dual superconductor, monopole condensation** ('t Hooft; Mandelstam, 1970s). The vacuum is to colour-electric flux
   what a superconductor is to magnetic flux: it squeezes it into a tube. Lattice studies in "maximal Abelian gauge"
   find monopoles carry most of the string tension. Its weak point: the monopoles depend on the gauge chosen, and the
   mechanism is proved only in a supersymmetric cousin (Seiberg and Witten, 1994).
3. **Gribov–Zwanziger.** Confinement from the fact that gauge fixing is ambiguous (Gribov copies); restricting to one
   copy changes the gluon and ghost propagators at low momentum. Large lattice runs (around 2007–2008) found a gluon
   propagator that stays finite at zero momentum ("decoupling"), not the original prediction; a refined version fits.
   It is a statement about propagators in a fixed gauge, with no simple picture of the rope.
4. **Other routes:** strong-coupling and large-N string pictures (Wilson loops as sums over surfaces, proved at strong
   coupling and large N by Chatterjee and Jafarov); holographic models; the AI constructions, which so far say
   nothing about long distances.

## 5. The colour clock: where round 63 already meets known physics

![A clock with three hours: the top hour holds whole charges 0 and −1, seen alone; the other two hold the quarks' and antiquarks' charges of one third and two thirds; round 63's eight fillings sit on the matching hands](figures/charge_clock.png)

Round 63's first test (`shift_fixed_iff_whole_charge`, on the axiom 8 proposal at this writing, since withdrawn): the colour shift leaves a filling alone exactly when its charge is a
whole number. In the literature this is the **centre of SU(3)** acting by "triality", and the link between triality
and fractional charge is a known fact of the Standard Model: the gauge group can be (SU(3) × SU(2) × U(1)) divided by a
six-element group, and every Standard Model field obeys q = 3z₂ − 2z₃ (mod 6), with z₃ the SU(3) centre charge (Tong,
"Line operators in the Standard Model", JHEP 2017). In plain words: **a particle's charge, mod one, tells you its hour
on the colour clock, and only the top hour has ever been seen alone.**

So that test is a re-derivation of known structure from Root Composition's own slots. *Corrected by round 65:* the shift
agrees with the centre only on single fillings; on a sum of the three one-slot fillings the shift leaves the state alone
and the centre turns it by a third. The right object is the colour centre (`centre_turns_by_filled_count`), the same
one the confinement theorems are stated in; the leads below use it.

## 6. Koide and confinement: almost nothing published ties them

![Koide's quotient for quark families under different mass definitions: wide bars for mixed definitions, narrow ones for one common MS-bar scale (round 55), the six quarks together just above two thirds, top–bottom–charm on two thirds; the leptons' cone at two thirds and the fully compounded reading at 1.1418](figures/koide_quark_readings.png)

- **No paper found derives a Koide relation from confinement or uses confinement to explain why quarks miss it.**
  Koide's original 1983 derivation was in a composite (sub-quark) model. Rivero (2026 preprint, "New sum rules of
  the Koide type") notes meson masses can echo Koide patterns and floats duality scenarios, without developing a
  confinement link, and warns that random masses can be made to fit such rules at loose precision.
- **The key caveat for round 63's distance test and its successors:** a confined quark has no measurable mass of its own, so its
  mass is a *convention*. Gao and Li (Eur. Phys. J. C, 2016) argue quark pole masses are not well defined for this
  reason and use running MS-bar masses; with those, all six quarks together give a quotient between 0.691 and 0.705,
  just above two thirds at every scale. Family-by-family readings with mixed definitions spread from 0.60 to 0.80
  (down-type) and 0.73 to 0.93 (up-type). Round 55's choice (the same page) (one common MS-bar scale, which drops out of the test) is a
  sound one and is scale-free, but it is still a QCD-inferred number. Across families, top–bottom–charm sits at
  0.6627, close to two thirds (first noted by Rodejohann and Zhang).
- **What that means for the free-versus-bound reading:** the direction test and any future distance test aim at
  a target that moves with the mass convention. A distance reading that passes should say which mass definition it
  predicts, or it will look like a fit. This bounds what round 63 can claim on its own, and is worth keeping.

## 7. Leads for Root Composition to derive confinement rather than assume it

Ordered by how likely each is to work, most likely first. Each is judged on its own merits.

1. **A Root Composition Wilson loop, with the centre as the only ingredient (lead worth following).** The theory
   already has the colour centre (round 65), which is the Z₃ centre. The proved theorems that come nearest to confinement
   (Fröhlich 1979; Chatterjee 2020) are stated in centre terms, and the Z₃ theory is finite, whole-number and
   choice-free territory, which is where the repo's Lean library works best. What it would take: define the cost of
   carrying a colour-shifted state around a closed path on the theory's own grid; show it shrinks with the enclosed
   area for triality-moved states and not for whole-charge ones. That would turn round 63's first test from a reading into a result, and
   it is a geometric outcome (area against perimeter), as the repo's rules require. **Known risk, kept as a bound:**
   a bare Z₃ lattice theory in four dimensions *deconfines* at weak coupling (Creutz, Jacobs and Rebbi, 1979; the
   repo's own Bhanot–Rebbi citation shows finite subgroups of SU(3) freeze out the same way). So the area law will hold
   only if something in the theory keeps the centre "disordered" at the relevant scale. Finding out whether the axioms
   supply that, or do not, is useful either way.
2. **Centre sheets as the mechanism (likely, pairs with lead 1).** The centre-vortex picture is the best-supported
   mechanism on the lattice and is purely geometric: surfaces carrying a third of a turn, piercing loops. If Root
   Composition's composition of colour-centre turns produces sheet-like defects on its own (the turns-between, walls and grains rounds of 4.4.29.32.1.4 are the nearest neighbours), counting how often a random sheet pierces a loop gives the
   area law by a counting argument. New if derived; the counting itself is known.
3. **Strong-coupling surface counting (proved, but narrow).** The area law at strong coupling is a theorem with a
   pure counting proof (minimal tilings of the loop). Root Composition could reprove it in its own language quickly
   and constructively. Its limit: it proves confinement only on a coarse grid, and asymptotic freedom says real QCD is
   weakly coupled at short distances. Worth doing as a first, certain step and as a bound on what counting alone gives.
4. **Strong mass gap implies area law (conditional theorem).** If the theory ever gets its own decay-of-correlations
   result for the colour sector, Chatterjee's theorem turns it into confinement directly. Worth knowing as the bridge;
   the hard part is the gap itself, which is the open Clay half.
5. **Monopole condensation (less likely).** Depends on a gauge choice, and its clean proof lives in a supersymmetric
   theory the repo has no route to. Lower priority.
6. **Gribov–Zwanziger (least likely).** A statement about gauge-fixed propagators in the continuum, built on real-number
   functional methods. It does not fit the finite, constructive style the theory is built on.

## Assumptions

This is a review; nothing here is proved by the repo. The status of the October–November 2026 constructions is as
the reviewing committee and Quanta reported them by Dec 9 and Nov 30; they are two months old and could change. The
string-tension, glueball and transition numbers are lattice results read through QCD (unproven, in the repo's labels).
The quark mass readings are QCD-inferred. The potential figure is a schematic shape with typical numbers, not a fit.

## Known vs new

All of sections 2 to 6 are known physics and mathematics, with sources below. Section 5's match between round 63's first test
and the Standard Model's charge–triality relation is a known fact, newly reached from the theory's slots. Section 7's
leads are suggestions; a Root Composition derivation of the area law from the colour centre would be new if it came, and
the free-versus-bound reading of Koide's cone appears to be new (no published link between confinement and Koide was
found).

## Sources

- Clay problem statement: A. Jaffe and E. Witten, "Quantum Yang–Mills theory", Clay Mathematics Institute (2000).
- M. R. Douglas, "Report on the status of the Yang–Mills Millennium Prize problem" (2004),
  <https://ncatlab.org/nlab/files/Douglas-StatusOfYMMillenniumProb.pdf>
- Yang–Mills working group (Douglas, Gross, Jaffe, Klebanov, Nekrasov), statement, Oct 2026,
  <https://www.kitp.ucsb.edu/sites/default/files/YM_working_group.pdf>
- Yang–Mills working group repository and assessment, Nov 2026, <https://github.com/yang-mills-group/YM>
- YM mass gap status note, Nov 30, 2026, <https://ncatlab.org/nlab/files/YM-Mass-Gap-Status_2026-11-30.pdf>
- Quanta Magazine, "AI comes for quantum field theory, partially solving Yang–Mills Millennium problem", Dec 9, 2026,
  <https://quantamagazine.org/ai-comes-for-quantum-field-theory-partially-solving-yang-mills-millennium-problem-20261209>
- V. P. Nair, "Towards a proof of mass gap in 3d Yang–Mills theory", arXiv:2608.10133 (2026).
- W. Dybalski, Y. Tanimoto and A. Stottmeister, "Towards an understanding of the Yang–Mills existence and mass gap
  problem", arXiv:2612.00046 (2026).
- S. Chatterjee, "Yang–Mills on the lattice: new results and open problems" (lecture notes),
  <https://souravchatterjee.su.domains/beam-owps-trans.pdf>; "Strong mass gap implies quark confinement", lecture,
  <https://web.math.ucsb.edu/~drm/WHCGP/beam-confinement-3-WHCGP-trans.pdf>; paper: Comm. Math. Phys. (2021), arXiv:2006.16229.
- S. Cao, R. Nissim and S. Sheffield, "Expanded regimes of area law for lattice Yang–Mills theories", arXiv:2505.16585 (2025).
- R. Nissim, "U(N) lattice Yang–Mills in the 't Hooft regime", arXiv:2510.22788 (2025).
- K. Osterwalder and E. Seiler, Ann. Phys. 110 (1978) 440; J. Fröhlich, Phys. Lett. B 83 (1979) 195; B. Durhuus and
  J. Fröhlich, Comm. Math. Phys. 75 (1980) 103; A. Guth, Phys. Rev. D 21 (1980) 2291; J. Fröhlich and T. Spencer,
  Comm. Math. Phys. 83 (1982) 411; M. Göpfert and G. Mack, Comm. Math. Phys. 82 (1982) 545.
- M. Creutz, L. Jacobs and C. Rebbi, Phys. Rev. D 20 (1979) 1915; G. Bhanot and C. Rebbi, Phys. Rev. D 24 (1981) 3319.
- H. B. Meyer, "QCD at non-zero temperature from the lattice", arXiv:1512.06634 (2015).
- G. S. Bali and others (SESAM), "Observation of string breaking in QCD", arXiv:hep-lat/0505012 (2005).
- P. de Forcrand and M. D'Elia, "On the relevance of center vortices to QCD", arXiv:hep-lat/9901020 (1999).
- Z. Dehghan and M. Faber, "What do we know about the confinement mechanism?", arXiv:2412.10767 (2024).
- Particle Data Group, "Free quark searches" review (2026), <https://pdg.lbl.gov/2026/reviews/rpp2026-rev-free-quark-searches.pdf>
- P. Kim and others (Perl group), SLAC-PUB-12940 (2007), <https://www.slac.stanford.edu/pubs/slacpubs/12750/slac-pub-12940.pdf>
- D. Tong, "Line operators in the Standard Model", JHEP 07 (2017) 104, arXiv:1705.01853.
- J. Gao and M. Li (with extended Koide formulae), "Explorations of two empirical formulae for fermion masses",
  Eur. Phys. J. C 76 (2016), arXiv:1512.06349.
- A. Rivero, "New sum rules of the Koide type", arXiv:2606.10060 (2026).
- Y. Koide, Lett. Nuovo Cim. 34 (1982) 201; Phys. Lett. B 120 (1983) 161.
- G. 't Hooft, Nucl. Phys. B 138 (1978) 1; S. Mandelstam, Phys. Rep. 23 (1976) 245; N. Seiberg and E. Witten,
  Nucl. Phys. B 426 (1994) 19; V. N. Gribov, Nucl. Phys. B 139 (1978) 1; D. Zwanziger, Nucl. Phys. B 323 (1989) 513.

## Next steps

- Lead 3 first (certain, quick): restate the strong-coupling area-law counting in Root Composition Language, as a
  bound on what counting alone gives.
- Then lead 1: define the theory's own Wilson loop for the colour centre and test area against perimeter for
  triality-moved and whole-charge states, with the Z₃ deconfinement result as the known way it can fail.
- Before any further distance test of the bound reading, fix in the test which quark-mass definition it predicts.
