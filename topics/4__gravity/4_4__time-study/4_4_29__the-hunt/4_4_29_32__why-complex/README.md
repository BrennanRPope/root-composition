# Why complex: can the other axioms pick the complex rung?

**Tree [4.4.29.32-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.1 (why quantum needs i)

> Brennan, Dec 2, 2026, right after swapping axiom 2's bare count for a flagged axiom 6, "values are complex" (replaced at 05:48, see What it means): "Let's try to derive the complex numbers axiom". Background: axiom 6 pays twice. Complex 2×2 values give one time and three space directions (0.4.4 G3; C47), and quantum's amplitudes are complex (C61). A flag means it is a patch until something else forces it. The rungs it has to beat are the other division numbers: real, quaternion, octonion.

**Result. Up to two readings, the other axioms pick the complex rung. Octonions break the operation's grouping, a∘(b∘c) = (a∘b)∘c, which axiom 1 has (C01, Lean). Reals have no quarter turn of their own, and if each cell carries its own, two cells hold a joint record that half of no cell can read. Quaternions do have quarter turns, but a pair of quaternion cells has only a real centre, so no quarter turn can be shared by both cells and left alone by every local turn. The clock axioms ask for exactly that shared turn: energy is a turning rate (C70) and each point keeps its own zero (axiom 2) give one quarter turn J per system (3.1.8), and sync (axiom 3) makes neighbouring J's agree. Only complex numbers can hold it, and then local tomography, the known route to complex quantum theory, comes out instead of being put in. The two readings still assumed: the turns at a cell are multiplications by its values, and two cells combine as a product. On the word (05:48) those two readings replaced "values are complex" as axioms 6 and 7, now core results 2.11 and 2.13 to 2.15, so complex values are now a derived result.**

![Four panels. 1: the ladder, octonions, quaternions and reals ruled out, complex survives. 2: the operation's grouping on each rung, rounding-sized for real, complex and quaternion, 250 for octonion. 3: two real cells with separate turns hold 32 parameters with only 16 reachable by reads at each cell; with turns synced, 16 of 16. 4: the size of a pair's centre: real 1, complex 4, quaternion 1; a shared quarter turn only for complex](figures/wc1_why_complex.png)

## The journey

**1. The question in the axioms' own terms.** The then axiom 6 picked a rung of the Cayley–Dickson ladder (real, complex, quaternion, octonion, each built by doubling the last). The test: does anything already in the axioms throw out the other three, and if so, what is left assumed? Rule-it-out first: if the reals or quaternions survived every check, axiom 6 would be a free choice and the flag would stay.

**2. Octonions: out by axiom 1 (W1).** The operation a ∘ₖ b = a + b + k·ab groups, a∘(b∘c) = (a∘b)∘c, over any commutative ring (C01, Lean), and the axioms lean on that grouping for every chain of steps. On random values the grouping holds to rounding on the real, complex and quaternion rungs (about 10⁻¹⁴) and fails on octonions by 250. **Ruled out** by axiom 1 itself. (Frobenius 1877: the only associative division numbers over the reals are real, complex and quaternion, so nothing else is in the race.)

**3. Where the quarter turn comes from.** The clock axioms carry two premises of a known five-line proof (3.1.8, solid): energy is a turning rate (C70, "the price of energy at a place is its clock rate") and only energy differences matter (axiom 2: each point keeps its own zero of turn, no shared clock). From those two, every dynamics of a system turns by one and the same quarter turn J, with J² = −1, that commutes with every Hamiltonian. In 3.1.8 the sharing across a whole world was an extra premise. Here it is axiom 3: neighbouring frames tend to agree, so neighbouring J's do.

**4. Reals: out (W2).** A real cell has no quarter turn among its values, so it has to carry one as extra structure, and then each cell has its own. A cell with its turn has 4 observables (a qubit's I, X, Y, Z). Two cells with separate turns, which is real quantum mechanics, hold a joint state with 32 parameters, but reads at each cell reach only 16: 16 parameters are a record no local read can see. Sync the two turns to one (the joint values where J_A = J_B, an 8-dimensional real space, which is C⁴; |J_A − J_B| = 0 there) and the joint state has 16 parameters, all 16 reachable by reads at each cell. Nothing hidden. That property is local tomography (Hardy 2001; Masanes and Müller 2011), the usual axiom for complex quantum theory; here it comes out of the sync. Real quantum mechanics is also ruled out by experiment (Renou et al. 2021; the 2022 network tests by Li et al. and by Chen et al.; see [3.1.12](../../../../3__quantum/3_1__why-i/3_1_12__rotation-test/README.md)). **Ruled out.**

**5. Quaternions: out (W3).** A quaternion cell has plenty of quarter turns (any unit imaginary quaternion squares to −1). The trouble is the pair. Two cells combine as a product, and the values of a pair of quaternion cells (16 dimensions, which is all 4×4 real matrices) have a centre, the part untouched by every local turn, of size 1: the real numbers. A Newton search over the pair's values finds no central J with J² = −1. A pair of complex cells has a 4-dimensional centre that holds i at A and i at B, and sync makes those one. Reals have a centre of size 1 too, and nothing to share. So step 3's shared J has nowhere to live in a quaternion world. This is the known trouble with combining quaternionic systems (Adler 1995; Baez 2012). **Ruled out.**

**6. What survives (W4).** Complex numbers. 2×2 Hermitian values on each rung have determinant t² − z² − |w|² with w on the rung: real gives one time and two space, complex one time and three space, quaternion one time and five space (Kugo and Townsend 1983). The survivor of steps 2 to 5 is the rung with 3 + 1, and the operation's wall det(I + kX) = 0 on it is the light cone (0.4.4, G4).

**7. The misses, kept.** The test didn't come out clean, and the gaps are the point of the page.
- *The readings.* Ruling out quaternions needs "two cells combine as a product" (real tensor product), and the whole argument needs "the turns available at a cell are multiplication by its values". Neither is stated in the axioms. The log having neighbours (axiom 4's thread, not place) suggests the first; nothing yet derives the second.
- *Tending to agree is not agreeing.* Axiom 3 says frames tend to agree. Step 4 needs the two J's to agree exactly. Exact agreement is read here as where sync settles; if they never quite settle, a small real-QM-like hidden record remains.
- *3.1.8's premises.* "Only differences matter" is read off axiom 2's own zero, and "energy is a turning rate" is C70, a checked result rather than a theorem.

**8. Into Lean, with fractions (Dec 7, 2026).** Brennan, to proving this in Lean: "I'd like to do both ... let's just go ahead and go with any recommended work next". The same morning he had set the plan of a finite or rational core with real-number models as its limit, so every number in the proof is a fraction; no real number is used. What is now proved ([`Lean_4_4_29_32__WhyComplex.lean`](../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_29_32__WhyComplex.lean)):
- *W1:* octonions break grouping (`NumberJobs.oct_not_grouped`, already proved on 0.4.4.1).
- *W3, reals:* no fraction squares to −1, so a real cell has no quarter turn (`real_no_turn`).
- *W3, quaternions:* a quaternion that commutes with i and j is a plain number (`quat_central`); a joint value of two quaternion cells that commutes with i and j at each cell is a plain number too (`pair_central`); so no quarter turn can be shared (`quat_pair_no_shared`). Only i and j are needed as local turns, which makes it stronger than the numerical search.
- *W3, complex:* i at either cell commutes with every joint value of two complex cells and squares to −1 (`complex_pair_shared`).
- *W2, reals hide a record:* for two real cells the joint value Y⊗Y (Y the real quarter turn) is symmetric and nonzero, and every product of local reads weighs it zero (`rebit_hidden`), so two joint states differing by it look the same to every local read. Over the complex numbers that direction is −σ_y⊗σ_y, a product of local reads (`hidden_is_local_over_complex`).
- All together: `rungs_picked`.

What the Lean doesn't do, kept as checked: that local reads of two synced complex cells reach all 16 joint values, and that sync makes the two cells' quarter turns one. The quarter turn itself is still the clock axioms' reading (3.1.8, C70), and the joint is axiom 7's product (now core results 2.13 to 2.15), so the result still rests on axioms 6 and 7, now core results 2.11 and 2.13 to 2.15.

## What it means

- Complex values are no longer a free choice among four. Given the two readings, axioms 1 to 3 pick them, so one fact is backed by three separate pressures: grouping, the clock's quarter turn, and sync.
- It ties the two jobs "values are complex" was holding, 3 + 1 and quantum's i, to the same cause: the shared quarter turn.
- **What changed (Dec 2).** Brennan: "remove the axiom of use complex numbers because it doesn't really read like an axiom, and then put in place of that axiom the 2 things we found that would make it fall right out." So "values are complex" left the axioms, and the two readings went in as flagged axioms 6 (turns at a cell are multiplications by its values) and 7 (two cells combine as a product). Complex values, and with them the 1 + 3, are now a core result checked numerically (C82; docs/AXIOMS.md section 2.9). The next release is a minor version.

## Raw or unproven

No observations are fitted. The experimental verdict against real quantum mechanics (step 4) is cited as others' published reading of their own data, not refitted here.

## Assumptions

- The axioms as on docs/AXIOMS.md before Dec 2, with the then axiom 6 (values are complex) set aside.
- Reading 1: the turns available at a cell are multiplications by its values (now axiom 6, now core result 2.11).
- Reading 2: two cells combine as the real tensor product of their values (now axiom 7, now core results 2.13 to 2.15).
- Sync (axiom 3) is read as settling to exact agreement of neighbouring quarter turns.
- 3.1.8's proof, with its premises read from C70 (checked) and axiom 2.
- The candidates are division rungs; split and dual rungs were handled on 4.5.5.1 (C47).
- W1 and W3 were numerical (random triples; a Newton search), and W2 counts parameters with a commutant over a symmetric basis. Since Dec 7, 2026 the rung exclusions are also proved in Lean, with fraction parts (see step 8); W2's full counts and sync making the two turns one stay checked only.

## Known vs new

- **Known:** Frobenius 1877 and Hurwitz 1898 (division numbers); Stueckelberg 1960 (real quantum theory needs a shared i); Adler 1995 (quaternionic quantum mechanics and its composite trouble); Wootters 1990, Hardy 2001, Masanes and Müller 2011 (local tomography picks complex); Baez 2012 (division algebras and quantum theory); Kugo and Townsend 1983 (division numbers and spacetime dimension); Renou et al. 2021 and the 2022 experiments (real QM ruled out); 3.1.8's quarter-turn proof follows Stueckelberg, Aste 2019 and Vaughan 2026.
- **Ours (reframing):** reading the shared quarter turn as the clock axioms plus sync, so local tomography is an output of axiom 3 rather than an input; one axiom set throwing out each rival rung by a different axiom.
- Row C82 in [CLAIMS.md](../../../../../docs/CLAIMS.md).

## Checks

`python3 tools/run_checks.py topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/checks.py` (a few seconds) writes `checks_output.txt` and `results.json`; `python3 figure.py` in this folder redraws the picture.

## Sources

- F. G. Frobenius, J. Reine Angew. Math. 84, 1 (1878); A. Hurwitz, Nachr. Ges. Wiss. Göttingen, 309 (1898).
- E. C. G. Stueckelberg, Helv. Phys. Acta 33, 727 (1960).
- S. L. Adler, *Quaternionic Quantum Mechanics and Quantum Fields* (Oxford, 1995).
- W. K. Wootters, in *Complexity, Entropy and the Physics of Information* (1990); L. Hardy, [arXiv:quant-ph/0101012](https://arxiv.org/abs/quant-ph/0101012) (2001); Ll. Masanes and M. P. Müller, New J. Phys. 13, 063001 (2011).
- J. C. Baez, Found. Phys. 42, 819 (2012) ("Division algebras and quantum theory").
- T. Kugo and P. Townsend, Nucl. Phys. B 221, 357 (1983).
- M.-O. Renou et al., Nature 600, 625 (2021); Z.-D. Li et al., Phys. Rev. Lett. 128, 040402 (2022); M.-C. Chen et al., Phys. Rev. Lett. 128, 040403 (2022).
