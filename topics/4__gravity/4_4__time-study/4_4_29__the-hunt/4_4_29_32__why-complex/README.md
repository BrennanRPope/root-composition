# Why complex: can the other axioms pick the complex rung?

**Tree [4.4.29.32-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.1 (why quantum needs i)

> Question (Dec 2, 2026, right after axiom 2's bare count was swapped for a flagged axiom 6, "values are complex", replaced later the same day, see What it means): can the complex-numbers axiom be derived? Background: axiom 6 pays twice. Complex 2×2 values give one time and three space directions (0.4.4 G3; C47), and quantum's amplitudes are complex (C61). A flag means it is a patch until something else forces it. The rungs it has to beat are the other division numbers: real, quaternion, octonion.

**Result. Up to two readings, the other axioms pick the complex rung. Octonions break the operation's grouping, a∘(b∘c) = (a∘b)∘c, which axiom 1 has (C01, Lean). Reals have no quarter turn of their own, and if each cell carries its own, two cells hold a joint record that half of no cell can read. Quaternions do have quarter turns, but a pair of quaternion cells has only a real centre, so no quarter turn can be shared by both cells and left alone by every local turn. The clock axioms ask for exactly that shared turn: energy is a turning rate (C70) and each point keeps its own zero (axiom 2) give one quarter turn J per system (3.1.8), and sync (axiom 3) makes neighbouring J's agree. Only complex numbers can hold it, and then local tomography, the known route to complex quantum theory, comes out instead of being put in. The two readings still assumed: the turns at a cell are multiplications by its values, and two cells combine as a product. With the maintainer's approval, those two readings replaced "values are complex" as axioms 6 and 7, now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15, so complex values are now a derived result. Since Dec 20, 2026 the Lean side runs over the constructive reals, free of choice, and includes the step from a shared quarter turn to complex values (one argument for every number system) and local tomography, 16 of 16; each cell's quarter turn and its being shared exactly are what is still argued (step 9).**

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

**8. Into Lean, with fractions (Dec 7, 2026).** The plan then was a finite or rational core with real-number models as its limit, so every number in the first Lean proof was a fraction and no real number was used. It proved W1 (octonions break grouping, `NumberJobs.oct_not_grouped`), W3 (no fraction squares to −1; a quaternion, or a joint value of two quaternion cells, that commutes with i and j at each cell is a plain number, so no shared quarter turn; two complex cells share one) and W2's hidden direction for two real cells (Y⊗Y weighs zero against every product of local reads, while over the complex numbers it is −σ_y⊗σ_y, a product of local reads). Only i and j are needed as local turns, which makes it stronger than the numerical search.

**9. Over the constructive reals, and the step from a shared turn (Dec 20, 2026).** The fractions of step 8 were core Lean's, whose lowest-terms lemmas reach the axiom of choice, and two pieces were still argued or only checked. Now ([`Lean_4_4_29_32__WhyComplex.lean`](../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_32__WhyComplex.lean) and page [9.2.5.4.54](../../../../9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_54__complex-from-constructive-reals/README.md)), all free of choice:
- *The numbers.* Every algebraic fact is proved once for any commutative ring where 2 has a half, and the rungs are taken over the constructive reals built on the choice-free fractions (`rungs_picked`). "No fraction squares to −1" became "no constructive real squares to −1" (`real_no_turn`): a square's bracket always holds a point at or above 0, so it can't also hold −1 and narrow.
- *From a shared turn to complex values, globally.* If a quarter turn J commutes with every value and J·J = −1, then a + bi ↦ a + b·J keeps sums and products, sends i to J and commutes with every value: the values carry the complex numbers as their scalars, for any ring of values, commuting or not (`complex_scalars_of_central_quarter_turn`, page 9.2.5.4.54). This replaces the Frobenius list of candidate rungs for that step: one argument for every number system at once. The rung exclusions stay as the reasons the other rungs can't host such a J.
- *Local tomography, 16 of 16.* A joint value of two complex cells that every product of local Pauli reads weighs zero is zero (`local_reads_see_every_joint_value`): each entry of the joint value, times 4, is a signed sum of four weights against products of the real reads 1, σx, Y and σz, and Y = i·σy turns the σy weights into those. So the 16 local-read weights fix the joint value, which for a Hermitian joint value is exactly its 16 real parameters. This was checks.py W2's count.
- The complex records here are the library's own: a joint value of two complex cells is a complex number with complex parts, `ComplexNumber (ComplexNumber R)`, a commutative ring (page 7.2.2), instead of a record of its own.

What the Lean doesn't do, and what it would take:
- *Each cell's quarter turn.* That every system turns by one quarter turn J with J·J = −1 is 3.1.8's five-line proof from the clock axioms (energy is a turning rate, C70; each point keeps its own zero, axiom 2). Its algebra is in Lean on 3.1.8 (`EnergyShift`, `Booking`), its analytic steps (a shift's effect is linear in the shift, continuity) are checked only. Deriving those analytic steps from the axioms' finite steps would close it.
- *The turn being shared exactly.* Axiom 3b says neighbouring zeros pull on each other; whether the pull settles to exact agreement is open (AXIOMS.md section 5). Two ways to close it: show the pull settles a quarter turn exactly (a quarter turn has only two values in a complex cell, i and −i, so any pull that brings neighbours closer than that gap would settle it); or derive 3.1.8's A6, a total energy shift has no owner (J⊗1 = 1⊗J, its algebra `Booking.booking`), from axiom 2's own zero read on the pair's record, which would make the shared turn not need sync at all.

## What it means

- Complex values are no longer a free choice among four. Given the two readings, axioms 1 to 3 pick them, so one fact is backed by three separate pressures: grouping, the clock's quarter turn, and sync.
- It ties the two jobs "values are complex" was holding, 3 + 1 and quantum's i, to the same cause: the shared quarter turn.
- **What changed (Dec 2).** "Values are complex" left the axioms, since it didn't read like an axiom, and the two readings found here went in as flagged axioms 6 (turns at a cell are multiplications by its values) and 7 (two cells combine as a product). Complex values, and with them the 1 + 3, became a core result (C82; docs/AXIOMS.md section 2.9). Axioms 6 and 7 are now turns as multiplications (C119, from 2b) and core results 2.13 to 2.15.

## Raw or unproven

No observations are fitted. The experimental verdict against real quantum mechanics (step 4) is cited as others' published reading of their own data, not refitted here.

## Assumptions

- The axioms as on docs/AXIOMS.md before Dec 2, with the then axiom 6 (values are complex) set aside.
- Reading 1: the turns available at a cell are multiplications by its values (axiom 6 from Dec 2 to Dec 15, 2026; now C119, from axiom 2b).
- Reading 2: two cells combine as the real tensor product of their values (now axiom 7, now core results 2.13 to 2.15).
- Sync (axiom 3) is read as settling to exact agreement of neighbouring quarter turns.
- 3.1.8's proof, with its premises read from C70 (checked) and axiom 2.
- The candidates are division rungs; split and dual rungs were handled on 4.5.5.1 (C47).
- W1 and W3 were numerical (random triples; a Newton search), and W2 counts parameters with a commutant over a symmetric basis. Since Dec 7, 2026 the rung exclusions are also proved in Lean (step 8), since Dec 20, 2026 over the constructive reals with the step from a shared turn and the 16-of-16 count (step 9); W2's parameter count for two real cells beyond the one hidden direction, and sync making the two turns one, stay checked only.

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
