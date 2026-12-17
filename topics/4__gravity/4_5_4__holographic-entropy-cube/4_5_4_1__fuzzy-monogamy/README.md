# Fuzzy monogamy: a soft minimal cut still obeys monogamy of mutual information (Dec 17, 2026)

**Tree [4.5.4.1-O](../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.5 Quantum-gravity bridges › 4.5.4 Holographic entropy cube · round 1 of [4.5.4](../README.md) (part 2 there) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

**What this is.** The write-up of one inequality first proved on page [4.5.4](../README.md) (part 2, Nov 25, 2026):
a soft (thermal) minimal cut still obeys monogamy of mutual information, at every softness. On Dec 17, 2026 Brennan
picked it from the research-avenues review ("Let's go ahead and start working on all three of those"), and then
"Keep pushing on all open threads". This page records the line-by-line check of the proof, a Lean file that turns its
one cited step into a derived one, an independent numerical check, the literature search and where the result stops.
Status: open. The proof is checked and every finite step is in Lean; the parts still open are listed at the end as
future work. Lean: [`Lean_4_5_4_1__FuzzyGriffiths.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_4_5_4_1__FuzzyGriffiths.lean),
building on [`Lean_4_5_4__FuzzyFrame.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_4_5_4__FuzzyFrame.lean).

Files: `checks.py` → `checks_output.txt` (exact arithmetic at 40 digits), `figures.py` → `figures/`
(256 colours). Both read the page's saved network K12b from `../results3.json`.

## 1. The statement, in pictures

![Fig 1](figures/fig1_sharp_vs_fuzzy.png)

Take any network with positive edge weights and four boundary regions A, B, C, O. In the graph models of holography
the entropy of a region T is the weight of the cheapest wall that separates T from the rest (left panel). Soften it at
a temperature h, letting every wall count with weight exp(−length/h):

  S_h(T) = −h log Σ_walls exp(−length/h)   (minus the same with T empty).

As h → 0 this is the min cut. For h > 0 it is the free-energy cost of a domain wall in a ferromagnetic Ising magnet,
and in the dictionary of Hayden, Nezami, Qi, Thomas, Walter and Yang (2016, arXiv:1601.01694; up to normalisation) it
is the *annealed* second Rényi entropy of a random tensor network with bond dimension D = e^(weight/h).

**Theorem.** For every network, every choice of positive weights and every h > 0,

  S_AB + S_BC + S_AC ≥ S_A + S_B + S_C + S_ABC   (monogamy of mutual information, I₃ ≤ 0).

Two equivalent forms: (i) the four-spin coefficient J_ABCO of the log of the terminals' joint law in any zero-field
ferromagnetic Ising model is ≤ 0; (ii) the eight-pinning inequality

  Z(++++) Z(++−−) Z(+−+−) Z(+−−+) ≤ Z(+++−) Z(++−+) Z(+−++) Z(−+++).

Why it matters here: monogamy is the rule that separates "has a geometric bulk" from "doesn't" in the holographic
entropy cone (page 4.5.4, where I₃ is the corner sum at k = −1). It was known in the sharp limit (min cuts, classical
gravity, D → ∞). This says the rule survives when the geometry is blurred into a thermal ensemble of walls, at any
finite softness.

## 2. The proof, step by step (as checked)

![Fig 2](figures/fig2_four_copies.png)

1. **Reformulate.** Glue each region into one spin. With O fixed, I₃ is the third finite difference of log Z over the
   eight labellings of A, B, C, and it equals −h · log(right side / left side) of (ii). Checked by hand, and to
   40 digits on 80 random networks (`checks.py`).
2. **Four copies.** A product of four partition functions is one partition function of four independent copies, each
   vertex carrying a vector σ ∈ {±1}⁴, with each terminal pinned to a column (Fig 2). Flipping every spin of copy 4 is
   a symmetry, after which the left side has O pinned at −v₄ and the right side at +v₄, with A, B, C at v₁, v₂, v₃ in
   both. Checked in Lean (`FuzzyFrame.flip_copy4`, `FuzzyFrame.oddFrame_orthogonal`). One point page 4.5.4 left
   unsaid: an edge straight between two terminals contributes the constant vᵢ·vⱼ = 0 to both sides, so it cancels.
3. **Rotate** (Ellis, Monroe and Newman 1976). In the orthogonal frame αᵢ = vᵢ·σ/2 the coupling σ·σ′ becomes
   Σᵢ αᵢαᵢ′, each pinned terminal pushes only its own coordinate, and the 16 spin values become the 8 sign vectors
   with α₁α₂α₃α₄ = +1 plus the 8 points ±2eᵢ (Fig 3, left; `FuzzyGriffiths.signs_quad`).

![Fig 3](figures/fig3_rotation.png)

4. **Expand.** Write exp(energy) as its power series. Every term is a product of α's with a positive coefficient; the
   sum over spins splits into single-site sums of products of α's, and every such sum is ≥ 0 on these 16 points. The
   O pin only flips the sign of terms with an odd number of O-edges, so right side − left side is a sum of
   nonnegative terms. In pictures: A, B and C push α₁, α₂, α₃ up, and the parity rule α₄ = α₁α₂α₃ makes α₄ lean up,
   never down (Fig 3, right). ∎

**Verdict of the check: the proof is correct.** No error was found.

## 3. The journey: what was cited, and what is now derived

Page 4.5.4 proved steps 1 to 3 by finite checks and *cited* step 4 as Griffiths' first inequality in Ginibre's form.
Two things could become stronger, and now are:

- **Moments for every exponent.** FuzzyFrame checked the single-site sums for exponents up to 3 and argued the rest in
  words. `FuzzyGriffiths.moment_nonneg_all_exponents` proves every exponent, by reading the 16 points as eight sign
  vectors plus eight axis points.
- **The Griffiths step itself.** The general theorem isn't needed: for this site, expanding the exponential is the
  whole argument. `griffiths_sum_nonneg` proves it on any multigraph with any number of vertices, repeated edges and
  loops allowed: each edge factor splits into four coordinate monomials (`Q_cons`), and once no edges are left the
  sum is a product of single-site moments (`sumConfigs_vprod`). `pinned_terminals` adds the four pinned terminals:
  W(+v₄) ≥ 0 and W(−v₄) = (−1)^d · W(+v₄), so the difference is ≥ 0.

All of it is core Lean over whole numbers and integers, with no real numbers. **The one step left outside Lean** is
analytic: exp has a convergent power series with nonnegative coefficients, so the sum can be taken term by term. It
is listed as an assumption below.

**A miss worth keeping.** The first run of the independent check reported a "violation" of −1·10⁻¹⁴. It came from
adding the edge weights in ordinary floating point before taking a 40-digit exponential. With the weights added at
40 digits, the smallest value over 400 networks is −6·10⁻³⁹, rounding at the working precision; networks where a
terminal is cut off give exactly 0. An exact-arithmetic check has to be exact from the first addition.

**A candidate move**, use count 1: "split an edge coupling into coordinate monomials" (σ·σ′ = Σᵢ αᵢ(σ) αᵢ(σ′),
then distribute; `Q_cons`). Recorded here so it isn't lost; not added to the move set.

## 4. Where it holds, and where it stops

![Fig 4](figures/fig4_evidence_and_edge.png)

- **Two states are essential.** With three states per site (Potts, the natural analogue for higher Rényi entropies)
  the same soft cut breaks monogamy: on page 4.5.4's network K12b, I₃ = +3.25·10⁻⁵ for 3 states and −1.53·10⁻⁴ for 2
  (`checks_output.txt`, 4/4 pass). The rotation in step 3 needs the two-state symmetry; this shows why.
- **Annealed, not quenched.** The tensor-network reading is the ratio of averaged traces, not the average Rényi
  entropy of a typical network.
- **Five regions** are open: the numerical searches on page 4.5.4 found no violation of the five-party facets beyond
  the uplift of monogamy, but there is no proof.

## Assumptions

- Positive edge weights, zero field, two states per site; the regions are disjoint sets of vertices.
- The power series of exp converges with nonnegative coefficients, so the expansion in step 4 can be taken term by
  term. Not derived here (Lean covers every finite step).
- The holography reading takes the graph-model and random-tensor-network dictionary as given (Hayden et al. 2016), in
  its annealed form. That reading is a model of entanglement, not a derivation of spacetime; label: unproven.
- The operation a ∘ₖ b is only a label here (I₃ is the corner sum at k = −1); the proof does not use it.
- The literature search read the 1970s correlation-inequality papers in abstract only.

## Known vs new

| Piece | Status |
|---|---|
| Monogamy for min cuts (h → 0) | Known: Hayden, Headrick and Maloney 2011; Bao et al. 2015 |
| Rényi-2 of random tensor networks as Ising free energies | Known: Hayden et al. 2016 |
| Four copies, rotation, Griffiths expansion | Known technique: Griffiths 1967; Ginibre 1970; Ellis, Monroe and Newman 1976 |
| Strong subadditivity for these soft entropies | Known in substance (FKG lattice condition) |
| Monogamy at every softness; J_ABCO ≤ 0 for every ferromagnetic Ising marginal; the eight-pinning inequality | **Not found in print** (about 20 searches across both literatures; treat as "not found", not "new"). Asked of Michael Walter (LMU) on Dec 17, 2026; no answer yet |
| Nearest relative | Ding, Song and Sun (arXiv:2107.09243), extended by Abdelghani, Bauerschmidt, Bodineau and Dagallier (arXiv:2609.08980): a boundary's influence on a spin is largest at zero field. Same family, different statement |
| Griffiths' first inequality for this site, in Lean | Known theorem (Ginibre 1970); this proof for the four-copy site is a re-derivation in integers |
| 3-state Potts breaks it | New here (explicit counterexample, network K12b) |

## Future work

What this could become, and what each step would take:

- **Close the last analytic step.** Derive term-by-term expansion of exp from the repo's own whole-number and fraction
  work (the exp and series moves on page 9.2.5.4), so the whole proof is derived and nothing is assumed.
- **A short standalone note** for people working on spacetime from entanglement and on correlation inequalities:
  theorem, four-step proof, Potts counterexample, Lean file. It would take the expert's answer on prior art and a
  full reading of Ellis, Monroe and Newman 1976 and Ellis and Newman 1978.
- **Five regions.** Try the same frame trick on the five-party cyclic inequality; it needs a 2⁵-copy frame with the
  right parity.
- **Quenched version.** Ask whether the typical (not averaged) Rényi-2 entropy obeys the same rule at finite D.
