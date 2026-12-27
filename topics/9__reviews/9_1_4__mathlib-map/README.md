# Mathlib map: what Mathlib already has that is ours

**Tree [9.1.4-S](../../../docs/TREE.md)** · solid · 9 Tools, maps, reviews › 9.1 Lean library and Mathlib

> **Names:** some words or symbols on this page (wall, twist) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**Verdict.** Mathlib already holds our operation at k = 1: it is Mathlib's *circle operation*
`x ∘ y = x + y + xy` (`PreQuasiregular`, `IsQuasiregular`, `quasispectrum`), and about 1,550 theorems
in 53 files are built directly on it (Unitization, the Neumann series, spectrum theory, the whole
non-unital continuous functional calculus). The links here show three new things on top of that:
every dial k ≠ 0 is the same monoid; the walls an element meets as the dial turns are exactly its
quasispectrum, flipped by λ ↦ −1/λ; and the Jacobson radical is exactly the elements that never meet
a wall at any dial.

Page: [page/index.html](page/index.html), a copy you can open in a browser.

## Files

Every module compiles with **no `sorry`** and only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); `Check.lean` prints them.

| File | What it links | Main theorems |
|---|---|---|
| `MathlibMap/CircleOperation.lean` | core `CircleOp.circK` ↔ Mathlib `PreQuasiregular` | `circ_eq_quasiregular_mul`, `circK_one_eq_quasiregular_mul`, `circK_scale_quasiregular_mul`, `Dial R k` monoid, `Dial.equivCircle : Dial R k ≃* PreQuasiregular R` (k a unit), `wayBack_iff_isQuasiregular` |
| `MathlibMap/Walls.lean` | walls of the dial ↔ `quasispectrum` | `dialAdd`, `HasWayBack`, `hasWayBack_iff_isQuasiregular`, **`not_hasWayBack_iff_mem_quasispectrum : ¬HasWayBack k a ↔ -k⁻¹ ∈ quasispectrum 𝕜 a`**, `mem_quasispectrum_iff_wall`, `not_hasWayBack_iff_mem_spectrum` (unital case) |
| `MathlibMap/Neumann.lean` | Mathlib's Neumann series ↔ "no wall near k = 0" | `hasWayBack_of_norm_mul_lt_one : ‖k‖‖a‖ < 1 → HasWayBack k a` (complete normed non-unital algebra) |
| `MathlibMap/Jacobson.lean` | `Ring.jacobson` ↔ "never meets a wall" | `wayBack_iff_isUnit`, **`mem_jacobson_iff_wayBack : x ∈ Ring.jacobson R ↔ ∀ k, ∃ b, circK k x b = 0`**, `wayBack_of_isNilpotent`, `wayBack_every_dial_field`. The first and last are also in the core library, without Mathlib or choice, since Dec 22, 2026 (`exists_undo_iff_slope_unit`, `undoableOnEveryDial_iff_eq_zero`, page [0.1.8](../../0__trunk/0_1_8__undo/README.md)), and the third since Dec 27, 2026, with the way back written out (`nilpotent_element_has_inverse_on_every_dial`, page [7.1.1](../../7__pure-math/7_1_1__abstract-algebra/README.md)) |
| `MathlibMap/Lucas.lean` | core `Patterns.lucas` at Q = 1 ↔ `Polynomial.Chebyshev.S` | `lucas_one_eq_S` |
| `MathlibMap/LeeYangBand.lean` | **statement only**: the Lee–Yang p-ball rule | `LeeYang.fieldFn`, `LeeYang.Holds`, `LeeYang.Rule`, `LeeYang.OpenBand` (propositions, not proved) |
| `MathlibMap/LeeYangStep.lean` | **statement only** (DRAFT, Nov 26): the step identity's consequences, from shape-dial-survey section N3 | `LeeYang.StepDown`, `LeeYang.TopStrip`, `LeeYang.TopStripReduces` (propositions, not proved) |
| `MathlibMap/LeeYangP3.lean` | **statement only** (DRAFT, Nov 26): Lee–Yang at roundness 3, from shape-dial-survey section "N3, p = 3" (computer-assisted on paper) | `LeeYang.RuleAtThree`, `LeeYang.StripAtThree` (propositions, not proved) |
| `MathlibMap/LeeYangP3Constants.lean` | **proved** (DRAFT, Nov 26): the whole-number constants behind the p = 3 certificate, from shape-dial-survey section "N3, p = 3 constants" | `one_sub_le_one_sub_cube`, `abs_log_le`, `pow_abs_log_le`, `integral_le_factorial` (∫₀¹ \|log(1 − x³)\|^k ≤ k!, with Euler's integral and integrability as hypotheses), `factorials_used`, `near_zone_error_terms`, `far_zone_whole_numbers` |
| `MathlibMap/LeeYangCore.lean` | **proved, conditional** (DRAFT, Nov 26; status reworded Dec 8 after review): the theorems hold only given the `Toolkit` fields, which carry the analysis, so the Lee–Yang rule itself is not proved in Lean; the shared core of the p = 1, 2, 3 proofs, from shape-dial-survey section "N3, refactor"; the cited theorems (Pólya, Krein, the break) are fields of a `Toolkit` structure | `holds_of_alternatesBelow`, `rule_of_alternatesBelow`, `holds_one`, `holds_two`, `holds_three`, `rule_three`, `not_evenWhole_three`, `holding_half_of_alternation` |
| `MathlibMap/LeeYangNearZone.lean` | **proved, conditional** (DRAFT, Nov 26; status reworded Dec 8 after review): `rule_range` and `rule_range8` hold only given the `Toolkit` and the certificate hypotheses; stage 1 of moving the near-zone check into Lean, from shape-dial-survey section "N3, near zone"; the far-zone and near-zone computer checks are named hypotheses (`FarCert`, `NearCert`), with the core's `Toolkit` | `taylor_cell` (the Taylor bound on a cell, by the comparison principle), `RunCert.nearAlt` (a run certificate gives alternation), `alt_of_near_far`, `alternates_of_near_far`, `alternatesBelow_range`, `holds_range`, `rule_range` (the rule for every 1.1 ≤ p ≤ 5, from the two certificates); section 5 adds `NearCert58`, `alternatesBelow_range8`, `holds_range8`, `rule_range8` (the same out to p = 8) |
| `MathlibMap/FaceDial.lean` | **proved** (DRAFT, Nov 26): the roundness dial aimed at a shape's faces, from `topics/2__shapes/2_2_4__shape-dials/`; first written without a Lean toolchain, compiled in CI on Nov 26 with no proof changed | `poly_subset_shape` (the polytope lies inside its shape at every whole-number p), `face_le_of_mem_shape`, `iInter_shape` (the polytope is the intersection of its shapes), `shape_two` (at p = 2 the shape is a ball) |
| `MathlibMap/DepthDerived.lean` | **proved** (DRAFT, Nov 26): Wythoff depth is derived, not a new dial, from `topics/2__shapes/2_2_4__shape-dials/` section 6; first written without a Lean toolchain, compiled in CI on Nov 26 after two fixes (Mathlib's name `Real.tendsto_one_add_div_rpow_exp`, and a closing `ring`), no statement changed | `argmax_add`, `argmax_smul_add` (the deepest corner of a Minkowski sum of corner shapes), `chance_complement`, `odds_rescale` (odds, not sizes, fix the shape), `face_to_temperature` (the face power tends to the exponential as the offset grows) |
| `MathlibMap/TopologyShapes.lean` | **proved** (DRAFT, Nov 26): topological shapes, holes and twists as whole-number picks, from `topics/2__shapes/2_2_4__shape-dials/` section 7; first written without a Lean toolchain, compiled clean in CI on Nov 26 with no proof changed | `chi_concat`, `euler_genus_add` (connected sum: Euler genus adds), `curvature_pos_iff`, `curvature_zero_iff`, `curvature_neg_iff` (Gauss–Bonnet forces the curvature's sign to be χ's), `chi_product`, `one_sub_chi_mul` (χ multiplies on products, so 1 − χ composes as x + y − xy) |
| `MathlibMap/KleinFlow.lean` | **proved** (DRAFT, Nov 26): fluid flow on a Klein bottle, from `topics/6__big-problems/6_2_6__klein-flow/`; first written without a Lean toolchain, compiled clean in CI on Nov 26 with no proof changed | `sum_eq_zero_of_odd`, `sum_comp_eq_zero_of_odd` (the twist makes total spin and every odd spin moment zero), `uniform_flow_klein_iff` (one steady sweep instead of two), `relation_odd_on_klein` (a steady flow's ω = F(ψ) has F odd), `quartic_moment`, `lone_vortex_maximises` (on the lowest shell the mixed quartic part peaks at the round lone vortex) |
| `MathlibMap/KleinBox.lean` | **proved** (DRAFT, Nov 27): the Klein bottle × circle inside the periodic box, from `topics/6__big-problems/6_2_6__klein-flow/6_2_6_1__periodic-box/`; written without a Lean toolchain, compiled clean in CI on Nov 27 (run 45955736148) with no proof changed | `glide_glide` (gliding twice is the 2π shift, so the box unfolds), `glideLin_det` (the glide reverses orientation), `tube_z_flips`, `tube_x_flips`, `tube_y_keeps` (which vortex tubes come back reversed) |
| `MathlibMap/Cell120.lean` | **proved** (DRAFT, Nov 29): the 120-cell and the three dodecahedral gluings, from `topics/2__shapes/2_2_4__shape-dials/` section 8; written without a Lean toolchain, built clean in CI's report-only step on Nov 29 (run 182) with no proof changed | `cell_corner_120` (Poincaré's space, 120°), `cell_corner_72` (Seifert–Weber, 72°), `cell_corner_180` (projective 3-space, 180°), `flat_corner`, `incidences_120cell` (double counting on the 120-cell), `gluing_chi` (χ = 0 for all three gluings) |
| `MathlibMap/ArgPrinciple.lean` | **proved** (Dec 11): the argument principle and Rouché's theorem on a circle, which Mathlib v4.37.0-rc1 does not have by name, assembled from Mathlib's parts (`extract_zeros_poles`, `logDeriv_finprod_zpow_eventuallyEq`, `circleIntegral.integral_sub_inv_of_mem_ball`, Cauchy's theorem, `HasDerivAt.clog`); written without a Lean toolchain, built clean in CI's Mathlib build on Dec 11 (run 48711432801) after two fixes; the slit form (the ratio f/g stays off the negative real axis), with the leash form as its corollary, built the same day (run 48716613775). Known math (Cauchy, Rouché); the Mathlib side of the zero count that [Round 7 of the proof-move showcase](../9_2_5__proof-moves/9_2_5_2__showcase/README.md) left open for Lee–Yang | `argument_principle` (∮ f′/f = 2πi × the zeros inside, with multiplicity), `rouche_slit` (f/g off the negative real axis on the edge gives the same count), `rouche` (the leash case ‖f − g‖ < ‖g‖), `no_zero_of_rouche_slit`, `no_zero_of_rouche` (if g has no zero inside, neither has f) |

77 theorems (19 ring-theory links, 7 for the p = 3 constants, 8 in the Lee–Yang core, 10 for the near zone, 22 for the shape dials, 6 for the Klein-bottle flow, 5 for the Klein box) plus the `Dial` monoid and its equivalence. Names follow the library's 1.0 names
(`CircleOp.circ`, `CircleOp.circK`). When the folder was added to the repo (Nov 26), its references to the
pre-1.0 names were ported, and its first three theorems were renamed from `multAdd_eq_circle`,
`wAdd_one_eq_circle` and `wAdd_scale_circle`.

`MathlibMap/LeeYangBand.lean` is a **statement only**: it defines the Lee–Yang p-ball rule (`Rule`)
and its open band (`OpenBand`) as propositions, using Mathlib's interval integral. It compiles, proves
nothing about them, and has no `sorry`. The proof work stays with the shape-dial thread.

## Build

```
lake exe cache get
lake build
lake env lean Check.lean
```

The lakefile pins Mathlib to tag `v4.37.0-rc1`, the same as `../../../lean-library-mathlib`, and points
`FusedAlgebra` at `../../../lean-library`. `lake-manifest.json` pins the same Mathlib commit as
`../../../lean-library-mathlib`. When it was written, the Mathlib cache server was out
of reach, so the needed Mathlib modules (interval integrals included) were built from source at Mathlib master commit `348837d`
(Nov 25, 2026, toolchain `v4.37.0-rc1`). The folder is now built on the pinned tag by the repo's Mathlib CI
(`.github/workflows/mathlib-build.yml`, steps "Mathlib map"), which also fails on any `sorry`.

## How the links read

- **k = 1 is the circle operation.** `circK 1 a b = a + b + ab`, Mathlib's `x ∘ y = y + x + xy`
  (commutative case). Scaling by k (`circK_scale`) carries any unit dial to k = 1, so every unit
  dial gives the same monoid (`Dial.equivCircle`).
- **Walls are the quasispectrum.** An element `a` has a way back at dial k (a two-sided
  ∘ₖ-inverse) unless `−1/k` lies in `quasispectrum 𝕜 a`. Turning the dial, the walls sit at
  k = −1/λ for the λ in the quasispectrum. For a matrix that is det(1 + kA) = 0.
- **Neumann.** Mathlib's `IsQuasiregular.of_norm_lt_one` (the geometric series) gives: no wall
  while ‖k‖‖a‖ < 1.
- **Jacobson.** `Ring.mem_jacobson_iff` (x ∈ J ↔ 1 + xy is a unit for all y) becomes: x is in the
  Jacobson radical exactly when it has a way back at every dial. In ℤ/12 these are {0, 6}.
- **Lucas.** Our Lucas sequence at Q = 1 is the Vieta–Fibonacci polynomial `Chebyshev.S`, so
  S_n(2x) = U_n(x) ties our pattern to Chebyshev's second kind.

## Figures

`figures.py` makes `figures/f2..f5`: what is built on the circle operation, walls along the dial,
the Jacobson grid for ℤ/12, and the open-problems map.
