# The bounds the Lee–Yang hand proofs need

**What this is.** A short list of the size bounds that the two Lee–Yang hand proofs lean on, each in plain words with
the known inequality it most likely rests on, and whether it is in moves (the proof language) yet. It is the
map for bound proof golf: build these as moves first, then write Lee–Yang itself in the proof language. Status: working
list, Dec 12, 2026, refreshed Dec 15, 2026 (the ladder below). Parents: [proof golf (9.2.5.3)](../topics/9__reviews/9_2_5__proof-moves/9_2_5_3__proof-golf/README.md)
and the Lee–Yang work on the
[shape-dial survey (2.2.5, section N3)](../topics/2__shapes/2_2_5__shape-dial-survey/README.md).

*Aim (Dec 11, 2026).* Prove the bound in the proof language, building it up from proved pieces. If something
keeps the language from expressing a step, that is worth knowing too. The ordinary-math proof is the reference; anything the language can't say is a gap in the language,
listed at the end.

The two halves meet at roundness p = 4: the Gamma-centre bound for p ≥ 4 and the Kummer leash for 1 < p ≤ 4. Both
are checked numerically; each still has hand steps open (see the survey page). Nothing here restarts them.

## The p ≥ 4 half (the Gamma centre and the steepest path)

| Bound, in plain words | Likely rests on | In moves? |
|---|---|---|
| The peak: the integrand's high point, times the width of its bump, is at most the full size. | **Proved on paper Dec 16, 2026** ([2.2.5](../topics/2__shapes/2_2_5__shape-dial-survey/README.md), B1): the gap is exactly a sum of Stirling remainders (Binet's function μ), and it splits into two areas that are each ≥ 0, by Binet's formula (positive kernel), the partial fractions of coth and Pólya's criterion (a falling, convex curve has a cosine area ≥ 0). Robbins' whole-number bound is not enough: the peak needs Γ at complex points | no: needs rungs 10 to 12 below; the constant C = log √(2π) (rung 4) is used |
| Stretch backward: along the exact steepest path the step length is at most 1. | **Proved on paper Dec 16, 2026** ([2.2.5](../topics/2__shapes/2_2_5__shape-dial-survey/README.md); checked independently by machine, not yet reviewed by a person): the drop is a chord integral of 1/((1 + rv)(1 + λrv)); in the wedge Re v ≥ 0, Re λv ≥ 0 both factors have size ≥ 1. Method: Olver ch. 4, Boyd 1994 (known). | no |
| Stretch forward, down to the half-turn: the step length is at most the real path's, which is at most 1 + √(L/q)·σ. | **Proved on paper Dec 16, 2026** (same page and status): the triangle inequality on the same chord. False past the half-turn, so the path is cut at depth min(pπ/2, π). | no |
| Far leg (Dec 16): past the forward path, run flat at depth pπ/2, where the far end x = 0 falls off fastest; at large s its share is exactly p^(1−p) of the centre. | Cauchy's theorem (a contour shift with no branch point crossed) and Watson's lemma (cited) | no: needs contour integrals of complex functions |
| Path located by hand (Dec 17): each point of the steepest path lies in a box worked out from σ alone, so the phase term W can be bounded without tracing the path. | The path's two exact relations (turning fixed, height down σ²/2) are a straight ray bent by q·log(1 − e^(−u)), and that bend is bounded by the disc of radius e^(−x); plus the stretch disc. Proved on paper; the legs' outward and inward motion is a trap in ζ = 1/(e^u − 1), whose walls the path's velocity can't cross. With the bend bounded over each box (two derivative signs), totals are under 1 from p ≈ 1.33 (0.75 at p = 2, 0.30 at p = 4), computed, matching the traced-path bound; below that the far end's own wave, not the location, is what's left ([2.2.5](../topics/2__shapes/2_2_5__shape-dial-survey/README.md), `gamma_bent_ray.py`) | no |
| Tails: the far ends add at most e^(−x), because log(1 + x) ≤ x. | The tangent line of log (concavity) | **yes** at fractions, Dec 12: log(1 + x) ≤ x and 1 + x ≤ eˣ for the numbers themselves ([9.2.5.4.1](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_1__exp-log-cos/README.md)); and the sum of the far ends, ∫ from X to infinity of e^(−t) = e^(−X), Dec 17 ([9.2.5.4.52](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_52__exp-tail/README.md)) |
| Adding the pieces of the path: the whole is at most the sum of the parts. | Triangle inequality | yes, squared form ([proof index](PROOF-INDEX.md), row "triangle inequality") |
| Splitting a product of a power and a fast-falling term into two bounded terms. | Young's inequality | **yes**: [9.2.5.3.13](../topics/9__reviews/9_2_5__proof-moves/9_2_5_3__proof-golf/9_2_5_3_13__young/README.md), Dec 12 |

## The 1 < p ≤ 4 half (the Kummer leash)

| Bound, in plain words | Likely rests on | In moves? |
|---|---|---|
| The weight ratio only grows, so the leash only tightens. | Convexity: sinh(z)/z increases | **yes**, Dec 17: y · sinh x ≤ x · sinh y with sinh a bracket of fractions ([9.2.5.4.46](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_46__sinh-over-argument/README.md)) |
| Near the middle, cos is squeezed between two cuts of its Taylor series. | Alternating series estimate (Leibniz) | **yes** for every finite cut: [9.2.5.3.14](../topics/9__reviews/9_2_5__proof-moves/9_2_5_3__proof-golf/9_2_5_3_14__alternating/README.md), Dec 12; and for cos itself when t² ≤ 2 (`cos_squeeze`, [9.2.5.4.1](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_1__exp-log-cos/README.md)) |
| The far bound: each end is at most its own size. | Triangle inequality | yes, squared form |
| Near p = 1: the error of the first terms is small. | Watson's lemma, with its error term | **yes** for real x, Dec 17 ([9.2.5.4.51](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_51__watson-error/README.md)); the complex form waits on rung 10 |
| A floor under the total: the big part minus the small part. | Reverse triangle inequality, \|M₁\| − \|M₀\| ≤ \|M\| | **yes**, squared form: [9.2.5.3.15](../topics/9__reviews/9_2_5__proof-moves/9_2_5_3__proof-golf/9_2_5_3_15__reverse-triangle/README.md), Dec 12 (candidate **yield lower bound by reverse triangle**; the one line from the triangle move only gives a ceiling form over the fractions, so the floor takes a tilted sum) |
| The end pieces in closed form. | Beta-function moments | no; Gamma for every number s is in moves ([9.2.5.4.33](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_33__gamma-of-number/README.md)), and swapping order and substitution too, so B(a, b) = Γ(a)Γ(b)/Γ(a + b) is reachable (ladder below) |

## Bounds used along the way

| Bound | Why | In moves? |
|---|---|---|
| AM–GM for n numbers | Underneath Young's inequality | yes: [9.2.5.3.12](../topics/9__reviews/9_2_5__proof-moves/9_2_5_3__proof-golf/9_2_5_3_12__am-gm/README.md) (yield power curve above tangent line) |
| Undoing a power keeps order | The last step of any bound proved on powers | yes: candidate **yield bases ordered like powers** (9.2.5.3.13) |
| Cauchy–Schwarz | Splitting an integral of a product | yes, plane case ([proof index](PROOF-INDEX.md)) |

## Gaps in the language

- **Limits: started Dec 12, 2026** ([9.2.5.4](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/README.md)). A number is now its brackets of fractions, and two candidate moves (yield upper bound of limit by every lower bracket end, yield lower bound of limit by every upper bracket end) carry a bound from every cut to the number; e is the first one built. exp and cos at every fraction and log(1 + x) for 0 ≤ x ≤ 1 followed the same day ([9.2.5.4.1](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_1__exp-log-cos/README.md)), with 1 + x ≤ eˣ and log(1 + x) ≤ x proved for the numbers themselves. Adding and multiplying numbers followed ([9.2.5.4.2](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_2__arithmetic/README.md)), then equality of numbers with the usual laws ([9.2.5.4.3](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_3__equality/README.md)) and the series product, exp (a + b) = exp a · exp b ([9.2.5.4.4](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_4__series-product/README.md)), then sin with cos² + sin² = 1 ([9.2.5.4.5](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_5__sin/README.md)) and log for every fraction y > 0 ([9.2.5.4.6](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_6__log/README.md)) and π as a number ([9.2.5.4.7](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_7__pi/README.md)) and i with e^(it) = cos t + i sin t ([9.2.5.4.8](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_8__i/README.md)) and angle addition ([9.2.5.4.9](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_9__angle-addition/README.md)) and cos and sin of a number ([9.2.5.4.10](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_10__cos-of-a-number/README.md)). Still open: integrals and Gamma.
- **Integrals and Gamma: done Dec 13 to 14, 2026.** Areas under curves and out to infinity
  ([9.2.5.4.14](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_14__integral/README.md) to 9.2.5.4.17), Γ(s) for every number s
  ([9.2.5.4.33](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_33__gamma-of-number/README.md)), Γ(s + 1) = s·Γ(s) (9.2.5.4.34), swapping the order of two
  areas (9.2.5.4.38) and Γ(1/2) = √π ([9.2.5.4.40](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_40__root-of-number/README.md)).
- **Γ at complex points** (Dec 16, 2026). The peak bound is proved on paper, but it compares Γ at 1 + is and a + is with Stirling's main terms, so it needs Γ off the real line (or its size as an infinite product); the language has Γ only at numbers above zero.
- **Complex numbers as pairs, and the helix t^(is)** (Dec 16, 2026, later). The centre and Binet's function now come from
  whole-number steps (rung 10), but those steps run at complex points: an area of a complex-valued curve (two areas, one
  for each part) and t^(is) = cos(s·log t) + i·sin(s·log t) at numbers. cos, sin, exp and log exist at fractions and
  numbers (P0656 to P0668), i² = −1 too. **Pair arithmetic at numbers done Dec 17, 2026**
  ([9.2.5.4.53](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_53__constructive-reals/README.md)):
  equal brackets glued into one number make numbers a commutative ring with `=`, so the library's complex record
  works with number parts. The area of a pair-valued curve and chord ≤ arc on the unit circle are not yet moves. Under the project's rule to derive rather than cite
  ([decisions](DECISIONS.md)), these are logged here as gaps, not assumed.
- **The steepest path itself** is defined by an equation with exp in it; without exp the path is not a thing the
  language can name.

## The ladder, from the most basic piece up (Dec 15, 2026)

The bound moves are built first, and anything they depend on before them, working from the most fundamental pieces
toward the more complex ones.

| Rung | Piece | Needs | Status |
|---|---|---|---|
| 0 | Triangle, reverse triangle, AM–GM, Young, Cauchy–Schwarz, alternating cut, tangent bounds, exp, log, cos, areas, Γ, Γ(1/2) = √π | the operation, brackets of fractions | in moves |
| 1 | A sum under a geometric series sits under its total (comparison test) | rung 0 | **done** Dec 15: candidate yield partial sum at most geometric series by termwise bound ([9.2.5.4.41](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_41__stirling-step/README.md)) |
| 2 | Robbins' step: (n + ½)·log(1 + 1/n) − 1 between 1/(3(2n + 1)²) and 1/(12n) − 1/(12(n + 1)) | rung 1, log's series | **done** Dec 15 ([9.2.5.4.41](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_41__stirling-step/README.md)) |
| 3 | Stirling with remainder: log n! = (n + ½)·log n − n + C + r(n), 1/(12n + 1) < r(n) < 1/(12n) | rung 2 added up (a telescope), log of a product | **done** Dec 15 (≤ form): yield aggregate bound by stepwise bound at dial 0 ([9.2.5.4.42](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_42__stirling-remainder/README.md)) |
| 4 | C = log √(2π) | rung 3, Γ(1/2) = √π through Wallis' product | **done** Dec 15, through Gamma: candidate yield cross moment bound by completed square (bell recipe) ([9.2.5.4.43](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_43__stirling-constant/README.md), [9.2.5.4.44](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_44__half-gamma-steps/README.md)); Wallis' integrals kept beside it as the source of yield close antiderivative of reciprocal ([9.2.5.4.45](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_45__wallis-sine-powers/README.md)) |
| 5 | sinh(z)/z increases (series with terms at or above 0 rises) | rung 0 | **done** Dec 17: candidate yield power sum monotone in argument for nonnegative coefficients ([9.2.5.4.46](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_46__sinh-over-argument/README.md)) |
| 6 | Beta moments, B(a, b) = Γ(a)Γ(b)/Γ(a + b) | Γ, swapping order, substitution | **done** Dec 17; 6a, Γ with a rate (∫ t^(s−1) e^(−ct) = c^(−s) Γ(s)), **done** Dec 17 ([9.2.5.4.47](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_47__gamma-with-rate/README.md)); 6b, B(a, b) as a number, **done** Dec 17 ([9.2.5.4.48](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_48__beta-of-number/README.md)); 6c, part 1, rows equal columns for a rising-times-falling surface on a rectangle, **done** Dec 17 ([9.2.5.4.49](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_49__swap-rising-falling/README.md)); 6c, part 2, B(a, b)·Γ(a + b) = Γ(a)·Γ(b) on the quarter-plane, **done** Dec 17 ([9.2.5.4.50](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_50__beta-times-gamma/README.md)) |
| 7 | Watson's lemma with its error; the far ends' sums | rungs 0 and 6, areas out to infinity | Watson's lemma with its error **done** Dec 17 ([9.2.5.4.51](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_51__watson-error/README.md)), real form, for every x above 0; the far ends' sums **done** Dec 17, ∫ from X to infinity of e^(−t) = e^(−X) ([9.2.5.4.52](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_52__exp-tail/README.md)) |
| 8 | The steepest path as an object, and its step bounds | exp and log of a number on a path | open |
| 8a | The two stretch lemmas as inequalities on regions (no path): \|Ψ(v)\| ≤ \|λ\|\|v\|²/2 in the wedge; \|Ψ(v)\| ≤ Ψ_L(−\|v\|) in the box | complex log, one rational integral on [0, 1], triangle inequality | open; proved on paper Dec 16, 2026 |
| 9 | The peak bound, then Lee–Yang in moves | rungs 3 to 8, and 10 to 12 for the peak | open; the peak bound is proved on paper (Dec 16, 2026) |
| 10 | Γ at complex points, z = x + is with x > 0 (or its size as a product, \|Γ(x + is)\|² = Γ(x)²·Π (1 + s²/(x + n)²)⁻¹), and Binet's formula μ(z) = ∫ k(t) e^(−zt) dt | Γ, areas, cos and sin at numbers | open (added Dec 16, 2026: the peak needs it); Dec 16, later: the centre B(1 + is, a) needs no Γ (shift by parts, whole-number Beta values, chord ≤ arc for the far tail), and Binet's function is Robbins' step (rung 2) summed as an area, μ(z) = ∫₀^∞ (½ − {t})/(z + t) dt, proved on paper ([2.2.5](../topics/2__shapes/2_2_5__shape-dial-survey/README.md)); in moves it needs complex numbers as pairs (**done** Dec 17, [9.2.5.4.53](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_53__constructive-reals/README.md): numbers glued into a ring, complex numbers over them) and t^(is) as cos and sin of s·log t |
| 11 | The partial fractions of the Binet kernel, k(t) = Σ 2/(t² + (2πn)²) (Euler's partial fractions of coth) | rung 0, sums of areas | open (added Dec 16, 2026); assumption until derived |
| 12 | Pólya's criterion: a falling, convex curve has a cosine area ≥ 0 (by parts twice) | areas by parts, cos | open (added Dec 16, 2026); assumption until derived. The whole-step form, 12a, is **done** Dec 27, 2026: falling, convex weights on a turning arrow give a total of shadows that is never negative, because it equals the bends times squared lengths ([9.2.5.4.55](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_55__falling-convex-weights/README.md)). Left for the curve: shrink the steps, with cos and sin at numbers for the turn, and bound the tail |

## Known vs new

Every bound on this list is known math (sources in the tables). What is ours: sorting them by what the two Lee–Yang
halves need, and proving them as moves. No claim here is new.
