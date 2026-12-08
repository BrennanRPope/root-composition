# a history of the operation a ∘ₖ b = a + b + k·ab, before this repo

**Tree [0.6-O](../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.6 Where the operation appeared before (history)

> **Names:** some words or symbols on this page (wall, lift, circle operation, ρ, κ, q) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

*Nov 30, 2026.* Part of Root Composition Theory (repo: root-composition). Status: open, a literature review. Every
appearance below is someone else's published work; the only things this page adds are the order they are put in, the
k each one sits at, and one lead (section 6).

Asked for by Brennan on a call (math channel, Nov 30), in his words, lightly cleaned: "I want to run an analysis on all
the different ways this law is described in different places, and then put that summary together ... a history of this
law before now ... it's getting a full treatment here." Earlier the same day he mentioned that the operation "turned out
to be something from an old paper from 2000"; section 5 says which paper that most likely is.

**The short answer.** The operation is old and has been found many times: by Pascal and Fermat for "at least one" chances
(1654), by ring theorists as the circle composition (1940s), by topologists as the multiplicative formal group, by fuzzy
logic and medical expert systems, by Tsallis's entropy (1988) and by quantum-gravity models of a maximum momentum
(1991–94). Several fields already treat k as a dial: Popa groups (1965), Sugeno's λ-measure (1974), Tsallis's q (1988),
Coleman and McGuinness (1991). What I did not find anywhere is one dial k carried across all of these fields at once,
read as the same scaling about the wall −1/k. That grouping is this repo's, and the history opens one lead worth
following: the functional-equation family around Popa groups and the Gołąb–Schinzel equation.

![Timeline](figures/fig1-timeline.png)

*Figure 1. Where the operation turned up, by field and year. Filled dots were checked for this page (a source read here, or by
an earlier repo page that read it). Hollow dots are standard attributions I did not re-read. The scale is squeezed before
1900. Kaniadakis's κ-sum (2002) is left off on purpose: it is a different law (section 4).*

## 1. How I searched

The search went in the order below, and the misses are kept because they show where the edges are.

1. **The repo's own notes first.** The names review ([THEORY-NAME.md](../../9__reviews/9_4_1__names-review/THEORY-NAME.md)), the dial names
   page ([affine-names](../0_1_4__affine-names/)), the crawl map ([crawl-map](../../9__reviews/9_5_2__crawl-map/)), the κ-Poincaré page
   ([why-i/kappa-poincare](../../3__quantum/3_1__why-i/3_1_6__kappa-poincare/)), the known-math gallery
   ([known-math-gallery](../0_5__known-math-gallery/)) and the prior-art audit
   ([forces-as-curvature/prior-art-audit](../../4__gravity/4_2_5__forces-as-curvature/prior-art-audit/)) already name most of the
   fields. What they never did was put them in time order, or ask who treated the operation as a family rather than a tool. So
   the first finding is that the repo already knew most of the "where" and none of the "when".
2. **The 2000 paper.** I searched our past conversations for it. The transcript shows Brennan's remark and an honest "I
   don't know which paper he means". The likeliest match is our own Nov 27 prior-art check, which reported "the physics
   program built on the one law is already in print (Nesterov and Sabinin, 2000)". I also checked two other papers posted
   in December 2000 that fit (section 5).
3. **Field by field.** For each field the brief and the repo named, I looked for the first use, the field's own name and
   its k. Then I looked for fields nobody had named yet.
4. **New to the repo.** Four things turned up that no repo page mentions: Popa groups and the Gołąb–Schinzel equation
   (functional equations, 1959–68, revived in regular-variation theory since 2014), MYCIN's certainty factors (1975),
   and Abe's general composable entropy (December 2000).
5. **Dead ends and corrections.**
   - The Encyclopedia of Mathematics page on quasi-regular rings gives the circle composition as x + y + xy but names no
     originator. The repo's "Perlis 1942, Jacobson 1945" comes from its own names review, and I did not re-read Perlis or
     Jacobson, so those dots are hollow.
   - The wikidoc page I meant to use for Sugeno's λ-measure failed to load. Sugeno's rule is cited from the repo's
     dial-names page and standard references; his 1974 thesis was not opened.
   - Abe's paper does not say the operation is the *only* entropy rule consistent with equilibrium. It says the most general
     rule is the operation after a change of variable H (his Eqs. 33–34), with the plain law as the simplest case. I had
     expected the stronger claim; the weaker one is what's in print.
   - Amelino-Camelia's December 2000 DSR paper, in the part that was read, gives deformed boosts and conservation rules
     but no explicit maximum-momentum composition law. The κ-Poincaré match with k = −1/κ comes from Majid and Ruegg's
     basis (1994), as the repo's κ-Poincaré page already says.
   - Kaniadakis's κ-sum and relativistic velocity addition are not the operation (section 4). Cole–Hopf is kin, not the operation: it
     uses the same move (take the log of a lift) on a differential equation.

## 2. What each field calls it

| Field | Its name for the operation | Who, when | k | What they used it for | Treated as a general family? |
|---|---|---|---|---|---|
| Probability | chance of "at least one", 1 − (1 − p)(1 − q) | Pascal and Fermat, 1654 (de Méré's dice problem) | −1 | gambling odds; later reliability and noisy-OR in Bayesian networks | no |
| Money | compound growth, stacked discounts | centuries old (not dated here) | 1 | interest, inflation, returns | no |
| Geometry | homothety (scaling about a centre) | Chasles, 1827 (the word) | any | the operation is doing one scaling about −1/k and then another | the geometry is general; the operation wasn't written this way |
| Physics, waves | stacking shifts as 1 + z | Doppler 1842; cosmological redshift (standard) | 1 | combining a galaxy's motion with cosmic expansion | no |
| Optics | two thin lenses, P₁ + P₂ − g·P₁P₂ | Gullstrand (date not checked) | −g, the gap | lens design | no |
| Ring theory | circle composition, quasi-regular product, adjoint operation | Perlis 1942, Jacobson 1945 (not re-read); Chick's thesis 1996; Coleman and Easdown 2002 | 1 (some books use −1) | the Jacobson radical; radical rings | inside rings only, at one k |
| Formal groups, topology | the multiplicative formal group law x + y + xy | formal groups: Bochner 1946 (not re-read); complex K-theory's law: Quillen 1969 (seen in search) | 1 (or βxy) | cobordism, K-theory, number theory | yes, formal groups are a general theory; the operation is one member |
| Functional equations | Popa groups, x ∘ρ y = x + y + ρxy; the Gołąb–Schinzel equation | Gołąb and Schinzel 1959; Popa 1965; Javor 1968; Ostaszewski and Bingham 2014 on | ρ, a dial | solving f(x + y·f(x)) = f(x)·f(y); unifying regular variation | **yes**, ρ is a dial that runs from addition (ρ = 0) to multiplication |
| Associativity | a generated law, f⁻¹(f(x) + f(y)) | Aczél 1948 | any | proving every such law is addition in disguise | yes, the whole class at once |
| Fuzzy measures | the λ-rule, g(A ∪ B) = g(A) + g(B) + λ·g(A)g(B) | Sugeno 1974 (thesis not opened) | λ > −1 | measuring evidence that isn't additive | yes, λ is a dial |
| Expert systems | combining two certainty factors, CF₁ + CF₂ − CF₁·CF₂ | Shortliffe and Buchanan 1975 (MYCIN) | −1 | medical diagnosis from rules | no |
| Entropy | pseudo-additivity, S(A,B) = S(A) + S(B) + (1 − q)·S(A)S(B) | Havrda and Charvát 1967 (same entropy); Tsallis 1988; Abe Dec 2000 | 1 − q | non-extensive statistical mechanics | yes, q is a dial; Abe gives the most general form |
| Entropy, algebra | q-sum x ⊕q y = x + y + (1 − q)xy, with q-product and q-calculus | Nivanen, Le Méhauté and Wang 2003; Borges 2004 | 1 − q | a full arithmetic for Tsallis statistics | yes, a whole calculus on the dial |
| Formal groups, entropy | group entropies | Tempesta 2011 | many | entropies classified by formal group laws, tied to zeta functions | yes |
| Rational laws, classified | (x + y + cxy)/(1 − dxy) | Coleman and McGuinness 1991 | c (our k), with d | classifying every rational formal group law | **yes**, the whole (k, d) plane |
| Quantum gravity | collinear momentum composition in κ-Poincaré; maximum momentum | Lukierski, Ruegg, Nowicki, Tolstoy 1991; Majid and Ruegg 1994 | −1/κ | a Planck-scale cap on momentum (the wall is κ) | the momentum group is general; the 1D law isn't singled out |
| Quantum gravity, curvature | loops whose non-associativity is curvature, (ζ + η)/(1 − ζ̄η/R²) | Nesterov and Sabinin 2000 | 0 (this is the d direction) | building curved space and de Sitter from a composition law | yes, for the d dial |
| Lean | `PreQuasiregular`, written y + x + xy | Mathlib (date not checked) | 1 | quasispectrum, Jacobson radical | no |

![k on one dial](figures/fig2-k-on-one-dial.png)

*Figure 2. Each field sits at its own k. The fixed-k fields cluster at k = −1 (chances and evidence) and k = 1 (growth,
stretching, ring theory). The fields that already carry a dial cover a stretch of it. κ-Poincaré's k is tiny and
negative, which is why its wall, the maximum momentum, is so far away.*

## 3. Two clusters, and why

Most fields that found the operation found it at k = −1 or k = 1, and for the same two reasons.

- **k = 1 is "things that multiply, written as changes".** A growth of 10% is a factor 1.1; two factors multiply; the
  change is the operation at k = 1. Compound interest, redshift stacking and ring theory's circle composition are all this.
- **k = −1 is "chances that multiply, written as what's left".** "At least one" is one minus the chance that none
  happens, and "none" multiplies. MYCIN's certainty factors, the probabilistic sum in fuzzy logic and noisy-OR are all
  this.
- **The flip carries one cluster to the other.** The repo's flip x ↦ x/(1 + kx) sends ∘ₖ to ∘₋ₖ, which is how odds and
  probabilities trade places. Historically the two clusters were found separately; they are mirror images.

The fields with a real dial (Sugeno, Tsallis, Popa, Coleman–McGuinness) all came later, and each found the dial for its
own reason: Sugeno to measure evidence, Tsallis to bend entropy, Popa to solve a functional equation, Coleman and
McGuinness to classify formal groups. I did not check who cited whom, but the four use different letters and
different names for the same law, which suggests they grew up apart.

## 4. Look-alikes that are not the operation

- **Relativistic velocity addition**, (u + v)/(1 + uv/c²), has a denominator. It sits at (k, d) = (0, −1/c²) on the
  repo's plane, the d direction, not on the k line. The known-math gallery records this as a miss with two repairs.
- **Kaniadakis's κ-sum** (2002), x√(1 + κ²y²) + y√(1 + κ²x²), is relativistic momentum addition along a line. It is not
  rational, so it is not on the (k, d) plane at all. It shares a Greek letter with κ-Poincaré and nothing else.
- **Nesterov and Sabinin's loop** (2000) is the d-direction sibling, not ∘ₖ itself (section 5).
- **Cole–Hopf** (Hopf 1950, Cole 1951) turns Burgers' equation into the heat equation with u = −2ν·(log φ)ₓ. It is the
  same move as the lift, a logarithm of something that multiplies, but no a + b + k·ab appears. The fluid-lens work found
  the same: the swirl layer is correct but saves no work.

Every one-number law becomes plain addition after a ruler change (Aczél 1948). So a field "matching the operation" in one
dimension is cheap; the repo's dependency map already says this. What makes an appearance count is what the field does
with the wall, the dial, or a non-commuting version.

## 5. The paper from 2000

Three papers from 2000 fit Brennan's memory. I think the first is the one he means.

1. **Nesterov and Sabinin, 2000 (most likely).** A. I. Nesterov and L. V. Sabinin, *Comment. Math. Univ. Carolinae* 41
   (2000), hep-th/0003238; and *Phys. Rev. D* 62, 081501(R) (2000), hep-th/0010159. They build curved space from a loop
   ζ⋆η = (ζ + η)/(1 − ζ̄η/R²), say "non-associativity is the algebraic equivalent of curvature", and get de Sitter space
   with an indefinite norm. Our Nov 27 prior-art check reported this paper as where "the physics program built on the one
   law is already in print", which matches Brennan's words. Honest caveat: their law is the d-direction neighbour,
   (a + b)/(1 − d·ab) along a line, not ∘ₖ itself. The two meet on the repo's (k, d) plane.
2. **Abe, December 2000.** S. Abe, "General pseudoadditivity of composable entropy prescribed by existence of
   equilibrium", arXiv cond-mat/0012206 (the number means it was posted in December 2000). For entropies he shows the
   most general rule is H(S(A,B)) = H(S(A)) + H(S(B)) + λ·H(S(A))·H(S(B)) after a change of variable H, which is exactly the
   law with k = λ. This is the scalar law itself, in 2000.
3. **Amelino-Camelia, December 2000.** G. Amelino-Camelia, "Relativity in space-times with short-distance structure
   governed by an observer-independent (Planckian) length scale", arXiv gr-qc/0012051. This started doubly special
   relativity, the setting where κ-Poincaré's maximum momentum is read as a second invariant scale. The paper itself, in
   the part read, doesn't write the operation down.

If Brennan remembers the paper's subject, that would settle it: curved space and loops means Nesterov–Sabinin, entropy
means Abe, a Planck length means Amelino-Camelia.

## 6. Does the history open a lead?

**Yes, one, on its own merits: Popa groups and the Gołąb–Schinzel equation.**

- **The lift and the wall are the classical answer to a functional equation.** Gołąb and Schinzel (1959) asked which
  functions satisfy f(x + y·f(x)) = f(x)·f(y). Besides f = 0, the continuous solutions are f(x) = 1 + cx and f(x) = max(1 + cx, 0)
  (as stated, under one-point continuity, for the positive half-line by Mureńko 2001). That is the repo's lift ℓₖ(x) = 1 + kx,
  and the second solution is the lift cut off at the wall −1/k. So the wall is not something the repo added: it is where
  the only continuous homomorphism to multiplication has to stop.
- **Popa (1965) made the dial explicit.** He turned the equation into a group, x ∘ρ y = x + y·η(x); with η = 1 + ρx this
  is our operation with ρ = k, a group on the points where η ≠ 0, that is, everywhere but the wall.
- **The Goldie equation classifies maps between dials.** Ostaszewski (arXiv 1407.4089) and Bingham and Ostaszewski
  (arXiv 1901.05996, 1910.05816) use Popa groups to unify Karamata's and Beurling's regular variation, and they treat the
  solutions as homomorphisms between Popa groups. The repo knows two maps between dials: rescaling the ruler (k → k/λ)
  and the flip (k → −k). Their classification says which other maps there are, which bears directly on the operation's bounds:
  it says exactly how one k can be carried to another, and where that fails.
- **Why it's worth following.** It is a whole area of analysis (regular variation, how asymptotics compose) that uses
  the operation with a dial and that no repo page touches. It is testable with the repo's tools: the Gołąb–Schinzel solutions
  and the homomorphisms between ∘ₖ and ∘ₗ can be stated and checked in core Lean or the framework checks.
- **What it isn't.** It is all known mathematics. Nothing here is a new theorem; the value is a tie to the toolkit and a
  source for a Lean-checkable statement about which maps preserve the operation.

A smaller result, kept because it bears on the operation's bounds: Abe's paper shows entropy cannot pick out k. The most
general composable entropy is the operation after any change of variable, so the dial is a free choice in statistical
mechanics, not something equilibrium fixes. That is a negative result of the useful kind.

## 7. Did anyone treat it as a general lens?

Yes, in pieces, and each piece stayed in its own field.

- **As a family with a dial:** Popa (1965) and Bingham–Ostaszewski (2014 on) in functional equations; Sugeno (1974) in
  fuzzy measures; Tsallis (1988), Abe (2000), Nivanen–Le Méhauté–Wang (2003) and Borges (2004) in entropy; Coleman and
  McGuinness (1991) for all rational laws.
- **As a class to prove things about:** Aczél (1948, generated laws), formal group theory (Bochner, Lazard, Quillen),
  Tempesta (2011, group entropies).
- **As geometry:** Chasles's homotheties, and in 2000 Nesterov and Sabinin for the curvature direction.

What I did not find in any of them is the step this repo takes: one dial k, the same scaling about the wall −1/k, carried
across probability, money, optics, ring theory, topology, entropy and quantum gravity at once. The names review already
says the project's own contribution is the grouping, not the mathematics, and this history agrees. "Not found" means not
found in these searches, not a claim that nobody did it.

## Assumptions

- This is a literature review. No theorem is proved and no computation was run beyond drawing the two figures
  (`figures.py`, standard library only, writes SVG; PNG copies made with LibreOffice).
- Dates are of first publication where I could see them. An arXiv number like 0012206 is read as its posting month
  (December 2000).
- "Checked" in Figure 1 means a source was read for this page or by an earlier repo page that read it; it does not mean
  every original was opened. Hollow dots are standard attributions not re-read.
- Gullstrand's date, compound interest's origin, Doppler, Perlis, Jacobson, Bochner, Quillen, Pearl (noisy-OR) and
  Mathlib's date were not checked against originals.
- The Gołąb–Schinzel solution list is taken from Mureńko (2001), which proves it on the positive half-line under one-point
  continuity; the full real-line classification is in the 1959 paper, which I did not open.
- Popa's and Javor's reference details come from Ostaszewski's reference list, read through a summary of that part of
  the PDF.

## Known vs new

| Claim | Status | Source |
|---|---|---|
| Every appearance in section 2 | known | the citations in that table and in Sources |
| Gołąb–Schinzel's solutions are the lift and the lift cut at the wall | known (the solutions); new here only as a reading in the repo's words | Gołąb–Schinzel 1959; Mureńko 2001 |
| Popa groups are ∘ₖ with ρ = k | known | Popa 1965; Ostaszewski 2014 |
| Two clusters at k = ±1, mirrored by the flip | known facts; grouping is ours | flip: repo's NAMING-COLLISIONS; fields as cited |
| Nesterov–Sabinin 2000 is "the paper from 2000" | a guess, labelled as one | our Nov 27 prior-art check |
| No source carries one k across all these fields | new here as a search result, not a priority claim | this search |

## Sources

Read for this page (Nov 30, 2026):

- A. J. Ostaszewski, "Homomorphisms from functional equations: the Goldie equation", arXiv:1407.4089 (Popa groups,
  x ∘η y = x + y·η(x); cites Popa and Javor): https://arxiv.org/pdf/1407.4089
- C. G. Popa, "Sur l'équation fonctionelle f[x + yf(x)] = f(x)f(y)", Ann. Polon. Math. 17 (1965) 193–198, and P. Javor,
  "On the general solution of the functional equation f(x + yf(x)) = f(x)f(y)", Aequationes Math. 1 (1968) 235–238, as
  listed in Ostaszewski's references (not opened).
- S. Gołąb and A. Schinzel, "Sur l'équation fonctionnelle f[x + y·f(x)] = f(x)·f(y)", Publ. Math. Debrecen 6 (1959)
  113–125, DOI 10.5486/PMD.1959.6.1-2.15 (catalogue record read; paper not opened): https://publi.math.unideb.hu/paper/2755
- A. Mureńko, "On solutions of the Gołąb–Schinzel equation", Int. J. Math. Math. Sci. 27 (2001) 541–546:
  https://emis.univie.ac.at/journals/HOA/IJMMS/Volume27_9/534673.pdf
- S. Abe, "General pseudoadditivity of composable entropy prescribed by existence of equilibrium", arXiv
  cond-mat/0012206: https://arxiv.org/pdf/cond-mat/0012206
- L. Nivanen, A. Le Méhauté and Q. A. Wang, "Generalized algebra within a nonextensive statistics", arXiv
  math-ph/0303061 (q-sum x + y + axy, q-product): https://arxiv.org/pdf/math-ph/0303061
- D. Heckerman, "The certainty-factor model" (gives MYCIN's rule CF₁ + CF₂ − CF₁CF₂ and cites E. Shortliffe and
  B. Buchanan, "A model of inexact reasoning in medicine", Math. Biosci. 23 (1975) 351–379):
  https://www.microsoft.com/en-us/research/uploads/prod/2016/11/The-Certainty-Factor-Model.pdf
- G. Amelino-Camelia, arXiv gr-qc/0012051 (read in part): https://arxiv.org/pdf/gr-qc/0012051
- Tsallis entropy, Wikipedia (C. Tsallis, "Possible generalization of Boltzmann–Gibbs statistics", J. Stat. Phys. 52
  (1988) 479–487; J. Havrda and F. Charvát, Kybernetika 3 (1967) 30–35): https://en.wikipedia.org/wiki/Tsallis_entropy
- Quasi-regular ring, Encyclopedia of Mathematics (x·y = x + y + xy; cites Jacobson, *Structure of rings*, 1956):
  https://www.encyclopediaofmath.org/wiki/Cyclic_composition

From earlier repo pages that read them (see each page's sources):

- Coleman and McGuinness, Pacific J. Math. 147 (1991); Chick, PhD thesis, Tasmania (1996); Coleman and Easdown (2002);
  Tempesta, arXiv:1105.1935; Kaniadakis, arXiv:1309.6536; Borges, arXiv cond-mat/0304545; Aczél (1948) —
  [THEORY-NAME.md](../../9__reviews/9_4_1__names-review/THEORY-NAME.md), [known-math-gallery](../0_5__known-math-gallery/).
- Lukierski, Nowicki, Ruegg and Tolstoy, PLB 264, 331 (1991); Majid and Ruegg, PLB 334, 348 (1994); Amelino-Camelia,
  Freidel, Kowalski-Glikman and Smolin, PRD 84, 084010 (2011) — [kappa-poincare](../../3__quantum/3_1__why-i/3_1_6__kappa-poincare/),
  [prior-art-audit](../../4__gravity/4_2_5__forces-as-curvature/prior-art-audit/).
- Nesterov and Sabinin, hep-th/0003238 and hep-th/0010159 (2000) — [prior-art-audit](../../4__gravity/4_2_5__forces-as-curvature/prior-art-audit/).
- Chasles (1827), Sugeno (1974) — [affine-names](../0_1_4__affine-names/).
- Pascal and Fermat (1654), Gullstrand's lens equation — [known-math-gallery](../0_5__known-math-gallery/).

Seen in search results only (titles, not read):

- Bingham and Ostaszewski, "General regular variation, Popa groups and quantifier weakening", arXiv:1901.05996;
  Ostaszewski, "Homomorphisms from functional equations: the Goldie equation, II", arXiv:1910.05816.
- D. Quillen, "On the formal group laws of unoriented and complex cobordism theory", Bull. AMS 75 (1969),
  DOI 10.1090/S0002-9904-1969-12401-8.
- The Sugeno–Weber t-conorm min(1, x + y + λxy) in fuzzy logic (Weber 1983), from search titles only.

Not checked at all (standard attributions): Perlis (1942), Jacobson (1945), Bochner (1946), Pearl's noisy-OR (1988),
Doppler (1842), Hopf (1950), Cole (1951).
