# Shape-dial survey: which proved laws slide into one another

**Tree [2.2.5-O](../../../docs/TREE.md)** · open · 2 Shapes › 2.2 Shape knobs and shape dials

> **Status of the Lee–Yang result on this page (N3), Dec 16, 2026:** computer-assisted and not refereed. The holding half rests on hand-derived bounds and certified interval arithmetic in Python (not in Lean or CI) for 1.1 ≤ p ≤ 50; in Lean the rule is a conditional theorem from named inputs for 1.1 ≤ p ≤ 8. Where the sections below say "proved" for a range of p, read it in that sense. The novelty check is the searches recorded here, not a specialist's. **Dec 22 and 27, 2026:** for 1 < p ≤ 6/5 the rule holds for every a ≤ p by a paper proof (the edge a = p for p ≤ 4/3, then lowering a to 1, and Pólya's theorem for a ≤ 1), read by AI review only, not in Lean, not refereed and not claimed as new (section N3, "The rule for 1 < p ≤ 4/3" and the strip after it). With the computer-assisted parts, which overlap it from p = 1.1, the rule holds for every a ≤ p and 1 < p ≤ 50.

> **Names:** some words or symbols on this page (⊕, fused, rung, wall, Tsallis q) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**Nov 26 2026.** Part of Root Composition Theory (repo: root-composition).
The question: across every law the repo has proved, can the shape dial move from one to another, not just between
these two? Every method also gets a cheap polishing step.
Builds on `simplex/` (section 7, the round-to-triangle dial) and `polar-recast/` (the right shape for each family) and does
not repeat them. Checks: `checks.py` → `checks_output.txt`, **46 of 46 pass** (numpy, scipy, mpmath), including 6 polish
checks that cost **1.3 seconds in all**. The new-law pass (the next step: check every law for a new one that emerges,
and what it might be for, using the smooth-to-angular switch too) is `new_laws.py` →
`new_laws.json`, **9 of 9 pass**, pictures from `figures_new.py`. Law list: `laws.py` → `laws.json`. Pictures: `figures.py` → `figures/`.
No new Lean in this pass. Colour key: **blue = our reading, orange = already known, grey = the cube end.**

## The result

I sorted everything the Lean library and the pages have proved into **49 law groups**. With the plane dial (k, d) held
still and only the shape slid:

- **17 groups slide into another proved law.** For 15 the link is checked exactly or to machine precision; for 2 the
  numbers slide but the operation in the middle isn't proved yet.
- **6 groups only look like they slide.** For laws that are a sum over outcomes, moving from the cube to the simplex is
  the same thing as turning k from 1 to 0, so the shape dial adds nothing there.
- **1 group, Lee–Yang, survives on part of the dial** (the round and cube side) and **breaks** near the
  cross-polytope.
- **1 group is the shape dial itself** (corner weights and power-set dials).
- **24 groups don't slide**, either because they are plane-dial laws (rungs, calculus, conics, elliptic curves, Maxwell)
  or because they don't depend on a shape at all.

The strongest leads, in order:

1. **Bell's bound (C2).** One formula, CHSH = 2^(1 + max(1/p, 1 − 1/p)), runs along the roundness dial: 4 at the
   cross-polytope, Tsirelson's 2√2 at the sphere, 4 again at the cube. The classical value 2 sits on the simplex end.
   This is the cleanest slide in the survey. In print, the polygon version is Janotta et al. (2011) and our numbers
   match theirs; the continuous family and its closed form weren't found.
2. **Relativity ↔ Bayes (C1).** Of all the shapes on the dial, only the triangle (Bayes) and the disk (relativity) can
   move their centre anywhere and keep their shape. Everything between them can't. So the two laws are the only two
   "homogeneous" stops, and the dial between them is the turn-fading route from `simplex/` section 7.
3. **The genus slide (C5).** Hirzebruch's two-parameter genus is our plane dial, and the shape picks the polynomial:
   q-numbers on the simplex, binomials on the cube, Eulerian numbers on the permutohedron, Narayana numbers on the
   associahedron. Tidy, and mostly known.
4. **Fermat on the dial (C8).** Fermat's curves are the p-circles at whole-number p. Sliding p gives every rational
   point (p = 1), a thin dense set (p = 2), only the 4 trivial points (p = 3 and 4, both in our Lean), then every point
   again (p = ∞).
5. **The swap rule → corner counting (C7).** The sphere's spread-out curvature gathers into the 8 cube corners or the 6
   octahedron corners as you slide, with the total fixed at 4π.

**New laws at the in-between shapes (section N, added Nov 26).** Three laws appear only at the in-between settings, and all
three come from the smooth-to-angular switch (the roundness dial p). The round-to-triangle dial and the corner-weight
dial gave none of their own. The strongest is **Lee–Yang holds for a spin uniform in an n-dimensional p-ball exactly
when n ≤ 1 + p²** (always, at even whole p), which I didn't find in print. Asked next to prove it: the breaking half is
proved, and the holding half is proved for n ≤ p + 1 at every p, for the ball, and for p = 4 at whole a; the rest of
the holding half is still open (section N3, proof). A step identity then showed that Lee–Yang passes from a + 1 down to a
at every p, so for p ≥ 2 the open part is only the strip p − 1 < a ≤ p (section N3, step identity).
That strip is now a finite check for each p, by comparing with the ball and peeling one shell. It passes at
p = 2.5, 3, 5 and 7, but a proof for every p at once is still missing (section N3, top strip). Lobe growth at every a ≤ p
would close it, and that is now proved far out for every p, with the same kink constant as the ball comparison; an
explicit radius is still missing (section N3, lobe law). At p = 3 the gap is closed: Lee–Yang is proved, computer-assisted, for every a ≤ 3 (n ≤ 10), so the
rule is a theorem there (section N3, p = 3). Its constants are now whole numbers (section N3, p = 3 constants). A refactor puts every proof on
one Lean core, so the rule at any p follows from one alternation statement. The far-out half of that statement looks uniform
in p, and the near half is still per p (section N3, refactor). The far-out half is now proved for every roundness from 1.1
to 8, with explicit formulas in p, past a point that grows like p² (section N3, far bounds). With the near zone boxed
for 1.1 ≤ p ≤ 8, **the rule is now proved, computer-assisted, for every roundness from 1.1 to 8**, apart from a > p
at the even roundness 4, 6 and 8 (sections N3, near zone, and N3, near zone to p = 8). **That even gap is now closed:
at every even roundness the rule holds for every a, proved with no zero counting from Pólya's 1923 theorem and Laguerre's
theorem** (section N3, even roundness from Pólya's end). **Dec 10: the rule is now shown, computer-assisted, for every p from 1.1 to 50** (not refereed; in Lean only the reasoning for p ≤ 8), by a certified comparison with one Gamma-function helix (section N3, "A proof up to p = 50"). As p grows, the comparison tends to a closed-form limit that fits with room, worked out by hand (section N3, "Every p at once"); joining that limit to p = 50 needs an explicit error bound. What's left is the holding side at non-even p past 50; the stretch between 1 and 1.1 was closed on paper on Dec 22 (section N3, "The rule for 1 < p ≤ 4/3" and the strip after it). A candidate starting point for it now works the same way at every p: G is the imaginary part of one function F, and if F has no zeros on or below the real line, G's zeros are all real. That holds in every check from p = 1.2 to 20.5, with a margin that grows with p, but it isn't proved yet (section N3, a starting point at every p). The reasoning from the two certificates to the rule is proved in Lean (section N3, near zone in Lean). The other two are **Bell's 2√2 is a floor for
every symmetric shape** (it follows from a known 1990 Banach-space theorem) and **Fermat for every rational roundness**
(a short corollary of Fermat's last theorem). The elliptic thread's pendulum picture was then tested against the Lee–Yang work: the dial gas transition is exactly the pendulum's separatrix and the other two ideas hold in their simplest form, but all three are known physics and none reaches the open p-ball case (section N3, pendulum).

![The three shape dials](figures/fig0-three-shape-dials.png)

*Figure 0. Three ways to slide the shape with (k, d) fixed. Dial A is roundness p (cross-polytope at p = 1, sphere at
p = 2, cube at p = ∞). Dial B is round ↔ triangle, the route in `simplex/` section 7. Dial C is corner weights
(simplex, associahedron, permutohedron, cube). Each candidate below uses whichever dial its law actually lives on.*

![Sorting board](figures/fig12-sorting-board.png)

*Figure 12. All 49 groups, sorted by verdict.*

---

## How I tested a slide

For each law I took the shape its proof really uses (the `polar-recast/` table), held (k, d) fixed, and moved only the
shape along one of the three dials. A link counts as **slides** when both ends are proved laws and the quantity that
carries one into the other is checked along the whole path, exactly where a closed form exists. **Plausible** means the
numbers slide but nothing proves the operation in the middle. A shape move that turns out to be a change of k is marked as
the **k dial in disguise**.

One tool shows up everywhere: the p-norm at roundness p is the soft maximum at temperature 1/p (check M1, error
9e-16). So sliding toward the cube is cooling toward a hard maximum, which is why several laws below end in a max.

---

## C1. Relativity (ball) ↔ Bayes (triangle) ↔ the cube's causal order — slides

![C1](figures/fig1-relativity-bayes-causal-order.png)

*Figure 1. Left: after moving the centre, only the triangle and the disk come back to their own shape (mismatch
2e-14 and 3e-16); p = 1.5, 3, 4 and the square stay off by 0.02 to 0.05. Middle: the turn map from `simplex/` section 7
as the shape slides. Right: the fraction of ordered pairs in a causal diamond, sliding the light cone from triangle to
disk.*

- **Already known (orange):** in one dimension a coin's odds multiply exactly as relativity adds speeds (0.5c ⊕ 0.6c = 0.846c,
  odds 3 × 4 = 12; check B1). The disk with Hilbert's distance is relativity's velocity space; the triangle is flat.
- **New here (blue):** on the roundness and round-triangle dials, **only these two stops have a centre you can move
  anywhere** (checks B2, B3). So relativity and Bayes are the two homogeneous ends, and every shape between them has a
  preferred centre. Thermodynamics joins through check M1: cooling is sliding the roundness toward the cube, so the
  Gibbs law rides the same dial (the simplex page's cooling route).
- **Causal order (C12, plausible):** a triangle-shaped light cone gives the cube's product order, ordering fraction
  1/4 (0.249 measured). Sliding to the round cone it falls smoothly to Myrheim–Meyer's 0.2286 (0.226 measured,
  error bar ±0.003). The curved-space page's "curvature by counting" therefore slides from cube counting to round
  counting, but the operation in between isn't proved.
- **Verdict: worth following.** It says which shapes can carry a "boost" at all, and the answer is just these two.

## C2. Bell's bound along the roundness dial — slides

![C2](figures/fig2-bell-bound-slides.png)

*Figure 2. CHSH with Alice's measurements in the p-ball and Bob's in its dual. Left: the formula against the numbers.
Middle: even polygons. Right: the segment (one classical bit, the 1-D simplex) gives 2.*

- **Already known:** 2 (classical), 2√2 (Tsirelson, quantum), 4 (the PR box).
- **New here:** all three are one curve, **CHSH(p) = 2^(1 + max(1/p, 1 − 1/p))**, matching the optimiser to 4e-16 at
  p = 1.25, 1.5, 2, 3, 4, 8 (checks C1–C3). Polygons: square 4, hexagon 3, every multiple of 8 sides exactly 2√2, the
  others a little above and tending to 2√2 (check C5).
- **In print (checked Nov 26):** known in part.
  - The three stops (2, 2√2, 4) are textbook.
  - The polygon family is Janotta, Gogolin, Barrett and Brunner, New J. Phys. 13, 063024 (2011). Our polygon numbers
    match their table: every multiple of 8 sides gives exactly 2√2, and 4 mod 8 gives 2√2·sec(π/n) (4 for the square,
    2.928 for n = 12, as here). They also show odd polygons stay below 2√2 and even ones reach or pass it.
  - The general link between this bound and how incompatible two measurements can be is Banik et al. (2013) and Stevens
    and Busch (2014); Bluhm, Jenčová and Nechita (2022) compute that incompatibility as a ratio of tensor norms and give
    exact values for the disk and the cube, but only bounds for the cross-polytope.
  - **Found on the second pass:** the closed form is twice the **James constant** of ℓp, J(ℓp) = max(2^(1/p), 2^(1 − 1/p))
    (Gao and Lau, 1990, from Clarkson's inequalities). So the formula is known as a fact about norms; what I didn't find
    in print is the step that makes it a Bell bound (section N1).
  - **Not found in print:** the continuous roundness family read as Bell scores. One unreviewed
    preprint on ResearchGate has "Tsirelson bounds in ℓp" in its title, but it wouldn't open, and the formula quoted
    from it gives 2 rather than 4 at p = 1, so it looks like a different setup.
  - One difference in setup: Janotta et al. use the polygon's own entangled state; here Alice measures in the shape and
    Bob in its dual. The two agree on every even polygon we compared.
- **Verdict: the strongest lead.** It ties the quantum bound to the sphere's place on the dial: 2√2 is the minimum
  along the dial, and the sphere is the only point that reaches it.

## C3. Quantum (sphere) ↔ classical probability (simplex) — slides, with two stops only

![C3](figures/fig3-born-step-two-stops.png)

*Figure 3. Squaring carries the sphere onto the simplex (the Born rule). A smooth family of norm-keeping maps exists
only at p = 2 (rotations) and at p = 1 for positive vectors (stochastic maps).*

- **Already known:** the Born rule is "square the amplitudes"; Aaronson (2004) showed only p = 1 and p = 2 have enough
  norm-keeping maps.
- **New here:** checked along the whole dial (checks D1–D3): the mismatch is 1e-16 at the two stops and 0.007 to 0.035
  everywhere else. So the slide from quantum to classical is a jump between two stops, not a path.
- **Verdict: confirms known structure.** It explains why C2's classical end sits on the simplex.

## C4. Evolution (simplex) ↔ ground-state seeking (sphere) — slides

![C4](figures/fig4-replicator-imaginary-time.png)

*Figure 4. The replicator equation, read through square roots, is normalised imaginary-time Schrödinger evolution with
energy = −fitness/2.*

- **Already known:** this correspondence appears in the literature on replicator dynamics.
- **New here:** checked to 1e-12 (E1), and Fisher's fundamental theorem (mean fitness rises at the rate of its variance)
  becomes the energy-drop rule d⟨H⟩/dt = −2 Var(H) (E2). Our Lean's game-theory and evolution laws slide onto quantum
  cooling through the same Born step as C3.
- **Verdict: solid, mostly known.** Useful as a bridge between the biology and quantum modules.

## C5. One genus, the shape picks the polynomial — slides

![C5](figures/fig5-genus-slide.png)

*Figure 5. Hirzebruch's genus with 1 + kx + dx² = (1 + αx)(1 + βx) and q = β/α, read on four shapes.*

- **Already known:** h-vectors of toric shapes (Danilov, Stanley): simplex [n]_q, cube (1 + q)ⁿ, permutohedron Eulerian,
  associahedron Narayana (checks F1, F2).
- **New here:** at our core law (d = 0, so q = 0) every shape gives 1, so the shape dial does nothing there (F3). At the
  Euler point (q = 1) it counts corners: 4, 8, 24, 14 (F4). Our q-counting, powers, Bell/Catalan and toric-chart laws
  are four readings of one formula. Cube face weights q^area (solitons) look like the same slide but aren't proved
  (plausible).
- **Verdict: tidy, mostly known.** It's a good organising page for those modules more than a new result.

## C6. e and π are two readings of one function — slides

![C6](figures/fig6-volume-constants-slide.png)

*Figure 6. Left: the sum of unit-ball volumes over all dimensions along the dial. Right: the same sum as a function of t.*

- **Already known:** volumes (2Γ(1 + 1/p))ⁿ / Γ(1 + n/p) (G1); corner simplex 1/n! sums to e; the ball's sum is e^π(1 + erf √π)
  = 46.0 (G3).
- **New here:** every p is one Mittag-Leffler function, E_{1/p}(2Γ(1 + 1/p)) (G4): e² at the cross-polytope, the e^π
  formula at the sphere, and toward the cube it becomes the geometric series 1/(1 − 2t) and diverges (G5).
- **Verdict: a nice picture, modest lead.** It puts our e and π modules on one curve.

## C7. The swap rule slides into corner counting — slides

![C7](figures/fig7-gauss-bonnet-slide.png)

*Figure 7. Curvature on the superellipsoid |x|ᵖ + |y|ᵖ + |z|ᵖ = 1. The total stays 4π; where it sits moves.*

- **Already known:** Gauss–Bonnet, and Descartes' corner defects (cube 8 × π/2, octahedron 6 × 2π/3; H3).
- **New here:** our swap rule (turn = d × area) on the sphere spreads curvature like area (18% within 0.3 of the corners on
  18% of the area). Toward the cube, 99.9% gathers in the 8 corners at p = 20; toward the octahedron, 74% gathers in the
  6 at p = 1.2 (H1, H2). So Thomas, Foucault and pulsar precession slide into counting corners.
- **Verdict: worth following** alongside C1, because it gives the curved-space counting a second route.

## C8. Fermat on the roundness dial — slides

![C8](figures/fig8-fermat-on-the-dial.png)

*Figure 8. Rational points on |x|ᵖ + |y|ᵖ = 1 with denominator up to 60.*

- **Already known:** Fermat's last theorem; our Lean proves n = 3 and n = 4 and the Pythagorean parametrisation.
- **New here:** reading Fermat's curves as p-circles puts them on the dial: 4,408 points at p = 1, 68 at p = 2, 4 at p = 3
  and p = 4, 8,816 at p = ∞ (I1, I2). Counts grow like N², then N, then stay flat.
- **Verdict: a good picture, not a proof route.** It doesn't touch the hard part of Fermat.

## C9. Lee–Yang survives only on part of the dial — partly

![C9](figures/fig9-lee-yang-survives-partly.png)

*Figure 9. Every zero on the imaginary line (Y), or some off it (.), for spins spread over a p-ball with weight
(1 − |x|ᵖ)^a.*

- **Already known:** Lee–Yang for the round and cube spins; Pólya's (1 − t)^a family; Newman (1974).
- **New here:** on the round and cube side every one of 18 cases keeps all zeros on the line (J1). Near the cross-polytope
  it breaks: the octahedron's spin (p = 1, solid ball, n = 3) has all its zeros off the line, the first at
  7.4977 + 2.7687i (J2, and polished in P5). At p = 1 the line holds only for a ≤ 1, and the cut-off rises with p (J3).
- **Correction (new-law pass):** the first scan only looked at fields up to about 28. Summing the function exactly and
  looking further out shows zeros leave the line whenever a > p, unless p is an even whole number. So the p = 3 cells
  above a = 3, which the first scan marked "on", are off. Figure 9 now shows the corrected map; section N3 has the rule.
- **Verdict: the one honest break.** It's worth a closer look because it says which spins our Lee–Yang modules may not
  cover.

## C10. Union rule (cube) → shares of a whole (simplex) — slides

![C10](figures/fig11-stick-breaking.png)

*Figure 11. At the same k = −1, the union rule's running total is stick-breaking, which lands evenly on the triangle.*

- Checks S1, S2: the running total of stick pieces equals v₁ ∘₋₁ … ∘₋₁ v₅, and the cuts land evenly (cell spread 0.014).
  Already in `simplex/`; listed here because it's the cube-to-simplex slide for our probability laws.

## C11. The k dial in disguise — 6 groups

![C11](figures/fig10-k-dial-in-disguise.png)

*Figure 10. Left four: the tropical picture of 1 + x + y + kxy as k goes from 0 (simplex) to 1 (cube). Right: Rényi
level sets, whose order is the norm's p, with k = 1 − p.*

- 1 + (x₁ ∘ₖ … ∘ₖ xₙ) = 1 + Σ k^(|S|−1) x^S (K1): k = 0 keeps the single corners (simplex), k = 1 keeps every corner
  (cube). So for the core operation, corner expansion, logistic vs softmax, Rényi/Tsallis, Shannon and the repetition dial,
  the cube-to-simplex slide is just turning k (K2–K4).
- **Verdict: no new slide**, but it explains why the shape dial and k look alike in so many places.

---

## N. New laws at the in-between shapes

Next, every law was checked at the in-between settings, to see whether a law appears there that
matches none of the known ones, and to use the smooth-to-angular switch as well. I swept all 49 groups along the
roundness dial (smooth ↔ angular: cross-polytope, sphere, cube), the shape dial (round ↔ triangle), the corner-weight
dial, and where it made sense the crossing of the first two. What came out:

| Dial | In-between law | Status |
|---|---|---|
| Roundness, crossed with shape | **N1** Bell's 2√2 is a floor for every symmetric shape, and a saddle where the dials cross | Follows from a known theorem (Gao–Lau 1990); the Bell reading wasn't found |
| Roundness, rational settings | **N2** Fermat for every rational p: only p = 1, 2, ∞ have rational points to spare | Short corollary of Fermat's last theorem; not found stated |
| Roundness | **N3** Lee–Yang holds iff a ≤ p (n ≤ 1 + p² for a uniform spin), always at even p | Not found in the searches recorded on this page (latest Dec 8); break argued on paper, holding proved for n ≤ p + 1, p = 2, p = 3 (computer-assisted) and p = 4 whole a; far zone proved for 1.1 ≤ p ≤ 8; **rule proved for every 1.1 ≤ p ≤ 8** (computer-assisted, reasoning in Lean), **and for every 8 ≤ p ≤ 50** (Dec 10, certified Gamma comparison, not in Lean); **every even p proved for every a** (Pólya 1923 + Laguerre, no counting); **1 < p ≤ 6/5 on paper for every a ≤ p, and to 4/3 at a = p** (Dec 22 and 27, not in Lean, not refereed); open: a ≤ p at non-even p > 50 |
| Roundness | Volume sums E_{1/p}(2Γ(1 + 1/p)) | Immediate from the known volume formula: nothing new |
| Roundness | Replicator at any p | The same law at every p (u = x^(1/p) is a change of variable, check N5): nothing new |
| Shape (round ↔ triangle) | The turn fades from −1 to 0; ordering fraction falls 1/4 → 0.229 | Already in `simplex/` §7; no closed form for the ordering fraction |
| Corner weights | Genus is constant between walls and jumps when a face collapses | Known (toric geometry) |

### N1. Bell's bound is a floor (roundness dial, and its crossing with the shape dial)

![N1](figures/fig13-new-bell-floor.png)

*Figure 13. Left: 400 random symmetric shapes, 300 polygons checked exactly at their corners and 100 smooth ones
polished; none scores below 2√2. Middle: the roundness dial, with the same formula confirmed in three dimensions.
Right: the saddle where the two dials cross.*

- **The operation.** Put Alice's measurements in a centrally symmetric shape and Bob's in its dual. The best Bell (CHSH) score
  is the largest value of ‖x + y‖ + ‖x − y‖ over unit vectors, and it is **never below 2√2**. Angular symmetric shapes
  push it up, to 4 at the square or cross-polytope. The round disk sits on the floor, but so does the regular octagon
  (2.828427124746, polished), so the floor does not single out the round shape. Toward the triangle along the shape
  dial, Janotta et al. (2011) find the score falls below 2√2 (pentagon 2.683 with their entangled state, triangle 2). So
  2√2 is a saddle: a floor one way, a ceiling the other.
- **Checks.** N1a: lowest of 400 random shapes is 2.8293. N1b: octagon exactly 2√2. N1c: the p-ball formula holds in 3D
  to 1e-8 (p = 1.25, 1.5, 3, 5).
- **In print.** The floor is the Gao–Lau theorem that the James constant of any normed plane is at least √2, since the
  score is at least twice that constant; the p-ball value is twice J(ℓp). I didn't find this read as a Bell bound.
- **What it might be for.** Physics: a Bell score above 2√2 would point to a symmetric but angular state space, and one
  below it to a lopsided, triangle-like one, so the score reads the shape of a hypothetical theory. It also says
  "roundness" alone can't explain Tsirelson's bound, since the octagon matches it.
- **Verdict: worth a short note,** mostly as a bridge between our Bell work and standard norm geometry.

### N2. Fermat for every rational roundness (roundness dial at rational settings)

![N2](figures/fig14-new-fermat-rational-p.png)

*Figure 14. Every fraction p ≥ 1 with denominator up to 8. Only p = 1, 2 and ∞ have infinitely many rational points.*

- **The operation.** On |x|ᵖ + |y|ᵖ = 1 with p = m/n in lowest terms, a rational point needs x = uⁿ and y = vⁿ (a rational
  number whose m/n-th power is rational must be an n-th power), and then uᵐ + vᵐ = 1. So the curve behaves exactly like
  Fermat's exponent m, the numerator. On p ≥ 1 that leaves **infinitely many rational points only at p = 1, 2 and ∞**;
  every other rational p has only the 4 trivial ones.
- **Checks.** N2a: exact search at p = 3/2, 4/3, 5/2, 5/3, 5/4, 7/4, 6/5, 7/2, 9/4 finds only the trivial points, and a
  brute-force scan that doesn't assume the n-th-power step finds none either. N2b: p = 1 and p = 2 keep filling up.
- **Proof status.** Our Lean has exponents 3 and 4, which covers every p whose numerator is divisible by 3 or 4. The rest
  rests on Wiles. Irrational p is open here.
- **In print.** Not found stated; it's a two-line corollary, so it may well be folklore.
- **What it might be for.** Computing: exact rational geometry (rational rotations, exact grid points on a unit circle)
  works only in the taxicab, Euclidean and chessboard distances. Any in-between distance, such as the superellipse
  used in design, has no rational points to build on.
- **Verdict: a neat fact, not a lead.**

### N3. Where Lee–Yang breaks (roundness dial)

> **Where this stands in Lean (Dec 8, 2026, after review).** The Lean result is conditional. Pólya's base case, the climb from b to b + 1, the break above a = p and the far-zone and near-zone interval certificates are named inputs (the fields of a `Toolkit` structure and the hypotheses `FarCert`, `NearCert`, `NearCert58`), not proved in Lean; Lean checks only that the rule follows from them. The inputs rest on published theorems (Pólya, Laguerre, Cartwright and Levinson, Krein), formulas derived by hand and Python interval checks, none of it refereed yet. The Lee–Yang files never use the operation; reading the ℓp ball as the operation's region at k = 0 is a reading, not part of the proof.

![N3](figures/fig15-new-lee-yang-rule.png)

*Figure 15. Left: every tested (p, a). Blue means the zeros keep coming on the line; red means they leave it; grey means
the break would only show beyond the range I could sum. Middle: at p = 1.5, just below and above the line. Right: the
law in spin terms.*

- **The operation.** A spin uniform in the n-dimensional p-ball, read along one axis, has weight (1 − |x|ᵖ)^a with
  a = (n − 1)/p. Its field function G(s) = ∫₀¹ (1 − xᵖ)^a cos(sx) dx has all its zeros on the Lee–Yang line
  **exactly when a ≤ p, that is n ≤ 1 + p²**, unless p is an even whole number, where it holds for every a.
- **Where it sits in the operation** (added Dec 8, 2026, from the observation that order is a choice). The weight lives in the
  one-centre setting. On dial k = 1 the operation is u ∘ v = u + v + uv, so 1 + (u ∘ v) = (1 + u)(1 + v), and with
  u = −xᵖ the a-fold composite u ∘ u ∘ … ∘ u is (1 − xᵖ)^a − 1. So **(1 − xᵖ)^a = 1 + (−xᵖ composed with itself a
  times)**: exact for whole a (that is n = 1 + p·a), and for other a ≥ 0 read through the lift as (1 + u)^a − 1, which is
  defined because 1 + u = 1 − xᵖ > 0 on [0, 1). Every copy is the same element, so order can't matter here. This places
  the rule; it doesn't prove it: the proof below uses Pólya's and Laguerre's tools, not the operation.
- **Does composition explain the a ≤ p cutoff? Partly, and only as a reframing.** Each composition lowers the rim's
  wave by one power of s against the centre's fixed kink term, which says where the edge is (first break predicted
  within 0.08), but no single composition keeps zeros real (Pólya–Schur), it is known asymptotics read step by step,
  and it proves nothing (see [N3, composition count](#n3-composition-count-does-composing-explain-the-a--p-cutoff-partly)).
  The [wall test](#n3-the-wall-test-why-a-must-stay-at-or-below-p) then showed rim order, not the count itself, sets
  the cutoff.
- **Why.** Far out, G is a wave coming from the rim, of size s^−(a+1), plus a steady push from the centre, where |x|ᵖ has
  a kink, of size a Γ(p+1) sin(πp/2) s^−(p+1). If a > p the push wins past a crossover that the formula predicts, G stops
  changing sign, and zeros must leave the line. At even whole p there is no kink and no push.
- **Checks (exact sums with mpmath, not quadrature).** N3a: below a = p the sign changes keep coming at the expected
  rate out to s = 210; above a = p, in 14 cases tested past their predicted crossover, G has no real zeros and carries
  the sign the kink predicts. N3b: at p = 2 and 4, every a up to 10 stays on the line. N3c, the polish: counting every
  zero in |s| < 60 shows all are real for a just under p, and 36 of 36 are off the line at p = 1.5, a = 2.5.
- **In print.** The two ends are known: p = 1 is Pólya's (1 − t)^a family (on the line only for a ≤ 1) and p = 2 is the
  Bessel functions (always on the line). A second search (Nov 26) again found neither the general rule nor the
  n ≤ 1 + p² form. Two recent Lee–Yang preprints (arXiv:2503.03510, arXiv:2603.18675) treat Blume–Capel spins, the sphere
  and e^(−V) weights, not p-balls.
- **What it might be for.** Statistical physics: the Lee–Yang theorem is how one proves phase transitions happen only at
  zero field, and it needs single-spin weights with the property. This rule says which soft-cornered bounded spins
  qualify: the 3D octahedral spin doesn't, a p = 1.5 spin does up to 3 components, and every even-p spin does.
- **Verdict: worth following.** It's a clean statement I couldn't find in print, now half proved outright and proved
  on three more slices of the other half. Closing the gap would make it a theorem worth writing up on its own.

### N3, proof. What closes and what doesn't

**Next: prove the Lee–Yang rule.** **Short answer: partly proved.** The breaking half is proved. The
holding half is proved for every p when n ≤ p + 1, for the round ball at every n, and for p = 4 when a is a whole number.
The rest of the holding half, 1 < a ≤ p, is still open, though every zero I counted there is on the line.

![N3 proof](figures/fig16-lee-yang-proof-map.png)

*Figure 16. Left: the (p, a) map. Blue and dark green are proved to hold, red is proved to break, grey is the gap, and
crosses are the cases checked by counting every zero in |s| < 60. Right: the weight g that decides whether Pólya's 1918
theorem applies. It has to rise all the way to the rim, which happens exactly when a ≤ 1.*

Write G(s) = ∫₀¹ (1 − xᵖ)^a cos(sx) dx with p ≥ 1 and a = (n − 1)/p. G is even, entire and of exponential type 1, and
"Lee–Yang holds" means every zero of G is real.

1. **Holding for a ≤ 1, any p (n ≤ p + 1). Proved.** Integrate by parts once: s·G(s) = ∫₀¹ g(x) sin(sx) dx with
   g(x) = a p x^(p−1) (1 − xᵖ)^(a−1), which is positive. Its slope has the sign of (p − 1)(1 − xᵖ) − (a − 1) p xᵖ, which
   stays ≥ 0 up to the rim exactly when a ≤ 1. Pólya's theorem (1918) says a sine transform over (0, 1) of a positive
   nondecreasing weight has only real zeros, so G does too. At p = 1 this is the whole rule, so **the cross-polytope
   end is fully proved** (hold for a ≤ 1, break for a > 1).
   A proof that doesn't cite the theorem, for a ≤ 1 and every p, is on
   [9.2.5.4.61](../../9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_61__one-minus-power-weight/README.md), in Lean
   without choice or a real-number type: |G(z)| ≥ v(1 − e^(−v))/(2|z|²) at z = u − iv, and so at u + iv, since the cosine is even.
2. **Holding for the round ball, every n. Known.** At p = 2, G is a Bessel function J_(a+1/2)(s)/s^(a+1/2) up to a
   constant, and those have only real zeros for every a.
3. **Holding at p = 4 for whole a (n = 5, 9, 13, …). Proved.** Factor 1 − x⁴ = (1 − x²)(1 + x²). Multiplying the weight
   by x² is the same as applying −d²/ds² to its transform, so G = (1 − D²)^a F, where F is the round-ball (Bessel)
   transform of (1 − x²)^a. F is in the Laguerre–Pólya class (real zeros, exponential type), and 1 − D and 1 + D each
   keep a function in that class (Laguerre). So G has only real zeros. This trick works only at p = 4: at p = 6 the
   extra factor 1 + x² + x⁴ turns into an operator with non-real roots.
4. **Breaking for a > p, p not even (n > 1 + p²). Proved.** Far out on the real axis, Erdélyi's endpoint expansion gives
   G(s) = a Γ(p+1) sin(πp/2) s^−(p+1) + O(s^−(a+1)): the centre's push beats the rim's wave, so G has only finitely many
   real zeros. But G is bounded on the real line and of exponential type 1 in both imaginary directions, so by the
   Cartwright–Levinson theorem it has about 2r/π zeros in |s| < r. Infinitely many of them are therefore off the line.
5. **For a < p, only finitely many zeros can be off the line. Proved in outline (a standard argument, not written out in full).** Now the rim's wave is the
   bigger term, so far out G changes sign once per half period, which accounts for every zero the Cartwright–Levinson
   count allows there. Any zeros off the line sit in a bounded region.

**The gap, exactly.** For p not even and 1 < a ≤ p (p + 1 < n ≤ 1 + p²), and for even p ≥ 4 outside the cases above, I
can't rule out a few zeros near the origin leaving the line. Step 5 confines them to a bounded region, and the counts
below found none there. Routes I tried that don't close it: the multivariate Lee–Yang property for the whole ball fails
(its two-field function vanishes at h = (1 + 5i, 1 − 5i)), so there is no shortcut through the n-dimensional spin;
pulling out a factor (1 + x²)^(−1) is an operator that can destroy real zeros; and (1 + x²)^a with fractional a gives no
entire operator. The likeliest route is a monotone weight after a different integration by parts or substitution, in
the spirit of Pólya's later work on ∫ e^(−t^(2m)) cos(st) dt.

**Checks** (`proof_checks.py` → `proof_checks_output.txt`, **4 of 4 pass**, 34 s):

| Check | What | Result |
|---|---|---|
| P1 | s·G(s) equals the sine transform of g (three (p, a) pairs, quadrature) | gap 3e-14 |
| P2 | g rises to the rim exactly when a ≤ 1 (30 pairs, p from 1 to 6) | 30 of 30 |
| P3 | at p = 4, G = (1 − D²)^a F for a = 1, 2, 3 (exact sums) | gap 3e-41 |
| P4 | every zero in \|s\| < 60 is real: 4 proved cases, 7 gap cases (p = 1.5, 3, 4, 5, 6 at a from 1.2 to 4.5), and p = 6, a = 9 | 12 of 12 |

**Lean.** None of the proof was in Lean at this step (later steps added a conditional Lean theorem; see the status note at the top of N3). The rule and its open band are stated, as propositions with no proof, in
`topics/9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangBand.lean`, which compiles against Mathlib. The pieces that would
formalize first are step 1's slope computation and the integration by parts; Pólya's theorem and Cartwright–Levinson
aren't in Mathlib, so the whole proof would need them added or taken as stated assumptions.

### N3, sliding check. Is the sliding route alive?

**Next: run the check.** The idea: start at a = 1, where Lee–Yang is proved, and slide a up. A zero can
only leave the line by first meeting a neighbour there, so if neighbours never meet before a = p, the rule holds. For
Bessel functions (p = 2) the standard proof shows the zeros at a and a + 1 alternate, so I tested whether they alternate
here.

**Short answer: alive for p ≥ 2, not as it stands for 1 < p < 2.** For every roundness from 2 to 6 the zeros at a and
a + 1 alternate, and no two zeros meet anywhere in the open band. Below p = 2 the band is narrower than 1, so a + 1 is
already past p and its zeros have left the line: there's nothing to alternate with.

![Sliding route](figures/fig17-lee-yang-sliding-route.png)

*Figure 17. Left: at p = 3 every zero slides steadily to the right as a grows and none meet, inside the band (grey) or
just past it. Middle: at p = 1.5 the zeros start pairing up inside the band and the pairs meet and leave the line just
after a = p, the far pairs first, as the proved breaking side says. Right: at p = 4 the zeros at a = 2.5 (blue) and
a = 3.5 (orange) alternate along the line.*

- **What the numbers show.** In all 40 pairs where both a and a + 1 still have zeros on the line (p = 2 to 6, a from 1
  up to p), the zeros alternate in |s| ≤ 30. That includes 24 pairs with both a and a + 1 inside the band. Tracking the
  zeros in steps of 0.05 in a, the gap between neighbours stays at least 2.95 up to a = p at p = 3, and at least 1.85 at
  p = 1.5, where the first meeting in view comes at a = 1.7.
- **What a proof still needs.** Alternation only proves something with an identity that ties G at a to G at a + 1.
  Bessel functions have one (at p = 2, s·G at a equals a constant times the derivative of G at a − 1). For other p
  I don't see one, because the weight that appears after integrating by parts, x^(p−1)(1 − xᵖ)^(a−1), is the derivative
  of the cosine kernel only at p = 2. The equivalent statement, by the Hermite–Kakeya–Obreschkoff theorem, is that every
  weight (1 − xᵖ)^a (c − xᵖ) with c real gives a transform with only real zeros. That's a wider family than the one we
  started with, so it isn't easier on its face.
- **For 1 < p < 2.** The pairing has to use some other partner, one that stays on the line. The middle panel shows why
  it's harder there: the zeros already crowd in pairs inside the band.
- **Verdict.** The route is worth one more step for p ≥ 2: look for the identity linking a and a + 1, or prove the
  wider (c − xᵖ) family directly. For 1 < p < 2 it doesn't help as it stands.

**Checks** (`interlace_check.py` → `interlace_check.json`, then `interlace_summary.py` → `interlace_output.txt`,
**4 of 4 pass**, 35 s plus 2 s polish):

| Check | What | Result |
|---|---|---|
| I1 | zeros of G at a and a + 1 alternate wherever both are on the line, \|s\| ≤ 30 | 40 of 40 pairs |
| I2 | at p = 1.5, a + 1 has no zeros on the line for a = 1, 1.25, 1.5 | confirmed |
| I3 | no two zeros meet while a ≤ p (tracked in steps of 0.05) | none; first meeting at p = 1.5 is a = 1.7 |
| I4 | polish: findroot refines each zero (moves of 0.025 at most) and alternation still holds | holds |

### N3, step identity. The link between a and a + 1

**Next: look for it.** **Short answer: found, and it proves a new step, but it runs the wrong way to close
the band.** The identity holds at every roundness p. It carries Lee–Yang from a + 1 *down* to a, never up, so the open
band shrinks to one strip of width 1 just under a = p (for p ≥ 2). That strip is still open.

![Step identity](figures/fig18-lee-yang-step-identity.png)

*Figure 18. Left: at p = 3, each hump of s^κ G at a + 1 (orange) peaks exactly at a zero of G at a (blue), which is the
identity at work. Middle: what's left after stepping down; the dark strip is the only open part for non-even p, and the
hatched part follows from it. Right: why the identity won't climb: going from a to a + 1 needs a running integral F to
flip sign at every zero of G at a. It does at p = 3 (blue) and doesn't at p = 1.5 once a + 1 passes p (red).*

- **The identity.** With κ = (a + 1)p + 1, for every p > 0 and a ≥ 0,
  **(a + 1) p · G_a(s) = s G′_(a+1)(s) + κ G_(a+1)(s) = s^(1−κ) · d/ds [ s^κ G_(a+1)(s) ]**.
  It's one integration by parts: x · d/dx of (1 − xᵖ)^(a+1) equals (a + 1)p times ((1 − xᵖ)^(a+1) − (1 − xᵖ)^a).
  At p = 2 it is the classical Bessel recurrence, which is why the ball was easy.
- **What it proves (step down).** If every zero of G at a + 1 is real, every zero of G at a is real too, and the two sets
  of zeros alternate. Proof: write G_(a+1)(s) = φ(s²); φ has only positive zeros u_k and Σ 1/u_k converges. The identity
  makes G_a proportional to ψ = 2uφ′ + κφ, and ψ/φ = κ + 2 Σ u/(u − u_k). Off the real line its imaginary part is
  −2 Im(u) Σ u_k/|u − u_k|², which isn't zero, and for u ≤ 0 it is at least κ > 0. So every zero of ψ is a positive u,
  and every zero of G_a is real. Rolle's theorem on s^κ G_(a+1) puts exactly one zero of G_a between each pair of zeros
  of G_(a+1). This explains the alternation the sliding check saw.
- **What it buys.**
  1. The Lee–Yang set is closed under a → a − 1 at every roundness.
  2. For non-even p ≥ 2, the open band 1 < a ≤ p now follows from the **top strip p − 1 < a ≤ p** alone. For 1 < p < 2 the
     band is already narrower than 1, so nothing shrinks.
  3. For even p, where the rule says every a, it is enough to prove one unit-wide strip at a time, arbitrarily high up.
     The p = 4 whole-number result doesn't spread: stepping down from whole numbers only reaches whole numbers.
- **Why it won't climb.** Going up means integrating: s^κ G_(a+1) = (a + 1)p ∫₀^s t^(κ−1) G_a(t) dt. That keeps the
  zeros real only if the running integral flips sign at every zero of G_a. Far out, the rim's wave makes the lobes grow
  like s^((a+1)(p−1)), and the centre's steady push grows like s^((a+1)p−p). The wave wins when a + 1 < p (they tie at a + 1 = p),
  so the climb fails far out precisely where the rule says it breaks. Near the origin the first few lobes still have to be
  checked, and that is the same "first few zeros" problem in a sharper form. This is an explanation, not a proof.
- **In print.** I didn't search for the identity separately. It's the kind of parameter-shift relation these Bessel-like
  functions usually have, so I'd expect it to be known. I haven't seen it used for Lee–Yang, or the top-strip reduction.
- **Verdict: worth following.** For non-even p ≥ 2 the whole open question is now one strip under a = p, and the right
  panel suggests the attack: prove the running integral flips sign at the first few zeros when a + 1 ≤ p.
- **Lean.** `topics/9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangStep.lean` states StepDown, TopStrip and TopStripReduces against the
  definitions in `MathlibMap/LeeYangBand.lean`. It is statements only (definitions of propositions, nothing proved), and
  CI builds it with the rest of the Mathlib map.

**Checks** (`identity_check.py` → `identity_output.txt`, `identity_check.json`, **4 of 4 pass**, 20 s):

| Check | What | Result |
|---|---|---|
| K1 | the identity on the functions, by quadrature, at 5 (p, a, s) with p from 1.5 to 5 | gap 5e-17 |
| K2 | polish: the same identity coefficient by coefficient at 50 digits (exact Beta-function step), k < 40 | gap 8e-50 |
| K3 | each gap between zeros of G at a + 1 holds exactly one zero of G at a (polished zeros) | 40 of 40 pairs |
| K4 | the climb's sign test: alternates at p = 3 (a = 1 → 2) and p = 1.5 (a = 0.4 → 1.4), fails at p = 1.5 (a = 1 → 2) | as predicted |

### N3, top strip. The strip p − 1 < a ≤ p through the shape dial

**Next: go after the strip.** **Short answer: not proved for every p, but now a finite check for
each p, and that check passes at every p I ran (2.5, 3, 5, 7).** Two of the theory's own moves do the work. Sliding the
roundness dial to the ball handles everything far from the centre. Peeling one shell (the step identity) handles the
first few zeros near the centre. What still needs a real proof is a bound that works for all p at once.

![Top strip](figures/fig19-lee-yang-top-strip.png)

*Figure 19. Left: how far the roundness-p function is from the ball's (scaled), on circles of growing radius. Once it's
below 1 the two have the same zeros inside, and the ball's are all real. Each curve settles at the dotted level, which
is the centre's kink, |sin(πp/2)|/p^(p−1). Middle: at p = 5, a = 5 the zeros sit in different places near the centre but
match one for one. Right: peeling one shell, the weighted lobes grow from the very first one.*

- **Move 1: slide the roundness dial to the ball, keeping a fixed.** Near the rim, 1 − xᵖ ≈ p(1 − x) whatever p is, so far
  out G at roundness p looks like (p/2)^a times the ball's G. The only difference is the kink at the centre. On a
  circle through a crest of the rim wave, the kink's share settles at |sin(πp/2)|/p^(p−1), which is below 1 for every
  p > 1. So past some radius, Rouché's theorem gives G_p exactly as many zeros inside as the ball, and the ball's are all
  real. The same picture shows why the rule stops at a = p: above it, the kink's share on the real axis grows without
  bound and the comparison fails.
- **Move 2: peel one shell.** By the step identity, s^κ G_a is a running integral of t^(κ−1) G_(a−1), with κ = ap + 1. If
  the weighted lobes of G at a − 1 grow one after another, G at a changes sign between every pair of neighbouring zeros
  of G at a − 1. That puts one zero in each gap, and the count against the ball leaves no room for any other zeros.
- **What the numbers say.** The far zone starts at radius 17–19 for p = 2.5 and 3, 37–69 for p = 5, and about 157 for
  p = 7: it grows quickly with p. Inside it the zero counts match the ball's exactly (4, 4, 9, 19 and 46 zeros). The
  weighted lobes grow from the first lobe in every case, by a factor of at least 1.85 each step. Across the whole strip
  at p = 3, in steps of 0.05, the margin stays under 0.17 and the counts match.
- **What's still missing.** Two bounds that hold for every p: an explicit radius where the ball comparison starts (it
  grows fast with p, so the 1/s corrections need a real estimate), and an inequality showing each weighted lobe beats
  the one before. The lobes have a wide cushion, so that inequality is the most promising target. To be a proof for a
  single p, the numbers here would also need interval arithmetic and a step over the continuous range of a.
- **In print.** Rouché against a Bessel function and Sturm-type lobe arguments are standard tools for zeros of Fourier
  integrals. I didn't search for this combination applied to p-balls.
- **Verdict: worth following.** The strip is now a finite, checkable statement for any one roundness, and every case
  passes. Turning the lobe growth into an inequality would come close to finishing the rule.

**Checks** (`strip_check.py` → `strip_output.txt`, `strip_check.json`, **5 of 5 pass**, 52 s):

| Check | What | Result |
|---|---|---|
| S1 | far zone: past a radius, roundness p stays within 90% of the ball on every tested circle | p = 2.5, 3, 5, 7: from r = 17 to 157 |
| S2 | near zone: inside that radius, real zeros of G_p equal the ball's count | 7 of 7 (4 to 46 zeros) |
| S3 | peeling a shell: weighted lobes grow from the first, so each gap gets a sign change | smallest growth factor 1.85 |
| S4 | whole strip at p = 3, a from 2.05 to 3 in steps of 0.05: margin and count | 20 of 20, margin ≤ 0.17 |
| S5 | polish: zeros refined with findroot; first lobes by direct quadrature against the identity | gap 2e-39 |

### N3, lobe law. Do the weighted lobes always grow?

**Next: try to prove the lobe-growth inequality.** **Short answer: proved far out for every p,
not yet from the first lobe.** Far out the lobes follow a simple law, and its safety margin is the same kink share,
|sin(πp/2)|/p^(p−1), that the ball comparison had. That margin is below 1 for every p > 1, so the lobes grow from some
point on at every a ≤ p, and the operation fails exactly past a = p, where the rule breaks. Near the centre the lobes grow much
faster than the operation needs, so the tight place is far out, not near the centre. What's missing is an explicit radius
where "far out" starts.

![Lobe law](figures/fig20-lee-yang-lobe-law.png)

*Figure 20. Top left: how much faster each weighted lobe is than the one before, divided by what the weight alone would
give. It zigzags down onto two lines, 1 ± the kink share, and never goes below the lower one. Top right: why it zigzags.
The rim wave rides on a small one-signed offset from the centre's kink, so lobes of one sign come out a bit bigger. Bottom
left: at p = 3 the zigzag closes inside the strip and opens past a = p, until lobes shrink. Bottom right: the operation's floor
at a = p for every roundness, with the smallest value seen over all lobes; every case sits above the floor.*

- **Why lobe growth is the whole job.** Pólya settles a ≤ 1. Peeling one shell, if G at a − 1 has real zeros and every
  weighted lobe beats the one before, G at a gets a zero in every gap, and the zero count against the ball (exact far out
  for a ≤ p) leaves room for no others. So lobe growth at every a between 1 and p, for every lobe, climbs in whole steps
  from Pólya's base to the top and proves the holding side at every p.
- **The operation.** Far out, G at a − 1 is a rim wave of size p^(a−1) Γ(a) t^(−a) plus a one-signed term from the centre's kink,
  (a − 1) Γ(p + 1) sin(πp/2) t^(−p−1) (Erdélyi's endpoint expansion). The weight t^(ap) makes each lobe bigger by the
  factor (1 + π/z)^(a(p−1)), about 1 + πa(p − 1)/z. The rim's smaller terms change every lobe in the same smooth way, so
  they drop out of the ratio. The kink pushes alternate lobes up and down. Put together:

  (L_(k+1)/L_k − 1) · z_k / (π a (p − 1)) = 1 ± B · z_k^(a−p) + O(1/z_k), with
  B = (a − 1) Γ(p + 1) sin(πp/2) / (a (p − 1) p^(a−1) Γ(a)).

  At a = p this is 1 ± sin(πp/2)/p^(p−1). Below a = p the kink part fades. Above a = p it grows without bound, and
  lobes start shrinking: the same edge as the rule.
- **Status.** This proves lobe growth past some radius, for every p and every a ≤ p, using standard asymptotics. The
  radius isn't explicit. The numbers say the operation's floor already holds from the first lobe: across 28 cases (7
  roundnesses, a from 1.5 to p) every lobe sits above it, approaching from above. So the sharp inequality to prove is

  (L_(k+1)/L_k − 1) · z_k ≥ π a (p − 1) (1 − |B| z_k^(a−p)) for every lobe.
- **What would finish it.** For one p: explicit error constants in the endpoint expansion, then a finite check of the
  first lobes. For every p at once, those constants would also have to be uniform in p. For large p the rim becomes a
  thin layer of width about 1/p shaped like 1 − e^(−y), which is the natural tool there. I didn't do either yet.
- **In print.** The ball's version is classical: lobes of t^μ J_ν grow when μ > 1/2, by Sturm-type monotonicity (Lorch
  and Szegő 1963). I didn't find the kink-share law for p-balls.
- **Verdict: worth following.** The last gap is now one explicit inequality with a named constant, and the same constant
  shows up in both halves of the argument, which is a good sign this is the right route. For each single p the rest is
  bookkeeping. A proof for every p at once probably also needs the large-p rim picture.

**Checks** (`lobe_law_check.py` → `lobe_law_output.txt`, `lobe_law_check.json`, **5 of 5 pass**, 97 s):

| Check | What | Result |
|---|---|---|
| L1 | at a = p the lobe excess tends to 1 ± sin(πp/2)/p^(p−1), by lobe sign (fit on 68 lobes out to s = 220) | p = 2.5, 3, 3.5: kink −0.1789, −0.1111, −0.0309 measured −0.1780, −0.1096, −0.0298 |
| L2 | inside the strip the kink term fades like z^(a−p) with the predicted size (out to s = 500) | p = 3, a = 2.5: −0.261 vs −0.260; p = 2.5, a = 2: −0.313 vs −0.313 |
| L3 | every step of the climb: 7 roundnesses (2.2 to 6), a = 1.5 and three values in the strip, out to s = 120 | 28 of 28: every lobe grows (smallest ratio 1.044) and stays above the floor |
| L4 | past the edge (p = 3, a = 4.5) the kink wins and a lobe shrinks | first shrinking lobe after s = 43 |
| L5 | polish: first three lobes by direct quadrature against the identity; refined zeros | agree to all 50 digits |

### N3, p = 3. A full proof at one roundness

**Next: work out p = 3 explicitly, with no gap.** **Short answer: proved, computer-assisted.** At
roundness 3, Lee–Yang holds for every a ≤ 3, that is for a uniform spin in every dimension n ≤ 10, and it breaks for
every n > 10 (proved earlier). So **the rule n ≤ 1 + p² now holds at p = 3**, computer-assisted and not refereed. The far-out argument takes over at
s = 21, about the 7th zero, and every zero before that was boxed and checked with error-bounded arithmetic on 200 boxes.
Two links are cited rather than re-proved: Pólya's 1918 theorem and Krein's partial-fraction theorem.

![p = 3 proof](figures/fig21-lee-yang-p3-proof.png)

*Figure 21. Top left: the climb. Pólya gives a ≤ 1; two whole steps carry it to a = 3, where it stops because the rule
breaks past it. Top right: every zero of G at b, coloured by the sign of G at b + 1 there. The colours alternate up
every column, which is what each step needs. Below s = 21 every zero was boxed; above it the explicit inequalities
take over, and the two zones share a zero in every box. Bottom left: why it alternates. At each zero of G at 2, G at 3
sits near a crest of its own wave, clear of the small offset from the centre's kink. Bottom right: the three far-zone
margins, proved positive at s = 21 for every b in [0, 2]; they only grow further out.*

- **What was asked for, and what I used instead.** The plan was to make the lobe law's radius explicit. At p = 3 a
  cleaner test does the same job: check the *sign of G at b + 1 at each zero of G at b*. Lobe growth was only ever a
  way to get that sign pattern, and the sign itself is easier to bound.
- **The climb.** For b in [0, 1], G at b has only real simple zeros (Pólya, section N3 proof, step 1). Suppose G at b
  has real simple zeros and G at b + 1 alternates in sign at them. Write u = s². Then G at b + 1 over G at b has simple
  poles at the zeros, its residues all have one sign, and it tends to 0 up the imaginary axis (like 3(b + 1)/y). Krein's
  theorem for functions of this growth then says the ratio is exactly the sum of its poles, so it maps the upper half
  plane into one half plane. Such a function has a zero between each pair of poles and nowhere else off the real
  u axis. One more zero could sit below the first pole, at negative u (an imaginary s), but G is positive on the
  imaginary axis, so it can't. So G at b + 1 has only real zeros, interlacing those of G at b. Two steps, b in [0, 1]
  then b in [1, 2], cover a up to 3.
- **An exact formula far out.** At p = 3, turning the integration path upward from 0 and from 1 gives, exactly,
  G(s) = C(s) + |J(s)| sin(s − πc/2 + arg J(s)), where C is a small one-signed term from the centre and J a smooth rim
  amplitude, each a Laplace integral with explicit bounds. It matches the defining integral to 1e−32.
- **The far zone, s ≥ 21.** With that formula, three inequalities finish the job at every zero past 21: the rim wave
  beats the centre term (|C|/|J| < 1), so G at b has exactly one simple zero per half-turn; and G at b + 1 is close
  enough to its predicted crest to keep the sign the phase gives it. Every bound is monotone in s, so checking s = 21
  with interval arithmetic on 40 boxes in b covers all s ≥ 21. Smallest margins: 0.96, 0.91 and 0.16 (the last one at
  b near 2, where the step is tightest).
- **The near zone, s ≤ 25.** On 200 boxes of width 0.01 in b, G at b and G at b + 1 were enclosed with Taylor models in s
  and in b, evaluated in exact integer arithmetic at 900 bits. In every box there are exactly 7 zeros below 25, each
  isolated (sign change, nonzero slope), and G at b + 1 has a definite, alternating sign at them. Each box reaches a
  zero past 21, so the near and far zones overlap.
- **How solid it is.** Every constant is now a whole number or an exact fraction, and every number after the exact
  integer sums is an outward-rounded interval, so no step leans on float rounding or an ad hoc margin (section N3,
  p = 3 constants). What isn't machine-checked is the analytic side: the contour formula and its remainder bounds were
  derived by hand and checked numerically, and Pólya and Krein are cited.
- **What Lean can hold.** `topics/9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangP3.lean` (built by CI with the Mathlib map) states the result (`RuleAtThree`, `StripAtThree`) on top of the
  `LeeYangStep` definitions, with no sorry, because it only states. Proving it in Lean would need Pólya's theorem, Krein's
  theorem and a verified interval certificate, none of which Mathlib has.
- **What it says about other p.** Nothing here is special to 3 except the contour formula, which needs p whole. At p = 5
  or 7 the same certificate should run with more rim terms. At a fractional p the rim needs a different expansion. Every
  p at once still needs the explicit, uniform version of the lobe law.
- **Verdict: worth following.** This is the first roundness where the in-between rule is fully proved (p = 2 was already
  known, p = 4 only at whole a). It shows the route works end to end, and the far-out margins are wide everywhere except
  near the top of the strip, which is where any general proof will be tight.

**Checks** (`p3_certificate.py` → `p3_certificate_output.txt`, `p3_certificate.json`, **5 of 5 pass**, 85 s; rerun below):

| Check | What | Result |
|---|---|---|
| F1 | far zone: for every b in [0, 2] and every s ≥ 21, the three inequalities hold (interval arithmetic, 40 boxes) | worst margins 0.960, 0.911, 0.159 |
| N1 | near zone: on 200 boxes covering b in [0, 2], every zero of G at b in [0, 25] is isolated | 7 zeros in every box |
| N2 | near zone: G at b + 1 has a definite sign at each of those zeros, and the signs alternate | 200 of 200 boxes |
| N3 | overlap: in every box the near zone reaches a zero past s = 21 | 200 of 200 boxes |
| P1 | polish: the contour formula against the defining integral, 4 spot checks | gap 1e−32 |

### N3, p = 3 constants. Whole numbers instead of decimals

**Next: check them in Lean**, and ask whether the constants can be ratios or whole numbers. **Short
answer: yes, all of them.** The two decimals with a safety margin, 0.75 and 2.11, are replaced by the whole numbers
**2 and 6**, and the certificate still passes. Every other constant was already a whole number or an exact fraction.
Lean checks the comparison that gives 2 and 6.

- **Where the 2 and the 6 come from.** The certificate needs bounds on L2 = ∫₀¹ log²(1 − x³) dx and
  L3 = ∫₀¹ |log(1 − x³)|³ dx. On [0, 1], 1 − x ≤ 1 − x³, so |log(1 − x³)| ≤ |log(1 − x)|, and
  ∫₀¹ |log(1 − x)|^k dx = k! (Euler's integral). So **L2 ≤ 2! = 2 and L3 ≤ 3! = 6**. They're looser than the true values,
  but the boxes are small enough that the slack doesn't matter.
- **The true values aren't fractions.** Numerically L2 = 18 − √3 π − 9 log 3 + π²/4 + (9/4) log² 3 + (√3/2) π log 3 − ψ′(1/3)
  (found by integer-relation search and matched to 80 digits, not proved). As fraction brackets from the series
  −log(1 − x³) = Σ x^(3k)/k: **747/1000 < L2 < 748/1000** and **1051/500 < L3 < 263/125**.
- **Every constant, in whole-number or fraction form:**

| Constant | Was | Now |
|---|---|---|
| L2 (second c-derivative) | 0.75 | **2** (= 2!) |
| L3 (third c-derivative) | 2.11 | **6** (= 3!) |
| far-zone remainders | 720, 5040, 362880, 3628800 | unchanged: 6!, 7!, 9!, 10! |
| far zone starts at | 21 | 21 |
| near zone reaches | 25 | 25 |
| cell width in s | 1/8 | 1/8 |
| box half-width in b | 1/200 | 1/200 |
| central-difference step | 10⁻¹² | 1/10¹² |
| error terms in b | about 1e−5 | δ²·L2/2 = **1/40000**, η²·L3/6 = **1/10²⁴** |
| float safety margins (1e−25, 1e−13 relative) | used | **removed**, replaced by interval error bounds |

- **A slip it caught.** The old near-zone code took the b-derivative from two rounded floats, and it never charged for
  that rounding (up to about 5e−7 per value). The new code takes the difference of the exact integers first. No box
  changed its verdict.
- **What Lean holds** (`topics/9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangP3Constants.lean`, built by CI with the Mathlib map): the pointwise comparison 1 − x ≤ 1 − x³ and the log comparison,
  for every power k; the integral comparison ∫₀¹ |log(1 − x³)|^k ≤ k!, with Euler's integral and integrability passed in
  as hypotheses; and the exact fractions above. Euler's integral itself is classical, and Mathlib has it as the Gamma
  integral. I haven't done the change of variables that connects the two. **Still outside Lean:** the 200 boxes and
  the far-zone inequalities, which are rigorous interval computations in Python, the contour formula's remainder bounds,
  and Pólya and Krein.

**Checks** (`p3_certificate.py`, rerun with the whole-number constants and interval bookkeeping, **5 of 5 pass**, 205 s):
the same F1, N1, N2, N3 and P1 as above, with the same results. The run is slower because of the interval
bookkeeping.

### N3, refactor. One core for every roundness

**Next:** refactor the p = 1, 2, 3 proofs the way you'd refactor code, centralize what they share, and aim
at every p. **Short answer: refactored, not yet proved for every p.** Every proof so far uses the same three cited
tools and the same induction. The Lean core proves that induction once, so **the rule at any roundness p now follows
from a single statement, "G at b + 1 alternates at the zeros of G at b, for every step 0 < b ≤ p − 1."** p = 1, 2 and 3
are short instances. For every p at once, the far-out half of that statement looks uniform: same formula, same margin
at every p. The near half grows with p and is still a per-p check.

![Refactor](figures/fig22-lee-yang-refactor.png)

*Figure 22. Top: the refactor as a call graph. A toolkit of cited facts and one per-p input feed a core theorem
proved in Lean, and each known roundness is an instance. Bottom left: with the exact contour pieces, without the
certificate's remainder bounds, the three far-zone tests hold from s ≈ 2 at p ≤ 1.5 up to s ≈ 20 at p = 7. The
p = 3 certificate's 21 came from its loose bounds, not from the math. Orange numbers count the zeros before the
takeover, which still need boxing. Bottom right: far out, the tight test's margin is 1 − |sin(πp/2)|/p^(p−1) at
every roundness, the same kink share as the lobe law. It's positive for every p > 1 and equals 1 at even p.*

- **What was shared.** Pólya's base (a ≤ 1), a climb in whole steps (b → b + 1, by Krein's theorem, once G at b + 1
  alternates at the zeros of G at b), and the break past a = p. The p = 1 proof is just the base. The p = 2 proof is
  the climb with Bessel interlacing as the input. The p = 3 proof is the climb with the certificate as the input.
- **The core, in Lean** (`topics/9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangCore.lean`, built by CI with the Mathlib map). A `Toolkit` structure holds the three cited facts. Then, proved:
  `holds_of_alternatesBelow` (base + climb + alternation give Lee–Yang for every a ≤ p, by induction on ⌈a⌉),
  `rule_of_alternatesBelow` (add the break to get the rule as an iff), the instances `holds_one`, `holds_two`,
  `holds_three` and `rule_three`, and `holding_half_of_alternation`. The last one says that alternation at every p would
  give the holding half everywhere.
- **What's left per p, exactly.** One statement, `AlternatesBelow p`. Splitting it the way the p = 3 certificate does:
  - *Far zone:* the exact contour formula G = C + |J| sin(s − πc/2 + arg J) holds at every roundness, not only whole
    p (checked at p = 1.5, 2.5, 3.7, 5.3). With it, the three far-zone tests hold past a takeover point at all 7
    roundnesses scanned, and the tight one tends to the kink margin, which is positive for every p > 1. To make this a
    theorem for every p, the remainder bounds on C and J need to be explicit functions of p. At p = 3 that was a page
    of Watson-type bounds, and nothing in it looked special to 3.
  - *Near zone:* the zeros before the takeover. That's 0 at p ≤ 1.5, 1 at p = 2.5 to 3.5, 3 at p = 5 and 6 at p = 7, so it
    grows with p. It's a finite box check for any bounded range of p. Large p needs its own argument, probably the
    thin rim layer from the lobe law.
  - *Near p = 1:* the margin goes to 0 as p → 1, but there the climb is tiny (b ≤ p − 1) and the tests hold from the
    start in the scan, so it looks harmless. It needs care in a uniform proof.
- **What's cited rather than in Lean.** Pólya 1918, Krein's theorem, the break, Bessel interlacing (p = 2) and the
  p = 3 certificate. p = 4 at whole a used Laguerre's operator instead, so it isn't an instance of this core yet.
  Running the certificate at p = 4 would make it one.
- **Verdict: worth following.** The refactor turns "prove the rule" into one family of inequalities about two explicit
  Laplace integrals. The far-out part already shows the same margin at every p. The most useful next step is the
  far-zone bounds as explicit functions of p. That would make the far half a theorem for every p and leave a near
  zone of a few zeros per p. (Done next, for 1.1 ≤ p ≤ 8: section N3, far bounds.)

**Checks** (`general_p_far.py` → `general_p_far_output.txt`, `general_p_far.json`, **4 of 4 pass**, 244 s; numerical
exploration, not a certificate):

| Check | What | Result |
|---|---|---|
| R1 | contour formula against the defining integral at non-whole roundness | p = 1.5, 2.5, 3, 3.7, 5.3: gap ≤ 7e−10 |
| R2 | three far-zone tests with exact C and J, 7 roundnesses × 6 steps, s from 2 to 320 | take over at s ≈ 2, 2, 4.0, 4.7, 4.3, 10.3, 20.5 for p = 1.25, 1.5, 2.5, 3, 3.5, 5, 7 |
| R3 | far-out margin of the tight test against 1 − \|sin(πp/2)\|/p^(p−1) | 0.126/0.126, 0.422/0.423, 0.821/0.821, 0.888/0.889, 0.968/0.969, 0.994/0.998, 0.980/1.000 |
| R4 | zeros of G at b before the takeover | 0, 0, 1, 1, 1, 3, 6 |

### N3, far bounds. The far-out half as formulas in p

**Next: work out the far-out bounds as formulas in p.** **Short answer: done for every roundness from
1.1 to 8, by interval arithmetic, with spot checks out to p = 16.** Every constant in the far-zone argument is now a
formula in p, and **for each p there's a proved point T\*(p) past which the step b → b + 1 always works, at every step
0 ≤ b ≤ p − 1.** T\*(p) grows like p²: about 16 at p = 2, 26 at p = 3, 74 at p = 5, 150 at p = 7 and 197 at p = 8, so
never more than 3.3 p² from p = 3 to 8. What's left of the rule for these p is the near zone below T\*(p).

![Far bounds in p](figures/fig23-lee-yang-far-p.png)

*Figure 23. Top: the proved takeover T\*(p) (blue steps, one per box of roundness) against the point where the tests
really start to hold with the exact pieces (orange). The proof's point is about 3p², and the real one is about 0.4p².
Near p = 1 the takeover climbs again, because the margin itself shrinks like 2.2 (p − 1)². Bottom left: at p = 3, top
step, the three proved margins rise to the kink margin 8/9. Bottom right: why the cost is p². The weight y^c e^(−sy)
peaks near y = p/s, and the bounds only control a window of width about 1/p, because the first zero of w sits at
2 sin(π/p). So s has to be a few times p² before the weight sits inside the window.*

- **The formulas.** J = p^c Γ(c + 1) (s − iβ)^(−c−1) (1 + E) with β = c(p − 1)/2. The error E has two parts. Inside a
  window of width κ/(p + 2), the second-order term of log w is kept exactly, (p − 1)(5 − p)/24, and only the third
  order is bounded. Outside the window, |w/p| ≤ (1 + y²/2)^(p−1) gives a binomial sum. C gets three terms led by
  c|sin(πp/2)| Γ(p + 1)/s^(p+1). Every piece is a closed expression in p, c and s, with two free knobs κ and λ.
- **Checked against the exact values** (F1): at p = 1.25 to 7, c up to 8 and s = 10 to 300, every bound holds. The
  closest the true error comes to its bound is 94% for J; the C bound is exact at c = 1.
- **Certified** (F2): 676 boxes cover 1.1 ≤ p ≤ 8 and every step. Each box is evaluated with intervals, so it
  covers every p and every b inside it at once. Boxes split where the margin was thin, mostly near p = 1.1. Every
  bound decreases in s past (p + 1)/(λ 2^(−1/p)), and every certified T sits past that point, so positive margins at
  T hold for every larger s.
- **Spot checks outside that range** (F3): T\* is about 97 at p = 1.01, 41 at p = 1.03 and 1.05, 328 at p = 10, 466 at
  p = 12 and 982 at p = 16.
- **Compared with the p = 3 certificate.** Its own bound was 21, from constants fitted to p = 3. The general formulas
  give about 26 there. That's 5 more, the price of one set of formulas for every p.

**How solid.** The interval runs are rigorous given the formulas. The formulas themselves come from Taylor
remainders, binomial tails and the contour turn, all derived by hand. F1 checks them numerically at 136 points. None of
it is in Lean yet. Pólya and Krein are cited as before.

**What it changes.** The per-p input `AlternatesBelow p` now splits cleanly. Past T\*(p) it's proved for every
1.1 ≤ p ≤ 8. Below T\*(p) it's a near zone of about T\*/π zeros per step: around 8 at p = 3 and 60 at p = 8. At p = 3
that near zone is already boxed (section N3, p = 3). For other p in the range it's a finite interval computation of
the same kind, but its size grows like p² per step. (Done next, for 1.1 ≤ p ≤ 5: section N3, near zone.)

**Verdict: worth following, with a clear limit.** The far half is now a theorem-shaped statement for a whole range of
p, not one p at a time. The near zone is the bottleneck. A near-zone run like p = 3's over 1.1 ≤ p ≤ 5 is the natural
next step, and it looks feasible, since the zero count stays under about 25 per step there. Every p at once needs
something new for large p, because a box check whose size grows like p² can't cover all p. The proved point is 6 to 7
times the real one, so tighter bounds would shrink the near zone. Turning the path to steepest descent is the
obvious route, but the zero of w at angle π/p gets in the way for large p.

**Checks** (`far_bounds_p.py` → `far_bounds_p_output.txt`, `far_bounds_p.json`, **4 of 4 pass**, 779 s):

| Check | What | Result |
|---|---|---|
| F1 | every bound against exact J, J′, C, C′ by quadrature (p = 1.25 to 7, c ≤ 8, s = 10 to 300) | all hold; closest 0.94 of the bound |
| F2 | T\*(p) on boxes covering 1.1 ≤ p ≤ 8, every step b in [0, p − 1], interval arithmetic | 676 boxes, all certified |
| F3 | T\* at p = 1.01, 1.03, 1.05, 10, 12, 16 on step boxes | 97, 41, 41, 328, 466, 982 |
| F4 | T\*/p² for 3 ≤ p ≤ 8; p = 3 against the certificate's 21 | at most 3.29; 26.6 |

### N3, near zone. The rule proved for every roundness from 1.1 to 5

**Next: box the near zone.** **Short answer: done. The near zone passes for every roundness from 1.1
to 5, so with the far bounds above, the holding half is now proved, computer-assisted, for every a ≤ p at every p from
1.1 to 5. With the breaking half, the rule is a theorem on that whole range: the zeros are real exactly when a ≤ p,
that is n ≤ 1 + p². The one leftover is p = 4, where the rule says every a and a > 4 is still proved only at whole
a.** At p = 5 that's every ball dimension up to 26. 3,276 boxes cover
every pair (p, b) with 1.1 ≤ p ≤ 5 and 0 ≤ b ≤ p − 1. In each box, every zero of G at step b below the end of the grid
is isolated, G at b + 1 has a definite sign there, and the signs alternate. Each box also reaches past the far zone's
T\*(p), so the two halves join.

![Near zone in p](figures/fig24-lee-yang-near-p.png)

*Figure 24. Top: every box in (p, b), coloured by how many zeros it isolates (8 to 24). The line is b = p − 1, the top
step; boxes poke past it because they're square, and the part above isn't needed. Bottom left: one of the hardest
boxes, p = 4.925 at the top step. At each zero of G at b (blue dots), G at b + 1 is + − + − … in turn. Bottom right:
the near zone (blue, up to the end of each strip's grid) and the far zone (green, from T\*(p)) overlap at every p.*

- **How a whole range of p is covered at once.** At rational (p, c), G is an exact power series with Beta-function
  coefficients, summed with big integers, so each node value carries an error under 2^(−200) e^s. On 14 big boxes
  (a strip of p times a unit range of c) these values are interpolated at 9 to 16 nodes in each direction. The
  interpolation error is bounded with no fitting. In c, every c-derivative of G is at most n!, because 1 − x ≤ 1 − x^p.
  In p, (1 − x^p)^c stays analytic and below 2^c for Re p > 0, so Cauchy's bound applies. Together they give an error
  under 3.4 × 10^(−9) everywhere.
- **The zero test** is the p = 3 certificate's: cells of width 1/8 in s, Taylor models with 7 derivatives, and a run of
  cells holds one zero when its ends have opposite signs and its slope keeps one sign. One thing is new. Near p = 5 a
  zero of G at b + 1 can sit inside the same run, so the sign is checked only on the sub-cells (width 1/128) where G at
  b can still vanish.
- **Splitting.** 45 boxes came from splitting a box in four, up to 4 times. All of them sit on the top step below
  p = 1.35, where the part of a box past the rule's edge matters most.
- **Matches p = 3.** The boxes containing p = 3 pass, as the separate p = 3 certificate says they should.

**How solid.** The node values are exact. The interpolation bounds are proved by hand. The box sweep runs in
double-precision floats, with a worst-case rounding bound added at every step, but without directed rounding. Z4
checks the surrogate against direct quadrature at random points: every value lands inside its enclosure. The numbers aren't in Lean, but the
reasoning that turns them into the rule now is (section N3, near zone in Lean). Pólya (base step b ≤ 1) and Krein (the climb) are cited as before, and the step
identity carries the result down from a + 1 to a.

**What it changes.** For 1.1 ≤ p ≤ 5 the per-p input `AlternatesBelow p` is now fully checked: near zone here, far zone
above. With the breaking half proved earlier, the rule n ≤ 1 + p² is a theorem, computer-assisted, on that whole range,
not only at p = 3 (at p = 4, a > 4 is still open between whole numbers). What remained open: p below 1.1, where the far takeover climbs because the kink margin shrinks like
(p − 1)², and p above 5. (Both were later closed for p ≤ 50: below 1.1 on paper on Dec 22, section N3, "The rule for 1 < p ≤ 4/3" and the strip after it; above 5 by the runs below.)

**Verdict: worth following, up to a point.** It closes the rule on a whole interval of roundness, and the run takes only
3½ minutes. Stretching it to p = 8 looks feasible, at roughly 60 zeros per step and a few times the work. Every p at
once can't come from this method, because the near zone grows like p². That needs a new far bound that takes over
much earlier, or an argument that doesn't count zeros. The next steps worth taking are pushing to p = 8, or
moving the near-zone check into Lean on the shared core, which would make the rule on 1.1 ≤ p ≤ 5 machine-checked
rather than Python-checked.

**Checks** (`near_zone_p.py` → `near_zone_p_output.txt`, `near_zone_p.json`, **5 of 5 pass**, 202 s):

| Check | What | Result |
|---|---|---|
| Z1 | every zero of G at b in [0, end of grid] isolated, on boxes covering 1.1 ≤ p ≤ 5 and 0 ≤ b ≤ p − 1 | 3,276 boxes, 8 to 24 zeros each |
| Z2 | G at b + 1 has a definite sign at each such zero, and the signs alternate | all boxes |
| Z3 | every box reaches a zero past the far zone's T\*(p) | all boxes |
| Z4 | surrogate against direct quadrature at 12 random points (polish) | all inside; widest enclosure 3.9e-9 |
| Z5 | boxes containing p = 3 are certified | 81 boxes |

### N3, near zone to p = 8. The rule proved out to roundness 8

The next gap on the list. **Short answer: closed. The near zone passes for every roundness from 5 to 8, so the rule
is now proved, computer-assisted, for every p from 1.1 to 8: the zeros are real exactly when a ≤ p, that is
n ≤ 1 + p², which at p = 8 is every ball dimension up to 65.** The leftovers are the even roundness 4, 6 and 8, where
the rule says real zeros for every a. Below a = p they're proved like every other p. Above a = p they're still open,
except at whole a for p = 4. 6,630 new boxes cover 5 ≤ p ≤ 8 and every step 0 ≤ b ≤ p − 1, each with 33 to 65 zeros,
and every one passes on the first try, with no splitting.

![Near zone to p = 8](figures/fig25-lee-yang-near-p8.png)

*Figure 25. Top: every box from both runs in (p, b), coloured by how many zeros it isolates. The red lines are the even
roundness, where the rule wants every a and the part above a = p is still open. Bottom left: one of the hardest boxes,
p = 7.95 at the top step, with each curve divided by the local size of its wiggles. At each of the 32 zeros of G at b
shown, G at b + 1 has a sign, and the signs alternate. Bottom right: near zone (blue, to the end of each strip's grid)
and far zone (green, from T\*(p)) overlap at every p from 1.1 to 8.*

- **Same method, more digits.** The run is the 1.1 to 5 code with a range switch. Node values use 420 bits instead of
  200, Taylor models 10 derivatives instead of 7, and 24 interpolation nodes in c instead of 16. That buys an
  interpolation error under 8 × 10^(−15), which is needed because G near the end of the grid is about 10^(−9) at p = 8.
- **Cost.** About 1 hour 40 minutes for the exact node values (21 big boxes, cached so a run can resume) and 15
  minutes for the boxes, on 4 cores. The near zone grows like p², so this is about as far as the method goes cheaply.
- **Lean.** The Lean file now has `NearCert58`, the matching named input for this run, and `rule_range8`: the rule for
  every 1.1 ≤ p ≤ 8 that isn't an even whole number, from the same far bounds.

**How solid.** As for 1.1 to 5: exact node values, hand-proved interpolation bounds, a float sweep with a worst-case
rounding bound but no directed rounding, and Z4 checking the surrogate against direct quadrature.

**Verdict: worth it, and the method's natural stopping point.** It doubles the proved range at modest cost. Past 8 the
zero count per step and the grid both keep growing like p², so every p at once still needs a new idea: a far bound that
takes over much earlier, or an argument that doesn't count zeros. The even roundness above a = p is the other real gap.
At p = 4 it reduces to a cleaner question: since multiplying by (1 + x²) is safe (Laguerre), it's enough to show real
zeros for (1 − x²)^c (1 + x²)^θ with θ the fractional part of c, between 0 and 1. Numerically the zeros just slide as θ
goes from 0 to 1, with no collisions, but I have no proof.

**Checks** (`near_zone_p.py` with `NZ_RANGE=5-8` → `near_zone_p58_output.txt`, `near_zone_p58.json`, **5 of 5 pass**,
6,913 s):

| Check | What | Result |
|---|---|---|
| Z1 | every zero of G at b in [0, end of grid] isolated, on boxes covering 5 ≤ p ≤ 8 and 0 ≤ b ≤ p − 1 | 6,630 boxes, 33 to 65 zeros each |
| Z2 | G at b + 1 has a definite sign at each such zero, and the signs alternate | all boxes |
| Z3 | every box reaches a zero past the far zone's T\*(p) | all boxes |
| Z4 | surrogate against direct quadrature at 12 random points (polish) | all inside; widest enclosure 2.9e-14 |
| Z5 | the top step b = p − 1 is covered with no gap in p | 120 boxes touch it |

### N3, near zone in Lean. The reasoning machine-checked, the numbers cited

**Next: move it into Lean**, built by CI. **Short answer: the reasoning is in
Lean and builds against Mathlib in CI with no `sorry`; the box numbers stay as named inputs.** `LeeYangNearZone.lean`
proves everything between the two Python runs and the rule: a Taylor bound on a cell, one zero per run of cells,
alternation from a run certificate, the join of the near and far zones, and `rule_range`, the rule for every
1.1 ≤ p ≤ 5 on the shared core (and `rule_range8` out to p = 8, from the run in the section above). What Lean takes on trust is exactly two named statements, `NearCert` (the boxes) and
`FarCert` (the far bounds), plus the toolkit the core already cites (Pólya, Krein, the break).

![Near zone in Lean](figures/fig26-lee-yang-near-lean.png)

*Figure 26. Left: what the Lean file proves (blue) and what it takes as inputs (orange). The arrows are Lean
theorems. Right: the cell bound on a real cell of width 1/8 at p = 3. Lean's bound keeps G inside the blue band, which
stays above zero, so G is positive on the whole cell without sampling it.*

- **Taylor cell bound** (`taylor_cell`). If the (n + 1)-st derivative of G stays under M on a cell, then G moves by at
  most the Taylor terms plus M u^(n+1)/(n+1)! across it. This is the bound the box check uses on every cell.
- **One zero per run** (`RunCert.nearAlt`). A run whose ends have opposite signs and whose slope keeps one sign holds
  exactly one zero (intermediate value plus strict monotonicity). With no zeros in the gaps, the next step's signs at
  consecutive zeros are the run signs, which flip. That is `Alternates` up to the end of the grid.
- **Near + far** (`alternates_of_near_far`). The far zone gives alternation from T\*(p) on. A zero of G past T\*(p)
  but inside the grid makes the two pieces overlap, so every positive zero is covered.
- **The rule** (`holds_range`, `rule_range`). Fed into the core theorem, this gives Lee–Yang for every a ≤ p at every
  1.1 ≤ p ≤ 5, and the full "iff a ≤ p" for every such p that isn't an even whole number.

**How solid.** The file is required in CI and its axioms are printed by `Check.lean`. The first build had 5 errors,
all in the Taylor bound (one Mathlib lemma takes its arguments in a different shape now). One fix round made it clean.

**What it changes.** The trust in the rule on 1.1 ≤ p ≤ 5 now sits in two places only: the Python box run and the
hand-derived far bounds. Everything that turns those into the theorem is machine-checked.

**Verdict: done as far as it's worth going for now.** Putting the box arithmetic itself into Lean isn't practical with
this method. A full sweep is about 10^11 exact big-number operations, on a grid of about 7.6 million values, which is
far beyond what Lean's kernel can check in reasonable time. A different near-zone method (fewer, smarter enclosures)
would be needed first. The far bounds in Lean are a bigger job: they rest on contour integrals and Gamma-function
estimates that Mathlib only partly has.

### N3, even roundness above a = p. Reduced at p = 4, open at 6 and 8

*Superseded by the next section, which settles every even p.*

The next gap on the list. **Short answer: not closed, but p = 4 now reduces to one cleaner family, and the evidence for
it is strong.** At even roundness the rule says the zeros stay real for every a, so no finite box run can finish the
job: the climb would have to go on forever. At p = 4, write c = m + θ with m whole and 0 ≤ θ < 1. Then
(1 − x⁴)^c = (1 − x²)^c (1 + x²)^θ · (1 + x²)^m, and each factor 1 + x² is the operator 1 − D², which keeps real zeros
(Laguerre). **So it is enough to show real zeros for (1 − x²)^c (1 + x²)^θ with θ between 0 and 1.** At θ = 0 that is the
round ball (Bessel), the known whole-a case, and θ = 1 is one operator step from it.

![Even roundness](figures/fig27-lee-yang-even-p.png)

*Figure 27. Left: the reduction. Middle and right: how far each of the first 12 zeros moves as θ goes from 0 to 1, at
c = 8 and c = 20. Every zero moves down, and lower zeros move further, so neighbours drift apart rather than together.
Nothing can collide, so no pair can leave the real line.*

- **What the numbers show** (E4). At c from 4.2 to 35 and 21 values of θ, the count of real zeros never changes, every
  zero moves down as θ grows, and lower zeros always move further than higher ones. That last pattern is the useful
  one: if it holds in general, the gaps only widen, and real zeros follow by continuity from θ = 0.
- **Why this doesn't reach p = 6 or 8** (E5). Their extra factors, 1 + x² + x⁴ and 1 + x⁴, turn into operators with
  non-real roots, so they aren't safe to apply. Even whole a is still open there above a = p.
- **Dead end, for the record.** Approximating (1 + x²)^θ by safe factors fails for a structural reason: safe factors
  come in whole units, and a fractional amount can't be built from whole ones in the limit.

**How solid.** The reduction is a proof, given Laguerre's theorem (already cited for the whole-a case). E1 and E2 check
it exactly and against quadrature. The rest is numerical evidence on a grid, not a proof.

**Verdict: worth following at p = 4, as a self-contained problem.** It's now a question about Bessel-type transforms
with one extra smooth factor, and the pattern in figure 27 (lower zeros move further) suggests a proof by tracking
zeros in θ. That needs a sign argument for the θ-derivative at each zero, which I don't have yet. For p = 6 and 8 I see no
route short of a new idea.

**Checks** (`even_p_check.py` → `even_p_check_output.txt`, `even_p_check.json`, **5 of 5 pass**, 57 s):

| Check | What | Result |
|---|---|---|
| E1 | (1 + x²) step is the operator 1 − D², coefficient by coefficient | gap 3e-41 |
| E2 | G at p = 4 equals (1 − D²)^m applied to the reduced family, against quadrature | gap 9e-12 |
| E3 | Bessel series for the reduced family against quadrature: same zeros up to s = 30 | shift 1e-5 |
| E4 | c = 4.2 to 35, θ = 0 to 1: zero count fixed, all zeros move down, closest pair | ≥ 3.16 everywhere |
| E5 | p = 6 factor gives an operator with non-real roots | 4 of 4 non-real |

### N3, even roundness from Pólya's end. Every even p settled, with no counting

> **Dec 9, 2026: known result.** A literature check found this case in print: Pólya 1927 (J. reine angew. Math. 158,
> 6–18) shows ∫₋₁¹ (1 − t^(2q))^(a−1) e^(izt) dt has only real zeros for every whole q and a > 0, which is every even p.
> The proof below is a re-derivation; credit goes to Pólya.

**Next: an idea for p past 8 that could also serve lower values of p.** **Result: at every
even roundness (p = 2, 4, 6, 8, 10, …) the rule is now proved for every a, with no zero counting at all.** That closes
the even part of the gap (p = 4, 6 and 8 above a = p) and covers every even p past 8 at once. The proof rests on two
classical theorems, Pólya's 1923 theorem and Laguerre's theorem on multiplier sequences, and one line of algebra. Non-even
p past 8 is still open on the holding side (a ≤ p).

![Even roundness proof](figures/fig28-lee-yang-even-proof.png)

*Figure 28. A: the scaling factor q. Its zeros (red) all sit on the negative side, and the values that get used (green)
sit at k = 0, 1, 2, … B: phase picture of G at p = 10, a = 25, far above a = p. Zeros are where all the colours meet,
and every one is on the real line. C: the contrast, p = 2.5 and a = 5. Past the crossover, zeros pair off the line. D: the
map now. Every even line is green from bottom to top. E and F: the fused-integral test (below). The fused version keeps
G's real zeros and adds new ones off the line.*

- **The idea.** Start at the top edge of the map, a → ∞, where Pólya already did the work. His 1923 theorem: the wave
  transform of e^(−y^p) has only real zeros exactly when p is an even whole number. Then come down in a in one move.
- **The one line of algebra.** Write both functions as power series in s. The k-th coefficient of
  G_a(s) = ∫₀¹ (1 − x^p)^a cos(sx) dx is the k-th coefficient of Pólya's F_p(s) = ∫₀^∞ e^(−y^p) cos(sy) dy times
  **q(k) = Γ(a + 1)/Γ(2k/p + a + 1 + 1/p)**. That follows from u = x^p, which turns every moment into a Beta integral.
- **Why that keeps the zeros real.** q is 1 over a Gamma function of a straight line in k. That makes it an entire function
  whose zeros are all real and all negative (figure 28 A). Laguerre's theorem says multiplying the k-th coefficient by
  such a function's value at k keeps every zero real. Baricz and Singh (2018, Theorem 1) prove the same fact for exactly
  this family, in the form that the Wright function Σ z^k/(k! Γ(ρk + β)) has only negative real zeros for ρ, β > 0.
  Working in w = s² makes the bookkeeping exact: Pólya's function has real zeros in s, so its series in w has only
  negative zeros, and the scaled series keeps that.
- **What it is, in dial terms.** 1/Γ is an infinite product of straight-line factors. Each factor is one copy of the
  step that carries a + 1 down to a (section N3, step identity), Laguerre's operator. So G at any a is Pólya's function
  passed through infinitely many of those safe steps. The step identity was the same move with one factor.
- **Why it stops at even p.** It needs Pólya's function to have real zeros to start from, and that holds only at even
  whole p. At other p, Pólya's function already has zeros off the line, and no other starting point I tried has the
  right moments: the ratio of moments brings Gammas into the numerator, and those aren't safe.
- **It's an extension of the old p = 4 route.** The earlier section reduced p = 4 to one family and stalled at p = 6
  and 8. This section replaces that route for every even p.

**The fused-integral test** (the question: is fusing the integral with ∘ₖ the idea needed at
higher levels of p?). Short answer: **no, it's only a reparametrisation, but the instinct for products was right.** When
the strips shrink, the ∘ₖ-fused integral becomes (e^(k·G) − 1)/k. On the real line G is real, so that vanishes exactly
where G does: the same real zeros. Off the line it also vanishes wherever k·G = 2πi·n, which adds new zeros off the line
(figure 28 E against F). So it can't show zeros are real, because the fused function has zeros that aren't. The product
that does the work is on the coefficient side: the Weierstrass product of 1/Γ, one safe factor per step.

**What it uses, set against Riemann's kernel Φ**. Riemann's Ξ is the wave transform of
Φ(t) = Σ (2π²n⁴e^(9t) − 3πn²e^(5t)) exp(−πn²e^(4t)), so it's the same kind of question.

| What the proof uses | p-ball weight | Riemann's Φ |
|---|---|---|
| A starting kernel with only real zeros, with known moments | e^(−y^p), p even (Pólya 1923) | none known to fit; Pólya's simplified Φ* has real zeros (1926) |
| Moments = starting moments × q(k), q entire with only negative zeros | yes: q = 1/Γ, exact | unknown: Φ's moments have no closed form |
| Log-concavity, decay rate, counting | not used | — |

**So the method transfers, the specific step doesn't.** Writing Ξ's coefficients as a safe rescaling of a known
real-zero function is an old route to the Riemann hypothesis (Pólya; Csordas, Norfolk and Varga proved the first
necessary inequalities for Ξ's coefficients in 1986). What our case adds is a worked instance where the rescaling is
exactly 1/Γ. A concrete test on Riemann's kernel: take the ratio of Φ's moments to Φ*'s and check it against the
necessary conditions for a safe rescaling (Turán and higher Laguerre inequalities). Since Dec 2, 2026 the Riemann
hypothesis is taken as given without proof here (unproven) ([AXIOMS.md](../../../docs/AXIOMS.md), section 4), so this would be a
check on how close the p-ball family sits to Φ, not a lead on the hypothesis.

**The wobble, in plain words.** Far out, each zero of G sits near a rung of an evenly spaced ladder (spacing π) set by
the wave from the rim. The small push from the kink at the centre nudges each zero off its rung: that nudge is the
wobble. Measured against the rung spacing, it grows like s^(a − p). Below a = p it dies away, so the zeros stay real.
Above a = p (non-even p) it grows until neighbouring zeros run into each other, pair up and leave the line. At even p
there is no kink, so there is no wobble from the centre. On the Riemann side the matching pair is the smooth count
N(T) (the ladder) and S(T) (the wobble), but S(T) is a running count fed by every prime, not one power law.

**How solid.** The proof is complete given Pólya 1923 and Laguerre's theorem (both classical, cited, not in Lean). H1
checks the coefficient identity to 80 digits. H3 counts every zero in a box at p = 10 and 12, on both sides of a = p, and
all are real. H4 shows the same count finding zeros off the line where the rule says it should. I haven't found this
proof stated anywhere, but it's short enough that it may be known.

**Verdict: worth following.** It turns the even half of the rule into a theorem for every even p, and it gives a clean
template: find a real-zero kernel at the edge of the map, then show the rest is a safe coefficient rescaling of it. For
non-even p past 8, the next step is a starting kernel other than Pólya's. The top strip (section N3, top strip) is the
only place one is needed, because the step identity carries everything below it.

**Checks** (`even_p_proof_check.py` → `even_p_proof_check_output.txt`, `even_p_proof_check.json`, **4 of 4 pass**, 852 s):

| Check | What | Result |
|---|---|---|
| H1 | coefficient identity, series against direct quadrature, 7 cases incl. non-even p | gap ≤ 1e-79 |
| H2 | the Wright function behind q has only negative real zeros, p = 4, 8, 12 | 17 of 17, 21 of 21, 10 of 10 zeros in the disc are negative real |
| H3 | p = 10 (a = 3, 10, 25) and p = 12 (a = 6, 30): zeros in the box &#124;Re s&#124; < 36, &#124;Im s&#124; < 6 | all real (16 to 20 each) |
| H4 | contrast: p = 2.5, a = 5 and p = 1.5, a = 2.5 | 12 and 20 zeros off the line |

### N3, pendulum. The pendulum picture against the Lee–Yang work

The pendulum picture, worked out first and then translated to Lee–Yang (Nov 27). It comes
from the elliptic-modulus page, which worked out the pendulum (`../../1__dials/1_3_2__elliptic-modulus/` section 7). That page proposed three ideas
to test. Checks: `pendulum_leeyang_check.py` → `pendulum_leeyang_check_output.txt`, `pendulum_leeyang_check.json`, **13 of
13 pass** (mpmath 30 digits, 90 for the p-ball zeros; the dial gas data are the torus counts and Fisher zeros already in
`../../5__fields/5_2_3__lee-yang/`). Pictures: `figures_pendulum_leeyang.py` → figure 29.

![Pendulum against Lee–Yang](figures/fig29-pendulum-lee-yang.png)

**Figure 29.** (A) The pendulum's energy dial m along the dial gas temperature k: over the top (m > 1) when disordered,
swinging (m < 1) when ordered, the separatrix exactly at k_c = 3 + 2√2. (B) The dial gas on the torus against Onsager's
answer, written with the pendulum's quarter period. (C) The dial gas's complex-temperature zeros close in on the curve
|m| = 1. (D) The pendulum reading in complex time: it has size 1 on the halfway lines, and the zeros of a two-term sum
sit on them. (E) The 1D Ising ring's Lee–Yang zeros are equal-time snapshots of a swing; the zeros crowd at the arc's end
the way a swing lingers at its turning point. (F) The two couplings of an uneven Ising lattice run along the pendulum's
imaginary time and are equal halfway.

**The short answer.** All three ideas are right in a precise sense, and all three are known physics in pendulum language.
None of them touches the open part of our p-ball rule (non-even p past 8), because a single spin in a p-ball has no
phases, no arc and no crowding.

**Idea 1: the dial gas transition is the separatrix. True, exactly.**
- The dial gas is the Ising lattice gas with k = e^(4K). Onsager's modulus is k_O = 1/sinh²2K = 4k/(k − 1)², and with
  the pendulum's dial set to **m = k_O²**, the transition k_c = 3 + 2√2 is exactly m = 1, the separatrix (L1). The other
  root, 3 − 2√2, is the antiferromagnet at the same strength.
- Onsager's elliptic integral is (1 + k_O) times the pendulum's quarter period at m = k_O² (Landen's identity, L2a, to
  10⁻²⁷), and the dial gas on the 6 × 6 torus matches it to 10⁻³ away from k_c (L2b, Fig 29B).
- On the ordered side Yang's magnetisation obeys **M⁸ = 1 − m** (L3a). Kramers–Wannier duality sends m to 1/m, so it swaps
  swinging and going over the top, and Onsager's integral is the same on both sides (L3b).
- New to the picture: an uneven lattice's two couplings are **sinh 2K₁ = −i sn(iu, k_O)** and the same at K′ − u, so they
  run along the pendulum's *imaginary* time, with product 1/k_O and equal at halfway, u = K′/2 (L4, Fig 29F). At the
  critical point they become tan u and cot u, the pendulum's tiny-swing law.
- The complex-temperature (Fisher) zeros of the dial gas close in on |k_O| = 1 as the torus grows, median distance 0.133,
  0.100, 0.086 for L = 4, 5, 6 against 0.31 for random points (L5, Fig 29C). That curve is the separatrix |m| = 1 in
  complex energy.

All of this is Onsager (1944), Kramers–Wannier (1941), Yang (1952), Fisher (1965) and Baxter's elliptic parametrisation.
The pendulum gives it one picture: ordered = swinging, disordered = over the top, critical = the separatrix.

**Idea 2: Lee–Yang zeros on |z| = 1 match the halfway lines. True as a shape, not as a map.**
- The pendulum reading G(u) = sn dn / cn has size exactly 1 on the halfway lines: Re u = ±K/2 (halfway to the wall in
  real time) and, new here, Im u = K′/2 (halfway in imaginary time). All 4N zeros of G^(2N) + 1 sit on them (L6a, Fig 29D).
- The 1D Ising ring has the same form. Z = det^(N/2)·(g^N + g^(−N)) with g = λ₊/√det, and |g| = 1 is exactly the Lee–Yang
  arc (L6b).
- Both are one general fact: zeros of a sum of two terms whose product is fixed lie where the terms have equal size
  (Beraha–Kahane–Weiss 1975). The pendulum is one example, not the reason. No exact map from magnetic field to pendulum
  time is known for the 2D lattice, where the field problem is unsolved.
- For our p-ball rule this is already the mechanism: zeros stay real while the two rim waves dominate, and leave when the
  kink term grows to their size (the wobble). So idea 2 restates what we have rather than adding a tool.

**Idea 3: crowding at the arc's end is the turning-point linger. True in 1D, with one correction; not in 2D.**
- On the 1D ring the Lee–Yang zeros are **cos(θ/2) = c·cos(π(2j + 1)/(2N))** with **c = √(1 − 1/k)** (L6b, to 10⁻¹¹). That
  is a swing of size c photographed at N equal times, so the zeros crowd at the arc's end with density exponent −1/2,
  exactly a turning-point linger (L7a, Fig 29E).
- The correction: **colder means a bigger swing; a bigger system only takes more snapshots** (L7b). The swing is full,
  c = 1 and the gap closed, only at zero temperature. The motion is a plain harmonic swing (cosine), not the full
  pendulum (sn).
- Below k = 1 (antiferro) the swing size squared goes negative, the pendulum's imaginary-time band, and the zeros leave
  the circle for the negative real axis (L7c).
- In 2D the edge exponent is −1/6 (Fisher 1978, Cardy 1985), not −1/2, so a simple turning point doesn't describe it.
- A single spin in a p-ball has no arc: its zeros are evenly spaced, gaps closing on π (L7d at p = 4, a = 3).

**Verdict.**
- **Idea 1 opens a lead for the pictures, not for new mathematics.** It is exact, and the imaginary-time couplings with
  "isotropic = halfway" tie it to the elliptic thread's mirror. It is a good way to explain the dial gas, but it is all known.
- **Idea 2 doesn't open a lead.** It is the general equal-size rule, and our wobble analysis already uses it.
- **Idea 3 doesn't open a lead past 1D.** It is exactly right there, with the swing set by temperature, but it fails in 2D.
- **None reaches the open p-ball question.** That needs a real-zero starting point on the top strip at non-even p past 8,
  as before.

**Checks** (`pendulum_leeyang_check.py`, **13 of 13 pass**, about 95 s):

| Check | What | Result |
|---|---|---|
| L1 | k_c = 3 + 2√2 ⇔ sinh 2K = 1 ⇔ m = 1; 3 − 2√2 is −K_c | exact to 10⁻³⁰ |
| L2a | Onsager integral = (1 + k_O) × pendulum quarter period (Landen), k = 1.5 to 50 | gap 3e-27 |
| L2b | dial gas torus L = 4, 5, 6 against Onsager ⟨σσ⟩ at k = 2, 3, 10, 20 | within 1e-3 at L = 6 away from k_c; closing in at k = 3 |
| L3a, b | M⁸ = 1 − m; Kramers–Wannier m ↔ 1/m; one Onsager integral for both sides | 3e-30, 1e-31 |
| L4 | couplings −i sn(iu), product 1/k_O, equal at K′/2, tan at k_c | 4e-31 |
| L5 | Fisher zeros against \|k_O\| = 1 | median 0.133, 0.100, 0.086 for L = 4, 5, 6; random 0.31 |
| L6a | \|G\| = 1 on the halfway lines; all 12 zeros of G⁶ + 1 on them, m = 0.2, 0.7, 0.95 | 12 of 12 each |
| L6b | 1D ring zeros on \|w\| = 1 at the harmonic positions, N = 8, 16, 32, k = 2, 5, 20 | 2e-12 |
| L7a | edge crowding exponent | count grows like d^0.489 (density −1/2) |
| L7b | swing size set by k, not N | c = 0.707 (k = 2), 0.975 (k = 20) |
| L7c | antiferro k = 1/2: zeros on the negative real axis | \|Im w\| = 0, \|w\| from 0.17 to 5.8 |
| L7d | p-ball single spin p = 4, a = 3: zero gaps | 17 zeros in (0, 60), gaps 3.164, 3.162, 3.160 |

### N3, a starting point at every p. One function whose zeros stay off the real line

Next (Nov 27): go after non-even p past 8, by looking for a real-zero starting point on
the top strip. Checks: `hb_check.py` → `hb_check_output.txt`, `hb_check.json`, **6 of 6 pass** (numpy, 5,000-point
Gauss–Legendre; series at 40 digits for B1). Pictures: `figures_hb.py` → figure 30.

**Short answer: a candidate starting point that works the same way at every p, even or not, and it holds in every check
from p = 1.2 to 20.5. It isn't proved yet.** If it is proved, the rule's holding side follows at every p at once, with no
zero counting. Its safety margin grows with p, so p past 8 is where it is strongest.

![Starting point at every p](figures/fig30-lee-yang-hermite-biehler.png)

**Figure 30.** (A) The weight read from the rim. (B) At p = a = 10, every zero of F sits about 20 above the real line, and
there are none below it. (C) Zero heights move with a: they climb below a = p, level off at a = p, and sink above it (thin
black lines are the formula). (D) The cushion: how far F's nearest zero is from the real line, across the top strip. It
grows with p. (E) Above a = p the zeros cross the line, at even p too, where G stays real, so the test is sufficient
but not necessary. (F) What a proof would settle.

- **The function.** Read the weight from the rim. X = U^(1/p), with U drawn from Beta(1, a), has density
  a p x^(p−1)(1 − xᵖ)^(a−1) (statisticians call this the Kumaraswamy distribution). Its characteristic function
  F(w) = E[e^(iwX)] satisfies **s · G_a(s) = Im F(s)** on the real line (B1, gap 1e-13). That is one integration by parts.
- **Why it would be enough.** F is bounded above the real line and grows like e^(|Im w|) below it. If it has **no zeros on
  or below the real line**, the Hermite–Biehler theorem (in Levin's form for functions of exponential type) says Re F
  and Im F have only real zeros, and that the two sets alternate. So every zero of G_a is real. B2 shows the alternation
  at p = a = 9.5: 60 zeros of Re F and 59 of Im F on (0, 200), all alternating.
- **What the checks say.** Across the top strip (a = p and a = p − 0.75; a = p/2 below p = 2), F has no zeros in the box
  |Re w| < 250, −15 < Im w < 0, at p = 1.2, 1.5, 2.5, 3, 5, 7, 9.5, 10.5, 12.5, 15.3 and 20.5 (B3, argument principle, 22 of
  22 cases zero). Above a = p it fails, as it should: p = 2.5, a = 5 has zeros below the line (B5).
- **Where F's zeros sit.** Two ends compete. The rim gives p^a Γ(a + 1) e^(iw)(iw)^(−a), and the centre gives
  a Γ(p + 1)(−iw)^(−p). They balance at height **h = ln(p^a Γ(a + 1) / (a Γ(p + 1))) + (p − a) ln|w|**.
  - At a = p this is **(p − 1) ln p**, which is positive for every p > 1 (B4: the far zeros match it at p = 2.5 to 15.3).
  - Below a = p the zeros climb away from the line.
  - Above a = p they sink like −(a − p) ln|w| (B5 fits a slope of −0.601 against −0.6) and cross the line far out. So the
    test fails exactly where the rule breaks, at every p.
- **The cushion grows with p.** F's nearest zero is about 1.4 above the line at p = 2.5, 6.4 at p = 5, 19 at p = 10 and 36
  at p = 15.3 (Fig 30D). Below p = 2 it is thin (0.03 at p = 1.2), but that range is already proved. The real-line method has the opposite trouble: its far zone starts near 3p² and its near zone
  gets costlier with p.
- **Even p.** Above a = p the zeros of F cross the line at even p too (at p = 4, a = 6, near |w| = 143, as the formula
  predicts), though G stays real there (B6). So this is a sufficient test, not a characterisation. That is fine: the
  Pólya route already covers even p.
- **What's still missing.** A proof that F has no zeros on or below the real line when a ≤ p.
  1. Far out, the rim term beats the centre term below the line by at least a factor p^(p−1) at a = p, so this part
     should yield to explicit bounds like the existing far bounds.
  2. Near the centre, the argument principle needs F only on the real line (plus a far arc), where |F| stays well away
     from zero. That gives a per-p certificate whose margin grows with p.
  3. For a proof at every p at once there is a structural fact to build on. Y = 1 − X has density c·y^(a−1)·k(y) with k
     falling from 1 to 0, so F below the line is an average of incomplete gamma functions. The plain bound from this
     works only for a ≤ 1 (Pólya's case), so the near zone needs a sharper idea.
- **In print.** F is a Fox–Wright function, ₁Ψ₁. The nearest work I found is Popov and Sedletskii on zeros of
  Mittag-Leffler-type functions in half-planes. I found nothing on zeros of the Kumaraswamy characteristic function, or
  this use of Hermite–Biehler for p-balls.
- **Verdict: worth following.** It turns the holding side at every p into one statement: F has no zeros in a half-plane.
  The margin grows with p, the reverse of the current method's trouble, and the test fails exactly at a = p. Next step:
  the far bound below the line, then a real-line certificate at p = 9 to 12 to see how cheap it is.

**Checks** (`hb_check.py`, **6 of 6 pass**):

| Check | What | Result |
|---|---|---|
| B1 | s G_a(s) = Im F(s), against 40-digit quadrature at 3 points | gap 9e-14 |
| B2 | Hermite–Biehler consequence at p = a = 9.5: zeros of Re F and Im F alternate on (0, 200) | 60 and 59, alternating |
| B3 | no zeros of F in the box below the line, 22 strip cases, p = 1.2 to 20.5 | 22 of 22 have none |
| B4 | at a = p the far zeros settle at (p − 1) ln p | p = 2.5 to 15.3 |
| B5 | above a = p: slope −(a − p), and zeros below the line at p = 2.5, a = 5 | slope −0.601 |
| B6 | even p = 4, a = 6: zeros of F below the line, crossing near \|w\| = 143, while G stays real | as predicted |

### N3, the base case in Lean. Pólya's theorem cited, the rest proved

Next (Dec 8, 2026): turn the four inputs the Lean core
takes on trust into theorems where that can be done. **Short answer: the base case a ≤ 1 is no longer an input of its
own. [`LeeYangPolya.lean`](../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangPolya.lean) proves it from one bare
classical theorem, Pólya's of 1918, which stays cited. The file builds against Mathlib with no `sorry` and uses only
Lean's three standard axioms.** The climb, the break and the interval certificates are still inputs.

- **What Lean now proves.** Integration by parts, s·G_a(s) = ∫₀¹ g(x) sin(sx) dx with g = a p x^(p−1) (1 − x^p)^(a−1)
  (`mul_fieldFn_eq`, using the fundamental theorem of calculus on [0, 1] and the weight vanishing at the rim). The
  weight's slope g is positive and integrable on (0, 1), and it is nondecreasing when 1 ≤ p and 0 < a ≤ 1 (`gd_mono`:
  x^(p−1) rises, and (1 − x^p)^(a−1) rises because its power is ≤ 0). The case a = 0 outright: s·G_0(s) = sin s
  (`mul_fieldFn_zero`). Together: if Pólya's theorem holds, G_a has only real zeros for 0 ≤ a ≤ 1 (`holds_of_polyaSine`).
- **What stays cited.** `PolyaSine`: a positive, nondecreasing, integrable weight on (0, 1) has a sine transform with
  only real zeros (Pólya 1918). Proving it needs Hurwitz's theorem or Hadamard factorisation, which Mathlib does not have.
- **The toolkit, one input smaller.** `Toolkit.ofPolyaSine` in
  [`LeeYangCore.lean`](../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangCore.lean) builds the toolkit from
  `PolyaSine`, the climb and the break, so the `polya` field is now a theorem given Pólya 1918.
- **The climb as one more composition.** Is the step a → a + 1 the operation at work? Both readings were tried. [`LeeYangCompose.lean`](../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangCompose.lean) proves
  (1 − x^p)^(a+1) = 1 + ((1 − x^p)^a − 1) ∘₁ (−x^p) for every real a ≥ 0 (`wt_succ_eq_circK`), and, for whole n, that the
  weight is 1 plus the n-fold circle power of −x^p (`wt_nat_eq_mpow`, from the core library's `slope_of_circ_power_equal_power_of_slope`). **Verdict:
  the operation names the climb exactly but does none of its work.** The identity is the operation's lift read on the
  weight. That the zeros stay real after the step is Krein's theorem plus the alternation certificates, and the
  operation adds nothing there. The wall test below says what each composition does change: one more order of
  vanishing at the rim.

**How solid.** Machine-checked: the Pólya file and the composition file were built locally against Mathlib (Lean
4.37.0-rc1) and print only `propext`, `Classical.choice` and `Quot.sound`. The first build had 3 errors (a sign rewrite
and an ambiguous lemma name); one fix round made it clean. The `Toolkit.ofPolyaSine` line sits in the core file, which
imports all of Mathlib, so it is checked by the repo's Mathlib build in CI, not locally.

**Assumptions.** Pólya's 1918 theorem as stated in `PolyaSine` (cited, not proved). Nothing numerical.

**Known vs new.** Pólya's theorem is known (Math. Z. 2, 1918). Applying a form of it to this weight is in
print too: Proposition 7.1 of Cho and Park ([arXiv 2110.01885](https://arxiv.org/abs/2110.01885)) places its positive zeros for
0 < a ≤ 1 ≤ p, apart from p = a = 1: one strictly between kπ and (k + 1)π for each k ≥ 1. The Lean step is ours.
Two pieces of the wider rule turn out to be in print already: **every even p is Pólya's 1927 theorem** (J. reine angew.
Math. 158, 6–18: ∫₋₁¹ (1 − t^(2q))^(a−1) e^(izt) dt has only real zeros for whole q), so the section "even roundness
from Pólya's end" above is a re-derivation of a known result; and **p = 1 is very likely known** through the
Mittag-Leffler function E_(1/2)(z; a + 2) (Popov and Sedletskii; unconfirmed, the papers were paywalled). What may be new
is the rule at non-even p other than 1.

### N3, the Hermite–Biehler route in Lean. The holding half as one inequality

Next, on the climb (Dec 9, 2026). Rather than formalise Krein's theorem for the climb, there is a shorter route.
**Short answer: in Lean, the holding half at any (p, a) now follows from one inequality, with no base case, climb or
alternation certificates needed. The inequality itself is not proved.** Let F(z) = ∫₀¹ g(x) e^(izx) dx be the Fourier
transform of the weight's slope g (the same g as in the base case). The integration by parts above gives
z·G(z) = (F(z) − F(−z))/(2i). If |F(z)| < |F(−z)| whenever Im z > 0 (F is Hermite–Biehler), then a zero of G off the
line would need F(z) = F(−z), which the strict inequality forbids in either half-plane.

- **Proved in Lean** ([`LeeYangHB.lean`](../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangHB.lean), standard
  axioms only, built locally against Mathlib): `slopeFT_sub_neg` (the identity above), `holds_of_hermiteBiehler`, and
  `holds_band_of_hermiteBiehler` (the whole band 0 ≤ a ≤ p from the inequality for 0 < a ≤ p).
- **Checked numerically** (`hb_ineq_check.py`, **2 of 2 pass**). The inequality holds at every a ≤ p tested (p = 1.5,
  3, 4) and fails above p, including at even p = 4, a = 8, where G still has only real zeros (Pólya 1927). So the
  inequality marks the cutoff a ≤ p at every p, and even p only escapes it through a different mechanism. At p = 3,
  a = 3.5 the failure lies past the search window, as in the wall test.
- **What it means.** Proving |F(z)| < |F(−z)| in the upper half-plane for a ≤ p would prove the holding half at every
  p at once, including the open range past 8. For a ≤ 1, where g rises, it is the continuous Eneström–Kakeya setting
  that Pólya used. The open question is now one inequality about one function.

**Assumptions.** None in the Lean deduction. The numerical check uses 600-point Gauss–Jacobi quadrature on a grid of
the upper half-plane (|Re z| ≤ 80, 0 < Im z ≤ 4).

**Known vs new.** The Hermite–Biehler theorem and the idea that real zeros of Im F follow from it are classical
(Levin, Lectures on Entire Functions, Lecture 27). Using it for this weight, and the observation that the inequality
switches off exactly at a = p, are ours (novelty unsure).

### N3, where the cutoff comes from. The zeros of the slope transform

Next, toward the inequality (Dec 9, 2026). By the classical theory, the Hermite–Biehler inequality above holds exactly
when F(z) = ∫₀¹ g(x) e^(izx) dx has no zeros below the real line. So the open question is where F's zeros sit.
**Short answer: one line of endpoint asymptotics puts F's large zeros on the curve
Im z = (p − a)·log|z| − log C, with C = a·Γ(p+1)/(p^a·Γ(a+1)). The curve rises when a < p and falls when a > p,
and at a = p it levels off at the height (p − 1)·log p, just above the real line. That is the cutoff a ≤ p, with the
boundary case on the right side, from a single formula.**

![The zeros of F against the predicted curve](figures/fig32-lee-yang-zero-curve.png)

Where the formula comes from. Near x = 0 the slope g behaves like a·p·x^(p−1), and near x = 1 like a·p^a·(1 − x)^(a−1).
Each end contributes one term at large |z|:
F(z) ≈ a·Γ(p+1)·(−iz)^(−p) + p^a·Γ(a+1)·e^(iz)·(iz)^(−a). A zero needs the two terms to cancel, so
e^(−Im z) = C·|z|^(a−p), which is the curve. The centre's kink (order p) and the rim (order a) race, just as in the wall
test, but now the race is drawn as a curve in the plane. When the rim wins at large |z| (a > p), the zeros dip below the
real line and the inequality fails.

- **Checked numerically** (`zero_curve_check.py`, **3 of 3 pass**): zeros found by Newton's method at eight (p, a)
  pairs, 37 each, lie on the curve to within 0.04 past |z| = 60. Every zero found sits above the real line when
  a ≤ p and some sit below when a > p, even p = 4 included.
- **What is left.** The formula settles F's large zeros only. Proving that F has no small zeros below the real line
  when a ≤ p would prove the inequality, and so the holding half at every p. The grid check above found none.
- **A miss kept.** At a ≤ 1, where g rises, the inequality should follow from Pólya's own argument (no zeros below the
  line by the continuous Eneström–Kakeya bound, then the maximum principle). In Lean that needs the maximum principle
  on a half-plane plus care at x = 1, where g blows up for a < 1, all to re-derive Pólya 1918. I set it aside as not
  worth the length. The new range is 1 < a ≤ p, where g rises then falls and that argument no longer applies.

**Assumptions.** The asymptotic formula is the standard endpoint expansion (Erdélyi), used here without a written
error bound. The zeros come from 1200-point Gauss–Jacobi quadrature and Newton's method started on the curve, so only
zeros near the curve with |z| > 20 are searched; small zeros were covered by the grid check above.

**Known vs new.** That Fourier transforms with singular endpoints have zeros along logarithmic curves goes back to
Pólya (1918) and Titchmarsh (1926), and the link between zeros below the line and Hermite–Biehler is classical (Levin,
Lecture 27). The curve for this weight, and its reading of the cutoff a ≤ p with the boundary height (p − 1)·log p,
are ours (novelty unsure).

### N3, toward a strong Lean proof. What stands in the way

From Dec 9, 2026 the aim is the cutoff proved in Lean, with
only classical results cited. **Short answer: the holding range 1 < a ≤ p has no proof yet, on paper or in Lean, so a
paper proof comes first. One reduction makes it look tractable.**

- **The Beta model.** The slope is g = a·p·x^(p−1)·(1 − x^p)^(a−1). Drop the smooth factor ((1 − x^p)/(1 − x))^(a−1),
  which is positive and equals 1 to p across the interval, and what is left, x^(p−1)·(1 − x)^(a−1), has Kummer's
  function M(p, p + a, iz) as its transform. For M(A, C, w) the question becomes "no zeros with Re w > 0", and
  numerically that holds exactly when C ≤ 2A, which is a ≤ p (`beta_model_check.py`, K1). At C = 2A the zeros sit on
  the line (Bessel functions). So in the model the cutoff says: **the slope may vanish at the rim no faster than at
  the centre.** I have not found this half-plane statement for Kummer's function in print yet. It reads like a
  classical fact, so its source still needs finding before it counts as known.
- **A miss kept.** A natural way to go from the model to the real weight would be "a good weight times an increasing
  factor stays good", since the dropped factor rises. That is false in general. A good symmetric weight cut to
  [c, 1], which is the same as multiplying by an increasing step, puts zeros on the bad side for every c > 0 tried
  (`beta_model_check.py`, S1). So the step from the model to g has to use the factor's actual shape, not only that it rises.
- **In Lean.** Mathlib has the maximum principle and Phragmén–Lindelöf on half-planes, but not Hadamard
  factorisation, Kummer's function or Bessel functions with their zeros. A proof that works by integration by parts
  and explicit bounds, as Pólya's 1918 argument does, would suit Lean far better than one through special functions.
  The large-zero formula above can be given explicit error bounds the same way.

**Assumptions.** Numerical only: argument-principle counts on the box 0.01 < Re w < 40, |Im w| < 120 or 150, with
mpmath for M and Gauss–Jacobi quadrature for the cut weights.

**Known vs new.** Kummer's function and its integral form are classical (DLMF 13.4.1). The half-plane statement
for C ≤ 2A is unconfirmed: it may be classical, and the source is still being looked for. The reading of the cutoff
as rim order against centre order is ours. The cut-weight counterexamples are routine but kept as a bound.

### N3, the Kummer model proved on paper. A one-line energy argument

Route chosen Dec 9, 2026: the simpler Kummer model. **Short answer:
in the Kummer model the cutoff is now proved on paper, for every real a ≤ p (not only whole-number p − a), by one
integration by parts. The model's weight is the incomplete Beta tail W(x) = ∫ₓ¹ t^(p−1)(1 − t)^(a−1) dt, so its cosine
transform ∫₀¹ W(x) cos(sx) dx has only real zeros for every a ≤ p. At p = 1 this is the original problem.**

The argument (Hille's method, 1922). Put the model's transform in Whittaker form:
Φ(w) = ∫₀¹ t^(A−1)(1 − t)^(C−A−1) e^(wt) dt is a multiple of M(A, C, w), and V(w) = e^(−w/2) w^(μ+1/2) M(A, C, w) solves
V″ + Q V = 0 with Q(w) = −1/4 + κ/w + (1/4 − μ²)/w², where μ = (C − 1)/2 and **κ = C/2 − A**. For our model A = p and
C = p + a, so **κ = (a − p)/2: the cutoff a ≤ p is exactly κ ≤ 0**, and κ = 0 is the symmetric Bessel case.

Suppose V(w₀) = 0 with w₀ = R·e^(iθ) and |θ| < π/2. Along the ray, V(r) = V(r e^(iθ)) has V_rr = −e^(2iθ) Q V. Multiply by
the conjugate of V, integrate from 0 to R and integrate by parts (both end terms vanish, since V(w₀) = 0 and
V ~ r^(μ+1/2) at 0 with μ > 0):

∫₀ᴿ |V_r|² dr = −(e^(2iθ)/4)·I₀ + κ e^(iθ)·I₁ + (1/4 − μ²)·I₂,  where I_k = ∫₀ᴿ r^(−k) |V|² dr > 0.

The left side is real, so the imaginary part of the right side is zero: (sin 2θ / 4)·I₀ = κ sin θ·I₁. For 0 < θ < π/2 the left
is positive and the right is ≤ 0 when κ ≤ 0; for −π/2 < θ < 0 the signs swap. On θ = 0, Φ is a positive integral. So
**Φ has no zeros with Re w > 0 when κ ≤ 0, and none on the imaginary axis either when κ < 0.** Since F_model(z) = Φ(iz),
the Hermite–Biehler inequality holds, and the model's cosine transform has only real zeros.

- **Picture.** The ray identity balances a "rotation" term (sin 2θ, from the −1/4) against an "asymmetry" term
  (κ sin θ, from the rim and centre orders). When the slope vanishes at the rim no faster than at the centre, the two
  always pull the same way off the real axis and can't cancel, so no zero can sit there.
- **Agrees with the numbers:** `beta_model_check.py` K1 (no zeros in Re w > 0 exactly when C ≤ 2A).
- **What is left.** The real weight's slope carries the extra factor ((1 − x^p)/(1 − x))^(a−1), which rises from 1 to p.
  For whole-number p the real transform satisfies an ODE of order p + 1, not 2, so Hille's identity does not carry
  over directly. That bridge is the open step.
- **Lean.** Unlike a special-function proof, this argument fits Mathlib: a real integral along one ray,
  differentiation under the integral sign, and one integration by parts.

**Assumptions.** C > 1 (so μ > 0), which holds since p ≥ 1 and a > 0. The ODE and Whittaker form are DLMF 13.14.1–2.

**Known vs new.** Hille's method for complex zeros of second-order equations is classical (Hille 1922, "Oscillation
theorems in the complex domain"), and so are Kummer's and Whittaker's functions. Whether this half-plane statement for
κ ≤ 0 is already in print is unconfirmed, and it may well be. Using it to give a Lee–Yang-type cutoff a ≤ p for the
incomplete Beta weight is ours (novelty unsure).

### N3, the Kummer model in Lean. One helix-lift argument for the whole range a ≤ p

Method (Dec 9, 2026): a winding-style proof is the default here, because winding is what the operation does; something
more general than winding is welcome where it exists. **Short answer: the model's
half of the cutoff is now proved in Lean, by one argument that covers every a ≤ p, the edge a = p included.**
`MathlibMap.LeeYangWinding.mom_ne_zero` (Mathlib, standard axioms only) says the model transform
M₀(w) = ∫₀¹ t^(p−1)(1 − t)^(a−1) e^(wt) dt has no zeros with Re w > 0 when a ≤ p, and none on the imaginary axis either
when a < p.

The argument is a helix lift. Walk out along the ray r ↦ r·w₀ and follow the arrow u(r) = M₀(r·w₀). Lifted to the
helix (log u), it does two things: it stretches (|u|²) and it turns (its turning speed is Im(ū u′)/|u|²). Put

E(r) = r^C e^(−r x₀) (Im(ū u′) − (y₀/2)|u|²),  with C = p + a and w₀ = x₀ + i y₀.

E(0) = 0, and E(1) = 0 if w₀ is a zero. Kummer's three-term relation, w M₂ + (C − w) M₁ − p M₀ = 0, which Lean proves by
one integration by parts, makes the slope of E come out as

E′(r) = y₀ · e^(−r x₀) |u|² ( (x₀/2) r^C + ((p − a)/2) r^(C−1) ),

and the bracket is positive for r > 0 when x₀ > 0 and a ≤ p, or x₀ ≥ 0 and a < p. So E rises (or falls) the whole way
unless y₀ = 0, and can't return to zero: a zero must be real, and on the real axis M₀ is a positive integral. **The
cutoff is the sign of the stretch term: p − a is how much faster the weight dies at the centre than at the rim.** No
case split at a = p is needed: there the stretch term drops out and the turning term x₀/2 alone keeps the sign.

- **Lean pieces** (`MathlibMap/LeeYangWinding.lean`): `hasDerivAt_mom` (differentiate under the integral),
  `kummer_rel` (the three-term relation), `energy_alg` (the slope of E from the relation), `mom_real_pos`, and
  `mom_ne_zero`. No differential equation is solved and no special-function fact is imported.
- **Compared with Hille's proof** (section above): the same balance, but read straight off the three-term relation,
  so Lean needs only calculus on one ray.

**Assumptions.** p ≥ 1, a > 0. The Lean theorem is the zero-free half-plane for the model. Two steps are not in this
file: (1) from "no zeros with Re w > 0" to "the cosine transform has only real zeros", the classical Hermite–Biehler /
Phragmén–Lindelöf step, cited, not proved here; (2) the bridge from the model to the real Lee–Yang weight, which is
open (section "toward a strong Lean proof").

**Known vs new.** The half-plane statement agrees with Hille's method (classical, 1922); whether it is in print as
stated is unconfirmed. The energy E taken directly from the three-term relation, and its Lean proof, are ours as far as
we know (novelty unsure). Label: **derived** for the model statement in Lean; the full Lee–Yang cutoff stays
**partly derived** until the bridge is done.

### N3, the bridge to the real weight. One boundary statement left

Next (Dec 9, 2026): the main step and the bridge. **Short answer: the bridge from the Kummer model to
the real weight now comes down to one statement on the imaginary axis, and that statement holds in every test
(`bridge_check.py`, 11 of 11 pass). It is proved for whole-number p ≤ 6 and whole-number a ≤ p (below), and open for the
rest, which a proved step down in a narrows to the top strip p − 1 < a ≤ p.** The statement: for the real slope weight c(t) = t^(p−1)(1 − t^p)^(a−1) with 0 < a < p,
the centred transform V(iy) = ∫₀¹ c(t) e^(iy(t − 1/2)) dt winds one way as y runs along the axis.

How the problem shrank to the boundary. This is the argument-principle half of the helix lift: count the zeros in the
right half-plane by watching the arrow on its edge.

1. **Start where it's proved.** At a = 1 the real weight is the model weight t^(p−1), so for p > 1 there are no zeros
   with Re w ≥ 0 (the Lean theorem of the section above, its second case).
2. **Slide a.** As a moves through (0, p), the zeros move continuously. The count in the right half-plane can only
   change if a zero crosses the imaginary axis or comes in from far away.
3. **Nothing comes in from far away.** For large |w| with Re w ≥ 0, the rim term of V, of size |w|^(−a), outweighs the
   centre term, of size |w|^(−p), since a < p (the zero curve of the section above, read in w). So no zeros are out
   there.
4. **Nothing crosses the axis**, if the arrow winds one way along it. The winding speed is W(y)/|V|², with
   W(y) = Im(conj(V) dV/dy); a zero on the axis would need W = 0 there.
5. **The edge a = p** follows as a limit (Hurwitz's theorem: a limit of functions with only real zeros has only real
   zeros).

So everything rests on step 4: **W(y) > 0 for every real y when 0 < a < p.**

- **What the numbers show** (`bridge_check.py`). B1: the least winding speed on 0 < y ≤ 400 is positive for every
  tested p from 1.5 to 5 and a up to p (36 cases), and stays positive at a = p for p > 1. B2: past the cutoff the
  winding reverses, at y = 0 for p = 2 and at y ≈ 80 for p = 3, a = 4.
- **A sharper pattern, seen not proved.** In every case the winding is slowest at y = 0, where its speed is the
  weight's mean minus 1/2 (the weight leans toward the rim), and it rises toward 1/2 far out. It doesn't rise
  steadily (it dips a little in places), but it never drops below where it started. If that holds in general,
  step 4 comes down to "the weight's mean is past the middle", which is a one-line check.

**Misses, kept.**

- *The model's energy doesn't carry over* (B3). For the real weight, Kummer's three-term relation becomes a relation of
  p + 2 terms. The same energy picks up an extra term, and near the imaginary axis at a = p = 2 its slope goes
  negative (least value −0.16). The energy is the right tool for the model only.
- *Pólya's convexity test doesn't apply* (B4). W is the cosine transform of
  m(d) = ∫ (s + t − 1) c(s) c(t) taken over t − s = d. That m is positive and decreasing, but it is rounded, not convex,
  near d = 0, so the classical convexity test for a positive cosine transform can't be used.
- *A one-way turn along every ray, not only the axis, also holds in the numbers* (a quick test up to |w| = 150, not
  one of the saved checks). That would prove step 4 too, but it is stronger, not easier.

**Trying to prove the winding (Dec 9, later).** The attempt so far,
with what broke:

- *The model's energy, read on the axis.* Kummer's relation becomes, for the real weight, the exact identity
  Y·W′ + C·W = ((p − a)/2)·|V|² + Re(conj(V)·D), with C = p + a and D the transform of the weight's departure from the
  model (B5, exact to 10⁻¹¹). For the model D = 0, so Y^C·W only rises, and the winding is proved. For the real weight
  the right side dips below zero at p = 2, a = 1.8 near y = 9, where |V| is small, while W itself stays positive. So
  the energy doesn't prove it there, though the winding never stalls.
- *No freedom left in the energy.* Changing which linear model the weight is compared to only adds multiples of W
  (harmless) and leaves (p − a)/2 + Re(D/V) unchanged. The real condition is narrower and exact: **the winding can only
  stall at a point where W = 0 and the right side is not positive.** At a stall the arrow's speed and its position line
  up (V′ is a real multiple of V). Ruling that out is the step still missing.
- *What the bridge is worth, plainly.* Zero-free on the axis for every a < p is equivalent to the Hermite–Biehler
  inequality (step 2 runs both ways), and that inequality implies the holding half but is stronger than it: at even p
  past the cutoff (p = 2, a = 3 in B2) the winding reverses while the zeros of G stay real. So the bridge doesn't make
  the problem smaller. It moves it from the half-plane to one line. For 1.1 ≤ p ≤ 8 the winding already follows from
  the interval-arithmetic proof on this page. What it would add is one proof for every p.

**Keep going (Dec 9, evening).** Other approaches were tried before calling
anything a limit. **Short answer: the bridge is now proved for whole-number p from 2 to 6 and whole-number a from 1 to
p, by one argument, and the numbers show exactly why that argument stops at p = 7. Fractional a is still open.**

- *Rising weights (Pólya, Eneström–Kakeya).* A weight that only rises gives a transform with no zeros in the right
  half-plane. The real weight rises only when a ≤ 1, so this covers a ≤ 1 (already known, and on this page). It can't be
  stretched: the weight is 0 at t = 1 once a > 1, and no smoothing or tilting makes such a weight rise to the end.
- *Rising multipliers (B7, a kept miss).* The real weight is the model weight times h(t)^(a−1), with
  h(t) = (1 − t^p)/(1 − t), and h rises. Rising is not enough: the model Beta(3, 2) times a sharp doubling at t = 1/2
  has 22 zeros in the test box, while a gentle doubling, and h itself, have none. So any proof has to use how gently h
  rises, not only that it rises.
- *Root factors (B6), the step that works.* Multiplying the weight by (t − ζ) turns V into V′ − ηV, with
  η = ζ − 1/2. The winding speed on the axis is the real part of V′/V. If that is positive along the axis it stays
  positive in the whole right half-plane (it is a harmonic function that tends to 1/2 far out), so V′/V can never equal
  η there when Re η ≤ 0, that is, when Re ζ ≤ 1/2. That is Laguerre's form of the Gauss–Lucas theorem, and with
  Hurwitz's theorem it passes to the limit: the functions whose zeros all lie in the closed left half-plane and that
  are limits of such polynomials (de Branges's Pólya class, turned a quarter) stay in that class under V ↦ V′ − ηV.
  In the numbers, roots with Re ζ ≤ 1/2 keep the winding one way and roots past 1/2 break it (least speed −0.96 for
  ζ = 0.8 + 0.3i).
- *Where the start comes from.* The Lean energy for the model, read on the axis (w = iy), says Re(V′/V) > 0 there
  whenever a < p. So the model sits in that class, and at a = p it does too, as a limit.
- *The proof for whole numbers.* For whole-number p, h(t) is the product of (t − ω) over the p-th roots of 1 other
  than 1. Their real parts are at most cos(2π/p), which is at most 1/2 exactly when p ≤ 6. For whole-number a the
  real weight is the model weight times h^(a−1), a product of such factors, so each factor is one step V ↦ V′ − ηV with
  Re η ≤ 0. The winding stays one way at every stage, so the real weight's transform has no zeros in Re w > 0, and by
  the Hermite–Biehler step G has only real zeros. B6 follows the stages for p = 5, a = 3: eight factors, least speed
  rising from 0.13 to 0.21.
- *Why it stops at p = 7.* At p = 7 the root e^(2πi/7) has real part 0.62, past 1/2. The real weight is still fine there
  (B1, and the interval proof), so this is the argument's edge, not the theorem's.
- *Why it stops at fractional a.* For fractional a the factor h^(a−1) is a fractional power, and the proof needs
  whole numbers of roots. The next block tries to get past that.

So the step still missing, stated sharply: **does multiplying by h^β, 0 < β < 1, keep a weight in the class?** For
whole numbers the answer is yes by Gauss–Lucas. In every test it is yes for fractions too.

**Fractional a (Dec 9, night).** **Short answer: not proved yet, but the open part got
smaller. A new step down in a, proved, means only the top strip p − 1 < a ≤ p is left, and every test says a
fractional power of a good root factor keeps the winding one way. The whole-number proof can't be stretched to it, so
fractional a needs a new tool.**

- *A step down in a, proved* (B8). The transforms of the real slope weights obey
  Φ_a = (w·Φ_(a+1)′ + (a + 1)p·Φ_(a+1)) / (ap), one integration by parts (the half-plane form of the step identity
  earlier on this page). And w·Φ′ + KΦ can't vanish where Φ′/Φ + K/w can't, which for K > 0 is the whole right
  half-plane once Φ is in the class (both terms have positive real part there). So a one-way winding at a + 1 gives
  it at a, for every p and every real a. Only the top strip p − 1 < a ≤ p is left, as it was for the real zeros.
- *Fractional powers in tests* (B9 i). Smooth weights in the class, times a fractional power of a root factor with
  Re ζ ≤ 1/2, kept the winding one way in 2,000 random tests (120 saved in the check), closest 0.002.
- *They can't be built from root factors* (B9 ii). If √(t + 1) were a limit of products of allowed root factors on
  [0, 1], the whole-number proof would carry over. It isn't, as far as the numbers go: the best fit stalls near 0.008
  whether it uses 1, 4 or 8 roots. The reason is visible: far-off roots add only gentle rises (a straight or upward
  bending log-slope), and the downward bend of √(t + 1) needs a root nearby with half a root's weight. So
  fractional a needs a tool other than Gauss–Lucas.
- *A correction.* The earlier version of this block said a fractional power, written as a mix of single shifts, mixes
  sharp rises. That was wrong: (t + r)^β is a positive mix of 1 − e^(−u(t + r)), and on [0, 1] each of those rises
  gently. What fails is that mixing class members needn't stay in the class, not that the pieces are sharp.
- *Moments, a kept miss* (B9 iii). The ratio of real to model moments, Γ(1 + n/p)Γ(n + p + a)/(pΓ(1 + a + n/p)Γ(n + p)),
  is not a Pólya–Schur multiplier sequence: its degree-3 Jensen polynomial has non-real roots at p = 3, a = 2, a case
  the root-factor proof covers. Multiplying the weight by h is a differential operator, not a diagonal one, so this was
  the wrong frame.
- *A step up, a kept miss.* Going up instead (a to a + 1, a mix of shrunken copies Φ_a(τw)) would reach everything
  from Pólya's a ≤ 1. The simple test for it, Re(Φ_(a+1)/Φ_a) > 0 on the axis, fails inside the range (p = 2, a = 0.5),
  so it needs more than that test.
- *Point masses, no verdict.* A search over weights made of a few point masses flagged "failures" of fractional
  powers, but it flagged failures of whole powers too, which the proof rules out. So those weights weren't really in
  the class, and the search says nothing.

Where that leaves fractional a: **the one missing statement is that a fractional power of a root factor with
Re ζ ≤ 1/2 keeps the winding one way, at least for the model weights.** For the real-zero version of this question
Pólya studied "universal factors" in the 1920s; whether his answer rules out fractional powers for every weight is
unconfirmed here, and the proof may have to use the model weight's own shape. (Settled in the next block: it does.)

**Hunting for a new tool (Dec 9, late).** The search covered the literature and new ideas. One idea: use the same winding trick, or a
Fourier transform that turns the function into a helix, so that zeros can be checked as rotation. **Short answer: the helix comparison works in every test,
but only one p at a time, so the top strip is still open as a single proof.** What was found, in order:

- *The literature.* Even p is Pólya's (1927). Pólya's universal factors, as the literature summarizes them (Dimitrov
  and Rusev's survey): a factor that keeps every weight's transform real-rooted must itself be entire and in the
  Laguerre–Pólya class. A fractional power of a root factor isn't entire, so it can't work for every weight, and the
  last step has to use this weight's own shape. That settles the question left open above.
- *The shape we have.* Raising a by a fraction β is a positive mix of shrunken copies of the transform:
  Φ_(a+β)(w) = C ∫₀¹ (1 − τ^p)^(β−1) τ^(p(a+1)−1) Φ_a(τw) dτ (a Riemann–Liouville integral in x = t^p), and the
  fractional weight is exactly the geometric mean c_n^(1−β) c_(n+1)^β of its whole-number neighbours.
- *Kept miss: blending.* A geometric mean of two good weights is not always good: in 897 random pairs, one came out
  with a reversed winding. (The real family itself never failed.) So "between two good ones" isn't a proof.
- *The helix comparison.* Read the real transform V_real(iy) and the model's V_model(iy) as two helices and
  compare them. By the symmetric form of Rouché's theorem, they have the same number of zeros in Re w > 0 (the model
  has none: the Lean theorem) as long as the ratio V_real/V_model never points along the negative real axis on the
  boundary, that is, it turns less than half a turn either way. Far out the ratio is settled by the endpoint terms:
  it tends to a fixed angle, and on the big arc it sweeps at most (a − B)/2 turn, so only a finite stretch of the axis
  needs checking (check B10).
  - *Kept miss:* against the model at the same a, the ratio stays under half a turn for a up to about 0.9 p (every
    test, p up to 10), but goes over near a = p: 0.523 turn at p = 5, a = 4.95, and 1.01 at p = 8, a = 8. The real
    weight bulges toward t = 1 more than the model, and near a = p the model's two ends weigh the same, so its helix
    wobbles where the real one doesn't.
  - *What works:* a retuned model t^(A−1)(1 − t)^(B−1), with A pushed up and B just under a (still B ≤ A, so the Lean
    theorem covers it), keeps the ratio within a quarter turn at a = p for every p tested: 0.083 at p = 5 (A = 8),
    0.056 at p = 8 (A = 24), 0.115 at p = 13 (A = 65), 0.23 at p = 20 (A = 160). Matching only the mean and spread
    instead was worse (B drifts far below a, and the far-out angle (a − B)/4 turn grows), so B has to stay near a.
  - *Why it isn't a proof yet:* the right A grows with p (roughly like p·a over a harmonic number), each p needs its
    own check over a finite stretch of the axis, and turning that check into a proof would need certified arithmetic
    for each p. The goal is one proof for the whole range, and this is a family of certificates. The numbers past
    p = 20 were not reached (the quadrature breaks down at p = 30).

Where that leaves the top strip: **the helix comparison is the most promising tool so far.** What would make it one
proof is a comparison helix chosen by a formula in (p, a), with the half-turn bound shown for all p at once, for
example from the endpoint terms plus a bound on the middle.

**One formula (Dec 10).** **Short answer: found. One closed-form comparison helix works
for every p and every a in the top strip in every test; what's left is proving the half-turn bound for all p at once.**

- *Why the tuned models drift.* In x = t^p the real transform is Φ(w) = (1/p) ∫₀¹ (1 − x)^(a−1) e^(w x^(1/p)) dx. For
  large p the weight piles up where log x is of order log a, with a spread that doesn't shrink, and no Beta-shaped
  model in t can follow that spread and still match the far end. That's why the right A kept growing with p, and why
  matching the mean and spread failed.
- *The formula.* Straighten the curve instead: replace x^(1/p) = e^((log x)/p) by its first-order form 1 + (log x)/p.
  The integral becomes Euler's Beta integral:

  K(w) = e^w Γ(a) Γ(1 + w/p) / (p Γ(1 + a + w/p)).

  Geometrically, K is the real helix with its log curve replaced by the tangent line at the far end, t = 1.
  - *No zeros in the right half-plane, from Euler's Gamma function alone:* Γ never vanishes, and 1/Γ(1 + a + w/p)
    vanishes only at w = −p(1 + a + k), k = 0, 1, 2, …, far in the left half-plane. (The poles of Γ(1 + w/p) are in
    the left half-plane too.) So this comparison doesn't even need the Lean model theorem.
  - *Far out it matches the real helix exactly:* K's far end is e^w Γ(a) p^(a−1)/w^a, the same term as the real one,
    constant and all, so the ratio tends to 1. At a = p the real weight's other end adds a wobble of relative size
    about p^(1−p) < 1, which keeps the ratio in the right half-plane.
- *The numbers* (check B11, and wider runs by hand): across the top strip, from p = 1.05 to 50, the real helix turns at
  most 0.27 turn from K (the worst is near p = 1, a = p, at y ≈ 6), and about 0.04 turn for large p. Exact-series
  values far out agree (p = a = 25, y = 1000: ratio 1.14 − 0.27i). The big windings that ordinary arithmetic showed
  far out at large p were rounding noise, since the transform there is smaller than 10⁻²⁰ of the weight.
- *What it proves, and what's left.* By the symmetric form of Rouché's theorem, if Φ/K never points along the
  negative real axis on the imaginary axis (and it tends to 1 on the big arc), then Φ has no zeros in the right
  half-plane, like K. Hermite–Biehler then follows by Phragmén–Lindelöf (above), which gives Lee–Yang in the top
  strip, and the proved step down in a carries it to every a ≤ p. So **the whole open range now hangs on one
  inequality about one explicit pair: |arg(Φ(iy)/K(iy))| < π for all real y, p > 1, p − 1 < a ≤ p.** In the u = −log x
  picture the two differ only by the phase e^(iy(e^(−u/p) − 1 + u/p)), and that bend term vanishes as p grows
  (roughly like (log p)²/p), which is why the numbers settle. Proving the bound for every p at once is the next step.


**A proof up to p = 50 (Dec 10).** The aim: a proof of the numerical result for every p up to 50. **Short answer: done, computer-assisted. For every 8 ≤ p ≤ 50 and every a in the top
strip, the real helix stays strictly inside a disc around the Gamma helix on the whole imaginary axis, so it has no
zeros in the right half-plane, and Lee–Yang holds. With the older proof for 1.1 ≤ p ≤ 8 and the step down in a, the
rule (real zeros exactly when a ≤ p) is now proved for every p from 1.1 to 50. It is not in Lean, and one proof for
every p at once is still missing.**

- *A stronger statement, a simpler finish.* Instead of the half-turn bound we certify the disc bound
  |Φ(iy) − K(iy)| < |K(iy)| for every real y. Numerically it holds from about p = 3.5 on, with |Φ/K − 1| at most about
  0.72 at p = 7 and 0.63 at p = 50. The step from the edge to the inside then needs no zero counting: F = Φ/K − 1 is
  analytic on the closed right half-plane (K has no zeros there), |F| < 1 on the imaginary axis, and F grows at most like
  a power of |w| (|Φ| ≤ C e^(Re w) and |K| ≥ c e^(Re w) (1 + |w|)^(−a)). By Phragmén–Lindelöf and the maximum principle,
  |F| < 1 in the whole half-plane, so Φ = K(1 + F) never vanishes there. Even a = p is covered directly, with no limit.
- *In the u = −log x picture* (s = y/p): the two sides are Φ̂(s) = ∫ μ(u) e^(−isp(1 − e^(−u/p))) du and the Beta integral
  m̂(s) = ∫ μ(u) e^(−isu) du = Γ(a)Γ(1 + is)/Γ(1 + a + is), with μ(u) = e^(−u)(1 − e^(−u))^(a−1). The claim is
  |Φ̂ − m̂| < |m̂| for s ≥ 0 (s < 0 is the mirror image).
- *Misses along the way, kept.* (1) The straight contour from 0 along the steepest direction cancels terribly for large a:
  the integrand's total size was up to 2·10⁷ times the answer at p = 50. Bending the path through the saddle point of
  the Beta integrand, u* = log(1 + (a − 1)/(1 + is)), then down to depth 5 and out to the right, brings that down to
  about 1 to 2. (2) Putting p, a and s straight into the ball arithmetic as wide balls gave useless enclosures,
  because Gamma of a complex ball loses its phase. (3) One Lipschitz bound per large chunk was about 10 times too loose:
  a single chunk needed 985 boxes. (4) An early integrator let a ball touch the branch point at u = 0 and gave a value
  2·10⁻¹⁵ off the exact Gamma value; flagging that point as non-analytic fixed it, and certified values now match the
  exact series to 10 digits. (5) The far bound first used a crude lower bound for |m̂| and only started at s ≈ 5p; using
  that |m̂| falls in both s and a, and the exact value at each step, moved it to s between 2p and 3.25p.
- *The trick that made it fit.* Both sides share a fast rotation in s and a smooth trend in a. Multiplying both by
  the same factor e^(−l·(q − q₀)), with l the gradient of log m̂ at the box centre, leaves the comparison unchanged,
  makes the m̂ side constant to second order, and strips the shared rotation from the derivatives on the Φ̂ side. Boxes
  became about 10 times bigger.
- *The certificate* ([`gamma_rouche_cert.py`](gamma_rouche_cert.py), results in
  [`gamma_rouche_cert.json`](gamma_rouche_cert.json)). All arithmetic is ball arithmetic (Arb, through python-flint).
  (a) Boxes in (p, a, s) up to S_far(p): each box gets its own bent contour; the centre value of Φ̂ − m̂ is a certified
  integral; the change over the box is bounded by Riemann upper sums of the derivative integrands with every parameter
  a ball; the m̂ side uses the exact Gamma value and |ψ′(z)| ≤ 1/x² + 1/x for x = Re z. Failing boxes are halved along
  their worst direction. (b) Beyond S_far, explicit inequalities on the contour 0 → −5i → +∞ − 5i: the bend phase is
  bounded by sη²/(2p) on the vertical leg, the far leg by p·Γ(p)/(s·p·sin(5/p) − a + 1)^p and e^(−5s)(2^a − 1)/a, and
  beyond 30a, |m̂| ≥ Γ(a) e^(−1/2) (a² + s²)^(−a/2), from Re ψ(w) ≤ log|w| + 1/(2 Re w). **The run: all 180,146 boxes pass, in 84 slabs of width 0.5 covering 8 ≤ p ≤ 50 and p − 1 ≤ a ≤ p**, and the far bound takes over at S_far between 2p and 3.25p (8,247 processor seconds, about 35 minutes on 4 cores). Boxes are halved until their bound drops below 1, so the saved worst box bound sits just under 1 by design; the true ratio stays at or below about 0.72. Certified centre values agree with the exact moment series to 10 digits at four test points (p = 8, 13.3, 20 and 49.6).
- *What's left.* (1) p between 1 and 1.1, which neither proof covers (closed on paper on Dec 22: section N3, "The rule for 1 < p ≤ 4/3" and the strip after it). (2) p past 50: the same certificate runs there
  (cost grows like p), but every p at once needs the bound proved by hand. The large-p limit is now worked out (next
  block): |Φ̂/m̂ − 1| settles at most at 0.617; an explicit error bound from that limit is the open step. (3) None of the analysis is in Lean: the certificate is
  Python with Arb, and Phragmén–Lindelöf, the Gamma facts and the step from the half-plane to real zeros are cited.

**Every p at once: the limit (Dec 10).** The aim: every p, by hand. **Short answer: the large-p limit is now worked out
by hand, and it fits with room: in the limit the ratio Φ̂/m̂ is almost a pure stretch of at most 1.62, and the disc
allows up to 2. What's still missing is an explicit bound on the error from that limit at every finite p, which is what
would join it to the certificate at p = 50.**

- *The limit.* Write s = pσ and a = p − c with 0 ≤ c ≤ 1. As p grows, the Beta integrand's weight gathers at the saddle
  u*, in a window about 1/√(pσ) wide, and u* tends to log(1 − i/σ). The bend term sp(e^(−u/p) − 1 + u/p) tends to σu²/2.
  So Φ̂/m̂ → e^z with z = iσu*²/2, the same for every c (Laplace's method, for each fixed σ).
- *The helix reading.* z is the helix lift of the ratio: its real part is the stretch and its imaginary part the turn.
  With t = 1/σ, stretch = arctan t · log(1 + t²)/(2t) and turn = (¼ log²(1 + t²) − arctan² t)/(2t). The disc bound
  |e^z − 1| < 1 says exactly e^stretch < 2 cos(turn). The stretch peaks at 0.4795 (σ = 0.323), well under log 2 = 0.693,
  and the turn never passes 0.25. So |Φ̂/m̂ − 1| peaks at 0.6171 (σ = 0.342), and the closest it comes to the disc's edge
  is a margin of 0.38. By hand, arctan t ≤ min(t, π/2) already gives stretch ≤ (π/4)·max log(1 + t²)/t = 0.632 < log 2;
  the full condition is checked in interval arithmetic for 10⁻³ ≤ t ≤ 10⁴ ([`gamma_limit.py`](gamma_limit.py), part 1),
  and the two ends are by hand (stretch ≤ t²/2 and |turn| ≤ t/2 + t³/8 for small t; both under 0.005 for t ≥ 10⁴).
- *The dial reading.* In the variable z = x^p the two sides are Φ̂ = ∫₀¹ (1 − z)^(a−1) e^(is·p(z^(1/p) − 1)) dz and
  m̂ = ∫₀¹ (1 − z)^(a−1) e^(is·log z) dz. The function L(z) = p(z^(1/p) − 1) is the logarithm of dial k = 1/p: it turns
  multiplication into the operation, L(xy) = L(x) + L(y) + k·L(x)L(y). So the Lee–Yang bound reads: swapping the ordinary
  logarithm for the dial-1/p logarithm moves the Beta transform by less than its own size. L is known elsewhere as the
  Box–Cox transform and the Tsallis q-logarithm (q = 1 − 1/p); the reading is a reframing, not a new tool.
- *Finite p heads to the limit.* Certified values at σ = 0.34 for a = p: 0.6455 (p = 20), 0.6282 (50), 0.6226 (100),
  0.6199 (200), against 0.6171; the gap shrinks about like 0.6/p. For a = p − 1 the values come up from below
  ([`gamma_limit_output.txt`](gamma_limit_output.txt), part 2).
- *Why a hand proof looks reachable.* Along the saddle path almost nothing cancels: putting absolute values inside the
  integral gives at most 0.683 at p = 10 and 0.634 at p = 50 (numerical, part 3), against the limit 0.617. So a proof
  only needs size bounds along that path, with no phase bookkeeping, and the margin to 1 is about a third.
- *Misses, kept.* (1) The certificate's far bound is not uniform in p: its vertical leg misses the saddle and costs a
  factor of about e^(p/(6σ²)), harmless up to p = 50 but not for every p, so the far zone needs the saddle treatment too.
  (2) The plain bound on the real line, |Φ̂ − m̂| ≤ s∫μ(u)·p(e^(−u/p) − 1 + u/p) du (a closed form in Beta and digamma
  values), only reaches s ≈ 1.5 at p = 50 and grows like log p, because |m̂| falls like e^(−πs/2) there. (3) A limit
  for each fixed σ says nothing about any finite p by itself.
- *What's left.* An explicit bound on |Φ̂/m̂ − e^z| for every p ≥ 50 and every σ: Gaussian bounds with explicit
  remainders near the saddle, bounds along the path into it and on its tails, and the two ends (σ → 0 with s large, and
  σ → ∞). All of it is standard in kind but long by hand. A shorter route would be a hybrid: the same reduction on
  paper, plus one small interval check in rescaled variables that covers every p ≥ 50 at once (1/p from 0 to 1/50).

**Toward a hand proof: one ray (Dec 10).** Route: full paper bounds. **Short answer: one fixed recipe of
contour now gives a size-only bound under 1 for every s, numerically down to p = 4; turning it into hand inequalities is
the work left.**
- *Two changes made it work.* (1) Compare with m̂·e^Z, Z = i s g(u\*), the limit's own factor at finite p, instead of
  m̂ alone. Z is analytic and bounded below the axis, so e^Z has no zeros and the same Phragmén–Lindelöf finish applies.
  The true ratio error drops to about 2.5/p. (2) Expand to second order: the first-order term has an exact mean (the
  digamma difference ψ(1+a+is) − ψ(1+is)), so only squared distances to the saddle are left inside the integral.
- *The contour.* A straight ray from u = 0 through the saddle u\*, turned flat once Im u reaches −πp/2 (past that,
  e^(−isP) can grow). It is the same recipe for every s and p, and the angle between the ray and the steepest direction
  stays under 0.45 radians, inside the 45° that the Gaussian needs, creeping up only like π/log(p/s).
- *Numbers* (sup over s, [`gamma_ray.py`](gamma_ray.py), floating point only): 0.59 at p = 4, 0.29 at p = 8, 0.13 at
  p = 20, 0.06 at p = 50, falling like a constant over p with a slow log factor. The worst s is always near 2.
- *Misses, kept.* (1) The fixed circle path (|t| = sin φ) fails slowly as p grows: it crosses the saddle at the wrong
  angle when s is small next to p. (2) The line through the saddle in the steepest direction needs a messy connector
  back to u = 0. (3) The plain ray, without the flat turn, blows up for small p and large s.
- *What's left for the paper proof.* Along the ray, log|μ e^(−isu)| has curvature −(q/4)·Re(e^(2iθ)/sinh²(u/2)), exactly
  Λ·cos 2δ at the saddle. The proof needs: a Gaussian bound on a window where that stays positive, monotone bounds on
  the two tails, the flat leg, and Stirling-type lower bounds for |m̂|. Each is a one-variable inequality; there are
  about five, and three regimes of s (small, comparable to p, large) to cover.

**The chain form (Dec 10).** Could the operation make this faster? It was tried that way. **Short
answer: yes for the bookkeeping, and it turned up one clean identity. The error splits into links joined by the operation
at k = 1, and the hardest link, the shape of the integrand along the ray, is now one formula: curvature = stretch times
the cosine of twice the turn. The remaining links are one-variable bounds; none is proved yet.**
- *The chain lemma.* If the ratio is a product of links, 1 + F = (1 + x₁)(1 + x₂)···, then
  |F| ≤ |x₁| ∘₁ |x₂| ∘₁ ··· (the operation at k = 1), and the size from below is at least 1 − (|x₁| ∘₋₁ |x₂| ∘₋₁ ···).
  So each link is bounded once, and the links are joined by the operation itself instead of by hand. This is standard
  (it is the product inequality written with the operation), so it is a reframing, not new math. It is now a Lean
  theorem for any absolute value, `aggregate_bound` and `aggregate_bound_below` in
  [`Lean_9_2_5__Shortcuts.lean`](../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__Shortcuts.lean), added by the
  proof-language work on shortcuts for common chains. Here the links are
  x₁ = the digamma term (its exact mean) and x₂ = the second-order remainder over the ray, divided by the main term.
- *The curvature link, lifted to turn and stretch.* Along the ray u = λu\*, write the integrand's log-size as φ. Then
  φ″ = −(q/4)·cos(2A(λ)) / |sinh(λu\*/2)|², where A(λ) is the turn of sinh(λu\*/2) against λu\*/2. The proof is two
  lines: φ″ = −(q/4)·Re(e^(2iθ)/sinh²(u/2)), and the turn of sinh² cancels the ray's own turn e^(2iθ) except for 2A.
  At the saddle, sinh²(u\*/2) = q²/(4(1 + is)(a + is)) exactly, which gives A(1) = −δ: the angle between the ray and the
  steepest direction *is* the turn of sinh at the saddle. On the near side (λ ≤ 1) the turn only shrinks and the stretch
  only grows toward the saddle, so the curvature is at least Λ·cos 2δ there: the Gaussian bound comes for free.
- *Unimodality, half done.* On the near side the slope φ′ stays positive, by tracking the turn and stretch of
  V(λ) = (e^(u\*) − 1)/(e^(λu\*) − 1) (its turn moves one way only). Past the saddle the same argument works while
  the turn stays under π − ε; numerically it peaks at 0.93 against at least 1.79, but this is not proved yet. Far out a
  plain bound on φ′ takes over.
- *Numbers.* The identity and A(1) = −δ check to 14 digits or better across p = 4 to 10⁶ and s = 0.05 to 1000, and the
  chain lemma passes 20000 random chains ([`gamma_chain.py`](gamma_chain.py)). A rough chain total from the saved one-ray
  numbers at the worst case, p = 4, is 0.14 ∘₁ 0.52 ≈ 0.73, still under 1.
- *Misses, kept.* (1) The chain costs a factor 1/(1 − |x₁|) on the second link, so it is a little looser than the
  one-ray bound (0.73 against 0.59 at p = 4). (2) Past the saddle the turn A(λ) can pass 45° far out (it reaches 0.81 at
  p = 10¹²), so concavity does not hold on the whole right side; that is why the far tail needs the plain slope bound.
  This is a place where a plain inequality was needed, not a link.
- *What's left.* Prove the right-side turn bound; bound |m̂| from below as a chain of Stirling factors (the exact ratio
  is three factors, each a link); bound x₁ with digamma bounds; bound e^(Re X) and the flat leg; then read off the
  smallest p that the chain clears.

**The links (Dec 10, later).** Common chains of operations get names, as shortcuts do in programming. **Short answer: two links are proved, one is proved except
for a two-variable inequality that holds with room to spare, and the last one, the far tail of the remainder, broke
twice and is not done.**
- *Link 2, the main term from below: proved.* The exact Stirling ratio is three factors, so it is itself a chain, read
  at k = −1. The first two together are at least e^(−1/(12a(a−1))), from the series
  (z + ½)·log(1 + 1/z) = 1 + Σ_(k≥2) (−1)^k (k − 1)/(2k(k + 1))·z^(−k). The third is at least
  e^(−1/(6(r+1)) − 1/(6(a+1))), from the classical bound on Binet's function, |μ(w)| ≤ sec²(½ arg w)/(12|w|) (cited,
  DLMF 5.11.ii). So |m̂| is at least 0.91 of its Gaussian size for every s once p ≥ 50. The check finds the bound
  tight only far out in s, where both sides tend to 1 (true size over bound at least 1.0000025).
- *Link 3, the digamma term: proved.* The mean minus the saddle is D(a + is) − D(1 + is) + 1/(1 + is), where
  D(w) = ψ(1 + w) − log w. Binet's second formula (cited) gives |D(w) − 1/(2w)| ≤ 1/(12·Re w·|w|), because
  |t² + w²| ≥ Re w·|w|. So |x₁| ≤ (√(log²a + π²/4)/p)·(13/12 + 1/(12a)), about 1.1·log p/p (0.09 at p = 50; the true
  largest value on the grid is 0.035). *Miss, kept:* the first try left out the 1/(1 + is) term, the same shift that
  puts a Gamma distribution's mean one unit past its mode, and the check caught it (bound below truth by a factor 12).
- *Link 1, one hump along the ray: proved except one inequality.* Past the saddle the slope stays negative while the
  turn of V stays under π − ε. The turn's rate is bounded through |Im(z coth z)| ≤ [|y|(sinh 2x − 2x) + x(2|y| −
  sin 2|y|)]/(2 sinh²x + 2 sin²y). *Miss, kept:* the first version of that bound, |y| coth x, was off by a factor
  4800 at large s, where z is almost purely imaginary. The closed form that results is turn ≤ |Im u| at ρ_e +
  min((λ_e − 1)x₁y₁, ζ(3)·tan³|θ|). On a grid from p = 50 to 10³⁰ it uses at most 0.637 of the room, and that 0.637 is
  2/π: far out in s, |Im u| at ρ_e tends to exactly 2q/(q + 2). Proving that two-variable inequality for every (q, s)
  is what's left. It has a closed form, |Im u(ρ_e)| = (Δ/L)·log(1 + q·R/(L + sΔ)), with L = Re u\* and Δ = −Im u\*.
- *Link 4, the remainder over the ray: near the saddle done, far tail not.* Near the saddle, the curvature identity
  gives Gaussian bounds in closed form on both sides, and they come out tiny (under 10⁻⁴ wherever they ran at p = 50).
  The far tail broke twice. (1) Holding the integrand at its window-edge level until the slope bound starts gave
  infinity once s is past about p²; fixed by integrating the slope bound φ′ ≤ −(C + sS) + q/(e^(ρC) − 1) in closed
  form from the window edge on. (2) The growth bound on Re X from |g′(u)| ≤ |u|/p is too crude far out: at small s the
  ray is very long and the bound beats the decay. The fix is to track Re X's own slope,
  s·e^(−ρC/p)·sin(ρS/p − |θ|), which is negative until ρS/p passes |θ|. That is the cancellation the flat turn uses,
  so the tail and the flat leg should be bounded together. Not done.
- *Repeated chains, as candidate shortcuts* (for the Root Composition Language page, 9.2.5). Three came up more than once:
  **lift-and-join** (take the log, bound turn and stretch apart, join the pieces at k = ±1: used for the error, for
  the Stirling factors and for V); **bend** (along a ray, curvature = stretch × cos(2 × turn) for a sinh-type factor,
  so a turn bound is a curvature bound); **one hump** (the slope's sign from a one-way turn plus a monotone stretch:
  used on both sides of the saddle). Now in Root Composition Language as join, split, bend, and one hump split into is unimodal (the test) and bound by peak
  (the step), moves over fractions
  ([9.2.5, Shortcuts](../../9__reviews/9_2_5__proof-moves/README.md)); that sinh along the ray obeys bend is the
  calculus step, not in Lean.

**The chain closes (Dec 10, evening).** **Short answer: with the far tail bounded, the four
links joined at k = 1 give a total under 1 for every p from 8 up, so the chain reaches down into the range the
computer-assisted proof already covers. The pointwise bounds are proved (one inequality only on a grid); the
integrals of those bounds are still evaluated by quadrature, and s is sampled, so the joined result is numerical for
now.**

![The joined chain, every p](figures/fig33-lee-yang-chain.png)

*Figure 33.* Left: the joined bound |x₁| ∘₁ |x₂| = x₁ + x₂ + x₁x₂, its largest value over s and c, against p. It has
to stay under 1 (dashed); it is 0.93 at p = 8, 0.17 at p = 50 and 10⁻⁴ at p = 10⁶, falling a little slower than 1/p.
Grey: below p = 8 the chain does not close, and the computer-assisted proof covers 1.1 to 50. Right: one ray at p = 50,
s = 4. The true size of the integrand along the ray (black) sits under the chain's majorant (orange): two Gaussian
windows at the saddle, their widths set by the bend identity, then the integrated slope bound.

- *The far tail broke a third time before it held.* (3) Switching from the second-order weight
  |e^X − 1 − X′| ≤ W·e^B to the plain |e^X| + 1 + |X′| right at the window edge throws away the smallness that makes
  the remainder second order: the total came out 1.18 at p = 50. The fix keeps W·e^B, multiplied by the slope-integrated
  size, out to a switch point chosen to make the bound smallest, and only then uses the exact moduli
  |μ e^(−isP)|·e^(−Re Z) and |μ e^(−isu)|·(1 + |X′|), with Im P = −p·e^(−ρC/p)·sin(ρS/p) in closed form. Past that
  comes the flat leg at Im u = −πp/2, where |e^(−isP)| = e^(−sp·e^(−x/p)) exactly. *Miss, kept:* the slope bound with
  q/(e^(ρC) − 1) also failed when C is tiny (large s); the fix is the true distance from 1,
  |e^u − 1| ≥ √((e^(ρC) − 1)² + 4 sin²(ρS/2)).
- *Where it is tightest.* Always c = 0 (a = p) at s between about 2 and 24, and the biggest piece is the stretch from
  the window edge to the switch point, not the windows (0.056 and 0.018 at p = 8) or the flat leg (10⁻⁷).
- *What is left for a paper proof:* closed forms (or certified bounds) for the one-variable integrals of the
  majorants, a proof of link 1's inequality (it tends to 2q/(q + 2), using at most 2/π of the room), and a rigorous
  step between sampled s values. Then the chain proves every p ≥ 8 by hand, and together with the computer-assisted
  range every p > 1.1. Nothing here is in Lean beyond the chain lemma itself (`aggregate_bound`, `aggregate_bound_below`).

**The one-hump inequality (Dec 10, night).** **Short answer: proved, for every q
and s, not just p ≥ 50. The two-variable inequality reduces to one variable, the worst case is the edge of the region,
and the edge stays under 2 where π was needed.** The middle of that one-variable range is closed by 2,080 cells checked
in interval arithmetic, each bounded by a monotonicity proved by hand.

![The one-hump inequality](figures/fig34-lee-yang-one-hump.png)

*Figure 34.* Left: the edge function H(y), which bounds |Im u| at ρ_e. It stays under 2 (the step needs under π),
touches 2 only in the limit y → 0, and tends to π/2 far out. The shading shows how each stretch is proved. Right: the
true |Im u| at ρ_e for three tilts φ, all under the edge curve.

- *q drops out.* Put X = q/|1 + is| and φ = atan s. Then e^(u\*) = 1 + X·e^(−iφ), and every quantity in link 1 depends
  on (X, φ) alone. Write a = X cos φ and y = X sin φ.
- *The slope's lead never beats the turn already there (ε ≤ Δ).* In the triangle 0, 1, w the angle at w is φ − Δ, and
  tan(φ − Δ) ≤ Δ/L = tan|θ| comes down to log ρ·sin Δ ≤ Δ(ρ − cos Δ), which holds because log ρ ≤ ρ − 1 and
  sin Δ ≤ Δ. So the needed turn bound τ ≤ π − ε follows from τ + ε ≤ |Im u(ρ_e)| + M, where M is the correction term.
- *The edge is the worst case.* X/cos ε = (a² + y²)·√(1 + T²)/(a + yT) exactly, with T = tan|θ|, and this is at most
  y·√(1 + T²)/T because aT ≤ y (from (1 + a)·log(1 + a) ≥ a). So |Im u(ρ_e)| ≤ h(T, y) = T·log(1 + y√(1 + T⁻²)), which
  increases in T, and T ≤ τ(y) = 2 atan y/log(1 + y²), which decreases in y (its derivative's sign is
  log(1 + y²) − 2y atan y < 0). Both bounds are equalities on the edge φ = π/2 (a = 0), so the edge function
  H(y) = h(τ(y), y) bounds every tilt.
- *The edge stays under 2.* For y ≤ 1/10 by hand: replacing τ by (2/y)/(1 − y²/2) and the log by its cubic Taylor
  bound gives a polynomial whose sign is checked with exact fractions. For y ≥ e⁶ by hand:
  H ≤ π/2 + (π/(2m))·log(1 + e^(−m) + 2m/π) with m = log y, which decreases and is 1.983 at m = 6. In between, on each
  cell [y₁, y₂] the two monotonicities give H ≤ h(τ(y₁), y₂); with 2,080 cells the largest bound is 1.951.
- *The correction term is small.* M = min((λ_e − 1)·LΔ/4, ζ(3)T³) is under 0.95: the first form is under L/2, so
  under 0.95 when L ≤ 1.9, and when L > 1.9 the second is under ζ(3)·(π/3.8)³ = 0.68. So τ + ε < 2 + 0.95 < π.
- *What it means:* link 1 (the one-hump step, now named `is_unimodal` plus `bound_by_peak` (renamed `yield_bound_by_peak` on Dec 10) on the Root Composition
  Language page, 9.2.5) holds at every p > 1, not just p ≥ 50, so the chain's only numerical parts are the integrals of the majorants
  and the sampling in s. *Misses, kept:* a first try put a crude closed form on the edge (T ≤ min(y/x, π/2)/L) and got
  2.46, too loose once the correction term is added; and the small-y end can't use log(1 + z) ≤ z, which overshoots 2
  there, so it needs the cubic Taylor bound.

**No quadrature left (Dec 10, night).** **Short answer: every integral in the
chain is now replaced by a finite sum of elementary terms, each one an upper bound with a one-line reason, and the
total still stays under 1: 0.47 at p = 50, falling to about 4·10⁻⁷ at p = 10⁹. It costs a factor of 2 to 3 against
the quadrature (checked up to p = 10⁶). What is not done yet is the "every large p" part: the bound is still evaluated at sampled p and s.**

![The chain with no quadrature](figures/fig35-lee-yang-chain-closed.png)

*Figure 35.* Left: the largest value of the joined bound over s and c, against p, with the integrals done by quadrature
(blue, Figure 33) and by the finite sums (orange). Right: both across s at p = 50, a = 50; the worst case is near s = 4.

- *Where the weight sits.* At large p the biggest piece is the stretch from the window edge to the switch point, at
  s between about 10 and 30; then the right window. The flat leg is always negligible, and far out in s the digamma
  term x₁ takes over. The total falls like log²p/p with a slowly growing factor (0.66 at p = 10³, 0.95 at p = 10⁹),
  because the ray to the saddle tilts away from the steepest direction as p grows (cos 2δ drifts down toward 1/|1 + is|).
- *The windows.* After B ≤ b·x and W ≤ w·x² on each side of the saddle, each window is a Gaussian moment over the whole
  line, ∫x²·e^(−Λx²/2 + bx) dx ≤ e^(b²/(2Λ))·√(2π/Λ)·(1/Λ + b²/Λ²). The near side now runs all the way to 0 instead of
  stopping at ten widths.
- *Past the window.* The slope bound φ′ ≤ min(0, −D + q/m) is applied on a geometric grid, using its value at each
  segment's left end. That is legitimate because both forms of q/m fall along the ray: q/(e^(ρC) − 1), and πq/(2Sρ)
  from |e^u − 1| ≥ 2|sin(ρS/2)| ≥ (2/π)ρS while ρS ≤ π. The second-order weight W·e^B only rises, so each segment is
  one exponential term.
- *The tails.* The tail of |μ e^(−isP)| tracks the bend's own slope near the switch point, and far out uses the exact
  bend factor e^(−sp·e^(−ρC/p)·sin(ρS/p)) with log|μ| ≤ −ρC + q·e^(−ρC) (that factor has one hump along the ray, so its
  least value on a segment is at an end). The flat leg is an incomplete Gamma function, bounded by
  γ(p, w) ≤ w^p·e^(−w)/(p − w).
- *Misses, kept.* (1) The first closed form for the flat leg dropped the bend factor and blew up to 10¹¹ at p = 50,
  s = 30; the incomplete-Gamma form fixed it. (2) The slope bound with q/(e^(ρC) − 1) alone fails when C is small (large
  s), as it did with quadrature; adding the sine form fixed it, once the grid was scaled by the window width or 1/D
  instead of fixed steps. (3) Tracking the bend's slope all the way out overcounted its growth on the long last
  segments and gave infinity at p = 1000, s = 100; switching to the exact bend factor far out fixed it.
- *What it means.* The chain's only numerical parts are now finite sums evaluated in floating point, at sampled p and
  s. A computer check of 50 ≤ p ≤ P₀ no longer needs certified integration, only interval evaluation of these sums.
  For p past P₀ the bound has to be made uniform by hand: bound the saddle data (R, θ, Λ, cos 2δ, the window turn) as
  functions of p and s. The room is large there (the bound is about 10⁻⁴ at p = 10⁶), so crude bounds should do.

**One formula per piece (Dec 10, late night).** The aim: make the bound hold for every large p.
**Short answer: the grid is gone too. Each piece of the chain is now one elementary expression in the saddle data, so
the whole bound is a single formula in p, a and s. It stays under 1 from p = 300 (0.45 there), and from p = 10⁴ on it
is as tight as the grid (within 25%, and slightly tighter at p = 10⁹ and 10¹²). It is still evaluated at sampled p and
s, so "every large p" is not closed yet, but a formula is what interval arithmetic and a hand bound at infinity need.**

![The chain with one formula per piece](figures/fig36-lee-yang-chain-uniform.png)

*Figure 36.* Left: the largest value over s and c against p, for quadrature (blue), the grid of Figure 35 (orange) and
the one formula (green). Right: the grid and the one formula across s at p = 10⁴, a = 10⁴.

- *The window's turn, in one line.* The angle A(λ) of sinh(λz*)/(λz*) turns at the rate Im(z* coth λz*). Writing
  coth as 1 + 2/(e^(2w) − 1) shows the turn is −Δ/2 up to R/(e^(λL) − 1); the Bernoulli series of v·coth v bounds it
  when the saddle sits near 0. Either way cos 2A stays above cos 2δ minus a known shift across the whole window, and
  the same two tricks bound the sinh ratio. So one lower bound covers the curvature on all of [R, R + x_c].
- *Where the flat stretch ends.* m = |e^(ρe^(iθ)) − 1| is at least e^(ρC) − 1, at least (2/π)ρS while ρS ≤ π, and at
  least 4y/(4 + y) with y = 2πC/S after that (the two terms of m² = (e^(ρC) − 1)² + 4e^(ρC)sin²(ρS/2) cross on
  [π/S, 2π/S]). So the slope is below −D/2 from one explicit point on, and every integral past it is a polynomial
  against an exponential, done exactly.
- *The bend.* sS − s·e^(−ρC/p)·sin(T − ρS/p) ≤ 2sSρ/p for ρ ≤ p, so the A tail falls at rate D/4 out to p/8; past
  that, the exact bend factor is bounded below on [p/8, p] and on [p, ρ_h] separately.
- *Two routes past the window, smaller kept.* Either the second-order weight out to a switch point, then first-order
  tails; or first-order tails straight from the window's edge. The second wins when s is a sizeable fraction of p.
- *Groundwork for every p, proved on paper.* With θ the angle of the saddle, T = |θ|: atan(s/a) ≤ T ≤ atan s (each is
  a one-variable function with one sign change of its derivative, zero at both ends); so the angle ω with cos 2δ = sin ω
  lies in [acot s + T, π − acot s − atan(s/a)], and when |1 + is| ≤ a/e² it is at most π/2, which gives the curvature
  Λ ≥ (2/π)(1 + |1 + is|·T). Each one-step inequality above is also spot-checked numerically in the script.
- *Misses, kept.* (1) The far tail first dropped the bend factor past ρ = p. That is harmless for small s but gave
  infinity once s is a large multiple of p, where C is small and sΔ is close to q; a lower bound for the bend factor
  there fixed it. (2) Using the lower bound of cos 2δ instead of its exact value lost a factor of 7 near s = p/7 and
  pushed the bound to 10⁵ at p = 1000; cos 2δ is elementary anyway, so the exact value went in. (3) At p = 10¹² the
  first-order tails started too close to the window and gave 4·10⁻⁷, 500 times the grid, because those tails carry no
  1/p factor; starting them up to 3·log p + 16 decay lengths further out fixed it. (4) The first version left out the
  flat leg past ρ_h; it is back in (it is negligible). (5) Below p = 300 the one formula is too loose (5.8 at p = 200,
  mostly the stretch past the window near s = p), so the grid stays the tool for 50 ≤ p ≤ 300.
- *What is left for every large p.* Run this formula in interval arithmetic over ranges of p and s, from p = 300 up to
  some large P₁, and bound it by hand past P₁ and for s far past p, where it falls like log²p/p and like 1/s. Then the
  grid form in interval arithmetic for 50 ≤ p ≤ 300.

**A closed form instead of a chain (Dec 10, morning).** Was the chain worth finishing? The alternative
was a short proof: a closed form, so that no series of steps is needed. **Short answer: there is a closed form
that the true ratio follows to within about 1.15/p at every s, with no logarithm. The real transform is exactly a
Poisson blend of the Gamma helix, and the formula is that blend's bell-curve term. Numerical so far: proving the
1.15/p (with any constant up to about 15 at p = 50) would close every p past 50 in a few lines, replacing the chain.**

![A closed form for the gap](figures/fig37-lee-yang-poisson.png)

*Figure 37.* Left: the biggest gap over s for the certified ratio (black) and for the closed form (orange), with the
limit 0.617 and the line at 1. Right: p times the largest miss of the closed form, flat at about 1.15.

- *The identity.* With f(z) = Γ(a)Γ(1 + z)/Γ(1 + a + z), so that the Gamma helix is f(is), and λ = isp,
  Φ̂(s) = Σₙ e^(−λ) λⁿ/n! · f(n/p), exactly: expand exp(isp·e^(−u/p)) in powers of e^(−u/p) and use Euler's Beta
  integral on each power. So the real transform is the Gamma helix averaged over Poisson-spaced points n/p (the
  Szász–Mirakyan average of f, known as an operator, here taken at the imaginary point is). Checked against the
  certified values to 16 digits.
- *The bell curve.* The Cahen–Mellin integral turns the sum into one contour integral of Gamma functions,
  Φ̂(s) = e^(−λ)·(1/2πi)∫ Γ(w)(−λ)^(−w) f(−w/p) dw, whose kernel is a bell curve of width √(sp) around w = −λ.
  Completing the square against f's slope h′(is) = ψ(1 + is) − ψ(1 + a + is) gives
  Φ̂/f(is) ≈ exp(i·s·h′(is)²/(2p)), and as p grows with s/p fixed this is exactly the hand-derived limit e^(iσu*²/2).
  So the 0.617 limit is a central-limit effect: the Poisson blend turning into a Gaussian one.
- *Why a proof should be short.* What's left after completing the square is an average over the bell curve of a factor
  1 + (small terms): Stirling's remainder (about 1/(12sp)), the cubic of the Gamma kernel, and f's own curvature, each
  of size 1/p or odd around the centre. All are Gamma and digamma functions, which have clean explicit error bounds,
  so this should be one Laplace-method estimate with explicit constants plus exponentially small tails, and a direct
  real-line bound for s ≤ 1. That is not written yet.
- *Misses, kept.* (1) The interval version of the one-formula chain (started first, as agreed) matched the floating
  values at single points but blew up on cells: the flat-leg term lost everything to the spread of log Γ(p + 1) − p log(sp)
  across a cell, cells near s = p failed at 5% width, and small s failed past 0.1%. That route needed many heavy rounds,
  which is why it was worth asking whether to finish it. (2) A first idea, writing the remainder as a real Gaussian average
  along the diagonal, fails as stated: the swap of integrals diverges, and absolute values inside the average lose too
  much. The exact Poisson and Mellin–Barnes forms avoid both.
- *What is left.* Prove |Φ̂/f(is) − exp(i·s·h′(is)²/(2p))| ≤ C/p with an explicit C for s ≥ 1 and p ≥ 50, prove
  |exp(i·s·h′(is)²/(2p)) − 1| ≤ 0.62 (it sits below the limit in every check), and bound s ≤ 1 directly.

**The two ends, and a centre for small s (Dec 10, afternoon).** The rule for this stretch: global proofs are
preferred; a region may be split off only where a nameable change in the shape occurs, never at an arbitrary number
range. **Short answer: every p tested has a centre that
keeps the slope transform away from zero, but no single centre does it for every p, so the one global proof is still
open. One new piece is proved by hand: nothing can go wrong before the first half-turn. The rest is numerical.**

![The race between the two ends](figures/fig38-lee-yang-race.png)

*Figure 38.* G times s^(a+1) at p = 3. Left, a = 3: the wave around the corner's push keeps crossing zero. Right,
a = 4: the push grows like s^(a−p) and wins past s ≈ 80, so the crossings stop (last one at 77.1, predicted 81.0).

- *Correction first.* The starting point here, "F has no zeros on or below the line, so the helix always turns one
  way", and the race between the rim's wave and the centre's push were already on this page (section N3, a starting
  point at every p, Nov 27). This round re-found both; what it adds is below.
- *The two ends, exactly.* For 1 < p < 4 the slope transform splits into two paths straight up the complex plane:
  F_g(s) = i·B0(s) − i·e^(is)·B1(s), with B0 the corner x = 0 (the push, no turning) and B1 the far end x = 1 (the wave).
  No branch point of 1 − z^p lies between the paths when p < 4; at p = 4 they enter, and past it they add damped waves
  from "complex corners", a nameable change of shape. Checked against direct quadrature to 4·10⁻⁹. The same split in
  the Mellin picture never takes a logarithm of 0: the corner terms come from the poles of Γ(w/p), and z^p at 0 is its
  true limit ([`ends_split.py`](ends_split.py), E1).
- *Push against wave.* "|push| < |wave| at every s" is false (p = 3, a = 3 reaches 1.12 near s = 3.6), but at every
  peak of the wave the push is smaller, in every case tried (E3; worst 0.73 at p = 1.5).
- *The dot test.* The idea: bound the centre's drift against the radius; dividing by the radius makes the wave a
  unit circle and the push a dot ("we're down to one moving part"). That division is the candidate move "set the stretch
  aside" ([9.2.5](../../9__reviews/9_2_5__proof-moves/README.md)). The dot D = B0/B1 must stay inside the circle. Far out
  it does (it settles at p^(1−p)); at small s both pieces blow up and nearly cancel, so the dot rides the rim and at
  p = 3 pokes out to 1.18 (E4, Figure 39).

![The dot test](figures/fig39-lee-yang-dot.png)

*Figure 39.* The dot B0/B1 for growing s. Left, p = 1.5: inside. Middle, p = 3, a = 3: rides the rim at small s and
pokes out (orange). Right, a = 4 > p: leaves for good, as the race says.

- *The first half-turn, proved.* For 0 < s ≤ π, Im F_g(s) = E[sin(sX)] with X = U^(1/p) in (0, 1), so 0 < sX < π and
  Im F_g > 0. So F_g has no zero before the first half-turn, for every p and every a. This is a named region (the
  helix hasn't turned half a turn yet), not a number picked to make things fit.
- *Looking for a better centre* ([`small_s_centres.py`](small_s_centres.py), Figure 40). Three centres, at a = p: the
  two-end centre past the first half-turn works for p up to about 2.7; the Gamma helix (the p = ∞ shape) works only from
  about p = 3.3 to 3.5 up; the corrected Gamma helix m̂·e^Z of "Toward a hand proof" works from about p = 2.5 up (0.94
  at 2.5, 0.47 at 4.5). So every p tested has a centre that works, with overlap near 2.5 to 2.7, but they hand off at a
  number that names no change of shape. By the project's rule that isn't a proof yet.

![Which centre works where](figures/fig40-lee-yang-centres.png)

*Figure 40.* The farthest each centre's ratio strays from 1, against p (a = p). Below the line, the centre works. The
two-end centre is exact only for p < 4, so its point at 4.5 is not a real test.

- *Misses, kept.* (1) The coefficient route (Turán and Jensen tests on the power series) explains even p only: the
  Gamma factors cancel into a product with real zeros exactly when 2/p = 1/m, and Jensen polynomials up to degree 40
  can't see the failures for a > p. (2) The whole transform's phase is not monotone (the corner gives a 1/s jump); the
  slope form's is, in every case a ≤ p tried on s ≤ 150, and it fails for a > p. (3) Pólya's convexity test on the
  kernel fails: the kernel is smooth at 0. (4) The dot test with the two-end split fails for p from about 2.7 to 4.
- *The root cause.* The two failures have different causes, and the hand-off
  near p = 2.5 is where two unrelated error curves cross, not a change of shape ([`centre_cause.py`](centre_cause.py),
  Figure 41). (1) The two-end centre divides by the far piece B1, and B1 has zeros that reach the real line (at a = 2
  they close in as p rises toward 4; at p = 3.3, a = 3 one sits on it). So the dot test breaks the candidate move's own
  condition, "radius never zero". The zeros come from where the two paths meet: at i∞, so each end's piece takes in the
  region where g grows like |y|^(pa−1), a large shared term that cancels between the two ends, and inside one piece it
  can cancel the end's own wave. (Corrected the same day: bending a path while its ends stay put changes nothing, by
  Cauchy's theorem; only the meeting point matters. See "Meeting at the complex corner" below.) (2) The corrected Gamma centre runs its path through the far end's saddle, so it has no
  such term and no zeros; its miss is the first neglected 1/p order, about 2.3/p for p from 2 to 4, which passes 1
  near p = 2.3.
- *What's left.* One centre for every p; see "Meeting at the complex corner" just below, which acts on the cause.

![Why each centre fails](figures/fig41-lee-yang-centre-cause.png)

*Figure 41.* Left: zeros of the far piece B1 in the complex s-plane; on the real line they break the two-end centre.
Right: the corrected Gamma centre's largest miss against p, following about 2.3/p and crossing 1 near p = 2.3.

**Meeting at the complex corner (Dec 10, afternoon).** Next: the split with bent
paths. **Short answer: bending alone changes nothing, but moving where the two paths meet does, and the natural place
is the complex corner e^(2πi/p), where the weight itself is zero. With that split the dot stays well inside the circle
for every p tested from 2.2 to 20 (as low as 0.17). It fails only toward p = 2 and toward very large p, the two places
where the split itself runs out. Numerical, apart from the identity.**

![Meeting at the complex corner](figures/fig42-lee-yang-corner-meet.png)

*Figure 42.* The farthest the dot gets from the centre, past the first half-turn, against p (a = p). Blue: paths meeting
at infinity (the straight split). Green: paths meeting at the complex corner. Orange: the corrected Gamma centre. Below
the line the split works.

- *A first miss, kept.* Bending a path while its ends stay put changes nothing (Cauchy's theorem): the straight paths and
  any bent ones up to i∞ give the same two pieces. What sets the split is the meeting point.
- *The meeting point.* The low points of the weight are its zeros. Besides 0 and 1 these are the complex corners
  w = e^(2πij/p), where 1 − z^p = 0. For p > 2 the first one sits above the real line. Along the ray from 0 to w, z^p is
  real, and g(wt)·w = g(t) because w^p = 1: the weight doesn't change under a 1/p turn. So the corner's piece is the same
  function at a turned argument, exactly:
  F_g(s) = F_g(ws) + J(s), with J the integral from w to 1. The dot test becomes |F_g(ws)| < |J(s)|
  ([`rotate_split.py`](rotate_split.py), R1 checks the identity to 2·10⁻¹⁶).
- *Numbers* (R2, past the first half-turn, which is proved separately): 0.81 at p = 2.2, 0.31 at 2.5, 0.17 to 0.22 from
  3 to 6, 0.33 at 10, 0.79 at 20; 0.19 and 0.14 at a = 2. It fails at 2.1 (1.69) and 30 (1.29).
- *Why it fails at the two ends, and why those are named.* As p → 2 the 1/p turn becomes a half-turn: w → −1 lands on
  the real line, and at p = 2 the split reduces to real and imaginary parts, so the "rest" vanishes at the real zeros.
  As p → ∞ the turn shrinks to nothing (w → 1) and the triangle 0, 1, w collapses. Each end already has a working
  centre: below and just above p = 2 the straight split (no complex corner above the line for p < 2), and for large p
  the Gamma centre, which is the p = ∞ shape. p = 2 itself is proved (even p).
- *Where this leaves the global rule.* Three splits, each tied to where the complex corner sits (below the line,
  above it, merging into 1). The failures now all have named causes, but the hand-offs still happen in overlap zones
  (about 2.1 to 2.7, and from about 2.5 up), not at single named points. Whether that counts as regions with a nameable
  change of shape is the maintainer's call.
- *Known vs new.* Rotating a contour by a root of unity is classical; using the weight's 1/p-turn symmetry to write the
  corner's piece as the same transform at ws is a short computation we haven't seen for this integral (unsure).

**Three regions, set by the corner (Dec 10, afternoon).** Do three regions that each end where the complex
corner moves count under the global-proof rule? They do, since each boundary is a nameable change in shape. **Short answer: the edges are now set by where the corner sits, an eighth of a turn either side of straight up,
and the middle region's proof is down to one lower bound. The corner's piece is bounded by hand; what's left there is
a lower bound for the far piece J.**

![Where the corner sits](figures/fig43-lee-yang-regions.png)

*Figure 43.* The complex corner e^(2πi/p) on the unit circle. It turns from the negative side toward 1 as p grows.
Each sector uses its own split.

- *The edges.* Near the negative side, the corner leaning past 3/8 of a turn (p ≤ 8/3, and p ≤ 2 with no corner above
  the line): the straight split. Middle, the corner within 1/8 of a turn of straight up (8/3 ≤ p ≤ 8): meet at the
  corner. Near 1, the corner within 1/8 of a turn of the real line (p ≥ 8): the Gamma centre, already certified for
  8 ≤ p ≤ 50. The first half-turn (s ≤ π) is proved for every p, so the dot tests only need s ≥ π.
- *Step 1 of the middle region, proved.* |F_g(ws)| ≤ L(s) = ∫₀¹ g(t)e^(−st·sin(2π/p)) dt, because |e^(iswt)| = e^(−st·sin(2π/p)).
  L is real, positive and falls with s, and it loses almost nothing inside the middle region: L/|J| stays at or below
  about 0.5 across it ([`middle_region.py`](middle_region.py), M2). Both splits still work at the shared edge p = 8/3 (M3).
- *Why that edge.* Far out, the hand bound gives up a factor sin(2π/p)^p, so L/|J| tends to p^(1−p)/sin(2π/p)^p, which
  passes 1 near p = 2.5 (the corner at 144°). The 3/8-turn edge (135°) sits inside where both splits work.
- *What's left.* (1) A lower bound for |J(s)|, the piece from the corner to x = 1, for 8/3 ≤ p ≤ 8 and s ≥ π. That
  finishes the middle region. (2) The same kind of bounds for the straight split near the negative side. (3) The Gamma
  centre past p = 50 (the large-p work above). (4) Real-line bounds give no zeros on the line; the step to the half-plane
  can go by raising a from Pólya's case a ≤ 1, with the race guarding zeros coming in from far away.

**The far piece's middle stretch (Dec 10, evening).** Asked to prove the last step of the middle region, a lower
bound on the far piece J, a grid in s was ruled out, and the search went on for one argument, first by running
our own moves. **Short answer: not closed yet. The ends of the stretch have single arguments, the middle doesn't, and
the one move that would cover it all ("tilt") can't be used on this split, because the far piece's weight twists.**

![The far piece and its far-end formula](figures/fig44-lee-yang-far-stretch.png)

*Figure 44.* The far piece (solid) against its far-end formula Γ(a+1)(p/s)^a (dashed), a = p. Up to s = π the first
half-turn covers it. The formula, with an error bound, takes over only from about s = 10 (p = 8/3), 50 (p = 4) or a
few hundred (p = 8), because its error is about a²p/(2s). In between, the far piece bends smoothly, with nothing to
name.

- *Our moves, by hand.* The `try_moves` tactic can't take this goal (core Lean has no integrals), so each move's idea
  was tried by hand, in its order. Most moves rewrite chains of the operation and don't touch an integral bound. Lift
  and setting the stretch aside are how the dot test and the corner bound were built. Turn and push (rewriting in
  x^p) give back the corner identity. Hull is the first half-turn again (to about s = 10 at p = 8). Zoom (s/p) still
  leaves a stretch that grows with p. Descent (rule out a first failure) needs the far piece's slope at the failure,
  which needs the far piece. Steepest-descent paths change shape with s.
- *Bound by peak, the near miss.* For a single argument it would be enough that L/|J| is never largest inside the
  stretch: then its two ends decide. Among the cases tried it is largest at an end except at the edge p = 8/3, a ≈ 2.17,
  where it peaks at s ≈ 8.5 ([`far_stretch.py`](far_stretch.py), S1). No shape reason was found: log L curves up in s
  (proved: L is an average of a positive weight), but log|J| curves down only in log s, not in s, and the ratio's log
  isn't curved one way in s, log s or √s.
- *Tilt, a candidate move (0 uses).* Two averages of positive weights, both tilted by the same e^(−st), have a ratio
  that only moves one way as s grows, if the weights' own ratio does (a classical one-line fact, Chebyshev's sum
  inequality in integral form). That would cover every s at once. The next try was a split where both
  pieces are such averages, and, if one exists, to make it the whole proof for every p. *It doesn't exist for this far
  piece:* by parts, J = is·K with K = ∫ from ω to 1 of (1 − z^p)^a e^(isz) dz, and an average of a positive weight is
  always log-convex, but |K| is not log-convex for p = 3 and 4, also past s = π (up to about s = 6) (S2; it is for
  p = 6 and 8). The reason underneath: the only paths along which the wave e^(isz) doesn't turn are straight up, and
  along any straight-up line the weight g twists (that twist made the false zeros in Figure 41). A smaller positive
  floor under |J| isn't ruled out, but proving one is the original problem again.
- *Known vs new.* Log-convexity of Laplace transforms of positive weights and the tilted-ratio fact are classical;
  the no-go for this split is ours (numerical).

**The low road (Dec 11, early morning).** After the new approach was picked, Both were to be proved: the half-turn
bound on the other side, and here the Gamma centre's miss under 1 for every s. **Short answer: following the true
lowest path through the saddle makes nothing cancel at middle s (absolute values inside the integral lose at most 6%),
and the size-only bound is under 1 there from p = 3 up. At large s that path runs off toward x = i∞, and stopping it at
the unit circle puts the flat leg at too shallow an angle: the bound reaches about 100 at s = 40. The Dec 10 ray, turned
flat at Im u = −πp/2, already handles large s, so it stays the path for the proof.**
- *Centre.* m̂·e^(isg(M)) with M = ψ(1 + a + is) − ψ(1 + is), the exact mean of u (the same first-order term the Dec 10
  chain uses). Its true miss, max over s: 0.57 (p = 8/3), 0.48 (3), 0.31 (4), 0.12 (8), 0.041 (23), 0.019 (50), about
  1/p, against 0.88, 0.77, 0.54, 0.24 for the saddle-point form.
- *Path.* Steepest descent of the integrand through its saddle, from u = 0 until it runs out to the right or meets the
  edge Re u = 0 (|x| = 1); then flat to the right. When it meets the edge at a corner (x = w^k) the flat leg's weight is
  positive. At middle s it meets a corner: the k-th corner for smaller s as p grows (up to the 6th at p = 23).
- *Numbers at middle s* (earlier run, s ≤ 3 for p ≤ 4 and s ≤ 12 for p ≥ 8, a = p): mass ratio ≤ 1.06; size-only
  bound 1.12 (p = 8/3), 0.83 (3), 0.54 (4), 0.31 (8), 0.24 (12), 0.17 (23), 0.11 (50); 0.94 at p = 3 with a = 2.
- *Miss, kept.* That earlier run skipped the s where the traced path failed, without saying so; those were the large s.
  There the path leaves the disc between x = 1 and the first corner, and a flat leg at that height approaches x = 0 at a
  small angle, where e^(iSx) barely decays: [`low_road.py`](low_road.py) fails at s = 40 for every p it reached
  (8/3 to 4). The good angle at x = 0 is straight up, Im u = −πp/2, which is where the Dec 10 ray turns flat.
- *What it means for the plan.* The proof keeps the Dec 10 ray and chain. Its size-only bound is 0.59 at p = 4, so there
  is room; the work is to tighten the chain's one-step bounds so the joined total closes from p = 4 instead of p = 8
  (quadrature) or p = 300 (one formula). The half-turn bound covers 1 < p ≤ 4.

**The Kummer leash (Dec 11).** After the Mathlib side gained Rouché's theorem (page 9.1.4, `ArgPrinciple.lean`),
Next: check whether the real transform stays close to a Kummer model, the comparison whose
zero-freeness Lean already proves (`LeeYangWinding`, for any model t^(A−1)(1 − t)^(B−1) with B ≤ A). **Short answer:
one formula works across the whole open strip for every p tested from 1.01 to 20, numerically: keep B = a and choose
A so the two weights fall off at the same rate at the far end t = 1, A = 1 + (p − 1)(a + 1)/2. The same-a model
(A = p) fails, and the formula itself runs out between p = 23 and 25.**

![The Kummer leash](figures/fig45-lee-yang-kummer-leash.png)

*Figure 45.* Left: how far the real transform turns away from a Kummer model as w climbs the imaginary axis, at the
edge a = p. Dashed, the same-a model: at p = 8 it passes half a turn (off the leash). Solid, the slope-matched model:
it stays inside for p = 3, 8 and 20 and crosses the line at p = 25. Right: the slope-matched model's largest turn
against p; it crosses half a turn between p = 23 and 25.

- *What the test asks.* Rouché needs the ratio F/M to stay off the negative real axis on each circle (the leash
  |F − M| < |M| is one way to make sure). Both weights are real, so the ratio is real and positive on the real axis and
  its mirror image below; on the imaginary axis it must never turn half a turn. The Lean Rouché now takes exactly
  that hypothesis (`rouche_slit`, `no_zero_of_rouche_slit`, Mathlib build passed), with the leash form as a corollary.
- *The formula.* Near t = 1 the real weight is p^(a−1)(1 − t)^(a−1) times e^(−(p − 1)(a + 1)(1 − t)/2 + …), and the
  model is (1 − t)^(B−1) times e^(−(A − 1)(1 − t) + …). Matching the power gives B = a, matching the rate gives A, and
  B ≤ A holds for every a ≤ p, so the Lean theorem covers every model the formula picks. The largest turn on the axis
  is 0.04 to 0.12 for p up to 1.5, under 0.1 from p = 2 to 5, 0.15 at p = 8, 0.26 at p = 13 and 0.42 at p = 20, across the
  strip p − 1 < a ≤ p (the edge a = p is always the worst) ([`kummer_leash.py`](kummer_leash.py), K2).
- *Away from the axis and far out.* Round circles in the half-plane turn less than the axis does (K6). Far out on
  the axis a second method, each end's integral turned onto a vertical ray where e^(wt) decays without oscillating,
  agrees with the direct sums to 10⁻⁸ turn at Im w = 300 and 400 and carries the turn to Im w = 10⁷: it stays small
  and settles (K7). The corner points e^(2πik/p) add terms of size e^(−Im w·sin(2π/p)), dropped there.
- *Misses, kept.* (1) The same-a model passes half a turn at the edge from p = 5 (K1; the B10 miss again). (2) Matching
  the weights' mean and spread instead fails from p = 8 (K5). (3) A first refit at p = 30 let B drift to 21 and looked
  fine on Im w ≤ 400, but with B ≠ a the ratio behaves like w^(B−a) far out and turns (a − B)/4 turns, so B must stay
  at a. (4) The formula itself crosses half a turn between p = 23 and 25 (K3). A refit of A alone still works at
  p = 25 (A = 250, 0.80 of the formula, 0.29 turn, K4), so a Kummer model isn't ruled out there; the formula is.
- *Where this leaves Lee–Yang.* The route "slope-matched Kummer model, Lean-proved zero-free, plus the Lean Rouché"
  would cover 1 < p ≤ 20 in one formula, including the stretch 1 < p < 1.1 that nothing else covered then (closed on paper on Dec 22 by another route, section N3, "The rule for 1 < p ≤ 4/3" and the strip after it). The open
  step is proving the half-turn bound; here it is floating point only. Past p ≈ 23 the Gamma comparison (B11,
  certified for 8 ≤ p ≤ 50) is the better partner, because its straightening follows the weight's shape where it
  actually sits (about log p/p from t = 1), while the formula only matches the slope at t = 1.
- *Toward the proof (Dec 11).* One piece is exact: the weight ratio h = c/m is monotone
  (falling for a > 1, rising for a < 1) and flat at t = 1, where it equals p^(a−1). In the variable x = log t,
  log((1 − t^p)/(1 − t)) is convex because sinh(z)/z increases, and that is the whole proof
  ([`kummer_disc.py`](kummer_disc.py), D1). With that centre the plain leash already holds: |F − p^(a−1) M| <
  p^(a−1) |M| along the axis for the whole strip up to p = 5, and fails from p = 5.5 (kept miss, D2). From p = 3
  its tightest point is w = 0, where the gap is an explicit ratio of Beta functions; below p = 3 it is in the middle
  of the axis or far out. The open piece is the same middle stretch of the axis that stopped the far-piece bound
  above. A natural place to hand over to the Gamma comparison is p = 4, where the first complex corner e^(2πi/p)
  reaches the strip and the real weight's transform gains a third end that the Kummer model never has.
- *The middle of the axis closes (Dec 11, later).* The stretch that stopped the plain leash for 1 < p < 4 closes
  when two bounds are put side by side, each named by what decides it. Near the start the averages decide: because
  the weight ratio is monotone, c − p^(a−1)m has one sign, so cutting the cosine's Taylor series after a plus term
  bounds |F − p^(a−1)M|² from above at every point, and cutting after a minus term bounds |M|² from below. Every
  coefficient is an exact sum of Beta functions, and to degree 80 the bound holds out to Im w = 14 for every (p, a)
  sampled, with the largest ratio 0.58 (at p = 3.99, a = p). Far out the two ends decide: for p < 4 the transform
  splits exactly into one piece from each end (no corner lies between the two rays), and the triangle inequality
  closes from Im w = 10.2 at worst out to 10⁴. The two overlap between 10.2 and 14, so the plain leash holds on the
  whole axis for every (p, a) sampled ([`kummer_window.py`](kummer_window.py), W1–W3). The start bound is exact
  arithmetic at each sampled point; the far bound is floating-point quadrature, so this is still numerical. Making
  it a proof needs the far bound certified (each end's piece is one ray integral) and the sampled (p, a) widened to
  every point of the strip.
- *Toward a hand proof below p = 4 (Dec 11, evening).* A hand proof was chosen over a computer certificate.
  First, a picture that makes the whole leash simpler: the Kummer weight is the model weight times one function,
  c = p^(a−1)·m·K^(a−1), with K(t) = sinh(p v)/(p sinh v) and v = ½ ln t. K is the same at t and 1/t, is 1 only at
  t = 1, and grows toward t = 0. In the usual notation (1 − t^p)/(1 − t) is the quantum integer [p]_t, and K is its
  balanced form divided by p (standard); what is ours is the reading that the slope-matched A is exactly the choice
  that makes c/m depend on t only through K. Three things follow. The leash now says: the model's own complex
  average of K^(a−1) stays within 1 of 1. The whole difference c − p^(a−1)m carries the factor K^(a−1) − 1, which
  vanishes at a = 1 and tends to zero as p → 1, so the thin margin we feared near p = 1 is not there in the
  difference. And at the far end K(1 + s) = 1 + (p² − 1)s²/24 + …, so the first-order term cancels (that is what
  slope matching does), which is why the 1 end of the difference is two powers of Im w smaller than the 1 end of M.
  With every end piece then bounded pointwise (absolute values inside each ray integral, so each piece is a plain
  one-variable integral), the far bound still holds from Im w = 11.75 at worst (p = 3.99, a = p), and the near bound
  with nine cosine terms (eight orders of exact Beta moments) reaches 14.05 there, so the two still meet at every p
  sampled, with at least 2.3 to spare ([`kummer_hand.py`](kummer_hand.py), H1–H5; figure 50). A miss, kept (H6): a
  second-order Taylor lower bound for the 1 end of M starts too late (15.25 at p = 3.99, 8.5 at p = 1.05). Near
  p = 1 the two ends of M nearly cancel (|M1| − |M0| is small), so the lower bound for M has to be sharp there; that
  is the next piece, along with turning each pointwise integral into a closed form and covering every (p, a), not
  just samples.

![Kummer weight as the model weight times K, and the two bounds meeting](figures/fig50-lee-yang-kummer-hand.png)

*The corner of the strip, p → 1 (Dec 11, late evening).* **Short answer: near p = 1 the two-end bound has an exact
limit, one function S1 of Im w alone, and it stays below 1: it starts near 0.43, climbs like 1 − 2/ln(Im w), and for
any fixed p it levels off at p^(1−p), just under 1.** Picture: near p = 1 both the error E and the gap |M1| − |M0|
between the two ends of M shrink, at the same rate (p − 1)²/2. The error carries (a − 1)·log K, and log K is
(p − 1)·(v coth v − 1) to first order; the gap is antisymmetric in the two exponents a and A (it is Φ(a, A) − Φ(A, a)
for one integral Φ), so it carries A − a. Dividing out the common factor leaves
S1(y) = 2y(|∫f e^(−yτ)|₀ + |∫f e^(−yτ)|₁)/(ln y + γ + G(y)), with f(v) = v coth v − 1 and
G(y) = ∫₀^∞ τe^(−yτ)/(1 + τ²) dτ, γ Euler's constant. Far out it is √((L − 2 + γ)² + π²/4)/(L + γ) with L = ln y.
This is the sharp lower bound for the model's transform near p = 1: |M1| − |M0| ≈ (A − a)(ln y + γ + G(y))/y, with the
next correction carrying (p − 1)·ln y ([`kummer_corner.py`](kummer_corner.py), KC1–KC4; figure 51). At p = 1.002 the exact
bound is within 0.0002 of S1 for 2 ≤ Im w ≤ 10⁴. With the absolute value inside the integrals S1 is still below 1
from Im w = 1 (0.92 there), and the near bound reaches about 2π at the corner, so the two still overlap. The far end
is where the plain leash is tightest here: its margin is about (p − 1)², but it never closes. Known vs new: Watson's
lemma and the antisymmetry are standard; the corner function S1 and its reading are ours, checked in floating point.

![At the corner the two-end bound climbs toward 1 but stays below it](figures/fig51-lee-yang-kummer-corner.png)

**The chain closes from p = 4 (Dec 11).** p = 4 was picked as the handover (the Kummer leash below it, the
Gamma comparison above it) and said "Tighten it" to making the Dec 10 chain reach that far. **Short answer: moving the
chain's centre from the saddle to the exact average of u closes it from p = 3.81 up, with 0.96 at p = 4 against 1.75
before; numerical, like the Dec 10 chain.**

![The chain around the exact average](figures/fig46-lee-yang-chain-mean.png)

*Figure 46.* The worst chain total over s at the edge a = p, against p. Grey, the Dec 10 chain (centre at the
saddle): it needs p ≥ 8. Blue, the Dec 11 chain (centre at the exact average): under 1 from about p = 3.8, so it
meets the Kummer leash's range (shaded) with a little overlap.

- *Where the old chain lost.* At p = 4 the Dec 10 total was 1.75, and 1.28 of it came from the stretch past the
  saddle window, where the second-order bound was built around the saddle point u*. Tightening only the weight
  bounds there gave 1.59 (kept miss).
- *The change.* Use the exact average ū = ψ(1 + a + is) − ψ(1 + is), the mean of u under the weight, as the centre.
  The first-order term then averages to zero exactly, so the chain's first link x₁ is gone, and the second-order
  bound is re-centred on ū: |X| ≤ s|t² − R²|/(2p) + s|g(u*) − g(ū)|, |X − X'| ≤ s|u − ū|²/(2p), and Re X is shifted
  by −s Im(g(u*) − g(ū)). Each is one line on paper (the triangle inequality and |g''| ≤ 1/p on Re w ≥ 0), and each
  is checked pointwise ([`gamma_chain_mean.py`](gamma_chain_mean.py), M1). The path (the Dec 10 ray with its flat
  turn) and every other piece are the same.
- *What it gives.* The worst total over s is 0.96 at p = 4, 0.80 at p = 5, 0.69 at p = 6, 0.55 at p = 8, 0.25 at
  p = 20 and 0.0019 at p = 10⁴ (M2, edge a = p; the shapes a = p − ½ and a = p − 1 are lower). The worst s is
  about 2 at small p. Below 4 it stops: 1.002 at p = 3.8 and 1.07 at p = 3.5 (M3). The size-only bound along the
  same ray with this centre is 0.33 at p = 4, so there is still about 3x of room left in the bounds, not in the path.
- *One argument, no case split.* The same formula runs for every p ≥ 4 and every s; nothing is split by range.
- *Exact at single points.* For a certificate the one-step bounds aren't needed: the
  remainder Φ̂ − m̂e^Z is one explicit integral along the path, ∫ μ e^(−isu) e^Z (e^X − 1 − X') du, and its size can be
  summed directly in ball arithmetic (Arb), cell by cell, with an explicit tail. That gives a certified 0.33 at
  p = 4, s = 2.2 (the chain gave 0.96 there), 0.25 at p = 5, 0.15 at p = 8 and 0.0014 at p = 10⁵, at 16 sample points
  ([`gamma_chain_exact.py`](gamma_chain_exact.py)). So exact rounding costs nothing and the margin at p = 4 is about
  3x. Two fixes on the way: at very large p, g(u) has to be written as λu²·φ₂(λu) with λ = 1/p, or the subtraction
  inside it blows up the balls (a first run gave 423 at p = 10⁵, kept as a miss); and the flat turn is moved up to
  Im u = −2π, which works for every p. Still open: covering every s and every p, not just sample points.
- *Toward a hand proof.* Three one-line steps take the exact remainder to
  a bound built from just two weights along the path: the Gamma ratio's own integrand |μ e^(−isu)| and the real
  integrand |μ e^(−isu) e^X|. Step 1 is the contour identity above. Step 2 is Taylor's theorem twice:
  |X − X'| ≤ s|v|²/(2p) and |e^X − 1 − X| ≤ ½|X|² max(1, |e^X|) with |X| ≤ s|v|·min(2, G + |v|/(2p)), where
  v = u − ū and G = |g'(ū)| (from |g'| ≤ 2 and |g''| ≤ 1/p on Re w ≥ 0). Step 3 is the crude
  |e^X − 1 − X'| ≤ |e^X| + 1 + sG|v| for far out, keeping the smaller of the two at each point. With nothing else
  lost, the worst over s is 0.54 at p = 4, 0.42 at p = 5, 0.26 at p = 8 and 0.09 at p = 20, against 0.33 for the
  exact remainder ([`hand_skeleton.py`](hand_skeleton.py), floating point). Neither step alone works: Taylor alone
  reaches 6.3 at p = 4 (it overcounts far out, where |X| is large), the crude bound alone about 2.6. One fact
  points to the next step: along this path each weight's absolute integral is within 1.00 to 1.33 of the true one,
  so the path nearly follows both integrands' steepest descent and almost nothing cancels. The open step is
  bounding the two weights' moments along the path by hand, with a factor of about 1.8 to spare at p = 4.
- *Back on the hand proof (after "start working back on those hand proofs").* Three things came out. (1) A label
  fix: every number in this section, the certificates' included, measures the remainder against the centre's own
  size, |Φ̂ − m̂e^Z| / |m̂e^Z|, which is what the zero count needs; the scripts' headers said |m̂|, which is smaller by
  the factor |e^Z| (about 1.4 at p = 4, s = 2.2), and are corrected. The numbers stand: the true value there is 0.313,
  under the certified 0.33. (2) A better centre with no path at all: Φ̂/m̂ is exactly the average of e^(isg(u))
  over the Gamma ratio's own weight, so take the exponential of the average, m̂·e^(is E[g]), where
  E[g] = p(f(is + 1/p)/f(is) − 1) + ū is a ratio of Gamma functions. Against the true Φ̂, the worst remainder over s
  falls from 0.31 to 0.21 at p = 4, 0.12 to 0.07 at p = 8 and 0.047 to 0.025 at p = 20
  ([`gamma_mean_phase.py`](gamma_mean_phase.py), floating point, s ≤ 12; Figure 47). (3) Two misses on the open step. Along
  the straight path through the saddle, the absolute second moment is within 11% of its exact value at p = 4, but
  that match drifts as p grows (1.2 at p = 8, 1.9 at p = 100, 4.3 at p = 10⁴): once the weight's peak is sharp, the
  straight path crosses it at the wrong angle (its phase spreads up to 180°). The room grows faster (the true
  remainder falls like 1/p), so nothing fails, but a one-line hand inequality has to cover the drift. The first try,
  |1 − e^(−u)| ≤ (1 − e^(−x))·(a sine factor) with a Beta integral on the real line, is valid but off by a factor
  of 10¹⁰⁰ or more, because tilting the path multiplies q factors that are each a little over 1; the second, a
  straight path in the Beta variable v = e^(−u), misses that the steepest path spirals into v = 0. Both kept.
- *The skeleton around the new centre.* Around m̂·e^(is E[g]) the remainder is
  one integral of e^W − 1 − W with W = is(g(u) − E[g]), whose mean is zero exactly, so only two one-line bounds
  are needed: Taylor, ½|W|² max(1, |e^W|), and the crude |e^W| + 1 + |W|, keeping the smaller at each point.
  The path now crosses the peak at its steepest angle, half of −(arg(1 + is) + arg(a + is)), instead of along the
  straight ray. That fixes the drift: the absolute weight along the path is at most 1.03 times the Gamma ratio's
  size at every p from 4 to 10⁴, so almost nothing cancels anywhere. The worst kept bound over s is 0.36 at p = 4
  (0.31 at a = p − ½, 0.27 at a = p − 1), 0.26 at p = 5, 0.14 at p = 8, 0.037 at p = 20 and 3·10⁻⁵ at p = 10⁴,
  against 0.54 for the Dec 11 skeleton ([`gamma_steep_centre.py`](gamma_steep_centre.py), floating point). One
  argument for every p and s, no case split. The open step is unchanged in kind but easier: bound the weight's
  moments along this path by hand, now with almost 3x to spare at p = 4 and no drift to cover.

  ![The hand skeleton around the new centre](figures/fig48-lee-yang-steep-centre.png)

  *Figure 48.* The worst hand-skeleton bound over s against p: the first skeleton (grey) and the one around the
  average-of-the-phase centre with the steepest crossing (blue); the dashed line is the limit of 1.
- *The bell-curve comparison (after "go on to the last step").* The weight's size along the path is now replaced
  by explicit bounds, so only two clean statements are left to prove by hand ([`gamma_bell.py`](gamma_bell.py),
  floating point). (B1) The peak: e^(Re h(u*))·√(2π/|h''(u*)|) ≤ |m̂|, a Stirling-type fact about the Beta function;
  the ratio runs from 0.92 (s near 0, where it is (1 − 1/a)^(a−1)·√(2π(a − 1)/a)) up toward 1 at large p and s.
  (B2) The bell: along the line through the saddle, Re[h(u* + td) − h(u*)] ≤ −τ²/(2(1 + βτ)) with τ = t√|h''(u*)|
  and one β = 0.62 for every p ≥ 4 and s. The change of h along the line has a closed form,
  q[log(1 + μ(1 − e^(−td))) − μtd] with μ = (1 + is)/q, so the statement depends on the one complex number μ; the
  needed β is 0.61 at q = 2 and falls to ½ as q grows, always worst on the real axis (s → 0), where it is a
  one-variable inequality. Far out, two one-line bounds take over (log|1 − e^(−u)| ≤ e^(−x), and the real
  integrand's own decay from sin(y/p) ≥ 0). With all of these in place of the true weight the skeleton totals 0.45
  at p = 4 (0.31 at a = p − 1), 0.35 at p = 5, 0.24 at p = 8, 0.13 at p = 20 and 0.04 at p = 100 (B3). Still one
  argument: the bell near the peak and the exponential tail far out are the one change of shape, and the bound
  takes the smaller of the two at each point. The short real segment and the flat leg past depth 2π still use the
  true weight (0.016 of the 0.45 at p = 4); they need the same one-line tail bounds.

  ![The weight under the bell and the tail bound](figures/fig49-lee-yang-bell.png)

  *Figure 49.* Along the path past the peak at p = 4, s = 3 (log scale): the weight (black) stays under the bell
  bound (blue dashes) near the peak and under the one-line tail bound (orange dots) far out; the skeleton uses the
  smaller of the two at each point.
- *Proving the bell statement: two misses, one root cause.* (1) Bounding the bend of the weight along the line
  (its second derivative) fails: near the end of the backward leg the line runs past the weight's zero at u = 0,
  where log|u| bends the wrong way, so the bend is unbounded there even though the bell statement itself holds.
  (2) The real axis is the worst case for the one number β, but not point by point: on the backward leg the real
  weight drops to zero much faster than any complex one, so a comparison with the real axis can't carry the proof.
  Root cause: a straight line is only tangent to the steepest path, so the fall along it mixes in the complex
  number μ in two ways at once. Along the exact steepest path the fall is a bell by definition, and what is left is
  how much the path stretches; that is the classical saddle-point method with explicit error bounds (Olver,
  *Asymptotics and Special Functions*, ch. 4; Boyd 1994 for the Gamma function), known math.
- *On the exact steepest path (Dec 11, evening).* Following the steepest path itself, the weight falls exactly
  as a bell, peak · e^(−σ²/2), so the bell statement (B2) is no longer needed. The path runs from the end point
  u = 0 back through the peak and on until it is 2π deep, then flat to the right. The only new thing to bound is how
  much the path stretches, j(σ). Tested on every p and s: going back toward 0 it only shrinks (j ≤ 1), and going
  forward it grows at most like a straight line, j ≤ 1 + √(1 + 1/q)·σ, whose slope is exactly the path's far-out
  speed at s = 0 (there the weight is e^(−u), so σ²/2 ≈ u). With those two bounds and the peak statement (B1) the
  skeleton totals 0.63 at p = 4 (0.44 at a = p − 1), 0.47 at p = 5, 0.25 at p = 8, 0.07 at p = 20 and 0.01 at
  p = 100, all under 1, one argument for every p ≥ 4 and every s ([`gamma_steep_path.py`](gamma_steep_path.py),
  [output](gamma_steep_path_output.txt)). Miss on the way: the path left to itself dives ever deeper below the axis
  at large s, where the phase e^(isg) grows back (total 11,000 at p = 4); stopping it at depth 2π, the same depth as
  before, fixes that. Left to prove by hand: the peak statement (B1) and the two stretch bounds; the method is
  classical (Olver ch. 4, Boyd 1994), the constants are ours to check.
  ![The stretch of the steepest path at p = 4](figures/fig52-lee-yang-steep-stretch.png)

  *Figure 52.* How much the exact steepest path stretches at p = 4, for s = 0.1, 2.25 (the worst s) and 20. Left of
  0 (dashes) the path runs back toward u = 0 and only shrinks, under the bound 1; right of 0 it grows, under the
  dotted line 1 + 1.15σ.
- *The peak statement, proved by hand (Dec 16).* The peak statement (B1) says the saddle estimate of the Gamma ratio
  m̂ = Γ(a)Γ(1 + is)/Γ(1 + a + is) never exceeds its true size. First step, exact: the gap between the two (in logs)
  is μ(q) + Re μ(1 + is) − Re μ(a + is), where μ is Binet's function, the remainder in Stirling's formula for Γ(z).
  So the peak statement is a statement about Stirling remainders. Second step: with Binet's formula
  μ(z) = ∫ k(t) e^(−zt) dt, whose kernel k is positive, and a = q + 1, the gap splits into two areas:
  ∫ k(t) e^(−qt)(1 − e^(−t) cos st) dt, which is ≥ 0 point by point, and ∫ k(t) e^(−t) cos st dt, which is ≥ 0 by
  Pólya's rule (a falling, convex curve has a cosine area ≥ 0: integrate by parts twice; the whole-step form is in Lean on page
  [9.2.5.4.55](../../9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_55__falling-convex-weights/README.md)). The convexity comes from
  the partial fractions k(t) = Σ 2/(t² + (2πn)²): each term times e^(−t) is convex because 2/(2πn)² < 1. So the peak
  statement holds for every a > 1 and every s, one argument, no regions ([`gamma_peak.py`](gamma_peak.py) checks each
  step, [output](gamma_peak_output.txt)). Every piece is classical (Binet's formula, DLMF 5.9.1; the partial
  fractions of coth, DLMF 4.36.3; Pólya's criterion); putting them together for this bound is ours, and whether the
  bound is already in print we don't know. Miss on the way: the plan on the ladder ([LEE-YANG-BOUNDS.md](../../../docs/LEE-YANG-BOUNDS.md))
  was Stirling with Robbins' remainder at whole numbers, but the peak needs Γ at complex points, where Robbins' bound
  doesn't reach; the constant C = log √(2π) from that ladder is still used.
  ![The peak statement at p = 4 as two pieces that stay above zero](figures/fig56-lee-yang-peak-proof.png)

  *Figure 56.* At p = 4, the peak gap (black) against s, and the two pieces it splits into: piece 1 (blue dashes) is
  above zero point by point, piece 2 (orange dots) by Pólya's rule. Their sum never touches zero; the closest is about
  0.023, near s = 3.
- *Is the split at p = 4 natural? (Dec 16, after an outside review.)* An outside review (Dec 15) said no:
  nothing changes shape at p = 4, and the single Hermite–Biehler inequality (N3, `LeeYangHB`) is the global route. It
  is right about 4. Both halves already prove that one inequality, the same way: the slope transform has no zeros on
  one side of the line, by comparing it with a function known to have none (the Gamma ratio here, the Kummer model
  below 4). The 4 is only where the two comparisons were handed over. Tested downward, the steepest-path bound
  ([`gamma_steep_path.py`](gamma_steep_path.py), [output](gamma_steep_path_output.txt)) stays under 1 down to p = 3
  (0.96), fails at 2.5 (1.43) and blows up near 2 (6.2 at p = 2.2), all through the flat far leg, where the phase
  e^(isg) grows back. That is the change of shape named on Dec 10 ("Meeting at the complex corner"): as p → 2 the
  1/p turn of the far end becomes a half-turn, and the depth-2π cut needs p ≥ 2. So the natural seam is p = 2, which
  is itself Pólya's even case, not p = 4. Pushing the Gamma comparison down to 2 needs a better far leg, not a better
  middle. The review also pointed to Cho and Park (arXiv 2110.01885), on the beta density t^(β−1)(1 − t)^(α−1). From
  a reading of their Theorem 8.2 (not the whole paper): they locate the positive real zeros of its cosine and sine
  transforms, one per interval, for α ≤ 1 (cosine) or α ≤ 2 (sine). With β = p and α = a that is the Kummer model
  weight only at a ≤ 2, and it is a statement about zeros on the real line, while `LeeYangWinding` proves the model
  transform has no zeros in a half-plane for every a ≤ p. Related, not the same; nothing here claims either as new.
  ![The average-of-the-phase centre](figures/fig47-lee-yang-mean-phase.png)

  *Figure 47.* The worst true remainder over s against p, for the Dec 11 centre (grey) and the average-of-the-phase
  centre (blue); the dashed line is the limit of 1.
- *The p = 2 wall was the far leg's, not the comparison's (Dec 16).* The far leg ran flat at depth 2π, which in
  x = e^(−u/p) is the ray at angle 2π/p into the far end x = 0; as p → 2 that ray turns toward the negative axis,
  where e^(isx) stops decaying, so taking absolute values there threw away all the cancelling. Running the flat leg
  at depth pπ/2 instead (the ray at angle π/2, the far end's own steepest direction; capped at 2π for p > 4, where
  the first branch point sits) changes nothing for p ≥ 4 and brings the hand-provable bound at p = 2 from 704 to
  1.13 (1.08 at p = 2.2, 1.00 at p = 2.5, 0.87 at p = 3), with the same stretch majorants, still never exceeded
  ([`gamma_steep_path.py`](gamma_steep_path.py), [output](gamma_steep_path_output.txt)). Measured with no bounds at
  all ([`gamma_far_end.py`](gamma_far_end.py), [output](gamma_far_end_output.txt)), the slope transform stays within
  distance 1 of the Gamma centre for every p down to about 1.15 at a = p (0.66 at p = 2, 0.88 at p = 1.5, 0.98 at
  p = 1.2; 1.001 at p = 1.1, a hair over), and with room to spare for a < p (0.22 at p = 2, a = 1). For large s the
  distance settles at exactly p^(1−p): the far end, where the weight starts like p x^(p−1), contributes
  pΓ(p)(−isp)^(−p)e^(−isp) (Watson's lemma, known), against the centre's Γ(p)(is)^(−p). That share is below 1 for
  every p > 1 and reaches 1 only at p = 1, where 1 − x is straight and the two ends weigh the same. So the
  Gamma comparison is one argument for nearly every p, and the only change of shape it meets is p → 1, named in
  one sentence: the far end grows as heavy as the near end. The seam at 2 suggested this morning is gone. What
  keeps the hand bound over 1 below p = 2.5 is the bounding, not the truth: the stretch majorant 1 + √(1+1/q)σ
  (1.13 against 0.87 with the true stretch at p = 2) and the absolute value on the far leg, which counts the far
  end's whole share p^(1−p) with no cancelling. Misses kept: a tighter majorant √(1 + (1+1/q)σ²) was tried and is
  exceeded by up to 15%, so it is wrong.
  ![The far leg moved](figures/fig57-lee-yang-far-leg.png)

  *Figure 57.* Left: the hand bound at a = p with the flat leg at depth 2π (grey, Dec 11) and at depth pπ/2 (blue),
  and the true distance with no bounds (orange); it must stay under the dotted 1. Right: the true distance over s at
  four p, settling at p^(1−p) (dashed) once the far end takes over.
- *The stretch bounds proved, and the cut moved to the half-turn (Dec 16, later; worked out with one AI model and
  checked step by step with another the same night).* Both stretch majorants of the
  steepest path are now proved on paper, for every a > 1 and every s. Not yet reviewed by a person and not in Lean.
  Besides the check along the traced path below, both lemmas were tested as plain inequalities on their regions at
  20,000 random points off the path ([`gamma_stretch_lemmas.py`](gamma_stretch_lemmas.py),
  [output](gamma_stretch_lemmas_output.txt): largest ratios 0.99987 and 0.99975, need ≤ 1). The method is the classical one, with the
  exponent as the variable and the Jacobian bounded (Olver, *Asymptotics and Special Functions*, ch. 4; Boyd 1994):
  known mathematics. What is worked out here is this integrand.
  Look at the path from the saddle, through the landscape's own slope: put v = h′(u)/(a + is). In terms of
  w = e^(−u) and w* = 1/λ, λ = e^(u*) = (a + is)/(1 + is), this is v = (w − w*)/(1 − w). The saddle is v = 0, the near end
  x = 1 is v = ∞, the far end x = 0 is v = −1/λ. Then the drop below the saddle is

      σ²/(2q) = Ψ(v) = [λ log(1 + v) − log(1 + λv)]/(λ − 1) = λv² ∫₀¹ r dr / ((1 + rv)(1 + λrv)),

  an area along the straight chord from the saddle, and the stretch is exactly

      j = σ/(√(qL)·|v|),   L = |λ|,   so   j² = | ∫₀¹ 2r dr / ((1 + rv)(1 + λrv)) |.

  **Going back, j ≤ 1.** The back leg stays in the wedge Re v ≥ 0, Re λv ≥ 0, because Im Ψ is above 0 on one edge
  of the wedge and below 0 on the other (count the angles of the three factors), and the leg is a curve where
  Im Ψ = 0. In the wedge both 1 + rv and 1 + λrv have size at least 1, and an average of things of size at most 1
  has size at most 1.
  **Going forward, j ≤ J(σ) ≤ 1 + √(L/q)·σ ≤ 1 + √(1 + 1/q)·σ, down to depth π.** Here J is the stretch of the real
  path with the same L: J(σ) = σ/(√(qL)·X), where 2q·Ψ_L(−X) = σ² and Ψ_L is Ψ with λ replaced by L. The proof is
  the triangle inequality on the chord, |1 + λrv| ≥ 1 − rL|v| and |1 + rv| ≥ 1 − r|v|: a complex chord drops no
  more than the real chord of the same length. √(L/q) is the path's far-out speed at this s, and it is at most the
  old slope √(1 + 1/q), its value at s = 0. The chord formula needs the forward leg to stay in the box
  Re u > 0, −π < Im u < 0, which it does: on the top edge the descent points down (its vertical part is −s), on the
  left edge it points right (its level part is 1 + q/2), and both legs cannot end at the near end.
  **Miss kept: past the half-turn the forward bound is false.** Each turn of the path about the far end adds exactly
  2πs/q to the drop, the chord from the saddle no longer sees it, and the true stretch exceeds J by 0.7% to 1.6%
  between depth π and 2π at p = 4, 8, 20. So the flat leg now starts at depth D = min(pπ/2, π): the far end's own
  steepest ray, or the half-turn about the far end, whichever comes first. The two meet at p = 2, where squaring
  turns a quarter-turn into a half-turn. For p ≥ 4 the bound barely moves.
  Checked on 574 parameter sets, p from 1.03 to 2000 ([`gamma_stretch_check.py`](gamma_stretch_check.py), [output](gamma_stretch_check_output.txt)): the chord formula to
  7·10⁻⁷, the closed form of j to 5·10⁻¹³, the wedge with cosine at least 0.164, and j never above J.
  ![The path seen from the saddle](figures/fig58-lee-yang-stretch-sector.png)

  *Figure 58.* The steepest path in the slope variable v at p = a = 2, for s = 1 and s = 4. The back leg (blue)
  stays inside the shaded wedge. The forward leg (orange) heads for the far end v = −1/λ, between the two branch
  points (crosses). The dashed line is the chord the proof integrates along.
  ![The stretch and its majorants](figures/fig59-lee-yang-stretch-majorants.png)

  *Figure 59.* The true stretch (blue) against the proved majorant (orange): 1 going back, the real path's stretch J
  going forward. Dashed green: the line tested on Dec 11. Dotted: the half-turn. Past it the blue curve rises above
  the orange one, which is why the path is cut there.

- *The bound is under 1 from p ≈ 1.35 (Dec 16, later).* With the proved stretch J in place of the line, the cut at
  the half-turn, and Taylor's theorem with its integral remainder, |e^W − 1 − W| ≤ |W|²·(e^r − 1 − r)/r² with
  r = Re W, in place of ½|W|²·max(1, e^r), the skeleton's worst value over s at a = p is 0.989 at p = 1.35, 0.937
  at 1.5, 0.736 at 2, 0.525 at 2.5, 0.405 at 3, 0.269 at 4, 0.103 at 8, 0.030 at 20 ([`gamma_hand_total.py`](gamma_hand_total.py), [output](gamma_hand_total_output.txt); 48 values of
  s from 0.05 to 1000, and 240 values near the crossing, which lies between p = 1.30 and 1.33). This morning's
  skeleton gave 1.14 at p = 2 and crossed 1 near p = 2.6. With the peak height replaced by its hand bound B1 the
  crossing is between 1.40 and 1.45. Far out in s the bound tends to the flat leg's share p^(1−p)/sin^p(D/p), under
  1 for every p > 1. **Still computed, not proved:** the path trace, |W| and Re W on the traced path, the sums, and
  the sampling of s. Every majorant in the skeleton is now proved; its value is not yet certified.
  The bound now sits almost on the floor for this path (the same sum with nothing rounded: 0.966 at p = 1.35), and
  that floor crosses 1 near p ≈ 1.2. So no bound that only adds sizes goes lower with this centre.
  Misses kept: a first "floor" used e^W − 1 in place of e^W − 1 − W and came out above the bound; the path tracer
  stops at σ = 40, short of the cut once s ≳ 250, which gave a false 0.526 at p = 2 before the trace was lengthened.
  ![The bound against p](figures/fig60-lee-yang-bound-vs-p.png)

  *Figure 60.* Worst value over s against p at a = p. Green: the skeleton of this morning. Yellow: with the proved
  stretch and the cut at the half-turn. Orange: with Taylor's integral remainder too. Dashed: the floor for this
  path. Blue: the true distance. Everything must stay under the line at 1.

- *Below p ≈ 1.15 the disc fails but the half-plane holds (Dec 16, later; numerical).* The finish of the proof needs
  F/centre to avoid 0 on the real axis in a way that carries into the half-plane. Staying in the disc
  |F/centre − 1| < 1 is one way; staying in the half-plane Re(F/centre) > 0 is weaker and serves as well
  (Phragmén–Lindelöf for the harmonic function Re(F/centre), under the same growth conditions as the disc version, not rechecked here). The slit form of Rouché already in Lean (`no_zero_of_rouche_slit`, ratio off the negative real axis) asks even less. Measured by quadrature at a = p
  ([`gamma_true_distance.py`](gamma_true_distance.py), [`gamma_fine_checks.py`](gamma_fine_checks.py), [output](gamma_fine_checks_output.txt)): the disc test fails below p ≈ 1.15 (largest distance 1.003 at p = 1.1,
  1.007 at p = 1.02), while Re(F/centre) stays above 0 at every p tried: 0.028 at p = 1.2, 0.0071 at 1.1, 0.0016 at
  1.05, 0.00005 at 1.02 (s from 0.5 to 80 in steps of 0.05). So the wall at 1.15 belongs to the disc, not to the Gamma centre. The margin shrinks like
  (p − 1)², as it must: at p = a = 1 the zeros of F sit on the real line. A hand proof here needs the far leg's
  angle as well as its size. Open.
  ![Disc against half-plane](figures/fig61-lee-yang-disc-vs-half-plane.png)

  *Figure 61.* F/centre at 120 values of s, for p = a = 1.1, 1.5 and 2. Dashed: the disc of the old test. Green
  line: the edge of the half-plane. At p = 1.1 the dots ride the disc's rim and step just outside it, and all stay
  right of the line.
- *The Gamma facts, rebuilt from whole numbers (Dec 16, later).* A fact taken as
  known may hide an assumption, so every Gamma fact the
  traditional proof uses is to be derived from the repo's whole-number work, in the proof language, or marked
  plainly as an assumption. Two finds:
  **The centre needs no Gamma function at all.** The centre is m̂ = B(1 + is, a) = ∫₀¹ t^(is)(1 − t)^(a−1) dt. One
  integration by parts gives the shift B(z, a) = (z + a)/z · B(z + 1, a), true at complex z. The same shift in the
  other slot, down to B(1, a) = 1/a, gives B(n, a) = (n − 1)!/(a(a + 1)⋯(a + n − 1)) at every whole n. Far out the
  helix t^(is) barely turns where the weight sits: its chord is shorter than its arc, |t^(is) − 1| ≤ s·|log t| ≤
  s(1 − t)/t, and the (1 − t)/t moment of B(n, a) is a/(n − 1). So

      m̂ = Π_(k=0)^(n−2) (1 + k + a + is)/(1 + k + is) · B(n, a) · (1 + e),   |e| ≤ s·a/(n − 1).

  Once n − 1 > s·a the last factor lies in a disc that misses 0, so the centre is never zero, and its size and
  turning come out of a finite product over whole numbers to any accuracy. Γ, Stirling and Γ(1/2) are not used. The
  bound is sharp: the true error is 0.995 of it at the worst of 35 points (a from 1.05 to 20, s from 0.1 to 100).
  The average E[g] in the centre's phase is a ratio of two such Betas plus the sum Σ_k [1/(z + k) − 1/(z + a + k)],
  the turning of the same product, so it needs nothing more (not yet run as a check).
  **Binet's function is Robbins' step summed.** The Stirling step at whole numbers, f(n) = (n + ½)·log(1 + 1/n) − 1
  (P0707), is an area, f(w) = ∫₀¹ (½ − x)/(w + x) dx, and that area makes sense at complex w. Summed, it is Binet's
  function: μ(z) = Σ_k f(z + k) = ∫₀^∞ (½ − {t})/(z + t) dt, the sawtooth against 1/(z + t). Writing
  1/(z + t) = ∫₀^∞ e^(−(z + t)y) dy and summing a geometric series gives Binet's formula with its kernel, the form the
  peak bound B1 uses. Matches log Γ minus Stirling to 30 digits at four complex points.
  **Miss kept: B1 does not hold term by term in that sum.** The k-th term
  f(q + k) + Re f(1 + k + is) − Re f(q + 1 + k + is) goes below 0 at 491 of 3,550 points, every one with q above 3.56
  (worst −0.0047 at q = 1000, s = 2.7, k = 0). The reason: Re f(1 + is) ≈ (1 − s²)/(12(1 + s²)²) is itself below 0
  for s > 1, and only the whole sum is positive. So the peak still goes through the paper proof's two remaining
  steps, which are now marked as assumptions until derived: Euler's partial fractions of coth, and Pólya's
  criterion (by parts twice, short).
  ([`gamma_from_whole_numbers.py`](gamma_from_whole_numbers.py), [output](gamma_from_whole_numbers_output.txt).)
  **Misses kept on the phase term W.** A first hand bound for the remainder e^W − 1 − W along the path used only
  the size of W, |e^W − 1 − W| ≤ e^|W| − 1 − |W|: it gave 2.10 at p = 1.5, 1.18 at p = 3 and 0.73 at p = 4, against
  0.27 with the true W, and no bound at all at p = 2 far out. It loses the decay, which sits in Re W, and the
  centring. A second try bounded Re W on its own, by sin(y/p) ≤ y/p and 1 − e^(−x/p) ≤ x/p: it explodes (above
  10³⁰⁰ at p ≤ 2 far out, 2.49 at p = 4). The real part has to be bounded through the integrand's whole size,
  e^(Re h + Re W) = |1 − e^(−u)|^q·e^(−x)·exp(−s·p·e^(−x/p)·sin(y/p))·e^(s·Im E[g])/|m̂| at u = x − iy, where the two
  exponents cancel, not one at a time. Open.

- *The path located by hand: a straight ray, bent (Dec 17).* The bound above (0.74 at p = 2, 0.27 at p = 4) still evaluates the phase term W on a traced path.
  To bound it by hand, every point of the path has to be located without tracing it. Two facts on the path are
  exact: its turning Im h stays at the saddle's value, and its height Re h falls by exactly σ²/2. Written out with
  u = x − iy and A = log(1 − e^(−u)), they are two straight-line relations bent by q·A:

      x = x* + [σ²/2 + q(ΔAr + s·ΔAi)]/(1 + s²),   y = y* + [s·σ²/2 + q(s·ΔAr − ΔAi)]/(1 + s²).

  With q = 0 the path is the straight ray of e^(−(1+is)u) (dashed in Figure 62). The bend is bounded by the size of
  e^(−u) alone: 1 − e^(−u) lies in the disc of radius e^(−x) about 1, so log(1 − e^(−x)) ≤ Ar ≤ log(1 + e^(−x)) and
  −asin(e^(−x)) ≤ Ai ≤ 0. Put together with the disc |u − u*| ≤ (1/√K)·∫(stretch majorant), this pins the path at each
  σ inside a small box. On a box, Re W rises in x and in y (so its largest value is at the far corner), |W| is its
  linear part at the box's corners plus a second-order Taylor term, and the whole integrand |e^(h+W)| has the
  explicit size (1 + e^(−x))^q·e^(−x)·exp(−s·p·e^(−x/p)·sin(y/p))·e^(s·Im E[g])/|m̂|.
  Result, worst over s at a = p: 1.12 at p = 1.5, 1.00 at 2, 0.83 at 2.5, 0.70 at 3, 0.51 at 4, 0.25 at 8,
  0.084 at 20 ([`gamma_bent_ray.py`](gamma_bent_ray.py), [output](gamma_bent_ray_output.txt)). It is the first bound
  with the path located by hand that stays under 1; the earlier tries exploded (above). It is about twice the
  traced-path bound, and it crosses 1 near p = 2 (first version; sharper boxes below).
  **The outward step, proved on paper (Dec 17, later).** The boxes need the forward leg to move outward (x and y
  never fall) and the back leg inward. Without that the boxes don't shrink at all: the bend's lower bound,
  log(1 − e^(−x)), runs to −∞ as x nears 0, and the totals were 2.3 at p = 1.35 and 3.9 at p = 2 (miss kept). The
  proof is a trap. Look at the path through ζ = 1/(e^u − 1), the bend's own slope A′(u). Then h′(u) = q·ζ − (1 + is),
  the saddle is the corner ζ* = (1 + is)/q, and x rises exactly when Re h′ < 0, y exactly when Im h′ < 0: the forward
  leg moves outward exactly while ζ stays in the quarter-plane below and left of the corner. The path moves by
  dζ/dσ = σ·ζ(1 + ζ)/h′. On the quarter-plane's upright wall this velocity's level part is
  −σ·Im ζ·(1 + 2/q)/|h′|, and on its flat wall the upright part is −σ·(s/q)(1 + 2·Re ζ)/|h′|. Both point back in
  wherever Im ζ > 0 and Re ζ > −½, and that is exactly the image of the box above (Re u > 0, 0 < y < π). The leg starts
  into the quarter-plane, so it can never leave. The back leg is trapped the same way in the opposite quarter-plane.
  Checked at 200,000 random wall points and on 360 traced paths (p from 1.05 to 100, s from 0.02 to 2000).
  **Miss kept:** a first try, "the level set Im h = Im h* meets each wall only at the saddle", is false (in the
  w = e^(−u) plane the walls are two circles through the near end and the saddle, and other branches of the level set
  cross the second one at small s near p = 1); the trap follows the leg itself instead.
  **Sharper boxes, down to p ≈ 1.33 (Dec 17, later).** Where was the bound losing? Not at the saddle, as first
  guessed: comparing the boxes with the traced path, the loss was mid-path (σ from 1 to 3), where the bend was bounded
  only through the box's distance from 0. Bounding it over the box itself fixes that. Two derivative signs place every
  extreme of log(1 − e^(−u)) over a box: with t = e^(−x), |1 − e^(−u)|² = (1 − t)² + 4t·sin²(y/2) rises with depth
  and is a parabola in t lowest at t = cos y, and the angle of 1 − e^(−u) grows with t and, in y, peaks where
  cos y = t (at asin t). So each extreme sits at a corner or at one named point. Each box also starts from the last
  one's near sides, since the trap makes the leg move one way. The boxes then shrink onto the path almost at once
  (Figure 62). Result, worst over s at a = p: 1.00 at p = 1.33, 0.95 at 1.5, 0.75 at 2, 0.55 at 2.5, 0.43 at 3,
  0.30 at 4, 0.13 at 8, 0.044 at 20 (computed, 31 sampled s per p). That matches the traced-path bound (0.74 at
  p = 2, 0.27 at p = 4): locating the path by hand now costs almost nothing. What is left is mostly the flat leg
  (0.79 of the 1.00 at p = 1.33), and that is not a loose step. It is the far end's own wave (the end x = 0 of the
  original integral), whose integrand keeps one phase along the flat leg, so its size is real; tilting the flat leg
  either way only made it larger (miss kept). How close is that to the truth? The true size max |F/C − 1|
  ([`gamma_true_distance.py`](gamma_true_distance.py)) is 0.96 at p = 1.3, 0.67 at p = 2 and 0.21 at p = 4, so the hand
  bound is within about 4% of it near p = 1.3, and the true size itself passes 1 near p ≈ 1.13: no size bound at all
  can go lower. So the size bound stops near p ≈ 1.3, and below that the angle form (Re(F/C) > 0, the half-plane)
  has to take over, as planned. Its true margin there is small (0.06 at p = 1.3, 0.014 at p = 1.1), because the far
  end's wave, of size p^(1−p) next to the centre's 1, turns all the way round as s grows.

  ![The path pinned by boxes](figures/fig62-lee-yang-bent-ray-boxes.png)

  *Figure 62.* The steepest path at p = a = 2 and s = 2.41, the worst s, traced (solid) with the hand boxes at nine
  values of σ on each leg. Dashed: the straight ray it would be with q = 0. With the bend bounded over each box, only
  the boxes nearest the saddle are visibly wide; further out they shrink onto the path.

- *Where this leaves Lee–Yang.* With the Kummer leash for 1 < p ≤ 4 and this chain for p ≥ 4, the two pieces
  cover every p numerically, meeting at p = 4 (where the first complex corner reaches the strip). Both still need
  their numerical steps made rigorous: here, the integrals of the explicit bounds (quadrature at sampled s) and
  Re ū > 0 (checked, not proved). The Dec 10 work already turned the chain's integrals into finite sums (p ≥ 50)
  and single formulas (p ≥ 300); doing the same around ū is the next step toward Lean.

  **Two circles, and the corner that beats them (Dec 17, later).** Since the far end's wave is what keeps the size
  bound from going lower, the next try moved it into the centre. Cut F exactly at its two ends (the split of
  [`ends_split.py`](ends_split.py)): F = Far + Near. Then F is not 0 if either of two circles keeps 0 out: the circle
  around the Gamma centre (|F − C| < |C|, the size test) or the circle around the centre plus the far wave
  (|Near − C| < |C + Far|). In true values ([`gamma_two_circles.py`](gamma_two_circles.py),
  [output](gamma_two_circles_output.txt)) the better of the two is under 1 at every s tried for 1.08 ≤ p ≤ 3.9, with
  room from p = 1.1 on (worst 0.83 at p = 1.1, 0.45 at p = 1.3), and the later waves (s near 4π, 6π) pass easily
  even at p = 1.005. The first wave does not: just under s = 2π both tests sit at 0.99 to 1.00 for p up to 1.08.
  That is the corner p = a = 1, where F = (1 − e^(−is))/(is) touches 0 at s = 2π, so for p a little above 1 F/C
  passes within a hair of 0 and no circle with a fixed margin can work there. Two earlier tries failed the same
  way and are kept: the steepest path's flat piece used as the circle (short by 0.004 at p = 1.02) and the far
  end's leading Watson term (which also blows up at small s). The corner is a nameable change of shape (the two
  ends become equal in size), and it is exactly where the Kummer corner limit S1(y) < 1
  ([`kummer_corner.py`](kummer_corner.py)) already works to first order in p − 1. So the one argument the scans
  point to is: the circles from the Gamma centre for the body, and the first-order corner expansion at p → 1,
  joined at a corner region whose width has to come out of that expansion's error term, not be picked by hand.

  **The corner through its zeros (Dec 18).** Instead of asking how close F/C comes to 0, follow the zeros of F
  themselves ([`corner_zeros.py`](corner_zeros.py), [output](corner_zeros_output.txt)). At p = a = 1 they sit on
  the real line at s = 2πk, each simple. Push p a little (a = p, δ = p − 1). To first order each zero slides along
  the line, by exactly −(2πk − 2 Si(2πk))·δ, and does not leave it. The reason is a mirror: at p = 1 the integrand's
  two ends are equal, so the first-order push is symmetric under x ↔ 1 − x and comes out a real number (a few
  lines on paper; the script checks it to 10⁻⁹). The zero leaves the line only at second order, at height
  c_k δ² with c_k = 0.83 at k = 1, 0.90 at k = 2, 0.98 at k = 10 and 0.997 at k = 80, climbing toward 1. The lift
  goes the same way for p a little below 1, so the line is touched only at p = 1 itself: the zero touches it
  and turns back. This is why every circle failed there: F/C passes within about c_k δ² of 0, which no fixed
  margin can match. It is also the same second order as the Kummer corner's (p − 1)²/2. Followed step by step,
  the zeros (k = 1, 2, 5, 10) stay off the line out to p = 1.5, with height over δ² falling slowly to about 0.5;
  the circle tests already have room from p = 1.1 on. The height has a closed form far out, and it explains c_k → 1.
  At a = p the two end waves of F have the same power of s; the far one is smaller by p^(1−p) and carries e^(−isp),
  so the two can cancel only where p^(1−p)·e^(p·Im s) = 1, that is at the balance height h(p) = (p − 1) ln p / p.
  h(p) is never negative and is 0 only at p = 1, where it starts as (p − 1)². The zeros sit at a steady fraction of
  it: Im s / h(p) is 0.82 to 0.90 at k = 1 and 0.98 to 0.99 at k = 10 across p = 0.98 to 1.5, barely moving with p
  (CZ4). So the corner is not a separate piece after all: one height, set by the same far-end share p^(1−p) that set
  the size floor, covers every p, and the only thing left per wave is the factor c_k. Together they suggest one argument: start at p = 1, where
  every zero is on the line; the mirror lets them leave only at second order, all to one side; after that the
  circles keep the line clear, so no zero can come back. Not yet proved: that c_k > 0 for every k (a closed form
  for c_k, or a lower bound c_k ≥ 0.8 from the end expansions with explicit remainders), a remainder bound uniform
  in k (that sets the corner's reach), and that no zero arrives from far out. Known vs new: following zeros as a parameter moves is classical perturbation theory, and
  p = 1 is inside the range proved long ago; the mirror reason for the first-order slide and the values c_k are
  worked out here, and whether they are in print is unsure.
  ![Zeros leaving the line at the corner](figures/fig63-lee-yang-corner-zeros.png)

  *Figure 63.* Left: the zero near s = 2πk for k = 1 and 5 as p runs from 0.9 to 1.5 with a = p; it touches the
  real line at p = 1 and lifts off on both sides. Right: its height Im s against p, with c_k·h(p), the balance
  height h(p) = (p − 1) ln p / p times the second-order factor c_k (lines): the zeros follow it and sit a little
  above it further out.

  **A closed-form floor under the lift (Dec 18, later).** The aim: a closed form, something one can evaluate
  at every point, given by one global expression ([`corner_floor.py`](corner_floor.py),
  [output](corner_floor_output.txt)). It comes from the same two end waves, one term further. Near the x = 1 end the
  next term is i(p² − 1)/(2s), purely imaginary to first order, so it moves the zero sideways, not up. At the x = 0
  end, expanding (1 − x^p)^(p−1) = 1 − (p − 1)x^p + … gives a second far wave, smaller by
  (p − 1)·Γ(2p)/Γ(p)·(−isp)^(−p); its real part pulls the zero down a little. Putting it into the balance gives

  c(k, p) = 1 + Γ(2p)·cos(πp/2) / (Γ(p)·ln p·(π(2k + p − 1))^p),  which at p = 1 is 1 − 1/(4k).

  One expression, every wave and every p, with no split. Against the zeros it sits underneath every time: for k = 1,
  2, 3, 5, 10, 20 and 40 and p from 1.0001 to 2.5 the smallest gap is 7.6·10⁻⁵ (k = 40), and at p = 1 the gap shrinks
  a little slower than 1/k² and stays positive, so the next term pushes the zero up, not down (CF1, CF2). At p = 1 it
  reads c_k ≥ 1 − 1/(4k): 0.75 under 0.827 at k = 1, 0.875 under 0.901 at k = 2, 0.975 under 0.977 at k = 10. It also
  explains the shape of c_k: 1 − c_k is about 1/(4k) because the far end's second wave is down by 1/s and s = 2πk.
  The floor is positive for every k and every p from 1 to 3, where cos(πp/2) changes sign and the correction starts
  lifting the zeros instead of lowering them: a named change of shape, past the corner. If it is proved, it bounds
  every zero near the line at once, so with a count of one zero per wave it covers every s in the corner, not sampled
  s. Not yet proved: that the terms after this one never pull the zero below the floor (their sign and a bound on
  them). The derivation is a paper sketch to first order; the comparison is numerical. Known vs new: the endpoint
  expansions are Watson's lemma, classical; this floor and its use at the corner are worked out here, novelty unsure.
  A miss kept: past p = 3 the root finder, started at the floor's height, jumped to a different zero for k = 1 and 2,
  so the check stops at p = 2.5.
  ![The closed-form floor under the zeros](figures/fig64-lee-yang-corner-floor.png)

  *Figure 64.* Dots: the lift Im S / h(p) of the k-th zero (k = 1, 2, 5, 20) against p, with a = p. Lines: the floor
  c(k, p) for the same k. Every dot sits above its line; the two meet as k grows, and both tend to 1.

  **The floor proved at p = 1, for every wave at once (Dec 22).** Three steps ([`corner_floor.py`](corner_floor.py),
  CF3 to CF6). First an exact identity: turning each end's path onto a ray writes each end wave as its leading term
  times an average over a Gamma(p) weight, of w_N(y)^(p−1) at the near end and w_F(y)^(p−1) at the far end, with
  w_N(y) = (1 + iy)·((1 + iy)^p − 1)/(ipy) and w_F(y) = 1 − (iy)^p. The leading terms differ in size by exactly
  p^(p−1), so at every zero Im S = h(p) + (ln|n| − ln|φ|)/p, where n and φ are the two averages (CF3, checked at the
  zeros to 12 digits). Second, at p = 1 the two factors are mirror images, 1 + iy and 1 − iy, so the first-order
  parts cancel and the lift comes out in closed form:
  c_k = 1 + σ∫₀^∞ G₀(y) e^(−σy) dy with σ = 2πk and G₀(y) = arctan(y)/y + ½ln(1 + y²) − 1 − (πy/2 + y² ln y)/(1 + y²).
  It reproduces every value CZ2 got by numerical differentiation (0.827019 at k = 1). Third, the floor: G₀(y) + πy/2
  splits into two pieces that are positive for every y. One is A(y), with y·A(y) the area under ln|1 + it| from 0
  to y. The other is B(y) = y²(πy/2 − ln y)/(1 + y²), positive because πy/2 − ln y is never below 1 + ln(π/2). The
  πy/2 averages to exactly 1/(4k), so c_k ≥ 1 − 1/(4k) for every k, with the gap σ∫(A + B)e^(−σy) dy. In
  particular c_k ≥ 3/4 > 0 for every wave, which was the open step at the corner. For p > 1, two one-line
  inequalities (|φ| at most the average of |w_F|^(p−1), and |n| at least its real part) turn the identity into a
  single margin Q whose sign gives the floor. Q is positive from p = 1.01 to 1.6 at every k tried and grows with k
  (CF6). It turns negative near p = 1.7, where the triangle inequality throws away the far end's phase (kept miss).
  The corner only needs p up to 1.08, where the two circles take over. The constructed path reading: the near end's
  factor ((1 + iy)^p − 1)/(ipy) is exactly a chain of p bent steps of iy (the aggregate of a = iy at dial k = 1) over
  their straight length, and the piece A is the average log-stretch ln|1 + it| of those steps; it gave the picture of
  the near end's sign, not a new tool, and it did not reach the far end, 1 − (iy)^p, or the remainder (kept miss).
  What is proved: CF5 on paper, for every k, in the limit p → 1. What is not yet: Q ≥ 0 by hand for 1 < p ≤ 1.08
  (moment bounds in closed form are the next step), the zero's small tilt off the real axis (CF6 uses real σ), one
  zero per wave, and zeros from far out. Known vs new: the endpoint expansions are classical; the identity, the
  closed form of c_k and the two-piece proof are worked out here, novelty unsure.
  ![Why the floor holds](figures/fig65-lee-yang-floor-proof.png)

  *Figure 65.* Left: the two pieces A(y) and B(y) of the p = 1 floor proof, both positive for every y (log scales);
  their average under the weight σe^(−σy) is how far c_k sits above 1 − 1/(4k). Right: the margin Q of the simple
  bound for p > 1, scaled by δ²/σ², for k = 1, 5 and 40; positive across the corner (shaded) and out to about
  p = 1.7, where it turns negative.

  **No zero on the line for 1 < p ≤ 1.618: the corner closed, up to two pointwise inequalities (Dec 22, later).**
  The floor asks where each zero sits. The corner only needs less: that no zero sits on the real line for p just
  above 1, since c_k > 0 already sends every zero to the same side as p leaves 1, and a zero can't get back without
  crossing the line. On the line the same identity is simpler: at a real zero, ln|n| − ln|φ| = −(p − 1) ln p exactly,
  and there is no tilt to worry about. Two pointwise facts about the two ends' factors, for every t > 0 (CF7):
  (i) Re w_N(t)^(p−1) ≥ 1, and (ii) H(t) = Re w_N(t)^(p−1) − (1 + 2c·t^p + t^(2p))^((p−1)/2) + (p − 1)c·t^p ≥ 0 with
  c = sin(π(p − 1)/2). Averaged under the Gamma weight, they give ln|n| − ln|φ| ≥ −(p − 1)c·Γ(2p)/(Γ(p)σ^p), which
  beats −(p − 1) ln p as soon as σ = ps passes a point σ*(p) near π/2 (at most 2.64). Below that, ps ≤ π, the first
  half-turn fact (proved by hand above) already rules out zeros. So F has no real zero for any s, with one argument
  for every s and every wave, from p = 1 up to the golden ratio 1.618; that reaches well past 1.08, where the two
  circles take over. Both pointwise facts are checked on a grid (t from 10⁻⁶ to 10⁸, 67 values of p), not yet proved
  by hand. Each has a named edge, kept as a miss: (i) fails past the golden ratio, where (p − 1)p > 1 lets the near
  factor's power turn past a right angle far out; (ii) fails past p = 5/3 near t = 0, where its t² coefficient
  (2 − 3δ)(δ + 2)(δ + 3)/(24δ), δ = p − 1, turns negative. Still open: (i) and (ii) by hand, and that no zero arrives
  from far out (the identity gives Im S → h(p) > 0 far out, which needs its error bounded). With those, the corner is
  closed, and the separate per-wave count is no longer needed. Known vs new: the half-turn fact and the endpoint
  expansions are classical tools; this reduction to two pointwise inequalities is worked out here, novelty unsure.
  ![The pointwise inequality behind the line](figures/fig66-lee-yang-line-free.png)

  *Figure 66.* The pointwise function H(t), scaled by δ²t²/(1 + t), for p = 1.01, 1.08, 1.3 and 1.6 (solid, all
  positive) and p = 1.7 (dashed), which dips below zero near t = 0, past p = 5/3.

  **The two pointwise facts by hand (Dec 22, later; CF8).** Written in the angle β = arctan t of the near end's first
  step, everything about the near factor is a turn and a stretch. Its turn lies between 0 and pβ, because q averages
  steps whose turns lie between 0 and (p − 1)β. Its log-stretch is at least ln(cos((p − 1)β/2)/cos β), because each
  step is at least 1 long and 1 + t² = sec²β. With three textbook inequalities that gives (i) by hand for every
  1 < p ≤ 1.3618 (the condition (1 − δ²/π)(1 − δ²p²π²/8) ≥ δp², worst at β = π/2). For (ii), its leading part as
  p → 1 is H₂(t) = A(t) + B(t) − arctan(t)²/2, and B − β²/2 ≥ (1 + ln(π/2) − π²/8)·sin²β = 0.218·sin²β by Jordan's
  inequality β ≤ (π/2)·sin β (the sine arc lies above its chord): proved by hand for every t. Five textbook
  inequalities turn the rest of (ii) into one elementary inequality G(t, p) ≥ 0 whose limit is H₂; it holds on the
  grid up to p = 1.39, not yet by hand. So (i) is proved across the corner and well past it; (ii) is proved at
  leading order, and its remainder is the one open step at the corner, besides zeros from far out.

  **(ii) by hand too: the corner closed by hand up to p = 1.2, apart from zeros from far out (Dec 22, later; CF9).**
  The same turn and stretch facts, plus Bernoulli's inequality and one concavity, give H ≥ δ²K for an elementary K.
  Every piece of K moves the wrong way as p grows (for t ≥ 1 after dividing by t^(p−1), since t^p itself rises there),
  so K ≥ 0 for every p ≤ 1.2 follows from p = 1.2 alone. That check
  splits once, at the first step's eighth turn β = π/4 (t = 1), where the two ends of the step's turn need different
  one-line bounds. Below it, K's worst point has a closed form and leaves 1.2098 against 0.9941. Above it, K comes down
  to a quadratic whose top is 1.2830 against 1.3906. So, on paper, F has no real zero for 1 < p ≤ 1.2, for every s,
  and that overlaps the two circles from 1.08 on. With c_k > 0, the zeros at the corner leave the line upward and
  cannot come back. What is still open at the corner: that no zero arrives from far out, and the circles themselves,
  which are numerical.

  **No zero from far out: the whole closed lower half-plane, for 1 < p ≤ 1.2 (Dec 22, later; CF10).** The zeros are
  symmetric under s → −s̄, so take Re s ≥ 0. Where Re(ps) ≤ π the half-turn fact already rules out zeros at every
  height. Further out, turning each end's ray by the angle of ps makes the two averages honest Gamma averages again,
  and a zero needs (p − 1) ln p + ln|n| − ln|φ| + |ps|·sin η = 0, with η the angle below the line. Within an eighth
  turn of the line this is the real-line quantity (positive, by the corner proof) plus |ps| sin η, minus how much
  ln|n/φ| can change along the arc; that change is at most |ps|·η times a derivative bound of about 0.09, against
  the 0.90 that sin η supplies (Jordan's inequality again). Further below, the far wave's e^(−|ps|/√2) wins outright
  over simple size bounds for n and φ. So, for 1 < p ≤ 1.2, F has no zero with Im s ≤ 0, and G has only real zeros:
  the theorem itself at those p, by one argument, with c_k > 0 no longer needed for the logic, only for the
  picture. Status: proved on paper; the derivative constant is now bounded by hand too, 0.478 against 0.900 (CF10).
  Open then: stretching both pointwise facts from 1.2
  to 1.33, where the hand-located size bound starts, so the circles can drop out (keeping the near end's A term
  reaches about 1.38 numerically). Closed on Dec 27 to p = 4/3 at a = p: the next heading.

#### The rule for 1 < p ≤ 4/3, one proof from start to finish (Dec 22, stretched Dec 27)

This collects the argument above in one place so it can be checked without the numbered notes, with fact (ii) and Step 5
sharpened on Dec 27 (how that was found is told after the proof). Fix 1 < p ≤ 4/3, a = p and δ = p − 1, so 0 < δ ≤ 1/3.

*Claim.* G(s) = ∫₀¹ (1 − xᵖ)^p cos(sx) dx has only real zeros.

*Reduction.* Let X have density g(x) = p²x^(p−1)(1 − xᵖ)^δ on (0, 1) (it integrates to 1) and F(w) = E[e^(iwX)].
One integration by parts gives s·G(s) = Im F(s) exactly on the real line, and s·G(s) = (F(s) − F(−s))/(2i) for
every complex s. It is enough that F has no zero with Im w ≤ 0. F has exponential type and is bounded on the real
line, and X fills (0, 1), so F's product formula is F(w) = C·e^(iw/2)·lim ∏(1 − w/w_k), with 1/2 the midpoint of
X's range. If every zero w_k lies above the line, then for Im w < 0 each factor has |1 − w/w_k| > |1 − w̄/w_k|, and
|e^(iw/2)| > |e^(iw̄/2)|. So |F(w)| > |F(w̄)| = |F(−w)|, and a zero of G off the real line, which would need
|F(s)| = |F(−s)|, is impossible. G(0) > 0, so the factor s adds nothing. This is the Hermite–Biehler theorem in the
form for functions of exponential type. Its growth condition, that F grows at least as fast downward as upward, is
met here: the indicator is 1 downward and 0 upward. Since g is real, F(−w̄) is the conjugate of F(w), so it is
enough to take Re w ≥ 0.

*Step 1, the first half-turn.* Write w = u − iv with v ≥ 0. Then Im F(w) = E[e^(vX) sin(uX)] > 0 for 0 < u ≤ π,
because 0 < uX < π, and F(−iv) = E[e^(vX)] > 0. So there is no zero with 0 ≤ Re w ≤ π.

*Step 2, the two ends.* For Re w > 0, move the path [0, 1] onto the two vertical rays x = iy and x = 1 + iy (y ≥ 0).
Cauchy's theorem allows this. For Im x > 0, xᵖ is never real and at least 1, because its angle lies in (0, pπ) and
is 0 only on the real line, so 1 − xᵖ stays off the cut of its δ-power and g is one continued function on the
upper half-plane (p < 2). The weight is integrable at both ends, and the far arcs vanish since Re w > 0. Factor each end's weight around its leading power,
g(iy) = p²(iy)^(p−1)·w_F(y)^δ and g(1 + iy) = p²(−ipy)^δ·w_N(y)^δ, with w_F(y) = 1 − (iy)^p and
w_N(y) = (1 + iy)·((1 + iy)^p − 1)/(ipy). Using ∫₀^∞ y^(p−1) e^(−wy) dy = Γ(p) w^(−p), F becomes the sum of two
terms whose sizes have ratio e^(−Im w)·p^δ·|n|/|φ|. Here n and φ are the averages of w_N^δ and w_F^δ over a
Gamma(p) variable Y with rate w. If w = r·e^(−iη) with 0 ≤ η < π/2, turning the variable to Y = T·e^(iη) makes
these honest averages over T ~ Gamma(p, rate r), of the two factors continued along the ray at angle η. The turn
is allowed: the far factor keeps real part at least 1 on the ray, and the near factor vanishes only at y = i, which
needs η = π/2. Near η = π/2 the near factor's turn passes π, so its δ-power is the continued one, not the
principal one. So F(w) = 0
needs

  M(w) = δ ln p + ln|n| − ln|φ| + r sin η = 0.

*Step 3, two facts about the factors.* For y on the ray at angle η ≤ π/4, write a = iy. The near factor's turn
lies between 0 and p times that of 1 + a. Its stretch lies between (cos η)^p cos(3πδ/8) and (1 + |y|)^p, because
w_N = (1 + a)·q with q the average over u ∈ [0, 1] of (1 + ua)^δ, each of length at least cos η, with turns in a
range of width below 3πδ/4. The far factor 1 − (iy)^p has real part at least 1, because the angle of (iy)^p is
p(π/2 + η), between π/2 and 3π/2. On the real line (η = 0), with
β = arctan t, the stretch bound improves to ln|w_N| ≥ ln(cos(δβ/2)/cos β) ≥ 0.

*Step 4, the real line.* Let c = sin(πδ/2). For every t > 0:
(i) Re w_N(t)^δ ≥ 1, and
(ii) Re w_N(t)^δ − (1 + 2c·t^p + t^(2p))^(δ/2) + δc·t^p ≥ 0.
(i): the near factor's turn is at most pβ, so Re w_N^δ ≥ |w_N|^δ·cos(δpβ), with δpβ < π/2. By Step 3,
e^x ≥ 1 + x, −ln cos β ≥ β²/2 (tan u ≥ u) and −ln cos y ≤ (2/π)y² for y ≤ π/4 (tan below its chord),
|w_N|^δ ≥ 1 + (δβ²/2)(1 − δ²/π); and cos(δpβ) ≥ 1 − δ²p²β²/2. The product is at least 1 once
(1 − δ²/π)(1 − δ²p²β²/2) ≥ δp², worst at β = π/2, which holds up to p = 1.3618.

(ii): with κ = p²/2 + δ/(2π), α = (c/δ)(1 − δ/2) and A(t) = arctan(t)/t + ½ln(1 + t²) − 1, and H for the left side of (ii), three bounds:
- |q| ≥ e^(δA)·cos(δβ/2), because q averages (1 + iut)^δ over u in [0, 1]: its turns lie in a range of width δβ, and
  the average of a size is at least e to the average of its log (Jensen), which is δA. So
  Re w_N^δ ≥ sec^δβ·e^(δ²A)·cos^δ(δβ/2)·cos(δpβ) ≥ sec^δβ·(1 + δ²A)(1 − δ²β²κ);
- |w_F|² = sec²β·(1 + X) with X = 2c·t^p·cos²β + sin²β·(t^(2δ) − 1) > −1, so Bernoulli gives
  |w_F|^δ ≤ sec^δβ·(1 + δX/2);
- 1 − cos^(2−δ)β ≥ (1 − δ/2)·sin²β (Bernoulli again).
Together they give H ≥ δ²K₂ with K₂ = α·t^p·sin²β + sec^δβ·[A(1 − δ²β²κ) − sin²β·(t^(2δ) − 1)/(2δ) − β²κ]. Two more
one-line facts: A(t) ≥ sin²β/6, since t·A(t) is the area under ½ln(1 + u²) ≥ u²/(2(1 + t²)) from 0 to t; and
β²/sin²β ≤ (1 + t²)^(1/3), which is (sin β/β)³ ≥ cos β (its derivative test is the weighted
arithmetic–geometric mean inequality ⅔v + ⅓v⁻² ≥ 1). With β ≤ π/2 in the small δ² term, dividing K₂ by
sin²β·sec^δβ leaves one formula for every t > 0. It is enough that

  Φ(t) = α·t·(t²/(1 + t²))^(δ/2) + (1 − t^(2δ))/(2δ) + (1 − δ²κπ²/4)/6 − κ(1 + t²)^(1/3) ≥ 0.

At each t every piece of Φ falls as δ grows: α falls, κ rises, t²/(1 + t²) < 1, and (e^x − 1)/x rises. So δ = 1/3 decides
for every p ≤ 4/3. There, put A₁ = t^(2/3) and B = (1 + t²)^(1/3), so B³ = 1 + A₁³ and

  Φ = α·A₁²/√B + (3/2)(1 − A₁) + C − κB,  α = 5/4,  κ = 8/9 + 1/(6π),  C = (1 − κπ²/36)/6.

- *It bends one way.* Take slopes in A₁ and write y = t²/(1 + t²), so 1 − y = 1/B³. Then (A₁²/√B)″ = (2 − 3y + 7y²/4)/√B
  and B″ = 2A₁/B⁵, so √B·Φ″ = α(2 − 3y + 7y²/4) − 2κ·y^(1/3)(1 − y)^(7/6). The first part is at least 5α/7 = 0.8928 (a
  parabola, lowest at y = 6/7), the second at most 0.8512 (highest at y = 2/9). So Φ″ > 0 for every A₁ > 0.
- *One touching line settles it.* A curve that bends up lies above every line that touches it. The line at A₁ = 1.34 has
  slope 0.0016 ≥ 0 and height 0.0240 at A₁ = 0, so it is positive for every A₁ ≥ 0, and so is Φ.
  The point sits just right of Φ's lowest, 1.336; any touching point from there to about 1.379 works.

![The margin bends one way, so one touching line settles it](figures/fig67-lee-yang-one-bend.png)

*Figure 67.* Left: the two bends of Φ at p = 4/3 against y; the upward one (blue) never comes down to the highest point of
the downward one (orange), and the gray band is the gap. Right: Φ against A₁ = t^(2/3), with the touching line at 1.34.

Averaging: let A = E|w_F|^δ and ε = δc·E[T^p] = δc·Γ(2p)/(Γ(p)·r^p). Averaging (i) gives Re n ≥ 1 and averaging
(ii) gives A ≤ Re n + ε, so ln A − ln Re n ≤ ln(1 + ε/Re n) ≤ ε. Both facts are needed. With |φ| ≤ A and
|n| ≥ Re n,

  ln|n| − ln|φ| ≥ −δc·Γ(2p)/(Γ(p)·r^p).

At r ≥ π this is more than −δ ln p, because with c ≤ πδ/2 and ln p ≥ δ/p the ratio c·Γ(2p)/(Γ(p)·π^p·ln p) is at most
pπ·Γ(2p)/(2Γ(p)·π^p). That rises with p (its log-derivative is 1/p + 2ψ(2p) − ψ(p) − ln π ≥ 0.58 on [1, 4/3], as ψ
rises) and is 0.767 < 1 at p = 4/3. So M > 0 on the real ray r ≥ π.

*Step 5, just below the line (0 < η ≤ π/4).* Let Λ = ln n − ln φ. Write W_N = w_N^δ and W_F = w_F^δ. Three kinds of
bound, for a = iy on the ray, t = |y|:
- *Logs.* For u in [0, 1], |1 + ua| ≥ cos η ≥ 1/√2, so |ln(1 + a)| ≤ √2·t, and the near factor's turn is at most p√2·t. Its
  log-stretch lies between −ℓ and p·t, with ℓ = −ln((cos π/4)^p·cos(3πδ/8)) ≤ 0.542. So |ln w_N| ≤ (1 + √2)p·t + ℓ. At
  the far end 1 − u(iy)^p has real part at least 1, so |ln w_F| ≤ t^p.
- *Sizes.* |e^z − 1| ≤ |z|·max(1, |e^z|), because e^z − 1 is z times the average of e^(uz) over u in [0, 1]. Here |e^z| is
  known: |W_N| ≤ (1 + t)^(δp) and |W_F| ≤ (1 + t^p)^δ. Bernoulli's inequality, allowed because 2δp ≤ 8/9 ≤ 1, gives
  |W_N − 1|² ≤ δ²((1 + √2)p·t + ℓ)²(1 + 2δp·t) and |W_F − 1|² ≤ δ²·t^(2p)(1 + 2δ·t^p).
- *Floors.* The turns of W_N fill a range of width below 3πδp/4. Read from the middle of that range,
  |n| ≥ e^(−δℓ)·cos(3πδp/8) ≥ 0.723. The far factor turns by less than a right angle, so |φ| ≥ cos(πδ/2) ≥ 0.866.

So n and φ are never 0 and Λ is analytic there. Differentiating the average gives n′ = E[(p − rT)(W_N − 1)]/w, since
E[p − rT] = 0, and the same for φ. Cauchy–Schwarz with E(p − rT)² = p then gives
|Λ′| ≤ (√p/r)(‖W_N − 1‖/|n| + ‖W_F − 1‖/|φ|), norms in mean square. The norms are now plain Gamma moments
E[T^k] = Γ(p + k)/(Γ(p)·r^k), with k = 1, 2, 3 at the near end and k = 2p, 3p at the far end. They fall with r, so take
r = π. There each rises with p: for whole k by its factors, and for k = 2p and 3p because the log-derivatives
3ψ(3p) − ψ(p) − 2 ln π and 4ψ(4p) − ψ(p) − 3 ln π are at least 0.61 and 1.72 on [1, 4/3]. The floors fall with p. So
p = 4/3, r = π is the worst corner; there ‖W_N − 1‖ ≤ 1.012 and ‖W_F − 1‖ ≤ 0.264, and |Λ′| ≤ 0.626.
Along the arc from r to r·e^(−iη),

  M(w) ≥ M(r) − rη·0.626 + r sin η ≥ M(r) + rη(2√2/π − 0.626) > 0,

using sin η ≥ (2√2/π)η for η ≤ π/4 (Jordan's inequality on the eighth turn; 2√2/π = 0.900).

*Step 6, deep below (π/4 ≤ η < π/2).* Here Re w ≥ π gives r ≥ π√2 and cos η ≥ π/r. Step 3's argument, with turns
now in a range of width below πδ and the near factor's total turn below pπ, read from the middle of its range, gives
|n| ≥ cos(δpπ/2)·cos^δ(πδ/2)·(π/r)^(δp), whose constant is at least 0.730, and |φ| ≤ 1 + δΓ(2p)/(Γ(p)r^p) (Bernoulli),
against the factor e^(−r sin η) ≤ e^(−r/√2). The log of the ratio rises in r for r > √2·δp (at most 0.63). At
r = π√2 every term of it but δ ln p > 0 is worst at p = 4/3, and without δ ln p it is still at least 2.50. So M > 0.

*Conclusion.* F has no zero with Im w ≤ 0, so G has only real zeros, for every 1 < p ≤ 4/3. ∎

*Status.* This is a paper proof. It is not in Lean and has not been refereed. Two independent machine readings
rederived every step and closing number of the version for p ≤ 6/5 and found no counterexample; a third, on Dec 27, did the
same for the stretch to 4/3. The write-up repairs they asked for are made above. The numbers are evaluated from closed forms in floating point, not interval arithmetic. A literature
search found no earlier statement covering this range, but it was not exhaustive. The same weight appears in
Kuttner's problem (when its transform is never negative), whose literature was not read in full, so this is not
claimed as new.

*What it cites rather than derives.* Each of these is classical, but none is derived in this repo yet:
- the product formula for functions of exponential type bounded on the real line, which gives the
  Hermite–Biehler step in the reduction;
- Cauchy's theorem, for turning the paths;
- Euler's Gamma integral at a complex rate, ∫₀^∞ y^(p−1) e^(−wy) dy = Γ(p)w^(−p), and the numerical values of Γ at
  4/3, 8/3, 4 and 16/3 used in the closing numbers;
- that ψ = (ln Γ)′ increases, with its values at 2, 3, 4 and 4/3 (used to see which way the Gamma moments move);
- the Cauchy–Schwarz inequality.

The rest is derived on this page: the half-turn fact, the two-end split, and the turn and stretch facts. So are the
elementary inequalities, each a line of calculus: e^x ≥ 1 + x, cos x ≥ 1 − x²/2, −ln cos β ≥ β²/2, Bernoulli's
inequality, Jensen's inequality for the exponential, Jordan's inequality, the chord bound for tan, (sin x/x)³ ≥ cos x and
|e^z − 1| ≤ |z|·max(1, |e^z|). The closing numbers are evaluated from closed forms, and the script prints them
([`corner_four_thirds.py`](corner_four_thirds.py), [output](corner_four_thirds_output.txt), FC1 to FC3; FC5 tests the steps
at sampled points).

*How the stretch from 6/5 to 4/3 was found (Dec 22 to 27).* The first version of (ii) split at t = 1 and closed to 6/5
(CF9). Three steps took it further.

1. *Keep the near end's stretch* ([`corner_stretch.py`](corner_stretch.py), [output](corner_stretch_output.txt)). The term A
   settled the half t ≤ 1 up to 4/3 (ST2). The half t ≥ 1 closed only to about 1.22 with the one-line bounds in use (ST3, a
   miss).
2. *Drop the split* (ST4). t = 1 was only where the bounds switched, not a change of shape. Φ is one formula for every t,
   with smallest value 0.026 near t = 1.55. It was held there: it mixes three unlike functions of t, and no quantity in
   it had been found that only rises or bends one way. A sharper form (ST5) had more room, 0.151, and the same trouble.
3. *Read it against t^(2/3).* The three functions become powers of A₁ and B, tied by B³ = 1 + A₁³, and the bend is a parabola
   against one hump. So the quantity that bends one way was Φ itself.

Closing Φ was not enough by itself. Step 5's old size bound, |e^z − 1| ≤ |z|·e^|z|, gives |Λ′| ≤ 3.05 at p = 4/3, where 0.900 is
the most allowed. The size |e^z| is a known power there, and using it gives 0.626. Also tried, and a miss: one joint bound for
both end waves that grows by a fixed share at each step, as for two errors that feed each other. The two ends are separate
averages, so nothing is gained, and growth by a share is what made the old bound loose. The route runs out just past 4/3: Φ first
dips below 0 near p = 1.339.

*What covers what.* Each part below shows that G_a(s) = ∫₀¹ (1 − xᵖ)^a cos(sx) dx has only real zeros on its
range; together they cover every 0 ≤ a ≤ p for every 1 < p ≤ 50:
- Every p > 1, 0 ≤ a ≤ 1: Pólya's 1918 theorem (cited; the slope weight rises).
- 1 < p ≤ 4/3, a = p: the paper proof above. It rests on the cited facts listed with it.
- 1 < p ≤ 6/5, 1 ≤ a ≤ p: the strip in the next paragraph, on top of that edge proof.
- 1.1 ≤ p ≤ 8, 0 ≤ a ≤ p: the near-zone boxes and far-zone bounds ([`near_zone_p.py`](near_zone_p.py), with
  [`far_bounds_p.py`](far_bounds_p.py)). They rest on interval arithmetic in Python (floating point with worst-case
  rounding added) and on the joining argument proved in Lean (`LeeYangNearZone`) with the computer checks as named
  hypotheses; the far-zone formulas are derived by hand, not in Lean; Pólya and Krein are cited.
- 8 ≤ p ≤ 50, p − 1 ≤ a ≤ p: the ball-arithmetic certificate ([`gamma_rouche_cert.py`](gamma_rouche_cert.py)), which
  shows the slope transform has no zeros in the closed lower half-plane. It trusts Arb through python-flint and cites
  the Phragmén–Lindelöf principle and Stirling-type bounds.
- 8 < p ≤ 50, 0 ≤ a < p − 1: the step down in a (B8, section N3), (a + 1)p·G_a = s·G′_(a+1) + ((a + 1)p + 1)·G_(a+1),
  one integration by parts. If G_(a+1) has only real zeros ±t, then s·G′/G = Σ 2s²/(s² − t²) never equals
  −((a + 1)p + 1) off the real line, so G_a has only real zeros; unit steps from the top strip reach every a ≥ 0.
The edges p = 1.1, 8, 50 and a = 1, p − 1, p are included, and 1.1 ≤ p ≤ 6/5 (to 4/3 at a = p) is covered twice, by the paper proof
and by the boxes, so the two don't merely touch where the boxes run in floating point. The two circles are not needed.

*The strip 1 ≤ a ≤ p for 1 < p ≤ 6/5: lowering a only helps (Dec 22, stretched from 1.15 on Dec 27;
[`strip_monotone.py`](strip_monotone.py), [output](strip_monotone_output.txt); closing numbers in
[`corner_four_thirds.py`](corner_four_thirds.py), FC4).* With the weight (1 − xᵖ)^(a−1), the same two-end identity holds. With
ε = a − 1 (the exponent the near-zone section calls b for the previous step), a zero needs M_a(w) = ε ln p
+ ln(Γ(a)/Γ(p)) + (p − a) ln r + ln|n_a| − ln|φ_a| + r sin η = 0, where n_a now averages (1 + iy)^δ·q^ε over
Gamma(a) and φ_a averages w_F^ε over Gamma(p). This checks to 1e−21 at a computed zero (SM1). Instead of redoing the
corner for each a, the proof follows M as a falls from p. Its derivative in a is ln p + ψ(a) − ln r plus how the two
averages move. For r ≥ π the first part is at most ln p + ψ(p) − ln π, which is −1.251 at p = 6/5.

Within an eighth turn below the line, the near average moves by at most 0.740 at p = 6/5. With V = (1 + iy)^δ·q^ε, its
derivative in a is E[(ln rT − ψ(a))(V − 1)] + E[ln q·V], and Step 5's bounds apply to both parts:
- Cauchy–Schwarz with Var ln(rT) = ψ′(a) ≤ π²/6 bounds the first part by (π/√6)·‖V − 1‖;
- |ln q| ≤ δ(1 + √2)t + c₀, with c₀ = −ln((cos π/4)^δ·cos(3πδ/8)), and |ln(1 + iy)| ≤ √2·t, so
  |ln V| ≤ k₁t + εc₀ with k₁ = √2·δ + (1 + √2)εδ;
- |V| ≤ (1 + t)^(δ(1 + ε)), so |V − 1| ≤ |ln V|·(1 + t)^(δ(1 + ε)), and Bernoulli's inequality turns the squares into Gamma
  moments. It is allowed because 2δ(1 + ε) ≤ 0.48 ≤ 1;
- |n_a| ≥ (cos π/4)^δ·e^(−εc₀)·cos(3πδ(1 + ε)/8), read from the middle of the range of turns.

The far average's change splits in two, φ_a′ = E[ln w_F] + E[ln w_F·(w_F^ε − 1)]. The hand bound
ε(E[T^(2p)] + εE[T^(3p)])/cos(επ/2), 0.068 at p = 6/5, covers only the second part. The first is not small (the far average really moves by up to about 0.17 on the grid
sampled, SM5), but its sign helps. For η ≤ π/4 and p ≤ 4/3 the angle of (iy)^p lies between pπ/2 and π, so
w_F = 1 − (iy)^p has real part at least 1 and imaginary part at most 0. Then ln w_F and φ_a both lie in the quarter
with real part ≥ 0 and imaginary part ≤ 0, so Re(E[ln w_F]·conj φ_a) ≥ 0: the first part only raises ln|φ_a|, which
lowers M's derivative (SM5 checks this sign). A second way needs no sign: |φ_a′|/|φ_a| ≤ e^(επ/2)(E[T^p] + ε·E[T^(2p)])/cos(επ/2),
0.416 at p = 1.1, which still leaves the total below 0 there (SM6).

Every piece grows with p and a and falls with r, so p = a, r = π is the worst case. At the near end δ, ε, the
moments and the constants rise with p and a, and the floor under |n_a| falls. At the far end the moments rise with p
by the two floors in Step 5 (0.61 and 1.72 on [1, 4/3]; SM7 prints the values). ψ(a)
rises with a; ψ′(a) is largest at a = 1, which π²/6 already covers. So dM_a/da ≤ −0.444 for every p ≤ 6/5,
and M_a ≥ M_p > 0 by the edge proof. The hand total first turns positive at p = 1.2445 (FC4, a kept miss: the strip does not
reach 4/3 this way; with the first size bound, |z|·e^|z|, it was 1.1923, SM6). The true derivative stays below −1.37 at every point sampled up to p = 1.2 (SM4).

Further below the line, Step 6 goes through unchanged. Its floor on |n_a| holds at every point, so averaging over
Gamma(a) instead of Gamma(p) changes nothing, with exponent δ(1 + ε) ≤ 2δ. The three constant terms are not negative:
ε ln p ≥ 0, Γ(a) ≥ Γ(p) because Γ falls on [1, 1.46], and (p − a) ln r ≥ 0. Step 1 and the reduction hold for any
weight on (0, 1); the weight still fills (0, 1), so the growth condition holds and the boundary term of the integration
by parts is 0. So G_a has only real zeros for every 1 ≤ a ≤ p and 1 < p ≤ 6/5, resting on the edge proof, the
same cited facts and three more: the variance ψ′(a) of ln T, with ψ′(a) ≤ π²/6 for a ≥ 1; that Γ falls on [1, 1.46]; and
the values of Γ and ψ at p = 6/5. Going past 1.1 gives a real overlap with the near-zone boxes, which start at 1.1 and
run in floating point with rounding bounds.

*Status.* The rule holds for every a ≤ p and 1 < p ≤ 50: on paper up to p = 6/5 (and to 4/3 at a = p), computer-assisted
above that up to 50 (see "What covers what" above). The paper part was checked by AI reviews. The first asked for one real
repair (the dropped far-end term, now handled by its sign) and wording fixes; the one on Dec 27 asked for the argument from
1.15 to 6/5 to be written out. All are made here. It is not in Lean and not refereed. It is not claimed as new: Kuttner's problem uses the same weight, and
that literature has not been read in full.

**Assumptions.** p > 1, 0 < a < p, a and p real. Steps 2, 3 and 5 use classical tools that are cited, not proved here:
the argument principle and Hurwitz's theorem, and Watson's lemma for the endpoint sizes. Step 1 is the Lean theorem.
Step 4 is checked numerically only (Gauss–Jacobi quadrature, y ≤ 400), except for whole-number p ≤ 6 and
whole-number a ≤ p, where it is proved on paper from the Lean model energy plus three cited classical facts: Laguerre's
form of Gauss–Lucas, Hurwitz's theorem, and de Branges's description of the Pólya class as limits of polynomials (with
the Phragmén–Lindelöf principle for the step from the axis to the half-plane). That paper proof is not in Lean. The step down in a (B8) is likewise a paper proof (one integration by parts plus the same Gauss–Lucas fact); fractional a in the top strip is checked numerically only. The helix comparison (B10) is numerical: Gauss–Jacobi quadrature over a finite stretch of the axis (y ≤ 15p), with the far-out part argued from the endpoint terms (Watson's lemma), not proved; the universal-factor statement is taken from the literature. The Gamma comparison (B11) is numerical too (y ≤ 20p, plus exact-series spot checks far out); its zero-freeness uses only classical facts about Euler's Gamma function, cited, not in Lean. The disc bound for 8 ≤ p ≤ 50 (`gamma_rouche_cert.py`) is computer-assisted: ball arithmetic (Arb through python-flint), with certified integrals at box centres and Riemann upper sums for the bounds across each box, plus hand-derived far bounds; it trusts Arb and python-flint, and cites Phragmén–Lindelöf, the maximum principle, Stirling-type bounds for Gamma and ψ(u) < log u − 1/(2u). None of it is in Lean. The large-p limit ("Every p at once") uses Laplace's method, cited, for each fixed σ; its disc condition is checked in interval arithmetic plus hand bounds at the two ends; the absolute-value test along the saddle path is numerical (floating point) only. The one-ray bound ("Toward a hand proof", `gamma_ray.py`) is numerical too (floating-point quadrature on a 50-point grid of s), not interval arithmetic and not yet a paper proof. The chain form's curvature identity and A(1) = −δ are proved on paper (short computations) and checked numerically (`gamma_chain.py`); links 2 and 3 are proved on paper with cited classical bounds (Binet, DLMF 5.11.ii); link 1 is proved on paper for every q and s, with the middle stretch of its one-variable edge function closed by 2,080 cells in interval arithmetic (mpmath.iv), each bounded through monotonicities proved by hand (`gamma_onehump.py`); every pointwise bound in link 4 is proved on paper, but the joined total (`gamma_chain_total.py`) integrates those bounds by floating-point quadrature (mpmath near the saddle, a trapezoid rule further out) on a sampled grid of s, so the claim that the chain closes for p ≥ 8 is numerical. The version with no quadrature (`gamma_chain_closed.py`) replaces each integral by a finite sum of terms, each an upper bound by a monotonicity or a Gaussian moment, but it still evaluates them in floating point at sampled p and s, so its claim that the chain closes for p ≥ 50 is numerical too. The one-formula version (`gamma_chain_uniform.py`) replaces the grid by single elementary bounds (the window's turn and sinh ratio, the end of the flat stretch, the bend term), each proved in one step on paper and spot-checked numerically, but it too is evaluated in floating point at sampled p and s, so its claim that the chain closes for p ≥ 300 is numerical; the saddle-angle inequalities atan(s/a) ≤ T ≤ atan s are proved on paper. The Poisson identity behind the closed form (`gamma_poisson.py`) is proved on paper (a power series and Euler's Beta integral, exchanged under absolute convergence) and checked against the certified values; the Mellin–Barnes form cites the Cahen–Mellin integral; the closeness of the closed form, about 1.15/p, is numerical (ball-arithmetic values at 40 sampled s per p), not proved. The two-end split (`ends_split.py`) is a contour shift, proved on paper for 1 < p < 4 and checked by floating-point quadrature; the peak test, the dot test and the three centres (`small_s_centres.py`) are numerical only (floating point, finite stretches of s); the first half-turn fact is a one-line paper proof. The root-cause check (`centre_cause.py`) is numerical (floating-point root finding). The corner identity F_g(s) = F_g(ws) + J(s) is a contour rotation on paper (no singularity inside the triangle 0, 1, w for p > 2); its dot test (`rotate_split.py`) is numerical only. The bound |F_g(ws)| ≤ L(s) is a one-line paper proof; the region checks (`middle_region.py`) are numerical only. The far-stretch checks (`far_stretch.py`) are numerical only. The low-road checks (`low_road.py`) are numerical only: a traced path, a midpoint sum along it, sampled s. The chain around the exact average (`gamma_chain_mean.py`) is numerical too: its one-step bounds are one-line paper proofs checked pointwise, but their integrals are evaluated by floating-point quadrature at sampled s (60 points per p and shape, plus a fine scan near the worst s), and Re ū > 0 is checked, not proved; so the claim that the chain closes from p = 4 is numerical. The single-point certificates (`gamma_chain_exact.py`) are ball arithmetic (Arb through python-flint) and trust Arb; the contour shift and the zero mean of the first-order term are paper steps; they cover only the 16 listed points, not every s and p. The hand-proof skeleton's three steps (`hand_skeleton.py`) are one-line paper bounds; the numbers it prints are floating-point sums at sampled s, not a proof. The bell-curve comparison (`gamma_bell.py`) states B1 and B2 and tests them in floating point (B1 at 30 sampled s per p, B2 on a grid of 60 s per q with 4,000 points per leg); neither is proved yet; the closed form of the change of h along the line is a short paper computation; the far-out bounds are one-line paper proofs; B3 sums the majorants in floating point at 24 sampled s. The exact-steepest-path skeleton (`gamma_steep_path.py`) traces the path by RK4 in floating point (the path check, the drift of Im h and of Re h + σ²/2, stays under 10⁻¹⁰); the stretch bounds and B1 are tested along the traced path at 24 sampled s per p, not proved; the flat leg (at depth min(pπ/2, 2π) since Dec 16) uses the true weight; so its totals are numerical; the move of the flat leg to depth pπ/2 is a contour shift on paper (no singularity between the two depths, the first branch point of log(1 − e^(−u)) being at −2πi). The stretch lemmas (`gamma_stretch.py`, `gamma_stretch_check.py`, `gamma_stretch_lemmas.py`) are proved on paper (Fable, Dec 16, checked step by step by Claude; not reviewed by a person, not in Lean); the scripts only test them, along traced paths at 574 parameter sets and at 20,000 random points. The skeleton with the proved majorants (`gamma_hand_total.py`) is still computed, not certified: the path trace, |W| and Re W on it, the sums and the sampling of s are floating point, and the exact peak height is used unless stated. The corner's zeros (`corner_zeros.py`): the first-order slide along the line (CZ1) is proved on paper (the mirror x ↔ 1 − x and two elementary integrals, one giving Si) and checked by numerical differentiation; the second-order lift c_k (CZ2) is numerical differentiation in mpmath at sampled k, with no closed form yet; the balance height (CZ4) is the leading term of Watson's lemma at each end, cited, not proved here, and the comparison with it is numerical; the following of the zeros (CZ3) is mpmath root finding at sampled p and k; the uniform bound on the remainder and the absence of zeros arriving from far out are not done. The closed-form floor (`corner_floor.py`) is derived on paper to first order from the next term of each end's expansion (Watson's lemma, cited); its p → 1 limit, c_k ≥ 1 − 1/(4k) for every k, is proved on paper (CF5: an exact identity from two contour rotations, a second-order expansion, and two pointwise inequalities); for p > 1 it rests on the margin Q ≥ 0 (CF6), checked numerically at real σ on sampled k and p, not proved, and the zero's small tilt off the real axis is not bounded; CF7's fact (i) is proved on paper for p ≤ 1.3618 (CF8) and (ii) for p ≤ 4/3 (`corner_four_thirds.py`, FC1 and FC2; first for p ≤ 1.2, CF9), with closing numbers evaluated in floating point from closed forms (the scripts print them); past those points, up to 1.618, both are checked on a grid only; the half-plane step below the line is on paper to p = 4/3 (FC3), its closing numbers in floating point too, and FC5 tests the steps at sampled points only; and the reduction from them to no real zero uses the first half-turn fact (proved above) and the exact identity; the comparison with the zeros is mpmath root finding at 20 digits at sampled k and p. The two-circle test (`gamma_two_circles.py`) is numerical only: mpmath quadrature at 20 digits of the two end pieces at sampled p and s; the end split is the contour shift of `ends_split.py`. The disc and half-plane tests (`gamma_true_distance.py`, `gamma_fine_checks.py`) are mpmath quadrature at 20 digits on sampled s; the half-plane finish by Phragmén–Lindelöf is a paper step whose growth conditions were not rechecked. The far-end check (`gamma_far_end.py`) is numerical only: mpmath quadrature at 20 digits on 45 sampled s per p and shape; the large-s share p^(1−p) is Watson's lemma, cited, not proved here. The bent-ray location (`gamma_bent_ray.py`) is proved on paper (the two path relations are exact, the bounds on log(1 − e^(−u)) are the disc of radius e^(−x) and, sharper, its exact range over each box by two derivative signs, the box monotonicities are one-line derivative signs, and the legs' outward and inward motion is a trap in ζ = 1/(e^u − 1) that rests on Fable's box lemma); none of it is in Lean; the sums over σ, the flat leg's sum, the constants E[g] and |m̂| and the sampling of s are floating point. The whole-number rebuild (`gamma_from_whole_numbers.py`) is proved on paper (the shift is one integration by parts, the far tail is chord ≤ arc and one Beta moment, Binet's sum is Robbins' step written as an area); the script checks it in mpmath at 30 digits at sampled a and s, comparing with mpmath's Beta and log Gamma only; not in Lean. The peak statement (`gamma_peak.py`) is proved on paper: the identity with Binet's function is a few lines of algebra; Binet's formula for complex z, the partial fractions of coth and Pólya's criterion are cited; the script only spot-checks each step (mpmath, 30 digits, sampled p, a and s). None of it is in Lean; Γ at complex points is not yet in the expression language. The steepest-crossing skeleton (`gamma_steep_centre.py`) uses two one-line paper bounds and a contour shift on paper; its integrals are floating-point sums on the path at 30 sampled s per p (edge a = p; a = p − ½ and p − 1 spot-checked at p = 4), not a proof. The average-of-the-phase centre (`gamma_mean_phase.py`) is an exact identity on paper (Φ̂/m̂ is the average of e^(isg) under the Gamma ratio's weight; E[g] from the Beta integral); its comparison with the true Φ̂ is floating point (a trapezoid sum on the real axis) at 30 sampled s ≤ 12 per p. The Kummer leash (`kummer_leash.py`) is numerical only: floating-point quadrature on Im w ≤ 400 (two grids agree to 4·10⁻⁷) and a ray method beyond, with the corner terms dropped as exponentially small; the slope-matched formula is derived by hand, and the half-turn bound is not proved. The monotone weight ratio (`kummer_disc.py`, D1) is proved on paper; the plain leash around p^(a−1) (D2) is numerical only. The middle-of-the-axis check (`kummer_window.py`) is numerical: the start bound (W1) uses exact Beta moments and the classical alternating Taylor bounds of the cosine, checked on a grid of Im w ≤ 14 at sampled (p, a); the far bound (W2) is the two-end split with floating-point Gauss–Laguerre quadrature on 8 ≤ Im w ≤ 10⁴, and the step past 10⁴ is argued from the leading end terms, not checked. Its zero-free partner and the Rouché step are the Lean theorems `mom_ne_zero` and `no_zero_of_rouche_slit`. The factorization c = p^(a−1)·m·K^(a−1) and the far-end expansion of K (`kummer_hand.py`, H1–H2) are proved on paper (a few lines of algebra) and checked numerically; the pointwise far bound (H3) is floating-point quadrature on 150 sampled Im w per (p, a) and uses the exact size of the 1 end of M, not yet a hand lower bound; the near reach (H4) is exact Beta moments at 60 digits on a grid of step 0.05; only a = p and a = p − ½ at eight values of p are sampled. The corner limit (`kummer_corner.py`, KC1–KC4) is a leading-order expansion done on paper (first order in p − 1 for log K, the antisymmetry of |M1| − |M0|), evaluated by floating-point quadrature at sampled Im w from 1 to 10⁹ and compared with the exact bound at p = 1.05, 1.01 and 1.002; the far-out behaviour at fixed p is sampled to Im w = 10⁸⁰; none of it is a proof yet, and the error terms are not bounded.

**Known vs new.** Counting zeros by continuation and boundary winding is classical. Reducing this Lee–Yang cutoff to
a one-way winding of V on the imaginary axis, and the pattern that the winding is slowest at the start, are ours as
far as we know (novelty unsure, not searched). Laguerre's lemma, the Gauss–Lucas theorem and the Pólya class are
classical; using them to carry the model to the real weight through the roots of h, and the edge at p = 7, are ours
(novelty unsure). At p = 2 the result is weaker than what's known: there G is a Bessel function and is real-rooted for
every a. Comparing with the straightened transform K (a Beta integral), the disc bound with Phragmén–Lindelöf in place of
Rouché, and the certified sweep for 8 ≤ p ≤ 50 are ours (novelty unsure, not searched); certified ball arithmetic
for zero-free regions is a standard technique. The slope-matched Kummer model and its half-turn test are ours (novelty unsure, not searched); Rouché in slit form is a standard variant. Centring a saddle-point expansion at the exact mean (here ψ(1 + a + is) − ψ(1 + is)) so the first-order term vanishes is a standard move in asymptotics; using it to close this chain from p = 4 is ours (novelty unsure, not searched).

### N3, composition count. Does composing explain the a ≤ p cutoff? Partly

*Added to main Dec 14, 2026; the work is from Dec 8. The wall test below came the
next day and goes further: it pulls rim order apart from the composition count and finds rim order is what sets the
cutoff. This section stays as the first, partial answer.*

Test (Dec 8): composing functions a set number of times is just function composition, and doubling the quaternions
to get the octonions is itself a composition. Two hypotheses came out of that: that composing up to p
times keeps every zero real and past that some go complex, and that the Cayley–Dickson ladder loses properties in the same
way. Checks: `composition_check.py` → `composition_check_output.txt`, `composition_check.json`, **7 of 7 pass** (476 s,
run by hand, not in CI; zeros as roots of the Taylor polynomial in 1,200-bit ball arithmetic). Pictures:
`figures_composition.py` → figures 53 to 55.

**Short answer: partly, and the part it explains is known math.** Counting compositions gives a clean reason the edge sits
at a = p: each composition lowers the rim's wave by one power of s, while the centre's kink term, born at the first
composition, stays at s^−(p+1), so the wave loses exactly when a passes p. That picture predicts where the first zero leaves
the line to within 0.08. But the edge is a smooth slope in a, not a whole number of steps; it is Erdélyi's endpoint
expansion read one step at a time (a reframing); no single composition keeps zeros real on its own (Pólya–Schur); and it
doesn't touch the open near zone. All of this is checked numerically only: it locates the cutoff, it doesn't prove it.

#### How the test went

1. **One composition is one averaging.** Composing −xᵖ once more multiplies the weight by 1 − xᵖ, and on the field
   function that is an exact smoothing: G_(a+1)(s) = (κ − 1) s^(−κ) ∫₀ˢ r^(κ−1) G_a(r) dr with κ = (a + 1)p + 1. On the
   Taylor coefficients in u = s² it multiplies the n-th one by (a + 1)p / (2n + κ). It starts from the same place at every
   p: with nothing composed, G_0 = sin(s)/s (Q1, exact).
2. **First idea: a single step keeps zeros real while a ≤ p. It doesn't.** A step that keeps every real-rooted function
   real-rooted would be a multiplier sequence. By Pólya and Schur's 1914 test, the factor 1/(n + β) is one only if
   Φ(x) = Σ xⁿ / (n! (n + β)) has only real zeros of the right kind, and Φ = ∫₀¹ t^(β−1) e^(tx) dt is positive on the whole
   real line, so it has none there and only complex ones (Q2: 14 to 18 zeros in |x| < 60, none real, for every β tried;
   (1 + x)¹² under the step weights gets 12 complex roots). The step back down, the factor n + β, is a multiplier sequence
   (Φ = (x + β)eˣ). So un-composing is always safe and composing never is on its own. That is the step identity the page
   already uses, (a + 1)p·G_a = (s d/ds + κ)·G_(a+1), seen from the other side. **This idea missed:** the a ≤ p edge can't
   come from the step itself.
3. **What the count does do: one power per composition.** Far out, G_a is a wave from the rim, p^a Γ(a + 1) s^−(a+1), plus
   the centre's push, a Γ(p + 1) sin(πp/2) s^−(p+1). Each composition takes one power off the wave. The centre term appears
   with the first composition (G_0 has none), keeps its power, and only grows by (a + 1)/a. So the wave starts on top and
   the centre term catches it after p compositions (Q3: wave slopes −2.006, −3.012, −4.020, −5.029, −6.039 at a = 1 to 5;
   centre slope −4.03 at p = 3 and −3.52 at p = 2.5; centre size −6.08a against −6a at p = 3). At even p, sin(πp/2) = 0,
   there is no centre term, and nothing ever catches the wave (no off-line zeros at p = 2, 4 far past a = p).
4. **The count is continuous.** Nothing happens at whole numbers. Just below the edge (a = p − 0.02) no zero is off the
   line, and the first break inside |s| < R lands where the two-part picture says,
   (a − p) ln R = ln(p^a Γ(a + 1)) − ln(a Γ(p + 1) |sin(πp/2)|), within 0.08 at p = 1.25, 1.5, 1.75, 2.5 and 3 for R = 50,
   100 and 150 (Q4, figure 53D). One whole composition past the edge breaks most of the zeros at once: at p = 1.5, a = 1 has
   0 of 31 off the line and a = 2 has 30 of 30 (Q5).
5. **Cayley–Dickson: an analogy only.** Composing two copies of a level gives the split numbers, never the next doubling,
   so the ladder toward the octonions isn't a composition count (Q6, figure 55B).
6. **Polish.** Newton on the series moves no off-line zero by more than 1e−8, and the series matches scipy quadrature
   to 9e−16 (Q7).

![Zeros as a crosses p](figures/fig53-lee-yang-composition-zeros.png)

**Figure 53.** (A) p = 1.5: real parts of the zeros as a grows; red ones are off the line. They leave just past a = p
(dashed), not at a whole number (dotted). (B) The s-plane at a = 1.45, 1.6, 1.8, 2.0. (C) The same at p = 3. (D) First
break inside |s| < R, measured (dots) against the two-part picture (lines): it creeps down to a = p as R grows.

![Wave against centre term](figures/fig54-lee-yang-composition-mechanism.png)

**Figure 54.** (A) p = 3: the rim wave (solid) drops one power per composition; the centre term (dashed) keeps its slope
and crosses the wave at a = p. (B) The two exponents, −(a + 1) and −(p + 1), with measured slopes, at p = 1.5, 2.5, 3.
(C) s⁴ G_a at p = 3 for a = 4 and 5 settles on −6a: the centre term, read straight off the function.

![Composition against doubling](figures/fig55-lee-yang-composition-vs-doubling.png)

**Figure 55.** (A) The Pólya–Schur test: the step up's Φ_β has only complex zeros (circles); the step down has one real
zero at −β (squares). (B) What each doubling keeps and loses, against what the Lee–Yang composites need. (C) The (p, a)
map: the edge a = p is a slope, not the stairs a whole-number count would draw; at even p (vertical lines) there is no
edge.

#### Verdicts

- **Composition count and the a ≤ p cutoff: a reframing, not a lead on its own.** The count is the natural induction
  variable and it gives the clearest reason the edge is at a = p: the wave loses one power per composition, the kink term
  doesn't. That answers this page's open question ("does composition explain the a ≤ p cutoff?") as: it explains *where*
  the cutoff is, through the kink of order p meeting the count; it doesn't prove the holding side, because the step alone
  keeps nothing real and the near zone is untouched. Label: **adapted** (known asymptotics, read through the operation's
  composition). Worth keeping as a bound: composition alone can't carry Lee–Yang. Proving the holding side is future
  work, taken up in the sections below.

#### Assumptions

- Zeros are roots of the Taylor polynomial in u = s², truncated at N = 1.6R + 40 terms and counted inside |s| < R, in
  1,200-bit ball arithmetic. This is numerical evidence, not interval-certified like the near-zone boxes.
- The far-out picture (wave plus centre term) is Erdélyi's endpoint expansion, taken as known (unproven here); the break
  prediction keeps only the leading term of each.
- The Pólya–Schur zeros of Φ_β are counted in |x| < 60 only; that Φ_β has no real zeros is proved above (Φ_β > 0).
- Non-whole a reads (1 − xᵖ)^a through the lift (1 + u)^a − 1, as in N3.

#### Known vs new

- **Known:** the step identity and the averaging (one integration by parts; Bessel recurrence at p = 2); Pólya–Schur
  multiplier sequences (1914); the endpoint asymptotics (Erdélyi); Cayley–Dickson and its losses; split doubling.
- **Ours:** reading the a ≤ p edge as "one power of the wave per composition against a fixed kink term", and the
  first-break formula checked against measured breaks. Both are reframings of known asymptotics. That the step up is
  not a multiplier sequence follows in two lines from Pólya–Schur; we didn't find it stated for this family, but expect it
  is known.

**Checks** (`composition_check.py`, **7 of 7 pass**):

| Check | What | Result |
|---|---|---|
| Q1 | one composition = one averaging; G_0 = sin(s)/s at p = 1.25, 1.5, 3, 7.5 | gap 0 |
| Q2 | step up is not a multiplier sequence (Φ_β zeros, 8 values of β); step down is | 0 real zeros; identity exact |
| Q3 | wave drops one power per composition, centre term stays at s^−(p+1), none at p = 4 | slopes within 0.04 |
| Q4 | first break vs the two-part picture, p = 1.25 to 3, R = 50, 100, 150; none at a = p − 0.02 or at even p | within 0.08 |
| Q5 | one whole composition past the edge: p = 1.5, a = 1 → 2; p = 3, a = 3.5 → 4.5 | 0 of 31 → 30 of 30; 0 of 30 → 18 of 29 |
| Q6 | Cayley–Dickson ladder, lift at every level, side-by-side ∘_k = split doubling, powers group | all as stated |
| Q7 | Newton on off-line zeros; series against quadrature | moves 0; gap 9e−16 |

### N3, the wall test. Why a must stay at or below p

Two routes to proving the rule were both tried (Dec 8, 2026). Route 2 was to read the rim of the ball as
the operation's wall and turn the dial k. After the first pass the work switched to confirming that k is only a rescaling,
keep that as a negative result, and look at a against p instead. **Short answer: the cutoff is a race between how fast
the weight vanishes at the rim and how sharp its kink is at the centre. Counting compositions isn't what sets the limit.
A test that pulls the two apart moves the cutoff exactly as the race predicts, in 11 of 11 cases. All of this is
checked numerically only.**

![The wall race](figures/fig31-lee-yang-wall-race.png)

*Figure 31. Left: the weight at p = 1.5. Near the centre it is 1 − a|x|^p, a kink of order p. At the rim each extra
composition makes it vanish one order faster. Middle: add a smooth factor (1 − x²)^b, which raises the rim order to
a + b and leaves the kink alone. Zeros stay real (blue) below the line a + b = p and leave it (red) above. Circles are
judged against a + b = 1.5 and squares against a + b = 3. Right: stop the path short of the wall (k < 1 on [0, 1]). The
weight then jumps at the rim, and the clean cutoff at a = p is gone.*

- **k is only a rescaling (kept as a negative result).** With the domain cut where the path meets the wall,
  x = k^(−1/p), substituting x = k^(−1/p) y gives G_k(s) = k^(−1/p) G_1(s k^(−1/p)) exactly. Turning k stretches the
  picture and leaves the cutoff where it was. Quadrature agrees to 33 digits (W1).
- **The race.** Far out on the real line G is the sum of two pieces: one from the rim, of size
  p^a Γ(a + 1) s^(−(a+1)), and one from the kink, of size a Γ(p + 1) |sin(πp/2)| s^(−(p+1)). The rim piece is an
  oscillation with real zeros. While a ≤ p it is the bigger of the two and its zeros stay real. Once a > p the kink
  piece wins far out and pulls zeros off the line. This is the far-field picture the break input already uses.
- **The test that separates the two.** Take the weight (1 − x^p)^a (1 − x²)^b. The second factor is smooth at the centre,
  so the kink is still a|x|^p, but the rim now vanishes to order a + b. If the composition count mattered by itself, b
  would change nothing. If rim order is what matters, the rule should become a + b ≤ p. Ten of the 11 cases match inside
  |s| < 40 (W3). The eleventh, p = 1.5 with a = b = 1, predicts its first off-line zeros near |s| = 41, just past the
  window. Out to |s| = 75 it has 20 of them (W4).
- **Why only at the wall.** With k < 1 on a fixed domain the path stops short of −1/k, the weight jumps at the rim, and
  the rim piece becomes order s^(−1). The cutoff then drifts with k (W2, Figure 31 right). So the clean rule a ≤ p
  exists because the path ends on the wall, and each composition adds one order of vanishing there.
- **Even p.** sin(πp/2) = 0, so there is no kink piece, which is why even p holds for every a (Pólya 1927).
- **Near the cutoff the window is too small.** At p = 3, a = 3.5 the off-line zeros start beyond |s| = 40, so W2 shows
  all real there. The race only decides far out, which is why the near zone needed its own certificates.

**What it means for the proof.** The rule reads as "total vanishing order at the wall ≤ order of the centre kink". That
suggests a wider statement worth stating: for weights (1 − x^p)^a h(x) with h smooth, even and positive, vanishing to
order b at the rim, zeros stay real iff a + b ≤ p (non-even p). The breaking half should follow from the same far-field
argument as the break input. The holding half is a new open question; nothing here proves it.

**Assumptions.** Numerical only: zero counts by the argument principle with 70 to 88-digit series sums. The far-field
sizes are the standard endpoint asymptotics of a Fourier integral, not re-derived here.

**Known vs new.** The rescaling is a one-line substitution (known). The endpoint race is classical asymptotics
(Erdélyi). Reading the cutoff as rim order against kink order, and the a + b ≤ p prediction it gives, I have not found
in print: novelty unsure.

**Checks** (`wall_check.py` → `wall_check_output.txt`, **3 of 3 pass**; W2 is recorded with no pass mark):

| Check | What | Result |
|---|---|---|
| W1 | rescaling identity with the domain cut at the wall, 6 points | gap 8e-34 |
| W2 | path stopped short, k = 1, 0.9, 0.5 at p = 1.5 and 3 | cutoff drifts with k |
| W3 | (1 − x^p)^a (1 − x²)^b, 11 cases, \|s\| < 40 | 10 of 10 in-window match a + b ≤ p |
| W4 | p = 1.5, a = b = 1, \|s\| < 75 | 20 zeros off the line, as predicted |

---

## The polishing step

Every numerical fit or search now ends with a cheap exact step, and its cost is recorded:

| Check | What gets polished | Result | Cost |
|---|---|---|---|
| P1 | Moving the centre (C1): exact Bayes scaling and exact Lorentz boost replace least squares | 4e-16, 3e-16 | 2 ms |
| P2 | CHSH angles (C2): local optimiser from the search's best point, compared with the closed form | 4e-16 | 0.72 s |
| P3 | Norm-keeping maps (C3): exact rotation and stochastic matrix | 4e-16, 9e-16 | under 1 ms |
| P4 | Ordering fractions (C1, C12): exact end values 1/4 and 0.2286, plus an error bar | ±0.003 | 0.57 s |
| P5 | Lee–Yang zeros (C9): Newton steps on the octahedron and ball zeros | 7.4977 + 2.7687i; 4.4934 | 3 ms |
| P6 | Gauss–Bonnet (C7): half-resolution recheck of the total | 1.000000 | 11 ms |

| N1 | Bell floor: exact corner check on polygons, local optimiser on smooth shapes and 3D p-balls | 1e-8 | 5.8 s |
| N2 | Fermat at rational p: exact search with whole-number arithmetic | exact | 0.1 s |
| N3 | Lee–Yang: exact zero count in a disc with mpmath | exact | 13.5 s |
| N3 proof | Lee–Yang proof checks: identity, slope, p = 4 operator, 12 disc counts | exact | 34 s |
| N3 sliding | Lee–Yang zeros refined with findroot, alternation rechecked | moves ≤ 0.025 | 1.9 s |
| N3 identity | step identity checked coefficient by coefficient at 50 digits; zeros refined with findroot | exact | under 1 s, of the 20 s run |
| N3 strip | zeros refined with findroot; lobes by direct quadrature against the identity | gap 2e-39 | 1.2 s |
| N3 lobe law | first lobes by direct quadrature against the identity; zeros refined | all 50 digits | under 2 s, of the 97 s run |
| N3 p = 3 | contour formula against the defining integral, 4 spot checks | gap 1e-32 | under 1 s, of the 205 s run |
| N3 refactor | contour formula at non-whole p against the defining integral | gap 7e-10 | under 1 s, of the 244 s run |
| N3 far bounds | every far-zone bound against exact quadrature, 136 points | closest 0.94 of the bound | about a minute, of the 779 s run |
| N3 near zone | surrogate enclosures against direct quadrature, 12 random points | all inside, widest 3.9e-9 | about 2 s, of the 202 s run |
| N3 near zone to p = 8 | the same, for 5 ≤ p ≤ 8 | all inside, widest 2.9e-14 | about 3 s, of the 6,913 s run |
| N3 even from Pólya | coefficient identity against direct quadrature, 7 cases | gap ≤ 1e-79 | about 10 s, of the 852 s run |
| N3 pendulum | 1D ring zeros by high-precision polynomial roots against the closed form | 2e-12 | about 5 s, of the 95 s run |
| N3 every-p start | zeros of F refined by Newton to the noise floor (about 1e-5 in position) | heights match (p − 1) ln p | about 60 s, of the 355 s run |

**Total: 1.3 seconds** for the survey's checks and **19.4 seconds** for the new-law pass, on top of their own runs.

---

## Files

- `laws.py` → `laws.json`: the 49 groups with Lean modules, shape, verdict and candidate.
- `checks.py` → `checks_output.txt`, `results.json`: 46 checks (M, K, S, B, C, D, E, F, G, H, I, J, P).
- `figures.py` → `figures/`: figures 0–12.
- `new_laws.py` → `new_laws.json`: 9 checks for the new-law pass (N1–N3, N5). `figures_new.py` → figures 13–15.
- `proof_checks.py` → `proof_checks.json`, `proof_checks_output.txt`: 4 checks for the Lee–Yang proof. `figures_proof.py` → figure 16.
- `interlace_check.py` → `interlace_check.json`; `interlace_summary.py` → `interlace_output.txt`: 4 checks for the sliding route. `figures_interlace.py` → figure 17.
- `identity_check.py` → `identity_check.json`, `identity_output.txt`: 4 checks for the step identity. `figures_identity.py` → figure 18. `../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangStep.lean`: Lean statements, built by CI with the Mathlib map.
- `strip_check.py` → `strip_check.json`, `strip_output.txt`: 5 checks for the top strip. `figures_strip.py` → figure 19.
- `lobe_law_check.py` → `lobe_law_check.json`, `lobe_law_output.txt`: 5 checks for the lobe law. `figures_lobe_law.py` → figure 20.
- `p3_certificate.py` → `p3_certificate.json`, `p3_certificate_output.txt`: the 5-part certificate for p = 3. `figures_p3.py` → figure 21.
  `../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangP3.lean`: the p = 3 statements (statements only), built by CI with the Mathlib map.
- `../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangP3Constants.lean`: Lean proofs behind the whole-number constants 2 and 6, and the exact fractions.
- `../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangCore.lean`: the shared Lean core (toolkit, core theorem, p = 1, 2, 3 instances), built by CI with the Mathlib map.
- `general_p_far.py` → `general_p_far.json`, `general_p_far_output.txt`: the far-zone scan across roundness. `figures_refactor.py` → figure 22.
- `far_bounds_p.py` → `far_bounds_p.json`, `far_bounds_p_output.txt`: the far-zone bounds as formulas in p and the certified takeover T*(p). `figures_far_p.py` → figure 23.
- `near_zone_p.py` → `near_zone_p.json`, `near_zone_p_output.txt`: the near zone boxed for every 1.1 ≤ p ≤ 5, so the rule is proved there with the far bounds. `figures_near_p.py` → figure 24.
- `near_zone_p.py` with `NZ_RANGE=5-8` → `near_zone_p58.json`, `near_zone_p58_output.txt`: the near zone for 5 ≤ p ≤ 8. `figures_near_p58.py` → figure 25.
- `../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangNearZone.lean`: the near-zone reasoning in Lean (Taylor cell bound, run certificates, near + far, `rule_range`), required in CI. `figures_near_lean.py` → figure 26.
- `even_p_check.py` → `even_p_check.json`, `even_p_check_output.txt`: the p = 4 reduction above a = 4 and its numerical evidence. `figures_even_p.py` → figure 27.
- `even_p_proof_check.py` → `even_p_proof_check.json`, `even_p_proof_check_output.txt`: the even-p proof from Pólya's end (coefficient identity, Wright zeros, zero counts at p = 10 and 12, non-even contrast). `figures_even_proof.py` → figure 28.
- `pendulum_leeyang_check.py` → `pendulum_leeyang_check.json`, `pendulum_leeyang_check_output.txt`: the pendulum picture against the Lee–Yang work (dial gas transition as the separatrix, halfway lines, edge crowding). `figures_pendulum_leeyang.py` → figure 29.
- `hb_check.py` → `hb_check.json`, `hb_check_output.txt`: the every-p starting point (s·G = Im F, Hermite–Biehler, no zeros of F below the real line across the top strip, zero heights). `figures_hb.py` → figure 30.
- `composition_check.py` → `composition_check.json`, `composition_check_output.txt`: N3, composition count (one
  composition as one averaging, the Pólya–Schur test, wave against kink term, Cayley–Dickson; 476 s, by hand, needs
  python-flint). `figures_composition.py` → figures 53 to 55.
- `wall_check.py` → `wall_check.json`, `wall_check_output.txt`: the wall test (k as a rescaling, path stopped short of the wall, the rim-order test with (1 − x²)^b). `figures_wall.py` → figure 31.
- `../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangPolya.lean`: the base case from Pólya 1918 (Pólya's theorem cited, the rest proved). `../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangCompose.lean`: the climb as one more composition.
- `beta_model_check.py` → `beta_model_check_output.txt`: the Beta (Kummer) model of the slope, and cut weights that fail (2 checks).
- `bridge_check.py` → `bridge_check_output.txt`: the bridge to the real weight: one-way winding on the imaginary axis, its reversal past the cutoff, and two kept misses, the axis energy identity with where it breaks, the root-factor route that proves whole-number p ≤ 6, the
rising-multiplier miss, the step down in a, what fractional a ran into, the helix comparison against the model, and the one-formula Gamma comparison (11 checks).
- `gamma_limit.py`, `gamma_limit_output.txt`: the large-p limit of the disc ratio (section N3, "Every p at once: the limit"): the interval check of e^stretch < 2 cos(turn) for every σ, certified finite-p values against the limit, and the numerical absolute-value test along the saddle path; a few seconds, run by hand.
- `gamma_ray.py`, `gamma_ray_output.txt`: the one-ray size-only bound with the e^Z comparator (section N3, "Toward a hand proof: one ray"); floating point only; several minutes, run by hand.
- `gamma_chain.py`, `gamma_chain_output.txt`: checks for the chain form (the chain lemma at k = ±1, A(1) = −δ, the curvature identity); mpmath, seconds.
- `gamma_links.py`, `gamma_links_output.txt`: checks for links 1 to 3 of the chain (turn bound past the saddle, the Stirling chain for the main term, the digamma term); mpmath, about a minute.
- `gamma_onehump.py`, `gamma_onehump_output.txt`: the one-hump inequality (link 1): random checks of each step against the definitions, the small-y polynomial in exact fractions, 2,080 interval-arithmetic cells on 1/10 ≤ y ≤ e⁶, and the large-y constant; seconds. `figures_onehump.py` → `figures/fig34-lee-yang-one-hump.png`.
- `gamma_chain_total.py`, `gamma_chain_total_output.txt`: all four links joined at k = 1, the largest total over s and c for p from 8 to 10⁶; floating point; a few minutes, run by hand. `figures_chain.py` → `figures/fig33-lee-yang-chain.png`.
- `gamma_chain_closed.py`, `gamma_chain_closed_output.txt`: the joined chain with no quadrature (each integral replaced by a finite sum of exact upper bounds), the largest total over s and c for p from 50 to 10⁹, with the quadrature value at the same point for comparison, and a spot check that |Im X| stays under B along the ray; floating point; about fifteen minutes, run by hand. `figures_chain_closed.py` → `figures/fig35-lee-yang-chain-closed.png`.
- `gamma_chain_uniform.py`, `gamma_chain_uniform_output.txt`: the joined chain with one formula per piece (no grid), numerical spot checks of each one-step inequality behind it, and the largest total over s and c for p from 300 to 10¹², with the grid value at the same point; floating point; about two minutes, run by hand. `figures_chain_uniform.py` → `figures/fig36-lee-yang-chain-uniform.png`.
- `gamma_poisson.py`, `gamma_poisson_output.txt`: the Poisson identity checked against the certified values, and how far the true ratio is from the closed form exp(i·s·h′(is)²/(2p)) for p from 10 to 800 (about 1.15/p); ball values plus floating point; about a minute, run by hand. `figures_poisson.py` → `figures/fig37-lee-yang-poisson.png`.
- `ends_split.py`, `ends_split_output.txt`: the two ends of the rim written exactly (E1), the race at p = 3, a = 4 (E2), the push under the wave at every peak (E3) and the dot test with its small-s miss (E4); floating point; a few minutes, run by hand.
- `small_s_centres.py`, `small_s_centres_output.txt`: the first half-turn sanity check and the three centres for small s (two-end, Gamma, corrected Gamma) for p from 1.2 to 4.5 at a = p; floating point; about ten minutes, run by hand. `figures_ends.py` → `figures/fig38-lee-yang-race.png`, `figures/fig39-lee-yang-dot.png`, `figures/fig40-lee-yang-centres.png` (fig40 reads the saved output).
- `centre_cause.py`, `centre_cause_output.txt`: why each small-s centre fails: zeros of the far piece reaching the real line, and the corrected Gamma centre's miss of about 2.3/p; floating point; about five minutes, run by hand. `figures_cause.py` → `figures/fig41-lee-yang-centre-cause.png`.
- `rotate_split.py`, `rotate_split_output.txt`: the split that meets at the complex corner e^(2πi/p): the identity (R1) and the dot test for p from 2.05 to 30 (R2); floating point; about fifteen minutes, run by hand. `figures_rotate.py` → `figures/fig42-lee-yang-corner-meet.png`.
- `middle_region.py`, `middle_region_output.txt`: the three regions set by where the corner sits; the hand bound on the corner's piece (M1) and its margin across the middle region (M2); the straight split at the edge p = 8/3 (M3); floating point; about fifteen minutes, run by hand. `figures_regions.py` → `figures/fig43-lee-yang-regions.png`.
- `low_road.py`, `low_road_output.txt`: the Gamma centre's size-only bound along the steepest-descent path, stopped at the unit circle; passes at middle s, fails at large s (kept as a miss); floating point; run by hand, stopped after p = 4.
- `far_stretch.py`, `far_stretch_output.txt`: the far piece's middle stretch; where L/|J| peaks (S1) and whether |K| = |J|/s is log-convex (S2), which decides whether "tilt" can apply; floating point; about ten minutes, run by hand. `figures_window.py` → `figures/fig44-lee-yang-far-stretch.png`.
- `hand_skeleton.py`, `hand_skeleton_output.txt`: the hand-proof skeleton around the exact average; the three one-line bounds at sample points (H1) and the worst kept bound over s at p = 4, 5, 8, 20 (H2); floating point; under a minute, run by hand.
- `gamma_mean_phase.py`, `gamma_mean_phase_output.txt`: the centre m̂·e^(is E[g]) (the average of the phase, a Gamma-function ratio) against the Dec 11 centre m̂e^Z, both measured against the true Φ̂ at p = 4 to 1000; floating point; a few minutes, run by hand.
- `figures_mean_phase.py`: draws Figure 47 (`figures/fig47-lee-yang-mean-phase.png`) from `gamma_mean_phase_output.txt`.
- `gamma_steep_centre.py`, `gamma_steep_centre_output.txt`: the two-bound skeleton around the average-of-the-phase centre on a path crossing the peak at its steepest angle; worst kept bound and absolute mass over s at p = 4 to 10⁴; floating point; a few minutes, run by hand.
- `figures_steep_centre.py`: draws Figure 48 (`figures/fig48-lee-yang-steep-centre.png`) from `gamma_steep_centre_output.txt` and the H2 numbers of `hand_skeleton_output.txt`.
- `gamma_bell.py`, `gamma_bell_output.txt`: the bell-curve comparison: the peak statement (B1), the bell statement with one β (B2) and the skeleton summed with those majorants (B3); floating point; about ten minutes, run by hand.
- `figures_bell.py`: draws Figure 49 (`figures/fig49-lee-yang-bell.png`) from the formulas in `gamma_bell.py`.
- `gamma_steep_path.py`, `gamma_steep_path_output.txt`: the skeleton on the exact steepest path, with the stretch bounds j ≤ 1 (backward) and j ≤ 1 + √(1+1/q)σ (forward) tested along the traced path; floating point; under ten seconds, run by hand.
- `figures_steep_path.py`: draws Figure 52 (`figures/fig52-lee-yang-steep-stretch.png`) from the paths traced by `gamma_steep_path.py`.
- `gamma_peak.py`, `gamma_peak_output.txt`: checks each step of the hand proof of the peak statement (B1): the exact identity with Binet's function, the kernel's partial fractions and the sign of the two areas; mpmath at 30 digits; under a second.
- `figures_peak.py`: draws Figure 56 (`figures/fig56-lee-yang-peak-proof.png`) from the functions in `gamma_peak.py`.
- `gamma_far_end.py`, `gamma_far_end_output.txt`: the true distance between the slope transform and the Gamma centre, with no bounds, down to p = 1.1, and its large-s limit p^(1−p); mpmath, 20 digits; a few minutes, run by hand.
- `figures_far_end.py`: draws Figure 57 (`figures/fig57-lee-yang-far-leg.png`).
- `gamma_stretch.py`: the real comparison function Ψ_L and the forward stretch majorant J (Dec 16). `gamma_stretch_check.py`, `gamma_stretch_check_output.txt`: checks S0 to S6 of the stretch lemmas along traced paths at 574 parameter sets; floating point; run by hand.
- `gamma_stretch_lemmas.py`, `gamma_stretch_lemmas_output.txt`: the two stretch lemmas tested as inequalities on their regions at 20,000 random points off the path; under a second.
- `gamma_from_whole_numbers.py`, `gamma_from_whole_numbers_output.txt`: the centre B(1 + is, a) from the shift by parts and whole-number Beta values, Binet's function as Robbins' step summed, and the term-by-term miss of B1; under a minute.
- `gamma_bent_ray.py`, `gamma_bent_ray_output.txt`: the steepest path located by hand (the straight ray bent by q·log(1 − e^(−u)), boxed at each σ) and the remainder total on those boxes; the trap's walls checked at 200,000 random points and the outward legs on 360 traced paths; about eleven minutes on four cores.
- `figures_bent_ray.py`: draws Figure 62 (the path and its boxes at p = 2).
- `gamma_hand_total.py`, `gamma_hand_total_output.txt`, `gamma_hand_total.json`: the steepest-path skeleton with the proved majorants, old and new switchable (`stretch='line', cut='old', taylor='max'` gives the old one); minutes, run by hand.
- `gamma_true_distance.py`, `gamma_true_distance_output.txt`, `gamma_true_distance.json`: F/centre by quadrature, the disc and half-plane tests. Its `centre` is shared with `gamma_two_circles.py`.
- `corner_zeros.py`, `corner_zeros_output.txt`: the zeros of F at the corner p = a = 1: the exact first-order slide (CZ1), the second-order lift c_k (CZ2), the zeros followed out to p = 1.5 (CZ3) and compared with the balance height (p − 1) ln p / p (CZ4); mpmath, about four minutes, run by hand. `figures_corner_zeros.py` → `figures/fig63-lee-yang-corner-zeros.png`.
- `corner_floor.py`, `corner_floor_output.txt`: the closed-form floor c(k, p) = 1 + Γ(2p) cos(πp/2)/(Γ(p) ln p (π(2k + p − 1))^p) under the zeros' lift, checked against them for k up to 40 and p up to 2.5 (CF1, CF2), the exact identity (CF3), c_k in closed form (CF4), the p = 1 floor's two positive pieces (CF5) and the margin for p > 1 (CF6); mpmath, about a minute, run by hand. `figures_corner_floor.py` → `figures/fig64-lee-yang-corner-floor.png`; `figures_corner_floor_proof.py` → `figures/fig65-lee-yang-floor-proof.png`. CF7 checks the two pointwise facts behind no real zero for 1 < p ≤ 1.618, CF8 and CF9 their hand proofs ((i) for p ≤ 1.3618, (ii) for p ≤ 1.2), and CF10 the lower half-plane; `corner_stretch.py`, `corner_stretch_output.txt`: the first tries at (ii) toward p = 4/3, kept as the record (the half t ≤ 1, ST2; the half t ≥ 1, a miss, ST3; the one formula before it was closed, ST4 and ST5); `strip_monotone.py`, `strip_monotone_output.txt`: the strip 1 ≤ a ≤ p by monotonicity in a (SM1, SM4, SM5 and SM7 are still used; SM2 and SM6 are the first size bound, which closed it to p ≤ 1.15); `corner_four_thirds.py`, `corner_four_thirds_output.txt`: the closing numbers of the edge proof to p = 4/3 and of the strip to 6/5 (FC1 to FC4), with sampled checks (FC5), under a minute, run by hand; `figures_corner_bend.py` → `figures/fig67-lee-yang-one-bend.png`; `figures_corner_line_free.py` → `figures/fig66-lee-yang-line-free.png`.
- `gamma_two_circles.py`, `gamma_two_circles_output.txt`: the two circles around the Gamma centre (TC1) and the first wave near p = 1 where both lose their margin (TC2); mpmath, about four minutes on four cores, run by hand. `gamma_fine_checks.py`, `gamma_fine_checks_output.txt`: finer scans in s near the crossing and near p = 1.
- `figures_stretch.py`: draws Figures 58 to 61 from the two JSON files.
- `gamma_chain_exact.py`, `gamma_chain_exact_output.txt`: certified single-point bounds on the exact-average remainder, ball arithmetic; about two minutes on four cores, run by hand.
- `gamma_chain_mean.py`, `gamma_chain_mean_output.txt`: the chain with its centre at the exact average; pointwise checks of the re-centred bounds (M1), the worst total over s for p from 4 to 10⁴ (M2) and where it stops below 4 (M3); floating point; about four minutes on four cores, run by hand. `figures_chain_mean.py` → `figures/fig46-lee-yang-chain-mean.png`.
- `kummer_leash.py`, `kummer_leash_output.txt`: the Kummer leash; same-a model (K1), the slope-matched formula across the strip (K2) and where it runs out (K3), a refit at p = 25 (K4), moment matching (K5), circles (K6) and far out by the ray method (K7); floating point; about five minutes, run by hand. `figures_kummer_leash.py` → `figures/fig45-lee-yang-kummer-leash.png`.
- `kummer_disc.py`, `kummer_disc_output.txt`: the weight ratio c/m is monotone (D1, proved on paper, checked) and the plain leash around p^(a−1) holds to p = 5 (D2); floating point; about a minute, run by hand.
- `kummer_window.py`, `kummer_window_output.txt`: the middle of the axis for 1 < p < 4; the exact-moment start bound to Im w = 14 (W1), the two-end far bound from 10.2 (W2) and their overlap (W3); mpmath at 90 digits and floating point; about ten minutes, run by hand.
- `kummer_hand.py`, `kummer_hand_output.txt`, `kummer_hand_data.csv`: toward a hand proof below p = 4; the factorization through K (H1), the far-end cancellation (H2), the far bound with each end piece pointwise (H3), the near reach with 5, 7 and 9 cosine terms (H4), their overlap (H5) and a kept miss (H6); floating point and mpmath at 60 digits; a few minutes, run by hand. `figures_kummer_hand.py` → `figures/fig50-lee-yang-kummer-hand.png`.
- `kummer_corner.py`, `kummer_corner_output.txt`: the corner of the Kummer strip, p → 1: the exact limit S1 of the two-end bound (KC1), the exact bound approaching it (KC2), the gap between the two ends of M (KC3) and the far-out cap p^(1−p) (KC4); floating point, about two minutes, run by hand. `figures_kummer_corner.py` → `figures/fig51-lee-yang-kummer-corner.png`.
- `gamma_rouche_cert.py`, `gamma_rouche_cert.json`, `gamma_rouche_cert_output.txt`: the certified disc bound |Φ − K| < |K| on the imaginary axis for 8 ≤ p ≤ 50 and p − 1 ≤ a ≤ p (section N3, "A proof up to p = 50"); about 35 minutes on 4 cores, run by hand, not in CI; `--quick` reruns a few boxes and far cells in seconds, `--far` rechecks every far threshold in about a minute; one saved line per slab in `gamma_rouche_slabs/`.
- `zero_curve_check.py` → `zero_curve_check_output.txt`: where the slope transform's zeros sit, against the curve (3 checks). `figures_zero_curve.py` → `figures/fig32-lee-yang-zero-curve.png`.
- `hb_ineq_check.py` → `hb_ineq_check_output.txt`: the Hermite–Biehler inequality on a grid (2 checks). `../../9__reviews/9_1_4__mathlib-map/MathlibMap/LeeYangHB.lean`: the holding half from that inequality, in Lean.

## References

- S. Aaronson, "Is quantum mechanics an island in theoryspace?" (2004).
- J.-P. Benzécri, convex domains and projective geometry; W. Goldman and J. Loftin on the space of convex shapes.
- B. Tsirelson (1980), the 2√2 bound; S. Popescu and D. Rohrlich (1994), the PR box.
- P. Janotta, C. Gogolin, J. Barrett, N. Brunner, "Limits on nonlocal correlations from the structure of the local state
  space", New J. Phys. 13, 063024 (2011); arXiv:1012.1215.
- M. Banik et al., "Degree of complementarity determines the nonlocality in quantum mechanics", Phys. Rev. A (2013).
- N. Stevens, P. Busch, "Steering, incompatibility, and Bell inequality violations in a class of probabilistic theories"
  (2014); arXiv:1311.1462.
- A. Bluhm, A. Jenčová, I. Nechita, "Incompatibility in general probabilistic theories, generalized spectrahedra, and
  tensor norms" (2022); arXiv:2011.06497.
- F. Hirzebruch, the two-parameter genus; R. Stanley and V. Danilov, h-vectors of toric shapes.
- D. Myrheim (1978) and D. Meyer (1988), ordering fraction and dimension of causal sets.
- T. D. Lee and C. N. Yang (1952); C. Newman (1974); G. Pólya on (1 − t)^a.
- G. Pólya, "On the zeros of an integral function represented by Fourier's integral", Messenger of Math. 52 (1923),
  185–188: the wave transform of e^(−t^p) has only real zeros exactly at even whole p.
- Á. Baricz and S. Singh, "Zeros of some special entire functions", Proc. AMS 146 (2018), 2207–2216, arXiv:1702.00626:
  the Wright function Σ z^k/(k! Γ(ρk + β)) has only negative real zeros for ρ, β > 0.
- J. Kamimoto, H. Ki and Y.-O. Kim, Proc. AMS 128 (2000), 189–194: the zeros for e^(−x^(2m)) are real and simple.
- B. Kuttner, J. London Math. Soc. 19 (1944); B. I. Golubov, Anal. Math. 7 (1981); T. Gneiting, Proc. AMS 129 (2001),
  2309–2318: when (1 − |x|^λ)^κ is positive definite; Golubov's lower bound k(λ) ≥ λ is our line a = p.
- G. Csordas, T. Norfolk and R. Varga, Trans. AMS 296 (1986): the Turán inequalities for the Riemann ξ function.
- G. Pólya, "Über die Nullstellen gewisser ganzer Funktionen", Math. Z. 2 (1918): sine and cosine transforms of
  positive nondecreasing weights have only real zeros. E. Laguerre and G. Pólya on the Laguerre–Pólya class and the
  operators that keep it.
- A. Erdélyi, Asymptotic Expansions (1956), endpoint expansions of Fourier integrals; B. Ya. Levin, Distribution of
  Zeros of Entire Functions, the Cartwright–Levinson theorem.
- M. G. Krein, on the representation of entire functions of exponential type by their partial fractions (1947); B. Ya.
  Levin, Lectures on Entire Functions (1996), chapter on the Cartwright class: a ratio of such functions with poles
  only at real zeros is the sum of its partial fractions.
- G. N. Watson, A Treatise on the Theory of Bessel Functions (1944), §15.22: interlacing of the zeros of J_ν and J_(ν+1).
- L. Lorch and G. Szegő, "Higher monotonicity properties of certain Sturm–Liouville functions", Acta Math. 109 (1963):
  growing lobes of weighted Bessel functions, the ball's version of the lobe law.
- N. Obreschkoff, Verteilung und Berechnung der Nullstellen reeller Polynome (1963): two real-rooted functions have
  alternating zeros exactly when all their real combinations are real-rooted (Hermite–Kakeya–Obreschkoff).
- D. K. Dimitrov and P. K. Rusev, "Zeros of entire Fourier transforms", East J. Approx. (2011).
- Lee–Yang preprints checked for the rule: "On the Lee-Yang property of some ferromagnets", arXiv:2503.03510; a preprint on
  isotropic vector ferromagnets, arXiv:2603.18675.
- J. Gao and K.-S. Lau, "On the geometry of spheres in normed linear spaces", J. Austral. Math. Soc. (1990): the James
  constant, √2 ≤ J(X) ≤ 2, and J(ℓp) = max(2^(1/p), 2^(1 − 1/p)).
- J. A. Clarkson, "Uniformly convex spaces" (1936).
- N. Obreschkoff, Verteilung und Berechnung der Nullstellen reeller Polynome (1963): two real-rooted functions have
  alternating zeros exactly when all their real combinations are real-rooted (Hermite–Kakeya–Obreschkoff).
- D. K. Dimitrov and P. K. Rusev, "Zeros of entire Fourier transforms", East J. Approx. (2011): survey of Pólya's methods.
- L. Onsager, Phys. Rev. 65 (1944) 117; C. N. Yang, Phys. Rev. 85 (1952) 808; H. A. Kramers and G. H. Wannier, Phys. Rev.
  60 (1941) 252: the 2D Ising solution, its magnetisation and its duality.
- M. E. Fisher, "The nature of critical points", Lectures in Theoretical Physics 7C (1965): complex-temperature zeros on
  the circles |sinh 2K| = 1.
- R. J. Baxter, Exactly Solved Models in Statistical Mechanics (1982), chapters 7 and 10: the elliptic parametrisation of
  the couplings.
- S. Beraha, J. Kahane and N. J. Weiss, Proc. Natl. Acad. Sci. 72 (1975) 4209 and later papers: zeros of sums of powers
  lie where the two largest terms have equal size.
- M. E. Fisher, Phys. Rev. Lett. 40 (1978) 1610; J. L. Cardy, Phys. Rev. Lett. 54 (1985) 1354: the Yang–Lee edge, exponent
  −1/2 in 1D and −1/6 in 2D.
- B. Ya. Levin, Lectures on Entire Functions (1996), the Hermite–Biehler theorem for functions of exponential type; L. de
  Branges, Hilbert Spaces of Entire Functions (1968).
- A. Yu. Popov and A. M. Sedletskii, "Distribution of roots of Mittag-Leffler functions", J. Math. Sci. (2013).
- P. Kumaraswamy, J. Hydrology 46 (1980); M. C. Jones, Statistical Methodology 6 (2009): the distribution with density
  a p x^(p−1)(1 − xᵖ)^(a−1).
