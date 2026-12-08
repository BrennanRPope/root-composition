# Why quantum needs i, and a small bridge toward gravity (Nov 28, 2026)

**Tree [3.1.10-O](../../../../docs/TREE.md)** · open · 3 Quantum › 3.1 Why quantum needs i

**Not versioned, not submitted, not pushed to the repo. Only Part 1 has steps proved in Lean.**

Asked by Brennan on a voice call: "I want to expand the scope of that paper to this whole discussion we've had", "I feel like
the discussion is about quantum gravity at its heart", "definitely don't think it's been reached", and "I feel like there's a
little bridge here". Then, in the thread: "Is there a concept of action at work here? Whenever we're saying that gravity weighs
it, is that action, or is that just because it's an aggregate?" and "Please be sure to explore those ideas in the paper". Then (Nov 29) "Yes" to writing the data tests of the unimodular lead into Part 5. Then (Nov 29, voice call) "I think the real
question is does quantum require rotation?" and "Add it" to putting the rotation test in this paper (Part 1.1).

This paper widens the short why-i paper ([`../3_1_8__rotations-force-i/arxiv/main.tex`](../3_1_8__rotations-force-i/arxiv/main.tex)), which
stays as it is for arXiv. Part 1 is that paper, summarized. Parts 2 to 5 are new to this write-up.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **19 checks; all pass where the fit data is present. In the repository U2 skips, because the fit page is not in this
version, so 18 of 18 run and pass** (about 10 seconds; numpy, scipy,
sympy). Check P1 re-runs the theorem's own 32 checks. Numbers are in [`results.json`](results.json). Pictures:
[`figures.py`](figures.py) → [`figures/`](figures/) w1 to w9. Hashes: [`SHA256SUMS`](SHA256SUMS).

**Colour key on every picture: green = proved (a theorem, or derived from stated assumptions), blue = observed, orange = assumed
or put in by hand, magenta = ours (a reading, not a unification), grey = open.**

---

## The result in plain words

**Quantum mechanics needs i because the zero of energy is a convention. Gravity is exactly where that stops being true, because
gravity weighs a constant energy. That one rule, a constant shift is invisible only when it commutes with everything, is the
bridge.** It runs through three places: the derivation of i, the spinning bubble that must carry charge, and the cosmological
constant. The action makes it concrete. A constant energy adds (the constant) × (how much spacetime) to the action. In quantum
mechanics every path has the same duration, so the constant is one shared phase. In gravity different geometries have
different volumes, so the constant pushes on the geometry.

**Quantum gravity is not reached.** What the bridge gives is a sharp question at its far end: what happens to i where the
energy zero is weighed? One known corner of gravity fixes the total volume of spacetime (unimodular gravity), and there a
constant energy is a convention again and ordinary time evolution comes back. **That opens a lead worth testing, on its own
merits:** it is the one place we found where why-i's key assumption is restored inside gravity rather than lost. The physics
there is known (Unruh 1989; Henneaux and Teitelboim 1989). The tie to the derivation of i is ours.

**Update (Nov 29): the lead was tested both ways.** In a model universe the theorem goes through: the constant is a shared
phase there. Against the sky, plain unimodular gravity, a constant that stays constant, fits as well as anything. Every
quantum source we could test for a constant that changes (a leak from collapse, causal-set diffusion, Sorkin's two
fluctuating models) is ruled out by supernovae, DESI and the CMB together (Part 5, w8). So the lead stands as a statement about
i and time, not as a source of new cosmology.

**Update (Nov 29): does quantum need rotation rather than i? Same thing.** Quantum needs a rotation, but one quarter turn shared
by every system, and a shared quarter turn is i under another name. Giving each system its own turn is real quantum mechanics,
which the 2022 network experiments rule out (Part 1.1, w9).

![w1](figures/w1-the-bridge-map.png)

*w1. The paper on one page. Left: the quantum side (Part 1) and the information side (Part 2), with the three-slit data. Middle:
the hinge, one shift rule (Part 3). Right: the gravity side (Part 4). Bottom: what stays open (Part 5).*

---

## Part 1. Why quantum needs i (proved)

This is the short paper, and it is the foundation for everything after it.

- **The setting.** Quantum dynamics over the real numbers: each Hamiltonian H gets a generator A(H) that is antisymmetric
  (norm-preserving), commutes with H (energy is conserved), and turns each energy level at the rate |E|/ħ (Planck–Einstein).
  Every such dynamics has its own quarter turn J with J² = −1. That much is known (Ashtekar and Magnon 1975; Aste; Vaughan).
- **The one requirement (A4).** Shifting the energy zero, H → H + c, changes the dynamics only by a fixed common rotation:
  A(H + c) = A(H) + c·A(1).
- **The theorem.** Then A(H) = JH/ħ with one J shared by every Hamiltonian, and [J, H] = 0 for all H. The proof takes five lines.
- **Consequences.** Real quantum theory with all symmetric observables breaks A4. So does quaternionic quantum theory with
  quaternion-linear dynamics. For two systems, A4 gives J_A ⊗ 1 = 1 ⊗ J_B, which turns the real tensor product into the complex
  one. The three recent "real" formulations that match experiment (Hoffreumon–Woods; Barrios Hita et al.; Maioli–Curado–Gazeau)
  each meet the assumptions and carry the shared J.
- **Where A4 comes from.** It is derived three ways in the paper: from composite systems, from measured averages, and from a
  Euclidean (imaginary-time) formulation. The last one matters for this write-up. **On the Euclidean side, shifting the energy
  zero multiplies every path weight by the same positive number e^(−cτ/ħ), for every history. Continuing τ → it turns that
  common factor into the common rotation e^(−ict/ħ), and that is where i enters.** Part 3 shows this is exactly the step
  gravity breaks.

**Status: proved.** 32 checks (re-run here as P1), with the algebraic steps also checked in Lean 4. The paper is not yet
peer-reviewed. Our search found no prior statement of the energy-zero argument (Adler's 1995 book on quaternionic quantum
mechanics is unchecked).

### 1.1 Does quantum need rotation, or i? A test (Nov 29; the models and experiments are known, the test is ours)

**Result: same thing.** Quantum mechanics can be written with no number i at all, only turns (Madelung 1926 for the polar form;
Stueckelberg 1960 for the whole theory on real vectors with a quarter turn J). What it can't drop is that the turn is **shared**.
Giving each system its own turn is real quantum mechanics, and a network experiment rules that out. A quarter turn that every
system shares is i. Full write-up, 12 checks and pictures r1 to r3: [`../3_1_12__rotation-test/`](../3_1_12__rotation-test/README.md).

![w9](figures/w9-rotation-or-i.png)

*w9. Scores in the network game of Renou et al. (2021). Green: complex quantum mechanics (proved value 6√2). Magenta: our
real-number models. Blue: the measured score of Chen et al. (2022). A turn per system stays under the real limit; the
experiment is above it.*

- **Two systems, two turns (ours, standard algebra).** If systems A and B each bring a turn, the pair splits into two equal
  halves: one where the turns agree, so phases add (ordinary complex quantum mechanics), and one where they turn opposite ways,
  so phases subtract. Part 1's theorem already says A4 forces the turns to agree. The test asks whether experiment says so too.
- **The game (known).** Two independent sources, Alice and Charlie at the ends, Bob in the middle making a Bell measurement.
  Complex quantum mechanics scores 6√2 ≈ 8.49. Real quantum mechanics with independent sources and the usual combining rule
  can't pass about 7.66 (Renou et al., numerical). Chen et al. measured 8.09 ± 0.01; Li et al., with a related score, beat the
  real limit by 4.7 standard deviations.
- **The test (ours).** One turn shared by all four systems, written with real numbers only, scores 6√2, exactly the complex
  value. A turn per system is a special case of real quantum mechanics with independent sources (checked), so it is capped near
  7.66; our models score 5.66 with the complex strategy and 6.83 at best after a search that does find 6√2 when it is there.
- **The way out is still i (known).** Real quantum mechanics matches complex if every system shares one extra "universal rebit"
  (McKague, Mosca and Gisin 2009; Aleksandrova, Borish and Wootters 2013). That universal rebit is the shared turn.

**What it adds to the paper (ours).** Part 1 derives one shared turn from the energy-zero rule. This section shows the same
fact is measured: the rotation has to be the same for every system, and a rotation that is the same everywhere and squares to
−1 is i. It opens no new physics lead. It gives the paper a sentence: *quantum mechanics doesn't need the number i; it needs one
quarter turn that every system shares, and network experiments rule out the alternative.*

---

## Part 2. The information side (mostly known; the dial reading is ours)

The operation a ∘ₖ b = a + b + kab acts as a dial. Here the question is where quantum theory sits on that dial, from the side of
information. The answer, every time, is **k = 0**, or the shape that goes with it.

### 2.1 Entropy on the dial

- **Tsallis entropy is the operation (known).** For independent systems, S_q(AB) = S_q(A) + S_q(B) + (1 − q)·S_q(A)·S_q(B). That is
  mult-add with k = 1 − q (check I1, error 4×10⁻¹⁶; Tsallis 1988). Shannon's entropy is k = 0.
- **Linear mixing pins k = 0 (known theorem; the lift is ours).** Mixing quantum states with ordinary coin weights gives the
  grouping rule S(p₁, p₂, …) = S(p₁ + p₂, …) + (p₁ + p₂)·S(p₁/(p₁+p₂), p₂/(p₁+p₂)). Shannon passes. Tsallis at q = 2 (k = −1)
  misses by 0.019 (check I2). Faddeev (1956) proved the grouping rule singles out Shannon. Reading that as "the coin rule
  forces k = 0 on the operation" is ours ([`spin-i-tie/linear-mixing/`](../../3_2__spin-i-tie/3_2_11__linear-mixing/)).
- **A consequence on the gravity side (ours, from the bridges study).** An entropy with k ≠ 0 can't come from linearly mixing
  quantum states. That bears on cosmologies that give horizons a Tsallis-type entropy (see 4.4).

### 2.2 Interference stops at two paths, and experiment caps k

![w4](figures/w4-interference-orders.png)

*w4. The operation at k ≠ 0 has interference at every order: a two-path term k·ab and a three-path term k²·abc. Quantum mechanics has
two-path interference and an exactly zero three-path term (Sorkin 1994). The blue band is what three-slit experiments allow.*

- The operation used as a measure gives I₂ = k·ab and I₃ = k²·abc, exactly (check I3, symbolic). Quantum amplitudes give I₃ = 0 to
  machine precision while I₂ ≠ 0 (same check). Averaging quantum outcomes gives only k = 0
  ([`spin-i-tie/interference-law/`](../../3_2__spin-i-tie/3_2_9__interference-law/)).
- **The three-slit cap (new since the outline).** If the operation touched quantum odds at all, the best three-slit data keep
  **|k| < 0.073** (Kauten et al. 2017), or |k| < 0.73 from the older Sinha et al. 2010. This uses the forgiving reading: the operation
  rides on top of ordinary quantum interference, with each slit's share w = 1/3 (check I4;
  [`spin-i-tie/three-slit-cap/`](../../3_2__spin-i-tie/3_2_17__three-slit-cap/)). The cap is really on k·w.

**Status:** Sorkin's hierarchy is known. The cap is a number for the k ≠ 0 world, not a discovery.

### 2.3 Why a ball and not a square

![w5](figures/w5-ball-vs-square.png)

*w5. A. Three state shapes. The circle is quantum, the square is the "PR box" that no-signalling alone allows, and the diamond
scores no better than classical. B. For the shape |x|^a + |y|^a ≤ 1, the best Bell (CHSH) score is 2^(2 − 1/a): 2 at a = 1,
2√2 ≈ 2.83 at a = 2, and 4 as the shape becomes a square.*

- **XOR is the operation at k = −2 (ours, a restatement).** On bits, a + b − 2ab = a XOR b (check I5). Information causality
  (Pawłowski et al. 2009) is built on XOR guessing games, so it is a statement about the operation at k = −2.
- **The circle gives 2√2 (known).** Correlations on a circle top out at 2√2 = 2.828427 (Tsirelson 1980; check I6, optimized).
  The ceiling 2^(2 − 1/a) matches at a = 1, 2 and the square limit (same check). Bit-flip symmetry plus smoothness picks a = 2
  ([`spin-i-tie/forces-circle/`](../../3_2__spin-i-tie/3_2_3__forces-circle/)).
- **Information causality from the coin rule needs more (known).** Getting information causality from linear mixing also needs a
  measurement-entropy assumption, strong subadditivity and Holevo's bound (Barnum et al. 2010). With those, a ball passes and a
  square fails ([`spin-i-tie/ic-from-coin/`](../../3_2__spin-i-tie/3_2_8__ic-from-coin/)).
- **Polygon state shapes (ours).** Among regular polygons, only the triangle (a classical trit) and the exact disk pass the
  entropy tests ([`spin-i-tie/polygon-entropy/`](../../3_2__spin-i-tie/3_2_13__polygon-entropy/)).

**What Part 2 adds to the bridge.** Every route from information lands quantum theory at k = 0, or on the circle that goes with
it. That is the same additive point the gravity side uses (4.4).

---

## Part 3. The hinge: one shift rule, and the action (ours, built from textbook facts)

### 3.1 The rule

**A constant shift is a convention exactly when its generator commutes with everything.** "Convention" means nothing you can
measure changes. If the generator fails to commute with something, the shift shows up in what that thing does.

This is a reading of textbook facts. We didn't find it stated as one rule
([`spin-i-tie/`](../../3_2__spin-i-tie/README.md), section 1).

### 3.2 Three uses, in two directions

![w2](figures/w2-one-rule-three-uses.png)

*w2. A. Quantum: adding c to every energy leaves a measured average exactly flat (computed); shifting along a generator that
doesn't commute moves it by order one. B. The spinning bubble: in an Abelian field a constant potential makes no field; in a
non-Abelian field it does, |[A, φ]| = 0.86 for one random field. C. Gravity: a constant energy density ρ sets how fast the
universe grows.*

1. **why-i runs the rule forward.** It *demands* that the energy zero be a convention, and that forces one shared, commuting
   quarter turn: the i (check H1: change 1×10⁻¹⁵ for c·1, 0.75 for a non-commuting generator).
2. **The spinning bubble runs it backward.** In the Bartnik–McKinnon bubble the zero of the electric potential is *not* a
   convention, because the non-Abelian field doesn't commute with it (check H2). The staticity theorem then says a regular bubble
   can spin only if that physical zero meets a charge (Brodbeck, Heusler, Straumann and Volkov 1997). **So a spinning bubble must
   be charged.**
3. **Gravity breaks it.** A constant energy gravitates (checks H3, H5). That is the cosmological constant problem
   (Weinberg 1989), seen as a failure of why-i's assumption A4.

### 3.3 Is it action, or aggregation? Action.

![w3](figures/w3-the-action-picture.png)

*w3. A. Quantum: adding a constant c changes every path's action by −c·T. Every path takes the same time T, so the change is
one shared phase. B. Gravity: adding a constant energy density ρ changes each geometry's action by −ρ·V. Different geometries
have different volumes V, so the change pushes on the geometry. C. The lead in Part 5: if every geometry has the same volume
V₀, the change is shared again.*

- **Quantum (textbook).** The action is S = ∫(kinetic − potential − c)dt. The constant adds −c·T to every path. The difference
  between any two paths' actions doesn't move: it stays 0.3346 for c = 0, 1 and 5 (check H4). Nothing measurable changes,
  because only differences of action between paths interfere.
- **Gravity (textbook).** A constant energy density enters the action as −ρ·∫√(−g) d⁴x, which is −ρ × (volume of spacetime).
  Volume depends on the metric, so the constant is no longer the same for every history. Varying the metric gives
  T_μν = −ρ·g_μν (check H3, symbolic), which is exactly a cosmological constant. Two geometries with volumes 1 and 3.375
  differ in action by 2.375·ρ (check H4).
- **Aggregation is a separate issue.** It explains why the predicted vacuum energy is so large: summing every field mode's
  zero-point energy overshoots by many orders of magnitude. But a single small constant would still gravitate. That comes from
  how the action weighs it, not from how many pieces add up.

**The bridge in one line (ours):** the constant is harmless when it multiplies the same amount of spacetime for every history,
and harmful when the amount of spacetime is itself part of what varies.

### 3.4 The same step, seen from imaginary time (ours, a reading)

Part 1's Euclidean route to A4 says: on the imaginary-time side, a constant energy multiplies every history's weight by the same
factor e^(−cτ/ħ), and the continuation to real time turns that into one shared phase. In Euclidean gravity, the factor is
e^(−ρV/ħ) with V each history's four-volume. Histories have different volumes, so **the factor is not shared, and the Euclidean
argument for A4 stops at exactly the step that supplied the i.** This is where the two sides of the bridge touch.

![w6](figures/w6-turn-or-grow.png)

*w6. One fused shift, two outcomes. With imaginary k the shift turns (a phase, invisible). With real k it grows (a Euclidean
weight, or de Sitter expansion). The Wick rotation τ → it swaps one for the other.*

In the operation's language, one fused shift a ↦ 1 + k·a carries both. Imaginary k walks around the circle (|e^(it)| = 1). Real k walks
outward, like de Sitter expansion a(t) = e^(Ht) with H = √(8πGρ/3): a(2) = 1.784, 3.183 and 10.130 for ρ = 0.01, 0.04 and 0.16
(check H5). Which one happens is set by the sign of k². That is the Wick rotation, which is textbook.

---

## Part 4. The gravity side

### 4.1 The energy zero is weighed (textbook)

Shown in 3.3. Status: textbook (Einstein's equations with a cosmological constant; Weinberg 1989). Not solved here, and no new
number comes out.

### 4.2 The spinning bubble needs charge (textbook; the rule's reading is ours)

Shown in 3.2. The slowly spinning bubble exists to first order and must be charged (BHSV 1997; Volkov and Gal'tsov 1998).
Whether an exact spinning bubble exists is open, and van der Bij and Radu (2002) conjecture it doesn't. The charge requirement
holds either way.

### 4.3 The spinning black hole from a shift by i (checked, not explained)

- Take the source of a non-spinning black hole and move it to height i·a on the spin axis. The complex distance to that source
  gives the spinning (Kerr) black hole's radius exactly: √((x, y, z − ia)²) = r − i·a·z/r (check G2, at a sample point to 10⁻¹⁰).
- Far away, the space around it is dragged around at the rate 2J/r³ with J = M·a (check G1, symbolic).
- In the river picture this one move sets every cell's speed, turn and lattice, and every field equation of empty space holds to
  50 digits ([`gravity-from-theory/spinning-river/`](../../../4__gravity/4_2_4__gravity-from-theory/4_2_4_4__spinning-river/), 139 of 139 checks, hash-verified
  in U1).

**Status: put in, then checked.** The shift is the Newman–Janis shift (1965). It works, and nobody has explained why. In this
theory i is a setting of the dial, not a trick, which makes it a lead. It is not derived here.

### 4.4 The entropy side of gravity sits at k = 0 (known dictionary; one claim is ours)

The bridges study ([`bridges-study/`](../../../4__gravity/4_5_1__bridges-study/README.md), 8 of 8 checks, hashes verified in U1) found that every
quantum–gravity bridge stands on one of two legs:

- **Entropy = area:** an additive quantum entropy equals a horizon area in Planck units (Bekenstein, Hawking, Jacobson 1995,
  Ryu–Takayanagi 2006).
- **Phase = action:** a quantum phase equals an action over ħ. That is the leg Part 3 stands on.

They meet at i, because a boost is a rotation in imaginary time (Unruh 1976). Where a bridge has a dial, the standard result sits
at k = 0. Dong's Rényi branes have tension (n − 1)/(4nG), which vanishes only at n = 1, the Ryu–Takayanagi point. With n = 1 − k
that is k = 0 (check H6). **So linear mixing (2.1) gives a quantum-side reason the entropy Jacobson and Ryu–Takayanagi assume must
be additive.** The new claim is the converse: a k ≠ 0 horizon entropy can't come from linearly mixing quantum states.

### 4.5 The river model (known law; the reading is ours)

Gravity's energy constraint, written in river variables, is one layer of the operation's cube: Q = 8πGρ (Arnowitt, Deser and Misner
1959), with Q = 0 giving Schwarzschild ([`gravity-from-theory/jet-river/`](../../../4__gravity/4_2_4__gravity-from-theory/4_2_4_2__jet-river/)). The flat cell
lattice is still an assumption.

---

## Part 5. What's open

**Quantum gravity is not reached.** Nothing here quantizes gravity, fixes ħ or Λ, or makes a new prediction that separates the
law from textbook physics. What the bridge does is point at two places where the question "what happens to i?" has a sharp
answer.

1. **Canonical quantum gravity: no energy zero at all (known territory).** There the Hamiltonian is a constraint, Hψ = 0
   (DeWitt 1967), so there is no zero to shift and why-i's lever is missing. The best-known state of the universe, the
   Hartle–Hawking state (1983), is real-valued. Complex phases come back once a clock emerges semiclassically (Halliwell's
   lectures). This is the problem of time. Our clock test found that one shared clock keeps the i but can't make quantum odds on
   its own: reaching 2√2 needs a signal of at least 0.41 bits per pair, which matches Valentini's (1991) picture
   ([`spin-i-tie/clock-test/`](../../3_2__spin-i-tie/3_2_2__clock-test/)).
2. **Unimodular gravity: the convention restored (the lead).** Fix the total four-volume of spacetime and every history has the
   same V₀. Then −ρ·V₀ is again one shared factor, and a constant energy drops out of the field equations (its trace-free part is
   zero; check H7). The cosmological constant comes back as a constant of integration instead of a coupling. Unruh (1989) showed
   that in this version of gravity the Hamiltonian constraint is replaced, the quantum theory has ordinary Schrödinger-type
   evolution, and the Wheeler–DeWitt equation is avoided. The price is a fixed background volume element (Unruh 1989;
   Henneaux and Teitelboim 1989).

   **Why it's worth a test (ours, untested):** it is the one setting we found where A4, the assumption that produces i, is
   restored inside gravity, and it comes with a clock. The test: write why-i's assumptions for a unimodular minisuperspace model
   and see whether the theorem goes through with the cosmological constant as the energy conjugate to unimodular time. If it does,
   the shared i of quantum mechanics and the time of unimodular gravity are the same object. If it fails, the failure says which
   assumption gravity actually breaks. Caveat: I have read only the abstract of Unruh's paper, not the paper itself, and the
   physics is well studied, so any result has to be judged against that literature first.

   **Update (Nov 28): tested.** In a unimodular model universe the vacuum energy is exactly a shared phase, A4 holds and the
   theorem goes through, while the Wheeler–DeWitt form keeps no time and a real state. See [`../3_1_11__unimodular/`](../3_1_11__unimodular/README.md)
   (8 of 8 checks).

   **Update (Nov 28 to 29): tested against data.** See "The lead against the sky" below.

![w7](figures/w7-scorecard.png)

*w7. Scorecard. Green: proved. Blue: observed. Orange: put in by hand and then checked. Magenta: our reading. Grey: open.*

### The lead against the sky (Nov 28 to 29; the fits are ours, the models are known)

Unimodular gravity makes Λ a constant of integration: the energy conjugate to four-volume time. That invites a question with
data behind it. If Λ is quantum in origin, can it change, and does DESI's hint of evolving dark energy want it to? Full
details, 30 checks and figures f1 to f11 are on a separate fit page, which is not in this version of the repository (its
data files are not added yet). The fit used the Pantheon+SH0ES data from the [PantheonPlusSH0ES/DataRelease](https://github.com/PantheonPlusSH0ES/DataRelease/tree/c447f0fea703fcd0fff57de5000947b5ca81286b) GitHub repository at
commit c447f0f, and DES-SN5YR with the Dovekie recalibration from [des-science/DES-SN5YR](https://github.com/des-science/DES-SN5YR/tree/c9a4fcafc4cbd19bd750dee47fc76194a45c181f) at commit
c9a4fca. Neither has a Zenodo DOI that matches the data the fit used.

![w8](figures/w8-lead-vs-sky.png)

*w8. Left: letting Λ leak into matter (three known shapes) helps supernovae + DESI by about 4 to 5 in χ², as much as DESI's
own w0-wa; adding Planck's CMB erases it. Right: Sorkin's fluctuating Λ fits only where today's value sits far out on its
own bell curve; the natural band, where a real explanation would sit, is empty.*

1. **One-way leaks (Josset, Perez and Sudarsky 2017; Gómez, Palma and Cruz 2026).** Supernovae and DESI DR2 alone like a
   leak of about 20% of matter's energy per age of the universe (s = 0.19 ± 0.10). With Planck's distance priors added it
   drops to s = 0.00 ± 0.03, and the old best value is out by more than 7σ. A leak makes matter, so matter today would
   exceed what the CMB fixes early on. Collapse models and causal-set diffusion were already 10¹¹ and 10⁶ times too weak.
2. **Sorkin's Model 1 (Ahmed, Dodelson, Greene and Sorkin 2004).** Λ = S/V with S a random walk in four-volume V. Our exact
   form pins each history to today's value: Ω_Λ(a) = Ω_Λ,0[1 + b(s)/(z s)] with b a Brownian bridge and z today's walk value
   in units of its own spread (ours). The same walk puts about 3.45/z of all the energy into Λ in the radiation era (ours,
   exact, check S4 on the fit page). Of 3584 simulated histories, none at z = 1 to 5 survives; fits start near z ≈ 30 and
   need z ≈ 100 for most, a chance far below 10⁻³⁰⁰. This agrees with Das, Nasiri and Yazdi (2023).
3. **Sorkin's Model 2 (Zwane, Afshordi and Sorkin 2018).** Ω_de = tanh of a smooth Gaussian curve in ln a. Pinned to today
   and run at 15 settings, 512 histories each, none of 7680 fits as well as ΛCDM (best +6.1; at the paper's own values, best
   +312). Big swings put 40 to 55% dark energy at the CMB; small ones freeze a shape ΛCDM doesn't have and make today a fluke.
   The paper reported a good fit with older data, the full CMB spectrum and the seed varied in its fit; we can't reproduce it.

**What it means for the bridge (ours).** The data leave unimodular gravity's Λ acting as a true constant, which is what
the plain theory says and what the shared-phase reading needs. They give no sign of a quantum process feeding or shaking
it. Probability loss, the last candidate on our list, is untested. DESI's preference for a dark energy that rises and then
falls (w0-wa, Δχ² −5.3 with the CMB) is still unexplained here; none of these candidates can produce it.

---

## Assumptions

- **Part 1:** A0 (observables lie in a set of Hamiltonians containing 1 and closed under H + c), A1 (antisymmetric generator),
  A2 (energy conserved), A3 (rotation rate |E|/ħ), A4 (the energy-zero rule); A5 to A7 for the complex and composite
  statements. Each is weakened or derived in the short paper. Finite dimensions only.
- **Part 2:** the operation is applied as a measure to odds or to entropy composition. The three-slit cap uses the forgiving reading
  (the operation on top of quantum interference) and slit shares w = 1/3; the cap is on k·w. Kauten's limit is taken as κ ≈ 10⁻⁴.
- **Part 3:** "convention" means no measured average changes. The action comparison uses a classical action for illustration;
  the gravity term is the standard −ρ√(−g). The imaginary-time reading in 3.4 assumes the Euclidean path integral is the right
  starting point for gravity, which is itself unsettled (the conformal-factor problem).
- **Part 4:** the Newman–Janis shift is put in, not derived. The river model assumes a flat cell lattice. The bridges-study
  results are taken from that page.
- **Part 5:** unimodular gravity fixes a background volume element. Whether that is physical is debated. The data tests in
  Part 5 use Planck's compressed distance priors, not the full CMB spectrum, DESI DR2 BAO and Pantheon+ (DES-SN5YR for the
  leaks too), a smooth background with no dark-energy perturbations, and finite samples of random histories (256 or 512
  per setting). Their full assumption list is on the fit page.
- **Part 1.1:** our version of the network score (Renou's CHSH3 with Alice relabelling by Bob's result) is assumed to be the
  same game, so 7.66 applies; its complex value matches theirs. 7.66 is a numerical bound. Independent sources and the usual
  combining rule are assumed, as in the experiments. Our search is a lower bound, not a maximum.

## Checks (19; U2 skips in the repository)

| Check | What it shows |
|---|---|
| P1 | The theorem's own checks re-run: 32 of 32 pass |
| I1 | Tsallis entropy composes by the operation with k = 1 − q |
| I2 | The coin-weighted grouping rule holds for Shannon (k = 0), fails for k = −1 |
| I3 | The operation has I₂ = k·ab, I₃ = k²·abc; quantum has I₃ = 0 |
| I4 | Three-slit cap: \|k\| < 0.073 (Kauten 2017), < 0.73 (Sinha 2010) |
| I5 | XOR is the operation at k = −2 |
| I6 | The circle gives 2√2; the ceiling 2^(2 − 1/a) gives 2, 2√2, 4 |
| H1 | Shifting by c·1 changes no average; a non-commuting shift does |
| H2 | A constant potential makes no field in an Abelian theory, a nonzero one in su(2) |
| H3 | −ρ√(−g) in the action gives T_μν = −ρ·g_μν |
| H4 | The constant shifts every path's action equally in QM, each geometry's differently in gravity |
| H5 | Imaginary k turns, real k grows; de Sitter solves a″/a = 8πGρ/3 |
| H6 | Dong's tension vanishes only at k = 0 |
| H7 | With fixed volume the constant drops out and weight ratios don't move |
| G1 | Frame dragging far from Kerr is 2J/r³ |
| G2 | The shift by i·a gives Kerr's radius |
| U1 | Six upstream outputs show no failures; bridges-study hashes verify |
| U2 | The fit page's hashes verify, its 30 checks pass, the leak is s ≈ 0 with the CMB, and no natural Sorkin history fits (skips in the repository, where the fit page is not in this version) |
| U3 | The rotation test's hashes verify, its 12 checks pass, one shared turn scores 6√2 like complex, a turn per system stays under 7.66 |

U1 records the SHA-256 of each upstream output in `results.json`. One note: the theorem folder's stored `checks_output.txt` is out
of date (it says SymPy was missing). P1 re-runs the script instead, and it passes 32 of 32.

## Files

`README.md` (this write-up), `checks.py`, `checks_output.txt`, `results.json`, `figures.py`, `figures/w1` to `w9`, `SHA256SUMS`.

## Sources

- Ashtekar and Magnon, Proc. R. Soc. Lond. A 346, 375 (1975).
- Hoffreumon and Woods, arXiv:2504.02808; Barrios Hita et al., Phys. Rev. Lett. 136, 240202 (2026), arXiv:2503.17307;
  Maioli, Curado and Gazeau, arXiv:2604.19482. Full list in the short paper.
- Madelung, Z. Phys. 40, 322 (1927); Stueckelberg, Helv. Phys. Acta 33, 727 (1960).
- Renou et al., Nature 600, 625 (2021); Chen et al., Phys. Rev. Lett. 128, 040403 (2022); Li et al., Phys. Rev. Lett. 128,
  040402 (2022).
- McKague, Mosca and Gisin, Phys. Rev. Lett. 102, 020505 (2009); Aleksandrova, Borish and Wootters, Phys. Rev. A 87, 052106 (2013).
- Osterwalder and Schrader, Commun. Math. Phys. 31, 83 (1973) and 42, 281 (1975).
- Tsallis, J. Stat. Phys. 52, 479 (1988). Faddeev, Uspekhi Mat. Nauk 11, 227 (1956).
- Sorkin, Mod. Phys. Lett. A 9, 3119 (1994). Sinha et al., Science 329, 418 (2010), arXiv:1007.4193. Kauten et al., New J. Phys.
  19, 033017 (2017), arXiv:1508.03253.
- Tsirelson, Lett. Math. Phys. 4, 93 (1980). Popescu and Rohrlich, Found. Phys. 24, 379 (1994). Pawłowski et al., Nature 461,
  1101 (2009). Barnum et al., New J. Phys. 12, 033024 (2010), arXiv:0909.5075.
- Brodbeck, Heusler, Straumann and Volkov, Phys. Rev. Lett. 79, 4310 (1997), gr-qc/9707057. Volkov and Gal'tsov, hep-th/9810070.
  Van der Bij and Radu, gr-qc/0111046.
- Weinberg, Rev. Mod. Phys. 61, 1 (1989).
- Newman and Janis, J. Math. Phys. 6, 915 (1965).
- Josset, Perez and Sudarsky, Phys. Rev. Lett. 118, 021102 (2017), arXiv:1604.04183. Gómez, Palma and Cruz, arXiv:2609.10574.
- Ahmed, Dodelson, Greene and Sorkin, Phys. Rev. D 69, 103523 (2004). Zwane, Afshordi and Sorkin, arXiv:1703.06265. Das,
  Nasiri and Yazdi, arXiv:2307.13743.
- DESI Collaboration, arXiv:2503.14738 (DR2 BAO). Brout et al., ApJ 938, 110 (2022) (Pantheon+). Chen, Huang and Wang,
  JCAP 02 (2019) 028, arXiv:1808.05724 (Planck distance priors).
- Arnowitt, Deser and Misner (1959); see gr-qc/0405109.
- Bekenstein, Phys. Rev. D 7, 2333 (1973). Hawking, Commun. Math. Phys. 43, 199 (1975). Unruh, Phys. Rev. D 14, 870 (1976).
  Jacobson, Phys. Rev. Lett. 75, 1260 (1995). Ryu and Takayanagi, Phys. Rev. Lett. 96, 181602 (2006). Dong, Nat. Commun. 7,
  12472 (2016).
- DeWitt, Phys. Rev. 160, 1113 (1967). Hartle and Hawking, Phys. Rev. D 28, 2960 (1983). Halliwell, arXiv:0909.2566.
- Valentini, Phys. Lett. A 156, 5 (1991).
- Unruh, Phys. Rev. D 40, 1048 (1989). Henneaux and Teitelboim, Phys. Lett. B 222, 195 (1989).
