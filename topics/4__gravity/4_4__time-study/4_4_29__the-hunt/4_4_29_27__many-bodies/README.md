# Many bodies: two, then three, against Misner's critique

**Tree [4.4.29.27-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity) · **forced fit**

> Brennan, Dec 1, 2026, 23:56, on testing the exponential clock with more than one body: "Well, let's just start. I think starting with two makes sense and then just kind of working our way up." Then, on Charles Misner's critique of Yilmaz's theory, which uses the same metric: "you can read his critique ... and see if he's got any recommended setups." Background: the exponential clock and rulers had just gone in as a flagged patch (C74), and the throat page (4.4.29.26) tested a single body. The metric is Yilmaz's, and the famous objection to Yilmaz's theory is Misner's: in it, he argued, nothing can move.

**Result. Misner's objection misses us, but two and three bodies move correctly only if each body's pull is weighted by the clock rate where it sits.**

- **Misner's test misses us.** His one setup is a set of bodies at rest. In Yilmaz's field equations the pull cancels and they stay at rest forever, which Misner showed is fatal. In our model each body reads its own clock and moves on its geodesics, so bodies at rest start falling together (M1). His failure comes from Yilmaz's field equations, which we don't use.
- **The "negative-energy field" is Newton's own field energy.** Ask Einstein's equations what source the exponential metric needs. Outside the bodies it is an energy density −(∇U)² e^(−2U)/8π, exactly Newton's field energy round a mass to leading order (M2). The energy books balance with gravity's own energy counted, as Yilmaz said; no new kind of matter is needed.
- **Two bodies: bare masses fail.** If each body's field is built from its bare mass alone, two things go wrong (M3).
  - A pair's orbit turns too fast, by a factor 1 + ν/3 (ν = m₁m₂/M², up to ¼): +8.3% for the double pulsar. The masses read off its turning would then come out 11% low, where the other relativistic effects agree with general relativity to well under 1%. Ruled out.
  - Action and reaction fail at second order: a pair of unequal masses on an eccentric orbit pushes itself along. For PSR B1913+16 the push would be 13 times the pulsar's whole observed spin-down. Ruled out.
- **Clock-weighted sources pass.** Weight each body's pull by the clock rate where it sits, m e^(−U), with U the others' pull there. Then the two-body motion is general relativity's (Einstein–Infeld–Hoffmann) to this order. The orbit turns at 6πM/(a(1−e²)), the centre of mass moves straight, and the energy is conserved.
- **Three bodies: the same, one level up.** With clock-weighted sources the centre of mass of a three-body system moves straight. With bare masses it strays 57 times further (M4).
- **The weighting isn't a new rule.** It is C70's "the price of energy at a place is its clock rate" applied to sources: a body's pull counts at the energy price where it sits. General relativity has the same term. Taking it as part of the model is the maintainer's call.

![Misner's test: three bodies at rest start falling together under our clock; the periastron advance with bare masses runs 8.4% and 5.4% fast against general relativity's; with bare masses the centre of mass of a 0.8 + 0.2 pair runs off along its periastron line exactly as predicted, while clock-weighted stays on course; three bodies, the same](figures/mb1_many_bodies.png)

## The journey

The rule for this page: start from Misner's own setup, then look for the two-body test that kills us, then go up to three.

**1. Misner's setup: bodies at rest (M1, panel 1).** Misner (1995) took Yilmaz's field equations, G^μν = 8π(T^μν − t^μν), where t^μν is the gravitational field's own stress-energy. Einstein's tensor has zero divergence whatever the metric (the Bianchi identity), so these equations force the divergence of T − t to vanish. Misner showed that this turns Euler's equation for matter into ρ(∂v/∂t + v·∇v) = −∇P − ρ(1 − λ)∇U, where λ = 1 is Yilmaz's choice. So there is no gravitational force on matter at all. He then wrote down an exact static solution, the Sun and planets held permanently at rest. That is his only setup and his only benchmark; he recommends no experiment. Alley, Aschan and Yilmaz (1995) replied that the source should be the matter and the field's stress together, so Misner's premise is false. Both sides accept the metric; the fight is over the source.

Our model sidesteps it. Its bodies are not driven by field equations of Yilmaz's kind: each body reads the clock and rulers of its own frame and moves along their geodesics (the second axiom's local frames). For three bodies at rest (masses 1, 0.5, 0.3 on a 30–40–50 triangle) the geodesic pull on each is e^(−4U) ∇U, between 0.84 and 0.91 of Newton's in this tight example, toward the others. **Bodies at rest fall together. Misner's failure misses us.**

**2. The energy books (M2).** Feeding the exponential metric with a general U(x, y, z) into Einstein's tensor, sympy gives the energy density the metric would need: ρ = −e^(−2U) ∇²U/4π − (∇U)² e^(−2U)/8π. Inside a body, with ∇²U = −4πρ_N, the first term is the body's own mass, ρ_N e^(−2U). Outside, the second term is all there is: a negative energy −(∇U)²/8π to leading order. That is Newton's gravitational field energy, −(∇Φ)²/8πG, the negative energy every textbook assigns to the field round a mass. Boonserm et al. (2018) call it a phantom scalar; Yilmaz called it the field's own stress-energy. Either way, **it is gravity's own energy, not new matter.** And in our model the exponential clock comes from the operation's lift (4.4.29.23), not from Einstein's equations, so nothing has to be posited to source it. Einstein's equations just read the field energy back.

**3. Two bodies (M3, panels 2 and 3).** Here is where a theory of many bodies is really tested. At first post-Newtonian order, general relativity's equations of motion for N bodies are Einstein, Infeld and Hoffmann's (1938). Every term but one is of a kind our model can match:

- the test-body terms, from the clock e^(−2U) and rulers e^(2U), which are general relativity's at this order (β = γ = 1);
- the terms from moving and accelerating sources, which come from the linear, retarded part of gravity. They need the ringing sync that the pulsars already demand (4.4.29.23); this page assumes it gives linearized general relativity.

The one term left is a body's pull being reduced by the potential it sits in: the −Σ_{c≠b} Gm_c/r_bc in the bracket. Built from bare masses, the model leaves it out (s = 0). Weighting each source by its clock rate, m_b e^(−U_ext(b)) ≈ m_b(1 − Σ_{c≠b} Gm_c/r_bc), puts it in with exactly the right coefficient (s = 1).

The check integrates the EIH equations with the switch s, after confirming the code against the textbook two-body formula (Blanchet 2014) to 5 × 10⁻¹⁵.

- **Orbit turning.** With clock-weighted sources, a pair at a = 2000 M, e = 0.3 turns 0.010332 rad per orbit, against general relativity's 6πM/(a(1−e²)) = 0.010357. Bare masses turn faster: ratio 1.0844 for equal masses and 1.0540 for 0.8 + 0.2, against the predicted 1 + ν/3 = 1.0833 and 1.0533. (At a = 200 M the ratio came out 1.094: there general relativity's own turning, 0.1 rad an orbit, mixes with the extra one, so the page uses a wider orbit. That miss is kept.)
- **The double pulsar** (J0737−3039, masses about 1.338 and 1.249, ν = 0.2497) would turn 8.3% fast. Its masses read from the turning would come out 11.3% low. The measured turning and the other relativistic effects (Shapiro delay, time dilation, orbital decay) give the same masses to well under 1% (Kramer et al. 2021). **Bare masses are ruled out.**
- **Action and reaction.** Leaving out the term removes a pull m₁m₂/r³ from each body. The pulls are equal, so the forces m₁ × m₁m₂/r³ and m₂ × m₁m₂/r³ are not, and an unequal pair pushes itself. On an eccentric orbit the push averages to a steady acceleration along the periastron line, m₁m₂(m₂ − m₁)/M × πe/(hpP). The 1PN centre of mass of a 0.8 + 0.2 pair accelerates at −2.06 × 10⁻¹² in the run, against −2.07 × 10⁻¹² predicted. With clock-weighted sources it is 9 × 10⁻¹⁵, the size of the next order, and it strays from a straight line by 0.03 M instead of 7.7 M.
- **PSR B1913+16** (1.438 and 1.390, e = 0.617): bare masses would push it at 5.7 × 10⁻⁷ m/s² along a periastron line that turns 4.2° a year. As a drift in the pulse rate that is up to 1.9 × 10⁻¹⁵ per second, 13 times the pulsar's whole spin-down rate (1.5 × 10⁻¹⁶ per second), and it would swing as the line turns. **Ruled out again.** This is the self-acceleration Will (1992) used to bound momentum non-conservation in the post-Newtonian framework (his ζ₂); I haven't re-checked his number here.
- **Energy.** With clock-weighted sources, the 1PN two-body energy holds to 1.2 × 10⁻⁵ of its size, and to a quarter of that at twice the size: what's left is the next order.

**4. Three bodies (M4, panel 4).** A pair of 0.5 and 0.3 at 400 M with a third body of 0.2 at 4800 M, for half an outer orbit. The 1PN centre of mass strays from a straight line by 0.08 M with clock-weighted sources and 4.5 M with bare masses, 57 times more. Three bodies add nothing new: the same term decides it, now with each body's pull reduced by the potential of the other two.

## What it means

- Misner's critique was aimed at Yilmaz's field equations, not his metric. Our model has the metric without the field equations, and bodies at rest do fall. That leaves one real many-body question: what sets a body's pull?
- The answer the data force is the clock-weighted pull: a body's pull is worth its mass times its clock rate. That reads as C70's price of energy (the price of energy at a place is its clock rate) applied to the source. If Brennan agrees, it closes the gap 4.4.29.18 left open, where "every mass slows its clock the same way" was assumed. It would be a source rule with an observational reason, matching general relativity at this order. **Not added to the axioms or core results; that is the maintainer's call.**
- Whether clock weighting keeps working at the next order (second post-Newtonian, where the double pulsar's timing is beginning to reach) is open. So is whether the ringing sync really gives linearized general relativity's moving-source terms. The second is the same question the pulsars raised in 4.4.29.23.

## Assumptions

- The exponential clock and rulers (the flagged patch C74, since retired, Dec 2, 04:28, after the spin check; see [AXIOMS.md](../../../../../docs/AXIOMS.md) section 6) give the test-body motion.
- The linear part of gravity, moving and accelerating sources with retardation, is assumed to be linearized general relativity's, which the ringing sync (4.4.29.23) would have to supply; nothing here derives it.
- Bodies are points; no spin, no tides, no radiation reaction (2.5PN), no 2PN terms.
- "Bare" means each body's field is built from its mass alone; "clock-weighted" multiplies it by e^(−U) at the body, kept to first order.
- The accelerations of other bodies on the right-hand side of EIH are taken at Newtonian order, as usual at 1PN.
- The double pulsar masses and the PSR B1913+16 elements are rounded published values; the statement that its masses agree to well under 1% is from Kramer et al. (2021), not re-derived.
- Everything here is checked numerically (scipy, DOP853 at rtol 10⁻¹²) or symbolically (sympy); nothing new in Lean.

## Forced fit

- **Tuned:** the source weighting. Clock-weighted sources were chosen because bare ones fail the pulsars; the weight e^(−U) is read from C70 and its coefficient matches general relativity's exactly, but it was picked to pass, not derived from the axioms. The page also stands on C74's patch.
- **Against:** the double pulsar's periastron advance and masses; PSR B1913+16's steady spin-down (no self-acceleration); EIH as the tested standard.
- **Where it broke:** bare masses, twice: the double pulsar's turning (+8.3%) and the self-push of PSR B1913+16 (13 times its spin-down). Also kept: at a = 200 M the numerical ratio missed the prediction by 1%, because general relativity's own turning mixes in there.

## Known vs new

- Known: Misner's critique (1995) and the reply (Alley, Aschan and Yilmaz 1995); the EIH equations (Einstein, Infeld and Hoffmann 1938; Blanchet 2014 for the two-body form); the exponential metric's phantom-scalar source (Boonserm et al. 2018) and its reading as field energy (Yilmaz); the self-acceleration test of momentum conservation (Will 1992); the double pulsar tests (Kramer et al. 2021). That GR's EIH term reads as a source's mass times its redshift factor is standard.
- Ours: putting the model's bare and clock-weighted sources side by side against EIH; the reading of the needed weight as C70's energy price. Reframing; the physics is general relativity's.

## Sources

Checked by research passes on Dec 1–2, 2026, except where noted.

- Misner, C. W. (1995), "Yilmaz cancels Newton", arXiv:gr-qc/9504050 (the journal reference wasn't confirmed). Alley, C. O., Aschan, P. K., Yilmaz, H. (1995), "Refutation of C. W. Misner's claims in his article 'Yilmaz cancels Newton'", arXiv:gr-qc/9506082.
- Yilmaz, H. (1958), Phys. Rev. 111, 1417. Boonserm, P., Ngampitipan, T., Simpson, A., Visser, M. (2018), arXiv:1805.03781.
- Einstein, A., Infeld, L., Hoffmann, B. (1938), Ann. Math. 39, 65. Blanchet, L. (2014), "Gravitational radiation from post-Newtonian sources and inspiralling compact binaries", Living Rev. Relativ. 17, 2.
- Will, C. M. (1992), "Is momentum conserved? A test in the binary system PSR 1913+16", ApJ 393, L59 (not re-checked here). Kramer, M. et al. (2021), "Strong-field gravity tests with the double pulsar", Phys. Rev. X 11, 041050 (not re-checked here).
