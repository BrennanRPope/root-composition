# Reality Check: Root Composition

**Met 0 of 62 across every domain · true but not yet in Lean 0 · inputs needed 0 · ruled out 0.**

- **Its domains:** every domain (7 of 7; it claims to unify everything). 62 of the 62 targets are in them.
- **Whole list: met 0 of 62 · true but not yet in Lean 0 · inputs needed 0 · ruled out 0.** This is the same sheet against every target, whatever it declares, so nothing is hidden.
- **Overlap tier (consistency requirements, not counted): 0 of 3 met; O1 not yet, O2 not yet, O3 not yet.**

Only the first figure is the score: a target is met only when the theory proves its goal in Lean from its own starting points (for a derived number: a formula in declared measured inputs, proved to land in the measured range). "True but not yet in Lean" counts answers the published literature derives and nobody has formalized here; "inputs needed" counts the measured constants the theory takes as given; "ruled out" counts where the theory gets it wrong. A theory is graded on the domains it claims to cover ([how domains work](https://github.com/BrennanRPope/reality-check/blob/main/docs/DOMAINS.md)). The targets and their sources are in [TARGETS.md](https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md). This page is written by Reality Check's workflow on every run.

![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)

**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. The score counts only Derived; the rest show how far along each journey is. An idea that came from another theory counts as Derived once it is proved in Lean from this theory's own starting points, and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or rests on outside results.

| | Label | Targets | Means | Answers |
|---|---|---|---|---|
| ![](fit-derived.svg) | **Derived** | 0 | fully proved in Lean from the theory's own starting points; the only label that counts |  |
| ![](fit-notInLean.svg) | **Not yet in Lean** | 0 | true of the theory: derived in the published literature (the answer says where), not yet proved in Lean here |  |
| ![](fit-partlyDerived.svg) | **Partly derived** | 15 | some steps are the theory's own (in Lean, or checked by a script); the rest is open | 15 partly shown |
| ![](fit-input.svg) | **Input** | 0 | a measured constant the theory takes as given, not claimed as a prediction |  |
| ![](fit-adapted.svg) | **Adapted** | 6 | made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match | 3 adapted, 3 forced fit |
| ![](fit-unproven.svg) | **Unproven** | 9 | leaned on without proof here: another theory's result, data processed through another theory, or an unproved guess | 9 unproven |
| ![](fit-doesNotApply.svg) | **Does not apply (refit)** | 0 | the theory has no such quantity: the number is inferred through another theory's model, and the answer names the raw data it would refit |  |
| ![](fit-ruledOut.svg) | **Ruled out** | 0 | the theory gets it wrong: it predicts something outside what was measured |  |
| ![](fit-notYet.svg) | **Not yet** | 32 | nothing yet | 32 not yet |

## Domains

A theory is graded on the targets in the domains it declares. The count beside each domain is how many targets it holds (a target can sit in more than one), so a small declared domain shows as a small test.

| Domain | Targets in it | Declared by this theory | Met | Not yet in Lean | Ruled out |
|---|---|---|---|---|---|
| Gravity | 12 | **yes** | 0 | 0 | 0 |
| Light and electromagnetism | 5 | **yes** | 0 | 0 | 0 |
| Quantum and atomic | 16 | **yes** | 0 | 0 | 0 |
| Particles and nuclei | 23 | **yes** | 0 | 0 | 0 |
| Heat and information | 4 | **yes** | 0 | 0 | 0 |
| Cosmology | 9 | **yes** | 0 | 0 | 0 |
| Spacetime and motion | 10 | **yes** | 0 | 0 | 0 |

## Matter and particles

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| M1 | Particles and nuclei | Ordinary matter lasts. The proton has never been seen to decay. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Kept turns last on a cold net but never move (C75, C99); on a warm net they move but none lasts, and no travelling bump keeps its shape (4.4.29.33, C100). The light-speed writer with a turn weight both lasts and moves in a counted sense (Dec 5): one tick keeps its total weight on a ring, and every wave in it moves below light speed (proved). Its shape spreads, as a free electron's does, it rests on axiom 6's tick and axiom 7's complex values (both flagged), and nothing yet bars it from decaying into lighter things, so not yet derived. Originally from the Feynman checkerboard (Feynman and Hibbs 1965) and quantum walks (Meyer 1996). Lean: `LeaningHelix.Walker.step_keeps`, `LeaningHelix.Walker.tick_square`, `LeaningHelix.Walker.speed_below`. |
| M2 | Particles and nuclei, Quantum and atomic | Unstable particles decay at random with a fixed half-life: a sample falls off exponentially, as far as it has been followed. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | The cheapest kept turn cannot decay (proved). No half-lives or exponential decay yet. Lean: `KeptTurns.cheapest_cannot_decay`. *Provisional target: The tolerance 1/20 is looser than every limit read from Norman et al. 1988, whose table has not been re-opened.* |
| M4 | Particles and nuclei | Every particle that exists alone carries a whole number of electron charges. | ![](fit-adapted.svg) Adapted (forced fit) | Turn counts are whole by construction; charge in thirds comes from three coils chosen to match (C94, forced fit). Originally from the quark model (Gell-Mann and Zweig, 1964). |
| M5 | Quantum and atomic, Particles and nuclei | Matter particles have spin one half: a full turn flips their sign and only two full turns bring them back. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | A held turn flips at one full turn and returns at two (proved). The light-speed writer's turning arrays, built from the operation's turns and their undo, need four real parts in full space, Dirac's four-part form (proved, Dec 4; built on flagged axiom 6's undo). A writer that lasts and moves exists in one dimension (M1), not yet in full space. Originally from Dirac (1928). Lean: `Whirl.two_pi_lift`, `Whirl.four_pi_lift`, `LeaningHelix.Zigzag.space_wave`, `LeaningHelix.Zigzag.one_plane_too_small`. |
| M6 | Quantum and atomic, Particles and nuclei | Two identical spin-½ particles never share a state (exclusion), while whole-spin particles bunch. | ![](fit-notYet.svg) Not yet | Nothing yet on exclusion or bunching. |
| M7 | Quantum and atomic, Particles and nuclei | Particles of one kind are identical: swapping two changes nothing measurable, and they share one mass. | ![](fit-notYet.svg) Not yet | Waits on a lasting particle (M1). |
| M8 | Particles and nuclei | Every particle has an antiparticle with the same mass and opposite charge, and a pair can annihilate into light. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Every kept turn has an opposite at the same cost (C89), and on a warm net a pair always meets and unwinds (4.4.29.33.3.1). Light from it, and masses to compare, wait on M1. |
| M9 | Particles and nuclei | Matter comes in three copies that differ only in mass; no fourth has been found below 100 GeV. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| M10 | Particles and nuclei | Quarks are never seen alone: everything that exists alone is colourless, and quarks carry thirds of the electron's charge. | ![](fit-adapted.svg) Adapted (forced fit) | Quarks never alone comes out with coils chosen to match, but three quarks don't cancel and there is no string (C92, C94, C97). Originally from quark confinement (the quark model and QCD). |
| M11 | Particles and nuclei, Quantum and atomic | The proton has a size: its charge radius is 0.841 fm. | ![](fit-unproven.svg) Unproven | A particle's width comes only from an unproven size-holding knob (C86, C89); without it, about 7 cells (C91). Originally from the Ginzburg–Landau size-holding cost (1950). |
| M12 | Particles and nuclei, Cosmology | The universe holds far more matter than antimatter. | ![](fit-notYet.svg) Not yet | Nothing yet. |

## Forces

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| F1 | Light and electromagnetism | Charges pull or push as 1/r², and light is the wave of the same field: its speed is fixed by the electric and magnetic force constants. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Boosting the wave equation is a step of the operation (proved, a reframing of known math). The 1/r² pull and the field itself are not derived. Lean: `Electromagnetism.wave_cross_zero_iff`. *Provisional target: The 3 × 10⁻¹⁵ and the 10⁻⁴ come from sources not re-opened (Williams, Faller and Hill 1971; Rosa and Dorsey 1907).* |
| F2 | Particles and nuclei | The charged weak force tells left from right: it acts on left-handed particles and right-handed antiparticles only. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| F3 | Particles and nuclei | The strong force weakens at short range: its strength falls as the energy rises, over every range measured. | ![](fit-adapted.svg) Adapted (forced fit) | Binding grows with the log of distance, not in step with it; the coils were chosen to match (C92, C94, C97). Originally from QCD's confinement and asymptotic freedom (Gross, Wilczek and Politzer, 1973). |
| F4 | Particles and nuclei | Forces are carried by whole-spin particles. Seen: the massless photon, the charged W and the heavier neutral Z, all with spin 1, and gluons. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| F5 | Particles and nuclei | There is a spin-0 boson that couples to other particles in proportion to their mass. | ![](fit-notYet.svg) Not yet | Nothing yet. |

## Gravity

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| G1 | Gravity | Everything falls the same way, whatever it is made of. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Gravity enters as each place's clock rate, which anything with a clock reads the same way (C69, C70). That matter is made of the net's turns isn't shown. |
| G2 | Gravity | Gravity pulls as 1/r² and in proportion to both masses, from a twentieth of a millimetre to the size of the solar system. | ![](fit-unproven.svg) Unproven | Comes with Einstein's equation, which the relabelling-fair frame gives; fairness to sliding points in 4D is unproven (C80, C81). Originally from Einstein's general relativity (1915). *Provisional target: The 1 part in 100 across the band is deliberately loose; the band tolerances (Adelberger et al. 2003) have not been re-opened.* |
| G3 | Gravity | Light passing the Sun bends, by twice what Newton's gravity would give a particle. | ![](fit-unproven.svg) Unproven | 1.751 arcseconds with nothing tuned (C69), but on the working assumption that relabelling points costs nothing, which at this order makes the theory general relativity; and the measured value is fitted through PPN's γ. Both make it unproven, so a Lean proof of the number would not make it count. Originally from Einstein's general relativity (1915). Lean: `SyncStretch.frame_sync_gamma_one`. Predicts 1751000 microarcseconds (measured range 1750750 to 1751450). |
| G4 | Gravity | Mercury's orbit turns faster than Newton's pull from the other planets explains. | ![](fit-unproven.svg) Unproven | 42.98 arcseconds a century (C69), on the same working assumption as G3, and the measured residual comes from ephemerides fitted in the PPN framework, so it is unproven twice over. Originally from Einstein's general relativity (1915). Predicts 4298 hundredths of an arcsecond per century (measured range 4290 to 4306). *Provisional target: The window 42.90 to 43.06 is an inherited round figure with no traced source for its width.* |
| G5 | Gravity | Clocks run slower lower down in a gravitational field. | ![](fit-unproven.svg) Unproven | The price of energy at a place is its clock rate (proved), which reads as the gravitational redshift (C70), compared with raw clock measurements. But that every mass slows clocks the same way is put in, the unproven piece of docs/AXIOMS.md section 4, so the slowing itself is unproven. Originally from Einstein's equivalence principle (1907–1911). Lean: `BudgetPrice.shadow_price_is_potential`. |
| G6 | Gravity | Gravitational waves travel at the speed of light and stretch space in the two crossed patterns of a spin-2 wave. | ![](fit-unproven.svg) Unproven | Waves come with Einstein's equation from the relabelling-fair frame (C80), which borrows fairness to sliding points (C81). Originally from Einstein's gravitational waves (1916). |
| G7 | Gravity | There are dark compact objects of millions of solar masses, and the one at the centre of our galaxy casts a shadow of the predicted size. | ![](fit-unproven.svg) Unproven | The spinning hole is Kerr's and rings as GW250114 did, through the relabelling-fair frame (C80, C81). The earlier exponential patch rang about 15% low and was retired (C79). Originally from Kerr's spinning black hole (1963). *Provisional target: No window is set: Sgr A*'s mass and distance (GRAVITY) have not been re-opened. Until they are, this target has no Lean goal and can't be met by anyone.* |
| G8 | Gravity | A gyroscope orbiting the spinning Earth slowly turns in the direction of the spin. | ![](fit-unproven.svg) Unproven | Comes with the Kerr solution (C80). Originally from Lense and Thirring (1918) and Kerr (1963). |
| G9 | Gravity, Cosmology | The outer parts of galaxies turn faster than the pull of their visible matter gives under Newton's law. Whether unseen matter or a different law is the cause is open. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| G10 | Gravity | The orbit of the Hulse–Taylor pulsar shrinks, at the rate at which gravitational waves would carry its energy away. | ![](fit-notYet.svg) Not yet | Not worked out. Waves come with Einstein's equation through the relabelling-fair frame (G6; C80, C81), which is unproven, and the binary pulsar's rate of orbital decay has not been computed here. |
| G11 | Gravity | A radio signal passing the Sun is delayed, by twice what the slowing of clocks near the Sun alone would give. | ![](fit-notYet.svg) Not yet | Not worked out. The radar delay past the Sun has not been computed here; the frame behind the light-bending number (G3; C69) is unproven. |

## Light, the speed limit and moving frames

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| L1 | Spacetime and motion, Light and electromagnetism | Light's speed is the same whatever the motion of its source, and slower speeds do not simply add. | ![](fit-adapted.svg) Adapted | Adapted (Dec 5 review): `l1` proves the goal (as restated Dec 5, on squared speeds) for the pieces this sheet hands over, but the proof is special relativity's Doppler-factor algebra line for line, and the step that ties it to the operation (composing velocities is the operation, compose_is_operation) isn't used in it. Read the lift as the Doppler factor squared and the operation's wall is light speed (C114, C10); deriving the velocity kit from the axioms, rather than reading it, is what would make this derived. c = 1 is a choice of units. Originally from Einstein (1905); Bondi's k-calculus (1964). Lean: `RootCompositionCheck.l1`, `LeaningHelix.Doppler.below_iff`, `LeaningHelix.Doppler.light_iff_wall`, `LeaningHelix.Doppler.compose_is_operation`. *Provisional target: The measured window on how speeds compose (the drag fraction 0.41 to 0.46 near 0.75c) is not in the goal yet: its source has not been re-opened, and a number that is not confirmed may not decide a score.* |
| L2 | Spacetime and motion | No experiment can tell a moving laboratory from one at rest. | ![](fit-unproven.svg) Unproven | Fairness to turning frames comes from the axioms; fairness to sliding points in 4D stays unproven (C81). Originally from Einstein's general covariance (1915). |
| L3 | Spacetime and motion | Space has three directions and time one, and boosts in different directions don't commute. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Complex values give one time and three space directions (C47, C82), but only with flagged axioms 6 and 7. |
| L4 | Spacetime and motion | Nothing outruns light, and causes come before their effects for every observer. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | In the log a change spreads at most one cell per row, so every influence stays inside the light cone (proved; C56). The goal as restated on Dec 5 also asks for an influence that travels exactly at c, which this sheet's example (one cell in two rows, counted from the log's first row) doesn't show, so the goal is not proved for these pieces any more. Partly derived either way: the log's local two-row write is axiom 6's tick, whose flag is still on (C113, C121). Lean: `GrownHelix.light_cone`, `AppendOnly.readBack_is_write`. |
| L5 | Spacetime and motion | Moving clocks run slow. | ![](fit-adapted.svg) Adapted | Adapted (Dec 5 review): the clock rate 2D/(D² + 1) is put in as the kit's clock rather than derived from the axioms (C114). It is positive below light and its square is 1 − speed² (proved). The goal as restated on Dec 5 also asks that the rate be the one boosts give, and this sheet hands over no boosts, so the goal is not proved for these pieces any more. Originally from Einstein (1905). Lean: `LeaningHelix.Doppler.rate_pos`, `LeaningHelix.Doppler.rate_sq`, `LeaningHelix.Wall.clock_stops_near_wall`. |
| L7 | Spacetime and motion, Particles and nuclei | Mass lost against energy given off: when a silicon or sulfur nucleus gives off gamma rays after taking in a neutron, the mass it loses (weighed in a Penning trap) times c² matches the gamma rays' energy (measured by crystal diffraction). | ![](fit-notYet.svg) Not yet | Nothing yet. Mass lost and energy given off are not built from the axioms. |

## Quantum behaviour

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| Q1 | Quantum and atomic | Some measurements disturb each other: measure A, then B, then A again, and the second A need not repeat the first, though A straight after A always does. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Maps on different dials don't commute (proved; C06). Measurement itself isn't built from the axioms. Lean: `CircleOp.LawNonComm.order_gap`, `CircleOp.LawNonComm.quat_order_matters`. |
| Q2 | Quantum and atomic | Single particles interfere with themselves, even sent one at a time: a dark fringe appears where either path alone gives clicks, and the rest of the pattern still gets clicks. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Feynman's path sum is the operation at k = i (C15, C61, C65); a single particle to interfere waits on M1. Originally from Feynman's path integral (1948). Lean: `Checkerboard.circ_chain`. |
| Q3 | Quantum and atomic | Paths interfere in pairs and no further: with three paths open, the pattern is fully accounted for by the one-path and two-path patterns. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | For a pair read at two ends, the rule is forced to the half turn (1 + cos θ)/2 (C72), on flagged axioms 6 and 7. Not shown in general. Lean: `Entanglement.half_turn_trades_nothing`. |
| Q5 | Quantum and atomic | Entangled pairs beat Bell's limit of 2 and still send no signal. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | The axioms alone stay within Bell's 2 (proved; C71). The half-turn rule reaches exactly 2√2, never more, and sends no signal (proved Dec 2; C72). Getting the half-turn rule still needs flagged axioms 6 and 7 (C98) and the append-only log (C25, a hypothesis), so it can't count yet. Originally from Bell (1964) and Tsirelson (1980). Lean: `Entanglement.chshFixed_pm`, `Entanglement.half_turn_never_more`, `Entanglement.half_turn_reaches`, `Entanglement.half_turn_no_signal`. |
| Q6 | Quantum and atomic | An ideal measurement, repeated at once, gives the same result; before the first, the result was a matter of chance. | ![](fit-notYet.svg) Not yet | An append-only log keeps one record (C25, a hypothesis); collapse fits it only as bookkeeping (C60). |
| Q7 | Quantum and atomic | Atoms have sharp spectral lines: hydrogen's levels form a discrete series that converges on the ionization limit, with gaps in the ratios 1 − 1/n². | ![](fit-adapted.svg) Adapted | Energy is read as a turning rate (C14, a position): Planck's and Einstein's E = ħω reworked into the operation's quantum dial, so adapted, not derived. No discrete levels yet. Originally from Planck (1900) and Einstein (1905). *Provisional target: The 1 part in 10⁴ is looser than the data; a tight window on the 1S–3S to 1S–2S ratio waits on a confirmed 1S–3S figure.* |
| Q8 | Quantum and atomic, Particles and nuclei | The electron's magnetic moment is g/2 = 1.001 159 652 180 59 (13). | ![](fit-notYet.svg) Not yet | Nothing yet. |
| Q9 | Quantum and atomic | Position and momentum can't both be sharp: the product of their spreads is at least ħ/2. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| Q10 | Quantum and atomic | The results of nine yes-or-no measurements in a square can't all have been fixed in advance: their row and column products beat the limit of 4 that fixed values must keep (contextuality). | ![](fit-notYet.svg) Not yet | Nothing yet. The work on Bell's limit (Q5) is for a pair read at two ends and does not cover a square of nine measurements. |
| Q11 | Particles and nuclei | The muon's magnetic anomaly, (g − 2)/2, is 0.001 165 920 715 (145). | ![](fit-notYet.svg) Not yet | Nothing yet. |

## Time, heat and information

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| T2 | Heat and information | From an ordered start, an isolated system's coarse-grained entropy is never below its starting value and rises; falls happen only as fluctuations, rarer the larger they are. | ![](fit-notYet.svg) Not yet | Carnot's step is a step of the operation (C18), but the second law isn't derived. |
| T3 | Heat and information | Erasing one bit costs heat: on average at least kT·ln 2, and that floor can be approached. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| T4 | Heat and information, Quantum and atomic, Spacetime and motion | No loss of information has been seen in an isolated system: evolutions that have been reversed come back, and any built-in loss is below the measured limits. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Proved in Lean for the closed system this sheet hands over (`t4`, Dec 5): two rows of the log on any dial, off the wall, ticking by next = now ∘ step ∘ pull, are undone exactly by the same tick run the other way, for every pull read off the current row, a meeting or not; the operation's self-writing rule (C28) is the case of one meeting with the neighbours. Partly derived, not derived: the proof doesn't use the flagged reading that a pull is a meeting, but it does use that a frame's tick reads its last two entries and the pull only the current row. That two-entry form is axiom 6's tick part, whose flag is still on (C113, C121): its reason for two entries, that the tick is a turn, holds only when the pull is a meeting. And that the universe is such a log is a hypothesis (C25). The part with nothing flagged under it is narrower: any turn at one cell that can't tell where its zero sits is undone (C119), which covers a cell turning alone and no pull between cells, so it is not the theory's whole evolution and isn't offered as met. Lean: `RootCompositionCheck.t4`, `RootCompositionCheck.tickNext_back`, `RootCompositionCheck.meeting_tick_writes`, `OwnZeroTick.tick_from_zero`, `OwnZeroTick.tick_from_rest`, `GrownHelix.writes_mirror`, `GrownHelix.writes_prev_unique`, `NoSharedZero.rezero_undone`, `AppendOnly.history_from_two`. |

## What is conserved

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| C1 | Spacetime and motion | Energy is conserved. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | A lossless net keeps its starting cost (C91). No energy tied to time yet. |
| C2 | Spacetime and motion | Momentum is conserved. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| C3 | Spacetime and motion | Angular momentum is conserved. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| C4 | Particles and nuclei, Light and electromagnetism | Electric charge is never made or lost: whatever turns into whatever, the total charge stays. | ![](fit-partlyDerived.svg) Partly derived (partly shown) | Kept-turn counts add up across any split (proved), so the total is kept. That kept turns are electric charge isn't shown. Lean: `KeptTurns.total_append`. |

## The universe as a whole

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| K1 | Cosmology | The universe expands: farther galaxies recede faster, and distant events are seen slowed by the same factor that stretches their light. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| K2 | Cosmology | Over the last few billion years the expansion has been speeding up. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| K3 | Cosmology, Heat and information, Light and electromagnetism | Space is filled with heat radiation with a blackbody spectrum, the same in every direction to better than 1 part in 1000 once our own motion is removed. | ![](fit-notYet.svg) Not yet | Nothing yet. *Provisional target: The evenness bound of 1 part in 10³ is safe on an estimate of the sky's extremes that has not been checked against the Planck map.* |
| K4 | Cosmology | The light elements formed in the first minutes: about a quarter of ordinary matter is helium. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| K5 | Cosmology | Galaxies and clusters grew from ripples of a few parts in 100,000, in step with the expansion. | ![](fit-notYet.svg) Not yet | Nothing yet. *Provisional target: The 10% is from growth-rate figures not re-opened.* |
| K6 | Cosmology | Space is flat on the largest scales, to within 1%. | ![](fit-notYet.svg) Not yet | Nothing yet. |

## The numbers nature picked

Numbers no theory yet predicts; taking one as an input is not a failure.

| Id | Domains | What reality shows | Label | Where it stands |
|---|---|---|---|---|
| N1 | Light and electromagnetism, Quantum and atomic | The fine-structure constant at low energy: 1/α. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| N2 | Particles and nuclei | The proton is 1836.152673426 times as heavy as the electron. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| N3 | Particles and nuclei | The muon is 206.7682827 times as heavy as the electron. It stands for the whole unexplained list of masses (with M9). | ![](fit-notYet.svg) Not yet | The only knob-free try, squared turn counts, misses the muon's and tau's ratios by about 5% (C89). |
| N4 | Gravity, Particles and nuclei | Gravity is extremely weak: between two protons it is about 10³⁶ times weaker than their electric push. | ![](fit-notYet.svg) Not yet | The cell fixes only cell/tick = c; its size needs ħ and G (C53). |
| N5 | Cosmology | The dark energy today, written as a cosmological constant in Planck units: Λ times the Planck length squared, about 3 × 10⁻¹²². It is the size of K2, not a separate observation. | ![](fit-notYet.svg) Not yet | Nothing yet. |
| N6 | Particles and nuclei | The Higgs boson is 1.373 times as heavy as the Z boson. | ![](fit-notYet.svg) Not yet | Nothing yet. |

## Overlap tier: consistency requirements, not measurements

Where domains meet and data is scarce or absent. **These are not experimental targets and are never counted in the score above.** Each is a consistency requirement, and each says what it is grounded in. Only a theory that claims to unify everything is asked for them. None has a Lean goal yet, so none can be shown as met.

| Id | Where domains meet | The requirement | Grounded in | Label | Where it stands |
|---|---|---|---|---|---|
| O1 | **Black hole interiors** (Gravity, Quantum and atomic) | The theory says what happens to matter that falls into a black hole all the way in. Its own equations keep giving finite answers there: no place where a predicted density, curvature or tidal force is infinite, and no path of a falling body that simply ends. Outside the horizon it gives what is measured (G5, G6 and, once it has a window, G7). | A consistency requirement, not a measurement. Nothing inside a horizon has been observed, and nothing there can be seen from outside. It is grounded in a theorem: general relativity, given a trapped surface and matter with non-negative energy density, predicts paths that end after a finite time (Penrose 1965; Hawking and Penrose 1970), so general relativity predicts that its own description stops. What is observed is the outside only: horizon-scale images and mergers (G6, G7). Sources: Penrose, Phys. Rev. Lett. 14, 57 (1965); Hawking and Penrose, Proc. R. Soc. Lond. A 314, 529 (1970); Hawking and Ellis, The Large Scale Structure of Space-Time (1973). | ![](fit-notYet.svg) Not yet | Nothing yet. The horizon-free exponential clock that once spoke to this was retired on Dec 2, 2026 (C74, C79, C80). |
| O2 | **The very early universe** (Cosmology, Gravity, Quantum and atomic, Particles and nuclei) | The theory's history of the universe can be followed back past the first minutes with its own equations still giving finite answers: no moment at which a predicted density, temperature or curvature is infinite, and no moment before which the theory says nothing. From the first minutes on it gives the expansion and the relics that are measured (K1, K3, K4). | A consistency requirement, not a measurement. The earliest times with direct data are the first minutes (the light elements, K4) and about 380,000 years (the afterglow, K3); nothing earlier has been measured. It is grounded in theorems: general relativity with ordinary matter predicts that an expanding universe has paths that end a finite time ago (Hawking and Penrose 1970), and a universe that has on average been expanding can't be continued back for ever (Borde, Guth and Vilenkin 2003). Sources: Hawking and Penrose, Proc. R. Soc. Lond. A 314, 529 (1970); Hawking and Ellis, The Large Scale Structure of Space-Time (1973); Borde, Guth and Vilenkin, Phys. Rev. Lett. 90, 151301 (2003). | ![](fit-notYet.svg) Not yet | Nothing yet. |
| O3 | **Black hole entropy** (Gravity, Quantum and atomic, Heat and information) | Counting the theory's own microscopic states of a black hole gives the Bekenstein–Hawking entropy for large black holes: S = k·c³·A/(4·G·ħ), a quarter of the horizon's area A in Planck units, with the factor ¼ coming out of the count and not put in. | A consistency requirement, not a measurement. The area formula is a theoretical result: Bekenstein (1973) argued that a black hole's entropy is proportional to its horizon area, and Hawking (1975) fixed the factor ¼ by calculating, with quantum fields on a curved background, that a black hole radiates at temperature ħc³/(8πGMk). That radiation has never been detected (for a black hole of the Sun's mass it is about 6 × 10⁻⁸ K, far below the afterglow's 2.7 K), and no black hole's entropy has been measured. What has been checked against data is only that horizon area did not shrink in one merger (Isi et al. 2021), which TARGETS.md records under G7 as a consistency check of general relativity. Sources: Bekenstein, Phys. Rev. D 7, 2333 (1973); Bardeen, Carter and Hawking, Commun. Math. Phys. 31, 161 (1973); Hawking, Commun. Math. Phys. 43, 199 (1975); Isi et al., Phys. Rev. Lett. 127, 011103 (2021). | ![](fit-notYet.svg) Not yet | Nothing yet. |

## Merged targets (not counted)

| Id | What was observed | What happened |
|---|---|---|
| M3 | Particles come in a few discrete kinds, and every particle of a kind has the same mass. | Merged into M7: its main clause was true by definition. "A state's rest mass is its kind's mass" is now part of M7, and the measured masses are N2 and N3. |
| L6 | Two boosts in different directions leave a rotation behind (Thomas precession). | Merged into L3: it follows from the restated L2 and L3, no experiment isolates it (its evidence goes through atomic theory), and as written special relativity could not meet it over the rationals. Its non-commuting clause is now part of L3. |
| Q4 | Quantum amplitudes need complex numbers; real ones are not enough. | Merged into Q5: the reading "amplitudes need complex numbers" is disputed and depends on how a theory is written (Hoffreumon and Woods 2025), and without it what is left is a second Bell-type score. The measured scores are recorded here. |
| T1 | Time has a direction: we remember the past and not the future. | Merged into T2: no measurement and no neutral definition of a record (it passed with "record := earlier"), and its explanation is T2's. |
