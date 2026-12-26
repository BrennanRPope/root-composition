# Negative energy as information not yet erased

**Tree [4.4.29.28-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 3.3 (quantum)

> **Retired patch (Dec 2, 2026).** The throat part of this page (and C77) rests on the exponential clock and rulers (C74), which the maintainer retired on Dec 2 at 04:28 after it missed GW250114's ringing ([4.4.29.29](../4_4_29_29__spin-check/README.md), C79; [4.4.29.30](../4_4_29_30__ruler-check/README.md), C80). The bookkeeping of used information (C76) does not depend on it. The throat part is kept as a result about the patch.

> **Questions (Dec 2, 2026).** Is negative energy erased information, like a low-pressure system in weather? A black hole erases a great deal of information, so there should be a flow that pays the energy back into the system, and it might be Hawking radiation: what is that payback? How does the information paradox fit the current model? And is there a point where no flow inward can cover the debt any more?

**Result. Negative energy is bookkeeping, but of information used, not information waiting to be erased.** A place can drop below the vacuum only if someone holds a record of its own jitter and acts on it, the depth is set by the bits that record holds about that place, and the low is refilled by the energy it cost to write the record, arriving at light speed, even though nothing is ever erased. That rules out the literal reading (in an append-only log nothing is erased, so every low would be permanent) and keeps a sharper one. With the flagged exponential clock (C74) there is no horizon, so a black hole holds a record rather than destroying it: the hold grows as e^(2M/r) with depth, and a record that sinks to about one hundredth of the throat's radius stays in for a Page time. The payback flow is there but it is not thermal and it is tiny; in the empty geometry the outflow's entropy only creeps up, because what falls through the throat goes to the far side. A Page-like rise and fall needs matter stopped at depth to send the record back, and then the outflow carries a pulse of negative energy exactly where its entropy turns over: the payback, as a low. And there is no debt crisis: the informational debt is capped and always covered, and the exponential clock never needs infinite force to hold matter still, so it has no point of no return. Most of the pieces are known physics; what is ours is putting them on one set of books.

![Six panels: a low needs a record; the low fills with no erasure; depth against window; how long the slow clock holds a record; the outflow's entropy; support force against depth](figures/ne1_negative_energy.png)

## The journey

**1. Can frames go below the vacuum at all? (T1, rule-it-out first.)** Frame sync's cost is a sum of squares: each frame's own motion, and each sync spring's stretch. So no classical state of the frames puts any cell below the agreed state; 20,000 random states agree, and the smallest eigenvalue of the local energy is exactly 0. A low needs the quantum level, where ħ is unproven (AXIOMS section 4). This is the known fact that classical fields obey the energy conditions; it bounds where the low can live.

**2. A low needs a record (T2, panel 1).** Quantise the sync springs (a chain of coupled oscillators, the simplest quantum field). Alice reads her cell, which writes a record. Bob, six cells away, kicks his own cell by an amount set by the record. Bob's cell then sits below the vacuum. With the record erased first, Bob kicking blind with the same spread, his cell only ever goes up (every one of six runs). So the low is made by using information. How much? Exactly

  deficit = E_max × (1 − 2^(−2I)),

to 5 parts in 10⁹, where E_max is the zero-point energy of Bob's own kick mode and I is the number of bits the record holds *about Bob's local jitter*, not about Alice's cell. The first bit buys three quarters of the cap. That is the miss on the way: a perfect record of Alice's cell holds unlimited bits but buys a capped deficit, because almost none of those bits are about Bob. Bits are not the currency; bits about the place are. The cost of writing the record (Alice's reading kicks her own cell) always covers the deficit, by a factor of 29,000 or more here. Known: this is Hotta's quantum energy teleportation (Hotta 2008 to 2011; Nambu and Hotta 2010 on this very chain). The 1 − 2^(−2I) form is the Gaussian identity behind it; we have not found it printed this way (reframing, unsure).

**3. Nothing is erased, yet the low fills (T3, panel 2).** The chain is reversible, like the append-only log (C28: the log reads back and erases nothing). If "negative energy = information not yet erased" were literal, Bob's low would stay forever. It doesn't: it deepens briefly as it spreads, then fills at t = 2.5 when the leading edge of Alice's write energy reaches Bob's cells, and overshoots to 27,000 times the deficit. Over the whole chain the total never goes below the vacuum at any moment: a low is always local, always paid for elsewhere. **Ruled out: the literal reading.** Kept: a low is information used before its write cost has arrived. In weather terms, the low-pressure cell is real, and the wind that fills it is the energy spent writing the record. Known: quantum interest (Ford and Roman 1999), and Hotta's energy balance.

**4. How deep, for how long (T4, panel 3).** Find, exactly, the deepest low any quantum state of the chain allows at one cell, averaged over a time window t0. It falls as t0^(−2.02) and sits within 7% of Flanagan's 1997 optimal bound, −1/(24π t0²) in natural units, never past it. So a low of depth ρ lasts only about 1/√(24π|ρ|): borrow big, briefly. Checked in one space dimension only; the 3+1 version (Ford and Roman 1995) is cited, not checked. Landauer's kT ln 2 per erased bit says nothing here: the vacuum is at zero temperature, so it allows any number of erasures for free, and the low is set by ħ and the window instead.

**5. Does this supply the throat's field? (T5) No.** In general relativity the exponential metric needs a negative energy density everywhere outside a mass. Sympy gives ρ = −M² e^(−2M/r)/(8π r⁴), which is exactly Newton's field energy −|∇U|²/8πG read in proper units (the total outside 1000 M is −M²/2R to 0.05%), with the null energy condition broken everywhere. The throat page found the same, independently ([4.4.29.26](../4_4_29_26__the-throat/README.md), and [4.4.29.27](../4_4_29_27__many-bodies/README.md) for many bodies). Our lows can't supply it: they are short and repaid, and this one is static and permanent, which the quantum inequalities forbid for ordinary fields; for the Sun it is 10⁴¹ J held forever against about 10⁻³⁵ J for a window of the Sun's size. So the plain answer is **not supplied by the information picture.** It is the crowd's own binding energy (Yilmaz's reading), carried by the flagged patch, not a debt.

**6. How long the slow clock holds a record (T6, panel 4).** With no horizon, a signal from depth r gets out; the round trip below the photon sphere takes 2∫e^(2M/r)dr. At the throat it is a few M (40 μs for the Sun, 3 minutes for Sgr A*). At a tenth of the throat radius, 27 s for the Sun and almost 4 years for Sgr A*. At a fiftieth, 10³⁴ s. A record held for a Page time (1.1 × 10⁶⁷ yr for the Sun, 9 × 10⁸⁶ yr for Sgr A*) sits at depth M/97 for the Sun and M/112 for Sgr A*, where clocks run e^(−97) and e^(−112) slow. Holding is never forever, but it is steep. The depth is wherever matter stops, which the vacuum metric doesn't say.

**7. Echoes and ringdown (T7).** The wave barrier peaks at the photon sphere and falls to nothing beyond the throat (2 × 10⁻⁸³ at r = 0.02 M), so a wave that crosses never comes back: no echoes from the empty geometry, and the eikonal ringdown is 4.4% lower than GR's at the same mass. Both agree with 4.4.29.26, which found GW250114 allows only about 2%: the warning stands. If matter stops at depth r_c, echoes appear with T6's delay as their spacing.

**8. The payback flow (T8).** Drop a star from the photon sphere. Its own clock reaches r = 0.0105 M in 6.1 M of proper time, while its light from there arrives at e^181 M. A thermal, Hawking-like outflow needs the redshift to grow exponentially in outside time (Barceló, Liberati, Sonego and Visser 2006). Here it grows like t: the effective surface gravity is κ ≈ 1.06/t. In 1+1 dimensions the outflow's energy flux is (κ² + 2κ̇)/48π, which for κ = 1/t is −1/(48π t²): the late outflow is itself a faint negative-energy flux, and the total after t = e^10 M is 3 × 10⁻⁷ quanta-worth, against GR's 10⁷⁶ for the Sun. What does come out is the star's own light, slowed and reddened. Its entropy, (1/12) ln z, creeps up: 1.2 nats at e^10 M, 15.7 nats at e^177 M, and never falls, because the partners of those quanta fall through the throat to the far side and stay there.

**9. A Page curve? (T9, panel 5.)** In the empty exponential geometry: no. The outflow's entropy keeps rising, slowly, forever. **Ruled out: the empty throat does not return the record.** Put matter at the depth that holds a record for the Sun's Page time (M/97) and let it send the partners back: the entropy rises to 16 nats, then falls after e^185 M. In 1+1 the outflow's energy is fixed by its entropy (Bianchi and Smerlak 2014: F = (3/π)S′² + S″/2π). Where the curve turns over S″ < 0, and the flux goes negative: about one quantum's worth at the turnover's own frequency. So the expected payback system exists, but only with something at depth, and it shows up on the books as a low: when the record starts coming home, the outflow briefly carries negative energy. The partner's return time and the shape of the fall are toy choices; the sign is the result.

**10. A debt crisis? (T10, panel 6.)** Rule-it-out: a threshold exists if either debt can outgrow its repayment. (a) The informational debt can't: its depth is capped at E_max whatever the bits, its write cost always covers it, and a deeper or longer low is not left unpaid, it is a state that cannot exist. (b) The geometry's debt is GR's horizon: the force per unit mass needed to hold matter still diverges at r = 2M, so past it no support, however large, covers the pull. With the exponential clock that force peaks at 4/e² ≈ 0.54 c⁴/GM at r = M/2 (3.3 × 10¹³ m/s² for the Sun) and then falls to zero deeper in. **No threshold in either picture.** One caveat kept from 4.4.29.26: a body that falls all the way meets an unbounded sideways tide at the far end of the bag. That is a tear for a faller, not a point where support fails. Whether real matter can supply the finite support at depth needs interior equations the model doesn't have yet.

## What the checks found (one-time run, saved)

| Test | Rule-it-out (written first) | Found | Verdict |
|---|---|---|---|
| T1 classical frames | Any cell below the agreed state fails | Lowest 0 (eigenvalue), 7 × 10⁻¹⁰ (random) | **No classical lows** |
| T2 the record | Low must need the record; blind kick must be ≥ 0; write cost must cover it | deficit = E_max(1 − 2^(−2I)) to 5 × 10⁻⁹; blind ≥ 0; cover ≥ 2.9 × 10⁴ | **Low = bits used** |
| T3 refill, no erasure | A literal reading leaves the low forever | Fills at t = 2.5 as write energy arrives; total never below vacuum | **Literal reading ruled out** |
| T4 how deep | Depth ∝ t0⁻², within Flanagan's bound | t0^−2.02; within 7%, never past | **Borrow big, briefly** |
| T5 throat field | Static negative density can't be a repaid low | ρ = Newton's field energy, NEC broken, static | **Not supplied** |
| T6 holding time | Name the depth for a Page time | M/97 (Sun), M/112 (Sgr A*) | **Held, not erased** |
| T7 echoes | Inner wall or not | Barrier → 0 past throat; ringdown −4.4% | **No echoes; warning stands** |
| T8 outflow | Thermal needs κ constant | κ ≈ 1.06/t; flux −1/48πt²; S ∝ (1/12) ln t | **Not thermal, tiny** |
| T9 Page curve | Must rise and fall | Empty: rises only. With a deep wall: falls, with a negative pulse | **Needs a wall; payback is a low** |
| T10 debt threshold | Either debt diverging fails "no threshold" | Debt capped; support ≤ 0.54 c⁴/GM | **No insolvency** |

Rerun: `python3 tools/run_checks.py` on this folder, or `python3 checks.py` here (a few minutes), then `python3 figure.py`. Saved: `checks_output.txt`, `results.json`, and the small `.npz` files the figure reads.

## Assumptions

- ħ is unproven (AXIOMS section 4). The quantum chain is the sync springs of T1 with ħ = 1; that quantising them is right is an assumption, not derived.
- The chain is one space dimension (256 cells, periodic, a tiny mass 0.01 to remove the zero mode). T4's 3+1 bound is cited, not checked.
- Alice's reading is an ideal Gaussian measurement; Bob's kick is linear in the record with the best gain.
- T5 to T10 use the flagged exponential clock (C74), a patch, not a core result. T8 and T9 use the 1+1 formulas for flux and entropy of an outflow, an approximation for a star; T9's partner return (absorbed and re-sent within the star) and the shape of the fall are toy choices, labelled so.
- T10(b) asks only what force holds matter still; it doesn't build a star (no interior equations exist in the model).
- Everything is checked numerically or symbolically; no Lean this round (the Lean toolchain download is refused in this workspace).

## Known vs new

- **Known:** classical energy conditions; Hotta's quantum energy teleportation (2008 to 2011; Nambu and Hotta 2010, harmonic chain); quantum inequalities and quantum interest (Ford 1978; Ford and Roman 1995, 1999; Flanagan 1997); the exponential metric and its source (Papapetrou 1954, Yilmaz 1958, Boonserm, Simpson and Visser 2018); Hawking-like radiation without a trapped region (Barceló, Liberati, Sonego and Visser 2006); entropy and energy flux in 1+1 (Holzhey, Larsen and Wilczek 1994; Bianchi and Smerlak 2014); the Page time and curve (Page 1993).
- **Reframing:** the deficit as E_max(1 − 2^(−2I)) with I the bits about the place (unsure whether printed); the write cost, not erasure, as what refills the low.
- **New here (as far as we know):** the exponential clock's holding time against the Page time (M/97, M/112); its outflow being non-thermal with κ ≈ 1/t and a faint negative flux; the empty throat never purifying the outflow; no point of no return in the support force.

## Leads and what would change this

- If the exponential clock survives the ringdown (4.4.29.26's warning), its information story is "held, then returned only if matter stops at depth". A matter core would then predict echoes with T6's spacing, and their absence in LIGO data would place the core deep or rule it out.
- Deriving where infalling matter stops needs the model's own interior equations; that would turn T6 and T9 from toys into predictions.
- Nothing here is proposed for the axioms or the core results.
