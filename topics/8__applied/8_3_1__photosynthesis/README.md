# Photosynthesis in Fused Mult-Add Algebra

**Tree [8.3.1-S](../../../docs/TREE.md)** · solid · 8 Applied fields › 8.3 Plants and soil

Nov 25, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from the author's earlier web page, so it can be read without access to that page. Written Nov 25, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁. The page's interactive pictures (3) aren't copied; a line in brackets marks where each one was.

## The short version

The best fit is the oxygen clock inside photosystem II: it is n-fold mult-add, wound around a square, a quarter turn per flash of light. Every step of it is known chemistry and known math, but it uses three of your pieces at once (the Pascal cube, i as a quarter turn, and repeated mult-add) with a geometric picture we can be sure of.

- **The lead:** water is split by a four-step clock. Each flash moves it one step with probability 0.89, or not at all (a "miss"). After n flashes the number of steps taken is a Pascal row, and winding that row around a square gives exactly (1 + x)^n with x = 0.888(i − 1) − 0.056. That is the n-fold mult-add of x, and it reproduces the measured oxygen pattern: big bursts every fourth flash starting on flash 3, fading out.
- **The cleanest everyday result:** a leaf's losses compound, they don't add. Hall and Rao's five loss fractions add up to 207%, which is impossible, yet the leaf keeps 5.6%. The mult-add form fixes the arithmetic, and it shows that "how much each step costs" depends on the order you list the steps in, unless you count losses in logs.
- **Where mult-add adds nothing:** balancing the equation is linear algebra, and the Calvin cycle's loop has no winding number like the SSH chain had.

Nothing here is new science. The possible new part is the same one as before: one simple geometric picture that covers the clock, the loss chain and the quantum hopping.

## 1. The overall reaction

The balanced equation is plain linear algebra, and mult-add gains nothing there. The energy budget says red light is stored at about 34% at best, 29% as measured.

```latex
6\,\mathrm{CO_2} + 6\,\mathrm{H_2O} + \text{light} \rightarrow \mathrm{C_6H_{12}O_6} + 6\,\mathrm{O_2}
```

**Balancing.** Count carbon, hydrogen and oxygen in each molecule and you get a 3 by 4 matrix. The coefficients 6, 6, 1, 6 are the one direction it sends to zero. Atoms are conserved by addition, so this is the linear world, not the mult-add one.

There is one honest catch the algebra can't see. Tracer work with heavy oxygen (Ruben and Kamen, 1941) showed all the O2 comes from water. The true bookkeeping is 6CO2 + 12H2O → C6H12O6 + 6O2 + 6H2O. Both versions balance; the matrix can't tell them apart, and only the mechanism can.

**Energy.** The reaction stores ΔG ≈ +2870 kJ per mole of glucose, which is 478 kJ per O2. A red photon at 680 nm carries 1.82 eV, or 176 kJ per mole.

| Photons per O2 | Light energy in (kJ) | Stored fraction |
| --- | --- | --- |
| 8 (theoretical floor) | 1407 | 34% |
| 9.4 (measured, 37 plant species) | 1654 | 29% |
| 10 | 1759 | 27% |

The measured 9.4 comes from Björkman and Demmig's mean yield of 0.106 O2 per absorbed photon ([source](https://www.doi.org/10.1007/BF00402983)).

**Where the 8 comes from.** Each electron needs two photons, one at each photosystem in series (the Z-scheme). Making one O2 takes four electrons, pulled one at a time by the four-step clock in section 4. So 8 = 2 × 4: the photosystem square times the water clock.

**The mult-add view of the gap.** Write the measured count as the floor times (1 + o), where o is the odds of losing a photon. Then 9.4 = 8 × (1 + 0.18). The odds of an excitation in photosystem II failing to reach chemistry, from the same paper's Fv/Fm of 0.832, are 0.168 / 0.832 = 0.20. So most of the gap is photosystem II's own trapping loss. Odds combine by mult-add exactly (section 3), which is why this bookkeeping works.

**Free energy.** Equilibrium constants multiply while free energies add, the log map you already have. Here K ≈ 10^−503, and each red photon could at most raise ln K by 71. That is the crawl map's chemistry family again, so I rate it known with no new gain.

## 2. The energy chain: losses compound

A leaf's losses multiply, so they combine by mult-add: 1 − ε\_total = ∏(1 − ε\_i). With Hall and Rao's five steps that leaves 5.6% of sunlight, while simply adding the five loss fractions gives 207%.

&#91;embedded content: Loss fractions from Hall and Rao (1999) as given on Wikipedia's Photosynthetic efficiency page; respiration taken as 37.5%, the middle of their 35 to 40%. Ceiling from Zhu, Long and Ort (2008).\]

**The cross terms are most of the story.** Expanding the mult-add of the five losses is inclusion–exclusion: singles minus pairs plus triples and so on. Here the singles sum to 2.065, the pairs take away 1.646, the triples add back 0.635, the fours take away 0.119 and the five-way term adds 0.009. Only the full sum lands on 0.944, the true total loss. An additive budget is off by more than a factor of two, and it stays wrong until the third-order terms are in.

**The cube picture.** Treat each step as a yes-or-no "would this step have stopped the photon?" A photon's fate is then a corner of a 5-cube, and its layers weigh 5.6%, 24.6%, 36.7%, 24.6%, 7.6% and 0.9% for zero to five stopping steps. Only the bottom corner, where no step stops it, becomes sugar. This is your Pascal cube with weighted corners, the same shape as the soliton result.

**Who gets the blame depends on the order.** Textbook bar charts charge each step for what it removes from whatever reached it. That answer changes with the order you list the steps:

| Step | Share charged, listed first to last | Share charged, listed last to first | Share by log-loss (order-free) |
| --- | --- | --- | --- |
| Outside 400–700 nm | 47.0% | 5.0% | 20.8% |
| Not absorbed | 15.9% | 4.6% | 11.7% |
| Blue cooled to red | 8.9% | 4.8% | 9.0% |
| Sugar making | 19.2% | 42.5% | 37.4% |
| Respiration | 3.4% | 37.5% | 15.4% |

Respiration costs either 3.4% or 37.5% of sunlight, depending only on where you put it in the list. Counting losses in logs fixes this, because log(1 + x) turns mult-add into addition: each step's log-loss, −ln(1 − ε), adds up with no order. A fair average over every order (the Shapley value from economics) gives nearly the same split: 21.2%, 12.6%, 9.9%, 34.4%, 16.3%.

**Against the known limits.** Zhu, Long and Ort put the ceiling at 4.6% of full sunlight for C3 crops and 6.0% for C4 ([source](https://pmc.ncbi.nlm.nih.gov/articles/PMC3014228)). Best field values are 3.5% (C3) and 4.3% (C4), 2.4% and 3.4% over a season, and typical crops sit at 1–2%. The "about 11%" figure often quoted counts only visible light, before respiration and photorespiration.

## 3. The quantum side: hopping and the helix

Excitation hopping is the place where mult-add is exact, not an approximation: the loss odds of each hop combine by mult-add. The helix fits the first few tens of femtoseconds, then the plant switches to plain hopping.

**Loss odds mult-add exactly.** At each hop the excitation either moves on (rate k\_f) or is lost as heat or light (rate k\_loss). The hop's yield is φ = k\_f / (k\_f + k\_loss). Call o = k\_loss / k\_f the loss odds, so 1/φ = 1 + o. For hops in a row the yields multiply, which gives:

```latex
\frac{1}{\varphi_{\text{total}}} = \prod_i (1 + o_i) \quad\Longrightarrow\quad o_{\text{total}} = o_1 \oplus o_2 \oplus \cdots \oplus o_n
```

For Förster transfer (FRET) between two pigments the odds are (r / R₀)^6, with r the distance and R₀ the pigment pair's 50% distance. So a chain of hops has total odds equal to the mult-add of the (r\_i / R₀)^6 terms.

**Where the cross terms matter, and where they don't.** In the antenna a hop takes well under a picosecond, while a stranded excitation lasts nanoseconds. So each hop's loss odds are tiny, around one in a thousand or less (an order of magnitude, not a measured value). With odds that small, the cross terms vanish and adding works fine. Photosystem II ends up with total odds of about 0.20 (Fv/Fm = 0.832). At the leaf scale (section 2) the losses are big, and the cross terms are most of the answer. The same formula covers both; only the size of the numbers decides whether you can get away with adding.

**The helix, honestly.** Two pigments coupled with strength J swap the excitation back and forth as a rotation: the state turns like e^(−iJt), which is your i turning a circle. The surrounding protein jostles the phase, so the rotation shrinks into an inward spiral, a damped helix in time. Engel and colleagues reported long-lived coherence in 2007 ([source](https://www.doi.org/10.1038/NATURE05678)). Duan and colleagues re-examined it in 2017 and found the electronic coherence dies in about 60 fs at room temperature ([source](https://pmc.ncbi.nlm.nih.gov/articles/PMC5559008)). After that the transfer is incoherent hopping, where the loss-odds rule above takes over.

So the helix picture fits the math of the first moments, but it isn't what carries the energy most of the way. The same damped quarter-turn shape returns, on a scale of seconds instead of femtoseconds, in the water clock below.

## 4. Geometric pictures

The water-splitting clock is the strongest picture: a Pascal row wound around a square. The Z-scheme gives a smaller picture, and the Calvin cycle's loop gives none.

### The water clock: n-fold mult-add on a circle

Photosystem II pulls four electrons out of water one flash at a time, stepping through states S0, S1, S2, S3 and releasing O2 on the way back to S0 (Kok, 1970). Each flash advances the clock one step with probability 0.888, two steps with 0.028, or not at all with 0.084 (a miss). Dark-adapted leaves start mostly in S1, so the first burst comes on flash 3.

&#91;embedded content: Model output with the classic Kok parameters that Shinkarev (2005) fitted to Forbush et al.'s 1971 spinach data: miss 0.084, double hit 0.028, start 25% S0 and 73% S1.\]

**Why this is your cube.** Ignore double hits for a moment. After n flashes, the number of steps taken follows a Pascal row: k steps with weight C(n, k) · 0.888^k · 0.084^(n−k). Those are exactly the layers of your n-cube, with corners weighted by hit or miss. The clock's position is k mod 4, so the layers get wound around a square, layer k landing at the quarter-turn i^k. Adding up the wound row is the binomial theorem:

```latex
\sum_{k=0}^{n} \binom{n}{k}\,\gamma^{k}\alpha^{\,n-k}\, i^{k} = (\alpha + \gamma i)^{n} = (1 + x)^{n}, \qquad x = \gamma\,(i - 1)
```

Here γ is the hit chance and α the miss chance. With double hits included, x = γ(i − 1) − 2β = −0.944 + 0.888i. So n flashes are the n-fold mult-add of x, the same construction you use for e^z as the n-fold mult-add of z/n.

&#91;embedded content: Same parameters. The rotation's direction is a sign convention; the size of the turn and shrink are not.\]

**The four directions are the four powers of i.** The clock's motion splits into four patterns, one per quarter-turn direction. Direction 1 is the steady state. Directions i and −i are the period-4 bursts, shrinking 11% a flash. Direction −1 is a period-2 flicker (λ = −0.776) that dies faster. The turn is 86.4° rather than 90°, so the bursts slowly drift later: in this run flash 12 edges out flash 11.

**What this buys you.** Two measured numbers, the miss and double-hit chances, fix one point x in the complex plane. Its distance from −1 sets the damping and its angle sets the period. That is a geometric underpinning we can be sure of, because it is just counting corners of the cube.

### The Z-scheme: two photosystems as a square

Each electron must be lifted twice, once at photosystem II and once at photosystem I, in series. Its fate is a corner of a 2-cube (hit or miss at each), and only the "both" corner delivers it to NADPH, so the failure odds are mult-added across the two. Combined with the four-step water clock this gives the 8 = 2 × 4 photons per O2 from section 1. This is tidy, but it's bookkeeping rather than a new picture.

### The Calvin cycle: a loop with no winding number

Three turns fix three CO2: 3 RuBP (15 carbons) + 3 CO2 make 6 G3P (18 carbons); one G3P leaves and five rebuild 3 RuBP. Two G3P make one glucose, so six turns per glucose. This loop is a cycle in the reaction network, which is linear algebra again. The SSH chain's winding number came from a smooth map of a circle onto a circle, robust to bending; nothing like that exists here, so I found no topological invariant. The glucose ring (five carbons and an oxygen) also showed no mult-add content.

## 5. Known or new, and honest ratings

Every result here is known science or known math; what is new here is the single lens across them. The water clock is the one worth more time.

| Angle | Status | Rating |
| --- | --- | --- |
| Water clock as (1 + x)^n wound on a circle | Known: the Kok model (1970), solved through its eigenvalues by Shinkarev (2005). The Pascal-row winding is the standard roots-of-unity trick. The mult-add phrasing is new as a lens. | Strong fit: cube, i and repeated mult-add in one place, checked against fitted real data |
| Leaf losses as mult-add, order-dependent blame | Known math: decibel-style log budgets, and Shapley or log-mean splits from energy economics. Rarely shown in photosynthesis waterfall charts. | Solid and useful; good teaching example |
| Hop loss odds combine by mult-add | Known: it follows from competing rates and the Förster formula. Exact, not approximate. | Clean, small |
| Helix for coherent transfer | Known: standard two-level quantum dynamics. Long-lived coherence disputed; about 60 fs at room temperature. | Fits the math, not the main energy path |
| 8 = 2 × 4 photons; 9.4 ≈ 8 × (1 + 0.18) | Known textbook count; the odds reading is simple arithmetic. | Tidy bookkeeping |
| Balanced equation, free energy | Linear algebra; the log map already in your crawl map. | No gain |
| Calvin cycle winding, glucose ring | Nothing found. | No fit |

**Next step if you want one.** The water clock has published flash data with competing models (backward steps, inactivation). Writing each model as a different point x and seeing whether the mult-add picture makes them easier to compare would be a fair test of the lens. It would not be new chemistry.

### Sources

- [Shinkarev 2005, Biophysical Journal: the Kok model's exact solution and fitted parameters](https://pmc.ncbi.nlm.nih.gov/articles/PMC1305018)
- [Björkman and Demmig 1987, Planta: 0.106 O2 per photon and Fv/Fm 0.832](https://www.doi.org/10.1007/BF00402983)
- [Wikipedia, Photosynthetic efficiency: Hall and Rao's loss chain](https://en.wikipedia.org/wiki/Photosynthetic_efficiency)
- [Ort, Zhu and Melis 2010, Plant Physiology: the 4.6% and 6.0% ceilings and field values](https://pmc.ncbi.nlm.nih.gov/articles/PMC3014228)
- [Engel et al. 2007, Nature: long-lived coherence claim](https://www.doi.org/10.1038/NATURE05678)
- [Duan et al. 2017, PNAS: coherence decays in about 60 fs](https://pmc.ncbi.nlm.nih.gov/articles/PMC5559008)

Standard textbook values used without a page opened: ΔG of +2870 kJ per mole of glucose, the Z-scheme and Calvin cycle stoichiometry, and the 1941 oxygen tracer result.
