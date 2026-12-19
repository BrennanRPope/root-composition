# Nitrogen fixation and the Three Sisters through mult-add

**Tree [8.3.3-S](../../../docs/TREE.md)** · solid · 8 Applied fields › 8.3 Plants and soil

Nov 25, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from the author's earlier web page, so it can be read without access to that page. Written Nov 25, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁. The page's interactive pictures (3) aren't copied; a line in brackets marks where each one was.

## The short answer

Bean root bacteria don't use less energy than the fertilizer factory. They use the energy in much smaller packets. Per kilogram of nitrogen, a legume spends roughly 100 to 250 MJ of sugar, against about 34 to 45 MJ of natural gas for a modern Haber–Bosch plant. What biology avoids is heat: it works at soil temperature because it never asks one molecule to clear one huge barrier.

The mult-add lens says exactly how much that splitting saves. Write each step's difficulty as a factor 1 + x. One big concerted leap costs the product (1 + x₁)(1 + x₂)…, which is 1 plus the mult-add of all the x's. Doing the steps one after another costs only the sum n + x₁ + x₂ + …. **The savings are the cross terms of the mult-add**: the pairs, triples and higher products, less a small constant. On the mult-add cube, the step-by-step route pays for the edges, and the one-shot route pays for the whole volume.

For breaking N≡N at 25 °C, that gap is about 10¹⁴⁴: a one-shot break would take longer than the age of the universe many times over, while nitrogenase finishes one N₂ in about two seconds.

The Three Sisters part is honest but thinner. Field data show the three crops together beat monocultures, with land equivalent ratios around 1.3 to 1.9. The cross term ab is a fair way to frame synergy, and it is the same algebra as Bliss independence in pharmacology. But no study I found grew the full factorial (each pair and all three) needed to measure the cross term itself.

Nothing here rises to the soliton lead. The cube picture of stepwise savings is the best new framing, but the physics under it is well known.

## Two reactions, two energy budgets

The factory and the bacteria make the same product, ammonia, from the same air. They pay in very different currencies.

**Factory (Haber–Bosch).** N₂ + 3H₂ → 2NH₃ over a promoted iron catalyst at about 400–500 °C and 150–300 bar. The reaction itself is mildly downhill (exothermic), so the energy bill is not for the reaction. It goes to making hydrogen from natural gas and to the heat and pressure that make the reaction fast. Only about 15% converts per pass, so the gas is recycled ([Haber process](https://en.wikipedia.org/wiki/Haber_process)). The best plants use 28–33 GJ per tonne of ammonia and the 2008 world average was 36.6 GJ ([IFA 2009](https://www.fertilizer.org/wp-content/uploads/2023/01/2009_IFA_energy_efficiency.pdf)). Ammonia making uses 1–2% of the world's energy.

**Bacteria (nitrogenase).** N₂ + 8H⁺ + 8e⁻ + 16 ATP → 2NH₃ + H₂ + 16 ADP + 16 Pi, at soil temperature and one atmosphere. The enzyme delivers one electron per cycle of its Fe protein, spending 2 ATP each time, and needs eight cycles per N₂ ([Seefeldt et al. 2018](https://artsci.usu.edu/chem-biochem//files/publications/2018/dec-2018-control-of-electron-transfer-in-nitrogenase.pdf)). One H₂ is lost every time, so at best 6 of 8 electrons go to nitrogen.

Biology is not free. The plant pays in sugar from photosynthesis, measured as grams of carbon burned per gram of nitrogen fixed. Cowpea nodules used 3.11 and lupin nodules 6.58 ([Layzell et al. 1979](https://pmc.ncbi.nlm.nih.gov/articles/PMC543385)). An isotope method gave 2.5 to 4 ([Warembourg & Roumet 1989](https://link.springer.com/doi/10.1007/BF02202585)). A whole-plant soybean model gives 4.13, which costs the crop about 27% of its grain yield against a plant fed soil nitrogen ([Holland et al. 2023](https://lab.igb.illinois.edu/long/sites/lab.igb.illinois.edu.long/files/2023-09/New%20Phytologist%20-%202023%20-%20Holland.pdf)).

&#91;embedded content: IFA 2009; Layzell et al. 1979; Warembourg & Roumet 1989; Holland et al. 2023 · converted here at 38.9 kJ per g of carbon as sugar\]

Converted to the same unit, the legume spends roughly 2 to 7 times the best factory's energy per kilogram of nitrogen. That sugar came from sunlight, and photosynthesis loses most of the light along the way, which is the subject of the sibling photosynthesis page. So the honest reading of "low energy" is low temperature and low energy per step, not low energy in total. The factory's floor and the ATP-only figure are approximate: the first is read off the IFA chart, and the second is my estimate at about 50 kJ per ATP.

## Why soil temperature is enough

Nitrogenase makes two moves. It splits one impossible barrier into eight small held steps, and it pays for each step with ATP. Together they turn a rate of about 10⁻¹⁵³ per second into one N₂ every two seconds.

**Barriers add, rates multiply.** The rate of a step follows the Eyring (Arrhenius) law, so a barrier sits in an exponent:

```latex
k = \frac{k_B T}{h}\, e^{-\Delta G^{\ddagger}/RT}
```

Two barriers in one leap add in the exponent, so their slowdown factors multiply. That is the same log link as mult-add, where log(1 + x) turns a ⊕ b into plain addition. Heat only buys a little: the thermal energy RT is 2.5 kJ/mol at 25 °C and 6.0 kJ/mol at 450 °C.

| Route | Barrier per step | Rate or time at that temperature |
| --- | --- | --- |
| Break N≡N in one shot, 25 °C | 945 kJ/mol | about 10⁻¹⁵³ per second |
| Same one-shot break, 450 °C | 945 kJ/mol | about 10⁻⁵⁵ per second |
| Eight equal pieces, 25 °C | 118 kJ/mol each | about 2.6 years per piece |
| Nitrogenase's measured steps, 25 °C | 61–69 kJ/mol | about 0.25 s per electron, 2 s per N₂ |

The last row comes from measured rate constants for the four steps of each Fe protein cycle: 140, 70, 16 and 6 per second ([Duval et al. 2013](https://pmc.ncbi.nlm.nih.gov/articles/PMC3799366)). The other rows are my Eyring calculations. The bond energy is used as a stand-in for a barrier, so the first two rows show scale, not a real mechanism. The factory doesn't do a one-shot break either: on the iron surface N₂ sticks, splits into atoms, and gains hydrogen one atom at a time. The heat is there to make those surface steps fast, and I did not find a sourced barrier figure for iron to put in the table.

**The mult-add identity.** Write each step's slowdown factor as 1 + xᵢ = e^{ΔG‡ᵢ/RT}. One concerted leap waits for the product of the factors. Steps taken one at a time, each from a held intermediate, wait for the sum.

```latex
\prod_{i=1}^{n}(1+x_i) \;=\; 1 + \sum_i x_i \;+\; \sum_{i<j} x_i x_j \;+\; \sum_{i<j<k} x_i x_j x_k \;+\; \cdots
```

The stepwise cost is n + Σxᵢ. So the time saved by splitting is every pair, triple and higher product of the x's, less a constant n − 1. For eight pieces of 118 kJ/mol, the cross terms are about 10¹⁦⁵ and the stepwise sum is about 10²¹·⁶: splitting alone saves a factor near 10¹⁴⁴. Then ATP shrinks each xᵢ from about 10²⁰·⁷ to about 10¹¹·⁶, which takes 2.6 years per step down to a fraction of a second.

**The eight-step cycle.** In the Lowe–Thorneley scheme the enzyme passes through states E₀ to E₈, each holding one more electron and proton on its iron–molybdenum cofactor. At E₄, the "Janus" state, N₂ binds and two hydrides leave as H₂, which is why one H₂ is always lost ([Lukoyanov et al. 2016](https://pmc.ncbi.nlm.nih.gov/articles/PMC5024552)). Holding those partial states is the whole trick: the identity above only works if each intermediate waits safely for the next electron.

**Leaks compound the other way.** Early states can also fall back by releasing H₂. If each step leaks with chance qᵢ, the chance of getting all the way round is ∏(1 − qᵢ), and the chance of failing is q₁ + q₂ − q₁q₂ for two steps. That is mult-add with the signs flipped, the same compounded-loss pattern the photosynthesis page traces in the Z-scheme.

## The Three Sisters as a system

The three crops together do beat growing each alone, but nobody has yet measured the cross term that would show true synergy.

**What the field data say.** Each sister does a different job: corn is the trellis, beans climb it and fix nitrogen, squash leaves shade the ground, hold moisture and keep weeds down ([Three Sisters](<https://en.wikipedia.org/wiki/Three_Sisters_(agriculture)>)). Jane Mt. Pleasant measured 12.25 million kcal and 349 kg of protein per hectare from the traditional Haudenosaunee mound system, more than any monoculture or mix of monocultures on the same land ([Mt. Pleasant 2016](https://ojs.ethnobiology.org/index.php/ebl/article/view/721)). An Iowa State trial estimated a land equivalent ratio of 1.28 to 1.53, though storm damage forced it to estimate the corn ([Iowa State Three Sisters project](https://link.springer.com/doi/10.1007/s10460-022-10336-z)). Maize with squash in Mexico gave 1.6 to 1.9 ([Rönicke et al. 2025](https://www.revista.ccba.uady.mx/ojs/index.php/TSA/article/view/5523)).

A land equivalent ratio (LER) adds up each crop's intercropped yield as a fraction of its monoculture yield. An LER of 1.4 means monocultures would need 40% more land to grow the same harvest.

**How the nitrogen actually helps.** Beans don't simply hand nitrogen to the corn within one season. The better-supported effect is that corn takes up the soil nitrogen, so the beans lean harder on fixation. In maize–ricebean intercrops the beans got a larger share of their nitrogen from the air than in monoculture ([Rerkasem et al. 1988](https://link.springer.com/doi/10.1007/BF02370107)). Much of the fixed nitrogen likely reaches later crops as bean roots and leaves break down, which is general agronomy I did not check here.

**The cross term.** LER is a sum, so it can't tell an independent boost from a true interaction. Mult-add can. Suppose beans alone raise corn yield by a fraction a, and squash alone by b. If the two helps were independent, corn with both would rise by

```latex
a \oplus b \;=\; a + b + ab \;=\; (1+a)(1+b) - 1
```

The ab term is the boost on a boost: extra nitrogen also feeds the extra growth that the squash's moisture allowed. True synergy is any gain beyond a ⊕ b. This is exactly how pharmacology defines drug synergy under Bliss independence, with the signs flipped: unharmed fractions multiply, so combined effect = Eₐ + E\_b − EₐE\_b ([Bliss independence](https://pmc.ncbi.nlm.nih.gov/articles/PMC6876842)).

To measure it you need the full factorial: each crop alone, each pair, and all three, on the same plot and season. I found no published Three Sisters study with all of those, so the cross term is still unmeasured. The cube picture below shows why that experiment has the shape of the mult-add cube.

## Geometric pictures

Two pictures carry the whole argument: a staircase beside a mountain, and one mult-add cube read two ways.

&#91;embedded content: schematic · numbers from the table above\]

The staircase also closes on itself. E₈ hands off two ammonia and is E₀ again, so on paper the cycle is a closed loop of eight steps, the same shape as any catalytic cycle.

&#91;embedded content: diagram · two readings of one cube\]

Read on the left, each step's slowdown factor is an edge. Step by step costs the blue corners; a single leap costs the whole box, and the grey corners are what splitting saves. Read on the right, each axis is one sister present or absent. Trials so far grew the bottom layer (each crop alone) and the top corner (all three). The cross term lives in the middle layer, the three pairs, which is why it hasn't been measured.

## Honest ratings

Every piece of physics here is known; what mult-add adds is one picture that ties the enzyme, the field and the experiment together.

| Angle | Known or new | Worth it? |
| --- | --- | --- |
| Legumes spend more total energy per kg N than factories; "low energy" means low temperature | Known in the carbon-cost literature; the side-by-side unit conversion is mine | High: it corrects the starting assumption |
| Barriers add, rates multiply (Arrhenius as the log of mult-add) | Textbook, and already in the crawl map | Low as news, useful as glue |
| Savings from splitting = the cross terms of the mult-add expansion | The physics is known: stepwise catalysis, and the energy span model of Kozuch and Shaik (from memory, not opened). I found no one framing it as cube corners | Medium: a clean geometric picture, not a research result |
| Leaks compound as sign-flipped mult-add, same as Z-scheme losses | Known probability of steps in series | Low, but it links to the photosynthesis page |
| Three Sisters synergy as the cross term ab, tested like Bliss independence | Bliss is standard in pharmacology; I found no Three Sisters study that measures it | Medium: a real, testable question with no data yet |
| The full experiment is the mult-add cube | Known as a 2³ factorial design in experiment planning | Low as news, but it explains why the data are missing |

The one thing that could produce something new is the experiment on the right of the cube: plant all seven non-empty corners side by side and measure whether the three together beat the mult-add of the pairs. It is small enough for a garden or a single research plot.

Nothing here matches the soliton lead, where a published equation turned out to be a weighted mult-add cube. Here the cube is a good way to see known results, not a hidden structure inside them.

## Sources

- [IFA 2009, Energy efficiency and CO₂ emissions in ammonia production](https://www.fertilizer.org/wp-content/uploads/2023/01/2009_IFA_energy_efficiency.pdf)
- [Haber process (Wikipedia)](https://en.wikipedia.org/wiki/Haber_process)
- [Seefeldt et al. 2018, Control of electron transfer in nitrogenase](https://artsci.usu.edu/chem-biochem//files/publications/2018/dec-2018-control-of-electron-transfer-in-nitrogenase.pdf)
- [Duval et al. 2013, Electron transfer precedes ATP hydrolysis during nitrogenase catalysis](https://pmc.ncbi.nlm.nih.gov/articles/PMC3799366)
- [Lukoyanov et al. 2016, the E₄ Janus intermediate](https://pmc.ncbi.nlm.nih.gov/articles/PMC5024552)
- [Layzell et al. 1979, photosynthate use in legume nodules](https://pmc.ncbi.nlm.nih.gov/articles/PMC543385)
- [Warembourg & Roumet 1989, cost of symbiotic N₂ fixation](https://link.springer.com/doi/10.1007/BF02202585)
- [Holland et al. 2023, soybean metabolic model and the cost of fixation](https://lab.igb.illinois.edu/long/sites/lab.igb.illinois.edu.long/files/2023-09/New%20Phytologist%20-%202023%20-%20Holland.pdf)
- [Mt. Pleasant 2016, food yields of the Three Sisters](https://ojs.ethnobiology.org/index.php/ebl/article/view/721)
- [Iowa State Three Sisters intercropping study](https://link.springer.com/doi/10.1007/s10460-022-10336-z)
- [Rönicke et al. 2025, native maize and squash intercropping](https://www.revista.ccba.uady.mx/ojs/index.php/TSA/article/view/5523)
- [Rerkasem et al. 1988, N₂ fixation in maize–ricebean intercrops](https://link.springer.com/doi/10.1007/BF02370107)
- [Three Sisters (Wikipedia)](<https://en.wikipedia.org/wiki/Three_Sisters_(agriculture)>)
- [Statistical determination of synergy based on Bliss independence](https://pmc.ncbi.nlm.nih.gov/articles/PMC6876842)
