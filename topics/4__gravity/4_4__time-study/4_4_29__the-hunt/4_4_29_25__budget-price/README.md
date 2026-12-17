# The price of the cell budget

**Tree [4.4.29.25-S](../../../../../docs/TREE.md)** · solid · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../README.md) · also at 4.2 (gravity)

> Brennan, Dec 1, 2026, on a call: use game theory and economics on particle interactions, "the game being the field, and the particles being the players," with "economics tools like supply and demand... to see if there's some things where we can find a price." 22:43, on what the price is of: "Yes, and then are you talking about the s the overall supply?" 22:44: "prices can be different between players, and not be the o universal price because people don't know the universal price yet until it reaches them." 22:45: "it's only checking its neighbor's prices, not all of the prices in the whole universe."

**Result. The cell budget has a price, and it is the clock rate: one more unit of energy at a place is worth exactly that place's clock rate.** That is gravitational redshift, already measured (Pound and Rebka's tower, GPS, Gravity Probe A). The frame budget of 4.4.29.21 (rate × length = 1) is free in empty space and costs exactly the push on the rulers inside matter, which in a real star is ρ + p = Ts + μn: temperature for heat, chemical potential for particles. With Brennan's local prices, each cell checking only its neighbours, prices differ from place to place and agree only once each is read on the far clock (temperature × clock rate is the one price, Tolman 1930); news of a price moves one cell per tick; and what local trading can never settle is a turn held around a loop, the kept turn counts of the hunt. As a game, mutual sync is a potential game whose Nash equilibrium is the frame-sync state: game theory gives a route with no planner and no global price, not a new state. Nearly all of this is known physics read as economics; nothing is tuned and nothing is added to the axioms.

![Price of supply cell by cell; price of energy against clock rate with the measurements; the frame budget's price; neighbour-only heat trading; news of a price; what is left after local trading, and the field as a game](figures/bp1_budget_price.png)

## Bondi's photon cycle (Dec 17, 2026)

> Brennan, Dec 17, 2026: "Let's fix the physics models so they don't use axioms chosen so known physics comes out",
> then "Keep pushing on all open threads". The physics ledger ([PHYSICS-WITHOUT-TUNING.md](../../../../../docs/PHYSICS-WITHOUT-TUNING.md))
> listed this page's link of energy to clocks as unproven: the assumption below that energy couples to clocks the same
> way for every mass.

**Result. A loop fixes the redshift. Send energy up as light, turn it into mass at the top, drop it, and turn it back.
If the loop gained or lost anything it would do so on every lap, forever. It returns every energy unchanged exactly
when the light's factor r and the drop's gain g satisfy r·(1 + g) = 1, and no other factor does. Stacked drops compose
by the operation. Proved in core Lean, for whole numbers and fractions alike.**

![Left: energy E goes up from the bottom cell as light and arrives as r·E, turns into mass, falls and arrives as
r·E·(1 + g); the loop closes only if r·(1 + g) = 1. Right: with drop gain one tenth, energy over ten laps grows for
r = 1, stays at 1 for r = 1/(1 + g) and drains for r = 4/5](figures/bp2_bondi_cycle.png)

**1. The loop.** One lap multiplies energy by r·(1 + g)
([`BondiCycle.cycle_closes_iff`](../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_29_25__BondiCycle.lean)), so n laps multiply it by (r·(1 + g))ⁿ (`laps_eq`). Light that kept its energy
on the way up (r = 1) would make a store that grows by g every lap. Nothing lost and nothing gained round a loop, the
same rule as the kept turns of 4.4.29.18 (`ClockSync.loop_invariant`), allows only r = 1/(1 + g), and that factor is
unique (`closing_factor_unique`).

**2. Stacked drops.** Light that closes the loop over a lower drop g₁ and an upper drop g₂ closes it over the whole
drop g₁ ∘₁ g₂ = g₁ + g₂ + g₁g₂ (`stacked_cycle_closes`). The drops compose by the operation, which is why many small
drops add up to the lift's e^Φ and not to 1 + Φ. Composing shifts this way is already `GeneralRelativity.redshifts_fuse`.

**3. From energy to clocks.** If light's energy is counted in turns per tick, the factor r is the ratio of the two
cells' tick rates: a clock at the top runs fast by 1 + g. That is this page's result, energy priced by clock rate, now
reached without choosing the coupling.

**The miss, kept.** The loop needs one thing it doesn't prove: that energy falls, gaining g per unit like any mass
(energy has weight, Einstein 1907 and 1911). With that and "nothing lost round a loop" the redshift is forced. Without
it, light could ignore the drop and the loop says nothing. So the coupling is now one plain statement, the same for
every kind of energy, instead of a chosen one.

## The journey

**1. What does the theory keep fixed? (panel 1)** An economist starts with the budget. The axioms keep three totals. The total supply (mass-energy): there is no shared clock, so shifting every clock together changes nothing, and that symmetry is what keeps a total (Noether; Gauss's law in the field's own terms). The turns held around loops (4.4.29.14, 4.4.29.18). And, since frames sync (axiom 2 as widened on Dec 1), the frame budget per cell, rate × length = 1 (4.4.29.21). Each budget, written as a constraint on the cheapest field, gets a Lagrange multiplier: its shadow price, the economist's "what would one more unit be worth here."

**2. The price of supply is the clock (panels 1 and 2).** Treat the field as a market: supply sits at cells, flows along links, and the field settles at the cheapest flow. The shadow prices of "supply in = supply out at every cell" obey the clock-sync equation exactly, so each cell's price is its clock offset, and goods flow from high price to low. Add one unit at a cell and re-solve the whole market: the best cost moves by that cell's price (to 3 parts in 10⁹). With gravity's sign, the value of one more unit of energy at a cell is 1 + Φ, its clock rate (the lift makes it e^Φ). That is the redshift: a unit of energy 22.5 m up is worth 1 + 2.46 × 10⁻¹⁵ of one on the ground (Pound and Snider measured 0.999 ± 0.008 of this), and the same price gap makes GPS clocks run 45.7 μs a day fast.

**3. The frame budget's price (panel 3).** Impose rate × length = 1 at every cell. With frame sync's fair cost and nothing pushing on the rulers, its price is zero everywhere: the cheapest state already keeps the budget, so keeping it costs nothing (complementary slackness). Push on the rulers in a few cells and the price appears exactly there and equals the push. A control with an unfair cost gets a nonzero price at the mass with nothing pushing, so the test can tell. In an exact star (general relativity's interior solution, 2GM/Rc² = 0.5), the budget leaks inside at a rate set by ρ + p alone, the enthalpy density, which thermodynamics splits as Ts + μn. So the price of holding the budget inside matter is temperature per unit of entropy plus chemical potential per particle, and for ordinary matter μ is nearly all rest energy: the price per particle is about its mass.

**4. A miss first: same local price (panel 4, red).** Brennan's local prices: forty cells down a well, clocks from 1.0 at the top to 0.5 at the bottom, each trading heat only with its neighbours, a packet arriving redshifted by the ratio of their clocks. The obvious rule, trade until neighbours have the same local temperature, settles, but on the way 3193 trades lowered the total entropy, and the settled state leaves an arbitrage: let a little heat fall one cell and entropy rises. A market with a free lunch is not settled.

**5. The one price is temperature × clock rate (panel 4, green).** Trade until temperature × clock rate is equal instead and no trade lowers entropy, and the state reached is the most-entropy state with that energy (9.99955 against a maximum of 9.99955). Local temperatures run from 0.905 at the top to 1.822 at the bottom: hotter where clocks are slow. So prices really are different between players, and they agree only when read on one clock. The local price of energy, 1/T, is proportional to the clock rate, step 2's result again from the other side. No cell ever sees a global price.

**6. News of a price (panel 5).** A supply appears; every cell looks only at its six neighbours each tick. Nothing moves beyond the news front (exactly zero), and the front is a diamond, one link per tick. With averaging only, prices settle the way heat spreads, slowly, near cells first (at t = 240, 81% at three cells out, 48% at eight). With prices that keep moving (momentum, a wave), they reach Newton's 1/r right behind the front (1.005 ± 0.009). That is how a field with a speed limit behaves, and why frame sync needs momentum, as 4.4.29.23 found from the pulsars.

**7. What local trading can't settle (panel 6).** Give every link an exchange rate and let cells reprice only by neighbour arbitrage. Rates that came from prices trade down to nothing. The product of rates around a loop never changes (to 4 × 10⁻¹⁶): no repricing can remove a free-lunch cycle. A turn held around one loop stays one full turn, and the mispricing it leaves spreads around it like a whirl. These are the kept turn counts of 4.4.29.14 and the loop invariant of 4.4.29.18, read as permanent arbitrage.

**8. The field as a game (panel 6, inset).** Each cell picks its own clock offset to cut its own cost, seeing only its four neighbours. With mutual sync, which is what axiom 3 says, every selfish move lowers one shared potential (0 rises in 3000 rounds), and best responses stop at the cheapest field (to 4 × 10⁻¹⁵). So the Nash equilibrium is the frame-sync state. A second miss on the way: adding up the players' own bills and minimising that gives a different state, with Nash 96% above it. That is not waste: each cell pays for whole links, so the bills count every shared link twice (the old factor ½ in a pair's energy). Nature minimises the shared potential, not the sum of bills. Only one-sided sync (a cell weighs one neighbour more and isn't paid back) gives a different equilibrium, drifting further as the one-sidedness grows, and the axioms don't have it.

## What the checks found (one-time run, saved)

| Test | Rule-it-out (written first) | Found | Verdict |
|---|---|---|---|
| T1: supply budget as a market | Price must equal the clock offset and match one more unit re-solved; energy's price must equal the clock rate | Gap 3 × 10⁻⁹; price = clock rate to 10⁻⁹; matches the measured redshift | **Price = clock** |
| T2a: frame budget, lattice | Price must be 0 with no push and equal the push where there is one; an unfair control must differ | 7 × 10⁻¹⁶; push to 2 × 10⁻¹⁵; control 0.5 | **Free in empty space** |
| T2b: frame budget, exact star | Leak must follow ρ + p and vanish outside | Worst gap 3 × 10⁻⁸; ρ + p = Ts (light), μn (cold gas) | **Price = enthalpy** |
| T3: neighbour-only heat trade | One rule must settle with no entropy-lowering trade and reach maximum entropy | Same local T: 3193 bad trades, arbitrage left. Same T × rate: 0, maximum reached | **Tolman** |
| T4: news of a price | Nothing beyond the front may move; behind it, Newton | 0 beyond; 1.005 ± 0.009 with momentum | **Light cone** |
| T5: what can't settle | Loop products must survive any repricing; a held turn must stay | 4 × 10⁻¹⁶; 1.000000 turn held | **Held loops** |
| T6: field as a game | Selfish moves must never raise the potential and stop at the cheapest field | 0 rises; gap 4 × 10⁻¹⁵; one-sided sync drifts (0.19 at a = 0.8) | **Nash = field** |

Full printout: [checks_output.txt](checks_output.txt).

## What it means for the hunt

- **Core result (Brennan, Dec 1, 23:33: "Add it to core results"):** the price of energy at a place is its clock rate (claim C70, docs/AXIOMS.md). Its exact pieces are in Lean; the full statement is checked numerically and uses the unproven coupling of energy to clocks.
- "Price" gives one name to three things the hunt already had: the clock offset (price of supply), the redshift (price of energy), and the push inside matter (price of the frame budget). Brennan's economics view is a faithful reading of the field, not an extra piece.
- Local prices answer his "they don't know the universal price yet": nobody ever knows it. Neighbour-only updates are enough, the news moves at one cell per tick, and the only settled agreement is on the far clock.
- What never settles is exactly what the hunt calls matter-like: held turns. A particle, read this way, is an arbitrage the net can't trade away.
- Game theory adds a decentralized route to the same field and a reminder that a link's energy is shared, not owned. It adds no new state. If a future step ever needs one-sided sync, this is where it would show.

## Assumptions

- Bondi's cycle (Dec 17): energy of any kind falls like mass, gaining g per unit (energy has weight, assumed); light's energy is its turns per tick of the local clock; a still field, so a lap is the same every time.
- Weak (linear) fields on the lattices (T1, T2a, T4, T5, T6); the cost is the quadratic sync cost of 4.4.29.18 and 4.4.29.21. Energy couples to clocks the same way for every mass, the unproven piece of docs/AXIOMS.md section 4.
- T2b uses general relativity's exact constant-density interior (Schwarzschild 1916) to see what happens in a strong field. That is unproven, as an outside check, not derived from the axioms.
- T3's heat model gives each cell a fixed heat capacity and lets packets redshift by the ratio of clock rates; the clock rates are put in by hand, not solved for.
- T4's momentum version is a damped wave equation on the lattice; its speed is one cell per unit time by choice.
- T6's players see four neighbours on a square grid; "mutual sync" means a link costs the same to both ends, which is how axiom 3 reads; one-sided sync is a foil, not a proposal.
- All checks are numerical, one-time runs with saved output. The Lean file proves the exact pieces (below), over any commutative ring.

## Lean

`FusedAlgebra/Topics/Lean_4_4_29_25__BudgetPrice.lean` (core Lean, no mathlib): `shadow_price_is_potential` (one more unit of supply raises the best cost by the price difference, exactly), `frame_budget_price` and `frame_budget_free` (with the fair cost the frame budget's price is the push, zero without one), `numeraire` (only relative prices are real), `potential_game` and `best_response_cheapest` (mutual sync is a potential game; a best response is the cheapest place, by exactly 4K·t²), `loop_unchanged_by_prices` and `gradient_loop_one` (repricing never changes a loop's product; rates from prices multiply to one).

`FusedAlgebra/Topics/Lean_4_4_29_25__BondiCycle.lean` (Dec 17): `cycle_closes_iff`, `closing_factor_unique`, `laps_eq` and `stacked_cycle_closes` (Bondi's photon cycle, any commutative ring).

## Known vs new

- **Known:** the lapse (clock rate) is the Lagrange multiplier of general relativity's energy constraint (Arnowitt, Deser and Misner, 1959–62); gravitational redshift (Pound and Rebka 1960, Pound and Snider 1965, Vessot et al. 1980, GPS); Tolman–Ehrenfest (1930): temperature × clock rate is uniform in equilibrium; Jacobson (1995, 2007) on ρ + p as what spacetime's budget responds to; Euler's relation ρ + p = Ts + μn; shadow prices and complementary slackness (Kantorovich, Koopmans; network-flow duality: node potentials are prices); only relative prices are real (Walras's numeraire); potential games (Monderer and Shapley 1996); arbitrage as the curvature of exchange rates (Malaney 1996, Ilinski 1997).
- **Known (Dec 17):** the photon-cycle argument for redshift (Einstein 1911; Bondi 1964). **Ours:** the loop in core Lean, its link to the kept-turn rule, and stacked drops composing by the operation.
- **Reframing:** the theory's three budgets and their prices on one page, in the theory's terms: clock offset = price of supply, clock rate = price of energy, push = price of the frame budget; held turns as permanent arbitrage; the frame-sync state as the field's Nash equilibrium; neighbour-only pricing as the speed limit.
- **New:** nothing beyond the theory's own reading. The checks (the bad-trade count for "same local temperature", the factor-two gap between bills and the shared potential, the one-sided drift) are small worked numbers, not new physics.

## Files

- [checks.py](checks.py) → [checks_output.txt](checks_output.txt), [results.json](results.json), pictures.npz: the one-time run (about 20 seconds; numpy, scipy).
- [figure.py](figure.py) → [figures/bp1_budget_price.png](figures/bp1_budget_price.png).
