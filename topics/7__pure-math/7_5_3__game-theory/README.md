# Game theory through the circle operation (Nov 25, 2026)

**Tree [7.5.3-S](../../../docs/TREE.md)** · solid · 7 Pure-math branches › 7.5 Discrete maths and information

> **Names:** some words or symbols on this page (mult-add, wall) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## Files
- index.html: the page (self-contained, four live SVG figures: multiplicative weights, Kelly growth,
  Elo curve with rulers, the 3-player cube with Shapley bars).
- checks.py -> checks_output.txt: 31 checks (numpy/scipy simulations, exact Fractions), all pass.
- [Lean_7_5_3__GameTheory.lean](../../../lean-library/FusedAlgebra/Topics/Lean_7_5_3__GameTheory.lean): compiles clean (see lean/README.md).

## Findings
1. Multiplicative weights (Littlestone-Warmuth 1994, Hedge 1997): each expert's weight is
   1 + ε·(g1 ∘_ε g2 ∘_ε …), the total is n·∏(1 + ε r_t), so the learner's lifted fortune is at least the
   leader's over n. Logs give the lifted regret bound; the corner (εg)² is the only cost of returning
   to plain gains, giving regret ≤ log n/ε + εT. Known; the dial reading is ours.
2. Kelly (1956): bets at fraction f compose by the dial with k = f; ruin is the dial's wall r = −1/f.
   At f* = p − q/b the lift is p/π on a win and q/(1 − π) on a loss (π the bookmaker's chance), growth =
   KL(p‖π). Known.
3. Elo/Bradley-Terry: odds − 1 combines by the circle operation ∘₁ (called mult-add before 1.0); the edge 2P − 1 composes like relativistic velocity
   (landscape point (0, −1)); rating gap = rapidity, odds = Doppler lift (1 + s)/(1 − s). The identity is
   the classical tanh law; the dictionary is ours as stated.
4. The dial game v(S) = (∏(1 + k x_i) − 1)/k (Sugeno's λ-measure, 1974): Harsanyi dividends are the cube's
   corners k^(|S|−1)∏x_S; Shapley = x_i Σ_m k^m e_m(others)/(m+1) = x_i ∫∏(1 + k t x_j)dt (exact for
   n ≤ 6); Owen's multilinear extension is the aggregate of t·x on dial k; Banzhaf = x_i ∏(1 + k x_j/2). Bonus
   ratio depends on partners: with synergy small players get the largest ratio, with overlap large
   players keep the most. k = −1 is the actuarial UDD split. Closed form not found written; follows from
   known pieces (Harsanyi 1963, Owen 1972/1975).
5. Dropped: best-of-n series is a binomial tail, not a fold.

## Verdict
Not a mathematical lead: every proof was already a log-of-a-product proof. A small practical lead as a
game-design tool: the dial game is a one-knob synergy model with a closed-form fair credit rule and a
cube picture of where every point comes from.

## Secrets: bluffing and secret values (Dec 17, 2026)

What does the operation say about secret information in games, and about secret values? Two pictures; both are known mathematics, and only the ∘ₖ reading is ours.

**Bluffing runs on two dials.** Bets are fractions of the pot. Two called bets f then g grow the pot by
(1 + 2f)(1 + 2g) = 1 + 2(f ∘₂ g), and the bettor's total outlay is f ∘₂ g (dial 2). The caller defends 1/(1 + f) of
the time per street, so reaches showdown 1/(1 + f ∘₁ g) of the time (dial 1). The gap between the dials is exactly
the corner term f·g. The bluff share that leaves the caller indifferent, f/(1 + 2f), is minus the dial-2 inverse of f;
it tends to 1/2, minus dial 2's wall, so a betting range is never more than half bluffs.

![bluffing on two dials](bluffing_two_dials.png)

**Secret values are one dial.** If the chance a private value is above v is (1 + k·v)^(−α), then k < 0 (α = −1) is the
uniform law, k = 0 the exponential and k > 0 the Pareto; the information rent is a straight line, so the best reserve
price is r = 1/(k(α − 1)) (Myerson 1981). Measured with the dial, a rising-price auction forgets the price it has
passed: P(V > t ∘ₖ u | V > t) = P(V > u), so a bidder still in looks like a fresh one. At k = 0 this is the
exponential's memorylessness; log(1 + k·V) is exponential, so the whole family is that in the slope view.

![secret values on one dial](secret_values_dial.png)

Checks: `bluffing_two_dials.py` → `bluffing_two_dials_output.txt`, `secret_values_dial.py` →
`secret_values_dial_output.txt` (exact fractions; each script also draws its figure). Not a lead: both are the slope
view of known results. Misses kept in the research notes: cheap talk (plain addition), hide-and-seek (the one-time
pad, see [7.5.5](../7_5_5__information-theory-full/README.md)), truth-telling auctions, revenue equivalence and the
winner's curse (no dial in any of them).

**Assumptions.** Bets are called fractions of the current pot, one bettor and one caller, standard indifference
conditions; independent private values from the family above. Checked with exact fractions on a few bet sizes and
five value laws; not proved in Lean.

**Known vs new.** Known: von Neumann and Morgenstern (1944) on bluffing; Chen and Ankenman, *The Mathematics of Poker*
(2006), minimum defence and geometric bet sizing; Vickrey (1961) and Myerson (1981) on auctions and reserve prices;
the generalized Pareto law and its threshold stability (Pickands 1975; Balkema and de Haan 1974); its use as a shape
knob in auction theory (Cole and Roughgarden 2014). New here only as a picture: two dials in one hand with the corner
as their gap, and the auction restarting on ∘ₖ.
