# Medium open problems and real-world uses: where the operation fits, ranked, with four tried

**Tree [6.8-O](../../../docs/TREE.md)** · open · 6 Big open problems › 6.8 Medium problems and real-world uses · also at 7.5.1 (combinatorics), 7.2.5 (numerical analysis), 8.4 (economics) · follows [6.7](../6_7__unsolved-problems-lens/) (all the problems through the lens) and [0.5](../../0__trunk/0_5__known-math-gallery/) (known math in the axioms)

> **Names:** the **operation** is a ∘ₖ b = a + b + k·ab; the **lift** is the slope m = 1 + k·a, which turns the operation into
> plain multiplying; the **wall** is where the lift is 0; a **dial line** is the set of moves y = mx + b that share one
> centre. "Coverage" below is the graphics word for how much of a pixel a layer covers (its alpha). See
> [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md).

![Fit map: medium open problems on the left, real-world uses on the right, each placed by how well the operation fits](figures/1-fit-map.png)

*Figure 1. Nine medium open problems and eleven real-world uses, placed by how well the operation fits them. Blue ones are
tried on this page, green ones are already worked somewhere in the repo, grey ones aren't tried yet, and red is a
problem that others settled in 2026 while it sat on the list.*

Dec 1, 2026. Brennan, on a call: "I wonder if we could find a list of these medium problems and then compare and see
which ones might work for where this framework might apply. And then I'm not saying solve everybody's problems. I
actually want everybody else to be able to solve the problems with this framework. But I just want to show it works."
And: "I don't want the level of complexity to only showcase textbook examples for people just learning. But I also
want to have here's how you use it for real world problems as well." Just before, he had asked whether "there's any
medium problems left after this AI wave". Code: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt),
**14 of 14 pass**, the whole file in about 0.3 s. Figures: [`figures.py`](figures.py).

## The result first

**The operation gives a real grip on one medium open problem and on three real-world jobs, and the pattern is the one 6.7
found: it helps exactly where the hard part is secretly a multiplication, and nowhere else.**

- **Union-closed sets (Frankl's conjecture, open).** Taking the union of two sets is the operation at k = −1 on each 0/1
  bit, and the operation keeps bits as bits only at k = −1 (union) and k = −2 (symmetric difference). At k = −2 the same
  question is a theorem with the answer exactly 1/2; at k = −1 it is Frankl's open problem. The best-known method
  stalls at (3 − √5)/2 ≈ 0.382, and that number is the operation's own equation p ∘ p = 1 − p: union with an independent
  copy squares the lift 1 − p, and the barrier is where the squared lift equals p. The lift there is 1/φ, the golden
  ratio's inverse. That explains the barrier; it does not move it. The best bound is 0.38289 (2026), and 1/2 is open.
- **Transparency layers in graphics.** Painting a layer "over" another is a move y = mx + b with m = 1 − alpha and
  b = alpha × colour. Coverage composes by the operation at k = −1, so it never depends on order; colour does, and the
  order error of two layers is exactly the README's commutator b₁b₂(k₁ − k₂) = α₁α₂(s₁ − s₂). Layers of one colour sit
  on one dial line and commute, which is why the industry's order-free shortcut is exact for one colour and only
  approximate for mixed ones.
- **Rounding error in floating point.** Relative errors compose by the operation at k = 1. The textbook worst case γₙ is the
  n-fold law, and the operation's log turns the chain into a sum, which is why real sums grow like √n·u, far under γₙ.
- **Performance attribution in finance.** Monthly excess returns don't add up to the year's, because the operation's corner
  terms are left over. Cariño's standard fix (1999) is the operation's log, divided by the plain difference.

Two misses and one surprise are kept. **Sum–product and the open Erdős problems in number theory get no grip**: the
law is multiplication seen from −1, so it can't mix + with ×. **Köthe's conjecture**, which is a statement in the
law's own words (every polynomial over a nil ring has an inverse under the operation at k = 1), was refuted in September
2026 by a counterexample that an AI model found and Lean checked. Saying a problem in the operation's language gave us no
grip on it, and it fell anyway.

## How the fit is judged

One test from [6.7](../6_7__unsolved-problems-lens/) sorts everything: the operation is plain multiplication seen from −1,
(1 + k·a)(1 + k·b) = 1 + k·(a ∘ₖ b). So it bites where something hard is secretly a product, and it can't bridge
addition and multiplication by itself (Aczél's associativity equation says any smooth associative, commutative,
cancelling rule is addition after a change of variable, [0.5](../../0__trunk/0_5__known-math-gallery/)). Five levels:

| Level | Means |
|---|---|
| **exact, with a grip** | the problem's own operation is the operation, and the operation explains or computes something in it |
| **exact, names it** | the operation is the operation, which names the standard method but adds nothing to it |
| **shape only or partial** | the repo's shapes (cube, down-sets) or the full affine group fit, but one dial doesn't |
| **analogy** | a picture lines up (the wall, the log), with nothing to compute |
| **no grip** | the hard part is a clash between + and ×, which the operation can't touch |

"Medium" here means a named open problem with a literature and steady partial progress, below the Clay problems.
Status is as of Dec 1, 2026, checked against the newest papers found.

## Medium open problems

| # | Problem | Status, Dec 1, 2026 | Fit | Why, in one line |
|---|---|---|---|---|
| 1 | **Union-closed sets** (Frankl 1979): in a family closed under union, some point is in at least half the sets | open; best constant 0.3828852549667978 (Costa and Sadhu 2026) | exact, with a grip | union is ∘₋₁ on bits; the k = −2 case is solved; the method's barrier is the operation's equation ([try A](#try-a-union-closed-sets)) |
| 2 | **Hirota's cube**: does filling the 3-cube force every N-cube (integrable equations)? | open; a 2026 preprint claims a 3-cube family that fails at 4 | exact, with a grip | an N-soliton is a weighted cube with corner weights, the repo's shape ([6.7 lead 1](../6_7__unsolved-problems-lens/README.md#lead-1-integrable-equations-and-the-cube)) |
| 3 | **Köthe's conjecture** (1930), in Krempa's form: over a nil ring, is R[x] Jacobson radical? | **refuted**, Greenfeld, King and Vendramin, Sep 2026, from a counterexample an AI model found, checked in Lean | exact, names it | the Jacobson radical is the elements invertible under the operation at k = 1; that phrasing gave no way in |
| 4 | **Dedekind number D(10)**: how many down-sets does the 10-cube have? | open (D(9) was computed in 2023) | shape only | down-sets of the cube are the repo's partial power sets, but counting them is not a product |
| 5 | **The 1/3–2/3 conjecture** (Kislitsyn 1968, Fredman 1976) on balanced pairs in posets | open; a tiny ε past (5 − √5)/10 by Aires, Chan, Pak and Panova, Oct 2026 | analogy | linear extensions are chains through the down-set lattice; nothing in it multiplies |
| 6 | **Černý's conjecture**: a synchronizing automaton with n states has a reset word of length (n − 1)² | open | analogy | a reset word reaches "the wall" (everything sent to one state); on the line, affine moves only get there through a slope-0 move, at once |
| 7 | **Where each new element is born** (classical sequential growth of causal sets, Rideout and Sorkin 2000) | open, the repo's own [C25](../../../docs/CLAIMS.md) | analogy | the append-only log picture; no law-shaped step yet |
| 8 | **Sum–product** (Erdős–Szemerédi 1983): one of A + A, A·A is nearly n² | open | no grip | the operation is × in disguise, so it can't play + against × |
| 9 | **Open Erdős problems in number theory and additive combinatorics** | 652 open, 565 solved (Bloom's database, Aug 2026); several fell to AI in 2026 | no grip | primes and sumsets are + against ×, the same clash; and they are where AI tools are moving fastest |

Two candidates were dropped before the table. The α-determinantal existence question is mostly settled
(Shirai–Takahashi 2003, Maunoury 2016) and already worked on [5.2.4](../../5__fields/5_2_4__dial-point-processes/).
Fractional iteration of eˣ (tetration) is where the operation's ladder stops ([C31, C32](../../../docs/CLAIMS.md)), so the
law can't be the tool there.

## Real-world uses

| # | Use | Fit | Why, in one line |
|---|---|---|---|
| 1 | **Transparency layers** (alpha compositing; order-independent transparency in games and film) | exact, with a grip | coverage is ∘₋₁; colour order error is the commutator; the blended shortcut is exact on one dial ([try B](#try-b-transparency-layers)) |
| 2 | **Floating-point rounding** (error bounds in scientific code, low-precision AI hardware) | exact, with a grip | relative errors compose at k = 1; γₙ is the n-fold law; √n comes from the operation's log ([try C](#try-c-rounding-error)) |
| 3 | **Performance attribution** (linking monthly effects into a year) | exact, names it | compounding is ∘₁; Cariño's linking is the operation's log; the leftover is the corner terms ([try D](#try-d-performance-attribution)) |
| 4 | **Reliability with correlated failures, multi-criteria scoring** | exact, names it | Sugeno's λ-measure is the operation at k = λ ([7.2.7](../../7__pure-math/7_2_7__measure-probability/), [5.2.4](../../5__fields/5_2_4__dial-point-processes/)) |
| 5 | **Noisy-OR in diagnosis networks** (Pearl 1988) | exact, names it | "any cause fires" is ∘₋₁ over causes; the leak is one more cause |
| 6 | **Pooling forecasts or test results by odds** | exact, names it | independent evidence multiplies odds: the odds dial ([1.4.1](../../1__dials/1_4_1__odds-dial-survey/)) |
| 7 | **Time-step limits in simulations** (explicit heat steps) | exact, names it | stability is the lift inside a disc centred on the wall ([7.2.9](../../7__pure-math/7_2_9__jet-solver/), C34) |
| 8 | **Drug-combination synergy** | partial | Bliss independence is ∘₋₁ on the fraction affected, and a fitted k is a normalised Bliss excess with one associative rule for three drugs; Loewe additivity, the rival standard, is not the operation. Not tried: needs data |
| 9 | **Multi-lens optics** | partial | two lenses are the operation with k = −gap; three need a dial per pair ([0.5 entry 6](../../0__trunk/0_5__known-math-gallery/README.md)) |
| 10 | **Friis noise cascade in radio chains** | partial | each stage is a move y = Gx + G·Tₑ with its own centre: the full affine group fits, one dial doesn't |
| 11 | **Harvested populations** x ↦ r·x − h | partial | each year is a move centred at h/(r − 1); when r or h change from year to year the centres move and the order of good and bad years matters by the commutator |

The textbook cases (compound interest, stacked discounts, at least one of independent chances, Doppler stacking,
temperature scales) are on [0.5](../../0__trunk/0_5__known-math-gallery/) and are left off here, as Brennan asked.

## Try A: union-closed sets

![The bit dial, the barrier as the operation's equation, and the entropy gain turning at the barrier](figures/2-union-closed.png)

*Figure 2. Left: 1 ∘ₖ 1 = 2 + k, so bits stay bits only at k = −2 (XOR) and k = −1 (OR). Middle: union with an
independent copy, p ∘₋₁ p, meets its mirror 1 − p at p* = (3 − √5)/2. Right: the entropy a union gains is positive
below p* and turns negative there, which is where the known method stops; the best bound (green) sits just past it,
Frankl's 1/2 (red) far beyond.*

**The steps.**

1. **Union is the operation.** On a bit, a ∘₋₁ b = a + b − ab is OR. A set is a row of bits, so a family closed under union
   is a family closed under the operation at k = −1, point by point (check A1).
2. **Which dials keep bits as bits?** 1 ∘ₖ 1 = 2 + k must be 0 or 1, so k = −2 or k = −1, and nothing else (A1, A2).
   At k = −2 the operation is XOR, symmetric difference; the product ab itself, the operation's corner, is AND. The repo had the
   OR and XOR settings already, on the [category theory page](../../7__pure-math/7_1_5__category-theory/); what's new
   here is putting Frankl's problem on that dial.
3. **The k = −2 twin is solved.** A family closed under XOR is a subspace over the two-element field, and in a
   subspace every point is in exactly half the members or in none. The brute force over all 67 XOR-closed families on
   4 points agrees (A4). So the dial has a solved setting right next to the open one.
4. **Frankl at k = −1, checked small.** All 4,960 union-closed families on 4 points; the 4,958 with a nonempty member
   all have a point in at least half (A3). That is known (the conjecture is verified far past 4 points); it is here as
   a test that the code is right, not as evidence.
5. **The barrier.** Gilmer's 2022 entropy method, sharpened by Chase and Lovett, Alweiss, Huang and Sellke, and Sawin,
   takes two independent random members A and B. If every point appears with frequency at most p, a point is missing
   from A ∪ B with chance (1 − p)²: the lift 1 − p is squared, and p ∘₋₁ p = 1 − (1 − p)². The union has more
   entropy than one member while H(p ∘ p) > H(p), and binary entropy is mirror-symmetric, H(x) = H(1 − x), so the gain
   dies when p ∘ p reaches the mirror 1 − p. That is (1 − p)² = p: the lift q = 1 − p solves q² + q = 1, so q = 1/φ
   and p* = 1 − 1/φ = (3 − √5)/2 (A5, A6). The geometry: on the k = −1 dial lifts multiply, and the barrier is the
   point where squaring the lift lands on the mirror.
6. **What's past it.** Sawin showed that letting A and B depend on each other beats p*. Yu and Cambie reached about
   0.3823, Liu's coupling pointed to 0.382709, and Costa and Sadhu (2026) proved that and passed it, reaching
   0.3828852549667978, within 5 × 10⁻⁹ of the limit of their method. The operation
   doesn't see dependence between A and B (it is the independent rule), so it explains p* and has nothing to say about
   the climb past it.

**The miss.** The first hope was to slide the dial from k = −2 (solved, exactly 1/2) to k = −1 (open) and carry the
answer across. It doesn't work: for any k between them, 1 ∘ₖ 1 = 2 + k is not a bit, so the families stop being
families of sets. The two settings are isolated points on the dial, not ends of a path. That bounds the operation: it puts
the problem on the map and explains its known barrier, and no more.

## Try B: transparency layers

![Layers as points (b, m) on dial lines, and the order error map](figures/3-compositing.png)

*Figure 3. Left: each layer is a move, drawn as the point (b, m) = (alpha·colour, 1 − alpha). Layers of one colour lie
on one straight line through the do-nothing move (0, 1), the README's dial line, with the wall at m = 0. Right: the
error from painting two half-transparent layers in the wrong order is α₁α₂(s₁ − s₂), zero only on the diagonal where
the colours agree.*

**The steps.**

1. **"Over" is y = mx + b.** Painting a layer of opacity α and colour s over a background x gives (1 − α)x + αs
   (Porter and Duff 1984, premultiplied form). So m = 1 − α and b = αs (B1).
2. **Coverage rides one dial.** Stacking multiplies slopes, (1 − α₁)(1 − α₂), so total coverage is α₁ ∘₋₁ α₂ in either
   order (B1). That is why every renderer can add up coverage without sorting.
3. **Colour doesn't.** A layer's centre, the colour it leaves alone, is s itself, so its dial is k = −1/s. Two layers
   in the two orders differ by α₁α₂(s₁ − s₂), which is exactly the README's commutator b₁b₂(k₁ − k₂) (B2, 2,000
   random pairs). They commute exactly when they share a colour (B3).
4. **The shortcut, explained.** Weighted blended order-independent transparency (McGuire and Bavoil 2013) gets
   coverage exactly and averages colour. On one dial line (all layers one colour) the moves commute, so it is exact
   (error 4 × 10⁻¹⁶ on 6 layers); with mixed colours its mean error is about 0.1 on a 0-to-1 scale (B4). The operation says
   where the shortcut is safe without running it: when the colours of overlapping layers are close.

## Try C: rounding error

![Rounding error against n: worst case, square root rule, and measured float32 sums; and attribution linking over 12 months](figures/4-rounding-and-attribution.png)

*Figure 4. Left: relative error of adding n numbers in single precision. The red line is the worst case γₙ, the
n-fold law; the green line is √n·u; the dots are real float32 sums. Right: try D, a year of monthly excess returns.
The plain sum (orange) drifts off the true compounded excess (black); Cariño's linked sum (blue) is built to meet it
at month 12.*

1. **Every floating-point step multiplies by 1 + δ** with |δ| ≤ u (u = 2⁻²⁴ in single precision), so relative errors
   compose by the operation at k = 1: (1 + δ₁)(1 + δ₂) − 1 = δ₁ ∘₁ δ₂. n steps of the worst size give u ∘₁ u ∘₁ … ∘₁ u =
   (1 + u)ⁿ − 1, never above Higham's γₙ = nu/(1 − nu) (C1).
2. **The operation's log makes it a sum.** log(1 + θₙ) = Σ log(1 + δᵢ) (C2). A sum of small errors that don't all lean one
   way grows like √n, which is the probabilistic rule of Higham and Mary (2019).
3. **Real sums.** Sequential float32 sums of 100 to 100,000 random numbers: the error divided by √n·u stays between
   0.16 and 0.28, while the error divided by γₙ falls from 0.028 to 0.0005 (C3).

This is known numerical analysis; the operation adds a name and one line of reason for the √n.

## Try D: performance attribution

Funds report how much each month beat the benchmark, but monthly excess returns don't add up to the year's, because
returns compound: the year is R₁ ∘₁ R₂ ∘₁ … and the corner terms are left over (up to 0.035 in the test, D1).
Cariño (1999) rescales each month by kₜ = (log(1 + Rₜ) − log(1 + Bₜ))/(Rₜ − Bₜ), which is the operation's log difference
over the plain difference, and divides by the same ratio for the year; then the months add up exactly (D1, 200
random years). Other linkings (Menchero 2004, Frongello 2002) split the corner terms differently. The operation says why no
split is forced: the corner term k·ab belongs to the pair, not to either month, so any split is a choice.

## What this means for someone who wants to use it

A short "see this, do this":

- **You combine chances of "at least one", or layers that each let some fraction through:** you are on the k = −1
  dial. Work with the lift (the fraction let through); it multiplies. Order never matters on one dial.
- **You chain percentage changes, rates or relative errors:** k = 1. Take the operation's log, log(1 + r), and it becomes
  adding; that is where √n rules and linking formulas come from.
- **Order matters in your chain:** your steps are moves with different centres. The order error of two steps is
  b₁b₂(k₁ − k₂): it vanishes when the centres agree and grows with how far apart they are.
- **Your rule mixes + with × in an essential way** (primes, sumsets): the operation won't help; save the effort.

## What's open

- **Union-closed sets.** The operation explains p* and sees nothing past it. Is there a dial-shaped way to put dependence
  between the two copies (the thing that beats p*)? We have no candidate.
- **Drug synergy.** A fitted dial k as a one-number synergy score, with the operation's associativity giving the reference
  for three or more drugs, needs a public dose–response dataset to test against Bliss and Loewe.
- **Hirota's cube** (row 2) is the strongest open problem on the list and is already 6.7's lead 1; it is not worked
  further here.

## Assumptions

- **Status claims** are from the newest papers found on Dec 1, 2026 (listed under Sources); a problem marked open may
  have news we missed. The Köthe refutation is taken from its arXiv paper, which says the authors checked and rewrote
  the AI-found argument; we did not check it.
- **Fit ratings are our judgement**, using the five levels above. They are not theorems.
- **Try A** checks families on at most 4 points by brute force and the barrier numerically on a grid; the barrier's
  derivation is the published one, retold in the operation's words. Nothing here is a proof about Frankl's conjecture.
- **Try B** uses the premultiplied "over" operator on one colour channel with numbers between 0 and 1, and unit
  weights in the blended shortcut.
- **Try C** models each rounding as a multiplication by 1 + δ with |δ| ≤ u (the standard model) and measures sums of
  uniform random numbers; real data can lean one way and grow faster than √n.
- **Try D** uses random monthly returns, not a real fund, and Cariño's formula as published.
- Every check is numerical; nothing on this page is proved in Lean.

## Known vs new

| Claim | Known or new | Source |
|---|---|---|
| Union is the operation at k = −1 on bits; XOR at k = −2 | known | standard; in the repo on [7.1.5](../../7__pure-math/7_1_5__category-theory/) |
| Only k = −1 and k = −2 keep bits as bits | known (one line), stated here for the first time in the repo | elementary |
| XOR-closed families have every point in half or none | known | linear algebra over GF(2) |
| The (3 − √5)/2 barrier and its cause | known | Gilmer 2022; Chase and Lovett, Alweiss–Huang–Sellke, Sawin 2022 |
| The barrier read as the operation's equation p ∘₋₁ p = 1 − p, lift 1/φ | reframing (ours) | not found stated this way |
| "Over" is an affine move; coverage composes order-free | known | Porter and Duff 1984 |
| Order error of two layers equals the README's commutator b₁b₂(k₁ − k₂) | reframing (ours); the algebra is elementary | |
| Blended OIT is exact when all layers share a colour | known in effect (McGuire and Bavoil 2013 note the colour averaging); the dial-line reason is ours | |
| γₙ and the √n rule for rounding | known | Higham 2002; Higham and Mary 2019 |
| Cariño linking is the operation's log | known formula, reading ours | Cariño 1999 |
| Fit ratings for the twenty items | ours | |

## Sources

- S. Costa and A. Sadhu, "Beyond Liu's 0.382709 threshold for the union-closed sets conjecture", arXiv:2610.02295 (2026).
- J. Gilmer, "A constant lower bound for the union-closed sets conjecture" (2022); Z. Chase and S. Lovett; R. Alweiss, B. Huang and M. Sellke; W. Sawin (all 2022).
- B. Greenfeld, D. King and L. Vendramin, "The Köthe conjecture via point modules", arXiv:2609.15080 (Sep 2026).
- E. Aires, S. H. Chan, I. Pak and G. Panova, "Breaking the infinite barrier in the 1/3–2/3 conjecture", arXiv:2609.30888 (Oct 2026).
- K. Kakaes, "Why the legendary Erdős problems are falling to AI", Quanta Magazine, Aug 3, 2026 (database counts).
- T. Porter and T. Duff, "Compositing digital images", SIGGRAPH 1984.
- M. McGuire and L. Bavoil, "Weighted blended order-independent transparency", JCGT 2(2), 2013.
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM 2002; N. J. Higham and T. Mary, "A new approach to probabilistic rounding error analysis", SIAM J. Sci. Comput. 41 (2019).
- D. Cariño, "Combining attribution effects over time", J. Performance Measurement 3(4), 1999; J. Menchero, "Multiperiod arithmetic attribution", FAJ 60(4), 2004.
- J. Pearl, *Probabilistic Reasoning in Intelligent Systems*, 1988 (noisy-OR); C. I. Bliss, "The toxicity of poisons applied jointly", 1939.
- D. P. Rideout and R. D. Sorkin, "A classical sequential growth dynamics for causal sets", Phys. Rev. D 61 (2000).

## Files

| File | What it is |
|---|---|
| [`checks.py`](checks.py) | the 14 checks for tries A to D |
| [`checks_output.txt`](checks_output.txt) | their saved output |
| [`figures.py`](figures.py) | draws the four figures, including the fit lists |
| [`figures/`](figures/) | the four figures |
