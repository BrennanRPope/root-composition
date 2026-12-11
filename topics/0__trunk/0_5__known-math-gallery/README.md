# Known math in the axioms: a gallery, and the repo's end-to-end tests (Nov 30, 2026)

**Tree [0.5-S](../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.5 Known math through the operation (gallery, E2E tests)

> **Names:** some words or symbols on this page (wall, k, d) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

Asked for by Brennan (timeline, Nov 30), starting from Doppler shifts. In his words, cleaned: "Adding examples of known math in the law is instructional at the very least. And we may run into things that don't model well, and that may indicate we need to adjust the framework." Then: "These may be the best ideas for integration tests, or end-to-end tests."

Status: the first round of a gallery meant to grow field by field (Brennan, Nov 30: he likes "adding a comprehensive gallery of E2E tests"). Settled teaching page and test suite. Every entry is known mathematics or physics, credited below; nothing here is a new result. The value is in the misses, which show where the one-dial law stops and which part of the framework picks up from there.

Checks: `checks_end_to_end.py` → `checks_end_to_end_output.txt`, **41/41 pass** (31 math checks, one time check per entry, one for the whole suite), exact fractions, standard library only, about a tenth of a second. Pictures: `figures.py` → `figures/` (needs matplotlib).

## How to read it

The operation is the circle operation, a ∘ₖ b = a + b + k·ab, with its wall at −1/k (the absorbing element: −1/k ∘ₖ b = −1/k). Each entry is one piece of known math put through it.

- **Fits as is:** real textbook inputs go through the operation at one fixed k and come out as the textbook answer.
- **Doesn't fit as is:** the operation, used directly, gives the wrong answer. Each miss names the smallest repair that makes it fit, and what the miss says about the framework.

Why the misses look the way they do: a smooth combining rule that is associative, commutative and cancellative on an interval is ordinary addition after a change of variable (Aczél 1948, the associativity equation). So known math can miss the operation in only a few ways: it fits after a change of variable, or it breaks commutativity, associativity, or the assumption that one k serves every pair. Each miss below is one of those.

## Coverage so far

New entries slot in under their field; the numbers run on across sections.

| Field | Fits as is | Misses (with repairs) |
|---|---|---|
| Physics and astronomy | 1 Doppler and redshift stacking | 5 velocity addition |
| Finance and growth | 2 compound growth, stacked discounts; 11 compounding more often, toward e | |
| Probability | 3 at least one of independent chances | |
| Information and statistical physics | 4 Tsallis entropy | 8 averaging |
| Optics and geometry | | 6 three lenses, 7 turns in 3D |
| Everyday measurement | 9 Celsius to Fahrenheit (one dial) | 9 Celsius to Kelvin to Fahrenheit (two dials) |
| Number sequences | 10 Fibonacci and 2^F, written by the operation | |

## Fits as is

![Doppler and redshift stacking](figures/fig1-doppler-stacking.png)

*Figure 1. Left: a wave stretched by 1.5 and then by 1.2 is stretched by 1.8, so z = 0.5 ∘₁ 0.2 = 0.8, not 0.7. Right: for every second shift, the total is a straight line in the first, and every line passes through the wall at −1.*

**1. Doppler and redshift stacking, k = 1** (physics and astronomy). Wavelengths stretch by 1 + z, and stretches multiply, so two shifts stack as z₁ + z₂ + z₁z₂. The test takes a galaxy cluster at cosmological redshift 0.0231 (about Coma's), one member galaxy moving away at 1000 km/s inside it, and checks that the operation gives the observed redshift (1 + z_cos)(1 + z_pec) − 1. Plain adding is off by z₁z₂, about 23 km/s here, which is the size of error peculiar-velocity surveys have to avoid (Davis and Scrimgeour 2014). Relativistic Doppler factors of speeds along one line multiply the same way, so D − 1 stacks by k = 1 as well. The wall reads cleanly in frequency: y = f_seen/f_sent − 1 also stacks by k = 1, and y = −1 is zero frequency, light from a horizon, which no later shift brings back. Lean: `GeneralRelativity.redshifts_fuse` (every rational z, so blueshifts too; the extra copy `DarkSector.redshift_compose_int` was removed on Dec 11, 2026).

![The other fits](figures/fig2-other-fits.png)

*Figure 2. Compound growth, at least one of two chances, and Tsallis entropy, each with the textbook answer and the operation at its k.*

**2. Compound growth, k = 1** (finance and growth). +10% then +20% is +32%; 5% a year for three years is 15.7625%; 20% off then 10% off is 28% off. The wall is −100%: once everything is lost, no later gain brings it back. Counted in percentage points the dial is k = 1/100 and 10 ∘ 20 = 32: the same step in other units, since k·(a ∘ₖ b) = (k·a) ∘₁ (k·b) (Lean: `CircleOp.circK_scale`, claim C03). Listed in the crawl map as row C13.

**11. Compounding more often closes on e, k = 1** (finance and growth). 5% a year paid in twelve monthly slices of r/12, composed by the operation at k = 1, is exactly the bank's (1 + r/12)¹² − 1. Slice it monthly, daily and a million times and the total falls short of continuous growth e^r − 1 by 1.09e-4, 3.60e-6 and 1.31e-9: a gap of about r²e^r/(2N) that closes as N grows (Bernoulli's question, Euler's e). At any dial k the slices close on (e^(k·r) − 1)/k instead, so e^r − 1 is the k = 1 member of a family; the growth dial ([1.2.5](../../1__dials/1_2_5__growth-dial/README.md), figure 5) draws it and reads k as the shape of growth in time. Asked for in GitHub issue #20.

**3. At least one of independent chances, k = −1** (probability). At least one six from two dice is 1/6 ∘₋₁ 1/6 = 11/36, and from four rolls it is 671/1296, just over a half (the Chevalier de Méré's problem, solved by Pascal and Fermat, 1654). The wall is 1: a certain event absorbs. Lean: `CircleOp.circK_either`, `CircleOp.wpow_neg_one`. Crawl map row C1.

**4. Tsallis entropy of independent systems, k = 1 − q** (information and statistical physics). For two independent systems, S_q(A and B) = S_q(A) + S_q(B) + (1 − q)·S_q(A)·S_q(B) (Tsallis 1988). The test checks it exactly at q = 2 and q = 3; q = 1 is Shannon's entropy, where the operation is plain adding. Here k is a free physical parameter, not ±1. Lean: `InformationFull.outer_shan_w`.

**10. Fibonacci, and the sequence 2^F, written by the operation** (number sequences). Write each new entry from the last two, next = last ∘ₖ the one before. At k = 0 that is Fibonacci's rule, 1, 1, 2, 3, 5, 8, ... At k = 1 the lift 1 + L multiplies instead, a(n) = a(n−1)·a(n−2), so 1 + L runs 2, 2, 4, 8, 32, 256, ..., which is 2 to the Fibonacci numbers (a known sequence). Every write reads back: the entry before is the way back of the last entry composed with the next, so the log runs backward exactly. This is the repo's write rule, the smallest self-writing log of the time study (claims C27 to C29; Lean: `WrittenEdge.write_reads_back`).

## Doesn't fit as is

![The misses](figures/fig3-misses.png)

*Figure 3. Velocity addition on raw speeds, three lenses in a row, turns in 3D, and averaging, each with the repair that makes it fit.*

**5. Relativistic velocity addition** (physics). Speeds combine as (u + v)/(1 + uv/c²), which has a denominator, so no single k works on raw speeds: k = −4/5 fits half c plus half c (4/5 c) and then gets 0.3c plus 0.5c wrong. Two repairs fit exactly. (a) Change variable to d = (1 + u)/(1 − u) − 1, the Doppler factor squared minus 1: then d(½c) ∘₁ d(½c) = 2 ∘₁ 2 = 8 = d(4/5 c) (Bondi's k-calculus). (b) Use the repo's second dial: (a + b + k·ab)/(1 − d·ab) at k = 0, d = −1/c² is velocity addition. *What it says about the framework:* the one-dial law is one ruler among several; the two-dial plane law already in the repo covers this case, and "fits after a change of variable" is transport, the first move in the operations catalog. Repo pages: [relativity](../../4__gravity/4_1_1__relativity/), [hypersphere](../../2__shapes/2_1_3__hypersphere/) (check SR2), [operations catalog](../0_1_3__operations-catalog/).

**6. Lenses: k is the gap** (optics). Two thin lenses g apart have power P₁ + P₂ − g·P₁P₂ (Gullstrand's equation), which is the operation with k = −g: lenses of 10 cm and 20 cm focal length, 5 cm apart, make an 8 cm lens. The wall is a lens whose focus lands on the second lens. With three lenses 5 cm apart the operation is off by exactly g·P₁P₃, because lens 1 and lens 3 are 2g apart while one k only knows g; the textbook answer is the ray-matrix product. The repair weights each pair by its own distance and the three-way term by g₁g₂. *What it says about the framework:* one k assumes every pair sits the same distance apart. Chains spread out in space need a weight per pair, which is the repo's corner weights and a dial that varies from place to place. Repo pages: [corner weights](../../1__dials/1_4_3__corner-weights/), [where k moves](../../1__dials/1_2_2__where-k-moves/).

**7. Turns in 3D** (geometry). A quarter turn about x then about y is not the same as y then x, but numbers under the operation always commute, so the operation on plain numbers can't record order. The repair is the same law on quaternions: with a = turn − 1, a + b + ab composes turns in order, exactly. *What it says about the framework:* order-dependent physics needs the operation on non-commuting elements (quaternions, matrices). The repo already uses that version (forces as curvature, the hypersphere's quaternions); it deserves a place in the framework's own description beside the number version. Repo pages: [forces as curvature](../../4__gravity/4_2_5__forces-as-curvature/), [hypersphere](../../2__shapes/2_1_3__hypersphere/).

**8. Averaging** (statistics). Averaging 2 and 4, then 9, gives 6; averaging 4 and 9, then 2, gives 4.25; the true mean is 5. Averaging isn't associative, and the operation always is, so the operation can't be averaging. The repair carries a count beside the total, composes the pairs (total, count) by plain adding (k = 0), and divides at the end: 15/3 = 5 in any order. *What it says about the framework:* pooling needs one extra number carried along. The operation handles chaining; pooling is the operation on pairs.

**9. Temperature scales** (everyday measurement), a fit and a miss in one entry. °F = 9/5 °C + 32 is a line y = m·x + b, and it is the operation's element a = 32 at k = (m − 1)/b = 1/40. Its wall, −1/k = −40, is the one temperature where both scales read the same, and going back, °C = 5/9 °F − 160/9, is the operation's way back. Any scale that agrees with Celsius at −40 sits on the same dial and stacks by the operation. The miss: Kelvin then Fahrenheit is not Fahrenheit then Kelvin. The Kelvin shift has dial 0, Fahrenheit has dial 1/40, and the intercepts differ by exactly 32 × 273.15 × (1/40 − 0). The repair keeps the whole pair (m, b) and stacks it as (m₁m₂, m₁b₂ + b₁). *What it says about the framework:* one dial's law is the slice of y = m·x + b that keeps one point fixed; order enters when two dials meet ([the m, b page, 0.7](../0_7__slope-intercept/README.md)).

## The end-to-end tests

Each entry is a test in `checks_end_to_end.py`. A "fits" test runs real inputs through the operation and compares with the textbook answer. A "miss" test does two things: it records the known mismatch (that line passes while the mismatch is there) and it checks that the stated repair fits. If a later framework change fixes or breaks a miss, its line turns FAIL, so the change shows up instead of passing quietly. Every entry is an independent function with no shared state, and the entries run in parallel, each in its own process (Python's standard `concurrent.futures`, no new package). Time limits, set at the top of the file: **1 second per entry** (`PER_ENTRY_SECONDS`) and **10 seconds for the whole suite, wall clock** (`SUITE_SECONDS`). An entry that runs over fails its time line, so a new entry has to fit the limit to land. The parallel runs happen inside one CI job, across the runner's cores, so the gallery adds no jobs toward GitHub's limits (at most 256 matrix jobs per run, about 20 at once on the free plan). If it ever outgrows one job, the next step is a small matrix with one job per field, well under 20. CI runs the file on every push, listed under "End-to-end" in `tools/checks_framework.txt`.

To add an entry: write one `entry_N()` function (pure, under 1 second) and add it to `ENTRIES`; inside it, one test per fit (inputs, k, textbook answer), or a recorded mismatch plus a repair per miss; an entry under its field above and a row in the coverage table; a panel in `figures.py` if a picture helps.

## Assumptions

- The tests use the textbook formulas as the reference answer (thin lenses in air, special relativity along one line, independent events and systems). Where a formula is an idealization, so is the test.
- Fits 1b and 1d use floating point and pass to 1e-15 and 1e-14, and fits 11b to 11d use floating point (the gaps to 1e-7, the limit at k = −1/2 to 1e-9); every other test is exact.
- The redshift example's numbers (0.0231, 1000 km/s) are illustrative, close to a real cluster and a typical galaxy speed, not a measurement.
- Nothing here is proved in Lean beyond the theorems named in each entry; the misses and repairs are checked numerically and exactly at sample values, not as theorems.

## Known vs new

| Claim | Status | Source |
|---|---|---|
| Redshifts and Doppler factors multiply, so z stacks by k = 1 | Already known | standard cosmology; Davis and Scrimgeour 2014; Bondi's k-calculus |
| Compound growth and stacked discounts | Already known | standard finance |
| (1 + r/N)^N → e^r, gap about r²e^r/(2N); slices at dial k close on (e^(kr) − 1)/k | Already known | Bernoulli 1683, Euler; the k-exponential is Tsallis's q-exponential |
| At least one of independent events, 1 − (1 − p)(1 − q) | Already known | Pascal and Fermat 1654 |
| Tsallis entropy composes with k = 1 − q | Already known | Tsallis 1988 |
| Velocity addition fits after the Doppler change of variable, or with a second dial | Already known | Bondi 1964; the repo's relativity page |
| Two lenses compose by the operation with k = −gap | Already known | Gullstrand's equation |
| Three-lens failure and the per-pair repair | Already known (ray matrices); the reading as pair weights is the repo's | standard optics |
| Turns compose by a + b + ab on quaternions | Already known | Hamilton; Jacobson's circle operation on a ring |
| Smooth associative commutative rules are addition after a change of variable | Already known | Aczél 1948 |
| Temperature conversions are affine maps; Celsius and Fahrenheit agree at −40 | Already known | standard |
| °F = 9/5 °C + 32 read as the operation at k = 1/40, with −40 as its wall | New here (a reading) | entry 9 |
| Arranging these as fits, misses and repairs, as end-to-end tests | New here (a way of organizing, not a result) | this page |
