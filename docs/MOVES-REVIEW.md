# Moves waits for the maintainer's review

**What this is.** The review list for the proof moves: a page to read through and check that each move stays clean and easy
to follow. It lists the moves promoted and the candidates added since move set 1.0 (Dec 10, 2026, when the set was last
settled as a whole). Each entry has the move's name, one plain sentence, a tiny example and its use count.
Kept by hand, except the Uses column. The full register, with exact Lean examples and live use counts, is the table on
[9.2.5 Proof moves](../topics/9__reviews/9_2_5__proof-moves/README.md); the version history is in
[docs/moves-versions.tsv](moves-versions.tsv).

The Uses column is written by `tools/move_counts.py` on every build, and CI fails when it is stale or when a candidate in the register is
missing from this page. **Real proofs** are the theorems and lemmas
that call the move, named when there are five or fewer; **call sites** count every mention, examples left out. A
count is a word count over the Lean files, so a proof with two lemmas that call a move counts twice (Russell, for one,
has `russell_bool` and `russell_by_flip`).

**Fields first.** Before a move is added, check whether it could be a field of a structure instead; a field already
there is checked against the rest of the language. stretch became the field `Aff.stretch` on that rule ("Make it a
field"), so it left the move list. Details on [9.2.5](../topics/9__reviews/9_2_5__proof-moves/README.md).

## Promoted since 1.0

| Move | One sentence | Tiny example | Uses (real proofs) | Set | Reviewed |
|---|---|---|---|---|---|
| yield period divides size (was yield loops) | If a step goes round a set in loops that all take the same time d, then d divides the size of the set. | Times 9 mod 10 swaps 1 with 9 and 3 with 7: loops of 2, so 2 divides 4. | 2 real proofs, 2 call sites (`euler_by_loops`, `fermat_by_necklaces`) | 1.1 | approved on review, Dec 11, 2026 |
| yield minimum witness (was yield least) | If some number has a property, there is a smallest one, and nothing smaller has it. | The smallest factor of 119 above 1 is 7; nothing from 2 to 6 divides it. | 3 real proofs, 3 call sites (`euler_by_loops`, `yield_prime_factor`, `yield_zero_crossing_witness`) | 1.2 | approved on review, Dec 11, 2026 |
| yield diagonal missing row witness (was yield diagonal miss) | A step that changes every value turns a table's diagonal into a row the table doesn't have. | Rows "x·n is odd": flip "x·x is odd" and it differs from row n at column n. | 4 real proofs, 7 call sites (`cantor_by_flip`, `halting_by_diagonal`, `russell_bool`, `russell_by_flip`) | 1.3 | approved on review, Dec 12, 2026 (call: "Let's leave it witness") |

## Candidates since 1.0

| Candidate | One sentence | Tiny example | Uses (real proofs) | Reviewed |
|---|---|---|---|---|
| view as mirrored (merges view as mirror about half, was flip, and swizzle) | Mirror a point with any number of parts across a flat mirror; the mirror is the parameter. Interface: takes the mirror's normal nrm (not zero), its level c and a point p (pairs, triples or more); returns p mirrored across nrm·x = c. Its own undo; keeps the mirror in place. Settings: flip is nrm = (1, 0), c = 1/2 (the line x = 1/2, so a goes to 1 − a, on dial −2 a combined with 1); swizzle is nrm = (1, −1), c = 0 (the line y = x, so (a, b) goes to (b, a)). | Across y = x: (3, 4) goes to (4, 3). Across x = 1/2: 0 goes to 1, 3 goes to −2. In triples, across the plane z = 0: (a, b, d) goes to (a, b, −d). | 4 real proofs, 6 call sites (`cantor_by_flip`, `russell_by_flip`, `view_as_mirror_about_half_moves`, `view_as_mirrored_half_is_flip`) | name approved on review, Dec 12, 2026 |
| yield shared hole witness pair (was yield shared hole) | More pigeons than holes, so two different pigeons land in one hole. | 2, 7, 11, 15 by remainder mod 3: 2 and 11 share hole 2. | 1 real proof, 1 call site (`two_share_a_column`) | approved on review, Dec 12, 2026 (call: "Let's leave it witness") |
| yield prime divides combination count (was yield groups of p) | For p prime and 0 < k < p, p divides the count C(p, k), the number of ways to colour k of p beads (it is the count p divides, not each colouring). Interface: takes p prime, 0 < k < p and the double count k·N = p·M; returns p ∣ N, with N the combination count. Picture: put the p beads in a circle; since p is prime, each colouring has p different turns, so the colourings come in groups of p. | 5 beads, 2 coloured: 10 ways, in 2 groups of 5. Needs p prime: 4 beads, 2 coloured gives 6, and 4 does not divide 6. | 2 real proofs, 2 call sites (`alt_layer_by_turn`, `frobenius_by_turn`) | approved on review, Dec 11, 2026 |
| yield zero count by leash | If g stays closer to f than f is to zero, f and g have the same number of zeros inside. | z⁸ and a small nudge of it both have 8 zeros in the disk. | 0 real proofs, 1 call site | kept on review, Dec 12, 2026 |
| yield equal composition power and power mod prime (was yield climb as power) | For p prime, climbing p times on dial 1 matches x to the power p, mod p. | wpow 1 x p and x^p leave the same remainder mod p. | 0 real proofs, 0 call sites | renamed on review, Dec 12, 2026 |
| yield power curve above tangent line (was yield above tangent) | A power curve like t³ sits above its tangent line, by a square. | Tangent to t³ at 1, read at 2, is 4; the curve is at 8. | 1 real proof, 1 call site (`am_gm`) | renamed on review, Dec 12, 2026; kept for powers only, Dec 13 ("Keep it for powers"); goes general once a second curve uses it |
| yield alternating sum between zero and first term (was yield alternating tail between zero and first) | A sum of shrinking terms with alternating signs, a₀ − a₁ + a₂ − …, stays between 0 and its first term. Interface: takes a sequence a with every aᵢ ≥ 0 and aᵢ₊₁ ≤ aᵢ, and a length n; returns 0 ≤ a₀ − a₁ + … ± aₙ₋₁ ≤ a₀. Familiar name: Leibniz's alternating series estimate. Cut anywhere, the rest of the sum lies between 0 and the first term left out (`altSum_bracket`). | 1 − 1/2 + 1/3 = 5/6, between 0 and 1. | 2 real proofs, 2 call sites (`altSum_bracket`, `log_one_add_le`) | renamed on review, Dec 12, 2026 |
| yield floor by reverse triangle | Adding a small arrow to a big one shortens it by at most the small one's length. Interface: takes pairs a, b and fractions A, B with 0 < B ≤ A, \|a\|² ≥ A·A and \|b\|² ≤ B·B; returns \|a + b\|² ≥ (A − B)·(A − B). Familiar name: the reverse triangle inequality, ‖a‖ − ‖b‖ ≤ ‖a + b‖ (Mathlib `norm_sub_norm_le`, root form). Floor partner of yield bound by triangle. | (3, 0) + (−1, 0) has squared size 4 = (3 − 1)². | 0 real proofs, 0 call sites | kept on review, Dec 12, 2026 |
| yield bound of limit by every lower bracket end (was …by every cut) | A number given by brackets is at most q when every lower bracket end is. Interface: takes a number x (brackets of fractions) and a fraction q with x.lo n ≤ q for every n; returns x ≤ q. Familiar name: a limit keeps a bound every term keeps (Mathlib `le_of_tendsto'`, on reals). | Every partial sum of 1/k! is under 3, so e ≤ 3. | 19 real proofs, 22 call sites | renamed on review, Dec 12, 2026 ("Use bracket end"; "cut" clashes with Dedekind cuts); now the lower-ends side of **yield bound of limit by every bracket end** (merged Dec 14, 2026) |
| yield floor of limit by every upper bracket end (was …by every cut) | A number given by brackets is at least q when every upper bracket end is. Interface: takes a number x and a fraction q with q ≤ x.hi n for every n; returns q ≤ x. Familiar name: a limit keeps a floor every term keeps (Mathlib `ge_of_tendsto'`, on reals). | Every (1 + 1/n)ⁿ is under every upper bracket end of e, so (1 + 1/n)ⁿ ≤ e. | 20 real proofs, 23 call sites | renamed on review, Dec 12, 2026; now the upper-ends side of **yield bound of limit by every bracket end** (merged Dec 14, 2026) |
| yield equal by shared point at every step (now a setting of close points) | Two numbers given by brackets are equal when, at every step, some fraction sits inside both brackets. Interface: takes numbers x and y and, for each step n, a fraction p inside both brackets at step n; returns x ≈ y. Familiar name: nested intervals that always meet pin down the same number; equal Cauchy sequences (Mathlib builds `Real` as their quotient, so it has no such move). | e built from 1/k! and exp 1 built from its series share a partial sum at every step, so e = exp 1. | 19 real proofs, 19 call sites | name kept on review, Dec 12, 2026; merged Dec 13 into close points as its gap-zero setting ("Merge them") |
| yield equal by close points at every step | Two numbers given by brackets are equal when, at every step, each has a fraction inside its bracket and the two fractions can be made as close as you like. Interface: takes numbers x and y and, for each step n and each ε > 0, fractions p inside x's bracket and q inside y's with p and q within ε; returns x ≈ y. Familiar name: two limits are equal when they come within every ε (Cauchy's test); yield equal by shared point at every step is its case ε = 0. | The product of the first M terms of e¹ and of e⁻¹ is within 2 · 2ᴹ/M! of 1, so exp 1 · exp (−1) = 1. | 71 real proofs, 74 call sites | kept on review, Dec 12, 2026; shared point merged in Dec 13 ("Merge them") |
| yield product keeps sign above zero | Two numbers that aren't negative multiply to one that isn't negative, and two positive numbers to a positive one; the same for a power. Interface: takes a strictness s (weak: 0 ≤, strict: 0 <) and a, b above zero in that sense; returns a · b above zero (power form: aⁿ). Familiar names: `mul_nonneg`, `mul_pos`, `pow_nonneg`, `pow_pos` (page 9.2.5.5). | 2 · 3 > 0; 2⁵ ≥ 0. | 145 real proofs, 281 call sites | approved on review, Dec 13, 2026 ("Maybe one function for both?", then "Sounds good") |
| yield product monotone in one input | Multiplying both sides by the same number that isn't negative keeps the order (by a positive one keeps a strict order). Interface: takes a strictness s, which input i the factor sits beside (first: a · c, second: c · a), a bound a ≤ b (or a < b) and c above zero in the same sense; returns the two products in the same order. Familiar names: `mul_le_mul_of_nonneg_left`/`_right`, `mul_lt_mul_of_pos_left`/`_right` (page 9.2.5.5). | 2 ≤ 3, so 2 · 5 ≤ 3 · 5. | 129 real proofs, 307 call sites | approved on review, Dec 13, 2026 |
| yield weak bound from strict bound | A strict bound gives the weak one. Interface: takes a < b; returns a ≤ b. Familiar name: `le_of_lt` (page 9.2.5.5). | 2 < 3, so 2 ≤ 3. | 43 real proofs, 92 call sites | approved on review, Dec 13, 2026 |
| view as power with one factor split off | Read aⁿ⁺¹ as aⁿ times one more a. Interface: takes a and n; returns aⁿ⁺¹ = aⁿ · a. Familiar name: `pow_succ` (page 9.2.5.5). | a³ = a² · a. | 38 real proofs, 53 call sites | approved on review, Dec 13, 2026 |
| yield equal one from product with inverse | A number that isn't zero times its inverse is 1. Interface: takes which input holds the inverse (first: a⁻¹ · a, second: a · a⁻¹) and a ≠ 0; returns that product = 1. Familiar names: `inv_mul_cancel₀`, `mul_inv_cancel₀` (page 9.2.5.5). | 3 · 3⁻¹ = 1. | 33 real proofs, 50 call sites | approved on review, Dec 13, 2026 |
| yield inverse keeps sign above zero | The inverse of a number that isn't negative isn't negative, and of a positive one is positive. Interface: takes a strictness s and a above zero in that sense; returns a⁻¹ above zero. Familiar names: `inv_nonneg`, `inv_pos` (page 9.2.5.5). | 4 > 0, so 4⁻¹ > 0. | 58 real proofs, 81 call sites | approved on review, Dec 13, 2026 |
| descent along well-founded order | If every case where something holds gives a smaller case where it holds, and the order has no endless way down, it holds nowhere. Interface: takes a well-founded order lt, a property P and, for each x with P x, a smaller y with P y; returns ¬ P x for every x. Settings: `descent` is lt = (<) on ℕ; "no strictly falling sequence" is P x = "x is a value of the sequence"; irreflexivity is P x = lt x x. Same action as `descent` on a different order, so a merge into one move is proposed, his call. Familiar name: `WellFounded.induction` (core Lean). | Sizes can't halve forever: the values P^(1/2^k)(x) would fall forever (page 9.2.5.3.16). | 2 real proofs, 2 call sites (`irrefl`, `no_dyadic_dial_on_well_ordered_sizes`) | |
| invariant derivative | A candidate field. How fast a polynomial changes when its input is composed with a tiny step (ε with ε·ε = 0): the ordinary derivative times the slope, (1 + k·a)·f'(a), and it commutes with composing by any b. Interface: takes a dial k, a polynomial (coefficients, constant first) and a point a; returns a number. Read off the existing slope field, so it is written as a field, not a move. Standard terms: left-invariant vector field (Lie theory), Euler or theta operator u·d/du (number theory), forward-mode automatic differentiation with dual numbers (computer science). From Tate's uniformisation (7.4.2.1), Dec 15, 2026. | On dial 1, f(a) = a² at a = 2: slope 3 times f'(2) = 4 gives 12. | 1 real proof, 1 call site (`invariant_derivative_commutes_with_composition`) | approved on review, Dec 22, 2026 (round 3): name kept, a field that stays a candidate; its plain words now open with the ordinary derivative scaled by the slope |
| partition into level sets (was cover by level sets) | The slicing kind of cover: pick a measurement (a key); each value it takes on the points gives a patch, the points that measure exactly that value, so every point is in exactly one patch. Interface: takes a key (any function of the points) and the points; returns one patch (a yes/no test) per distinct value, always a partition of the points (`partition_into_level_sets_holds_every_point_once`). Settings: fixing z gives flat layers, fixing the radius gives circles, fixing the angle gives rays, fixing x mod p gives residue classes; the regions of a Venn diagram. Standard terms: level sets, fibers, equivalence classes (maths); GROUP BY (SQL); small multiples (graphics). Sheaf pattern, the maintainer's call, Dec 16, 2026. | The 5 × 5 grid by x² + y²: six circles, holding 1, 4, 4, 4, 8 and 4 points. | 0 real proofs, 0 call sites | renamed on review, Dec 22, 2026 (round 3), and now takes its values from the points, so it is always a partition; the doc comment names fibers, equivalence classes and residue classes |
| restrict to cover | Cut the whole along a cover, so each piece knows only its own part. Interface: takes a cover (a list of patches, which may overlap) and the whole's values f; returns one piece per patch, each holding f, read only on its patch. Keeps the values (`restrict_to_cover_keeps_values`). Standard terms: restriction maps of a sheaf (maths); split (split-apply-combine); domain decomposition (computing). | The height x + y, restricted to the circles: six pieces, each the height on one circle. | 0 real proofs, 0 call sites | approved on review, Dec 22, 2026 (round 3): name kept, stays a candidate |
| is agreeing on overlaps | Check the seams: wherever two pieces both cover a point, they say the same thing. Interface: takes a list of pieces and a list of points; returns yes or no. Standard terms: compatible local sections (sheaf theory); a consistent atlas (geometry); seamless tiles (graphics). | The left half x ≤ 0 and the right half x ≥ 0 overlap on x = 0 and agree there: yes. | 0 real proofs, 0 call sites | approved on review, Dec 22, 2026 (round 3): name kept, stays a candidate |
| glue pieces | Put the pieces back into one whole: at each point, the value of the first piece that covers it, or a fallback where none does. Interface: takes a list of pieces, a fallback value and a point; returns a value. Undoes restrict to cover on every covered point (`yield_glued_restriction_equal_original`). Standard terms: gluing into a global section (sheaf theory); COALESCE, UNION ALL (SQL); combine (split-apply-combine); stitching (graphics); overlap-add (signals). | Restrict x + y to the circles and glue: at (1, 2) it reads 3 again. | 0 real proofs, 0 call sites | approved on review, Dec 22, 2026 (round 3): name kept, stays a candidate |
| yield glued whole agrees with every piece (was yield glued pieces agree with every piece) | When the seams match, the put-back whole says what each piece said. Interface: takes pieces that agree on overlaps at the listed points, a listed point x and a piece covering x; returns glued value at x = that piece's value at x. Standard term: the gluing axiom of a sheaf (Mathlib `TopCat.Sheaf.existsUnique_gluing`). | Two halves agreeing on x = 0: the glued whole matches the right half on every point with x ≥ 0. | 0 real proofs, 0 call sites | renamed on review, Dec 22, 2026 (round 3), since it is the whole that agrees; stays a candidate |
| yield chain equal by levelwise composition (was yield chain of whole equal chain of level set chains) | Total each slice, then total the slices, and you get the total of the whole, on any dial of the operation. Interface: takes a dial k, a key, the values val and the points, the slices being the patches of partition into level sets; returns chain of the whole = chain of the slices' chains. Standard terms: Cavalieri's principle, Fubini's theorem, the fiberwise sum (Mathlib `Finset.sum_fiberwise`, for + and × only); SUM over GROUP BY (SQL); reduce (map-reduce). | Heights x + y on the grid, on dial 1: the total of the 25 points equals the total of the six circles' totals. | 0 real proofs, 2 call sites | renamed on review, Dec 22, 2026 (round 3); "levelwise" means per level set of the key; stays a candidate, no real use yet |
| yield composition iff cross term cancels overlap | Two things put together share a part that the plain sum counts twice; the result is the operation on exactly the dial whose cross term takes that part away. Interface: takes the count u + i = a + b (u the whole, i the overlap); returns u = a ∘ₖ b ↔ i + k·a·b = 0. Settings: a union (i the shared part), a symmetric difference (i twice the shared part), a chance of either event, a third set joining a union. Standard terms: inclusion–exclusion for two sets; lift, observed over expected overlap (data mining); a + b = (a or b) + (a and b) on bits (computer science). | Sets of 4 and 6 sharing 2 cover 8, and 2 − (1/12)·4·6 = 0, so 8 = 4 ∘ 6 on dial −1/12. | none now; its 4 uses (`measure_symmDiff_indep`, `size_union_on_dial_iff`, `union_disjoint`, `union_lift`) start from the split instead | reworked on review, Dec 22, 2026 (round 3): dropped as a move, since it started from the doubled count and corrected it. The same results now start from the three distinct pieces, A only, B only and shared, added by the one rule of sizes (`size_union_eq_pieces`; on listed points, partition into level sets and yield chain equal by levelwise composition), and the dial is an ordinary theorem on the pieces (`pieces_on_dial_iff`). No new move |
| yield bound across many steps by telescoping step bounds | If every step down a chain of numbers is at most (or at least) the drop of a staircase, any run of steps is at most (or at least) the staircase's drop over that run: the steps in between cancel in pairs. Interface: takes a side (above or below), numbers D j, fractions u j and, for each j, a bound of D j by D (j + 1) + (u j − u (j + 1)) on that side; returns the same bound from j to j + m. Standard terms: telescoping sum (Mathlib `Finset.sum_range_sub` with `Finset.sum_le_sum`); difference of prefix sums (computer science). | Drops of at most 1/n − 1/(n + 1): from n = 1 to 4 the drop is at most 1 − 1/4 = 3/4. | 2 real proofs, 2 call sites (`gap_run_above`, `gap_run_below`) | reviewed Dec 22, 2026 (round 3): made general as yield chain bound by stepwise bound (next row), and dropped as a move once that move worked on bracket numbers too (through the constructive reals, Dec 23, 2026); its runs on page 9.2.5.4.42 are now a recipe in the general move's doc comment |
| yield chain bound by stepwise bound | If every step is at most its limit, the chain of the steps is at most the chain of the limits, on any dial, as long as no step or limit makes the slope 1 + k·x negative. Interface: takes a dial k and a list of pairs (step, limit) with step ≤ limit and both slopes not negative; returns chain of the steps ≤ chain of the limits. A flow move: calls yield composition monotone in both inputs once per step. Settings: k = 0, a sum of step bounds; k = 1, compounding growth; k = −1, chances. | Up to one tenth, then up to one fifth, is at most 0.32 in all on dial 1. | 2 real proofs, 2 call sites (`rsum_le`, `yield_chain_bound_by_stepwise_bound`) | added on review, Dec 22, 2026 (round 3), as number 9 made general over the dial; a candidate |
| yield partial sum at most geometric series by termwise bound | If each term is at most the matching term of a geometric series, any partial sum, plus what the geometric series still has to add, is at most the whole geometric series. Interface: takes terms t, a scale c and a ratio r with 0 ≤ r < 1, and t k ≤ c·rᵏ for every k; returns t 0 + … + t (m − 1) + c·rᵐ/(1 − r) ≤ c/(1 − r) for every m. Standard terms: comparison test, geometric majorant (analysis); error bound on a truncated series (engineering). | 1/k! is at most (1/2)ᵏ⁻¹ from k = 1 on, so 1/1! + 1/2! + … stays under 2. | 1 real proof, 1 call site (`atSum_le_cap`) | dropped as a move on review, Dec 22, 2026 (round 3): now a recipe in yield chain bound by stepwise bound (dial 0, limits c·rᵏ, then the geometric total `rsum_geometric`); its one use, `atSum_le_cap`, follows the recipe |
| yield power sum monotone in argument for nonnegative coefficients | A sum a₀ + a₁z + a₂z² + … whose coefficients are all at or above 0 can only grow as z grows, for z at or above 0. Interface: takes coefficients a k ≥ 0, a length N and 0 ≤ x ≤ y; returns the sum at x ≤ the sum at y. Standard terms: power series with nonnegative coefficients; absolutely monotone function. | 1 + z + z² is 3 at z = 1 and 7 at z = 2. | 1 real proof, 1 call site (`odd_part_cross_le`) | dropped as a move on review, Dec 22, 2026 (round 3): now a recipe in yield chain bound by stepwise bound (dial 0, steps a_k·xᵏ, limits a_k·yᵏ); its one use, `odd_part_cross_le`, follows the recipe |
| yield limit of squares equal square of limit | If areas out to farther and farther ends settle on a number, their squares settle on its square. Interface: takes outward areas A and a bound M with 0 ≤ A.area j ≤ M for every j; returns limit of the squares ≈ limit · limit. Standard terms: continuity of multiplication (Mathlib `Filter.Tendsto.pow`); error propagation through a square, δ(x²) ≈ 2x·δx (physics, engineering). | 1 − 1/2ʲ settles on 1, and its squares 1/4, 9/16, 49/64, … settle on 1. | 1 real proof, 1 call site (`yield_square_of_area_to_infinity_equal_by_shrinking_bound`) | reviewed Dec 22, 2026 (round 3): dropped as a move; made general as yield limit of composition equal composition of limits (next row), where the square of a limit is a recipe |
| yield limit of composition equal composition of limits | If a is close to A and b is close to B, then a composed with b is close to A composed with B, on any dial, with the error s + t + |k|·(M·t + N·s). Interface: takes a notion of not negative, a half, a dial k with size at most K, and size bounds |a − A| ≤ s, |b − B| ≤ t, |a| ≤ M, |B| ≤ N; returns |a ∘ₖ b − A ∘ₖ B| ≤ s + t + K·(M·t + N·s). A flow move: adds the shifts and bounds the cross term with the signed product bound. Recipes: a product through the lift A·B = 1 + (A − 1) ∘₁ (B − 1); a square with B = A. | Within one hundredth of 1 and of 2, on dial 1, the composite is within 0.06 of 1 ∘₁ 2 = 5. | 1 real proof, 1 call site (`yield_square_of_area_to_infinity_equal_by_shrinking_bound`) | added on review, Dec 23, 2026 (round 3), as number 12 made general over the dial; a candidate | 
| yield equal iterated areas by swapping order | Adding a region up row by row and column by column gives the same area. Interface: takes two box-height curves, X over the rows and S over the columns, each held between the sums of the same small cells' lowest and highest heights, with the two cell totals as close as you like; returns area X ≈ area S. Standard terms: Fubini–Tonelli (analysis); exchange of summation order, loop interchange (computer science); separable sums (image filtering). | The triangle 0 ≤ y ≤ x ≤ 1 with height 1: rows give 1/2 and columns give 1/2. | 3 real proofs, 3 call sites (`bell_area_square_between`, `row_areas_equiv_column_areas`, `wedge_rows_equal_columns`) | approved on review, Dec 22, 2026 (round 3): name kept, stays a candidate |
| yield close antiderivative of reciprocal | If G grows at rate g and never drops below 1, then 1/G grows at rate −g/G². Interface: takes a close antiderivative G of g on [a, b] with 1 ≤ G, size bounds for G and g and a slope bound for G; returns 1/G as a close antiderivative of −g·(1/G)². Standard terms: the reciprocal rule, the quotient rule (Mathlib `HasDerivAt.inv`). | G = 1 + s² has rate 2s, so 1/(1 + s²) has rate −2s/(1 + s²)²: at s = 1, −1/2. | 1 real proof, 1 call site (`close_halfAngleRate`) | reviewed Dec 22, 2026 (round 3): dropped as a move; the reciprocal rule is now a recipe in yield close antiderivative along rising curve (outer curve 1/u, inner curve rising and at least 1), with the helper `close_reciprocal` |
| yield middle moment bound by completed square | The area under uⁿ·e^(−u²)·(λ − u)² is never below 0, so the middle moment is at most an average of its two neighbours. Interface: takes n and a fraction λ ≥ 0; returns 2λ·M₍ₙ₊₁₎ ≤ λ²·Mₙ + M₍ₙ₊₂₎, with Mₘ the area under uᵐ·e^(−u²) out to infinity. Standard terms: Cauchy–Schwarz for moments, kept free of square roots by holding for every λ; log-convexity of Γ. | λ = 1, n = 0: 2·M₁ ≤ M₀ + M₂, that is 1 ≤ 0.886 + 0.443. | 1 real proof, 1 call site (`gamma_half_midpoint`) | reviewed Dec 22, 2026 (round 3): dropped as a move; made general as yield cross moment bound by completed square (next row), where the bell's moments are a recipe |
| yield cross moment bound by completed square | Weigh two curves f and g by a weight never below 0; w·(λf − g)² is never below 0, so 2λ·∫f·g·w ≤ λ²·∫f²·w + ∫g²·w, for every fraction λ of either sign. Interface: takes [a, b], fraction curves f and g, a weight W ≥ 0 and number curves with heights f²W, fgW, g²W, and a fraction λ; returns 2λ·∫fgW ≤ λ²·∫f²W + ∫g²W. A flow move: the square never negative, the area of a curve at or above 0, linearity of the area. Recipe: the bell's moments (f = 1, g = u, W = uⁿe^(−u²)). | Out to the end 1, 2·A₁ ≤ A₀ + A₂ under e^(−u²). | 1 real proof, 1 call site (`midpoint_at_end`) | added on review, Dec 23, 2026 (round 3), as number 15 made general; a candidate | 
| yield area to infinity within dominating area to infinity | A curve that stays between minus and plus another curve has its area out to infinity between minus and plus the other's area. Interface: takes pieces of a curve held, end by end, by a dominating curve whose area out to infinity is known; returns −(that area) ≤ area ≤ that area. Standard terms: dominated convergence, the comparison test for improper integrals; tail bound (probability, computer science). | \|sin u · e^(−u)\| ≤ e^(−u), so its area out to infinity is between −1 and 1 (it is 1/2). | 1 real proof, 1 call site (`yield_area_to_infinity_within_error_of_main_sum`) | approved on review, Dec 22, 2026 (round 3): name kept, stays a candidate; rebuilt as a flow, both sides calling the shared step `le_of_le_at_ends_within_tails` |
| yield total zero by sign-reversing permutation | If a reshuffle of the points turns every value into its negative, the values add up to zero. Interface: takes a list of points, a reshuffle σ of it, a value f with f(σ x) = −f(x), in a ring where r + r = 0 forces r = 0; returns the total of f = 0. Standard terms: sign-reversing involution (combinatorics); an odd function over a symmetric range (calculus); cancellation by symmetry, a selection rule (physics). | 1, 2, −1, −2 under x ↦ −x: the total is 0. Spin on a grid folded into a Klein bottle adds to 0. | 1 real proof, 1 call site (`sum_comp_eq_zero_of_odd`) | reviewed Dec 22, 2026 (round 3): dropped as a move; made general as yield chain zero by undoing permutation (next row), where a sign-reversing permutation is the dial-0 recipe |
| yield chain zero by undoing permutation | If a reshuffle of the points turns every value into its undo on dial k, the chain of the values is nothing. Interface: takes a dial k, points xs, a reshuffle σ of them, a value f with f(x) ∘ₖ f(σx) = 0 for every x in xs, and the condition that the total T composed with itself is nothing only when T = 0; returns chain k of f = 0. A flow move: freedom of order, pairing two chains, the chain of zeros. Recipes: a sign-reversing permutation on dial 0; on any dial in an ordered field, slopes 1 + k·f(x) above zero give the condition. | On dial 1, 1 and −1/2 undo each other (slopes 2 and 1/2), so their chain is 0. | 1 real proof, 1 call site (`sum_comp_eq_zero_of_odd`) | added on review, Dec 23, 2026 (round 3), as number 17 made general over the dial; a candidate | 

## Dropped Dec 12, 2026

Brennan, Dec 12, 2026, on the keep-or-drop list ([MOVES-VS-MATHLIB.md](MOVES-VS-MATHLIB.md)): "Drop those that you
choose", then "You might need to rework the proofs already built in our moves." 39 moves left the register (move set
2.0), each a copy or thin wrapper of a Lean or Mathlib lemma whose name reads at least as well. Among the candidates
above, these went: yield fits (core Lean's `List.Nodup.length_le_of_subset`), yield lone step witness (Mathlib's
`Nat.chineseRemainder`), yield link factor (`List.dvd_prod`), yield off seam (`omega`), yield fills
(`Finset.eq_of_subset_of_card_le`) and yield bases ordered like powers (`le_of_pow_le_pow_left₀`). Their lemmas stay
as ordinary lemmas with plain names, and the proofs that used them were reworked. Kept after all, because each is in
an open merge proposal: yield composition monotone in both inputs, is end peaked, yield bound by end, yield crossing. The full list and the reasons
are on the comparison page. All four were settled in the review of Dec 13 (below).

## Review of Dec 12 to 13, 2026: every move above has his verdict

The maintainer went through the list one move at a time, fundamental first (Dec 12, 2026, call and typed, then Dec 13,
12:13 AM CT), and said "Send them" at 12:14 AM. Besides the verdicts in the tables above:

- **Renamed:** lift → **view as line** ("Use view as line"; Lean `view_as_line`, `view_as_line_compose`; the library's
  six other `lift`s are other things and kept their names); yield crossing → **yield zero crossing witness**, rebuilt on
  yield minimum witness ("Keep it, renamed"; doc comment names the discrete intermediate value theorem); yield range →
  **yield composition monotone in both inputs** ("Composition monotone"; a veneer over Lean's `gcongr`, kept because
  "Lean’s name gcongr is tough to understand as doesn’t fit our language").
- **Dropped:** read ("This one seems the same as a simple evaluate", then "Drop read"). The intercept lemma stays as
  `view_as_line_intercept`, and proofs read `.b`, the line at 0.
- **Merged** ("Merge them", four times), each one action with settings:
  - yield bound by hull + yield bound by line → **yield weighted average on same side of line** (the line's slope and
    intercept and the side are parameters; hull, a flat ceiling, and line, a slanted floor, stay as named settings).
  - is unimodal + is end peaked → **is unimodal** with a peak or valley setting.
  - yield bound by peak + yield bound by end → **yield bound by unimodal maximum** (peak: the top of the hill; valley:
    the two ends).
  - yield equal by shared point at every step → a named setting (gap zero) of **yield equal by close points at every
    step**.
- **Kept apart:** yield composition monotone in both inputs and yield chance range ("Keep both as they are"); yield
  within 45 and yield near octant ("Keep them apart").
- **Witness stays in names:** "example is just going to be in the docs, not used in the function name".
- **Two explanations in every move's public doc comment**: each move's Lean doc comment now has a
  *Plain words:* line and a *Formal:* line; its example is in the register and on page 9.2.5.

Moves added after this review start a new list here.

## Review round 2, Dec 14, 2026

The maintainer went through the second list (the area rules from the Γ work, the older candidates and the names that came
before the naming rules) and said "Yes" to sending his verdicts (Dec 14, 2026). All five landings are on
main (Dec 14, 2026), so every move in this table has his verdict applied; the **Status** column says which landing
carried it. A renamed move's Lean doc comment keeps a "Was:" line
with its old name.

| Move (old name) | Verdict | Status |
|---|---|---|
| yield equal area of number curve and box heights | renamed **yield equal area of number curve and box heights by pointwise equal heights** | applied (landing 1) |
| yield area within tail of area to infinity | renamed **yield area to end within tail bound of area to infinity** | applied (landing 1) |
| yield area equal scaled area by matching rises | renamed **yield area equal scaled area by scaled antiderivative rises** | applied (landing 1) |
| yield equal nonnegative numbers by equal powers | renamed **yield equal nonnegative numbers by equal positive powers** | applied (landing 1) |
| yield equal area under reciprocal by scaling | renamed **yield equal area under reciprocal by scaling both ends** | applied (landing 1) |
| yield log rise between inner and outer boxes | kept as a shortcut, renamed **yield log rise between inner and outer box areas** | applied (landing 1) |
| yield exp of log equal fraction | renamed **yield exp of log of fraction equal same fraction** | applied (landing 1) |
| yield area under reciprocal equal log rise; yield log of product equal sum of logs; yield close antiderivative of product; yield close antiderivative along rising curve; yield floor box sum at most ceiling box sum; yield equal area of box heights by squeeze | kept | reviewed |
| is on wall | renamed **yield chain equals absorbing element iff some piece does** | applied (landing 1) |
| push | renamed **yield turn count of loop raised to power equal power times turn count** | applied (landing 1) |
| defer | renamed **view as homogeneous coordinates** (docs name defer) | applied (landing 1) |
| by_lift | renamed **yield equal numbers by equal lines** | applied (landing 1) |
| is_commuting | renamed **yield lines commute iff cross product is zero** | applied (landing 1) |
| climb (view_as_line_climb) | renamed **yield line of composition power equal iterated line** | applied (landing 1) |
| carry (tactic) | renamed **view as composed lines** | applied (landing 1) |
| by_lines (tactic) | renamed **yield equal chains by equal lines** | applied (landing 1) |
| moves_normalize | renamed **view as canonical composition form** | applied (landing 1) |
| GROUP BY (chain_groupBy) | renamed **yield chain equal weighted sum of elementary symmetric polynomials** (docs keep GROUP BY and layers) | applied (landing 1) |
| morph | renamed **yield equal turn counts by pointwise closeness within quarter turn** | applied (landing 1) |
| yield zero count by leash | renamed **yield zero count by pointwise closeness within quarter turn**; the Leash definition is now `CloseWithinQuarterTurn` | applied (landing 1) |
| yield turns add | renamed **yield turn count of product equal sum of turn counts** | applied (landing 1) |
| yield no turns | renamed **yield turn count of constant loop equal zero** | applied (landing 1) |
| yield near octant | renamed **yield octants at most one apart by closeness within eighth turn**; the Near definition is now `CloseWithinEighthTurn` | applied (landing 1) |
| yield bound by triangle | renamed **yield squared size of sum at most square of summed size bounds** | applied (landing 1) |
| set the stretch aside (tactic) | renamed **view as directions by removing positive scale factors** | applied (landing 1) |
| yield rising falling gaps stack into one box | renamed **yield successive cross product sum at most twice end product** (docs: shoelace swept area, summation by parts) | applied (landing 1) |
| the six fraction-curve and number-curve area pairs (sum, scale, order, split, antiderivative, to infinity) | merged pairwise, the fraction-curve version a named setting: **yield equal area of sum and sum of areas**, **yield equal area of scaled curve and scaled area**, **yield area monotone in curve**, **yield equal area and sum of areas split at point**, **yield area equal by antiderivative**, **yield area to infinity equal by shrinking bound** (tail bound a setting) | applied (landing 2) |
| height bounds times width | folds into **yield number curve area between floor and ceiling box sums** as its one-box setting | applied (landing 2) |
| yield area over joined intervals equal sum of areas | folds into **yield equal area and sum of areas split at point** as its box-heights setting | applied (landing 2) |
| absorb + yield wall fixed | merged: **yield composition with absorbing element equal absorbing element** | applied (landing 2) |
| stretch_compose + stretch_comp | merged: **yield stretch of composition equal product of stretches** (settings: numbers, lines) | applied (landing 2) |
| swap + swap across | merged: **yield composition equal reversed composition shifted by cross product** (same-dial setting, shift 0) | applied (landing 2) |
| by_slopes | merged into **view as composed lines** as its slope setting | applied (landing 2) |
| descent, descent_pos, descent along well-founded order | merged: **yield property holds nowhere by descent along well-founded order** (settings: whole numbers, positive whole numbers) | applied (landing 2) |
| yield within 45 + dot_pos_of_leash | merged: **yield closeness within turn fraction by squared gap bound** (settings: quarter turn, eighth turn) | applied (landing 2) |
| yield bound by discriminant (and its above and stretch forms) | merged: **yield discriminant sign of quadratic** (settings: has a root, never negative, on the stretches of a composition) | applied (landing 2) |
| turn | dropped; its proofs use composition directly | applied (landing 3) |
| no_twist | dropped as a move; kept in the docs as an example of regroup and swap | applied (landing 3) |
| blend | split: the definition **interpolate linearly** and **yield neighbouring interpolation steps within eighth turn** | applied (landing 3) |
| yield rising falling area at most corner box | dropped; the corner height becomes a field of `RisingFalling`, read by its uses | applied (landing 3) |
| yield power times exp area by parts | generalized to **yield area by parts** (any rising curve times any falling curve; t^s times e^(−t) a named setting) | applied (landing 4) |
| power substitution | generalized to the substitution t = u^q for any curve; the Gamma version becomes a use | applied (landing 5); generalized again to any rising change of variable, now **yield equal area by substitution** |

## Naming pass, Dec 14, 2026: standard terms

The maintainer asked for it after round 2 (Dec 14, 2026): "let's do another pass over the name ... make sure that
the language is uh, industry standard"; "include the um, graphics um, libraries and other engineering disciplines as
well, not just fields of math"; "include computer science in ... the list disciplines we would translate to"; "I can
see physics being a big one. Yes." Every move and field name was checked against the standard term in mathematics
(and Mathlib), computer science, graphics, physics and engineering, and twelve renames were proposed. He picked
"All of them" (Dec 14, 2026). Applied on main, with the lemmas that carry each name. Each renamed move's doc comment
now has a "Standard terms" line (the term in each discipline) and a "Was" line with the old name.

| Was | Now |
|---|---|
| yield equal turn counts by pointwise closeness within quarter turn | yield equal winding numbers by pointwise closeness within quarter turn |
| yield turn count of loop raised to power equal power times turn count | yield winding number of loop raised to power equal power times winding number |
| yield turn count of constant loop equal zero | yield winding number of constant loop equal zero |
| yield turn count of product equal sum of turn counts | yield winding number of product equal sum of winding numbers |
| yield composition equal reversed composition shifted by cross product | yield commutator equal translation by cross product |
| yield floor box sum at most ceiling box sum | yield lower box sum at most upper box sum |
| yield number curve area between floor and ceiling box sums | yield number curve area between lower and upper box sums |
| yield floor by reverse triangle | yield lower bound by reverse triangle |
| yield floor of limit by every upper bracket end | yield lower bound of limit by every upper bracket end |
| yield bound of limit by every lower bracket end | yield upper bound of limit by every lower bracket end |
| yield chance range | yield probabilistic sum stays in unit interval |
| yield chain equals absorbing element iff some piece does | yield zero product property of chain |
| yield shared hole witness pair | yield collision witness pair |
| yield prime divides combination count | yield prime divides binomial coefficient |
| yield stretch of composition equal product of stretches | yield slope of composition equal product of slopes |
| view as composed lines | view as composed affine maps |
| yield equal chains by equal lines | yield equal chains by equal affine maps |
| yield equal numbers by equal lines | yield equal numbers by equal affine maps |
| yield lines commute iff cross product is zero | yield affine maps commute iff cross product is zero |
| yield line of composition power equal iterated line | yield affine map of composition power equal iterated affine map |
| view as canonical composition form | view as composition normal form |
| yield squared size of sum at most square of summed size bounds | yield squared norm of sum at most square of summed norm bounds |
| view as mirrored | view as reflected |
| view as line | view as affine map |
| the field `Aff.stretch` | the field `Aff.slope` |

## What to look at

- Duplicates of Lean and Mathlib. Rule: a move must use the operation's dial or a picture Mathlib lacks; otherwise cite
  Mathlib's name. A veneer stays only when its name reads better, with the Mathlib lemma in its doc comment. Every move
  has a keep-as-veneer or drop proposal on [MOVES-VS-MATHLIB.md](MOVES-VS-MATHLIB.md) (25 keep, 43 drop, 22 say
  more), with names checked in Mathlib's source. Nothing is dropped, renamed or merged until he says.
- Same action, open parameters: "where the name makes sense, but the
  parameters are a little bit more open"; "if it's the same action just with a different object, that's okay.
  That's actually probably preferred." Seven such groups are proposed on the Mathlib page; two different actions
  are never merged.

- Names: do they say what the move does, in words a reader would guess? the project's rule (Dec 11): each name
  precise (longer is fine), unique and not generic, so names don't collide as the set grows. "Witness" marks a
  yield that hands back a specific object with its proof (yield minimum witness); a yield that hands back only a
  fact doesn't use it. "View as" (Dec 11) marks a move that changes only how something is looked at.
- Single responsibility: "I don't want to have these massive functions that are doing too
  many things." A move that does two jobs is split; a move that repeats another's work calls it (yield fills calls
  yield fits).
- Sentences: can each be read without the Lean?
- Overlaps: yield fits and yield fills (Euler) rest on the same count. Done (Dec 11): fills is now built on
  fits, and both names stay for now.
- Renamed on review (Dec 12): zoom → **view as scaled**. Made per direction (Dec 11, call: "putting in different directions of scaling. As parameters, maybe. Not just one value"; "Yeah, that seems right"): `view_as_scaled` takes the dials k and k′ and the scale s, each a vector over any index type ι (any number of directions; a scale of the wrong size doesn't type-check, his 10:12 PM ask) (k′ i · s i = k i), and values a, b; returns each part s i·(a i ◯[k i] b i) = (s i·a i) ◯[k′ i] (s i·b i). Settings in its doc comment: uniform scaling (constant s, `view_as_scaled_uniform`) and zoom (one number, `view_as_scaled_one_number`; example 2·(a ◯[6] b) = (2a) ◯[3] (2b)). Mathlib: `Matrix.diagonal`, `Matrix.mulVec_diagonal`, `Pi.mul_apply`.
- Overlaps: done (Dec 12, his word): the mirror about half and swizzle are one move, view as mirrored, for any number of parts. The mirror about half (was flip) is the step in Cantor and Russell; the halting problem uses plain "not". The flip may stand
  as the operation's own move or fold into the diagonal's examples.
- Overlaps: yield power curve above tangent line proves a curve is above a line; yield bound by line (Jensen) averages points that are
  already above one. Together they are the convexity pair the size bounds will lean on.
