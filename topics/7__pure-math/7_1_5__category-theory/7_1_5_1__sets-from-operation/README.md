**Tree [7.1.5.1-W](../../../../docs/TREE.md)** · working · 7 Pure-math branches › 7.1 Algebra › [7.1.5 category theory](../README.md)

> **Names:** some words or symbols on this page (wall, dial, pointed, label) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

# Sets from the operation: what falls out of a ∘ₖ b, and what doesn't (Dec 4, 2026)

**The result.** Counting finite sets is the operation: give each set a "nothing", take the product, drop the one corner where both are nothing, and you have a ∘₁ b things; the Cartesian product is exactly what dial 1 adds over dial 0. From there power sets, unions inside a universe (negative dials) and division (the operation's undo) come out too, all proved in Lean. Two things do not: the size of a union of freely overlapping sets is not a function of the sizes (one more number, the overlap dial, fixes it), and when infinite sets are counted the dial drops out (a ∘ₖ b = max(a, b)); measured, it comes back.

**Core result C117** (Dec 4, 2026): the Cartesian product is the operation's cross term, dial 1 minus dial 0. **Core result C118** (Dec 4, 2026): power sets compose by the operation at the same dial ([docs/AXIOMS.md](../../../../docs/AXIOMS.md)). The rest of this page is not in the core results.

The question (Dec 4, 2026): do sets fall out of the theory? Every set operation is considered, infinite sets included, then whether the operation can sensibly add to set theory, and whether sets have a division (the expectation was yes). Axiom 1 is in [docs/AXIOMS.md](../../../../docs/AXIOMS.md).

## What comes out, and what doesn't

| Set operation | From the operation? | How | Lean |
|---|---|---|---|
| Disjoint union | yes | dial 0: a ∘₀ b = a + b | (core) |
| Cartesian product | yes | the cross term: dial 1 minus dial 0 | `product_is_dial_gap` |
| "A, B or both" (pointed product) | yes | a ∘₁ b, lift (1+a)(1+b) | `allThese_length`, `optionTheseK` (7.1.5) |
| Dial k | yes, as units | k kinds of "both"; k(a ∘ₖ b) = (ka) ∘₁ (kb) | `allTheseK_length`, `unitsIso` |
| Power set | yes | P(A ⊔ B) = P(A) × P(B); nonempty counts compose by ∘₁ | `powIso`, `card_pow_sum`, `nonempty_subsets`, `ones_compose` |
| Union, intersection, symmetric difference, complement | only for independent (product-shaped) sets in a universe | dials −1/N and −2/N; the cross term is the intersection; the wall is the universe | `card_union_cyl`, `card_inter_cyl`, `card_symmDiff_cyl`, `compl_cyl`, `slope_is_share`, `slope_at_universe` |
| Union of freely overlapping sets | **not from the sizes alone**; yes at the overlap dial | the size of A ∪ B is not a function of the sizes, but every union is a ∘ₖ b at k = −\|A ∩ B\|/(ab): disjoint at 0, nested at −1/max with the bigger set as the wall | `union_not_of_sizes`, `size_union_on_dial_iff`, `size_union_overlap`, `overlapDial_disjoint`, `overlapDial_nested`, `size_union_nested`, `overlap_window` |
| Three freely overlapping sets at one dial | **only when the centre fits** | if every pair sits on dial k, chaining gives the union exactly when the triple overlap is k²abc | `size_union_three_on_dial_iff`, `three_way_miss` |
| Division (quotient by a shared label) | yes, when the groups come out even | a ∘ x = c iff (1+a)(1+x) = 1+c | `undo_iff`, `undo_exists_iff`, `undo_unique`, `fibre` |
| Division when the groups don't come out even | **no** whole answer | 1 ∘ x = 2 has none | `undo_miss` |
| Infinite sets, counted | **the dial drops out** | with choice, a ∘ₖ b = max(a, b) | `op_infinite` |
| Infinite sets, measured | yes | independent sets in a space of total measure N unite at dial −1/N (−1 for probability) | `measure_union_indep`, `periodic`, `evens_and_threes` |
| Tie to the tensor product | yes, a count | dim((F×V) ⊗ (F×W)) = 1 + (v ∘₁ w) | `finrank_slope_joint` |

## The pictures

![Three panels. 1: a grid of 4 by 5 cells for picking from a 3-element set A, a 4-element set B, or both: the bottom-left corner is left white and marked empty, the cells along the two edges are blue (one side only, 3 + 4 of them, dial 0) and the 12 inside cells are orange (both, the product); all but the corner is (1+3)(1+4) − 1 = 3 ∘₁ 4 = 19. 2: the same edges with two stacked copies of the inside, orange and red: at dial 2 each "both" carries one of two labels, 3 + 4 + 2·3·4 = 31, and k(a ∘ₖ b) = (ka) ∘₁ (kb). 3: a cube whose eight corners are the subsets of {x, y, z}, seven filled green and the empty corner white: the nonempty subsets compose by ∘₁, 1 ∘ 1 ∘ 1 = 7 = 2³ − 1](figures/sf1_finite.png)

![Two panels. 4: a universe of 6 by 5 cells; the first two columns are the set X = A×V (10 cells), the bottom three rows are Y = U×B (18 cells); their overlap, 6 cells, is green. The union has 10 + 18 − 6 = 22 cells, which is 10 ∘ 18 at dial −1/30, the intersection is the cross term alone, and the wall −1/k sits at 30, the whole universe. 5: two pairs of one-element sets in a two-element set: {0} and {0} give a union of one element, {0} and {1} a union of two, though the sizes are 1 and 1 both times: for freely overlapping sets no dial can give the union](figures/sf2_universe.png)

![Three panels. 6: a 3 by 4 grid of pointed pairs with the corner empty, its four columns coloured by label: c = 11 things and a = 2 split into groups that are each a copy of 1 + A, 3 cells, so c + 1 = 12 makes 4 groups and x = 3, with no choosing of elements. 7: three cells, one empty, boxed in red into groups of two: the second group is left half empty, so 1 ∘ x = 2 has no whole answer. 8: a 5 by 5 grid of the natural numbers on two sides, edges blue and inside orange, numbered 0, 1, 2, ... along the diagonals: one walk counts the edges and the inside together, so ℵ₀ ∘ₖ ℵ₀ = ℵ₀, and with choice a ∘ₖ b = max(a, b) once either is infinite](figures/sf3_division_infinite.png)

Made by [figures.py](figures.py); every number drawn is one a Lean theorem proves.

![Three panels. 10: a set A of 4 cells (blue) and a set B of 6 cells (orange) in a universe of 8, shown three ways. Overlapping in 2 cells (as far apart as the universe allows) they sit at dial −1/12 with wall 12 and union 8; overlapping in 3 (independent) at dial −1/8 with wall 8, the universe, and union 7; nested, overlapping in 4, at dial −1/6 with wall 6, the bigger set, and union 6. 11: four points 0 to 3 with three sets {0,1}, {0,2}, {0,3} drawn as spokes from 0: each pair shares one point, so each pair sits at dial −1/4, but the union has 4 points while chaining at −1/4 gives 7/2. 12: a unit square with a vertical strip A of area 0.4 and a horizontal strip B of area 0.3; the union has area 0.58 = 0.4 ∘ 0.3 at dial −1, although both strips hold infinitely many points](figures/sf4_overlap_measure.png)

![Three panels. 13: two overlapping rounded sheets A and B; the plain sum counts the shared part twice, and the dial on which the cross term k·a·b cancels the overlap gives the union. 14: the whole numbers 0 to 17 in windows of six, evens in blue, multiples of three in orange, both in green; each window holds 3 evens, 2 threes and 1 shared, so the union has 4 of every 6, which is 3 ∘ 2 on the dial −1/6. 15: three overlapping discs with the central patch marked: when every pair sits on dial k, one dial chains all three exactly when the centre has size k²abc](figures/sf5_one_rule.png)

## The journey

**Round 1: the product.** The first guess was the right one: at k = 1, a ∘ b = (1+a)(1+b) − 1 is the size of the set of picks "from A, from B, or both". That was already in the repo: page [7.1.5](../README.md) had the bijection `Option (A ∘₁ B) ≅ Option A × Option B` (Haskell's `These`), and [7.1.6](../../7_1_6__logic-sets/README.md) had the count. The new step was to read the Cartesian product off the operation: it is the cross term, the gap between dial 1 and dial 0 (`product_is_dial_gap`). So the product is not added by hand; it is what the dial measures.

**Round 2: the other dials.** Page 7.1.5 had tagged copies for k ≥ 0 as a list; here they get a no-repeats proof (`allTheseK_nodup`) and the reading that matters: k copies of "both" are a change of units, k(a ∘ₖ b) = (ka) ∘₁ (kb), proved as a bijection (`unitsIso`). That is the set-level face of the units result [C107](../../../../docs/CLAIMS.md).

**Round 3: power sets.** Subsets of A ⊔ B are pairs of subsets, so nonempty-subset counts 2ⁿ − 1 compose by ∘₁, and n single items compose to 2ⁿ − 1, the nonempty corners of the n-cube (`ones_compose`). The power set is the lift from dial 0 (sizes add) to dial 1.

**Round 4: unions, and the first miss.** The hope was that union is "the operation at some dial". It is not, in general: two pairs of sets with the same sizes can have unions of different sizes (`union_not_of_sizes`), so no rule on sizes can give the union. Kept. What survives is the independent case: inside a universe of N cells, the cylinders X = A×V and Y = U×B have |X ∪ Y| = x ∘ y at dial −1/N, |X ∩ Y| = xy/N is the cross term alone, symmetric difference is dial −2/N, the slope 1 + kx is the share of the complement, the complement of a union is the product of complements, and the wall −1/k is N, the whole universe. This partly overturns 7.1.5's finding 6 ("negative k has no set model"): negative dials have no model as *free* sets, but they do as sets inside a fixed universe. The formulas are inclusion–exclusion for independent events; the dial reading is ours.

**Round 5: infinite sets, the second miss.** With the axiom of choice, a ∘ₖ b = max(a, b) as soon as either is infinite, for every whole-number dial (`op_infinite`): the diagonal walk in picture 8 counts edges and inside together. So the dial carries no information at infinity. This matches [1.4.5](../../../1__dials/1_4_5__fractional-powerset/README.md), which found that ∘₁ going flat on infinite sizes is the axiom of choice (Tarski 1924), and that without choice the question of a fractional power set is open.

**Round 6: division.** Does multiplication have a division? On sizes, a ∘ x = c exactly when (1+a)(1+x) = 1+c (`undo_iff`), so there is an answer exactly when 1+a divides 1+c (`undo_exists_iff`), and it is unique (`undo_unique`). On sets the answer needs no choosing of elements: group the pointed pairs by their second part (their label), and each group is a copy of 1 + A (`fibre`). That is the quotient by a shared property, which is what "division" means in relational algebra too (Codd's division). Third miss, kept: 1 ∘ x = 2 has no whole answer (`undo_miss`), because 3 cells don't split into groups of 2.

**Round 7: the tie to the tensor product.** The core result's joint, the tensor product of two slope spaces (page [3.3.3.3](../../../3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/README.md)), has dimension 1 + (v ∘₁ w) (`finrank_slope_joint`): the same count as the pointed product, one level up. So the set product and the tensor joint are one count; the tensor result still rests on axiom 7's reading, and this page doesn't change that.

**Round 8: the two gaps, overlap first (Dec 5).** Round 4 left unions of freely overlapping sets out: no rule on sizes gives them. Turned around, the question becomes what dial a given union sits at, and the answer is always one: |A ∪ B| = a ∘ₖ b with k = −|A ∩ B|/(ab) (`card_union_overlap`), picture 10. The dial is not a constant of the operation here; it is a reading of how much the two sets share. Disjoint sets sit at 0 (`overlapDial_disjoint`); nested sets at −1/b, where the bigger set is the wall and absorbs the smaller (`overlapDial_nested`); in a universe of N the dial is held in Fréchet's window, from −1/max(a, b) up to −max(0, a + b − N)/(ab) (`overlap_window`). The wall −1/k = ab/|A ∩ B| has a plain meaning: it is the size of the universe in which these two sets would look independent. For cylinders that is N (round 4); for nested sets it is the bigger set. This is the known "observed over expected" overlap (lift in association rules, Fréchet 1951), read on the dial. The miss, kept: one dial cannot chain three sets that overlap freely. {0,1}, {0,2}, {0,3} share one point pairwise, so every pair sits at −1/4, but their union has 4 points while chaining at −1/4 gives 7/2 (`three_way_miss`, picture 11). Chaining at one dial is inclusion–exclusion only when the triple overlap is k²abc (`op_chain3`), which is what independence means. So grouping, the operation's associativity, is independence.

**Round 9: infinite sets, measured.** Round 5's miss is a fact about counting: with choice, a ∘ₖ b = max(a, b) once either size is infinite. Counting is too coarse there, so measure instead. In a space of total measure N, two independent sets (μ(A ∩ B)·N = μA·μB) have μ(A ∪ B) = μA ∘ₖ μB at k = −1/N (`measure_union_indep`), the same dial as round 4's finite cylinders, however many points the sets hold. In a probability space N = 1 and the dial is −1: P(A or B) = p + q − pq, picture 12. The geometric footing is area: a vertical and a horizontal strip in the unit square. The wall is again the whole space. As N grows without bound the dial goes to 0, plain adding. Known (the measure of a union, independence); the reading that the dial returns under measure, at the universe's −1/N, is ours. Ordinals, where adding is not order-free, were not tried.

**Round 10: one rule instead of two libraries (Dec 22, 2026).** Rounds 4, 8 and 9 were first proved with Mathlib, once for finite sets and once for measures, and Mathlib's proofs use the axiom of choice. Redoing them in the core library started as a plan to count finite lists for the first two and to look for something else for the third. Writing the first union down showed that counting was not what the proof used. It cut A along the edge of B, cut the union along B, and added; all it needed was that sizes add for pieces that share nothing. So that rule became the only assumption (`AdditiveContent`), and the finite and measured results became one proof. With it:

- Two sets split into three distinct pieces: what only A has, what only B has, and what they share. The union is the three side by side, |A ∪ B| = |A \ B| + |B \ A| + |A ∩ B| (`size_union_eq_pieces`), with nothing counted twice.
- The operation adds a and b, and the shared piece sits in both. So the union sits on dial k exactly when the cross term takes that second copy away, |A ∩ B| + k·ab = 0 (`size_union_on_dial_iff`, from `pieces_on_dial_iff`), picture 13. (The familiar form, union plus overlap equal to the plain sum, `size_union_add_size_inter`, follows from the same split.) Dial 0, the overlap dial, nested sets and independent sets are this one line with different overlaps. No division is needed, so it holds in any commutative ring.
- The "only when" of round 8, that one dial chains three sets only when the triple overlap is k²abc, had been stated from the expansion and a counterexample. It is now a theorem in both directions (`size_union_three_on_dial_iff`), and it says why the miss misses: the three sets share 1 point in the middle, where the dial needs k²·2·2·2 = 1/2.
- Infinite sets come with a finite handle. A pattern that repeats every N along the whole numbers has the same count in every window of N (`countP_window`), so that count is a size of the infinite set. Evens and multiples of three, over a period of six, unite as 3 ∘ 2 = 4 on the dial −1/6 (`evens_and_threes`), picture 14.

What did not carry over: infinite sets counted by cardinals (`op_infinite`) is a statement about choice, so it stays in the Mathlib copy as a bound; the tensor tie (`finrank_slope_joint`) needs Mathlib's vector spaces. Adding up infinitely many pieces at once, which a measure allows, is not claimed for these sizes.

## Can the operation add to set theory?

Mostly it re-reads things that are known:

- **Fuzzy sets.** Hamacher's t-conorms (1978) are the dial applied to odds; that was found on page 7.1.6. Only k = −1 (OR) and k = −2 (XOR) keep true and false. Known; the reading is ours.
- **Signed sets and measures.** Euler characteristic (Schanuel 1991) gives sets negative and fractional sizes; the open interval is the wall. Known (7.1.6).
- **Multisets.** Counts compose the same way as for sets (the bijections above don't use that elements are distinct), so nothing new.
- **Inclusion–exclusion.** The negative-dial union is inclusion–exclusion for independent sets; the cross term is the intersection.
- **Fractional power sets.** Pages 1.4.5 and 1.4.6 asked for P^{1/2}. The dials halve the power set by joining (√2 − 1, claim C19) but never by iteration (C20); with choice there is no dyadic dial, and without choice it is open. This page adds nothing to that; it is where the earlier work stopped.

What looks new, if anything, is small: the product read as the dial gap, negative dials as unions in a universe with the wall at the universe, and division as the operation's undo by grouping. Round 2, below, takes a bigger question: start from properties, not elements.

## Round 2: properties first

The idea: sets defined by properties might be important, provided the slipperiness (the classic paradoxes) is actually handled, and relational algebra may already fix much of it. Page [7.1.5.1.1](7_1_5_1_1__properties-log/README.md) does it: in the append-only log a property may only test entries already written, and then Russell's paradox goes away (nothing contains itself, no set of everything), extensional equality divides entries into sets, and relational division returns a product's factor, all in Lean. Known math (the iterative picture, type theory, Codd), read through the log. Its miss matches this page's: a whole-number log builds only finite sets.

## Round 3: axiom 1 rests on these counts (Dec 14, 2026)

The axioms are meant to assume as little as possible, rest on finite work and do one job each. The tagged count here became the ground of axiom 1: finite collections (1a), combined by picking from one or the other (1b) or from both, in one of k kinds (1c; reworded Dec 17, 2026); see [docs/AXIOMS.md](../../../../docs/AXIOMS.md) section 1. Section 6 of the Lean file adds the bridge from counts to signed numbers and fractions: casting counts to integers and integers to fractions keeps the operation (`circK_natCast_int`, `circK_intCast_rat`), and a fractional dial p/q is a count with a unit of q, q·(a ∘_{p/q} b) = q·a + q·b + p·a·b (`fraction_dial_is_count`). Built in core Lean (Dec 14, 2026), and the split was accepted and merged. Known math (casts are ring maps); the reading as axiom 1's bridge is ours.

## Assumptions

- The union results assume one thing: a size that adds over sets sharing no point, with sets given as yes-or-no tests (so membership can always be asked). Counting along a finite list is proved to be such a size; on a list with no repeats it is the number of elements. `overlap_window` also assumes no measured set has a size that takes away. `op_infinite` works in ZFC (Mathlib's cardinals use choice).
- The tagged count needs k ≥ 0 a whole number (a set of k labels). Negative dials need a fixed universe of N cells and sets of product shape (cylinders); outside that, union is not given by sizes. The overlap dial needs both sizes to be nonzero.
- Division is over whole numbers; there is an answer only when 1+a divides 1+c.
- The tensor tie is over a field and finite dimensions; it is a count, and the tensor product's role in the theory still rests on axiom 7's reading (page 3.3.3.3).
- No numerical checks; every statement on this page is a Lean theorem.

## Known vs new

- The pointed product, `These`, the bijection Option(A ∘₁ B) ≅ Option A × Option B, and Par: known (category theory; page 7.1.5).
- Power set of a disjoint union, inclusion–exclusion for independent events, max(a, b) for infinite cardinals (Tarski, Hessenberg), dimension of a tensor product: known.
- Codd's relational division as a quotient: known (Codd 1972).
- Product as the gap between dial 1 and dial 0; dial k as units on sets; negative dials as unions in a universe with the wall at the universe; division as the operation's undo by grouping: reframings, ours. None is deep; their value is that one operation carries them all.
- A size that adds over disjoint sets is a content, or finitely additive measure: known (Mathlib `MeasureTheory.AddContent`). The density of repeating sets of whole numbers: known. Taking it as the single assumption behind every union on this page is an arrangement, not new mathematics.
- The overlap dial is the known observed-over-expected overlap (lift in association rules) with Fréchet's bounds (1951); the measure of a union of independent sets is known probability. Ours: reading them on the dial, the wall as the universe in which two sets look independent, grouping as independence, and the dial returning for infinite sets under measure.
- The misses (sizes alone don't fix a union, one dial can't chain three free sets, uneven groups, the dial vanishing when infinite sets are counted) are known facts, kept as bounds.

## Lean

- Core Lean: [Lean_7_1_5_1__SetsFromOperation.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_1_5_1__SetsFromOperation.lean) (tagged counts, product as dial gap, units, power sets, division, and from Dec 14 the bridge from counts to integers and fractions).
- Core Lean: [Lean_7_1_5_1__UnionsOnDials.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_1_5_1__UnionsOnDials.lean) (Dec 22, 2026: sizes that add, the dial of a union, unions in a universe, the overlap dial, three sets, repeating infinite sets, the two misses), with no Mathlib and no choice. Every two-set result starts from the split into three distinct pieces, A only, B only and shared (`size_union_eq_pieces`), so nothing is counted twice; on listed points that split is the [proof language](../../../9__reviews/9_2_5__proof-moves/README.md)'s partition into level sets of the key x ↦ (A x, B x). The dial is then an ordinary theorem on the pieces (`pieces_on_dial_iff`).
- Mathlib: [SetsFromOperation.lean](../../../../lean-library-mathlib/FusedAlgebra/Topics/SetsFromOperation.lean) (the first proofs, with Fintype and Mathlib's measures; still the only home of infinite sizes counted, `op_infinite`, and the tensor tie, `finrank_slope_joint`).

## Sources

- M. Fréchet, "Sur les tableaux de corrélation dont les marges sont données" (1951), the overlap window.
- E. F. Codd, "Relational completeness of data base sublanguages" (1972), relational division.
- H. Hamacher, "Über logische Verknüpfungen unscharfer Aussagen und deren zugehörige Bewertungsfunktionen" (1978).
- S. Schanuel, "Negative sets have Euler characteristic and dimension" (1991).
- A. Tarski, "Sur quelques théorèmes qui équivalent à l'axiome du choix" (1924).
