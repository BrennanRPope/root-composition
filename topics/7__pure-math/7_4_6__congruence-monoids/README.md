# Congruence monoids on the dial: every one is the dial with its origin moved

**Tree [7.4.6-W](../../../docs/TREE.md)** · working · 7 Pure-math branches › 7.4 Numbers and primes

> **Names:** some words on this page (origin, relabelling, atom, prime) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** the whole-number dial one rung deeper. Page [7.4.5](../7_4_5__whole-number-dial/README.md) met the regular congruence monoid 1, 1 + k, 1 + 2k, … as the slopes of dial k. This page reads every arithmetical congruence monoid through the dial and asks what the dial can and can't be on whole numbers. Status: working; the Lean file compiles with standard axioms only (built in a cloud session on Dec 17, 2026). Parent: [7.4 Numbers and primes](../README.md). Lean: [`Lean_7_4_6__CongruenceMonoids.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_7_4_6__CongruenceMonoids.lean). Next page: [7.4.7 the Fermat quotient and the first Witt step](../7_4_7__fermat-quotient-witt/README.md).

Started Dec 17, 2026, on Brennan's word on a call, "Let's go ahead and start working on all three of those", for avenue 3 of the avenues review of that morning: congruence monoids, the Fermat quotient and the first Witt vector step, heading toward Kummer meeting Artin–Schreier.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **6 of 6 pass** in about 4 seconds (plain Python, whole numbers and exact fractions). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/). Colour key: **green = the regular monoid and the dials that split one way, orange = an origin between whole numbers, and the dials that split many ways with one length, red = how far splitting can stretch.**

## The answer first

1. **Every congruence monoid is a dial with its origin moved.** The numbers a, a + b, a + 2b, … multiply among themselves when a·a leaves remainder a mod b. Moving the origin to e = (1 − a)/b turns their product into dial b exactly, and e is the identity. The origin sits on a whole number only when a = 1: the regular monoid is the one whose 1 is one of its own numbers, and every other one has its 1 at a fraction, which is why the literature has to add 1 to the set by hand.
2. **Multiples raise the dial.** The multiples of m on dial k compose like dial k·m, so the multiples of k on dial k are dial k². That is the next step of the tower 1 + kℤ ⊃ 1 + k²ℤ, and page 7.4.7 climbs it with the Fermat quotient.
3. **Over whole numbers the change of dial runs one way only.** Over fractions every nonzero dial is dial 1 in other units (claim C03). Over whole numbers no dial from 0 to 2 is the same monoid as any dial from 3 up, in either direction, because a relabelling carries unique splitting with it. Proved in Lean for every pair at once.
4. **How far splitting stretches is set by the units mod k.** From dial 3 up a number can split two ways; on dials 3, 4 and 6 every splitting still has the same number of pieces, and on every other dial one number splits into 2 pieces and into D pieces, D the Davenport constant of the units mod k. That is known (Halter-Koch's Krull reading); we check it by listing every splitting for k from 3 to 20.

All four are known mathematics in other words. What the dial adds is the reading: a congruence monoid is not a new object, it is the dial looked at from a different origin, and the origin's position (whole or not) is exactly what the literature calls regular or not.

## The picture

![The congruence monoids mod 6 and mod 10, each drawn as its numbers on a line with a star at 1: for a = 1 the origin of the dial is the whole number 0; for every other a it sits at a fraction between whole numbers](figures/fig1_origins.png)

Each row is one congruence monoid M(a, b). The dots are its numbers a, a + b, a + 2b, …; the star is 1. In dial coordinates x = (n − a)/b the star sits at x = e = (1 − a)/b. Only M(1, b) has e = 0, a whole number (green); the others have their 1 between whole numbers (orange).

![Longest over shortest splitting on dials 1 to 20: one on dials 1 and 2; one on dials 3, 4, 6 though splitting is not unique; D/2 on the rest, D the Davenport constant of the units mod k](figures/fig2_stretch.png)

## 1. Every congruence monoid is the dial with its origin moved

Write a·a = a + b·c (c is a whole number because a·a leaves remainder a mod b). Then

(a + b·x)(a + b·y) = a + b·(c + a·x + a·y + b·x·y)

(`congruence_monoid_product_eq_origin_moved_composition`). On the integers, shift the coordinate by e with b·e = 1 − a: the rule x ⋆ y = c + a·x + a·y + b·x·y becomes (x − e) ∘_b (y − e) + e, dial b exactly (`origin_moved_composition_eq_dial_after_shift`, proved for every b ≠ 0 at once), and e is its identity (`moved_origin_is_identity`). For 1 ≤ a ≤ b the shift e is a whole number exactly when a = 1 (`moved_origin_is_whole_iff_residue_one`).

So the slopes of dial k (page 7.4.5) are not one congruence monoid among many: every congruence monoid is dial b, and the only question is where its origin sits. When the origin is a whole number, the monoid is its own dial; when it is not, the numbers live on a lattice that misses the identity, and 1 has to be adjoined. That is the regular/singular split in the literature, seen as a position on a line.

## 2. Multiples raise the dial

(m·x) ∘ₖ (m·y) = m·(x ∘ₖₘ y) (`composition_of_multiples_eq_multiple_on_product_dial`). This is the repo's move `view_as_scaled_one_number` (page 9.2.5.1) read on whole numbers, not a new proof. With m = k: the multiples of k on dial k compose on dial k² (`multiples_of_dial_compose_on_dial_squared`). Page 7.4.7 uses this once, to show that the Wieferich bases of a prime p are closed under multiplying.

## 3. The change of dial runs one way on whole numbers

A relabelling from dial k to dial k' is a one-to-one, onto map of the whole numbers that turns ∘ₖ into ∘ₖ' (`DialRelabelling`). It sends 0 to 0 and carries "every atom is prime" both ways: forward (`every_irreducible_is_prime_transfers`) and back (`every_irreducible_is_prime_transfers_back`). Going back needs only that every value is hit, not a built inverse map, so no choice (Dec 18, 2026; until then it went through an inverse picked by `Classical.choose`, `DialRelabelling.symm`). Page 7.4.5 proved that every atom is prime exactly on dials 0, 1 and 2. Together:

- no dial from 0 to 2 relabels to any dial from 3 up (`no_relabelling_between_low_and_high_dials`);
- no dial from 3 up relabels to any dial from 0 to 2 (`no_relabelling_from_high_to_low_dial`).

One argument, both directions, every pair of dials at once. Over fractions the scaling a ↦ k·a joins every nonzero dial to dial 1; over whole numbers it only goes from dial k·m into dial k, and the bound above says that, across the line between 2 and 3, nothing else does either.

What it leaves open: within each side. Dials 3 and 4 both have two units mod k (1 and −1), and by Halter-Koch's theorem below they should be the same monoid. Building that relabelling by hand is still future work, as page 7.4.5 said.

## 4. How far splitting stretches

On dial k ≥ 3, let D be the Davenport constant of the units mod k: the length of the longest list of units whose product is 1 and no shorter part of it multiplies to 1. Take such a list g₁, …, g_D, a prime pᵢ that leaves remainder gᵢ mod k and a prime qᵢ that leaves 1/gᵢ. Then the product of all 2D primes is a slope of dial k that splits as the D pieces pᵢqᵢ and as the 2 pieces p₁⋯p_D and q₁⋯q_D. Check 6 finds D by search for k = 3 to 20 and lists every splitting of that product: it always has lengths 2 and D (and on dials 15, 16 and 20 a third length, 4). The cross-check on actual whole numbers (every subset of the 2D primes) agrees wherever 2D ≤ 12.

The known theorem says more: the elasticity (longest over shortest, over all slopes) is exactly D/2. We check the lower bound only. On dials 3, 4 and 6, D = 2, so every number has one length though not one splitting (page 7.4.5, check 8).

## The journey

- **We started from the regular monoid and asked about the others.** Page 7.4.5 had only 1 + kℕ. Writing a general congruence monoid's product out, the corner term b·x·y appeared with the same coefficient as dial b, and the rest was a shift. The shift came out as a fraction, which is the first time the whole-number dial needed a fraction to say where its origin is.
- **The first no-relabelling proof repeated itself.** The first draft proved each direction separately with the same argument. Brennan's single-responsibility rule pointed to one argument and a reverse map; the second theorem is now one line.
- **The first elasticity check never finished.** It listed splittings of the actual whole-number product, which on dial 19 has 36 prime factors (2³⁶ subsets). We moved the count to the unit classes, which is the transfer theorem's content, and kept the whole-number count as a cross-check where it is small. The check now runs in 4 seconds.
- **A check that was already there.** A check that dials 3, 4 and 6 have one length was written, then dropped: page 7.4.5's check 8 already does it.
- **An honest gap in the second picture.** The first version coloured dials 3, 4 and 6 red with ratio 1, which read as unique splitting. It isn't: they split many ways with one length. They are orange now.

## Open leads (future work)

- **Elasticity in Lean, for every dial.** The two-way splitting of the product of 2D primes is an identity of whole numbers; given a list of units with product 1 and no shorter part with product 1, the two splittings could be proved in Lean for every k at once. What it needs: the primes in each class (Dirichlet's theorem), which the repo does not have; or stating it for whichever primes are supplied, which needs nothing new.
- **The Davenport constant itself.** D(G) is known for groups of rank at most 2 and for p-groups and is open in general (Geroldinger and Halter-Koch 2006, chapter 5; Gao and Geroldinger's survey). The units mod k are such a group for every k, so every dial's elasticity is a known number only where D of its units is known. A dial whose unit group has rank 3 or more and is not a p-group is where the dial meets an open problem; we have not looked for one that is not already settled.
- **The relabelling of dials 3 and 4,** built explicitly (from page 7.4.5).
- **Singular congruence monoids** (a > 1 with gcd(a, b) > 1, like M(4, 6)): the open questions in the literature are about these (arXiv 2210.01224). Here their origin is a fraction; whether that position says anything about their factorisation is untested.

## Moves and fields

Uses the move `Moves.Animate.view_as_scaled_one_number` (page 9.2.5.1) and zero doing nothing (`CircleOp.circK_zero`), and page 7.4.5's words (DividesOnDial, IsIrreducibleOnDial, IsPrimeOnDial) and its unique-splitting theorem. No new moves or fields. `originMovedComposition` and `DialRelabelling` are local definitions in the page's namespace. None reaches real numbers.

## Assumptions

- Whole numbers (`Nat`) and integers (`Int`) only in Lean; no fractions, real numbers or Mathlib. The shift e is handled as the integer equation b·e = 1 − a, so a fractional e is simply one the equation has no integer solution for.
- A relabelling is a bijection of whole numbers preserving the operation; the identity is carried automatically (proved).
- Section 4 is checked numerically (k = 3 to 20), not proved. The class-level count rests on the transfer theorem (lengths depend only on the classes of the primes), which we cross-check on whole numbers for 14 of the 18 dials. That the elasticity is exactly D/2, and that the monoid is Krull with class group the units mod k, are quoted from the literature, not proved here.

## Known vs new

| Claim | Status |
|---|---|
| Congruence monoid M(a, b): a·a ≡ a mod b makes a + bℕ ∪ {1} closed | known (Banister, Chaika, Chapman, Meyerson 2007; Baginski and Chapman 2014) |
| Its product is dial b with the origin moved to (1 − a)/b | reframing; elementary, likely in print in other words (an affine change of variable) |
| The origin is whole exactly when a = 1 (regular) | reframing of the regular/singular distinction |
| Multiples of m on dial k are dial k·m | known (the move `view_as_scaled_one_number`, C03's scaling read on whole numbers) |
| No relabelling between dials ≤ 2 and dials ≥ 3 | known in substance (factorial against non-factorial monoids); the statement on the dial is a reframing |
| Krull with class group the units mod k; elasticity D/2; half-factorial exactly when the units mod k have at most two elements | known (Halter-Koch 1991; Geroldinger and Halter-Koch 2006; Banister et al. 2007) |
| Davenport constant known for rank ≤ 2 and p-groups, open in general | known (Olson 1969; van Emde Boas and Kruyswijk 1969; Geroldinger and Halter-Koch 2006) |

Sources: F. Halter-Koch, "Arithmetical semigroups defined by congruences", *Semigroup Forum* 42 (1991); M. Banister, J. Chaika, S. T. Chapman, W. Meyerson, "On the arithmetic of arithmetical congruence monoids", *Colloq. Math.* 108 (2007) 105–118; P. Baginski, S. T. Chapman, "Arithmetic congruence monoids: a survey" (2014); A. Geroldinger, F. Halter-Koch, *Non-Unique Factorizations* (2006); J. E. Olson, "A combinatorial problem on finite abelian groups I, II", *J. Number Theory* 1 (1969); arXiv 2210.01224 (factorisation invariants of arithmetical congruence monoids).

## Checks

[`checks_output.txt`](checks_output.txt), 6 of 6: the origin-moved rule for b ≤ 40 (1), the shift to dial b with exact fractions and e the identity (2), e whole exactly at a = 1 for b ≤ 200 with the origins of the monoids mod 6, 10 and 12 listed (3), multiples raise the dial (4), unique splitting on dials 0 to 2 against failure on dials 3 to 12 below 3000 (5), the 2-piece and D-piece splittings for k = 3 to 20 with the whole-number cross-check (6).
