# The Fermat quotient and the first Witt step: one-units are dial p, and the carry needs p prime

**Tree [7.4.7-W](../../../docs/TREE.md)** · working · 7 Pure-math branches › 7.4 Numbers and primes

> **Names:** some words on this page (ghost, one-unit, carry, Teichmüller digit) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** the next rung of the whole-number dial. For a prime p, the Fermat quotient q(a) = (a^(p−1) − 1)/p is the number whose slope on dial p is a^(p−1); this page proves that with no hypothesis left, climbs to dial p², and then finds dial p inside the Witt vectors of length two, the first step of the p-adic numbers built from whole numbers. Status: working; the Lean file compiles with standard axioms only (built in a cloud session on Dec 17, 2026). Parent: [7.4 Numbers and primes](../README.md). Lean: [`Lean_7_4_7__FermatQuotientWitt.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_7_4_7__FermatQuotientWitt.lean). Previous pages: [7.4.5 the whole-number dial](../7_4_5__whole-number-dial/README.md), [7.4.6 congruence monoids](../7_4_6__congruence-monoids/README.md).

Started Dec 17, 2026, as the second part of avenue 3 of that morning's avenues review (Brennan on a call: "Let's go ahead and start working on all three of those").

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **8 of 8 pass** in under a second (plain Python, whole numbers only). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/). Colour key: **green = works (a prime dial, a whole carry), red = breaks (a dial that isn't prime), orange = Wieferich bases, grey = numbers p divides.**

## The answer first

1. **The Fermat quotient composes on dial p, for every prime p, with nothing assumed.** a^(p−1) = 1 + p·q(a) whenever p doesn't divide a, from the repo's own Fermat by necklaces; and q(ab) = q(a) ∘ₚ q(b) exactly. Page 7.4.5 had to take the first fact as a hypothesis; that hypothesis is now discharged in the library.
2. **One rung up, dial p².** The Wieferich bases (where p divides q(a)) are closed under multiplying, because the multiples of p on dial p are dial p² (page 7.4.6). On them the second quotient composes on dial p², by the same one-line rule.
3. **Dial p sits inside the Witt vectors.** A Witt vector of length two is a pair (x₀, x₁) with ghost component x₀ᵖ + p·x₁. The ones with x₀ = 1, the one-units, multiply exactly as dial p: (1, x)·(1, y) = (1, x ∘ₚ y), and their ghost is the slope 1 + p·x. The Fermat quotient is the second coordinate of the one-unit with ghost a^(p−1), and a whole number a itself has second coordinate −a·q(a).
4. **The dial stops where the prime starts.** Multiplying one-units works on every dial. Adding Witt vectors needs the carry ((x + y)ᵖ − xᵖ − yᵖ)/p to be a whole number, and that holds exactly because p is prime: at 4, (1 + 1)⁴ − 1 − 1 = 14 is not a multiple of 4.

All four are known mathematics (Eisenstein 1850 for the Fermat quotient; Witt 1936 for the vectors; the one-units 1 + pℤ_p as a group is textbook). What the dial adds is the bookkeeping: the multiplicative half of the Witt vectors is the operation, on dial p, and the only place the prime enters is the additive carry.

## The pictures

![q(a) mod 11 for a below 121, as an 11-by-11 grid, with the Wieferich bases boxed in orange](figures/fig1_fermat_quotient.png)

Each cell is q(a) mod 11, with a = 11·row + column; the grey column is the multiples of 11. Multiplying two numbers adds their cells mod 11 (Eisenstein's rule), and the whole numbers q themselves compose on dial 11. The boxed zeros are the Wieferich bases of 11 below 121; they are closed under multiplying (3 · 9 = 27, 3 · 27 = 81), which is section 2.

![The share of pairs x, y below 12 where the Witt carry is a whole number, for n from 2 to 30: every prime n gives all pairs, every composite n misses some](figures/fig2_witt_carry.png)

## 1. The Fermat quotient, with no hypothesis left

For a prime p not dividing a, `fermat_quotient_spec` proves a^(p−1) = 1 + p·q(a), with q(a) = (a^(p−1) − 1)/p (`fermatQuotient`). The route: Fermat by necklaces (`fermat_by_necklaces`, page [9.2.5.3.6](../../9__reviews/9_2_5__proof-moves/9_2_5_3__proof-golf/9_2_5_3_6__necklaces/README.md)) gives p ∣ aᵖ − a = a·(a^(p−1) − 1), and Euclid's lemma (`euclid`, page 7.3.1) moves p past a. Then `fermat_quotient_composes_on_dial_of_prime` is page 7.4.5's rule with the hypothesis filled in: q(ab) = q(a) ∘ₚ q(b).

Page 7.4.5's own rule was rewritten on the way to one general lemma, `power_quotient_composes_on_dial`: for any dial k and any power n, if aⁿ, bⁿ and (ab)ⁿ are 1 + k times something, those somethings compose on dial k. The Fermat quotient (k = p, n = p − 1) and the second quotient below (k = p², n = p − 1) are both that lemma.

## 2. One rung up: Wieferich bases and dial p²

A Wieferich base of p is an a with p ∣ q(a) (equivalently a^(p−1) ≡ 1 mod p²). If q(a) = p·x and q(b) = p·y, then q(ab) = (p·x) ∘ₚ (p·y) = p·(x ∘ₚ² y), a multiple of p again (`wieferich_bases_closed_under_product`, using page 7.4.6's multiples-raise-the-dial). On those bases a^(p−1) = 1 + p²·r(a), and r(ab) = r(a) ∘ₚ² r(b) (`second_quotient_composes_on_dial_squared`).

So the tower 1 + pℤ ⊃ 1 + p²ℤ ⊃ … is a tower of dials p, p², …, each the multiples of the one before. Which primes are themselves Wieferich bases of 2 (1093 and 3511 are the only ones known) is a famous open question this page does not touch.

## 3. Witt vectors of length two: the one-units are dial p

A Witt vector of length two (`WittVectorLengthTwo`) is a pair (x₀, x₁). Its ghost component is w₁ = x₀ᵖ + p·x₁ (`ghostOne`), and Witt's product is the one that makes the ghost multiply:

(x₀, x₁)·(y₀, y₁) = (x₀y₀, x₀ᵖ·y₁ + y₀ᵖ·x₁ + p·x₁·y₁)

(`wittProduct`, `ghost_one_of_product_eq_product_of_ghosts`). Two vectors with the same first coordinate and the same ghost are the same (`witt_vector_eq_of_ghosts_eq`). Then:

- the one-units multiply as dial p: (1, x)·(1, y) = (1, x ∘ₚ y) (`one_unit_product_eq_composition_on_dial`), and the ghost of (1, x) is the slope 1 + p·x (`ghost_one_of_one_unit_eq_slope`);
- the Teichmüller digits (a, 0) multiply alone (`teichmuller_product`);
- the Fermat quotient is a one-unit's coordinate: (1, q(a))·(1, q(b)) = (1, q(ab)), with ghost a^(p−1) (`fermat_quotient_one_unit_product`);
- the whole number a, as a Witt vector, is (a, −a·q(a)): its ghost aᵖ + p·(−a·q(a)) is a (`ghost_one_of_number_with_minus_number_times_fermat_quotient`, on the integers).

In the dial's words, the slope 1 + p·x that page 7.4.5 built from the operation is the ghost component of a one-unit, and the operation itself is the one-units' product.

## 4. Where the dial stops: the Witt carry

The Witt sum (x₀, x₁) + (y₀, y₁) has first coordinate x₀ + y₀ and must subtract the carry ((x₀ + y₀)ᵖ − x₀ᵖ − y₀ᵖ)/p from the second. That carry is a whole number for every x₀, y₀ because p is prime (`witt_carry_divisible_by_prime`): it is the freshman's dream in two variables, read off the repo's little Fermat three times. The repo's one-variable form (1 + x)ᵖ ≡ 1 + xᵖ is `CircleOp.Cube.frobenius` (page 7.3.1; proof golf [9.2.5.3.1](../../9__reviews/9_2_5__proof-moves/9_2_5_3__proof-golf/9_2_5_3_1__fermat/README.md) rewrote it with the turn); this is not a second proof of it. At 4 the carry breaks (`witt_carry_not_divisible_at_four`), and check 8 finds a break at every composite below 40.

So the one-units, the dial part, work on any dial k; the moment you want to add, k has to be prime. That is the precise sense in which the dial is the multiplicative half of the p-adic numbers.

## The journey

- **The hypothesis on page 7.4.5 was the first target.** It said "joining the two is left for later". The repo's little Fermat (P0646) is stated mod p for integers, and the quickest join turned out not to go through it but through Fermat by necklaces, which is stated as a divisibility of whole numbers, plus Euclid. One subtraction (aᵖ − a = a·(a^(p−1) − 1)) needed care on whole numbers; it went through the power p = (p − 1) + 1.
- **The dial-p² step came free.** We expected to need a new lemma for Wieferich closure; page 7.4.6's multiples-raise-the-dial did it in one line.
- **The Witt product was written first, the dial was found in it.** Setting x₀ = y₀ = 1 in Witt's product formula gives x₁ + y₁ + p·x₁·y₁, which is ∘ₚ letter for letter. That was the point of the avenue, and it held.
- **The carry was a duplicate risk.** The first draft proved p ∣ (x + y)ᵖ − xᵖ − yᵖ as a new fact. The proof index has the freshman's dream already (P0381), in one variable. The two-variable form is a different statement, so it stays, but it is now read straight off little Fermat and its doc comment points at the one-variable proof.

## Open leads (future work)

- **Kummer meeting Artin–Schreier** (avenue 4 of the same review). Page 7.4.5's dial 2 squares slopes: a ∘₂ a = 2(a² + a). The Sekiguchi–Oort–Suwa family interpolates between the Kummer equation (taking p-th roots of a slope, the multiplicative side shown here) and the Artin–Schreier equation xᵖ − x = c (the additive side, where the carry lives). The dial λ = p·(something) is their parameter. What it would take: the length-two Witt sum in Lean (section 4 gives its carry), then the family's group law at p = 2 as a dial.
- **Witt vectors of any length.** The ghost map and its multiplicativity for length n need the carry polynomials of every length; the repo has none of them. The one-units at length n should be the tower of dials p, p², …, pⁿ⁻¹ from section 2.
- **A dial reading of the p-adic logarithm.** p·q(a) is the first term of the p-adic logarithm of a^(p−1) = 1 + p·q(a). Page [7.4.2.1](../7_4_2__elliptic/7_4_2_1__tate-uniformisation/README.md) has the formal logarithm of the dial; joining it to the Fermat quotient would tie this branch to the Tate pages.

## Moves and fields

Uses the slopes-multiply fact for numbers `CircleOp.circK_lift` (the move's numbers form; through page 7.4.5's `power_quotient_composes_on_dial`), Fermat by necklaces `Moves.ProofGolf.Necklaces.fermat_by_necklaces`, little Fermat `Moves.ProofGolf.Fermat.little_fermat`, Euclid's lemma `CircleOp.Cube.euclid`, and page 7.4.6's `multiples_of_dial_compose_on_dial_squared`. No new moves or fields. `fermatQuotient`, `WittVectorLengthTwo`, `ghostOne` and `wittProduct` are local definitions in the page's namespace. None reaches real numbers.

## Assumptions

- Whole numbers (`Nat`) only, except the integer coordinate −a·q(a) and the carry divisibility, which are on `Int`. No fractions, real numbers or Mathlib.
- The Witt vectors here have whole-number coordinates and only the product is defined; the Witt sum is described, not built. Uniqueness is proved only for vectors sharing x₀ (dividing by p needs p > 0, which is a hypothesis).
- The carry fails at every composite below 40 by search (check 8); Lean proves the failure only at 4.
- Wieferich bases: closure is proved; nothing is claimed about which primes are Wieferich primes.

## Known vs new

| Claim | Status |
|---|---|
| a^(p−1) = 1 + p·q(a); q(ab) ≡ q(a) + q(b) mod p | known (Fermat; Eisenstein 1850) |
| q(ab) = q(a) ∘ₚ q(b) exactly, for every prime | known in substance; the exact dial form is a reframing (page 7.4.5) |
| Wieferich bases closed under multiplying; the second quotient on dial p² | known (the filtration 1 + p²ℤ); the dial-p² form is a reframing |
| Ghost map multiplicative for Witt's length-two product; one-units (1, x) multiply as x + y + p·x·y | known (Witt 1936; Serre, *Local Fields*, chapter II.6; Hazewinkel's survey) |
| The integer a has Witt coordinates (a, −a·q(a)) up to the Teichmüller part | known (the Teichmüller expansion); the Fermat-quotient form is elementary |
| The carry ((x + y)ᵖ − xᵖ − yᵖ)/p is whole exactly for primes | known (freshman's dream; its failure for composites is elementary) |

Sources: G. Eisenstein, Bericht Akad. Wiss. Berlin 1850, 36–42; E. Witt, "Zyklische Körper und Algebren der Charakteristik p vom Grad pⁿ", *J. reine angew. Math.* 176 (1936) 126–140; J.-P. Serre, *Local Fields* (Springer 1979), chapter II.6; M. Hazewinkel, "Witt vectors. Part 1", *Handbook of Algebra* 6 (2009), arXiv 0804.3888; T. Sekiguchi, F. Oort, N. Suwa, "On the deformation of Artin–Schreier to Kummer", *Ann. Sci. ÉNS* 22 (1989) 345–375.

## Checks

[`checks_output.txt`](checks_output.txt), 8 of 8: a^(p−1) = 1 + p·q(a) for primes below 60 (1), q(ab) = q(a) ∘ₚ q(b) exactly (2), Wieferich bases closed under product with the first few listed (3), the second quotient on dial p² (4), the ghost is multiplicative and determines the vector given x₀ (5), one-units multiply as dial p (6), the whole number's Witt coordinate −a·q(a) (7), the carry whole for primes below 60 and broken for every composite below 40 (8).
