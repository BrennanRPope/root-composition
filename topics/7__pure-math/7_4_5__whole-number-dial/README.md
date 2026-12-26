# The whole-number dial: where k can't be divided by, the dial carries content

**Tree [7.4.5-W](../../../docs/TREE.md)** · working · 7 Pure-math branches › 7.4 Numbers and primes

> **Names:** some words on this page (prime, atom, slope) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** what the operation a ∘ₖ b = a + b + k·ab does on the whole numbers 0, 1, 2, …, where k can't be divided by. Status: working; the Lean file compiles with standard axioms only (built in a cloud session on Dec 16, 2026; CI builds it on the branch). Parent: [7.4 Numbers and primes](../README.md). Lean: [`Lean_7_4_5__WholeNumberDial.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_7_4_5__WholeNumberDial.lean).

Started Dec 16, 2026, with the maintainer's approval "Start on item 1", the first recommendation of the generalist review of that morning: a page and a small Lean file on the whole-number dial.

Checks: [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), **11 of 11 pass** in about 5 seconds (plain Python, whole numbers only). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/). Colour key: **green = built and checked here, orange = known (Hilbert's example), red = where unique splitting fails.**

## The answer first

Over fractions every nonzero dial is dial 1 in other units (claim C03), because the change of units a ↦ k·a can be undone by dividing by k. Over whole numbers it can't, and the dial stops being a choice of units:

1. **To first order the operation is addition.** a ∘ₖ b leaves the same remainder mod k as a + b. One level down, in slopes, the corner term k·ab first shows up mod k².
2. **Splitting into unsplittable pieces is unique on dials 0, 1 and 2, and on no dial from 3 up.** One shape decides it: on dials 1 and 2 every divisor of a slope 1 + k·n is again a slope; on every dial k ≥ 3 the number k − 1 divides the slope (k − 1)² and is not itself a slope. Proved in Lean for every k in one statement.
3. **The Fermat quotient lands on dial p exactly.** If a^(p−1) = 1 + p·q(a), then q(ab) = q(a) ∘ₚ q(b), with nothing left over; reading it mod p gives Eisenstein's rule q(ab) ≡ q(a) + q(b) (1850).

All three are known mathematics in other words (arithmetical congruence monoids; the Fermat quotient). What the operation adds is the reading: the dial is a number you can't divide by, and that is exactly where it carries content. One correction to the review that started this page: it said unique splitting holds "only at dials 1 and 2"; dial 0 (plain adding) splits uniquely too.

## The picture

![The slopes 1 + k·n on dials 1 to 4, with the divisors of one slope circled: on dials 1 and 2 every divisor is a slope; on dials 3 and 4 a divisor falls outside](figures/slopes_and_divisors.png)

Lift each whole number a on dial k to its slope 1 + k·a (green dots). Composing on the dial is multiplying slopes, so splitting a on the dial is the same as factoring its slope into slopes. On dial 1 every number from 1 up is a slope, so this is ordinary factoring. On dial 2 the slopes are the odd numbers, and a divisor of an odd number is odd. On dial 4 the slope 9 has the divisor 3, which is not 1 mod 4: the slopes have lost a piece of their factoring, and that missing piece is what lets one slope factor two ways (Hilbert's 441 = 9·49 = 21·21).

![Smallest value that splits two ways, dials 0 to 12: none on dials 0, 1, 2; one on every dial from 3 up](figures/two_way_values.png)

The bars are the smallest value on each dial that splits into unsplittable pieces two different ways, found by search. The black ticks mark the value the one-identity witness below gives on each dial: not the smallest, but it is one formula for every dial, so it proves the failure everywhere at once.

## 1. The dial is addition mod k

a ∘ₖ b = a + b + k·ab, and k·ab is a multiple of k, so (a ∘ₖ b) mod k = (a + b) mod k (`composition_mod_dial_eq_sum_mod_dial`). In slopes, (1 + k·a)(1 + k·b) = 1 + k·(a + b) + k²·ab, so the product and the slope of the plain sum agree mod k² (`slope_of_composition_mod_dial_squared_eq_slope_of_sum`). This is the first step of the standard tower 1 + kℤ ⊃ 1 + k²ℤ ⊃ …; the operation is the exact law that addition approximates at the bottom of it.

## 2. Unique splitting: dials 0, 1, 2 against every dial from 3 up

**Words.** On dial k, b divides v if b ∘ₖ c = v for some c; v is unsplittable (an atom) if v ≠ 0 and every splitting v = b ∘ₖ c has a part 0; v is prime if whenever it divides a composition it divides one of the parts. These are the standard words for the monoid (ℕ, ∘ₖ), whose identity is 0. Unique splitting into atoms is the same as every atom being prime (standard for a cancellative monoid where every value splits into atoms; that equivalence is not formalised here, so the Lean statement is the atoms-are-prime form).

**The theorem** (`every_irreducible_is_prime_on_dial_iff_le_two`): every atom on dial k is prime exactly when k ≤ 2.

**Dials from 3 up, one identity for all.** Write k = n + 3. Then

  (n + 1) ∘ₖ (4n + 8) = (2n + 3) ∘ₖ (2n + 3)

for every n (`two_splittings_on_dial`); in slopes it says (k − 1)²·(2k − 1)² = ((k − 1)(2k − 1))². At k = 4 it is 2 ∘₄ 12 = 5 ∘₄ 5 = 110, Hilbert's 441 = 9·49 = 21·21. The value n + 1 = k − 2 is below k + 2, the smallest value that splits at all (1 ∘ₖ 1), so it is an atom. It divides the right side, but it does not divide 2n + 3 on the dial (n + 1 + (n + 3)(n + 1)c is never 2n + 3). So it is an atom that is not prime (`irreducible_not_prime_on_dial`), and splitting is not unique on any dial k ≥ 3. No case split, no search, no Dirichlet.

**Dials 1 and 2, one argument for both.** The shape is that the slopes are closed under divisors (`slopes_closed_under_divisors_iff`: true exactly for k ≤ 2). Given that, the slope of an atom v is a prime number: a divisor d of 1 + k·v is a slope 1 + k·j, its cofactor is a slope 1 + k·i, so v = j ∘ₖ i, and one of j, i is 0. A prime number that divides a product of slopes divides one of them (Euclid), and closure under divisors brings the quotient back to the dial. So every atom is prime (`irreducible_is_prime_of_slopes_closed`). The slopes-multiply move does the lifting and the dial cancels on the way down (k ≥ 1: equal slopes give equal elements).

**Dial 0, its own two lines.** On dial 0 every slope is 1, so the lift can't see the element; this is the change of shape page 0.7 names. Dial 0 is plain adding, its only atom is 1, and 1 divides every nonzero value, so it is prime (`irreducible_is_prime_on_dial_zero`).

**How badly it fails (known bound, checked here).** On dials 3, 4 and 6 the splittings of a value can differ but always have the same number of pieces; on dial 5 they need not (259 = 1 ∘₅ 1 ∘₅ 1 ∘₅ 1 = 3 ∘₅ 16, slopes 6⁴ = 16·81). This is the known result that these monoids have one length per value when φ(k) ≤ 2 (Banister, Chaika, Chapman and Meyerson 2007). Behind it is Halter-Koch's theorem (1991) that the monoid 1 + kℕ under multiplying is a Krull monoid whose divisor theory is the free monoid on the primes not dividing k; its class group is the unit group mod k. Read on the dial: **the structure of splitting on dial k depends on k only through the units mod k.** Shown by hand here, not checked: dials 3 and 4 give the same monoid up to relabelling (both have class group of order 2, and Dirichlet puts infinitely many primes in each class); we did not build that relabelling.

## 3. The Fermat quotient lands on dial p

For a prime p and a not divisible by p, Fermat's little theorem gives a whole number q(a) with a^(p−1) = 1 + p·q(a): q(a) is the element whose slope on dial p is a^(p−1). Since (ab)^(p−1) = a^(p−1)·b^(p−1) and slopes multiply, q(ab) = q(a) ∘ₚ q(b) exactly (`fermat_quotient_composes_on_dial`). Mod p the corner term drops and this is Eisenstein's logarithm rule q(ab) ≡ q(a) + q(b) (`fermat_quotient_mod_eq_sum_mod`). The Lean here takes the existence of q(a) as a hypothesis (the rule is the general `power_quotient_composes_on_dial`, for any dial and any power); page [7.4.7](../7_4_7__fermat-quotient-witt/README.md) discharges it for every prime from the repo's own Fermat by necklaces (`fermat_quotient_composes_on_dial_of_prime`), climbs to dial p², and finds dial p inside the Witt vectors.

## 4. Dial 2 squares slopes

a ∘₂ a = 2(a² + a), the slope form of (1 + 2a)² = 1 + 4(a² + a) (`self_composition_on_dial_two`, `slope_square_on_dial_two`). Taking a square root of a slope on dial 2 means solving a² + a = c for the element: the smallest case of the Kummer–Artin–Schreier family (Sekiguchi, Oort and Suwa 1989), which is item 4 of the same review and future work here.

## The journey

- **The review's claim, checked.** Hilbert's example and "every arithmetical congruence monoid except 1 mod 1 and 1 mod 2 has non-unique factorisation" are in the survey literature (arXiv 1606.00376 states it). That covers dials 1 and up. Dial 0 is not a congruence monoid of multiplying at all (its slopes are all 1), and checking it by hand showed it splits uniquely: the review's "only at dials 1 and 2" missed it.
- **The first plan was case by case, and we dropped it.** The obvious route for "fails on every dial from 3 up" is to find, for each k, a prime that is not 1 mod k (Dirichlet) and build Hilbert-style examples. That needs Dirichlet's theorem and splits by residue. The one identity above needs neither: k − 1 is never 1 mod k for k ≥ 3, and (k − 1)² always is.
- **A miss in our own check.** The first version of check 3 said the three pieces n + 1, 2n + 3 and 4n + 8 are all atoms, which would make the identity two splittings into atoms on every dial. It failed: on dial 5, 2n + 3 = 7 = 1 ∘₅ 1 (slope 36 = 6·6), and on dial 8, 4n + 8 = 28 splits (slope 225 = 9·25). The argument never needed those two pieces to be atoms, only n + 1, so the theorem stands; the check now tests what the proof uses and reports the exceptions.
- **The bound is not ours.** Seeing that dials 3, 4 and 6 behave alike led to the class-group reading in section 2; it is Halter-Koch's and the Chapman school's, credited above.

## Open leads (future work)

- **The transfer principle** (review item 2): state, for every dial at once, which results move between dials by the change of units (anywhere k can be divided by) and which can't. This page is the first instance of the "can't" side.
- **Join the Fermat quotient to the repo's own little Fermat theorem:** done on page [7.4.7](../7_4_7__fermat-quotient-witt/README.md) (Dec 17, 2026).
- **The relabelling between dials 3 and 4,** built explicitly rather than read off the class group. Page [7.4.6](../7_4_6__congruence-monoids/README.md) proves the other half: no dial from 0 to 2 relabels to any dial from 3 up.

## Moves and fields

Uses the slopes-multiply move in its numbers form, `CircleOp.slope_of_circK_equal_product_of_slopes` (page 9.2.5) and Euclid's lemma `CircleOp.Cube.euclid` (page 7.3.1). No new moves or fields; the words DividesOnDial, IsIrreducibleOnDial and IsPrimeOnDial are local definitions in the page's namespace, and the shape SlopesClosedUnderDivisors is a definition there too. None reaches real numbers.

## Assumptions

- Whole numbers (`Nat`) only; no fractions, real numbers or Mathlib.
- The Lean proves "every atom is prime" for k ≤ 2 and "some atom is not prime" for k ≥ 3. That this is the same as unique factorisation (for a cancellative monoid where every element splits into atoms) is standard and not formalised.
- Section 3 takes the existence of the Fermat quotient (Fermat's little theorem) as a hypothesis here; page 7.4.7 proves it for every prime.
- The class-group reading and the relabelling of dials 3 and 4 are shown by hand from the cited theorems, not proved or checked here. The one-length bound for dials 3, 4, 6 and its failure on dial 5 are checked numerically below 4000 only (check 8).

## Known vs new

| Claim | Status |
|---|---|
| Dial k is addition mod k; slopes agree mod k² | known (the unit filtration 1 + kℤ ⊃ 1 + k²ℤ) |
| Unique factorisation in 1 + kℕ exactly for k ≤ 2; Hilbert's 441 | known (Hilbert's example; Banister, Chaika, Chapman, Meyerson 2007; Baginski and Chapman 2014; arXiv 1606.00376) |
| Dial 0 (plain adding) splits uniquely | known and elementary; the review's "only at dials 1 and 2" missed it |
| One identity (n + 1) ∘ (4n + 8) = (2n + 3) ∘ (2n + 3) witnessing failure on every dial ≥ 3 | reframing; we did not find this form in the sources above, but it is elementary and may well be in print |
| Divisor-closed slopes as the deciding shape | reframing of the standard "divisor-closed submonoid" condition |
| One length per value when φ(k) ≤ 2; Krull monoid with divisor theory on primes not dividing k | known (Banister et al. 2007; Halter-Koch 1991; Geroldinger and Halter-Koch 2006) |
| Fermat quotient: q(ab) = q(a) ∘ₚ q(b) exactly; mod p, q(ab) ≡ q(a) + q(b) | known (Eisenstein 1850); the exact dial form is a one-line reframing |

Sources: F. Halter-Koch, "Arithmetical semigroups defined by congruences", *Semigroup Forum* 42 (1991); M. Banister, J. Chaika, S. T. Chapman, W. Meyerson, "On the arithmetic of arithmetical congruence monoids", *Colloq. Math.* 108 (2007) 105–118; P. Baginski, S. T. Chapman, "Arithmetic congruence monoids: a survey", in *Combinatorial and Additive Number Theory*, Springer Proc. Math. Stat. 101 (2014) 15–38; A. Geroldinger, F. Halter-Koch, *Non-Unique Factorizations* (Chapman & Hall/CRC 2006); arXiv 1606.00376 (periodicity of irreducibles in ACMs); arXiv 2210.01224 (factorisation invariants of ACMs, Theorem 2.2 restates Halter-Koch's result); G. Eisenstein, Bericht Akad. Wiss. Berlin 1850, 36–42.

## Checks

[`checks_output.txt`](checks_output.txt), 11 of 11: addition mod k (1), unique splitting by brute force on dials 0 to 2 and failure on dials 3 to 40 (2a, 2b), the witness identity and the atom n + 1 (3a, 3b, which also lists the two small dials where the other pieces split), divisor closure (4a, 4b), Hilbert's example with exactly two splittings of 110 (5), the Fermat quotient on dial p for primes below 60 (6), dial 2 squares (7), the one-length bound (8).
