# Proof golf: Bézout by the least (Dec 11, 2026)

**Tree [9.2.5.3.7-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_7__GolfBezout.lean`

## What this is

Bézout's identity proved in moves by the least move: of all the positive numbers a·x + b·y, take the least one, d.
Anything a and b make leaves remainder 0 when divided by d, because the remainder would be made too and smaller. So d
divides a and b, every common divisor divides d, and d is the gcd. Status: working. Parent:
[9.2.5.3 Proof golf](../README.md); the least move's first use: [primes](../README.md); its second:
[Euler by loops](../9_2_5_3_5__loops/README.md). Lean:
[`Lean_9_2_5_3_7__GolfBezout.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_7__GolfBezout.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

**Dec 18, 2026: the Lean proof is now Euclid's walk.** Under Brennan's one-proof-per-fact rule (Dec 14, 2026: "I don't
want to have two different ways to prove the same thing") and the no-choice bar (Dec 17, 2026), `bezout` keeps its name
and statement but now takes x and y from `WholeNumberFacts.bezout` (each remainder step of Euclid keeps the
combination) and puts the signs back with a·sign(a) = |a|. It rests on propext and Quot.sound only. The least-number
proof below decided "a and b make n" classically; it is the story of how the least move was promoted, and its Lean is
in the git history (commit 1eab66ab). `Makes` stays as the page's name for what a and b make. The least move keeps real
uses (Euler by loops, the zero crossing and the prime factor), so its promotion stands.

*Dec 11, 2026.* Brennan, picking the next hole: "Bézout".

**The result.** Proved, globally, for any whole numbers a and b that aren't both 0, with no cases on signs or sizes.
The main proof is 14 lines. It is the least move's third use, in a third unrelated proof, so the least move is now
**promoted** (move set 1.2).

![12x + 42y over a grid, and what 12 and 42 make on a line](figures/bezout.png)

*Left: 12x + 42y for x from −6 to 6 and y from −2 to 2. Every positive value (green) is a multiple of 6, and the least,
6 (gold), turns up at x = −3, y = 1. Right: the positive numbers 12 and 42 make up to 84 are exactly the multiples of
6. 42 is seven 6s with nothing left over; if anything were left over, that leftover would be made too and smaller than
6.*

## The proof in moves

For whole numbers a and b, not both 0:

1. **makes**: the numbers a·x + b·y (`Makes a b n`). |a| + |b| is one of them and positive, so there is one.
2. **yield minimum witness** (third use): the least positive one, d = a·x + b·y.
3. **divide**: any n = a·u + b·v, divided by d, leaves a remainder that is also made (its x and y are u − q·x and
   v − q·y) and smaller than d. So the remainder is 0, and d divides everything a and b make, a and b included.
4. **squeeze**: d divides a and b, so d divides gcd(a, b); gcd(a, b) divides a·x + b·y = d. So d = gcd(a, b)
   (`bezout`).

## The scorecard

| Piece | Lines |
|---|---|
| `bezout` (the main proof, Dec 11; since Dec 18 a 5-line wrapper of Euclid's walk) | 14 |
| `Makes` (what a and b make) | 1 |
| **total** | **15** |
| Core Lean's `Nat.extendedGcd_bezout` (used by hole four) | Euclid's algorithm run backwards, not counted |

Lines are proof lines under each statement, comments and blank lines left out. The least move itself is shared and
not counted.

## What it means for the candidates

- **yield minimum witness**: three uses now, in three unrelated proofs: a prime factor of n (the primes hole), the first power
  of a that comes back to 1 (Euler by loops, 9.2.5.3.5), and here the least number a and b make. It is SQL's MIN on a
  set that is only described, never listed. **Promoted** under Brennan's Dec 10 rule (a real proof uses it and it is
  strong enough; never at zero uses), as move-set version 1.2.

## The journey

1. **Is it already here?** Core Lean has Bézout for natural numbers (`Nat.extendedGcd_bezout`), proved by running
   Euclid's algorithm backwards, and hole four leans on it. The Eisenstein integers have their own Bézout on page
   6.5.1. Neither is the least proof, so this is a second proof, not a copy.
2. **Why the least.** Euclid's algorithm builds x and y step by step; the least proof never builds them, it only
   says the smallest made number exists and nothing smaller can be made. The whole case analysis of the algorithm goes
   away.
3. **The one input left out.** When a = b = 0 nothing positive is made and there is no least. The identity still
   holds there (0 = 0·0 + 0·0), but proving it would be a separate case, so the theorem takes a ≠ 0 or b ≠ 0 instead.

## Assumptions

- a and b are integers, not both 0 (`a ≠ 0 ∨ b ≠ 0`). The gcd is core Lean's `Int.gcd`, a natural number.
- `Int.emod_def`, `Int.emod_nonneg`, `Int.emod_lt_of_pos`, `Int.dvd_gcd` and `Int.mul_sign_self` are core Lean 4.
  The least move (`yield_minimum_witness`) is proved in the proof-golf file.
- Nothing is checked only numerically; the 12 and 42 examples are decided by Lean.

## Known vs new

| Claim | Status |
|---|---|
| Bézout's identity | known (Bachet, 1624, for coprime pairs; Bézout, 1779, for polynomials) |
| The well-ordering proof (least positive combination) | known (standard in textbooks) |
| Reading it as the least move on what a and b make | reframing (ours) |

No new mathematics: a known proof in our language, and the least move's third use.
