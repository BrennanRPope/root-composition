# Proof golf, hole five: Euler's theorem (Dec 11, 2026)

**Tree [9.2.5.3.4-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_4__GolfEuler.lean`

## What this is

The fifth hole of proof golf: Euler's theorem. If a shares no factor with n, then a^φ(n) ≡ 1 (mod n), where φ(n)
counts the places on the n-step turn that share no factor with n. It is Fermat's little theorem for any n, not just
primes. The repo had φ(30) and φ(210) computed (page 6.1.1.14) but no proof of the theorem, so this is a first proof,
written in moves. Status: working. Parent: [9.2.5.3 Proof golf](../README.md); previous hole:
[9.2.5.3.3 Chinese remainder](../9_2_5_3_3__crt/README.md). Lean:
[`Lean_9_2_5_3_4__GolfEuler.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_4__GolfEuler.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 12, 2026 (move set 2.0, copies of existing Lean or Mathlib facts dropped on review):* the candidate yield fills was dropped as a copy (Mathlib's `Finset.eq_of_subset_of_card_le`); its lemma is now `perm_of_nodup_subset_of_length_le`, and the size check calls core Lean's `List.Nodup.length_le_of_subset`. See [MOVES-VS-MATHLIB.md](../../../../../docs/MOVES-VS-MATHLIB.md). The story below keeps the names it had when written.

*Dec 11, 2026.* The next hole: Euler's theorem.

**The result.** 38 lines in all, with the main proof 9, and one new candidate move, **yield fills**: a walk that
never lands on the same place twice, inside a set with as many places as it has steps, lands on every place. It is a
global proof, with no cases. The candidate **yield prime divides binomial coefficient** got no new use here, so it stays a candidate.

![Euler's theorem as a reshuffle, a = 3, n = 10](figures/euler_shuffle.png)

*Left: on the 10-step turn the places that share no factor with 10 are 1, 3, 7, 9, so φ(10) = 4. Times 3 they go
1 → 3 → 9 → 7 → 1: the same four places, reshuffled. Right: so their product is the same before and after,
189 both times. The after-product is also 3⁴ times the before-product, so 3⁴ · 189 ≡ 189 (mod 10), and since 189
shares no factor with 10 it cancels: 3⁴ = 81 ≡ 1 (mod 10).*

## The proof in moves

For a sharing no factor with n:

1. **shuffle**: multiplying by a keeps the coprime places coprime, and no two land together (if a·x ≡ a·y then n
   divides a·(x − y), and a shares nothing with n, so n divides x − y, which is less than n). With **yield fills**
   (new candidate), the image is a reshuffle of the coprime places (`shuffle`).
2. **multiply them all**: the product of the shuffled places is the product P of the places, and it is also a^φ(n)
   times P, mod n (`prod_shift`).
3. **cancel**: P shares no factor with n (`coprime_prod`), so a^φ(n) ≡ 1 (`euler`).

```lean
theorem euler {a n : Nat} (ha : Nat.Coprime a n) : MEq n ((a : Int) ^ totient n) 1 := by
  have h := congrArg (fun t : Nat => (t : Int)) ((prod_shift a n (units n)).symm.trans
    (congrArg (· % n) (shuffle ha).prod_nat))
  simp only [totient] at *
  push_cast at h
  have h3 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h)
  rw [show (a : Int) ^ (units n).length * ((units n).prod : Nat) - ((units n).prod : Nat)
    = ((units n).prod : Nat) * ((a : Int) ^ (units n).length - 1) by grind] at h3
  rw [Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at h3
  exact Int.ofNat_dvd_left.2 ((coprime_prod (units n) fun x hx => Nat.Coprime.symm (mem_units.1 hx).2).dvd_of_dvd_mul_left h3)
```

## The scorecard

| Piece | Lines |
|---|---|
| `yield_fills` (the new move) | 5 |
| `shuffle` (times a reshuffles the coprime places) | 14 |
| `prod_shift` (one a per place) | 5 |
| `coprime_prod`, `mem_units` | 5 |
| `euler` (the main proof) | 9 |
| **total** | **38** |

There is no earlier proof in the repo to compare with. Lines are proof lines under each statement, comments and blank
lines left out. Reshuffles, products of lists and the coprimality lemmas come from core Lean and aren't counted.
`shuffle` is the long piece: most of it is showing that no two places land together and that the image stays coprime.

## The journey

1. **Is it already here?** Only the values φ(30) = 8 and φ(210) = 48 (the wheels on page 6.1.1.14). No proof.
2. **Would groups of p help?** That was the hope: Euler is Fermat for any n, and groups of p did Fermat's middle
   layers. It doesn't fit. Groups of p needs a prime and a count k·N = p·M, and here n need not be prime and nothing
   is counted in groups. So **groups of p gets no new use** and stays a candidate at 2 uses, both resting on the same
   fact (p divides the cube's middle layers). Not enough to promote.
3. **The reshuffle.** The classic proof (Ivory, 1806, for primes; the same argument for any n) multiplies all the
   coprime places by a. The step that needs care is that nothing is lost: times a never lands two places together,
   and a walk with no repeats inside a set of the same size fills it. That pigeonhole step is the new candidate,
   **yield fills**, 5 lines from core Lean's list facts.
4. **The other picture, not built.** Times a moves the coprime places round in loops of the same length (on the 10-turn,
   one loop of 4). Equal loops would give Lagrange's proof, and that is the general "groups" move that groups of p is
   a special case of. It needs orbits, which the moves don't have yet.
   *Later the same day:* built as the candidate **yield loops** (now **yield period divides size**) on [9.2.5.3.5](../9_2_5_3_5__loops/README.md), with Euler
   proved again by loops. It works, and it is longer (about 105 lines against 38).
5. **Worth noting.** yield fills is the step the Chinese remainder picture wanted too (the walk on the 3 × 5 grid fills
   every cell before it repeats), so it may get a second use there.

## New candidate move

Recorded with a use count on the register (`Lean_9_2_5__MoveExamples.lean`); not promoted (promotion rule, Dec 10: never at
zero uses, and only once the move is strong enough).

- **yield fills** (`yield_fills`): a list with no repeats inside another with no repeats, at least as long, is a
  reshuffle of it. Turn reading: a walk that never lands twice, in a set of places as many as its steps, lands on every
  place. SQL reading: an `INSERT ... SELECT` with no duplicate keys into a table of the same size fills it. Uses: 1
  (`shuffle`).

## Assumptions

- a and n share no factor (`Nat.Coprime a n`). Congruence is `MEq n x y`: n divides x − y in the integers (page
  7.3.1). φ(n) is `totient n`, the number of 0 ≤ x < n with gcd(x, n) = 1 (so φ(1) = 1).
- List reshuffles (`List.perm_ext_iff_of_nodup`, `List.Perm.prod_nat`), `List.Nodup.length_le_of_subset` and the
  coprimality lemmas are proved in core Lean 4.
- Nothing is checked only numerically; the a = 3, n = 10 examples are decided by Lean.

## Known vs new

| Claim | Status |
|---|---|
| Euler's theorem, a^φ(n) ≡ 1 (mod n) | known (Euler, 1763) |
| The reshuffle proof (multiply all units by a) | known (Ivory, 1806, for primes; the textbook proof for any n, e.g. Hardy and Wright §6.1) |
| Reading it as a reshuffle on the n-step turn, and naming yield fills | reframing (ours) |

No new mathematics: a known proof in our language, and the repo's first proof of the theorem.
