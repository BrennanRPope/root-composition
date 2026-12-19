# Proof golf: the loops move (Dec 11, 2026)

**Tree [9.2.5.3.5-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_5__Loops.lean`

## What this is

A new candidate move, **yield period divides size** (first named yield loops; renamed on review, Dec 11, for a precise name), and Euler's theorem proved again with it. A step that keeps a set of places,
brings every place back after d steps and none sooner, cuts the set into loops of d places, so d divides the size of
the set. It is the general "groups" idea that hole five pointed at. Status: working. Parent:
[9.2.5.3 Proof golf](../README.md); previous hole: [9.2.5.3.4 Euler's theorem](../9_2_5_3_4__euler/README.md). Lean:
[`Lean_9_2_5_3_5__Loops.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_5__Loops.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 11, 2026.* After hole five, loops were built as a move.

**The result.** The move is built and works: Euler's theorem by loops is proved, globally, with no cases. It is
**longer** than the reshuffle proof: about 105 lines against 38, because the loops move itself takes 61. It does not
give groups of p its general form in Lean: the prime case of loops is a different proof of Fermat (the necklace proof),
not the groups of p step, and that was not built. So **no candidate is promoted**. One thing went the other way:
Euler by loops is the second real use of **yield minimum witness** (the first was the prime factor in hole one).

![Times a cuts the coprime places into equal loops](figures/loops.png)

*Times 3 on the 10-turn is one loop of 4, and 4 divides φ(10) = 4. Times 9 is two loops of 2 (1 ↔ 9, 3 ↔ 7), and 2
divides 4. Times 2 on the 7-turn is two loops of 3 (1 → 2 → 4, 3 → 6 → 5), and 3 divides φ(7) = 6. In each, the loop
length d is the first power with a^d ≡ 1, so a^φ = (a^d)^(φ/d) ≡ 1.*

## The move

```lean
theorem yield_period_divides_size {α : Type} [DecidableEq α] {g : α → α} {d : Nat} (hd : 0 < d) : ∀ N (S : List α), S.length ≤ N → S.Nodup →
    (∀ x ∈ S, g x ∈ S) → (∀ x ∈ S, walk g d x = x) → (∀ x ∈ S, ∀ k, 0 < k → k < d → walk g k x ≠ x) →
    d ∣ S.length
```

`walk g k x` is k steps of g from x. The proof takes the first place x, lays out its loop x, g x, …, walk g (d−1) x
(no repeats, because nothing comes back early), and sets the rest of S aside. Nothing outside the loop steps into it
(if g y is on the loop, so is y, d − 1 steps further on), so the rest is kept by g too, and it has d fewer places.
Repeat. Turn reading: a turn with no early return splits its places into equal loops. SQL reading: `GROUP BY` the loop
a row is on, and every group has d rows.

## Euler's theorem by loops

For 0 < n and a sharing no factor with n:

1. **meet** (pigeonhole): n + 1 powers of a sit on n places, so two meet, a^i ≡ a^j with i < j; cancel a^i, and
   a^(j−i) ≡ 1.
2. **yield minimum witness** (candidate, second use): take the first d > 0 with a^d ≡ 1.
3. **yield period divides size** (new candidate): times a keeps the coprime places (`shuffle`, from hole five), brings each back
   after d steps (a^d·x ≡ x), and none sooner (a^k·x ≡ x would cancel to a^k ≡ 1 with k < d). So d divides φ(n).
4. **climb**: a^φ(n) = (a^d)^(φ(n)/d) ≡ 1.

## The scorecard

| Piece | Lines |
|---|---|
| `yield_period_divides_size` (the new move) | 48 |
| `walk`, `walk_add`, `walk_mod` (k steps of g) | 13 |
| `cancel`, `walk_times` | 11 |
| `euler_by_loops` (the main proof) | 18 |
| `shuffle`, `mem_units` (reused from hole five) | 15 |
| **total** | **105** |
| Hole five, the reshuffle proof, for comparison | 38 |

Lines are proof lines under each statement, comments and blank lines left out. The loops proof is the longer one by a
wide margin. Most of the length is the move itself: core Lean has no orbits or sets with "take away", so the proof
builds each loop as a list and filters it out by hand.

## Is either candidate strong enough to promote?

- **yield period divides size**: no, at the time. It had one use, and that use made Euler's theorem longer, not shorter. *Later the
  same day:* its second use, Fermat by necklaces, is on [9.2.5.3.6](../9_2_5_3_6__necklaces/README.md). It would earn its keep
  with a second, different proof that needs it: Fermat by necklaces (rotate p beads; each loop has 1 or p beads), or
  the count of necklaces in general.
- **yield prime divides binomial coefficient**: no. Loops does not hand it a new use. Groups of p is a cancellation (k·N = p·M with
  0 < k < p gives p ∣ N); loops is a count. They meet only in the necklace proof, which is not built. It stays at 2
  uses, both resting on the same middle-layer fact.
- **yield minimum witness**: closer, not yet. Two uses now (a prime factor, the first power that comes back), in two different
  proofs. It is the well-ordering of the naturals, a classic step, but both uses are "take the smallest", and I'd
  like one more before calling it strong.

## Assumptions

- 0 < n (the n-step turn has places), and a and n share no factor (`Nat.Coprime a n`). The statement is in remainders:
  a^φ(n) mod n = 1 mod n. Hole five's `euler` covers n = 0 too, as an integer congruence.
- φ(n) is `totient n` from hole five. List facts (`List.perm_ext_iff_of_nodup`, `List.Nodup.length_le_of_subset`,
  `List.length_append`) and the coprimality lemmas are core Lean 4. `yield_minimum_witness` uses classical logic (proof by
  contradiction), the standard axioms only.
- Nothing is checked only numerically; the small examples are decided by Lean.

## Known vs new

| Claim | Status |
|---|---|
| Euler's theorem | known (Euler, 1763) |
| The orbit (loops) proof: the order of a divides φ(n) | known (Lagrange's theorem for a cyclic subgroup; the textbook group-theory proof, e.g. Hardy and Wright §6.3) |
| Equal loops of a step with no early return | known (orbits of a permutation of order d acting freely) |
| Reading it as loops on the n-turn, and naming yield period divides size | reframing (ours) |

No new mathematics: a second known proof in our language, and a measure of what the loops step costs in core Lean.
