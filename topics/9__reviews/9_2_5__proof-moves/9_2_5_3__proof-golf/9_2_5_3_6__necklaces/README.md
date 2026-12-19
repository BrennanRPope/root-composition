# Proof golf: Fermat by necklaces (Dec 11, 2026)

**Tree [9.2.5.3.6-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_6__Necklaces.lean`

## What this is

Fermat's little theorem proved a second way in moves, by necklaces, as the second use of the loops move. Lay out
every string of p beads in a colours and spin them one bead at a time: the one-colour strings stay put, and every
other string comes round in a loop of exactly p. So p divides a^p − a. Status: working. Parent:
[9.2.5.3 Proof golf](../README.md); previous: [9.2.5.3.5 The loops move](../9_2_5_3_5__loops/README.md); the first
Fermat hole: [9.2.5.3.1](../9_2_5_3_1__fermat/README.md). Lean:
[`Lean_9_2_5_3_6__Necklaces.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_6__Necklaces.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 11, 2026.* The next hole: counting necklaces.

**The result.** Proved, globally, with no cases on p or a. It is the loops move's second use, in a proof that has
nothing to do with the first (Euler's theorem on numbers; here, strings of beads). It is long: 81 lines against 19 for
the turn proof of hole two, because core Lean has no ready list of "all strings" and most of the length is building it.
The picture shows what it means for groups of p: sorting the loops by how many black beads they hold splits each
middle layer C(p, k) into loops of p. That is the groups of p fact, seen as necklaces, but in the picture only; the
Lean proof doesn't derive it.

![All 32 strings of 5 beads in 2 colours, in loops](figures/necklaces.png)

*Each row is one loop: a spin moves a string one step along its row, and five spins bring it back. The two one-colour
strings don't move. The other 30 make 6 loops of 5, so 5 divides 2⁵ − 2 = 30. Sorted by black beads, the rows hold
C(5, 1) = 5, C(5, 2) = 10, C(5, 3) = 10, C(5, 4) = 5 strings: 1, 2, 2, 1 loops. Every middle layer of the 5-cube comes
in groups of 5.*

## The proof in moves

For p prime and any number of colours a:

1. **strings**: all strings of p beads in colours 0, …, a − 1, a^p of them, with no repeats (`strings`,
   `strings_length`, `strings_nodup`).
2. **spin**: the first bead goes to the back (`spin`). After p spins every string is back (`walk_spin`: k spins move
   the first k beads to the back).
3. **one colour**: a string that a spin doesn't move is one colour (`spin_fixed`); there are a of them.
4. **no early return**: if a string came back after k spins, 0 < k < p, it would come back after gcd(k, p) = 1 spin
   (`walk_gcd`), so it would be one colour.
5. **yield period divides size** (candidate, second use): the other strings fall into loops of p, so p divides a^p − a
   (`fermat_by_necklaces`).

## The scorecard

| Piece | Lines |
|---|---|
| `fermat_by_necklaces` (the main proof) | 38 |
| `strings`, `mem_strings`, `strings_nodup`, `strings_length` (all the strings) | 18 |
| `spin`, `spin_perm`, `walk_spin`, `spin_fixed` (the spin) | 20 |
| `walk_gcd` (back after i and j spins, so after gcd(i, j)) | 5 |
| **total** | **81** |
| Hole two, the turn proof (`prime_power_congruence` and its moves) | 19 |
| The cube proof (`fermat`, page 7.3.1) | 34 |

The loops move itself (61 lines with `walk`) is shared with Euler by loops and not counted here. Lines are proof lines
under each statement, comments and blank lines left out. Half the main proof is counting the one-colour strings; the
loops step itself is the short part.

## What it means for the candidates

- **yield period divides size**: two uses now, in two unrelated proofs (numbers under times a; strings under a spin), and the
  statement is general (any step on any set). Both proofs are longer than the ones they repeat. I think it is strong
  enough to promote, since it is a classic idea that two different proofs needed, and length is not the test
  (a known idea earns a move even when a proof with it is longer). **Promoted** the same evening, Dec 11, as
  move-set version 1.1, under the Dec 10 promotion rule (a real proof uses it, it is strong enough).
- **yield prime divides binomial coefficient**: still a candidate at 2 uses. The necklaces show where it comes from (each middle layer is
  made of loops of p), but tying the two in Lean needs the count of strings with k black beads to be C(p, k), which
  isn't built.

## The journey

1. **Is it already here?** The dial survey (page 1.1.4) counts aperiodic necklaces for lengths 1 to 3 and proves
   k² − k even and k³ − k divisible by 3 (`necklace_whole`) by algebra, not by spinning. No general necklace proof.
2. **Making loops general.** `yield_period_divides_size` was stated for places that are numbers. Strings are lists, so the move now
   takes any set whose items can be compared. Euler by loops still builds unchanged.
3. **The long part.** Core Lean has no list of all strings, so `strings` builds it one bead at a time, and its
   size and no-repeats are proved by hand. Then a one-colour string is the only kind a spin leaves alone.
4. **The prime step.** The return after gcd(k, p) spins is Euclid's algorithm run on the spins (`walk_gcd`). It is
   where p being prime is used, through the same coprimality lemma as groups of p.

## Assumptions

- p is prime (`IsPrime p`: at least 2, divisible only by 1 and itself). a is any natural number of colours, including
  0 and 1. The statement is p ∣ a^p − a in the naturals (a^p ≥ a, so the subtraction is exact).
- List facts (`List.perm_ext_iff_of_nodup`, `List.pairwise_flatMap`, `List.length_eq_countP_add_countP`) and
  `Nat.gcd.induction` are core Lean 4.
- Nothing is checked only numerically; the 2-colour, 3-bead examples are decided by Lean.

## Known vs new

| Claim | Status |
|---|---|
| Fermat's little theorem | known (Fermat, 1640; Euler's proof, 1736) |
| The necklace proof | known (Petersen 1872; Golomb, "Combinatorial proof of Fermat's 'little' theorem", Amer. Math. Monthly 63 (1956)) |
| p divides C(p, k) because the layer splits into loops of p | known (the same counting) |
| Reading it as loops of spins, through yield period divides size | reframing (ours) |

No new mathematics: a known proof in our language, and the loops move's second use.
