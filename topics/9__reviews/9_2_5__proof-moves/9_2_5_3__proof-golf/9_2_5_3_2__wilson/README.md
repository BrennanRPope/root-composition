# Proof golf, hole three: Wilson's theorem (Dec 11, 2026)

**Tree [9.2.5.3.2-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_2__GolfWilson.lean`

## What this is

The third hole of proof golf: Wilson's theorem, (p − 1)! ≡ −1 (mod p) for a prime p, rewritten in moves and drawn.
The repo already proved it on the (p−1)-cube (`CircleOp.Cube.wilson`, page 7.3.1), and this page put the moves version
beside it. Since Dec 18, 2026 there is one proof (Brennan's one-proof-per-fact rule, Dec 14: "I don't want to have two
different ways to prove the same thing"): the cube page's `wilson`, `wilson_iff` and `alt_layer` keep their names and
statements, sit at the end of this page's Lean file and follow from `wilson_in_moves` and `alt_layer_by_turn`. The old
cube proof is in the git history; its line counts below are kept as the record. It gives the turn move from hole two its second use. Status: working.
Parent: [9.2.5.3 Proof golf](../README.md); previous hole: [9.2.5.3.1 Fermat](../9_2_5_3_1__fermat/README.md); next: [9.2.5.3.3 Chinese remainder](../9_2_5_3_3__crt/README.md). Lean:
[`Lean_9_2_5_3_2__GolfWilson.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_2__GolfWilson.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 11, 2026.* Brennan, on a call: "Yeah, let's do Wilson first."

**The result.** 16 top-level lines against 47 for the cube proof (Wilson 9 against 30, the alternating layers 7 against 17); the short version cites moves proved separately and the cube proof is self-contained, so this is not a like-for-like length comparison,
with no new move: the turn move (yield prime divides binomial coefficient) does the work it did for Fermat, so it now has 2 uses.

![Wilson's theorem by the turn, p = 7](figures/wilson_turn.png)

*Left, the turn: the 7-cube's middle layers come in groups of 7, and each is the sum of two neighbouring layers of
the 6-cube, so mod 7 those alternate +1, −1, +1, ... Right, the tally: 6! = 720 is a signed sum over the 6-cube's
corner layers. Mod 7 every layer gives 1 except the last, which gives 0, so 720 is six 1s, and 6 is −1 mod 7.*

## The proof in moves

For a prime p = q + 1:

1. **count the orderings**: (p − 1)! is the (p−1)-th difference of x^(p−1), a signed sum over the (p−1)-cube's corner
   layers (`S_pow`, page 7.3.1, kept as it is).
2. **yield prime divides binomial coefficient** (the turn, 2nd use): the p-cube's layer k + 1 is two neighbouring (p−1)-cube layers added,
   and it comes in groups of p. So each (p−1)-cube layer is minus the one before, and with its sign each reads 1
   (`alt_layer_by_turn`).
3. **Fermat, unit form**: each power (p − 1 − k)^(p−1) is 1 mod p (`fermat_unit`, page 7.3.1). The last corner's power
   is 0.
4. **tally**: p − 1 ones and a zero is p − 1, which is −1.

```lean
theorem wilson_in_moves {q : Nat} (hp : IsPrime (q + 1)) : MEq (q + 1) (fact q) (-1) := by
  have hq : q ≠ 0 := by have := hp.1; omega
  have hS := S_pow q q (Nat.le_refl q) (q : Int)
  simp only [ite_true] at hS
  rw [← hS, S, bsum, Int.sub_self, Int.zero_pow hq, Int.mul_zero, Int.add_zero]
  refine MEq.trans (bsum_meq _ (fun _ => 1) q fun k hk => ?_) ⟨1, by rw [bsum_one]; push_cast; omega⟩
  have h := MEq.mul (alt_layer_by_turn hp k (by omega))
    (fermat_unit hp (q - k) fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)
  rw [Nat.add_sub_cancel, Int.ofNat_sub (by omega)] at h
  simpa [Int.mul_assoc] using h
```

## The scorecard

| Piece | Moves version | Lines | Cube proof (7.3.1) | Lines |
|---|---|---|---|---|
| main proof | `wilson_in_moves` | **9** | `wilson` | **30** |
| layers alternate | `alt_layer_by_turn` (the turn) | 7 | `alt_layer` | 17 |
| **total** | | **16** | | **47** |

Lines are the proof lines under each statement, comments and blank lines left out. The counting of orderings
(`S_pow`), Fermat's unit form, the absorption identity and the sum helpers are shared and not counted on either side.

## The journey

1. **Is it already here?** Yes: the proof index lists Wilson and its converse in the cube proofs, plus a Mathlib port.
   So this hole is a rewrite.
2. **Where would the turn come in?** The cube proof's alternating-layer step went through "p divides the middle
   layers", which is exactly what the turn move gives. Swapping it in and stating the step for p = q + 1 from the
   start dropped the bookkeeping: 7 lines against 17.
3. **The main proof.** Same route as the cube proof (count orderings, each term is 1, the last is 0), but with the
   last corner cleared in one rewrite and the terms matched in one `bsum_meq` step: 9 lines against 30.
4. **What didn't change.** Counting the orderings as a difference (`S_pow`) is untouched; it is the long piece under
   both versions. The classic pairing proof (each unit times its inverse is 1, only 1 and −1 are their own inverse)
   would need inverses mod p, which the moves don't have; not tried.

## Moves used

No new candidate. The turn move, **yield prime divides binomial coefficient**, has 2 uses now (Fermat's cube fact and these layers).
Moves version: 1.0 + yield prime divides binomial coefficient.

## Assumptions

- p is prime (`IsPrime` from page 7.3.1), written p = q + 1. Congruence is `MEq p x y`: p divides x − y in the
  integers.
- The proof leans on `S_pow`, `fermat_unit`, `bsum_meq`, `bsum_one` (page 7.3.1) and `yield_prime_divides_binomial_coefficient` (page
  9.2.5.3.1), all proved in core Lean.
- Nothing is checked only numerically; the examples (4! + 1 = 25, 6! + 1 = 721 = 7·103) are decided by Lean.

## Known vs new

| Claim | Status |
|---|---|
| Wilson's theorem, (p − 1)! ≡ −1 (mod p) | known (stated by Waring 1770 for Wilson; proved by Lagrange 1771) |
| (p−1)! as the (p−1)-th difference of x^(p−1), and C(p−1,k) ≡ (−1)ᵏ (mod p) | known (textbook) |
| Reading the alternating layers through the turn move | reframing (ours) |

No new mathematics: a known proof in our language, the third hole of golf.
