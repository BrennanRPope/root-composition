# Proof golf, hole two: Fermat's little theorem (Dec 11, 2026)

**Tree [9.2.5.3.1-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_1__GolfFermat.lean` · names: [collisions](../../../../../docs/NAMING-COLLISIONS.md)

## What this is

The second hole of proof golf: Fermat's little theorem, aᵖ ≡ a (mod p) for a prime p, rewritten in as few moves as
we can and drawn on the helix. The repo already proved it on the p-cube (`CircleOp.Cube.fermat`, page 7.3.1; since Dec 17, 2026 the moves proof `Moves.ProofGolf.Fermat.little_fermat` is the one kept, one proof per fact); that
proof stays as it is, and this page puts the moves version beside it. Status: working. Parent:
[9.2.5.3 Proof golf](../README.md) (hole one, infinitely many primes). Lean:
[`Lean_9_2_5_3_1__GolfFermat.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_1__GolfFermat.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 11, 2026.* Brennan, on a call: "are there some other proofs that we want to try to tackle? ... Proof golf. as
you said it. I liked that." Then, on the pick: "let's just do Fermat's uh, little theorem and see how it goes."

**The result.** The main proof is 6 lines and 3 moves (climb, yield equal composition power and power mod prime, walk up the ones), against 11
lines for the cube proof's last step. With the one new move it needs, 9 lines against 11. A second move, built the
same day, shortens the cube fact underneath too: turning the p axes puts the middle corners in groups of p, and
(1 + x)ᵖ ≡ 1 + xᵖ drops from 23 lines to 10. All told, 19 lines against 34. It reads as one picture: on the helix with p steps a turn,
the p-th power is a climb with no turning, so aᵖ sits straight above a.

**Dec 18, 2026: one proof per fact.** The library had two proofs of the same theorem, this climb and the necklace
count of hole [9.2.5.3.6](../9_2_5_3_6__necklaces/README.md). Brennan chose the necklaces ("do both"): `little_fermat`
now follows from `fermat_by_necklaces` in four lines, reading its whole-number divisibility as a congruence. The climb
below stays as the story of the move yield equal composition power and power mod prime, which stays in the library;
the climb's Lean proof is in git history.

![Fermat's little theorem on the helix](figures/fermat_helix.png)

*Left, the climb: compose x with itself five times on dial 1. Its stretch is (1 + x)⁵, which the 5-cube cuts into
its corner layers 1, 5, 10, 10, 5, 1. Every middle layer is a multiple of 5, so once you keep only remainders after
dividing by 5, just the two end corners are left: the climb lands where x⁵ lands. Right, the helix lift with 5 steps
a turn: the number n sits at the turn of its remainder and at height ln n. The 5th power multiplies the height by 5
and, by Fermat, keeps the remainder, so 2 → 32, 3 → 243, 4 → 1024 and 6 → 7776 each go straight up their own
column.*

## The proof in moves

For a prime p and every a:

1. **climb** (existing move): compose a with itself p times on dial 1. Its stretch is (1 + a)ᵖ (`yield_affine_map_of_composition_power_equal_iterated_affine_map`,
   `stretch_climb`), so (1 + a)ᵖ is one more than the climb.
2. **yield equal composition power and power mod prime** (new candidate): the climb is aᵖ, mod p. This is the p-cube keeping only its end
   corners (`frobenius_by_turn` until Dec 17, 2026; now the cube's own `CircleOp.Cube.frobenius`), read through the climb.
3. **walk up the ones**: a + 1 is a turned by 1 on dial 0. Each step, (1 + a)ᵖ ≡ 1 + aᵖ ≡ 1 + a, the last by the
   walk so far. (Plain induction; it starts at 0ᵖ = 0.)

```lean
theorem little_fermat {p : Nat} (hp : IsPrime p) : ∀ a : Nat, MEq p ((a : Int) ^ p) a
  | 0 => ⟨0, by rw [Int.natCast_zero, Int.zero_pow (by have := hp.1; omega)]; rfl⟩
  | a + 1 => by
    have h : 1 + 1 * wpow 1 (a : Int) p = (1 + 1 * (a : Int)) ^ p := by rw [← slope_view_as_affine_map, yield_affine_map_of_composition_power_equal_iterated_affine_map, stretch_climb]
    simp only [Int.one_mul] at h
    rw [show ((a + 1 : Nat) : Int) = 1 + a by push_cast; grind, ← h]
    exact MEq.add (MEq.refl _ 1) (MEq.trans (yield_equal_composition_power_and_power_mod_prime hp a) (little_fermat hp a))
```

**What the operation adds.** The cube proof reads (1 + x)ᵖ as a box. In moves it is the stretch of a climb, the
same climb the slope-intercept picture already has: composing x with itself p times on dial 1. So Fermat says, in
our words, that a prime climb on dial 1 is the plain p-th power once you keep only remainders, and the helix shows
it as height without turn.

## The scorecard

| Piece | Moves version | Lines | Cube proof (7.3.1) | Lines |
|---|---|---|---|---|
| main proof | climb, yield equal composition power and power mod prime, walk | **6** | `fermat` (induction on a) | **11** |
| the new move | `yield_equal_composition_power_and_power_mod_prime` | 3 | (inline) | 0 |
| the cube fact | `frobenius_by_turn` | 9 | `frobenius` | 18 |
| p divides the middle layers | `yield_prime_divides_binomial_coefficient` (the turn move) | 1 | `prime_dvd_middle` | 5 |
| **total** | | **19** | | **34** |

One proof per fact (Brennan, Dec 17, 2026): the table is kept as the record of the comparison, but the library now
holds one proof of each line. Fermat's little theorem is proved only by the moves version, `little_fermat` (the cube's
`fermat` was removed); the cube fact is proved only by the cube's `frobenius`, which page 7.3.1 needs first, so
`frobenius_by_turn` was removed and the moves proof calls `frobenius`.

Lines are the proof lines under each statement, comments and blank lines left out. The binomial theorem, the
absorption identity k·C(n,k) = n·C(n−1,k−1) and the coprimality lemma underneath are shared and not counted on either
side. (`frobenius` was first counted at 17; recounted the same way as the rest, it is 18.) The cube's own proofs stay
as they are; the golf now runs through the turn versions.

## The journey

1. **Is it already here?** Yes. The proof index lists Fermat's little theorem in seven places: special cases for
   p = 2 and 3, the unit form in Kummer–Wilson, a Mathlib port, and the general proof on the p-cube (marked keep).
   So this hole is a rewrite, not a first proof.
2. **Where does the operation come in?** The cube proof's key step is (1 + x)ᵖ ≡ 1 + xᵖ. On dial 1, (1 + x)ᵖ is
   exactly the stretch of the climb of x, p times. Reading Frobenius through the climb is the new move, and it took
   3 lines.
3. **The walk.** The rest is a walk up from 0, one turn by 1 at a time. In moves the zero step is one line and the
   cast juggling is gone: 6 lines against 11.
4. **The picture first, then the proof.** Drawing aᵖ on the p-step helix with height ln n showed the theorem as a
   vertical line, which is the cleanest way we've found to say it: the p-th power climbs and never turns.
5. **What didn't come out shorter, at first.** Frobenius, the cube's middle layers being multiples of p, was left at
   18 lines. Its geometric reason is the turn of the p-cube's axes (below). Brennan, Dec 11, 2026, on the offer to
   build it: "Yeah. Let's build it."
6. **The turn move.** Built in its counting form, `yield_prime_divides_binomial_coefficient`: k·N = p·M with 0 < k < p gives p ∣ N, in one
   line. Fed the absorption identity, it does the middle layers inside the sum, and the cube fact comes to 9 lines.

## The turn move: groups of p

Why is every middle layer of the p-cube a multiple of p? Turn the cube's p axes round by one place, over and over.
The two end corners (all off, all on) stay put; every other corner goes round a full orbit of p before it comes back,
because p is prime. So the middle corners come in groups of p. On the helix that is the wind: a string of p beads on
one turn of the p-step helix, turned one notch at a time. A move for "a turn with no fixed point splits a set into
orbits of p" would make Frobenius a picture too, and the necklace proof of Fermat (Golomb, 1956) would follow.

What is built is the counting half of that picture. Mark one switched-on axis of a corner with k switches on: counted
by corner, that is k·C(p,k); counted by the marked axis, the turn makes all p axes alike, so it is p times the corners
whose marked axis is the first, p·C(p−1,k−1). So k·N = p·M, and since 0 < k < p shares nothing with a prime p, p
divides N. The full orbit splitting (every middle corner's orbit has exactly p corners) is not formalized; the
double count is enough for the cube fact.

## New candidate move

Recorded with a use count on the register (`Lean_9_2_5__MoveExamples.lean`); not promoted (Brennan, Dec 10: never at
zero uses, and only "if we feel like it's strong enough").

- **yield equal composition power and power mod prime** (`yield_equal_composition_power_and_power_mod_prime`): climb x p times on dial 1, p prime, and you land on xᵖ, mod p.
  SQL reading: a recursive query run p times returns, mod p, what `POWER(x, p)` returns. Uses: 1 (this proof).
- **yield prime divides binomial coefficient** (`yield_prime_divides_binomial_coefficient`; first named yield groups of p, renamed on Brennan's review, Dec 11, 2026): if k·N = p·M with p prime and 0 < k < p, then p divides N. Turn reading:
  a count that comes out the same for each of p alike axes splits into p equal groups. SQL reading: `GROUP BY` the
  marked axis gives p groups of the same size. Uses: 1 (Wilson, hole three; it was 2 while `frobenius_by_turn` stood).

The least move from hole one was not needed here, so it stays at 1 use.

## Assumptions

- `yield_equal_composition_power_and_power_mod_prime` and `little_fermat` need p prime (`IsPrime p` from page 7.3.1: at least 2, divisible only by
  1 and itself). Congruence is `MEq p x y`, meaning p divides x − y in the integers.
- The proof leans on `binomial`, `absorb`, `coprime_of_lt` and `bsum_dvd` from the cube proofs (page 7.3.1), proved
  there in core Lean.
- The proofs use classical logic only through the library's existing lemmas; Check.lean accepts the standard axioms.
- Nothing is checked only numerically; the examples (the climb of 2 five times on dial 1 is 242 ≡ 32 mod 5) are
  decided by Lean.

## Known vs new

| Claim | Status |
|---|---|
| Fermat's little theorem, aᵖ ≡ a (mod p) | known (Fermat, 1640; first published proof Euler, 1736; the binomial proof is textbook, e.g. Hardy and Wright, *An Introduction to the Theory of Numbers*, §6.1) |
| (1 + x)ᵖ ≡ 1 + xᵖ (mod p), the middle binomial coefficients | known (the "freshman's dream" / Frobenius) |
| The necklace proof (orbits of a rotation) | known (Golomb, *Amer. Math. Monthly* 63 (1956) 718) |
| k·C(p,k) = p·C(p−1,k−1), so p divides the middle layers | known (the absorption identity, a textbook double count) |
| Reading (1 + x)ᵖ as the stretch of the climb on dial 1, and the p-th power as height without turn on the p-step helix | reframing (ours) |
| The candidate moves yield equal composition power and power mod prime and yield prime divides binomial coefficient, and reading the double count as a turn of the axes | ours, as tools; no new mathematics |

No new mathematics here: it is a known proof in our language, and a second hole of golf.
