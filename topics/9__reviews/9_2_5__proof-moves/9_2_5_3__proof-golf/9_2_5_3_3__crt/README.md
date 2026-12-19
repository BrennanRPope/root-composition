# Proof golf, hole four: the Chinese remainder theorem (Dec 11, 2026)

**Tree [9.2.5.3.3-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_3__GolfCRT.lean` · names: [collisions](../../../../../docs/NAMING-COLLISIONS.md)

## What this is

The fourth hole of proof golf: the Chinese remainder theorem. When m and n share no factor, any place on an m-step
turn and any place on an n-step turn are reached by one number, and that number is unique mod m·n. Unlike the earlier
holes, the repo had no proof of it (only a finite check of the 14 × 15 grid on page 7.4.3.1), so this is a first
proof, written in moves. Status: working. Parent: [9.2.5.3 Proof golf](../README.md); previous hole:
[9.2.5.3.2 Wilson](../9_2_5_3_2__wilson/README.md). Lean:
[`Lean_9_2_5_3_3__GolfCRT.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_3__GolfCRT.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 12, 2026 (move set 2.0, copies of existing Lean or Mathlib facts dropped on review):* the candidate yield lone step witness was dropped as a copy (Mathlib's `Nat.chineseRemainder`); its lemma is now `exists_modEq_one_zero_of_coprime`. See [MOVES-VS-MATHLIB.md](../../../../../docs/MOVES-VS-MATHLIB.md). The story below keeps the names it had when written.

*Dec 11, 2026.* The next hole: the Chinese remainder theorem.

**The result.** 11 lines and one new candidate move, **yield lone step witness**: a number that steps one notch on one turn
and makes only whole turns on the other. Two lone steps reach every place together, and the meeting is unique
mod m·n. It is a global proof, with no cases.

![The Chinese remainder theorem as two turnings lining up, m = 3, n = 5](figures/crt_turnings.png)

*Left, the two turnings: walk 0, 1, 2, ... and keep its place on a 3-step turn (row) and a 5-step turn (column). The
walk winds diagonally round the grid, whose edges wrap like a torus, and fills all 15 cells before it repeats. Right,
the lone steps: 10 is one notch on the 3-turn and two whole turns on the 5-turn; 6 is the other way round. The place
(2, 3) is 2·10 + 3·6 = 38, which is 8 mod 15.*

## The proof in moves

For m and n sharing no factor:

1. **yield lone step witness** (new candidate): Bezout gives 1 = m·s + n·t (core Lean's `Nat.extendedGcd_bezout`). Then n·t
   is one notch on the m-turn (it is 1 − m·s) and whole turns on the n-turn. Swapping m and n gives the other lone
   step.
2. **compose**: a lone steps of the first kind plus b of the second land at place a on the m-turn and b on the n-turn
   (`crt`).
3. **unique**: two numbers at the same place on both turns differ by a multiple of m and of n, so of m·n, since m and n
   share no factor (`crt_unique`, through core Lean's `Nat.Coprime.mul_dvd_of_dvd_of_dvd`).

```lean
theorem yield_lone_step_witness {m n : Nat} (h : Nat.Coprime m n) : ∃ e : Int, MEq m e 1 ∧ MEq n e 0 := by
  have hb := Nat.extendedGcd_bezout m n
  rw [show Nat.gcd m n = 1 from h] at hb
  exact ⟨n * (Nat.extendedGcd m n).coeffB, ⟨-(Nat.extendedGcd m n).coeffA, by grind⟩, ⟨(Nat.extendedGcd m n).coeffB, by grind⟩⟩

theorem crt {m n : Nat} (h : Nat.Coprime m n) (a b : Int) : ∃ x : Int, MEq m x a ∧ MEq n x b := by
  obtain ⟨e, he1, he0⟩ := yield_lone_step_witness h
  obtain ⟨f, hf1, hf0⟩ := yield_lone_step_witness (Nat.Coprime.symm h)
  refine ⟨a * e + b * f, ?_, ?_⟩
  · simpa using MEq.add (MEq.mul (MEq.refl _ a) he1) (MEq.mul (MEq.refl _ b) hf0)
  · simpa using MEq.add (MEq.mul (MEq.refl _ a) he0) (MEq.mul (MEq.refl _ b) hf1)
```

## The scorecard

| Piece | Lines |
|---|---|
| `yield_lone_step_witness` (the new move) | 3 |
| `crt` (existence) | 5 |
| `crt_unique` (uniqueness mod m·n) | 3 |
| **total** | **11** |

There is no earlier proof in the repo to compare with. Lines are proof lines under each statement, comments and blank
lines left out. Bezout's identity and the coprime product rule come from core Lean and aren't counted.

## The journey

1. **Is it already here?** Only as a finite check: page 7.4.3.1 decides that 0 to 209 fill the 14 × 15 grid once
   each. No general proof.
2. **Which picture?** Two turnings at once. Walking the numbers, the pair of places winds round an m × n torus, and
   it fills every cell before repeating. That is the classic counting proof, but in core Lean it would need a
   pigeonhole count over finite sets, which the library doesn't have. Not used.
3. **The lone step instead.** The constructive picture is shorter: find the number that moves on one turn and stands
   still on the other. Bezout hands it over in one line, and the rest is adding steps. This is Gauss's construction
   (*Disquisitiones*, 1801, §36).
4. **A link noticed, not claimed.** The two lone steps add to 1, and their product is a whole number of turns on
   both (it is 0 mod m·n), so each squares to itself mod m·n. That is the same shape as the split number system's
   pair (1 ± j)/2. Recorded as a hunch to look at, not built on.

## New candidate move

Recorded with a use count on the register (`Lean_9_2_5__MoveExamples.lean`); not promoted (promotion rule, Dec 10: never at
zero uses, and only once the move is strong enough).

- **yield lone step witness** (`yield_lone_step_witness`): for m and n sharing no factor, there is e with e ≡ 1 mod m and e ≡ 0 mod n.
  Turn reading: one notch on one turn, whole turns on the other. SQL reading: a row that matches the first key and
  is null on the second. Uses: 2, both in `crt` (one lone step for each turn).

**Yield groups of p** (hole two) stays a candidate at 2 uses. Both uses are the same fact underneath (p divides the
middle layers), so I'd wait for a use somewhere else before promoting it.

## Assumptions

- m and n share no factor (`Nat.Coprime m n`, gcd 1). Congruence is `MEq m x y`: m divides x − y in the integers
  (page 7.3.1).
- Bezout's identity (`Nat.extendedGcd_bezout`) and `Nat.Coprime.mul_dvd_of_dvd_of_dvd` are proved in core Lean 4.
- Nothing is checked only numerically; the m = 3, n = 5 examples are decided by Lean.

## Known vs new

| Claim | Status |
|---|---|
| The Chinese remainder theorem | known (Sunzi, *Sunzi Suanjing*, 3rd to 5th century; in general form, Gauss, *Disquisitiones Arithmeticae* 1801, §36) |
| The construction a·(n·t) + b·(m·s) from Bezout | known (Gauss's construction, textbook) |
| Reading it as two turnings lining up, and naming the lone step | reframing (ours) |
| The lone steps as idempotents, like the split system's (1 ± j)/2 | known in algebra (CRT idempotents); the link to our split system is a hunch, unchecked |

No new mathematics: a known proof in our language, and the repo's first general proof of the theorem.
