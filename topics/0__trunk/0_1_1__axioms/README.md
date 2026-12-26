# Mult-add as an axiom: what follows

**Tree [0.1.1-S](../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.1 Statement and axioms

Nov 25, 2026 · Brennan Pope

> Copied into the repo on Nov 29, 2026 from the author's earlier page, so it can be read without access to that page. Written Nov 25, 2026, before the 1.0 names: mult-add is now the circle operation ∘₁.

## Verdict

Mult-add can be the primitive. Four short axioms about ⊕, on top of ordinary addition, give back every law of a commutative ring, and with a successor in place of addition they pin down the whole numbers exactly. But mult-add alone is too weak: it is multiplication in disguise, and multiplication on its own cannot carry arithmetic. Something additive (a successor, or +) always has to come with it. Logic and set theory still sit underneath, so this is an alternative way to start arithmetic, not a replacement for set theory.

Everything below marked **proved** is checked by Lean (core Lean 4.37, no mathlib, no gaps, only Lean's three standard axioms). **Cited** means a known theorem from the literature, not re-proved here.

## The axioms

### Level 1: the algebra (a mult-add ring)

A set with 0, +, − and the primitive ⊕, plus one constant w (the wall):

| Axiom | Statement | Geometric reading |
| --- | --- | --- |
| A1–A4 | + is associative, commutative, has 0, every a has −a | rods laid end to end |
| M1 | a ⊕ b = b ⊕ a | a (1+a)×(1+b) box turned on its side is the same box |
| M2 | (a ⊕ b) ⊕ c = a ⊕ (b ⊕ c) | a 3-D box built two ways; the corners of the cube |
| M3 | a ⊕ w = w | the wall: a side of length 0 flattens any box (w is −1) |
| M4 | a ⊕ (b + c) = (a ⊕ b) + (a ⊕ c) − a | cut a box in two along one side; the shared unit strip is counted once |

For fractions add more: F1, 0 ≠ w; F2, a map back with a ⊕ back(a) = 0 for every a off the wall; F3, back(w) = w; and F4, a test that tells whether a is on the wall. Until Dec 18, 2026, F2 only said a way back exists and the reciprocal was picked out of it with the axiom of choice; since then the field carries the map, the way constructive algebra states a field, so nothing here needs choice. F3 is the 1/0 = 0 convention core Lean's fields ask for. F4 is there because constructive logic doesn't give "every a is on the wall or off it" for free; with it the field is a discrete field (Mines, Richman and Ruitenburg). On Dec 18, 2026 it replaced the earlier F4, back(back(a)) = a, the involution law of Bergstra and Tucker's meadows, which is now proved one side of the wall at a time (`back_back`). Every number system the library uses already has the test.

**Proved:** "0 is the identity of ⊕" is not needed as an axiom; it follows from M4. **Proved:** M1, M2, M3 and M4 are each independent, with a counter-model for each: 2×2 matrices break only M1; a three-number algebra with x·x = y, y·y = x breaks only M2; whole numbers with a ⊕ b = a + b + 2ab (the weighted family at k = 2) break only M3, because its wall would be −1/2; whole numbers with a ⊕ b = a·b break only M4.

### Level 2: the whole numbers (fused Peano)

A starting point 0, a next step S, rung 1 (a ⊞ b = a + b + 1) and rung 2 (a ⊕ b):

| Axiom | Statement | Geometric reading |
| --- | --- | --- |
| P1 | S n ≠ 0 | counting starts at 0 |
| P2 | S m = S n → m = n | different numbers have different next steps |
| R1 | a ⊞ 0 = S a, a ⊞ S b = S(a ⊞ b) | joining two rods that share their unit cell |
| R2 | a ⊕ 0 = a, a ⊕ S b = (a ⊕ b) ⊞ a | a box grows one row at a time |
| I | induction | whatever starts at 0 and passes each step holds everywhere |
| C | counting: a map c to the ordinary whole numbers with c 0 = 0 and c(S n) = c n + 1 | reading off how many steps from 0 |

Rung 1 is in the axioms for the same reason ordinary Peano needs + before ×: the recursion for rung 2 is written with it. C carries the counting as data (since Dec 18, 2026): induction only proves facts and can't build a value, so before C the page picked + and × and the way back to the whole numbers out of existence proofs with the axiom of choice. In type theory C is the recursor into the whole numbers that a natural numbers type comes with. For what can be *defined*, 0, S and ⊕ are enough (see Strength).

## How the lemmas depend on each other

Level 1 (all **proved**):

- A1–A4 → cancellation, −(−a) = a, −(a+b) = −a + −b
- M4 → 0 is the identity of ⊕
- define a·b := (a ⊕ b) − a − b and 1 := −w
  - M1 → · is commutative
  - M4 → · distributes over +, a·0 = 0, a·(−b) = −(a·b)
  - M2 + M4 → · is associative
  - M3 → a·w = −a → a·1 = a
  - → every mult-add ring is a commutative ring, and in it a + b + ab is exactly ⊕
  - → every commutative ring is a mult-add ring, and the round trip changes nothing
- F1–F4 → a reciprocal a⁻¹ built from the map back, with back(back(a)) = a proved by the F4 test, so a⁻¹⁻¹ = a → every mult-add field is a field

Level 2 (all **proved**):

- P1, P2, R1, I → rung 1 is commutative, associative, cancellative
- R2 + rung 1 → 0 ⊕ b = b, then S a ⊕ b = (a ⊕ b) ⊞ b
  - → ⊕ commutative
  - → ⊕ distributes over ⊞ exactly: a ⊕ (b ⊞ c) = (a ⊕ b) ⊞ (a ⊕ c), two boxes of the same width stacked
  - → ⊕ associative
- C → + and × built by counting (the counts added or multiplied, counted back up); + is one step below ⊞ and × is what is left of a ⊕ b after taking off a and b; both get their usual Peano rules
- categoricity: every model is a copy of the ordinary whole numbers, with ⊞ and ⊕ carried to themselves
- recursion on any model → the whole fused ladder from one rule: F(n+1)(a, S b) = Fn(a, F(n+1)(a, b)), with 0 as the right identity from rung 2 up
- for every n at once: Fn(a, b) + 1 = Hn(a + 1, b + 1), where Hn is the ordinary ladder (successor, +, ×, power, tetration, …)
- any model is a commutative semiring, with a + b + ab equal to ⊕

## Strength

- **Cited** (Skolem 1930, Mostowski 1952): the theory of multiplication alone on the whole numbers is decidable. Since a ⊕ b + 1 = (a + 1)(b + 1) (**proved**), ⊕ alone is that same weak theory. It cannot express addition, so it cannot be a foundation by itself.
- **Proved:** with the successor added, × and + are definable: m·n = k exactly when one side is 0 and k = 0, or m = S m′, n = S n′, k = S k′ with m′ ⊕ n′ = k′; and for z ≠ 0, x + y = z exactly when (xz + 1)(yz + 1) = z²(xy + 1) + 1 (Julia Robinson's 1949 trick).
- **Cited** (Gödel, Church): so (0, S, ⊕) carries all of first-order arithmetic, which makes it undecidable and incomplete, exactly like ordinary arithmetic.

## Reach map against the Lean library

The library had 523 theorems when this started and 658 by the end of the run (another thread kept adding topics).

| Group | Count | Status |
| --- | --- | --- |
| Theorems for any commutative semiring, ring or field | 99 | all re-derived from the mult-add axioms, each checked by Lean |
| Rung laws (tower law, sum law, rung 4 failures, values) | 23 | restated and proved on any model of fused Peano |
| Other whole-number theorems | 141 | true in every model by categoricity; not restated one at a time |
| Integer, fraction and other theorems | 395 | need integers and fractions built on top (pairs, quotients), as usual |

Re-derived one by one: **122 of 658** (119 of the original 523).

Not reached at all: real numbers, limits and calculus. Those need a completeness axiom on top of a mult-add field, the same extra step ordinary foundations take.

## Leads

Nothing here is as promising as the solitons. Each piece matches known math: the circle operation a + b + ab is Jacobson's adjoint operation in ring theory, the fused ladder is the ordinary ladder read from 1, and the definability step is Robinson's. What is new is the packaging: one geometric reading (boxes, gluing, the wall) that runs through every axiom.

## Files

The Lean files MultAddRing, FusedPeano, Rederive and Check are in [lean/](lean/README.md), with a build script. The counter-models are in the library: [Lean_0_1_1__Independence.lean](../../../lean-library/FusedAlgebra/Foundations/Lean_0_1_1__Independence.lean).
