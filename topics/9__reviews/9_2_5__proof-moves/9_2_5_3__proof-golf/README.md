# Proof golf: infinitely many primes in moves (Dec 11, 2026)

**Tree [9.2.5.3-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · Lean: `Lean_9_2_5_3__ProofGolf.lean` · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

## What this is

A fun experiment: take a famous proof, write it in as few of our moves as we can, and draw it as a path on the
helix. If it comes out short and pretty, that's a win; if a step comes out long, it points at a missing move. The
first hole is Euclid's: there are infinitely many primes. Status: working (one hole played). Parent:
[9.2.5 Proof moves](../README.md); the showcase of known proofs is [9.2.5.2](../9_2_5_2__showcase/README.md).
Lean: [`Lean_9_2_5_3__ProofGolf.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3__ProofGolf.lean),
core Lean only, no `sorry`. Pictures: [`figures.py`](figures.py).

*Dec 11, 2026.* Brennan, on a call: "I'm trying to find the fun in what we're doing ... I'm back to having fun
again", and he asked for "something fun you'd like to try ... a fun experiment". The voice assistant offered proof
golf with the infinitely-many-primes proof; his answer: "Yeah. Let's do it."

**The result.** The main proof is 3 lines and 4 moves, against 4 lines for plain Euclid, and it is one argument for
every n, with no cases. It reads as a picture: climb a chain of slopes, step back one notch, and that notch keeps
you off every seam. Counting everything the proof needs, the moves version is about as long as the plain one
(27 lines against 28). The one long step is finding a prime factor (9 lines), and it points at a missing move.

![The proof as a path on the helix](figures/helix_path.png)

*Left, the climb: compose 1, 2, 3, 4 on dial 1. Their slopes are 2, 3, 4, 5, and composing multiplies slopes, so
the stretch climbs ln 2, then ln 3, ln 4, ln 5, to 120 = 5!. All the slopes are positive, so the path never turns:
it goes straight up. The element itself, 119, sits one step below its stretch, because on dial 1 the slope is
1 + the element. Right, the wind: put the numbers on a helix with m steps per turn, so the multiples of m line up
on one seam (the coloured line at the front). On every link's helix (2, 3, 4 and 5 steps a turn) 120 is on the seam
and 119 is one notch behind it, never on it. So no link divides 119, and its prime factor must be new: on the
7-step helix, 119 = 7·17 sits right on the seam.*

## The proof in moves

![The chain of moves](figures/moves_chain.png)

In words, for any n:

1. **fold**: compose the links 1, 2, …, n + 2 on dial 1 (`upChain`). The element is (n + 3)! − 1.
2. **yield link factor** (new candidate): every link's slope divides the chain's stretch, because composing
   multiplies stretches. So every number from 2 to n + 3 divides the stretch, which is the element plus one.
3. One line of arithmetic: the top link, n + 3, divides the stretch, so the element is at least n + 2, which is at
   least 2.
4. **descent** (existing move): a number that is at least 2 has a prime factor p.
5. **yield off seam**, the wind (new candidate): one notch behind a seam is never on it. The element is one notch
   behind every link's seam, so p is no link, and p > n.

```lean
theorem infinitely_many_primes (n : Nat) : ∃ p, n < p ∧ IsPrime p := by
  have top := Nat.le_of_dvd (Nat.succ_pos _) (link_divides (n + 2) (n + 3) (by omega) (Nat.le_refl _))
  obtain ⟨p, hp, hpE⟩ := yield_prime_factor (N := upChain (n + 2)) (by omega)
  exact ⟨p, Nat.gt_of_not_le fun hle => yield_off_seam hp.1 (link_divides (n + 2) p hp.1 (by omega)) hpE, hp⟩
```

**Euclid's "+1" is the "1" in the lift.** Every element's slope is m = 1 + k·a. On dial 1 that makes an element
exactly one step behind its own stretch, and that one step is the nudge Euclid adds to n!. The chain's stretch is a
multiple of everything below the top link; the element, read off the same line, is one notch short of all of them.

## The scorecard

| Piece | Moves version | Lines | Plain Euclid | Lines |
|---|---|---|---|---|
| main proof | fold, yield link factor, descent, wind | **3** | factor of n! + 1 can't be ≤ n | **4** |
| "every m ≤ n divides" | `link_divides` (via yield link factor) | 3 | `dvd_fac` | 6 |
| the product itself | `links`, `upChain` (defs; the fold) | 2 | `fac`, `fac_pos` | 5 |
| a prime factor exists | `yield_prime_factor` (descent) | 9 | `prime_factor_plain` (strong induction) | 13 |
| the general moves | `yield_link_factor` (any dial, any semiring), `yield_off_seam` | 9 + 1 | (inline) | 0 |
| **total** | | **27** | | **28** |

Lines are the proof lines under each statement, comments and blank lines left out. The main proof is shorter and
says what the picture says; the whole thing is level. The moves version also leaves behind two reusable moves, one
of which works on every dial.

## The journey

1. **Is it already here?** The repo had no proof that there are infinitely many primes, in any form (searched the
   Lean library and the pages for Euclid, infinite primes and `exists_infinite_primes`). Euclid's lemma is in the
   Fermat files and a prime predicate in the cube proofs, but no infinitude. So this is a fresh proof.
2. **Where does the operation come in?** The first idea was to build n! + 1 by hand. Then the slope-intercept
   picture gave it for free: on dial 1, composing 1, 2, …, n makes the stretch (n + 1)!, and the element is one less.
   Euclid's minus-one variant (n! − 1 has a prime factor bigger than n) is just as good as his plus-one, and it is
   the one the operation hands us.
3. **Keeping it global.** With links 1 … n the element can be 0 or 1 for tiny n, which would force a case split.
   Instead the chain always runs two links further, to n + 2, and the top link itself bounds the element from below
   (it divides the stretch, so the stretch is at least n + 3). One argument for every n.
4. **The wind.** Divisibility as turning: a number's place on the m-step helix is its remainder, and the multiples
   of m are the seam. "One notch behind a seam is never on it" is one line (`yield_off_seam`), and it is the step
   that makes the new prime new.
5. **The long step.** Finding a prime factor took 9 lines with descent (13 with plain strong induction). It is long
   for a dull reason: three rounds of "suppose not". That is the sign of a missing move (below).

## A missing move: take the least

The prime-factor step is the proof's only long one, and it is long because it argues backwards: if no factor were
prime, descent would find smaller and smaller factors forever. The forward way is shorter in words: *take the
smallest factor that is at least 2; anything that divides it is a factor too, so nothing smaller than it divides
it, so it is prime*. In the SQL reading of the moves (page 9.2.5) that is `SELECT MIN(d) FROM factors WHERE d >= 2`.
The moves have descent (the backward rule) but no **least** move (MIN, the well-ordering read forwards). It isn't
built here; it is noted as the move this hole points to. Whether it really shortens the step is open.

The other small seam is the one line of arithmetic (step 3): "a factor of a positive number is no bigger than it"
(`Nat.le_of_dvd`). It is a size reading of the same divisibility the wind reads as turning; it may belong with the
wind as one move. Not tried.

## New candidate moves

Recorded with use counts on the register (`Lean_9_2_5__MoveExamples.lean`), so `try_moves` tries them; neither is
promoted (Brennan, Dec 10: never at zero uses, and only "if we feel like it's strong enough").

- **yield link factor** (`yield_link_factor`): every link's stretch divides the chain's stretch, on any dial, over
  any commutative semiring. Uses: 1 (this proof).
- **yield off seam**, the wind (`yield_off_seam`): on a helix with m ≥ 2 steps a turn, a number one notch behind the
  seam is not on it. Uses: 1 (this proof).

## Assumptions

- The theorems carry no hypotheses beyond what they state; `yield_off_seam` needs at least 2 steps a turn
  (m ≥ 2), and `yield_prime_factor` needs N ≥ 2.
- `IsPrime` is defined here (at least 2, divisible only by 1 and itself), since core Lean has none. It matches the
  cube proofs' definition (page 7.3.1).
- The proofs use classical logic (`Classical.byContradiction`), which the library allows (Check.lean accepts
  `Classical.choice`).
- Nothing is checked only numerically; the examples (1 ∘ 2 ∘ 3 ∘ 4 = 119 = 7·17) are decided by Lean.

## Known vs new

| Claim | Status |
|---|---|
| There are infinitely many primes; Euclid's proof with n! ± 1 | known (Euclid, *Elements* IX.20; the n! + 1 form is textbook, e.g. Hardy and Wright, *An Introduction to the Theory of Numbers*, §2.1) |
| On dial 1 the chain 1 ∘ 2 ∘ … ∘ n is (n + 1)! − 1 | known arithmetic; the circle operation's product rule (1 + a ∘ b) = (1 + a)(1 + b) is standard ring theory |
| Reading Euclid's ±1 as the 1 in the lift m = 1 + k·a, and divisibility as the seam of the m-step helix | reframing (ours) |
| The two candidate moves and the "least" gap | ours, as tools; no new mathematics |

No new mathematics here: it is a known proof in our language, and a hole of golf.
