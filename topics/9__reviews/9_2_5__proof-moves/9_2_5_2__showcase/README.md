# Showcase: known proofs written in the moves, and where the moves don't help (Dec 10, 2026)

**Tree [9.2.5.2-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · showcase for [9.2.5](../README.md) · Lean: `Lean_9_2_5_2__Showcase.lean` · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

*Dec 10, 2026.* Brennan, on a call: "any proof that's already geometrical, that's a nice geometrical proof, I think
would be a perfect showcase or an example on how this language works." Then: "But I wanna show that it's robust ...
people might think, 'Oh, of course, a geometric proof' ... what I'm trying to show is not only does ... our system
make ... porting geometric proofs in easy, it also is good for ... just standard proofs, like ... just doing the job
of proving things."

**The result.** Seven known theorems, each proved in Lean, most of them twice: as a chain of moves and as a plain
core-Lean proof. On the three picture proofs the moves say what the picture says, at about the plain proof's length.
On the four standard ones, the moves help in two (the geometric series and Cauchy–Schwarz read as one climb seen two
ways, and as sizes multiplying) and help nowhere in two (AM–GM, √2). Those two name the moves we are missing. Cauchy–
Schwarz in moves is also longer than the plain proof, which names a third missing move.

## Part 1: proofs that already have a picture

### 1. Odd numbers make squares

![1 + 3 + 5 + 7 = 4², each odd number an L-shaped layer](figures/odd_squares.png)

Each odd number 2i + 1 is the L-shaped layer that grows an i-by-i square into an (i + 1)-by-(i + 1) one. In moves,
the layers are the steps of a climb from 0 to n², and **unwrap**'s telescope reads a climb off its steps
(`odd_squares`). Plain: induction on n (`odd_squares_plain`).

### 2. Pythagoras by rearrangement

![four triangles inside the square of side a + b leave a tilted square](figures/pythagoras.png)

Four copies of the triangle with legs a and b, laid round the inside of a square of side a + b, leave a tilted shape
in the middle. In moves: each side of that shape is the one before turned a quarter turn (`tilted_sides`, the product
with (0, 1)); turning keeps size (**split**), so all four sides match; and the area left by the four triangles,
(a + b)² − 4·(ab/2), is the size² of a side, a² + b² (`pythagoras`). Plain: the area count alone, one line
(`pythagoras_plain`). In coordinates the plain proof is shorter because length is already defined as √(x² + y²); the
moves add the reason the middle is a square.

### 3. The fundamental theorem of algebra, by winding

![shrinking the circle, the image's turn count falls from 3 to 0](figures/fta.png)

*p(z) = z³ − 2z + 2. Top: circles of radius 2.4, 1.4, 0.8 and 0.3, with the roots (red dots). Bottom: each image
under p, with zero (red cross). The counts are 3, 2, 0, 0 (`figures.py`, `figures_output.txt`), counted by
unwrapping the angle; the count only changes where a circle crosses a root.*

A polynomial of degree n ≥ 1 sends a huge circle to a loop that goes round zero n times (the top term wins) and a
tiny circle round 0 to a loop near p(0) that goes round zero 0 times. Shrink the circle. If the image never touched
zero, **morph** would keep the count, so n = 0, which is false; so some image touches zero, and there is a root.

In Lean (`fta_chain`, `fta_root`): the image loops, read on a circle of p steps, are morph's keyframes; if every frame
is fine and each is a short leash from the last, the huge circle's n turns equal the tiny circle's 0, so n = 0. The
analytic inputs are hypotheses there, not proved: the huge circle's count, the tiny circle's count, and that a
polynomial with no root gives frames fine enough (the continuous morph, which needs real numbers). There is no plain
core-Lean proof to compare: core Lean has no complex numbers or continuity. Mathlib proves the theorem
(`Complex.exists_root`) another way, through Liouville's theorem.

## Part 2: standard proofs, no picture behind them

### 4. The geometric series

(m − 1)·(1 + m + … + m^(n−1)) = m^n − 1. In moves the sum is the **read** of the **climb** of y = m·x + 1 (the element
1 on dial m − 1, `geo_is_climb`), and the same climb's **stretch** is m^n (`wpow_lift`, **stretch_climb**). Reading
one climb two ways is the proof (`geometric`). Plain: induction (`geometric_plain`).

### 5. Cauchy–Schwarz in the plane

(ac + bd)² ≤ (a² + b²)(c² + d²). In moves: ac + bd is the first part of z·conj(w), for z = (a, b) and w = (c, d) (the
relative turn), and sizes multiply (**split**): (ac + bd)² + (bc − ad)² = (a² + b²)(c² + d²). Dropping the second part
gives the bound (`cauchy_schwarz`). Plain: the gap is the square (ad − bc)², one line (`cauchy_schwarz_plain`).

### 6. AM–GM for two numbers

4ab ≤ (a + b)². No move shortens it; the plain proof is the square (a − b)² (`am_gm_plain`).

### 7. √2 is not a fraction

No move helps. The plain proof is infinite descent: p² = 2q² makes p even, then q² = 2r² with r smaller
(`sqrt2_plain`, strong induction).

Not built: the infinitude of primes. Core Lean has no prime numbers, so the definitions and the factor lemma would
come first; Euclid's proof (a prime factor of n! + 1 is bigger than n) uses no move either.

## Side by side

| Proof | Kind | Moves used | Lines, moves (proof only) | Lines, plain core Lean | Plain Mathlib, as known | Where the moves don't help, and the move that would |
|---|---|---|---|---|---|---|
| odd squares | picture | unwrap (telescope) | 3 | 2 | an induction | — |
| Pythagoras | picture | split (turning keeps size) | 4 | 1 | coordinates make it the definition of length | the plain one is shorter; the moves add why the middle is a square |
| fundamental theorem of algebra | picture | morph, unwrap | 3, with the analysis as hypotheses | none possible | `Complex.exists_root` (Liouville) | the continuous morph (needs real numbers) |
| geometric series | standard | climb, stretch_climb, read | 5 | 2 | `geom_sum_mul` | longer by the climb's definition; it buys the meaning |
| Cauchy–Schwarz (plane) | standard | split, bend's relative turn | 5 | 1 | `inner_mul_le_norm_mul_norm` | **drop a part**: a size² is at least either part squared |
| AM–GM (two numbers) | standard | none | — | 1 | `nlinarith [sq_nonneg (a - b)]` | **discriminant reading**: (a + b)² − 4ab is the square of the gap between the roots of x² − (a + b)x + ab (the number-jobs rule, 0.4.4.1, picks the split numbers exactly then) |
| √2 irrational | standard | none | — | 16 | `irrational_sqrt_two` | **descent**: a smallest counterexample gives a smaller one |

Lines count tactic lines of the proof itself, not the statement, and not helpers shared by both versions
(`sq_nonneg`). They are a rough measure.

**Lee–Yang as a robustness case.** The Lee–Yang work ([5.2.3](../../../5__fields/5_2_3__lee-yang/README.md) and its
follow-on rounds) is a standard analysis problem, not a ported picture proof, and the moves are doing the work there:
counting how often a bent path turns is **unwrap**, checking a path at fraction points is morph's finite form, and
covering the whole range of p in one argument is what the continuous morph would give.

## Other good candidates, likeliest to read well first

1. The intermediate value theorem by **bisect** (round 5 of 9.2.5.1): halve the range, keep the half with the sign
   change.
2. Rouché's theorem itself: morph with the leash measured by size (**pad**, round 5).
3. The sum of a polygon's turning angles is one full turn: unwrap round a closed convex path.
4. Pick's theorem or the shoelace area: a fold of cross products round a closed path.
5. Brouwer's fixed point theorem in the plane, by winding (morph again).
6. Bézout's identity and the Euclidean algorithm as a climb of lines (a standard proof; a test of the moves on
   number theory).

## Assumptions

- Every theorem named here is proved in Lean (core Lean 4, no `sorry`) except where the page says otherwise:
  the fundamental theorem of algebra is proved only as the move chain, with the analytic inputs as hypotheses, and
  the infinitude of primes is not built.
- Pythagoras is in coordinates over the fractions: the side lengths enter as size² = x² + y², so "c² = a² + b²" is
  about the size² of the middle square's side.
- Cauchy–Schwarz and AM–GM are the two-number (plane) cases over the fractions.
- The fundamental-theorem picture is numerical (`figures.py`): its turn counts are computed by unwrapping a finely
  sampled angle, for one polynomial.
- The Mathlib names are as known and were not re-checked against a current Mathlib for this page.

## Known vs new

- **Known.** All seven theorems and their proofs are classical: odd numbers and squares (the Pythagoreans' gnomons),
  Pythagoras by rearrangement, the winding proof of the fundamental theorem of algebra (standard in topology texts),
  the geometric series, Cauchy–Schwarz through the Brahmagupta–Fibonacci identity (Lagrange's identity in the plane),
  AM–GM through (a − b)² ≥ 0, and √2 by descent.
- **Reframing.** Writing them as chains of the operation's moves, and the side-by-side with plain proofs.
- **New.** Nothing in the mathematics. The three missing moves (drop a part, discriminant reading, descent) are
  findings about the proof language, not about mathematics.
