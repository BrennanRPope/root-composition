# Showcase: known proofs written in the moves, and where the moves don't help (Dec 10, 2026)

**Tree [9.2.5.2-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · showcase for [9.2.5](../README.md) · Lean: `Lean_9_2_5_2__Showcase.lean`, `Lean_9_2_5_2__Missing.lean` · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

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

**Round 2 (Dec 10, later): the three missing moves are built, and they close all three gaps.** Brennan: "Both" (build
the missing moves, then hull, push and bisect). With **drop**, **discriminate** and **descent**, AM–GM goes from no
move to one line, as short as the plain proof; √2 goes from no move to 9 lines against the plain 16; Cauchy–Schwarz
becomes split, relative turn, drop (3 lines; the plain proof is still 1). Push, from 9.2.5.1, also turns one of the
fundamental theorem's hypotheses into a move. See [Round 2](#round-2-the-missing-moves-built-dec-10).

Later the same day (Brennan: "Rename all") drop became **yield part bound** and discriminate **yield bound by
discriminant**, under the naming scheme on [9.2.5](../README.md#shortcuts-named-chains-of-moves-draft); the old Lean names stay as aliases.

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
gives the bound: that step is **drop** (`cauchy_schwarz`, 3 lines). Plain: the gap is the square (ad − bc)², one line
(`cauchy_schwarz_plain`).

### 6. AM–GM for two numbers

4ab ≤ (a + b)². First round: no move shortened it; the plain proof is the square (a − b)² (`am_gm_plain`). Round 2:
a is a root of X² − (a + b)X + ab, and **discriminate** reads 4ab ≤ (a + b)² off any quadratic with a root, one line
(`am_gm`).

### 7. √2 is not a fraction

First round: no move helped. The plain proof is infinite descent: p² = 2q² makes p even, then q² = 2r² with r smaller
(`sqrt2_plain`, strong induction, 16 lines). Round 2: **descent** names the step, and the proof is only the
smaller witness (`sqrt2`, 9 lines).

Not built: the infinitude of primes. Core Lean has no prime numbers, so the definitions and the factor lemma would
come first; Euclid's proof (a prime factor of n! + 1 is bigger than n) uses no move either.

## Side by side

| Proof | Kind | Moves used | Lines, moves (proof only) | Lines, plain core Lean | Plain Mathlib, as known | Where the moves don't help, and the move that would |
|---|---|---|---|---|---|---|
| odd squares | picture | unwrap (telescope) | 3 | 2 | an induction | — |
| Pythagoras | picture | split (turning keeps size) | 4 | 1 | coordinates make it the definition of length | the plain one is shorter; the moves add why the middle is a square |
| fundamental theorem of algebra | picture | morph, unwrap; round 2 adds push (`fta_huge`) | 3, with the analysis as hypotheses | none possible | `Complex.exists_root` (Liouville) | the continuous morph (needs real numbers) |
| geometric series | standard | climb, stretch_climb, read | 5 | 2 | `geom_sum_mul` | longer by the climb's definition; it buys the meaning |
| Cauchy–Schwarz (plane) | standard | split, bend's relative turn; round 2 adds drop | 5, now 3 | 1 | `inner_mul_le_norm_mul_norm` | was **drop a part** (built); still 2 lines longer, spent unfolding the pair into its parts |
| AM–GM (two numbers) | standard | none; round 2: discriminate | —, now 1 | 1 | `nlinarith [sq_nonneg (a - b)]` | was the **discriminant reading** (built as discriminate) |
| √2 irrational | standard | none; round 2: descent | —, now 9 | 16 | `irrational_sqrt_two` | was **descent** (built) |

Lines count tactic lines of the proof itself, not the statement, and not helpers shared by both versions
(`sq_nonneg`). They are a rough measure.

**Lee–Yang as a robustness case.** The Lee–Yang work ([5.2.3](../../../5__fields/5_2_3__lee-yang/README.md) and its
follow-on rounds) is a standard analysis problem, not a ported picture proof, and the moves are doing the work there:
counting how often a bent path turns is **unwrap**, checking a path at fraction points is morph's finite form, and
covering the whole range of p in one argument is what the continuous morph would give.

## Round 2: the missing moves, built (Dec 10)

Brennan, Dec 10, asked which moves to build next: "Both" (the three missing moves first, then hull, push and bisect
from 9.2.5.1). The three are in
[`Lean_9_2_5_2__Missing.lean`](../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_2__Missing.lean) (core
Lean, no `sorry`), each registered on [9.2.5](../README.md) with a use count, a level and a checked example, and on
`try_moves`.

![Left: z·conj(w) as an arrow, its first part the shadow on the axis, shorter than the arrow. Middle: the parabola
X² − 4X + 3 with roots 1 and 3; half the gap from a root to the middle. Right: a ladder of bars stepping down to a
floor](figures/missing.png)

*Left, **drop**: the first part ac + bd of z·conj(w) is a shadow, never longer than the arrow, whose size² is
(a² + b²)(c² + d²): that is Cauchy–Schwarz. Middle, **discriminate**: a quadratic that crosses zero has
(a + b)² − 4ab = (a − b)², a square, so 4ab ≤ (a + b)². Right, **descent**: each witness gives a smaller one and
the naturals have a floor (the bar heights are an illustration). Drawn by [`missing_figure.py`](missing_figure.py)
([output](missing_figure_output.txt)).*

| Move | Kind | What it says | Lean | Closes |
|---|---|---|---|---|
| **yield part bound** (was drop) | query | if x² + y² = S then x² ≤ S; on a size, the first part squared is at most the size² | `yield_part_bound`, `yield_part_bound_size` | Cauchy–Schwarz: split, relative turn, yield part bound |
| **yield bound by discriminant** (was discriminate) | query | a root x of X² − sX + p gives s² − 4p = (2x − s)², so 4p ≤ s²; a quadratic at² + st + p with a > 0 that never goes below zero has s² ≤ 4ap (read at its lowest point) | `yield_bound_by_discriminant`, `discriminate_eq`, `yield_bound_by_discriminant_above`, `yield_bound_by_discriminant_stretch` | AM–GM, in one line |
| **descent** | rule | a property that, wherever it holds, also holds at something smaller holds nowhere on the naturals | `descent`, `descent_pos` | √2, 9 lines against 16 |

**Discriminate on the operation.** The stretches 1 + ka and 1 + kb are the two roots of X² − (their sum)X + (the
stretch of a ∘ₖ b), since stretches multiply. So discriminate says the stretch of a composite is at most a quarter of
the square of the two stretches' sum (`discriminate_stretch`). That is AM–GM for the two stretches, read off the
operation. The number-jobs rule of [0.4.4.1](../../../0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md)
says the same discriminant picks the number system; discriminate is that rule used as a bound.

**What is still longer.** Cauchy–Schwarz in moves is 3 lines against 1: the moves give the bound at once, and two
lines go to unfolding the pair (a, b) into its parts so the statement can be read. A shortcut that states drop
directly on z·conj(w) would remove them; we have not added it, since it would be used once.

**Push in the fundamental theorem.** The first round took "the huge circle's image turns n times" as a hypothesis.
With push (9.2.5.1) and morph it becomes a leash: if the image is a short leash from the circle pushed through zⁿ,
it turns n times (`fta_huge`). The leash is the picture's actual claim, that the top term wins. It is still a
hypothesis; proving it needs real numbers.

## Other good candidates, likeliest to read well first

1. The intermediate value theorem by **bisect** (built Dec 10 in its whole-step form, 9.2.5.1): halve the range,
   keep the half with the sign change. The continuous form needs real numbers.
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
- Cauchy–Schwarz and AM–GM are the two-number (plane) cases over the fractions. Drop and discriminate are proved
  over the fractions (`discriminate_eq` over any commutative ring); descent is on the natural numbers.
- `fta_huge` takes the leash from the pushed circle to the huge circle's image as a hypothesis, and push's
  quarter-turn condition on every pushed step.
- The fundamental-theorem picture is numerical (`figures.py`): its turn counts are computed by unwrapping a finely
  sampled angle, for one polynomial.
- The Mathlib names are as known and were not re-checked against a current Mathlib for this page.

## Known vs new

- **Known.** All seven theorems and their proofs are classical: odd numbers and squares (the Pythagoreans' gnomons),
  Pythagoras by rearrangement, the winding proof of the fundamental theorem of algebra (standard in topology texts),
  the geometric series, Cauchy–Schwarz through the Brahmagupta–Fibonacci identity (Lagrange's identity in the plane),
  AM–GM through (a − b)² ≥ 0, and √2 by descent.
- **Reframing.** Writing them as chains of the operation's moves, and the side-by-side with plain proofs.
- **Known (round 2).** Drop (a part of a sum of squares is at most the sum), the discriminant bound and infinite
  descent (Fermat) are classical. Reading AM–GM for the two stretches off the operation (`discriminate_stretch`) is a
  one-line reframing of a known inequality.
- **New.** Nothing in the mathematics. The three missing moves (drop a part, discriminant reading, descent) were
  findings about the proof language, not about mathematics; building them closed the gaps they named.
