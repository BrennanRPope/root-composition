# Showcase: known proofs written in the moves, and where the moves don't help (Dec 10, 2026)

**Tree [9.2.5.2-W](../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves · showcase for [9.2.5](../README.md) · Lean: `Lean_9_2_5_2__Showcase.lean`, `Lean_9_2_5_2__Missing.lean`, `Lean_9_2_5_2__Roots.lean`, `Lean_9_2_5_2__Rouche.lean`, `Lean_9_2_5_2__Brouwer.lean`, `Lean_9_2_5_2__Jensen.lean`, `Lean_9_2_5_2__RoucheZeros.lean`, `Lean_9_2_5_2__Euler.lean` · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

*Dec 10, 2026.* Brennan: "any proof that's already geometrical, that's a nice geometrical proof, I think
would be a perfect showcase or an example on how this language works." Then: "But I wanna show that it's robust ...
people might think, 'Oh, of course, a geometric proof' ... what I'm trying to show is not only does ... our system
make ... porting geometric proofs in easy, it also is good for ... just standard proofs, like ... just doing the job
of proving things."

*Dec 12, 2026 (move set 2.0, Brennan: "Drop those that you choose"):* yield part bound and yield root of zero were dropped as copies (Mathlib's `le_add_of_nonneg_right`, `List.prod_eq_zero_iff`); their lemmas are now `sq_le_of_add_sq_eq`, `fst_sq_le_size2` and `root_of_P_eq_zero`. See [MOVES-VS-MATHLIB.md](../../../../docs/MOVES-VS-MATHLIB.md). The story below keeps the names it had when written.

**The result.** Seven known theorems, each proved in Lean, most of them twice: as a chain of moves and as a plain
core-Lean proof. On the three picture proofs the moves say what the picture says, at about the plain proof's length.
On the four standard ones, the moves help in two (the geometric series and Cauchy–Schwarz read as one climb seen two
ways, and as sizes multiplying) and help nowhere in two (AM–GM, √2). Those two name the moves we are missing. Cauchy–
Schwarz in moves is also longer than the plain proof, which names a third missing move.

**Round 2 (Dec 10, later): the three missing moves are built, and they close all three gaps.** (build
the missing moves, then hull, push and bisect). With **drop**, **discriminate** and **descent**, AM–GM goes from no
move to one line, as short as the plain proof; √2 goes from no move to 9 lines against the plain 16; Cauchy–Schwarz
becomes split, relative turn, drop (3 lines; the plain proof is still 1). Push, from 9.2.5.1, also turns one of the
fundamental theorem's hypotheses into a move. See [Round 2](#round-2-the-missing-moves-built-dec-10).

Later the same day drop became **yield part bound** and discriminate **yield bound by
discriminant**, under the naming scheme on [9.2.5](../README.md#shortcuts-named-chains-of-moves-draft); the old Lean names stay as aliases.

**Round 3 (Dec 10, later): Gauss–Lucas is proved in moves, and the fundamental theorem's leash is proved in its size
form.** Gauss–Lucas (critical points lie in the hull of the roots) is split, hull, read,
with one new candidate move for the case where the critical point is itself a root. For the fundamental theorem, the
top term wins on a big circle and keeps the polynomial within 45° of zⁿ, now proved from the coefficients; what is
still a hypothesis is turning that 45° bound into the whole-number angle readings morph counts. See
[Round 3](#round-3-gausslucas-and-the-fundamental-theorems-leash-dec-10).

**Round 4 (Dec 10, evening): Rouché's theorem is proved in moves, and the angle reader is built.** Brennan: start
step two with a proof that is mostly ours and might help Lee–Yang. Rouché (a big term holding a smaller one on a
leash keeps the turn count) is four steps: yield within 45, a bridge, the new **yield octants at most one apart by closeness within eighth turn**, and morph. Three
of the four were already built; the fourth is the reader round 3 was missing, which reads a point as one of eight
directions exactly over the fractions. See [Round 4](#round-4-rouchés-theorem-and-the-angle-reader-dec-10).

**Round 5 (Dec 10, night): Brouwer's fixed point theorem in the plane is proved in moves, and Rouché's own bound
with it.** A map of the disc into itself with no fixed point would have to turn round the rim once and also not at
all. The rim step needed Rouché with the full 90° leash, so a new move, **blend**, takes a long leash as 45° hops; a
second new candidate, **yield winding number of constant loop equal zero**, says a point standing still turns zero times. See
[Round 5](#round-5-brouwers-fixed-point-theorem-and-rouchés-own-bound-dec-10).

**Round 6 (Dec 10, night): Jensen's inequality is proved in moves, in 2 lines against the plain proof's 5.** The
first try in moves was longer than the plain proof (7 lines), which pointed at a missing move: the hull move with a
slanted floor, **yield bound by line** (new candidate). With it Jensen is one line of setup and one of arithmetic. See
[Round 6](#round-6-jensens-inequality-dec-10).

**Round 7 (Dec 11): Rouché now counts zeros, not just turns.** The
missing link was the argument principle, built here for a polynomial given by its roots: directions add when you
multiply, so a polynomial turns once round a loop for every root inside. With it, Rouché's leash gives "same number
of roots inside", and "no turns at the edge, so no root inside" is a theorem. One new candidate, **yield winding number of product equal sum of winding numbers**.
See [Round 7](#round-7-rouché-counting-zeros-dec-11).

**Round 8 (Dec 11): Euler's identity, reworked in moves.** Brennan: "I know we do have a proof of Euler already ...
we might just need to rework that one." The old proof (0.3.4) walks (1 + iπ/n)ⁿ in coordinates and needs five steps,
two of them a triangle inequality and chord ≤ arc. In moves the walk is a helix: the stretches multiply, the turns
add, and the point is read by its size and its turn. Those two steps drop out. The moves proof is 2 lines on top of
four reads of 21 lines; the old proof is about 35 lines of written argument. See
[Round 8](#round-8-eulers-identity-reworked-in-moves-dec-11).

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
1 on dial m − 1, `geo_is_climb`), and the same climb's **stretch** is m^n (`slope_of_circK_power_equal_power_of_slope`, **slope_of_iterated_affine_map**). Reading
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

One proof per fact: the plain proofs named on this page (`odd_squares_plain`,
`geometric_plain`, `cauchy_schwarz_plain`, `am_gm_plain`, `sqrt2_plain`) proved the same statements as the moves
proofs, so the library now keeps only the moves proofs. The page keeps the plain proofs' descriptions and line
counts as the record of the comparison.

## Side by side

| Proof | Kind | Moves used | Lines, moves (proof only) | Lines, plain core Lean | Plain Mathlib, as known | Where the moves don't help, and the move that would |
|---|---|---|---|---|---|---|
| odd squares | picture | unwrap (telescope) | 3 | 2 | an induction | — |
| Pythagoras | picture | split (turning keeps size) | 4 | 1 | coordinates make it the definition of length | the plain one is shorter; the moves add why the middle is a square |
| fundamental theorem of algebra | picture | morph, unwrap; round 2 adds push (`fta_huge`); round 3 proves the leash's size form (`polynomial_within_eighth_turn_of_leading_term`) | 3, with the analysis as hypotheses | none possible | `Complex.exists_root` (Liouville) | the continuous morph (needs real numbers) |
| geometric series | standard | climb, slope_of_iterated_affine_map, read | 5 | 2 | `geom_sum_mul` | longer by the climb's definition; it buys the meaning |
| Cauchy–Schwarz (plane) | standard | split, bend's relative turn; round 2 adds drop | 5, now 3 | 1 | `inner_mul_le_norm_mul_norm` | was **drop a part** (built); still 2 lines longer, spent unfolding the pair into its parts |
| AM–GM (two numbers) | standard | none; round 2: discriminate | —, now 1 | 1 | `nlinarith [sq_nonneg (a - b)]` | was the **discriminant reading** (built as discriminate) |
| √2 irrational | standard | none; round 2: descent | —, now 9 | 16 | `irrational_sqrt_two` | was **descent** (built) |
| Rouché (dog on a leash) | standard | round 4: yield within 45, yield octants at most one apart by closeness within eighth turn (new), morph | 5, plus 73 for the reader, built once | not written (it would be the reader and morph again, unnamed) | not checked | the angle reader: **yield octants at most one apart by closeness within eighth turn** (new candidate, built) |
| Rouché, counting zeros | standard | round 7: rot (to the first eighth), split's directions-add (`oct_mul`), yield winding number of product equal sum of winding numbers (new), unwrap (telescope), fold over the roots, yield winding number of constant loop equal zero, then round 4's `rouche` | 4 for Rouché itself; 11 for the argument principle; about 50 for the two new pieces, built once | not written | not checked | the step from turns to zeros: **yield winding number of product equal sum of winding numbers** (new candidate, built) |
| Euler's identity | standard | round 8: lift, climb (split's stretch part, `slope_of_iterated_affine_map`, and turns adding on dial 0), read the stretch (Bernoulli both ways), read the turn | 2 for the walk; 21 in its four reads, plus a 7-line helper | none (the old proof is on paper: about 35 lines of argument, 5 steps) | `Complex.tendsto_one_add_div_pow_exp` | the longest read, the stretch dying away, may be a move: **read a climb that dies away** (noted, not built) |
| Brouwer (plane) | picture | round 5: split (`rim_inward`), blend (new), yield octants at most one apart by closeness within eighth turn, morph (as `rouche_frames`), yield winding number of constant loop equal zero (new) | 6 | not written (the same steps, unnamed) | not checked | the rim's 90° leash: **blend** (new candidate, built) |
| Jensen's inequality | standard | round 6: yield bound by hull, inside yield bound by line (new) | 7, now 2 | 5 (`jensen_plain`) | `ConvexOn.map_sum_le` | the hull move with a slanted floor: **yield bound by line** (new candidate, built) |
| Gauss–Lucas | standard | round 3: split (`log_deriv`), yield bound by hull, read | 20, plus 17 in its two move steps | not written (the same steps, unnamed) | not checked | the case "the critical point is a root": **yield root of zero** (new candidate) |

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

## Round 3: Gauss–Lucas and the fundamental theorem's leash (Dec 10)

Brennan, Dec 10: "Do those two" (Gauss–Lucas, built with hull and our moves; finish the fundamental theorem of
algebra by winding so that the push/morph leash is no longer a hypothesis). Everything below is in
`Lean_9_2_5_2__Roots.lean`, core Lean, over pairs of fractions as complex numbers.

**Gauss–Lucas (`gauss_lucas`).** Picture first: the roots of a polynomial are pins in the plane; its critical points
(where the derivative is zero) are always inside the rubber band stretched round the pins. Stated with half-planes,
since a hull is where all the half-planes that hold it meet: if every root r has u·r ≤ M, every critical point w has
u·w ≤ M. The chain:

1. **split** (`log_deriv`): the derivative over the polynomial is a sum of 1/(w − r). Clearing the sizes instead of
   dividing gives D·conj(P) = conj(N·w − V), where N is a sum of sizes and V is the roots weighted by the same sizes.
   No division, so no case for w at a root yet.
2. **zero**: D(w) = 0 turns that into N·w = V.
3. **yield bound by hull** (`hull_V`, one `yield_bound_by_hull_step` per root): the weights are sizes, never below
   zero, so the weighted sum of roots stays in every half-plane that holds the roots: u·V ≤ M·N.
4. **read**: if N > 0, divide. If N = 0, w is itself a root (a repeated one), and **yield root of zero**
   (`yield_root_of_zero`, new candidate: a product is zero only at one of its factors) puts it in the half-plane.

The one case split, N > 0 or N = 0, is a nameable change of shape: the critical point sitting on a root or not.
`deriv_check` proves that D, built by the product rule, is the derivative: P(w + h) = P(w) + h·D(w) + h²·E.
That gives a fourth new candidate, **differentiate** (0 uses: the proof uses D, not the check).

*Coverage.* Of the proof's 68 lines (not counting `deriv_check`), about 60% are existing moves (split, hull and the
reading), about 30% is the new candidate yield root of zero, and the rest is bookkeeping (sizes are never below
zero). The textbook proof is a few lines because it divides by |w − r|² and assumes first that w is not a root; the
moves' version weights by sizes instead, so the root case appears as N = 0 rather than being set aside.

**The fundamental theorem's leash (`polynomial_within_eighth_turn_of_leading_term`).** Picture first: on a big enough circle the top term zⁿ is so much
larger than the rest of the polynomial that the polynomial's value is a short leash from zⁿ, and so can't get round
zero on its own. Proved:

1. **top term wins** (`top_term_wins`): for a monic polynomial of degree n with lower coefficients of size at most S,
   on a circle of radius R ≥ 1 with 2(nS)² < R², twice the gap's size² is below the top term's. One estimate for
   the whole circle. The gap is bounded by Horner's rule with **yield squared norm of sum at most square of summed norm bounds** (`yield_squared_norm_of_sum_at_most_square_of_summed_norm_bounds`,
   new candidate: sizes add at most, from Cauchy–Schwarz, so split and yield part bound).
2. **yield within 45** (`yield_within_45`, new candidate): a gap under 1/√2 of the reference keeps the value within
   45° of it (cos² of the angle above ½) and never 0.

So the leash `fta_huge` took as a hypothesis is now proved in its size form: on the big circle p(z) stays within 45°
of zⁿ. **What is still a hypothesis:** morph and push count whole-number angle readings, and turning "within 45°"
into "the readings stay a short leash apart" needs an angle reader, a move that reads a pair as one of p directions.
Over the fractions the eight directions (1, 0), (1, 1), (0, 1), … can be read exactly, but a reading of zⁿ that is
n times the reading of z needs directions finer than any fixed table, so the reader needs either real numbers or an
error budget that grows with n. That reader is the missing move; it is not built.

*Coverage.* Of about 104 lines, about 30% are the two new candidates (built on split and yield part bound) and about
40% are the Horner estimate. That estimate is a geometric series, S(1 + R + … + Rⁿ⁻¹), which **climb** already
reads; it was bounded by hand (`gb_le`), which points at a missing link between climb and size bounds.

**The plan from here**. Step one: prove out the moves on proofs that should come
easily (Gauss–Lucas and the fundamental theorem, this round). Step two: pick proofs where the moves already cover
about 90%, and use each to find the few new moves worth adding; avoid proofs where nearly every step would need
inventing. Start with the one most likely to help Lee–Yang ("if you can find a proof, it's mostly ours, and then has
something you think might be helpful for Li Yang, that would be a great one to start on").

Step-two candidates, with a rough guess at how much the current moves cover:

| Proof | Moves it would use | Rough coverage | Why it might help Lee–Yang |
|---|---|---|---|
| Rouché's theorem (two functions, one leash) | push, morph, yield within 45, yield squared norm of sum at most square of summed norm bounds | about 80%; missing the same angle reader. **Done in round 4:** three of four steps were ours; the reader was the new one | it is the winding route the Lee–Yang far piece would need: a big term holding a smaller one on a leash |
| Brouwer's fixed point theorem in the plane | morph, unwrap, yield zero product property of aggregate-style tests | about 70%; missing "a loop that shrinks to a point has turn count 0" as a move. **Done in round 5:** that move (yield winding number of constant loop equal zero) plus blend for the rim | a no-zero argument on a disc, the same shape as a lower bound held across a region |
| Jensen's inequality (convex functions and averages) | yield bound by hull, is unimodal | about 85%. **Done in round 6:** the hull move did the work; the new piece is its slanted-floor form, yield bound by line | a lower bound from convexity, one argument for a whole range |
| Jensen's formula (zeros and averages of log size) | split, the helix lift | about 40%; needs logarithms and averages round a circle | counts zeros inside a circle from sizes on it |

The maintainer named Jensen without saying which; both are listed.

## Round 4: Rouché's theorem and the angle reader (Dec 10)

Brennan: "if you can find a proof, it's mostly ours, and then has something you think might be helpful
for Li Yang, that would be a great one to start on." Rouché was the pick: the Lee–Yang far piece is a big term with a
smaller one on a leash.

**The plain picture.** Walk a dog round a lamp post. If the leash is always shorter than your distance to the post,
the dog goes round the post as many times as you do. Here you are g, the dog is f, and the leash is f − g.

**The chain** (`Lean_9_2_5_2__Rouche.lean`, `rouche`, 5 lines of proof):

1. **yield within 45** (round 3): a leash shorter than 1/√2 of your distance keeps the dog within 45° of you.
2. A bridge (`near_of_within`): that size bound, rewritten with Lagrange's identity (the stretch part of split), says
   the dot part beats the turn part both ways.
3. **yield octants at most one apart by closeness within eighth turn** (new candidate, `yield_octants_at_most_one_apart_by_closeness_within_eighth_turn`): two points within 45° read octants at most one step
   apart. The reader (`oct`) asks four sign questions (x, y, x − y, x + y) and needs no square roots or angles.
   Turning by 45° is exact over the fractions as (x, y) ↦ (x − y, x + y) (a turn plus a stretch by √2), so the
   eight octants are one octant turned (`oct_rot`), and the 45° fact is proved once, from octant 0
   (`near_from_zero`).
4. **morph** (9.2.5.1): readings a short leash apart keep the turn count.

A worked check in the file: the square of side 4, sampled at 16 points, turns once (eight octant steps), and the same
square shifted by (1/2, 1/3) turns once too, read through `rouche` rather than counted.

**Coverage.** By steps, three of four are moves we had (yield within 45, split, morph); the fourth is new. By lines,
the new reader is most of the file (73 of about 125 lines of Lean, not counting comments), but it is built once and
already used three times here (`fine_reading`, `rouche_near`, `rouche_frames`). This is the shape step two asked for:
mostly ours, with one move worth adding.

**What is still missing.**
- *Rouché's own bound.* This is the 45° form, |f − g| < |g|/√2. Rouché's bound is |f − g| < |g| (90°). Built in
  round 5 (`rouche_through_linear_interpolation`, new move blend).
- *Turn count to zero count.* The argument principle (turn count = zeros inside) is not built, so the theorem says
  "the same turn count", not "the same number of zeros".
- *The fundamental theorem.* The reader closes round 3's gap from 45° to readings. What remains there is the turn count
  of zⁿ round a circle (n turns), which with eight directions needs the circle's samples closer than 45°/n.
- *Fine curves.* Each curve must be sampled finely enough that neighbouring samples are within 45° (`FineCurve`).

**What could carry over to Lee–Yang** (the far piece's lower bound in the middle region,
[2.2.5](../../../2__shapes/2_2_5__shape-dial-survey/README.md)):
- *The middle region's last step is this theorem.* There F = F_g(ws) + J with |F_g(ws)| ≤ L, and the numbers put
  L/|J| at or below about 0.5 across the middle region, inside the 1/√2 ≈ 0.71 the 45° form needs. So once a lower
  bound |J| ≥ √2·L is proved, `rouche` turns it into "F turns as J does" along any fine sampled path, with no new
  argument. The open piece is still that lower bound on |J|.
- *The certified sweep's leash is the 90° one.* `gamma_rouche_cert.py` checks |Φ − K| < |K|; the 45° form asks for
  more, but round 5's `rouche_through_linear_interpolation` takes the 90° leash itself, so it carries over to the certificate's form too,
  given fine samples.
- *Exact winding counts.* The reader turns sampled angles into whole numbers with no floating point. The Lee–Yang
  turn counts (the helix comparison, the one-way winding of V) are counted in floating point today; with certified
  samples, the reader could carry those counts into Lean.
- *An idea for the lower bound, not tried.* |u|·|J| ≥ dot(u, J) for any direction u (Cauchy–Schwarz, already a move),
  so pieces of the integral that all point within 90° of one direction add up without cancelling. The far piece's
  twist is where a fixed u fails; a direction that turns with s is the open question.

## Round 5: Brouwer's fixed point theorem and Rouché's own bound (Dec 10)

Second of the step-two proofs.

**The plain picture.** Stretch a rubber sheet over a round table and put it back down on the table, folded, crumpled
or slid, but staying on the table. Some point ends up where it started. Why: if no point did, draw an arrow at every
point from where it was to where it went. Round the rim the arrows all lean inward, so walking round the rim the arrow
turns once. Walk round a smaller circle and the arrow still turns once, since nothing jumps. But on a tiny circle
round the centre the arrows all match the centre's arrow and don't turn at all. Once is not zero.

**The chain** (`Lean_9_2_5_2__Brouwer.lean`, `brouwer`, 6 lines of proof):

1. **split** (`rim_inward`): on the rim, 2·dot(−z, f(z) − z) = |z|² − |f(z)|² + |f(z) − z|², so a map into the disc
   that moves the point pushes it within 90° of −z.
2. **blend** (new move, `rouche_through_linear_interpolation`): Rouché with the full 90° leash. The straight blend (N − j)·g + j·f from one
   curve to the other has neighbouring frames within 45° once N is large enough (`yield_neighbouring_interpolation_steps_within_eighth_turn`); zoom keeps the
   reading, so the end frames read as g and f. So the arrows round the rim turn as −z does.
3. **morph** through the shrinking circles (`rouche_frames`): the turn count stays.
4. **yield winding number of constant loop equal zero** (new candidate): a single point's arrow turns zero times.

`yield_neighbouring_interpolation_steps_within_eighth_turn` is one inequality for every frame: with x = N − j and y = j, the frames' dot part is
x(x − 1)|A|² + y(y + 1)|B|² + (2xy + x − y)·dot(A, B), and x(x − 1) + y(y + 1) is (N² − 1)/2 plus (x − y − 1)²/2.
A worked check: the square of side 4 shifted by (3/2, 0) turns once, read through Rouché's own bound with 8 blend
frames over 64 samples; the 45° form can't do this one.

**Coverage.** By steps, three of four are moves we had (split, morph, the round 4 reader inside blend); blend and yield
no turns are new. Blend is one move that two proofs asked for (Rouché's own bound and Brouwer's rim), which is the
signal that it is worth keeping.

**What is discrete here.** The theorem samples the rim and the shrinking circles. "Nearby points move nearly the same
way" (continuity) is the hypothesis that every frame is a fine curve and neighbouring frames are within 45°. So it
reads: some sampled point is fixed, or the sampling is too coarse. The continuous theorem needs real numbers.

**What could carry over to Lee–Yang.** Less than Rouché. Brouwer runs "turns once at the edge, so a zero inside";
Lee–Yang needs the other direction, "no turns at the edge, so no zero inside", which is the argument principle, not
built. What does carry over is blend: the certificate's 90° leash can now be fed to `rouche_through_linear_interpolation` as it stands.

## Round 6: Jensen's inequality (Dec 10)

Third of the step-two proofs. The maintainer named Jensen without saying which; this is the inequality. Jensen's formula
(zeros counted from average log size round a circle) needs logarithms and averages round a circle and was not tried.

**The plain picture.** Take a bowl-shaped curve and a ruler that touches it at one point and lies under it everywhere
else. Hang weights at some points of the curve. Their balance point is above the ruler, because every weight is.
Put the ruler's touching point at the balance point's left-right position and that says: the average height of the
curve is at least the curve's height at the average position.

**The chain** (`Lean_9_2_5_2__Jensen.lean`, `jensen`, 2 lines of proof):

1. **yield bound by line** (new candidate, `yield_bound_by_line`): points on or above the line y = s·x + b have their
   weighted average on or above it. It is the hull move (`yield_bound_by_hull_below`) on the heights above the line,
   plus the line's average being the line at the average (`wsum_line`, one induction).
2. Arithmetic: put the touching line's intercept in, and the weighted sum of x is the average times the total weight.

A worked case, `jensen_square`: for φ(x) = x² the touching line at m has slope 2m, the line sits under the curve
because (x − m)² ≥ 0, and Jensen says the average of the squares is at least the square of the average (the spread is
never negative). Checked on the points 3 and 7.

**Lines against the plain proof.** The plain proof (`jensen_plain`) is one induction carrying the line and the weights
together: 5 lines. The first moves proof used the hull move directly and had to take the line off and put it back:
7 lines, longer than plain. Following the standing rule that a longer proof may mean a missing move, the slanted-floor
form was lifted out as its own move, and Jensen in moves is 2 lines. Yield bound by line is also the shape of every
"a convex thing stays above its tangent" argument, so it should have more uses than this one.

**Coverage.** By steps, the hull move was already on the list and did the real work; the line's average and the
slanted floor are the new pieces. That matches the guess of about 85%.

**What could carry over to Lee–Yang.** Little directly. Jensen bounds an average from below; the far-piece bound needs
a size at every point of the middle region, not on average. Two things may matter later. Yield bound by line is a
lower bound from a line under a curve, and if log of the far piece's size is convex along a path in s (not checked),
it would give a one-argument lower bound along that path from its ends, which is the global shape Brennan wants. And
Jensen's formula, not built, is the zero-counting tool closest to the argument principle Lee–Yang needs.

## Round 7: Rouché counting zeros (Dec 11)

Brennan, Dec 11: "Let's work on the rouche proof now." Rounds 4 and 5 proved Rouché as "f and g turn the same number
of times round the loop". The theorem as it is usually stated says more: f and g have the same number of zeros inside.
The link between turns and zeros is the argument principle, and that is what this round builds.

**The plain picture.** Stand at a point r and watch someone walk once round a loop. If you are inside the loop you
turn round once to keep facing them; if you are outside you sway and come back, turning zero times. A polynomial with
roots r₁, r₂, … is the product of the arrows from each root to the walker, and when you multiply arrows their
directions add. So the polynomial's arrow turns once for every root inside the loop. Rouché's leash says two
polynomials turn alike, so they have the same number of roots inside. Turned round: if the polynomial doesn't turn at
all, no root is inside.

**The chain** (`Lean_9_2_5_2__RoucheZeros.lean`):

1. **Directions add, read in eighths** (`oct_mul`): the product's eighth is the two eighths added, or one more. Proved
   once, globally: turn both arrows into the first eighth with `rot` (round 4's 45° turn, which commutes with
   multiplying), where two directions under 45° multiply to one under 90° (`oct_mul_zero`, one product inequality).
2. **yield winding number of product equal sum of winding numbers** (new candidate, `yield_winding_number_of_product_equal_sum_of_winding_numbers`): round a closed loop, the product of two arrows turns as many
   times as the two together. Each step of the product is the two steps plus the change in the "one more" bit, and
   that bit's changes **unwrap** (telescope) to zero round a closed loop. The two arrows must step at most one eighth
   at a time; the product needs nothing of its own.
3. **The argument principle** (`argument_principle`): a **fold** of yield winding number of product equal sum of winding numbers over the root list, starting from
   the constant 1, which turns zero times (**yield winding number of constant loop equal zero**, round 5; its second use).
4. **Rouché counting zeros** (`yield_zero_count_by_pointwise_closeness_within_quarter_turn`, 4 lines; recorded Dec 11 as the candidate move **yield
   zero count by leash**, Brennan's "Yes." to keeping "compare with a simpler polynomial and borrow its zero count"
   as a move; it has no use yet beyond its worked check, and the Lee–Yang comparison would be its first): round 4's `rouche` gives equal turns; the argument principle
   turns each side into 8 times the number of roots inside. And `no_root_inside`: zero turns means no root inside.

A worked check: the square of side 4 round 0, sampled at 64 points; g has roots at 1/2 and −1/2 + i/2 (inside) and 5
(outside); f has each root nudged by up to a fifth. g turns 16 eighths (two full turns), and `yield_zero_count_by_pointwise_closeness_within_quarter_turn` reads off
that f has two roots inside without finding them. All checked by `decide` in the kernel.

**Coverage.** Of the four steps, two are moves we had (fold, rouche) and one leans on moves we had (rot and unwrap
inside yield winding number of product equal sum of winding numbers); the new piece is yield winding number of product equal sum of winding numbers, with directions-add as its core. Yield no turns gets its
second use, from a different proof than the one it was built for.

**Lines.** Rouché itself is 4 lines; the argument principle is 11; the two new pieces are about 50 lines between them,
built once.

**What could carry over to Lee–Yang.** The direction Lee–Yang needs, "no turns at the edge, so no zero inside", is
now a theorem, and the turn count it starts from can come straight from `rouche` or `rouche_through_linear_interpolation` once the far-piece
lower bound is proved. One gap is still open and should be said plainly: here a polynomial is given by its roots.
The Lee–Yang polynomial is given by its coefficients, and its roots are not fractions, so turning "it has these
coefficients" into "it is this product of root arrows" needs the factorisation, which is the fundamental theorem of
algebra, and the core has that only with analytic hypotheses (`fta_huge`, round 2). So for Lee–Yang the chain is:
far-piece bound (open) → equal turns (proved) → equal zeros (proved, given the factorisation).

**The Mathlib side (Dec 11).** Brennan, on which way to close that gap: "Use Mathlib". Mathlib v4.37.0-rc1 has no
argument principle and no Rouché theorem by name, but it has every part, including the factorisation the core
lacks: `extract_zeros_poles` writes a function analytic on a closed disc as ∏ (z − u)ⁿ times a function with no
zeros there. [`MathlibMap/ArgPrinciple.lean`](../../9_1_4__mathlib-map/MathlibMap/ArgPrinciple.lean) puts the parts
together and passes the Mathlib build (standard axioms only): `argument_principle` (the circle integral of f′/f is
2πi times the zeros inside, with multiplicity), `rouche` (‖f − g‖ < ‖g‖ on the edge gives the same count) and
`no_zero_of_rouche` (if g has no zero in the disc, neither has f). It needs no listed roots and no samples, so it
applies to the Lee–Yang transform, which is an integral (an entire function), not a polynomial; the paragraph above
calls it a polynomial, which was loose. The comparison function is already there too: `LeeYangWinding.mom_ne_zero`
proves the Kummer model has no zeros in the right half-plane when a ≤ p. So the Lee–Yang chain is now: the bound
‖F − M‖ < ‖M‖ on circles in the half-plane (open; it is the step from the model to the real weight that `LeeYangWinding` leaves open) → no zeros
(proved, `no_zero_of_rouche`). This is a Mathlib-side proof in ordinary analysis, not in moves. Later on Dec 11
The maintainer said "Test it". The Rouché theorem now also takes the weaker hypothesis that F/M stays off the negative
real axis (`rouche_slit`, `no_zero_of_rouche_slit`), and with a Kummer model whose A is set by one formula,
A = 1 + (p − 1)(a + 1)/2 with B = a, that hypothesis holds numerically across the whole open strip for every p
tested from 1.01 to 20, though not past p ≈ 23 ([N3, the Kummer leash](../../../2__shapes/2_2_5__shape-dial-survey/README.md)).

## Round 8: Euler's identity, reworked in moves (Dec 11)

Brennan, Dec 11: "Well, I know we do have a proof of Euler already, so I'm not sure if, um we might just need to
rework that one." The proof index lists the old one ([0.3.4](../../../0__trunk/0_3_4__euler-identity/README.md),
section 3) and the discrete Lean version (3.1.5); both stay as they are. This round writes the first one again in
moves, in `Lean_9_2_5_2__Euler.lean`.

**The plain picture.** Walk n small steps, each one a little sideways turn of length θ/n. Each step pushes you a
hair off the circle and turns you by a small angle. Two things happen at once: the little overshoots multiply, and
the little turns add. The overshoots multiply to almost nothing, and the turns add up to θ. So after n steps you are
at distance about 1, turned by about θ, and at θ = π that is the far side of the circle, −1.

**The chain.**

1. **Lift** (`climbC`): one step is the point 1 + it, with t = θ/n. **Climb**: n steps, each a product.
2. **The stretches multiply** (`euler_size`, 4 lines): split's stretch part (`size2_cmul`) at each step, carried
   up the climb, and read as the climb of t² on dial 1 (`slope_of_iterated_affine_map`): the squared size is (1 + t²)ⁿ.
3. **The turns add** (the core's `wpow_on_dial_zero`): on the helix the height is the climb of the one-step turn a on
   dial 0, which is n·a.
4. **Read the stretch: it dies away** (`euler_stretch_dies`, 10 lines and a 7-line helper): Bernoulli both ways.
   (1 + y)ⁿ ≥ 1, and (1 + y)ⁿ(1 − ny) ≤ 1, because (1 + y)ⁿ(1 − y)ⁿ = (1 − y²)ⁿ ≤ 1 and (1 − y)ⁿ ≥ 1 − ny. With
   y = θ²/n² the squared size sits between 1 and 1/(1 − θ²/n).
5. **Read the turn** (`euler_turn`, 5 lines): if one step turns by a with t − t³/3 ≤ a ≤ t, the height n·a sits
   between θ − θ³/(3n²) and θ.
6. **The walk** (`euler_walk`, 2 lines): steps 2 to 5 together. Both reads pinch as n grows, to size 1 and turn θ;
   at θ = π, the half turn.

**Side by side.**

| | Old proof (0.3.4, on paper) | In moves (Lean) |
|---|---|---|
| Steps | 5: right triangle, stretch, turn, triangle inequality with chord ≤ arc, θ = π | 4 reads under one 2-line walk |
| Length | about 35 lines of argument | 2 lines for the walk, 21 in the reads, plus a 7-line helper (`pow_le_one_of`) |
| Answer read as | a point in the plane, within 3θ²/(2n) of u(θ) | a size in [1, 1/(1 − θ²/n)] and a turn in [θ − θ³/(3n²), θ] |
| Analysis taken in | sin x < x < tan x and chord ≤ arc, from the circle | one step's turn bound, t − t³/3 ≤ a ≤ t, as a hypothesis |

The two lengths are not the same kind of count: one is written prose, the other Lean tactic lines checked by the
kernel. What the side by side does show is that two steps of the old proof are gone. They were there only to turn
"size near 1, turn near θ" into "point near u(θ)". In moves the point is its size and its turn, so the answer is
read in that form and the conversion never comes up. Read back into the plane, it would need chord ≤ arc again.

**What the length says.** The longest piece is the stretch read, 17 lines with its helper, against 2 for the walk.
the project's rule is that a long stretch may mean a move is missing. This one reads as a move: a climb on dial 1 of a
small amount y stays pinned near 1 while ny is small. It has one use, so it is noted here as a possible candidate,
**read a climb that dies away**, and not built.

**Coverage.** Lift, climb, split's stretch part and stretch climb are moves we had; the turn read is one line of
arithmetic on dial 0. The stretch read is the only new work.

## Other good candidates, likeliest to read well first

1. The intermediate value theorem by **bisect** (built Dec 10 in its whole-step form, 9.2.5.1): halve the range,
   keep the half with the sign change. The continuous form needs real numbers.
2. Rouché's theorem itself: morph with the leash measured by size (**pad**, round 5); done in round 4 (45° form),
   round 5 (90° form) and round 7 (counting zeros).
3. The sum of a polygon's turning angles is one full turn: unwrap round a closed convex path.
4. Pick's theorem or the shoelace area: a fold of cross products round a closed path.
5. Brouwer's fixed point theorem in the plane, by winding: done in round 5.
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
  quarter-turn condition on every pushed step. Round 3's `polynomial_within_eighth_turn_of_leading_term` proves the leash's size form (within 45° of zⁿ
  on a circle with 2(nS)² < R², R ≥ 1); the step from that to whole-number angle readings is not proved.
- Gauss–Lucas (round 3) is over pairs of fractions, for a monic polynomial given by its list of roots, in
  half-plane form; the polynomial's coefficients do not appear. The fundamental theorem's leash takes the polynomial
  by its lower coefficients, with the circle's points on a circle of fraction radius R (size² = R²).
- Rouché (round 4) is the discrete, 45° form, over pairs of fractions: two closed curves given by n samples each,
  every sample nonzero and within 45° of the next (`FineCurve`), with the leash 2·|f − g|² < |g|² at every sample.
  The conclusion is equal turn sums of the octant readings, not equal zero counts (the argument principle is not
  built). `rouche_frames` takes its in-between frames and their fineness as hypotheses. The worked square check is
  computed by `decide` in the kernel.
- Rouché's own bound (`rouche_through_linear_interpolation`, round 5) needs dot g f > 0 at every sample, enough blend frames (`Room`: 2N·|wedge|
  below (N² − 1) times the smaller size²) and every blend frame a fine curve (a hypothesis). Brouwer (round 5) is the
  discrete form described in the round; the rim samples must go round the centre (−z has a nonzero turn sum), which
  is a hypothesis, and the worked checks are computed by `decide` in the kernel.
- Jensen (round 6) is the finite, weighted form over the fractions, with nonnegative weights and convexity taken as
  a supporting line at the weighted average (a line under the curve touching it there), not the chord form. For
  convex functions on an interval the two agree, but getting the line from chords needs a limit of slopes, which
  the finite core does not build.
- Rouché counting zeros (round 7) is for monic polynomials given by their list of roots, on a sampled closed loop
  that misses every root. Its hypotheses: each root's arrow and each partial product's arrow steps at most one
  eighth between samples (`Fine`, `TailsFine`), and the loop goes round each root once or not at all (a simple loop,
  turning the positive way; `winding` is 0 or 8). "Inside" means the loop goes round the root (winding 8). A
  polynomial given by coefficients would need the factorisation first (see the round). The worked check is computed
  by `decide` in the kernel.
- Euler in moves (round 8) is over the fractions. Its one hypothesis is a single step's turn bound,
  t − t³/3 ≤ a ≤ t (the turn a of the step 1 + it), which the old proof gets from sin x < x < tan x; nothing here
  proves it. Steps are at most 1 long (t² ≤ 1), and the stretch bound says something once θ² < n. The limit
  itself (n → ∞) is not taken in Lean: the theorems are the bounds for each n. The answer is a size and a turn;
  turning it into a point in the plane would need chord ≤ arc, which is not built here.
- The Mathlib-side argument principle and Rouché (Dec 11) assume the functions are analytic on a neighbourhood of the
  closed disc (`AnalyticOnNhd`), the radius is positive and, for the argument principle, there is no zero on the edge;
  the circle integral is Mathlib's. Nothing is sampled.
- The coverage figures in round 3 are rough counts of Lean lines, sorted by hand into existing moves, new candidates
  and bookkeeping.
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
- **Known (round 3).** Gauss–Lucas (Gauss, Lucas 1874) and the logarithmic-derivative proof are standard; the
  top-term estimate and the 45° keep are the usual estimates behind Rouché's theorem. Clearing sizes instead of
  dividing, so that the root case is N = 0, is a reframing.
- **Known (round 4).** Rouché's theorem (1862) and the dog-on-a-leash lemma (Poincaré–Bohl) are classical; the discrete
  form, with each step under a quarter turn, is the standard one behind certified winding-number computations, and
  reading directions by sign tests (octants) is standard in computational geometry. Turning by 45° as
  (x, y) ↦ (x − y, x + y) to prove the octant fact once is a small reframing. The remarks on Lee–Yang are ours and
  untested.
- **Known (round 5).** Brouwer's theorem (1910) and its winding proof in the plane are classical; so is getting
  Rouché's 90° form by deforming one curve into the other along a straight line. The blend's one-inequality bound
  on the number of frames is a short computation of ours; no novelty is claimed.
- **Known (round 6).** Jensen's inequality (Jensen 1906) and its supporting-line proof are classical. Lifting
  "points above a line average above it" out as a named move is a reframing of the proof language, not of the
  mathematics. The remarks on Lee–Yang are ours and untested.
- **Known (round 7).** The argument principle (Cauchy) and Rouché's theorem counting zeros (1862) are classical, and
  so is "winding numbers add under multiplication". Proving the octant form of directions-add by turning both
  arrows to the first eighth is a small reframing of ours. The remarks on Lee–Yang are ours and untested.
- **Known (round 8).** Euler's identity and the compound-interest limit (1 + iθ/n)ⁿ → e^{iθ} are classical, and so
  are the bounds used (Bernoulli, arctan t ≥ t − t³/3). Reading the walk as a helix, with stretches multiplying on
  dial 1 and turns adding on dial 0 so that the plane conversion drops out, is a reframing of ours; polar form for
  this limit is itself standard.
- **Known (Mathlib side, Dec 11).** `MathlibMap/ArgPrinciple.lean` is textbook analysis assembled from Mathlib's own
  theorems; as far as we know Mathlib v4.37.0-rc1 has neither the argument principle nor Rouché's theorem by name, so the
  formal statements may be useful there, but the mathematics is not new.
- **New.** Nothing in the mathematics. The three missing moves (drop a part, discriminant reading, descent) were
  findings about the proof language, not about mathematics; building them closed the gaps they named.
