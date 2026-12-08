# Continued fractions: exact numbers you can compare and stream (Dec 8, 2026)

**Tree [0.9.2-S](../../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.9 Fractions underneath › 0.9.2 Continued fractions · result and bound (C142, C143) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

Brennan, Dec 8, 2026 (math channel, on a voice call): "I was really looking more for a way to avoid writing decimals
with expansions, as opposed to another way to write fractions." Decimals are easy to compare, but "you can't write them
all the way out to full precision." Then: "I want to look at continued fractions as being the numbering system...
maybe the one I want to look at using the most." Later on the same call he set the rule for using them: "whatever the
clearest for the proof is would be the way to go because I'm wanting to show the insight", and "seeing something
geometrically allows you to understand it much better."

Lean: [`Lean_0_9_2__ContinuedFractions.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_9_2__ContinuedFractions.lean)
(28 theorems, no `sorry`, every number a whole number or a fraction). Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **25 of 25 pass** (exact fractions and exact square roots; 400-digit
decimals only as an outside reference). Pictures: [`figures.py`](figures.py) → [`figures/`](figures/).

> **Names:** [a₀; a₁, a₂, ...] means a₀ + 1/(a₁ + 1/(a₂ + ...)). The a's are its **terms**; everything after a term
> is that term's **tail**. Stopping early gives a **convergent**. A **pull class** is the class of 0.4.4.5.1 and 0.9.1:
> pulls whose ratio is the square of a fraction. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

## The result first

**Continued fractions do what Brennan wanted from them: they are exact, they compare term by term like decimals, and
square roots repeat instead of running on. The shift from a value to its slope is free (raise the first term by one),
but composing is not term by term: it runs as a stream of simple moves (Gosper's algorithm), and a result repeats
exactly when the two inputs share a pull class, or when both slopes are pure roots.**

So they fit best as the theory's way to *write and compare* numbers, while composing is proved in fractions or prime
exponents, where it is plain arithmetic (section "Which notation for which proof").

## The geometry: a count of squares

![Cutting squares from a rectangle](figures/1-squares.png)

*Left: a 30 by 13 rectangle. Cut the biggest squares you can (2 of side 13), then the biggest squares from what is
left (3 of side 4), then again (4 of side 1). Nothing is left, so 30/13 = [2; 3, 4]. Right: a √2 by 1 rectangle. One
square, then 2, then 2, and the leftover is always the same shape as the strip before it, so the 2 repeats forever:
√2 = [1; 2, 2, 2, ...].*

This is Euclid's algorithm drawn, and it is the whole idea of the notation. A fraction's rectangle runs out of
leftover, so its expansion ends (`euclid_value`, Lean: Euclid's quotients give back p/q exactly, in the canonical form
`euclid_good`). A square root's rectangle comes back to a shape it has already had, so its expansion repeats; that
every repeating expansion is a square root of a fraction plus a fraction, and back, is Lagrange's theorem (1770; known,
cited, checked for √2, √3, √5, √6, √7, √13, √19 and √61 here). Writing √2 as [1; 2̄] is exact and finite, which no
decimal and no fraction can be. Every square root's repeating block ends in twice its first term (check), and the
block's end gives Pell's equation: for 61 the first block gives 29718² − 61·3805² = −1 and the second
1766319049² − 61·226153980² = 1 (check).

e has a pattern too, [2; 1, 2, 1, 1, 4, 1, 1, 6, ...] (Euler, checked to 40 terms). π has none known:
[3; 7, 15, 1, 292, 1, 1, 1, 2, ...]. So continued fractions finish some endless decimals, not all.

## Comparing: term by term, flipping every other term

![Why every other term flips, and the zigzag of √2's convergents](figures/2-comparing.png)

*Left: every number from 2 to 3 starts [2; ...]. The second term then picks a slot, and a bigger second term means a
smaller number, because 2 + 1/x shrinks as x grows. Right: cut √2 short after 0, 1, 2, ... terms and the stopped value
lands below, above, below, above √2, each time much closer: 1, 3/2, 7/5, 17/12, 41/29, 99/70.*

**The rule:** read both expansions from the left. The first place they differ decides. At an even position (the
first term, the third, ...) the bigger term is the bigger number; at an odd position the bigger term is the smaller
number. A missing term counts as infinitely big. So 30/13 = [2; 3, 4] beats 23/10 = [2; 3, 3], and [2; 3, ...] beats
[2; 4, ...].

In Lean (`compare_rule`): a canonical tail is above 1 (`tail_gt_one`), so [a; tail] lies in [a, a + 1)
(`at_least`, `below_next`), the first terms decide when they differ (`first_term_decides`), and when they agree the
larger tail gives the smaller number (`inv_flip`); together, by induction down the expansion, this is the rule above,
proved for every pair of canonical expansions. For fractions, Euclid's terms are canonical, so two fractions compare by
their terms alone, with no decimals and no cross-multiplying (`fractions_compare`). Checked on 20000 random pairs.

Like decimals, one term pins about one decimal digit: 0.96 terms per digit for typical numbers here, against Lochs'
constant 0.97 (Lochs 1964), and about 41% of a typical number's terms are 1 (Gauss–Kuzmin; checks). Unlike decimals,
each convergent is the best fraction for its size (classical; Khinchin), which is why the zigzag closes so fast.

## The shift is free; every dial reads as dial 1

The operation's lift, 1 + k·(a ∘ₖ b) = (1 + k·a)(1 + k·b), reads each element by its slope m = 1 + k·a. On
[0.9.1](../0_9_1__prime-exponents/README.md) that shift was the expensive step: adding 1 scrambles a prime
factorisation. Here it is free. On dial 1, the slope 1 + a is a's expansion with its first term raised by one
(`shift_bumps`): a = [0; 2, 2, 2, ...] = √2 − 1 has slope [1; 2, 2, 2, ...] = √2. Any dial reads as dial 1 once each
element is written by k·a, since k·(a ∘ₖ b) = (k·a) ∘₁ (k·b) (`dial_reads_one`). So in continued fractions, value and
slope cost the same to write.

## Composing: a stream, not term by term

![Composing as a stream, and which results repeat](figures/3-composing.png)

*Left: composing √2 with √3 on dial 1. Terms of the answer come out while terms of √2 and √3 go in, about one out for
every three in. Right: the first 26 terms of five results. Green rows repeat; the orange row shows no repeat in 300
terms.*

The cost the shift saved comes back here. Composing multiplies slopes, and multiplying two continued fractions has no
term-by-term rule. It does have a stream (Gosper 1972, HAKMEM item 101). Keep eight numbers; with x = p/q and y = r/s
they stand for

  z = (a·pr + b·ps + c·qr + d·qs) / (e·pr + f·ps + g·qr + h·qs).

The operation starts at (k, 1, 1, 0 | 0, 0, 0, 1), that is z = (k·xy + x + y)/1 (`start_is_op`). Reading a term of x
or of y, and writing a term of z, are each a fixed move on the eight numbers that keeps z's value (`read_x`,
`read_y`, `write_z`), and an input that runs out keeps only its far corners (`x_ends`). The algorithm writes a term of
z as soon as all four corners agree on it, and otherwise reads from whichever input leaves them further apart. That
deciding rule is run in checks.py, not proved: on 300 random fraction pairs on dials 1, 2, 3 and −1 the stream gives
exactly a ∘ₖ b, and on five pairs of square roots it matches 400-digit decimals for 60 terms. No decimal is ever
formed.

**The stall (a bound, kept).** (−1 + √2) ∘₁ (−1 + √2) = 1 exactly (`stall_example`: the slopes are √2 and √2, whose
product is 2; in Lean this is only the algebra, and since no fraction squares to 2 its hypothesis can't be met
there, so the theorem is empty as stated and the stall itself rests on the check). The stream can never write that answer's first term: every input term it reads narrows z towards 1
from both sides, and it never learns which side of 1 the answer is on. It read 3000 terms without writing one (check).
This is the known blind spot of continued-fraction arithmetic: when two endless inputs compose to a fraction, the
stream cannot finish.

## Which results repeat: the pull classes again

A number repeats exactly when it is a + b√w with fractions a, b (Lagrange), and w's class, its squarefree part, is a
pull class of [0.4.4.5.1](../../0_4_4__operation-at-levels/0_4_4_5__gain-lose/0_4_4_5_1__pull-by-position/README.md).
Written that way, composing has a plain formula (`compose_coeffs`):

  (p + q√w) ∘ₖ (r + s√v) = (p + r + kpr) + q(1 + kr)·√w + s(1 + kp)·√v + kqs·√(wv).

Three cases follow:

- **Same class** (v = w): the result stays in a + b√w, so a repeating expansion composes to a repeating one or to a
  fraction (`same_class`); a fraction composed with a root keeps the root's class (`fraction_keeps_class`). √2 ∘₁ √2 =
  2 + 2√2 = [4; 1, 4, 1, ...]; 1/3 ∘₁ √2 = [2; 4, 1, 1, 3, 4, 1, 1, 3, ...].
- **Different classes, pure-root slopes:** if both elements sit at the wall's height, k·p = k·r = −1, their slopes are
  k·q·√w and k·s·√v, the √w and √v parts vanish, and the result lies in the class of wv (`pure_roots`). The classes
  multiply, which is 0.9.1's parity rule: exponent arrows add, and a class is the arrow's odd part.
  (−1 + √2) ∘₁ (−1 + √3) = −1 + √6 = [1; 2, 4, 2, 4, ...].
- **Different classes, any other slopes:** the √w or √v part survives beside √(wv), the result needs four numbers
  (degree 4), and it cannot repeat. That "cannot" is field theory (a number of ℚ(√w, √v) is quadratic only inside one of
  its three quadratic subfields; known), not proved here; checked as no repeat in 300 terms of √2 ∘₁ √3 =
  √2 + √3 + √6 = [5; 1, 1, 2, 9, 47, ...].

So the square-root structure does show up on its own: **repeating expansions are closed under composing inside a pull
class, and two classes meet only through pure-root slopes, where they multiply.** Which class a repeating expansion
belongs to is not readable from its terms at a glance (√2 = [1; 2̄] and √8 = [2; 1, 4̄] share a class); it is the
squarefree part of the number under the root.

## Which notation for which proof

Brennan's rule from the call: use whichever notation makes the proof clearest, and show it geometrically where that
helps. What this page found, as a working guide:

![Which step is easy in which notation](figures/4-which-notation.png)

*Green easy, amber some work, red hard or impossible. Continued fractions win the shift, comparing and roots; prime
exponents win composing; plain fractions are the shortest to write and the easiest to compute with.*

- **Composing proofs:** fractions, or prime exponents when the proof is about slopes multiplying (0.9.1). Composing is
  plain arithmetic there and a stream here. On this page `compose_coeffs`, `same_class` and `pure_roots` are proved on
  exact forms a + b√w, not on terms.
- **Order, closeness and roots:** continued fractions. The comparison rule, the zigzag of convergents and the
  repeating roots are proved or shown in terms (`compare_rule`, `fractions_compare`).
- **Computing:** exact forms a + b√w (and fractions), with continued fractions as the way to display a result and to
  compare two results without decimals.
- **Pictures:** the rectangle of squares for an expansion; the grid of exponent arrows (0.9.1) for composing.

## How long it gets (a miss, kept)

I hoped the bracket form would be about as long as the fraction. It isn't: over every fraction p/q in lowest terms
with p, q ≤ 1000 (608383 of them), [a₀; a₁, a₂] averages 19.8 characters and 6.4 terms against the fraction's 6.8
characters, nearly three times as long (0.9.1's prime exponents: 13.5). The separators cost most of it. So for
fractions, write fractions. The bracket form earns its length where decimals never end: √2 = [1; 2̄] in 7 characters,
exactly, and about one term per decimal digit for numbers with no pattern.

## Converting between notations

- **Fraction → continued fraction:** Euclid. 30/13: 30 = 2·13 + 4, 13 = 3·4 + 1, 4 = 4·1, so [2; 3, 4].
- **Continued fraction → fraction:** fold from the right, 4 → 3 + 1/4 = 13/4 → 2 + 4/13 = 30/13; or run the
  convergent rule pₙ = aₙ·pₙ₋₁ + pₙ₋₂, qₙ = aₙ·qₙ₋₁ + qₙ₋₂ from the left.
- **Decimal → continued fraction:** take the whole part, subtract it, flip what is left, repeat. A decimal of n
  digits gives about n terms that can be trusted.
- **a + b√w → continued fraction:** the same steps done exactly, comparing with whole numbers by squaring
  (checks.py, `Q2`); the terms repeat.
- **Prime exponents ↔ continued fraction:** through the fraction: multiply out the primes, then Euclid; or Euclid
  back, then factor.
- **Value ↔ slope on dial k:** write the element by k·a; then raise or lower the first term by one.

## Where it stops

- **The stall:** two endless expansions whose result is a fraction can't be streamed to the end (above).
- **No term-by-term composing.** The operation multiplies slopes, and products of expansions have no rule on terms;
  the stream needs eight numbers of state that can grow.
- **Classes aren't visible in the terms.** The repeating block tells you a number is a + b√w, not which w up to
  squares, without undoing it.
- **Most numbers have no pattern** (π included, as far as anyone knows): their expansions are as endless as their
  decimals, about one term per digit.
- **Notation length:** about three times a fraction's (above).

## Assumptions

- Lean: core Lean 4 only, no `sorry`, standard axioms only. Terms are whole numbers, values fractions.
- The comparison theorem is for canonical expansions: every term after the first at least 1 and the last at least 2
  (`good`); Euclid's expansion is canonical (`euclid_good`, proved). Every fraction has one canonical expansion besides
  [..., n, 1] = [..., n + 1]; uniqueness is checked, not proved.
- The Gosper moves are proved to keep the value; the deciding rule (when a term is safe to write, which input to read)
  is checked, not proved. Endless expansions appear only in checks.py; Lean works with finite ones and with exact forms
  a + b√w. Because Lean's values are fractions, no fraction is a root of a non-square w, so `same_class`,
  `pure_roots` and `stall_example` are identities that hold for any α with α² = w but have no fraction instance;
  they show the algebra, not a fact about actual square roots (said plainly after the Dec 8, 2026 review).
- Lagrange's theorem (repeating ⇔ a + b√w), the degree-4 claim for different classes, Lochs' constant, Gauss–Kuzmin
  and Euler's e pattern are **unproven** here (known results), checked numerically.
- Values are fractions (axioms 6 and 7 since Dec 8, C123). Labels: everything in Lean here is **derived** from the
  axioms and plain arithmetic.
- No forced fit: nothing was tuned to a target.

## Known vs new

| claim | status | source |
|---|---|---|
| continued fractions from Euclid's algorithm; a fraction's expansion ends | known | Euclid, *Elements* VII; Euler (1737) |
| the term-by-term comparison rule; convergents alternate and are best approximations | known | Khinchin, *Continued Fractions* (1935/1964) |
| repeating expansions are exactly the quadratic numbers | known | Euler; Lagrange (1770) |
| arithmetic on continued fractions as a stream on eight numbers | known | Gosper, HAKMEM item 101 (1972) |
| the stall when a result is rational | known | Gosper (1972); Vuillemin (1990) |
| e's pattern; Lochs' constant; Gauss–Kuzmin | known | Euler (1737); Lochs (1964); Kuzmin (1928) |
| the shift a ↦ 1 + k·a is a bump of the first term after reading each element as k·a | reframing | ours, on the lift (C01) |
| the operation's stream starts at (k, 1, 1, 0 \| 0, 0, 0, 1) | reframing | ours, on Gosper |
| repeating results come only inside a pull class or from pure-root slopes, where classes multiply | reframing | ours, on C138 and C140 (field theory known) |
| which notation suits which proof (shift and order here, composing in prime exponents) | measured here | ours |
| the bracket form averages 19.8 characters against the fraction's 6.8 | measured here | ours |

## Sources

- Euclid, *Elements*, Book VII (the algorithm).
- L. Euler, "De fractionibus continuis dissertatio" (1737; E71).
- J.-L. Lagrange, "Additions au mémoire sur la résolution des équations numériques" (1770).
- A. Ya. Khinchin, *Continued Fractions* (1935; English translation, University of Chicago Press, 1964).
- R. W. Gosper, "Continued fraction arithmetic", HAKMEM item 101, MIT AI Memo 239 (1972).
- J. Vuillemin, "Exact real computer arithmetic with continued fractions", *IEEE Trans. Computers* 39 (1990) 1087–1105.
- G. Lochs, "Vergleich der Genauigkeit von Dezimalbruch und Kettenbruch", *Abh. Math. Sem. Hamburg* 27 (1964) 142–144.

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`results.json`](results.json): the 25 checks,
  the five streamed results and the length table.
- [`figures.py`](figures.py) → [`figures/`](figures/): the four pictures (our own drawings, matplotlib only).
- [`Lean_0_9_2__ContinuedFractions.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_9_2__ContinuedFractions.lean): the 28 theorems.
