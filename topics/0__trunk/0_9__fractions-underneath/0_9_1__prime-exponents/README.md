# Prime exponents: the fraction core with one axis per prime (Dec 8, 2026)

**Tree [0.9.1-S](../../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.9 Fractions underneath › 0.9.1 Prime exponents · result and bound (C140, C141) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

Brennan, Dec 8, 2026 (math channel, on a voice call): "I want to see what we get if we start I think it might be more
intuitive to work that way than with these decimals", "specifically, I think the operations just might be simpler",
and "My only concern here is verbosity." Since Dec 8 the core runs on fractions ([0.9](../README.md), C123). This
page writes those fractions by their prime exponents and asks what gets simpler, what gets harder, and how long the
notation gets.

Lean: [`Lean_0_9_1__PrimeExponents.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_9_1__PrimeExponents.lean)
(37 theorems, no `sorry`, every number a whole number or a fraction). Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **20 of 20 pass** (exact fractions). Pictures: [`figures.py`](figures.py) →
[`figures/`](figures/).

> **Names:** a nonzero fraction is a sign times primes to whole-number powers, 8/5 = 2³·5⁻¹. Its list of powers is its
> **exponent arrow**, one axis per prime (not the arrow of time, C27). The **slope** of an element a on dial k is
> m = 1 + k·a (C05). See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

## The result first

**The operation itself becomes plain adding, but only if you write each element by its slope; all of its cost moves
into one step, the shift a ↦ 1 + k·a. The notation runs about twice as long as the fraction.**

![Slopes as exponent arrows, and where the work goes](figures/operation-as-arrows.png)

*Left: fractions 2ᵃ3ᵇ on the grid of their exponents of 2 and 3. Composing two elements adds their slopes' arrows
(red, then red, gives black). Colour is the parity of the arrow: pulls of one colour pass turns between them, pulls of
different colours don't. Right: the shift by one is the hard step; composing is easy.*

**Simpler:**

- **Composing is adding arrows.** If 1 + k·a and 1 + k·b have arrows v and w, then a ∘ₖ b has the arrow v + w
  (`op_adds`). No common factors to cancel: arrows are always in lowest terms. Undoing is the reversed arrow
  (`op_undo`), composing a with itself n times is n times its arrow (`opn_arrow`), and the dial k drops out of
  composing entirely; it only appears in the shift.
- **The wall is off the grid.** The wall −1/k has slope 0, and no arrow names 0 (`wall_has_no_arrow`). The wall
  absorbs everything because it isn't a point of the lattice at all.
- **The square rule for pulls is a parity rule.** Two pulled regions pass a turn only when their pulls' ratio is the
  square of a fraction (0.4.4.5.1, `transport_pulls`). In arrows that reads: the two arrows differ by an even arrow
  (`even_square`, `even_transports`); one odd step on the axis of 2 blocks it (`odd_two_blocks`). So a pull's class is
  just the odd part of its arrow: pulls 1, 4, 9, 16, 25 share one class, pulls 1 to 30 fall into 19 classes (check).
- **Boosts and turns become lattices.** See the next picture.

![Three planes in exponent coordinates](figures/three-planes.png)

*Left: every fraction boost is the boost of its Doppler factor r = g + h (`boost_is_boostOf`), and boosts compose by
multiplying r (`boostOf_mul`), so a boost's rapidity is the arrow of r, an arrow over every prime (`boosts_add`).
Middle: every fraction turn is z/z̄ for a Gaussian fraction z (`turn_is_turnOf`), turns compose by multiplying the z's
(`turnOf_mul`), a real z gives no turn (`turnOf_real`) and z̄ the reverse one (`turnOf_conj`). So 1 + i makes the four
quarter turns (`turnOf_quarter`), each prime 1 mod 4 gives one axis (5 ↦ (3/5, 4/5), 13 ↦ (5/13, 12/13)), and primes
3 mod 4 give nothing. All 508 turns with denominator up to 400 have exactly one such arrow (check). Right: the dual
plane gets no lattice. A dual value's size multiplies, so its arrow adds, but its ghost ratio b/a adds as a plain
fraction (`dual_ratio`).*

**Harder:**

- **The shift by one.** Going from a value to its slope means adding 1, and adding has no rule on arrows. A whole
  number and the next share no prime (`shift_shares_no_prime`); for a fraction, 1 + p/q = (p + q)/q keeps the
  denominator's axes and replaces every numerator axis (`shift_keeps_denominator`). 3/4 = 2⁻²·3 has slope
  7/4 = 2⁻²·7 on dial 1: the 3 is gone and a 7 has appeared. Going back to a value means subtracting 1 and factoring
  again, and factoring large numbers is slow.
- **Sizes and sums.** Which of two arrows is bigger needs logarithms; a plain sum needs multiplying out and factoring.
- **Drift.** The ghost directions (the dual part) live in adding, so exponents leave them as they were.

**How long it gets (a miss, kept):**

![Mean characters: fraction against sparse exponents](figures/notation-length.png)

I expected the sparse form (2³·5⁻¹) to be about as long as the fraction. It isn't: over fractions p/q with p, q up to
1000 it averages 13.5 characters against 6.8, about twice as long, and the dense list of every exponent is far longer
still (181). It wins only on high powers: 1024 = 2¹⁰, 625 = 5⁴, 34 of the first 40 powers of 2, but only 17 of 385
numbers of the form 2ᵃ3ᵇ5ᶜ. The reason: most numbers have small exponents, so writing "7⁻¹" costs more than
writing "/7". So the coordinates are worth it for thinking and for proofs about composing; for writing numbers down,
fractions stay shorter.

## What the cluster and drift readings come to

The call's readings, checked against the Lean proofs:

- **"Two pulled regions connect only when their pull ratio is a perfect square."** Holds, as an iff, in Lean
  (`PullByPosition.transport_pulls`): a turn passes between pulls w and w′ exactly when w/w′ is the square of a
  fraction. In exponents: exactly when the arrows differ by an even arrow (one direction in Lean here, the converse is
  unique factorisation, checked on 1000 pairs).
- **"So a cluster is labelled by the parity of its exponents."** Holds for the pull classes, the islands that can pass
  turns to each other, labelled by the odd part of the arrow (the squarefree part of the pull).
- **"Each connected cluster keeps one ghost."** Holds (`PullByPosition.common_ghost`, `connected_only_common`,
  `two_clusters`), but there "cluster" means grains joined by meetings, not grains of one pull class. The ghost count
  depends only on which grains meet, never on the pulls' values, so exponent coordinates don't change it. The ghost
  comes from axiom 2's own zero (a meeting sees only differences), as the call said. The two kinds of cluster are
  separate, and this page doesn't tie them together.

## Where it stops

- **Turns under other pulls.** A pull w turns in the plane u² = −w. For pulls 1, 2, 3, 7 (and the other Heegner
  numbers) that plane factors uniquely and its turns get arrows the same way. For pull 5 it doesn't: 6 = 2·3 =
  (1 + √−5)(1 − √−5), and nothing has norm 2 or 3 (check). Arrows then have to count prime ideals, not numbers
  (known: class number 2).
- **Infinitely many axes.** Every prime is an axis, so arrows live in a space with no last dimension, though each
  fraction uses only a few. The smooth reading takes an arrow v to the real number Σ vₚ·log p; that map loses nothing
  (unique factorisation) but its image is dense in the line, which is how one smooth rapidity hides infinitely many
  whole-number axes. That reading is a pointer, not proved here.

## Assumptions

- Lean: core Lean 4 only, no `sorry`, standard axioms only. The primes are any list of nonzero fractions; that they
  are prime is used only where a converse needs unique factorisation, which is cited, not proved.
- Values are fractions (axioms 6 and 7 since Dec 8, C123). Turns are fraction pairs with c² + s² = 1 and boosts fraction
  pairs with g² − h² = 1, as on [0.9](../README.md).
- Checked numerically only: the converse of the square rule, the independence of the turn axes (denominators up to
  400), the pull-5 example, and the notation lengths.
- Labels: everything in Lean here is **derived** from the axioms and plain arithmetic; the Heegner list, the turn
  group's structure and unique factorisation are **unproven** here (known results).
- No forced fit: nothing was tuned to a target.

## Known vs new

| claim | status | source |
|---|---|---|
| every nonzero fraction has one sign and one exponent arrow; multiplying adds arrows | known | unique factorisation (Euclid; Gauss, *Disquisitiones Arithmeticae*, 1801) |
| a fraction is a square iff every exponent is even | known | same |
| fraction turns are z/z̄; their group is ℤ/4 times a free group on the primes 1 mod 4 | known | classical; Tan (1996) |
| boosts by Doppler factor, rapidity as its logarithm | known | Bondi's k-calculus (1964) |
| a whole number and the next are coprime | known | Euclid |
| unique factorisation fails in ℚ(√−5); class number 1 only for the Heegner numbers | known | Dedekind; Heegner (1952), Stark (1967) |
| the operation on slopes is adding exponent arrows; the wall is off the lattice; its cost sits in a ↦ 1 + k·a | reframing | ours, on the lift (C01) |
| boosts and turns become lattices of arrows while the dual plane doesn't | reframing | ours |
| the pull classes of 0.4.4.5.1 are the odd parts of arrows | reframing | ours, on C138 |
| the sparse form averages about twice the fraction's length | measured here | ours |

## Sources

- C. F. Gauss, *Disquisitiones Arithmeticae* (1801).
- L. Tan, "The group of rational points on the unit circle", *Mathematics Magazine* 69 (1996) 163–171.
- H. Bondi, *Relativity and Common Sense* (1964), the k-calculus.
- H. M. Stark, "A complete determination of the complex quadratic fields of class-number one", *Michigan Math. J.* 14
  (1967) 1–27.

## Files

- [`checks.py`](checks.py) → [`checks_output.txt`](checks_output.txt), [`lengths.json`](lengths.json): the 20 checks
  and the length table.
- [`figures.py`](figures.py) → [`figures/`](figures/): the three pictures (our own drawings, matplotlib only).
- [`Lean_0_9_1__PrimeExponents.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_9_1__PrimeExponents.lean): the 37 theorems.
