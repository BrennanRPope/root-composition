# The number recipe: how a number system is built, and where the operation stops it (Dec 8, 2026)

**Tree [0.4.4.3-S](../../../../docs/TREE.md)** · solid · 0 Trunk: the operation › 0.4 The landscape of fused laws › 0.4.4 The operation at more levels · round 3 of [0.4.4](../README.md), after [0.4.4.1](../0_4_4_1__number-jobs/README.md) and [0.4.4.2](../0_4_4_2__doubling/README.md) · claims C126 to C128 · also at [7.1.4](../../../7__pure-math/7_1_4__clifford/README.md) (Clifford) · names: [collisions](../../../../docs/NAMING-COLLISIONS.md)

Question (Dec 8, 2026): how can a number system be formed generically? This page builds the recipe and asks whether
the full landscape of possible number systems can be seen. The hunch behind it is that all of them can be built
(docs/INTUITIONS.md, Dec 8.)

*Brought onto main Dec 13, 2026, from its Dec 8 branch, unchanged. The wording change it proposes for [AXIOMS.md](../../../../docs/AXIOMS.md) section 2.3 ([proposal](proposal_2_3.md)) went in the same day.*

## The result first

![Every number system the recipe reaches, by the choices that make it](figures/landscape.png)

A number system is three choices: a **starting set** (here the fractions), a **multiplication table** on some new
units, and optionally a **completion** by a distance. The operation a ∘ b = a + b + k·ab takes part in only one of
them, and in a surprising way:

- **The operation can't make a table; it keeps exactly the tables that group.** On any table at all, the operation
  groups exactly when the table does, is order-free exactly when the table is, and gives the table back
  (ab = (a ∘ b − a − b)/k). So the operation and the table are the same information, and the only thing the operation
  filters on is grouping. Proved in Lean for every table over any additive group (`composeWithCrossTerm_assoc_iff`,
  `composeWithCrossTerm_comm_iff`, `table_from_circ`, `dial_groups_iff`). In Lean this
  operation is the base file's `composeWithCrossTerm`, with the table for its cross term.
- **So the operation keeps every grouped system, the doubling recipe builds the Clifford algebras, and it fails exactly at grouping.** Every Clifford algebra, at every
  size and every mix of squares (+1, −1 and 0), is built by one repeated step and passes (`cl_groups`,
  `cl_circ_groups`). The octonions, the sedenions, Lie tables and Jordan tables don't group, so the operation can't
  hold them; that is a bound, not a gap ([C116](../0_4_4_1__number-jobs/README.md), C124 on
  [0.4.4.2](../0_4_4_2__doubling/README.md); `composeWithCrossTerm_assoc_iff`).
- **Over fractions there are four planes, not three.** Adding one unit u² = p·u + q gives zero divisors (a light
  wall) exactly when Δ = p² + 4q is the **square of a fraction** (`wall_iff`). When Δ > 0 is not a square, as in
  u² = 2, there is no wall at all: it is a field, and its light cone is only a limit (`root2_no_wall`, `pell_gap`).
- **Completion gives two kinds of size, and the wall behaves differently in each.** With ordinary size the wall
  −1/k is a fraction that swallows everything (`ordinary_wall`). With the p-adic size at dial p, every whole number
  gets an undo as a limit of whole numbers, so the wall leaves the whole numbers (`padic_inverse_dvd`).

38 Lean theorems in [`Lean_0_4_4_3__NumberRecipe.lean`](../../../../lean-library/FusedAlgebra/Topics/Lean_0_4_4_3__NumberRecipe.lean),
core Lean only, no real numbers; 20 checks.

## The recipe

1. **Start with the fractions.** Nothing smooth is assumed (axioms 6 and 7 read over fractions since C123).
2. **Add units and write their table.** Three ways, each proved here or on 0.4.4.1:
   - *One unit:* fix u² = p·u + q. The four cases over fractions are complex (Δ < 0), dual (Δ = 0), split (Δ a
     nonzero square) and the fields ℚ(√d) (Δ > 0, not a square).
   - *The grade-flip step (Clifford):* a new unit e with e² = s that anticommutes with the odd part of what is there:
     (x + y·e)(x′ + y′·e) = (x x′ + s·y·flip(y′)) + (x y′ + y·flip(x′))·e. It keeps every law, so it can be repeated
     for ever. `cl [-1, -1]` is Hamilton's quaternions; `cl [0, 0]` is the Grassmann numbers on two generators.
   - *The conjugation step (Cayley–Dickson):* the same shape with conjugation in place of the flip. It gives the
     complex numbers and the quaternions, then stops grouping at the octonions. [0.4.4.2](../0_4_4_2__doubling/README.md) works this step in full: each
     doubling pays one property, and the symmetrised operation is the Jordan product, with the Albert algebra as its
     last Jordan home (C124, C125). The operation itself still fails to group on those tables.
3. **Check that the table groups.** This is the operation's one test (section A). Pass, and the operation runs on
   it at every dial with 0 as its do-nothing value; fail, and no dial rescues it, since the operation's grouping
   defect is k² times the table's.
4. **Complete it, if limits are needed.** Ordinary size gives the reals; p-adic size gives the p-adics; by
   Ostrowski (cited) there are no others for the fractions.

Picking which system a problem needs is the other half, and stays on [0.4.4.1](../0_4_4_1__number-jobs/README.md)
(square each move: −1 complex, +1 split, 0 dual).

## How we got here, misses included

**First guess: maybe the operation makes the table.** It can't. Section A shows the table can be read straight back
off the operation, so nothing new comes out of it. What the operation adds is the test: it groups only if the table
does. That turned "build all of them" into a sharper question: which tables group?

**One unit, over fractions: a fourth case nobody asked for.** C115 sorts u² = p·u + q into three planes by the sign
of Δ. Over the reals that is right. Over the fractions it isn't quite, because a positive Δ that isn't a square has
no fraction root, so no wall:

![The wall over fractions for u² = q](figures/wall_over_fractions.png)

For u² = 2 the values 3/2, 17/12, 99/70, … (Pell's equation) come closer to the cone each step, missing by exactly
1/y², and never land. This matters for AXIOMS.md section 2.3, which says "split if positive"; over fractions it
should read "split if a nonzero square". The proposed wording is in [`proposal_2_3.md`](proposal_2_3.md); AXIOMS.md
is not changed here.

**Many units: two steps that look alike.** The grade-flip and conjugation steps have the same shape. One keeps
grouping at every size; the other loses it at 8 units:

![Grouping share of basis triples, two steps](figures/two_steps.png)

(Share of basis triples with (ab)c = a(bc), all squares −1, computed exactly. The grade-flip bars are 100% at every
size, and Lean proves it for every size and sign.)

**A miss on the matrices.** I hoped to prove in Lean which matrix algebra each Clifford algebra is (Bott's period
8). That needs dimension counting that core Lean doesn't have, so it stays cited, checked numerically by the
trace-form signature for every Cl(p, q) up to 5 units (20 algebras).

**Completion: the wall moves.** At dial 3, the undo of 1 is −1/4. Ordinary sizes never reach it with whole numbers;
3-adic sizes do:

![The undo at dial 3 as a limit](figures/completion.png)

**The two that the recipe doesn't reach.** The tropical numbers have no undo for max, so they aren't a ring; they
appear only as the dial's cold limit (Maslov, unproven here). The surreal numbers are built by cuts, not by any of
the three moves; no route from the operation is known.

## The landscape, row by row

| Choice | Systems | Status |
|---|---|---|
| Start | the fractions | derived |
| One unit | complex, dual, split, ℚ(√d) | derived (`wall_iff`) |
| Grade-flip step, any size | quaternions, Grassmann, every Cl(p, q, r) | derived (`cl_groups`) |
| … read as matrices | R, C, H blocks, period 8 (Bott) | unproven (cited, checked) |
| Conjugation step | complex, quaternions ✓; octonions, sedenions ✗ | derived to 4; bound after (C116, C124 on 0.4.4.2) |
| Tables that don't group | Lie, Jordan, any ungrouped table | bound (`composeWithCrossTerm_assoc_iff`) |
| Completion | reals, p-adics; no others (Ostrowski) | the step derived (`padic_inverse_dvd`), the classification unproven |
| Outside the moves | tropical (cold limit), surreal | unproven |

**The verdict on the hunch:** the operation builds every system whose table groups, and only those. Over the reals,
Frobenius says the grouped division systems are just ℝ, ℂ and ℍ; over the fractions there are infinitely many (every
ℚ(√d) and every quaternion algebra ℚ⟨i, j | i² = a, j² = b⟩), and the recipe reaches all of them.

## Open

- Bott's period 8 in Lean (needs dimension counting, or a Mathlib build).
- Ostrowski's theorem in Lean, so that "only reals and p-adics" moves to derived.
- A tropical slice in Lean (still open from 0.4.4.1): done on [0.4.4.6](../0_4_4_6__tropical/README.md), Dec 15, 2026.
- A generic version of section A (any table, the operation groups iff the table does) could go to Reality Check as
  a reusable target; not done from here.

## Assumptions

- **Section A** works over any additive group with a table that distributes on both sides; nothing about order,
  units or size is assumed. `dial_groups_iff` needs the dial to be undoable (scaling by k has an inverse, so k ≠ 0
  over fractions) and to commute with the table.
- **Section B** is over the fractions (`Rat`). `wall_iff` is an exact statement there; it says nothing about the
  reals, where every positive Δ has a root.
- **Section C** builds every system on top of the fractions; the step needs the lower system to satisfy the 14 laws
  in `Laws` (distributive, grouped, unit, a flip that reverses odd parts). It does not cover non-grouped tables,
  which section A excludes.
- **Section D** is about whole numbers and divisibility by p^m; that this is the p-adic limit is the standard
  reading of divisibility as p-adic size, not a theorem here.
- The Bott table and the conjugation-step shares in the pictures are checked numerically (exact fractions), not in
  Lean.

## Known vs new

- **Known:** two-unit algebras sorted by a discriminant (classical; Kantor and Solodovnikov, *Hypercomplex Numbers*,
  1989); quadratic fields ℚ(√d) and Pell's equation (Lagrange 1768); Clifford algebras and their recursive
  construction (Clifford 1878; Lounesto, *Clifford Algebras and Spinors*, 2001); Bott periodicity of Clifford
  algebras (Atiyah, Bott and Shapiro 1964); the Cayley–Dickson construction and its loss of grouping at the
  octonions (Dickson 1919; Baez, "The octonions", 2002); Frobenius (1878), Hurwitz (1898); Ostrowski (1916); p-adic
  numbers (Hensel 1897); tropical semirings and Maslov dequantization (Litvinov 2005); surreal numbers (Conway
  1976). The circle operation a + b + ab and its tie to a ring with a unit put in is classical too (the circle
  composition of ring theory: Perlis 1942, Jacobson 1945).
- **Reframing:** the operation and the table carry the same information, so "can the operation build every number
  system?" is the question "which tables group?"; the dial k multiplies a table's grouping defect by k².
- **New (as far as we know):** the landscape of number systems laid out by the recipe's choices with the operation's
  verdict on each, all in core Lean over fractions; and the observation that C115's three planes become four over
  fractions.

## Files

- [`checks.py`](checks.py), [`checks_output.txt`](checks_output.txt): exact-fraction mirror of the Lean file, plus
  the Bott table and the conjugation step (20 checks).
- [`figures.py`](figures.py) and [`figures/`](figures/): our own drawings (matplotlib); every number is computed.
- [`proposal_2_3.md`](proposal_2_3.md): proposed wording for AXIOMS.md section 2.3 over fractions (adopted
  Dec 13, 2026).
