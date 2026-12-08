# Fractions underneath: what stays exact and what becomes a limit

**Tree [0.9-O](../../../docs/TREE.md)** · open · 0 Trunk: the operation › 0.9 Fractions underneath

> **Names:** "fractions" are the rational numbers, whole numbers over whole numbers. A "turn" is a value pair
> (c, s) with c² + s² = 1, a cell's value turning in place; a "boost" is a change to a moving frame, a pair (g, h)
> with g² − h² = 1, speed h/g. "Exact" means the statement holds with fraction numbers and no rounding; "a limit"
> means only fractions closing in on it exist. See [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md).

*Dec 8, 2026.* Brennan, 00:57 CT in the main chat: "Let's correct the smoothness assumption next". His plan from the
Dec 7 call: a finite or rational core, with the real-number models proved as its limit. His words on Dec 4: "I think
space is grainy underneath, so we definitely don't wanna assume that it's smooth", and "the average is smooth all the
way down". This page does the first part: it finds where smoothness hides, states the fraction version, and proves in
Lean what stays exact on fractions and what becomes a limit. **Adopted Dec 8, 07:53:** asked whether axioms 6 and 7
should switch to fractions, Brennan said "Switch them"; see the end, [docs/AXIOMS.md](../../../docs/AXIOMS.md) and
the [change log](../../../docs/AXIOM-CHANGELOG.md). Claim C123.

Lean: [`Lean_0_9__FractionCore.lean`](../../../lean-library/FusedAlgebra/Topics/Lean_0_9__FractionCore.lean), 25
theorems, core Lean only, every number a whole number or a fraction. Checks: [`checks.py`](checks.py) →
[`checks_output.txt`](checks_output.txt), **18 of 18 pass**. Picture: [`figures.py`](figures.py).

![Exact fraction turns fill the circle; three smooth values are approached, never hit](figures/fractions-underneath.png)

*Left: exact turns with fraction parts fill the circle as the denominator grows; the eighth turn (the red cross) is
never one of them. Right: how close fractions come to three smooth values; the gap falls under the 2/N bound proved in
Lean, and never reaches 0.*

## The journey

**1. Where smoothness hides.** The first surprise: the Lean library already uses no real numbers. Every one of its
theorems is about whole numbers or fractions; C82, the result that axioms 1 to 3 with 6 and 7 pick complex values, has
been proved with fraction parts since Dec 7. The real numbers sit in two words of the axioms and in some results that
lean on calculus:

| Where | What it assumes | On fractions |
|---|---|---|
| Axiom 6: "values" (complex, so pairs of reals) | the value line is the real line | **Exact.** Fraction complex values (Gaussian fractions) do the job: turns close (A below), C82 already lives here |
| Axiom 7: "the real tensor product" | products taken over the reals | **Exact.** The same product over fractions; nothing in C108's finite-cell step needs a real number |
| Relativity (axiom 2's own zero, the speed ruler) | boosts at every speed | **Exact boosts, dense speeds** (B, C). Speed 1/2 itself is only a limit (D) |
| C72: the pair reaches "exactly 2√2" | the eighth-turn setting | **Limit.** 2√2 is no fraction; fraction settings close in from below (D, check 8) |
| C40, C61, C69, C70, C80: exponentials e^…, e^{iS} | the exponential function | **Limit.** n steps of the operation give (1 + 1/n)^n exactly; e is their limit (check 5) |
| C109: Fourier and Mellin integrals | integration over a continuum | **Limit** (the finite sums are exact; not redone in Lean here) |
| C108: smoothness at the wall closes axiom 7's product (representations of GL_n(C)) | smooth maps | **Restated (Dec 8).** The step isn't needed: the Lean holds over any ring, and the tearing map divides by \|det\|, a square root, so it isn't a fraction map |
| C81: Lovelock's conditions | smoothness far above the cell | **Limit reading only.** It already speaks of the average far above the grain |

**2. What stays exact (A, B).** Turns with fraction parts are closed: multiply two and you get another, and every
fraction t gives one, ((1 − t²)/(1 + t²), 2t/(1 + t²)). That is the old half-angle substitution, and it means the
fraction turns are as rich as you like. Boosts behave the same way: any fraction half-speed t gives an exact boost
with speed 2t/(1 + t²), boosts keep t² − x², and two boosts compose by adding half-speeds with the operation at its
wall, u = (s + t)/(1 + s·t) (`boost_half`). So the principle that no frame is special holds **exactly** on fractions.
No smoothness was needed for it.

**3. The limit (C).** Exact fraction boosts come within 2/N of every speed below light speed, for every N
(`boosts_dense`). The same function is a turn's sine, so fraction turns come within 2/N of every turn. This is the
sense in which the smooth picture is the limit of the fraction one: every smooth boost and turn is the limit of exact
ones, with the gap bounded in Lean.

**4. What becomes only a limit (D).** Some smooth values no fraction reaches. A boost at exactly half light speed
needs √3 (`half_speed_not_exact`), an eighth of a turn needs √2 (`eighth_turn_not_exact`), and Tsirelson's 2√2 is no
fraction (`tsirelson_not_exact`), all from the classical fact that no fraction squares to 2 or 3 (`no_rat_root2`,
`no_rat_root3`, proved by descent). The quantum side keeps more than you might expect: an exact 50/50 split exists
with fraction complex amplitudes, (1 + i)/2, and the matrix ½[[1 + i, 1 − i], [1 − i, 1 + i]] is exactly unitary
(check 7). What it loses is the exact top of the pair's correlation: fraction settings reach 2√2 minus a gap that
shrinks (2.5·10⁻³, 2.2·10⁻⁴, 5.6·10⁻⁷ at denominators 10, 100, 1000) and never close it (check 8).

**5. A miss, kept: a finite grid is not fractions.** The first idea for "grainy" was a finite grid, the integers mod
p. There only finitely many boosts exist (12 mod 13, check 6), so speeds have a smallest gap and most frames have no
exact boost; this matches finding 18 of
[4.4.20.1](../../4__gravity/4_4__time-study/4_4_20__grown-helix/4_4_20_1__leaning-helix/README.md), where a fixed grid
reaches the light-speed rule only as the grid shrinks. Fractions keep every exact boost they need and still have no
real numbers. So "grainy" here means fractions, not a fixed finite grid. Whether the universe is finite at the bottom
(Brennan's belief) is a further step this page doesn't take: a finite set of fractions in use at any moment is
compatible with it, but no fixed finite number system is.

## The change (adopted Dec 8, 2026, 07:53, Brennan: "Switch them")

**What changed.** Axiom 6's "values" now read as complex numbers with fraction parts, and axiom 7's "real tensor
product" as the product over fractions. Smooth (real-number) statements are read as limits of fraction ones, with the
gap bounded, as `boosts_dense` does for boosts and turns.

**What it buys.** No axiom assumes a continuum. The Lean library already works there, so nothing proved breaks;
relativity holds exactly; and "the average is smooth all the way down" gets a precise form: the smooth values are
limits of exact fraction ones.

**What breaks or weakens.** C72's "exactly 2√2" became "approaches 2√2, never more"; exponentials and Fourier
integrals (C40, C61, C69, C70, C80, C109) become limits of exact finite products and sums; C108's round-4 smoothness step
isn't needed (its Lean holds over any ring, and the map that tore at the wall divides by |det|, a square root, so it
isn't a fraction map; `no_rat_root2` for det = 1 + i); speed 1/2 and the eighth turn are never exact.

## Assumptions

- Lean: core Lean 4 only, no `sorry`, standard axioms only. Every number is an `Int` or a `Rat`. The density theorem
  covers speeds in [0, 1); negative speeds follow by the mirror sp(−t) = −sp(t), which is not separately stated.
- The dictionary from turns and boosts to the axioms (a cell's value turning is a turn; a change of moving frame is a
  boost) is the one used on [4.1.5](../../4__gravity/4_1_5__speed-ruler/README.md) and
  [4.4.29.32](../../4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/README.md); this page does not
  re-derive it.
- Checked numerically only: the CHSH gaps (check 8), the e gaps (check 5), the mod-13 count (check 6), and the
  readings in the table for C61, C69, C70, C80, C108, C109 and C81 (they are read off those claims, not re-proved).
- Labels: the fraction statements in A to D are **derived** (proved in Lean); reading axioms 6 and 7 over fractions is
  a choice made in the axioms (Dec 8), not derived.

## Known vs new

- Known: rational points on the circle and on the hyperbola via the half-angle substitution (Diophantus; classical);
  the rational Lorentz group and its density in the real one; the irrationality of √2 and √3 (Euclid, by descent);
  (1 + 1/n)^n → e (Bernoulli, Euler); Tsirelson's bound 2√2 (Tsirelson 1980); exact Gaussian-rational unitaries
  (standard in exact quantum circuit synthesis).
- Reframing (ours): reading these as the fraction core under axioms 2, 6 and 7, with the smooth statements as their
  bounded limit, and the inventory of which results lean on the continuum.
- New: nothing here is new mathematics.

## Sources

- Diophantus, *Arithmetica* II.8 (rational points on the circle).
- L. Euler, *Introductio in analysin infinitorum* (1748), on (1 + 1/n)^n.
- B. S. Tsirelson, "Quantum generalizations of Bell's inequality", *Lett. Math. Phys.* 4 (1980) 93–100.
- V. Kliuchnikov, D. Maslov, M. Mosca, "Fast and efficient exact synthesis of single-qubit unitaries generated by
  Clifford and T gates", *Quantum Inf. Comput.* 13 (2013) 607–630 (exact unitaries over rings of algebraic numbers).
