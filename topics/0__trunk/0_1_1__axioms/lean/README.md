# The circle operation as an axiom: the foundation files

> **Names:** some words or symbols on this page (fused, rung) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

Core Lean 4.37.0-rc1, no mathlib, no `sorry`. `./build.sh` builds the shared
library (if needed) and then these files; `Axioms/Lean_0_1_1__Check.lean` confirms every
theorem uses only Lean's three standard axioms. Last clean build: Nov 25, 2026,
157 theorems written here plus 133 re-derived by `#rederive`.

## Files

| File | What it does | Imports the library? |
|---|---|---|
| `Axioms/Lean_0_1_1__MultAddRing.lean` | MA-ring axioms (abelian group + M1–M4), proof that every MA-ring is a commutative ring with a·b := a ◯ b − a − b and 1 := −w, round trip both ways, MA-field (F1–F4, the way back carried as a map) is a field | no |
| [Lean_0_1_1__Independence.lean](../../../../lean-library/FusedAlgebra/Foundations/Lean_0_1_1__Independence.lean), in the library | a counter-model for each of M1–M4 | part of it |
| `Axioms/Lean_0_1_1__FusedPeano.lean` | Peano with rung 1 and rung 2 as primitives and a counting map; ◯ laws by induction; + and × defined; categoricity (every model is a copy of Nat); recursion on any model; the fused ladder from one schema; F n a b + 1 = H n (a+1) (b+1) for every n; derived commutative semiring; + and × definable from S and ◯ | no |
| `Axioms/Lean_0_1_1__Rederive.lean` | `#rederive`: re-derives every generic library theorem for an arbitrary MA-ring/MA-field (and the semiring ones for any fused-Peano model); restates 23 rung laws on any fused-Peano model | yes |
| `Axioms/Lean_0_1_1__Check.lean` | standard-axioms check, writes `build/axioms-theorems.tsv` | yes |

## Count against the library (658 theorems on Nov 25; 523 when this task began)

- 99 generic theorems (any commutative semiring, ring or field): all 99 re-derived from the MA axioms, each kernel-checked as `MAFound.Rederived.<name>`. The 34 semiring ones are also re-derived from the fused Peano axioms.
- 23 rung laws from `FusedAlgebra.Lean_0_2_1__Rungs` restated and proved on any model of the fused Peano axioms (`MAFound.Rederived.Rungs`).
- Total re-derived one by one: 122 of 658 (119 of the original 523).
- The other 141 Nat theorems hold in every model by the categoricity theorem, but are not restated one at a time.
- 395 theorems about Int, Rat (and 3 others) need the integers and fractions, built from the naturals by the usual constructions; the axioms here do not replace those constructions.

## For the library thread

`MultAddRing` and `FusedPeano` are standalone; the library has its own copies, [Lean_0_1_1__CircleRing.lean](../../../../lean-library/FusedAlgebra/Foundations/Lean_0_1_1__CircleRing.lean) and [Lean_0_1_1__FusedPeano.lean](../../../../lean-library/FusedAlgebra/Foundations/Lean_0_1_1__FusedPeano.lean), beside `Independence`. They declare global instances `[CircRing R] → Add R, Mul R, …` and `[FusedPeano N] → Add N, …`; harmless unless a type carries both its own ring and one of these classes. `Rederive` imports the whole library, so it belongs after it, like `Check`.
