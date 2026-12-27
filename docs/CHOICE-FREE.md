# No choice in Root Composition (constructive proofs)

**What this is.** The rule that the library's definitions and proofs do not rest on `Classical.choice`, the check
that holds every declaration to it on every build, and the record of how choice was taken out of the older ones.
Status: done for the core library. Since Dec 22, 2026 no declaration in it reaches `Classical.choice`, and the check
is a plain rule with no list of exceptions (until then it was a ratchet over a to-do list that could only shrink).
Parent: the library's checks in [lean-library/LibraryChecks.lean](../lean-library/LibraryChecks.lean), beside
[REAL-FREE.md](REAL-FREE.md). First case: the numbers
of page [9.2.5.4.53](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_53__constructive-reals/README.md),
constructive reals (called computable reals until Dec 18, 2026, when they were renamed once they could be built on fractions free of choice).

## The rule (Dec 17, 2026)

Everything in Root Composition is to be constructive and not rely on choice; that is the bar for new work. For the
numbers this means the computable reals were a step, and the goal is constructive reals: going the extra mile to make
them actually constructive.

## The picture

A proof by choice says "one of these exists, take it" or "it can't fail, so it holds" without ever showing which one
or how. A constructive proof always shows its work: every step can be run. Lean's `Classical.choice` is the one axiom
that lets a proof skip the showing; excluded middle (`Classical.em`), proof by contradiction on an open question
(`by_contra`) and Lean's automatic provers `grind` and `omega` all lean on it. `propext` (equal statements are equal)
and `Quot.sound` (gluing classes, as the constructive reals do) are allowed: both are standard in constructive Lean
work and neither picks anything. So "constructive" here has its usual Lean meaning: a declaration is constructive when it does not reach
`Classical.choice`.

## What is checked

`#check_choice_free` (written in `lean-library/LibraryChecks.lean`) runs in both packages' `build.sh`, which CI runs on every push.

- **Roots:** every declaration written in the core library (theorems, definitions, instances), private helpers
  included (since Dec 22, 2026; until then a private helper was covered only through a public declaration that uses
  it). Unnamed `example`s leave nothing behind to check, and the Reality Check answer sheet
  (`lean-causal-composition/RootCompositionRealityCheck.lean`) sits outside the library, so neither is a root. Tactic code is counted apart, as in the real-free check.
- **Walk:** each declaration is followed through everything its statement and its proof use, down to Lean's core;
  indirect use counts.
- **Fails on:** any declaration that reaches `Classical.choice`. There is no list of exceptions.
- **Writes:** `build/choice-uses.txt` (the declarations that reach choice, empty when the build passes) and
  `build/choice-by-page.tsv` (the count by page).
- **When it fails:** the usual causes and their replacements are in the sections below: `grind` and `omega` give way
  to `constructive_ring`, `constructive_linarith(_cases)` and `constructive_field`; core `Rat` to `Moves.Fraction`;
  `by_contra` and `Classical.em` to `Decidable.byContradiction` on a decidable statement.

The Mathlib builds (`lean-library-mathlib/` and the topic files that import Mathlib, 57 files with 413 theorems on
Dec 17, 2026) are outside this check: Mathlib's real numbers and most of its lemmas are classical, so those files
cannot meet the bar while they rest on Mathlib. The topic drafts compiled by `tools/topic_lean.py` are outside it too;
their checked versions are in the library.

## What "any ordered field" means here

Many choice-free rewrites state a theorem "over any ordered field". In this library that means any field whose
order is **total and decidable**: the Lean classes `Std.IsLinearOrder` and `DecidableLE` sit beside `Field` among the
section's hypotheses (for example `Lean_9_2_5_1__ViewAsMirror.lean`, line 144). The fractions qualify, and so does
any field whose order can be read off by a finite procedure. **The project's own constructive reals
([9.2.5.4.53](../topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_53__constructive-reals/README.md)) do
not qualify yet:** whether one constructive real is below another cannot be decided in general, so those theorems
do not yet apply to them. The generalisations are still strictly stronger than the fraction-only statements they
replaced, and keep their names.

*Future work:* (a) restate the order facts the general theorems need from a strict order and apartness (two
numbers are apart when a finite step shows a gap between them), which constructive reals do have, so that "any
ordered field" covers them as written; (b) carry the rate at which a constructive real's bracket narrows as data
(today the narrowing is asserted, `narrows` in `Lean_9_2_5_4__Limits.lean`, line 66), which is the usual meaning of a
constructive real (Bishop) and lets a value be computed to a requested precision.

## The starting measurement (Dec 17, 2026, main at 1b200ea6)

The baseline when the rule was adopted, kept as history; the counts in the dated entries below are history too.
For where things stand now, read the count by page that every build writes to `build/choice-by-page.tsv`, not a
number on this page.

- **Whole core library:** 7125 of 10661 declarations reach choice; 3536 are free of it. Of the 7109 theorems, 6163
  reach it and 946 do not. Of 346 pages (Lean modules), 8 are free of it entirely.
- **By branch** (declarations reaching choice, of all): 0 trunk 934 of 1758; 1 dials 348 of 499; 2 shapes 169 of
  261; 3 quantum 317 of 612; 4 gravity 991 of 1714; 5 fields 370 of 430; 6 famous problems 324 of 583; 7 pure math
  1085 of 1827; 8 applied 306 of 361; 9 reviews, which holds the proof language and the numbers, 2281 of 2616.
- **The numbers** (limits, pages 9.2.5.4.*): 1796 of 1846 declarations reach choice.
- **Where it enters** (theorems reaching choice, which can show several routes at once):
  - a classical step inside our own compiled proofs, mostly the ones `grind` and `by_contra` write: 5438;
  - `grind`: 5309; `omega`: 1738;
  - core Lean's fraction lemmas (`Rat`), which reach choice through the greatest common divisor that keeps
    fractions in lowest terms (`Nat.gcd` is defined by well-founded recursion, whose lemmas use choice): 3064;
  - other core `Nat`/`Int` lemmas: 953;
  - only through core library lemmas, with no classical step of our own: 731.
- **Real choice functions** (picking an element, not just excluded middle): three pages define something by
  `Classical.choose`: addition, multiplication and the read-back in `Lean_0_1_1__FusedPeano`, the inverse in
  `Lean_0_1_1__CircleRing`, and the inverse relabelling in `Lean_7_4_6__CongruenceMonoids`. These are the only
  `noncomputable` definitions in the library.
- **The good news:** core Lean's whole-number lemmas about `Int` (ring laws, order, cancellation) use only `propext`.
  So fractions built as pairs of whole numbers, compared by cross-multiplying, can be free of choice without
  rewriting arithmetic from scratch; it is lowest terms and the provers that bring choice in.

## The plan, fundamental first (the order rule)

1. **The ratchet** (on Dec 17 to 22, 2026): no new use, count reported every build; a plain rule once the list was empty.
2. **Sets and foundations** (branch 0.1 and 7.1.5): define fused addition and multiplication and the circle
   inverse by construction instead of by `Classical.choose`, then the set pages. Small, and it removes the only
   noncomputable definitions.
3. **Choice-free fractions:** a fraction layer of whole-number pairs compared by cross-multiplying (no lowest terms
   needed for correctness; reducing can be a speed step proved separately), proved from core's `Int` lemmas.
   Brackets move onto it, so the constructive reals stop depending on core `Rat`.
4. **Choice-free provers:** our own ring normaliser and linear-inequality prover whose soundness is proved once
   without choice (proof by reflection), to stand in for `grind` and `omega`; until they exist, proofs are written
   out by hand from `Int` lemmas. This is the largest piece, and it is shared by everything after it.
5. **The numbers:** brackets, equality and arithmetic (pages 9.2.5.4.1 to 9.2.5.4.3), the constructive reals
   (9.2.5.4.53), then exp, sin and log and the pages that build on them. 9.2.5.4.53's own cone came free of choice
   on Dec 18, 2026, and the numbers were renamed from computable to constructive reals that day.
6. **Everything else,** branch by branch, fundamental first, each page's count falling to zero.

## Progress

- **Dec 18, 2026: a choice-free ring prover** (step 4 brought forward, because step 2's pages stood on `grind`'s ring
  arithmetic). `constructive_ring` on page 9.2.5
  ([Lean_9_2_5__ConstructiveRing.lean](../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__ConstructiveRing.lean))
  proves an equation in any commutative ring or semiring by turning both sides into a bag of signed monomials and
  comparing the bags; its soundness is proved once, using only `propext`. Why `grind` reaches choice: its ring
  normaliser orders monomials with well-founded recursion, and core Lean's `WellFounded.fix` uses choice; every
  `grind` proof also wraps itself in a proof by contradiction. Swapped into the foundations (Base, rungs, the circle
  ring, fused Peano, the rung-one semiring, slope-intercept, independence) and seven pages that build on them; the
  steps that need hypotheses or division keep `grind` for now. Count: 7125 → 6920 declarations reaching choice.
- **Dec 18, 2026: fractions without choice** (step 3, first part). Page 9.2.5.7
  ([Lean_9_2_5_7__Fraction.lean](../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_7__Fraction.lean)): pairs of
  whole numbers glued by cross-multiplying, a commutative ring with decidable order, all 137 declarations free of
  choice. The brackets have not moved onto it yet.
- **Dec 18, 2026: the foundations by hand, and a grouping checker** (steps 2 and 4). The field steps in Base, the
  rung-one semiring and slope-intercept now use the inverse's own law (`k·k⁻¹ = 1`) through one shared fact,
  `eq_of_sub_eq_mul_sub`, instead of `grind`; the rungs and independence lost their last `grind` and `omega` steps.
  Core's `ac_rfl` reaches choice too (through the bit arithmetic its sorting uses), so page 9.2.5 gained
  `constructive_ac`: both sides read into trees of one operation, the leaves compared as bags by taking out one atom
  at a time, with soundness proved once using only `propext`. It replaced every `ac_rfl` (the circle ring, motion,
  try-moves). Base, the rungs, the rung-one semiring and independence are now wholly free of choice; slope-intercept
  keeps one `grind` step (`slope_compose`, where the denominator may be zero and a generic field can't case-split on
  that without decidable equality). Count: 6920 → 6855.
- **Dec 18, 2026: a choice-free linear-arithmetic prover** (step 4). `constructive_linarith` on page 9.2.5 proves
  linear comparisons of integers and whole numbers from the comparisons in context: it negates the goal, reads every
  comparison as `0 ≤ linear form`, finds by Fourier–Motzkin elimination whole-number multiples that add up to a
  negative number, and checks that sum with `constructive_ring`. It also splits on truncated differences `a - b`
  (`b ≤ a` or not, decidably) and adds `m·(x/m) + x%m = x` and `x%m < m` for a numeral `m`. Core's `omega` reaches
  choice through its own normaliser; this one uses `propext` at most. Swapped in for 472 of the 567 `omega` steps
  on the foundation and number pages (the rest need what it doesn't read yet, such as remainders of sums or
  nonlinear facts). Count: 6855 → 6811; most of those pages still use `grind` elsewhere, so the count falls as
  those go too.
- **Dec 18, 2026: the class-level choices, and one grouping tactic** (step 2, approved by the maintainer). Three
  foundation pages picked a value out of an existence proof. The circle-operation field (page 0.1.1) now carries its
  way back as a map (F2), with 1/0 = 0 (F3) and undoing the undo (F4, the meadows' involution law, so 1/(1/a) = a
  needs no case split); its reciprocal and its `Lean.Grind.Field` are choice-free. Fused Peano carries its counting
  map to the whole numbers (axiom C, the recursor a natural numbers type comes with), and + and × are built from it.
  The dial relabelling needed no undo map at all: unique splitting is carried back along it using only that every
  value is hit (`every_irreducible_is_prime_transfers_back`), so `DialRelabelling.symm` went. None of this touched
  docs/AXIOMS.md; these are the pages' own setups. Page 9.2.5's own one-dial grouping tactic `circ_ac` merged into
  `constructive_ac`, which now drops the unit when the operation has a `Std.LawfulIdentity` instance (0 on every dial).
  Count: 6811 → 6756.
- **Dec 18, 2026: linear arithmetic on fractions** (step 4, the field half). `constructive_linarith` now works in any
  ordered field given by core Lean's own classes (`Lean.Grind.Field` with `Std.IsLinearOrder`, `Std.LawfulOrderLT` and
  `Lean.Grind.OrderedRing`), as well as on integers and whole numbers. Strict and weak comparisons are kept apart, so
  a strict fact can rule out a sum of zero; nonlinear products are read as their own unknowns once multiplied out, so
  `c * (y - x)` and `c * y - c * x` are the same; and number denominators are cleared inside the proof: each fact is
  multiplied by its denominators, `(2 * 3) * (a / 2 + b / 3) = 3 * a + 2 * b`, by a clearing step proved sound once
  from the inverse's own law (no case split on zero). The fractions of page 9.2.5.7 became a field and an ordered
  field in those classes, so the prover runs on them, with proofs that use `propext` and `Quot.sound` only.
- **Dec 18, 2026: one home for the everyday facts.** The ring and ordered-field facts that choice-free proofs need
  (a + 0 = a, a ≤ a, a product of nonnegative numbers is nonnegative, 0 < a⁻¹ exactly when 0 < a, and so on) now
  live in one file,
  [Lean_9_2_5__OrderedFieldFacts.lean](../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__OrderedFieldFacts.lean),
  stated over core Lean's classes and proved without choice (core's own `mul_nonneg`, `inv_pos_iff` and `inv_inv`
  reach it). Each carries the name and arguments of the core `Rat` fact the number pages use (`Rat.le_trans` becomes
  `OrderedFieldFacts.le_trans`), so moving a page onto fractions is a change of prefix. The provers' own copies of
  these facts moved there too.
- **Dec 18, 2026: the shared sign and product moves, and the circle field's test.** The moves on page 9.2.5.5
  (a product keeps its sign above zero, a product grows with one input, a reciprocal keeps its sign) now hold in any
  ordered field, fractions included, proved from the everyday facts without choice; so do a square is never negative,
  the discriminant's sign (page 9.2.5.2) and the alternating-sum bracket (page 9.2.5.3.14). The circle-operation field's F4
  is now a test that says whether an element is on the wall (the maintainer's pick), the way a
  discrete field is stated; the meadows' rule it replaced, back (back a) = a, is proved from it (`back_back`).
- **Dec 18, 2026: e's staircase in any ordered field.** Page 0.3.1's e (the staircase (1 + 1/n)ⁿ, the partial sums
  s N and their upper partners u N, and the floor and ceiling that trap e) now holds in any ordered field, proved with
  `constructive_ring` and `constructive_linarith`; the whole-number facts under it (the cube's layer counts on page
  0.1.2, Bernoulli's inequality, the collision count) were rewritten without `grind`, `omega` or `simp`. The fraction
  helpers it kept for itself moved to the shared facts (`OrderedFieldFacts`). The kernel's exact values (s 10, u 10)
  stay computed at `Rat`. 43 names came off the list.
- **Dec 18, 2026: brackets in any ordered field.** A number's brackets (page 9.2.5.4) now hold over any ordered type
  with a subtraction and a zero, so the order of numbers, equality, and e as a number (in any Archimedean ordered
  field: every element has a whole number above it, a provisional class name, the maintainer's call) are proved once for
  every field. The number pages still use brackets of fractions (`Bracket Rat`). 30 names came off the list. One
  thing the move showed: core Lean's fraction subtraction and zero (`Rat.instSub`, `Rat.instOfNat`) carry proofs
  that reach choice, so a definition whose type names brackets of fractions now counts as reaching it; before, the
  fraction arithmetic sat inside the bracket's own field types, which the check does not follow (it reads each
  declaration's type and value, not the field types of a structure it names). Equality, the heights on an interval
  or a rectangle, Watson's setting and the whole number above Γ's argument were made generic or reworded so none
  went on the list; the gap in the check is worth closing when fractions move to our own (page 9.2.5.7).
- **Dec 18, 2026: the number pages split into batches**. The shared brief and the batch table are in [CHOICE-FREE-BATCHES.md](CHOICE-FREE-BATCHES.md).
- **Dec 18, 2026: arithmetic and equality of numbers in any ordered field.** Adding, flipping, scaling and
  multiplying numbers (page 9.2.5.4.2), the points a number's bracket holds, equality, the usual laws and the number
  from cuts that never cross (page 9.2.5.4.3) are now stated once over the ordered-field classes and proved with
  `constructive_linarith` and `constructive_ring` in place of `grind`. `bracket_ring` matches the fractions with
  `constructive_ring` first and falls back to `grind` only where the ring prover can't. 52 names came off the list.
  The number pages above still use them at fractions; three of them needed a fraction written as `(1 : Rat)` where
  a bare numeral no longer fixed the field.
- **Dec 18, 2026: exp, log(1 + x) and cos in any ordered field.** The series, their halving tails, the brackets
  they build and the squeezes (1 + x ≤ eˣ, x − x²/2 ≤ log(1 + x) ≤ x, 1 − t²/2 ≤ cos t ≤ 1 − t²/2 + t⁴/24) on page
  9.2.5.4.1 are stated once over the ordered-field classes, and `exp` and `cos` are defined there too. To start the
  series without choice, `OrderedFieldFacts.Archimedean` now carries its whole number (`wholeAbove x`, at least x)
  instead of only saying one exists; at fractions it is the ceiling, as before, and `exists_nat_ge` still reads the
  old way. `inv_one` joined the field facts. The cached values and the decimal checks stay at fractions, so pages
  that pass a bare numeral to `exp`, `cos` and their pieces now write it as `(1 : Rat)` (13 pages, a mechanical
  sweep). 39 names came off the list.
- **Dec 18, 2026: the series product in any ordered field.** Page 9.2.5.4.4's finite sums, diagonals, square,
  triangle and corner, and the bounds that make the corner shrink, are stated once over the ordered-field classes;
  only exp(a + b) = exp a · exp b and exp x · exp(−x) = 1, which are about the computable reals over fractions,
  stay at fractions. The whole-number steps that used `omega` (an even-or-odd split, m ≤ n from 2m ≤ 2n + 1, one
  live term in a sum) now use core's choice-free `Nat` lemmas. `constructive_linarith` now reads both halves of an
  `∧` hypothesis (such as −U ≤ u ∧ u ≤ U), which these pages and the batches use often.
- **Dec 18, 2026: sin in any ordered field.** Page 9.2.5.4.5's sin, the sign patterns standing in for powers of
  i, and the partial-sum form of cos² + sin² = 1 are stated over the ordered-field classes; sin 1 to four places
  and cos² + sin² = 1 for the computable reals stay at fractions. The step that puts an alternating sum inside its
  bracket was proved twice (for exp below zero and for sin); it now lives once on page 9.2.5.4.4 as
  `altSum_holds`, with the even-or-odd split it needs (`nat_even_or_odd`). 42 names came off the list.
- **Dec 18, 2026: the integral in any ordered field.** Page 9.2.5.4.14's boxes, left sums, slope bounds and the area
  under a curve now work in any ordered field with the Archimedean steps, so none of them reaches choice. Only its four
  worked checks at fractions (the slopes and areas of x and x² on 0 to 1) stay on the list, since core's fraction
  arithmetic reaches choice. Pages that called the box lemmas with bare numbers (9.2.5.4.38 and the move examples) now
  say "fraction" out loud. 18 names came off.
- **Dec 18, 2026: computable reals over any ordered field.** Page 9.2.5.4.53's type takes its fractions as a
  parameter, `BracketComputableReal α`, so the quotient, its sums and products and its commutative-ring instance reach
  only `propext` and `Quot.sound`. `BracketComputableReal Rat` is the usual one; only core's fraction arithmetic under
  it still reaches choice. All 38 of the page's names came off. The plan's rename to constructive reals waited on
  the maintainer's approval.
- **Dec 18, 2026: the last generic uses on pages 9.2.5.4.2 and 9.2.5.4.3.** exp 0 = 1, the terms and sums of exp
  at 1, eˣ's first lower end being nonnegative and (1 + x)² ≤ eˣ · eˣ now hold in any ordered field. 6 names came off.
  What stays on those pages is stated at fractions by nature (worked values to so many places, and e = exp 1, which
  reads its starting step off core's fraction rounding).
- **Dec 18, 2026: Cantor and the pigeonhole.** The flip's "1 − a is never a" is now an even-odd check on whole numbers,
  not omega. The pigeonhole (yield collision witness pair) no longer argues by contradiction: it takes out the first
  pigeon's hole and goes on with one hole fewer, with its own small "drop a hole" on lists, since core's
  `List.erase` lemmas and `List.Nodup.length_le_of_subset` reach choice. 5 names came off.
- **Dec 18, 2026: whole-number divisor facts.** Core Lean's gcd and coprime facts (even "the gcd divides both")
  reach choice through its well-founded gcd induction. A new shared kit, `WholeNumberFacts`
  (Foundations/Lean_9_2_5__WholeNumberFacts.lean), proves them again by one walk down Euclid's steps with a bound:
  the gcd divides both, common divisors divide the gcd, Bézout, the coprime facts (cancel, multiply, symmetry, powers,
  products) and "0, 1, …, n − 1 has no repeats". Each keeps core's name and arguments, so a page swaps `Nat.x` for
  `WholeNumberFacts.x`. On it: the Chinese remainder theorem (page 9.2.5.3.3, whole page), the cube page's congruence
  facts and primes (7.3.1), the loops page's cancel step and its meeting step (which now reuses the pigeonhole), and
  Fermat's binomial step. 12 names came off.
- **Dec 18, 2026: Euler and the loops.** Euler's theorem (page 9.2.5.3.4) and Euler by loops (9.2.5.3.5) are free of
  choice. "A list with no repeats inside one at most as long is a reshuffle of it" is now built by taking out one place
  at a time, on the pigeonhole page, which now works for any type whose members can be told apart. The loops theorem
  asks for that too (a `DecidableEq` input), and **yield minimum witness** now asks for a test that can be decided: it
  tries 0, 1, 2, … in turn instead of arguing by contradiction. The one use with a test that can't be checked, Bézout
  by the least (9.2.5.3.7), decides it classically and stays on the list; WholeNumberFacts' Bézout is the constructive
  one. 9 names came off.
- **Bézout (Dec 18, 2026).** The proof-golf `bezout` (9.2.5.3.7) keeps its name and statement and now takes x and y from `WholeNumberFacts.bezout`, Euclid's walk, putting the signs back with a·sign(a) = |a|: one Bézout in the repo, resting on propext and Quot.sound only. The least-number proof it replaced is in the git history; yield minimum witness keeps three real uses (Euler by loops, the zero crossing, the prime factor).
- **The cube's binomial sums (Dec 18, 2026).** On the cube page (7.3.1), the box sums `bsum_add`, `bsum_mul`, `bsum_shift`, `bsum_congr` and `bsum_dvd`, the corner count `binomial` ((1 + x)ⁿ = Σ C(n,k) xᵏ) and `frobenius` ((1 + x)ᵖ ≡ 1 + xᵖ mod p) are rewritten with `show` and `constructive_ring` in place of simp, grind, omega and push_cast. Same statements; they rest on propext and Quot.sound at most.
- **Wilson and little Fermat (Dec 18, 2026).** The cube page's signed sums (`S_add` to `S_succ`, `S_pow`), `bsum_meq`, `bsum_one`, `alt_layer`, `euclid` (now on WholeNumberFacts' gcd and coprime facts), `fermat_unit`, `wilson`, `dvd_fact` and `wilson_iff`, plus the proof-golf `little_fermat`, `alt_layer_by_turn` and `wilson_in_moves`, are rewritten without simp, grind, omega or push_cast; `wilson_iff` uses `Int.ofNat_dvd` in place of `Int.natCast_dvd_natCast`. A new `bsum_zero` (a sum of zeros is zero) on the cube page replaces two inline copies. Same statements throughout.
- **One Wilson (Dec 18, 2026).** The cube page's `alt_layer`, `wilson` and `wilson_iff` keep their names and statements but now follow from the proof-golf `alt_layer_by_turn` and `wilson_in_moves`, and sit at the end of the proof-golf Wilson page (one proof per fact; the import order needs them there).
- **Lucas, the AKS identity and Kummer (Dec 18, 2026; 6358 → 6334).** The cube page's Lucas section (`divmod_of_eq`,
  `blockCount_eq`, `lucas_step`, `lucas`), the AKS identity (`aks_middle`) and the Kummer section (`val`, `dsum`,
  `carries`, the digit-sum facts, `val_spec`, `Val.unique`, `Val.mul`, `layer_pos`, `layer_val_dsum`, `kummer`) are
  free of choice. The carry cases are joined with core lemmas and `constructive_linarith`; the definitions' termination
  proofs use three new whole-number facts in `WholeNumberFacts` (`div_lt_of_lt_mul`, `div_le_self`, `div_lt_self`:
  core's reach choice) and `strong_induction` replaces core's `Nat.strongRecOn` (it reaches choice). One proof per
  fact: the cube's `exists_prime_factor` now follows from the proof-golf `yield_prime_factor` (made choice-free by
  deciding "1 or at least 2" in place of a contradiction), and the cube's `IsPrime` is a name for the proof-golf one,
  so the two pages share one definition. (Since Dec 27, 2026 the cube page cites `yield_prime_factor` itself.)
  Cleanups found on the way: the deprecated `if_pos`/`if_neg`/`dif_pos`/`dif_neg` became
  `ite_eq_left`/`ite_eq_right`/`dite_eq_left`/`dite_eq_right` (four files), and ten proof-index rows that
  pointed at stale Dec 11 copies under `topics/7__pure-math/7_3_1__topology/lean/` now point at the library files
  (the stale copies were left in place until the maintainer approved deleting them). Still on the list here: the proof-golf
  `yield_zero_crossing_witness`, which is stated on core's `Rat` (even writing `0 < a` on `Rat` reaches choice), so it
  waits for the move onto the choice-free fractions; and the necklace proof of Fermat.
- **The necklaces and infinitely many primes** (Dec 18, 2026; 6334 → 6325). Fermat by necklaces (page 9.2.5.3.6) no
  longer leans on core lemmas that reach choice: the strings are listed and told apart by explicit steps, k spins use a
  small "take one more bead" fact of its own, the gcd step is Euclid's recursion with a bound that shrinks, the spin test
  is `decide (spin l = l)` (the list `==` test reaches choice through its lawful-equality instance), and the one-colour
  strings (a of them) are counted colour by colour with two counting facts of the page's own (a test true on no member counts 0; on
  exactly one member of a list without repeats, 1). On the proof golf page, infinitely many primes, the chain's link
  factor (`grind` → `constructive_ring`) and n! are free. Still listed there: `yield_zero_crossing_witness`, stated on
  core `Rat`, which waits for the fractions. The necklaces proof and `little_fermat` prove the same fact (rows P0455 and
  P0646); the necklaces page was asked for by name, so neither is deleted without the maintainer's approval.
- **The worked values onto our fractions** (Dec 18, 2026; 6325 → 6303). The choice-free fractions (page 9.2.5.7) got
  a ceiling, `ceilNat` (the top divided by the bottom, rounded up), so they are Archimedean and every generic limit fact
  applies to them. The worked values of the limit pages are now stated on them and checked by `decide +kernel`: e to
  seven places, exp(1) and exp(−1), log(3/2), cos 1, cos 3, sin 1, e² and exp(x)·exp(−x) near 1, and the areas 1/2
  under x and 1/3 under x² (page 9.2.5.4.14, whose division steps now go through `x · x⁻¹ = 1` in place of `grind`).
  Refactors taken on the way, as the refactor rule asks: exp(a+b) = exp(a)·exp(b), exp(x)·exp(−x) = 1 and
  cos² + sin² = 1 were stated on core `Rat` and are now proved once for any Archimedean ordered field; the slopes of x
  and x² on [0, 1] likewise, so the move examples still use them on `Rat` until page 9.2.5.4.15 (batch A) moves.
  Core `Rat` facts kept for now because batch pages use them: `le_ceil_toNat` (pages 11, 33, 35) and the `Rat` cached
  values of e.
- **The zero crossing, for any order** (Dec 18, 2026; 6303 → 6302). `yield_zero_crossing_witness` was stated on core
  `Rat`; it now holds for any linear order with a zero and decidable ≤ and <, so it applies to our fractions and to
  `Rat` alike, and is free of choice. On the way, the pure order facts of `OrderedFieldFacts` (≤ reflexive and
  transitive, < from not ≥, and the rest that need no arithmetic) got their own section asking only for a linear order,
  so any ordered type can use them (core's `Std.not_lt` reaches choice; ours does not).
- **Complex numbers over any ring** (Dec 18, 2026; 6302 → 6276). Page 7.2.2's ring section (i·i = −1, the lift of the
  circle operation to the complex plane, the Eisenstein and Möbius records, the walls and Cayley's map) now uses
  `constructive_ring` in place of `grind`; the two facts with a hypothesis (an affine map fixing the wall, Cayley's
  map with i² = −1) go through a difference that the ring prover shows is the hypothesis times something, so it is 0.
  With this, the complex numbers whose parts are computable reals built on our fractions (page 9.2.5.4.53) are free of
  choice: their ring laws and i·i = −1 check with `propext` and `Quot.sound` only. The page's `Rat` section is left for
  branch 7's turn.
- **Dec 18, 2026: computable reals renamed constructive reals; old topology copies deleted.** Both approved by the
  maintainer. `BracketComputableReal` is now `BracketConstructiveReal` (namespace `BracketConstructiveReals`, tactic
  `bracket_constructive_real_ring`, page folder `9_2_5_4_53__constructive-reals`); every use in the library moved with it,
  and the doc comment keeps the old names. The three stale copies under `topics/7__pure-math/7_3_1__topology/lean/`
  are deleted; the library's copies in `lean-library/FusedAlgebra/Topics/Topology/` are the ones built and checked, and
  the topology page links to them. Little Fermat (`little_fermat`, page 9.2.5.3.1) now follows from the necklace
  count (`fermat_by_necklaces`, page 9.2.5.3.6), one proof per fact; its climb proof is in git history.
- **Dec 18, 2026: the Archimedean class renamed for what it says.** `OrderedFieldFacts.Archimedean` is now
  `OrderedFieldFacts.WholeNumbersUnbounded` (every element has a whole number at or above it, the field saying which);
  its doc comment names the Archimedean property as the familiar term. The project names things for what they
  say, not after people ([DECISIONS.md](DECISIONS.md)). Its `Rat` instance swapped names on the to-do list.
- **Dec 18, 2026: integrals, number curves and Γ's first steps in any ordered field** (batch A, pages 9.2.5.4.15 to
  9.2.5.4.25). The rules of the integral, curves whose heights are numbers, areas out to infinity, Γ at whole numbers
  and at fractions, the chain rule, Γ(s + 1) = s·Γ(s), Γ(kp/kq) = Γ(p/q), and powers t^(±p/q) now hold in any ordered
  field with whole numbers above every element, with `constructive_linarith`, `constructive_ring` and the shared
  facts in place of `grind`, `omega`, `push_cast` and core `Rat` lemmas. The split of an area at b no longer reads
  the numerator and denominator of b (the shared grid of two fractions, `exists_common_grid`, now unused and kept at
  `Rat`): a grid of [a, c] has an edge within one box of b, and moving an end of an interval moves its left sums by at
  most a fixed multiple of the move (`leftSum_move_ends`). `OutwardAreas` takes its field as a parameter that defaults
  to `Rat`, so pages that write it bare still mean the fractions of core Lean. Names whose statements mention only
  whole numbers (`gammaConst_nonneg`, `natEnd_nonneg`, `fracOutward`, …) now ask for the field where it can't be read
  off, so pages 9.2.5.4.29, 44, 52 and the move examples say `(α := Rat)` or `(1 : Rat)` there. 313 names came off.
- **Dec 18, 2026: batch C, Γ(1/2)², Beta and Watson (pages 9.2.5.4.35 to 40 and 47 to 51;
  [CHOICE-FREE-BATCHES.md](CHOICE-FREE-BATCHES.md)).** Every `grind`, `omega`, proof by contradiction, `push_cast`,
  `exact_mod_cast` and arithmetic `simp` on these eleven pages is gone: `constructive_linarith` and
  `constructive_ring` do the arithmetic, field identities are closed by multiplying the inverse's own law
  (`p·p⁻¹ = 1`) by the cofactor the identity needs, casts go through core's `Semiring.natCast_*`, and core `Rat`
  lemmas became their `OrderedFieldFacts` namesakes (all but six, where `Rat` is fixed by a statement upstream). What
  holds in any ordered field now says so: the angle rate, the turned slope and its bounds, the area near one box, the
  bracket helpers (telescopes, scalings, `Within`), the rising-times-falling surface and its two-way grid telescope,
  the ends of a root, Watson's powers, Beta's doubling ends and far constant. Order facts of `max` and `min` that the
  pages needed were parked on page 9.2.5.4.37 (`HalfSquare.le_max_left` and six more) for the shared facts. The rest
  of these pages still reach choice only through upstream pages on `Rat` (Gregory's sums, box areas, Γ's shells,
  exp, log and powers of numbers). Count: 109 names off the list.
- **Dec 18, 2026: Stirling, Wallis and sinh (batch E, pages 9.2.5.4.41 to 9.2.5.4.46; 51 names off).** Every
  `grind`, `push_cast`, `exact_mod_cast`, `by_cases` and core `Rat` lemma on these pages is gone: the proofs use
  `constructive_linarith`, `constructive_ring`, `OrderedFieldFacts` and, where a step multiplies an equation by a
  non-constant (k·k⁻¹ = 1 times something), `eq_of_sub_eq_mul_sub`. What needs nothing past the ordered-field
  classes now holds in any ordered field: the geometric-majorant move, the telescoping move and its `boundsStep`,
  Robbins' staircases 1/(12n) and 1/(12n + 1) and their facts, the Wallis ratio, the middle share and
  cₙ·4ⁿ·(n!)² = (2n)!, the odd share and oₙ·(2n + 1)·cₙ = 1, the sine-power slope bounds, slope bounds of sums and
  scalings, the odd coefficients of exp and sinh itself. What stays on the list reads log, angleRate, π, Γ or curve
  areas, still stated on `Rat` upstream (pages 9.2.5.4.6, 11, 17 to 36). Three general facts wait at the top of page
  9.2.5.4.41 to move to `OrderedFieldFacts`: `one_le_natCast`, `inv_le_inv_of_pos_le` and `natCast_ofNat` (a
  numeral-only cast rule, so `simp only [natCast_add, natCast_mul, natCast_ofNat]` does `push_cast`'s job in any
  ordered field).
  Watson's powers, Beta's doubling ends and far constant; and, once batch A's pages were general, the whole q-th root
  of a number (`rootOfNumber`, its power and its uniqueness), the bell's exp facts, the column rule and the uneven-box
  area; and, once batch D's Gregory page was general, the angle rate's slope bound, Gregory's polynomials around it
  and the turn identity. Order facts of `max` and `min` that the pages needed were parked on page 9.2.5.4.37 (`HalfSquare.le_max_left`
  and eight more) for the shared facts. The rest of these pages still reach choice only through upstream pages on
  `Rat` (Gregory's sums and π, box areas and rising-falling heights, Γ's shells, log and powers of numbers). Count:
  159 names off the list (109, then 40 more after batch A and 10 after batch D).
- **Dec 18, 2026: batch E, second pass (after batches A and C landed; 45 more names off).** With Γ's first steps, the integral rules and
  the angle rate now general, page 9.2.5.4.46 (sinh(z)/z rises) is wholly free of choice, and so are page 9.2.5.4.45's
  quarter circle walked by fractions, the reciprocal rule, the sine-power areas Iₘ, I₁ = 1, the reduction
  (m + 2)·I_{m+2} = (m + 1)·Iₘ and I_{2n+1} = oₙ, and page 9.2.5.4.44's Γ at the half steps and the move from ends
  to infinity. The angle rate's own law (1 + s²)·1/(1 + s²) = 1 is taken from the inverse's law, not from
  `GregoryAngle.inv_one_add_sq` (still on `Rat`). What stays on these pages reads π (page 9.2.5.4.7), log
  (9.2.5.4.6) or the scaling facts of page 9.2.5.4.28.
- **Dec 18, 2026: log, i, angle addition, cos and sin of a number (batch D, pages 9.2.5.4.6 to 13 and 52;
  5715 → 5575 on main).** log y for every y > 0 (page 6, with its worked values log 2 and log 10 now on the fractions of
  page 9.2.5.7), i as the quarter turn and e^(it) = cos t + i sin t (page 8), angle addition (page 9), cos and sin of a
  number with cos² + sin² = 1 and both addition formulas for numbers (page 10), the step algebra of Gregory's angle
  (page 11) and the angle algebra of page 12 now hold in any ordered field with whole numbers unbounded; pages 6, 9, 10 and 52
  (the far end's sum, once batch A's curves were general) are wholly free of choice. 140 names came off. What stays on the list rests on page 0.3.2, whose Gregory sums
  (`gt`, `greg`, `machinLo`, `machinHi`) are stated on core `Rat`: π (page 7) and everything built on it (π/2, cos π,
  Euler's identity, Machin's angle, twice arctan as a number). Those `Rat` proofs swapped `grind` for the constructive provers where they reach; 32 `grind` steps (all on page 11, most in `walk_end`)
  stay, mostly where `constructive_linarith` hits Lean's recursion limit on numerals past a few dozen (it reads
  numbers in unary) or reads a hypothesis whose type is a `Strictness`/`ProductInput` wrapper without unfolding it.
  Call sites on pages 31, 32, 33, 35, 42, 43, 46 and the move examples now say `Rat` where a bare numeral no longer
  fixes the field.
- **Dec 18, 2026: boxes, logs and Γ of a number (batch B, pages 9.2.5.4.26 to 9.2.5.4.34), all nine pages wholly free
  of choice (449 names on them at the start, 0 now).** No `grind`, `omega`, `push_cast`, `decide` on fractions or core
  `Rat` lemma is left: `constructive_linarith`, `constructive_ring` and OrderedFieldFacts do the steps. First pass: box
  areas and rising times falling (page 26) went general, with the product order (`bracket_mul_le_mul_of_nonneg`) now
  comparing points directly instead of using page 19's slack move, and the fraction pieces of pages 27 to 34 with it
  (232 names off). Second pass, once batches A and D had made the integral, number curves, Γ's fraction curve and log
  general: every page is one general section, so the area under 1/x, log of a product, e^(log y) = y, Γ of a number,
  Γ(s + 1) = s·Γ(s) by parts and e and t^s of a number now hold in any ordered field with whole numbers unbounded
  (217 more off). `ShellBounds` takes its field as a parameter that defaults to `Rat`, as `OutwardAreas` does; page 34's
  split on `Z.hi m < 1` became one on `1 ≤ Z.hi m`, which a general field can decide. Call sites that had only numerals
  to go on (pages 33, 37, 38, 48, 50, 51 and the move examples) say `Rat`. Parked for OrderedFieldFacts: `max_eq_left`
  (page 26, beside page 25's max facts) and the min facts and inverse bounds on pages 33 and 34. Count: 449 names off.
- **Dec 18, 2026: our own provers across the library.** Every bare `grind` and `omega` outside the batch pages
  (9.2.5.4.6 to 52) and the provers' own files was tried, step by step, against `constructive_ring` and
  `constructive_linarith`; where one of them closed the goal, it took the old step's place. 2953 of 4335 steps changed,
  in 188 files, and 1053 names came off the list (5323 on main before, 4270 after). The rest stay for now: goals the
  two provers don't reach (case splits, facts about division and remainders, nonlinear steps), and files on core `Rat`,
  whose own lemmas still reach choice, so those wait on the move to fractions. Three slow files
  (`ShapeDirections`, `GravityProbeB`, `ChemStoichiometry`) and seven that hit Lean's recursion limit while being
  tried were left as they were.
- **Dec 18, 2026: one proof per fact on the number pages (9.2.5.4.6 to 52, not 14 or 53).** No
  duplicate proofs, but each step keeps its equation and its geometry. The copies the batches found were
  merged, each leaving a one-line note naming the copy kept: the `max`/`min` facts of page 37 (`HalfSquare.le_max_left`,
  `le_max_right`, `max_le`, `max_eq_left`, `min_le_left`, `min_le_right`) now cite the parked `OrderedFieldFacts` copies on
  pages 25, 26 and 34 (`max_eq_right` and `lt_min` have no other copy and stay); page 41's `inv_le_inv_of_pos_le` became
  page 17's `ToInfinity.inv_le_inv_of_le`, which no longer asks for whole numbers above every element; page 10's
  `expBound` (with `expSum_le_expBound`, `expBound_nonneg`) became page 16's `expSumCeiling` (with `expSum_le_ceiling`,
  `expSumCeiling_nonneg`); page 11's `pow_le_pow_of_le` became page 24's `FractionPowers.pow_le_pow_of_le` (page 11 now
  imports page 24); and the page-local names of shared facts went (`GammaStep.pow_split` for `OrderedFieldFacts.pow_add`,
  `NegativePowers.inv_pos_rat` and `mul_inv_one` for `inv_pos_of_pos` and `mul_inv_cancel`,
  `StirlingRemainder.cast_succ'` for core's `Semiring.natCast_succ`, `StirlingConstant.eq_of_mul_eq_one` for
  `OrderedFieldFacts.eq_of_mul_eq_one`). Each page that lost a proof lists the step in its README with its equation,
  what it does to the picture and the kept name (pages 10, 11, 22, 25, 37, 41, 42, 43). Identical-statement groups:
  3 before, 0 after. Then, with the maintainer's approval for deletes of unused code, unused page-local
  helpers on the same pages went: `IntegralRules.exists_common_grid` (page 15, on `Rat`, unused since batch A),
  `LogAll.size_sq` and `size_cases` (page 6), `GammaOfNumber.outerEnd_mono` (33), `GammaStepOfNumber.gridAt_pos` and
  `gapOn_end_congr` (34), `StirlingConstant.ceilStair_eq` (43) and `WatsonError.within_symm` (51). Named results stay
  even where nothing cites them. Choice list: one name fewer (`exists_common_grid`).
- **Dec 18, 2026: recursion without choice, and the trunk's small leftovers.** Core Lean's `WellFounded.induction`,
  `WellFounded.fix` and `Nat.strongRecOn` reach choice, and so does a definition by `termination_by` over a pair. The
  descent move (`yield_property_holds_nowhere_by_descent_along_well_founded_order`, page 9.2.5) now recurses on
  accessibility directly; seven pages' strong inductions use `WholeNumberFacts.strong_induction`; the counting page's
  ladder `lad_lift` (0.1.1) and the fused constants' ladder `H` (0.3.3) recurse structurally; page 1.4.5's "no falling
  sequence" is now the descent move's setting (one proof per fact). `slope_compose` (0.7) splits on its denominator with
  decidable equality instead of `grind`, with two small field facts beside it (an inverse from a·b = 1, the inverse of a
  product of nonzero numbers; core's versions reach choice). Leftovers on 0.3.3, 0.3.6 and 0.4.2 lost `simp` and
  `omega`. 48 names came off (4053 on main, after batch B's pass, to 4005).
- **Dec 18, 2026: the trunk's first pages, field-generic.** Pages 0.1.2, 0.1.6, 0.1.7 and 0.2.1 and the slope moves on
  page 9.2.5 lost `grind` and `omega`. Field identities clear their denominators with two new facts in
  `OrderedFieldFacts` (`eq_div_of_mul_eq`, `div_eq_of_eq_mul`, plus `mul_one_div_cancel`) and then call
  `constructive_ring`; the order-and-sum parts of page 0.1.6 (harmonic and inverse-square sums, condensation, Lipschitz
  uniqueness) now hold over any ordered field, with the `Rat` versions as settings. Page 0.2.1's remainders mod 42 and 7
  recurse by nested induction, because a two-argument recursion compiles to well-founded recursion, which reaches choice;
  `constructive_linarith` with `%` facts reaches choice too, so those steps use `Nat.mod_mod_of_dvd` and `Nat.div_add_mod`.
  Page 0.1.2's two order-matters identities are written out by hand (no noncommutative prover yet; `Lean.Grind.Ring.mul_neg`
  reaches choice). 93 names came off (4005 to 3911 with the deletions merged from main).
- **Dec 18, 2026: pages 0.2.2, 0.2.3, 0.3.2, 0.3.3 and 0.4.2 without choice.** The `fuse` facts on page 0.2.2 use
  core's whole-number facts (`Nat.add_max_add_right`, `Nat.add_sub_cancel`); the rung shapes on page 0.2.3 clear
  denominators with `OrderedFieldFacts.div_mul_cancel`; page 0.3.3's base-two climb is nested induction. Gregory's
  sums and the circle's real points on page 0.3.2 are now generic over the ordered-field bundle (Machin's digits stay
  at the fractions), with a new zero product property, `OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero`. The
  sign facts `neg_one_pow_even` and `neg_one_pow_odd` (page 9.2.5.4.1) now hold in any commutative ring. Callers on
  pages 9.2.5.4.11, 9.2.5.4.12 and 9.2.5.4.36 name the fractions where a bare `1 / 5` would read as a whole number.
  32 names came off (3911 to 3879).
- **Dec 19, 2026: pages 0.4.4 and 0.4.4.1 without choice.** The operation where order matters (page 0.4.4) is
  regrouped by `constructive_ac`, which now knows that addition in any ring groups and commutes even when products
  don't; the sign facts in `OrderedFieldFacts` (`neg_mul`, `mul_neg`, `neg_neg`, `neg_add`) now hold in any ring, not
  only commutative ones. Page 0.4.4.1's complex and split planes drop `omega`, `grind` and `Classical`. 9 names came
  off (3879 to 3870). Page 0.4.4.2's doublings are too large for `constructive_ring` as it stands (it runs out of
  memory on the octonion and sedenion levels); it needs a lighter path, such as proving each doubling step once.
- **Dec 19, 2026: pages 0.4.4.2, 0.4.4.4 and 0.4.4.4.1 without choice, up to the octonions.** A new tactic, `cparts`
  (page 0.4.4.2), unfolds a doubling level and checks each part with `constructive_ring`; it handles the complex numbers,
  quaternions, octonions and biquaternions, including the octonions' alternative laws and the operation's lift. The
  largest identities (the sedenions, the octonion eight-square identity, the operation's grouping gap and the Jordan
  identity on octonions) still use `grind`, because the ring prover's normal forms outgrow memory there; a step-by-step
  doubling proof would free them. Page 0.4.4.4's rotations and volume rules and page 0.4.4.4.1's grouping and whole-turn
  facts are rewritten as short calculations. 51 names came off (3870 to 3819).
- **Dec 19, 2026: page 0.4.4.6 (tropical numbers) without choice.** `trop_omega` now turns tropical sums into `min`,
  splits each `min` into its two cases (`Int.min_def`) and closes them with `constructive_linarith`, in place of
  `omega`; the strict triangle fact splits its p ≠ q into p < q or p > q first. 29 names came off (3819 to 3790).
- **Dec 19, 2026: page 0.4.4.5 (gain and lose) onto any ordered field.** The two-cell and quaternion products are
  defined over any commutative ring, and the facts that need an order (the bounded shell, the decay channels, the
  quaternion pair) hold in any ordered field, so they cover the choice-free fractions of page 9.2.5.7 as well as core
  `Rat`; the product facts use `constructive_ring` and the zero product property. Two facts stay on core fractions
  (the root-2 field and the tick's fraction reading, which uses lowest terms). 29 names came off (3790 to 3761).
- **Dec 19, 2026: page 0.4.4.5.1 (pull by position) onto any ordered field.** Grains, readings, the boundary maps
  and the coupled ring of four hold in any ordered field; the product checks are written as short calculations
  (substitute the square, then `constructive_ring`), and the ring's energy identity replaces `grind`. `idem_rat`, no
  longer about core fractions, is renamed `idempotent_zero_or_one`. Pulls 1 and 2 (which needs √2 not a fraction) stays
  on core fractions. 20 names came off (3761 to 3741).
- **Dec 19, 2026: page 0.4.4.3 (the number recipe) without choice.** The table facts (the operation groups exactly when
  its table does) need only an additive group, and are regrouped by `constructive_ac` (now also for any
  `Lean.Grind.AddCommMonoid`) with a new cancel fact, `OrderedFieldFacts.add_left_cancel_group`, and group sign facts.
  The units' tower (the Clifford systems) takes its scalars from any commutative ring and its values from an additive
  group: core Lean's `IntModule` from a ring reaches choice, its `AddCommGroup` does not. The wall and Pell facts hold
  in any ordered field. Only `root2_no_wall` (√2 not a fraction) stays on core fractions. 43 names came off (3741 to
  3698). Found on the way: `constructive_ac` reads two sums as different when their `+` comes by different instance
  paths; reading operations up to definitional equality would fix it.
- **Dec 19, 2026: two copies merged.** The 3×3 determinant is defined once, on page 1.4.3 (`CornerWeights.det3`);
  page 0.4.4.4 uses it as the signed volume of three vectors, page 2.2.7 on whole numbers and page 4.4.20.1 on its
  3×3 tables. `pow_add` is proved once, in `OrderedFieldFacts` (the base page's `pow_add'` and page 0.4.4.4.1's copy
  point there), and `one_pow'` once, on the base page. Page 1.6.1 keeps a whole-number `pow_add'` of its own, still to
  be folded in.
- **Dec 19, 2026: page 0.9 (fractions underneath), first part.** Turns, boosts, velocity addition and the limit
  (sections A to C) hold in any ordered field, so on the choice-free fractions of page 9.2.5.7 too; the field
  identities clear denominators by hand (`div_def`, `mul_inv_cancel`, `inv_mul_rev`), with a new shared bound,
  `OrderedFieldFacts.div_le_of_le_mul`. Sections D to F follow. 17 names came off (3698 to 3681).
- **Dec 19, 2026: descriptive names.** Nine person-named declarations on the reworked number pages and page
  9.2.5.4.11's namespace took descriptive names (list in docs/DECISIONS.md); the to-do list swapped the names in place,
  so the count is unchanged at 3681.
- **Dec 19, 2026: √2 and √3 on our own fractions (page 0.9 section D; 3681 → 3666).** "If k divides x², it divides x"
  for k = 2, 3 now reads the remainders through core `Int.mul_emod`, and the two descents share one proof,
  `no_int_root_of_dvd_sq`. "No fraction squares to 2 or 3" is now stated on the fractions of page 9.2.5.7
  (`no_fraction_root2`, `no_fraction_root3`, was `no_rat_root2`, `no_rat_root3`), and so are the facts that rest on
  it: half light speed, the eighth, third and sixth turns and 2√2 are never exact, the root-2 field has no reading
  down to fractions (page 0.4.4.5), pulls 1 and 2 pass no turn (0.4.4.5.1), u² = 2 has no wall (0.4.4.3) and an odd
  power of 2 blocks a turn (0.9.1). All are free of choice.
- **Dec 19, 2026: e trapped in any ordered field (page 0.9 section E; 3666 → 3646).** Bernoulli's inequality, the
  weights low n = (1 + 1/n)ⁿ and up n = (1 + 1/n)ⁿ⁺¹, their monotone steps, the 4/n gap and the operation's unit steps
  are now stated over any ordered field, so on the fractions of page 9.2.5.7 they are free of choice. The power rules
  (a·b)ⁿ = aⁿ·bⁿ and 1ⁿ = 1 had five more copies (`CircleOp.mul_pow'`, `CircleOp.one_pow'`, the constructive-ring page's
  `mul_pow'`, page 9.2.5.4.29's `one_pow_rat` and page 9.2.5.3.13's `mul_pow`); they now share
  `OrderedFieldFacts.mul_pow` and `OrderedFieldFacts.one_pow`. Section F (Fourier's transform exact on fractions, the
  quarter turn of period 4) now reads the same fractions, so page 0.9 is wholly free of choice (3644). On Dec 20 page
  1.6.1 (order dial) gave up its own whole-number `pow_add'` for the shared rule, and page 7.2.5's Bernoulli inequality
  (in operation-power form) became a reading of page 0.9's. Page 9.2.5.4.6's rⁿ·(1 + n(1 − r)) ≤ 1 is the inequality
  turned round and keeps its own proof.
- **Dec 19, 2026: prime exponents in any ordered field (page 0.9.1; 3644 → 3605).** Powers with whole-number
  exponents, the arrows they name, the operation as adding arrows, the undo, the wall, pulls, boosts by Doppler
  factor, turns as z/z̄ and the dual drift are now stated over any ordered field and proved without choice; the
  exponent bookkeeping reads core `Int.toNat_sub_toNat_neg` in place of `omega`. The page's one fact about a
  particular number, that an odd power of 2 blocks a turn, is on the fractions of page 9.2.5.7.
- **Dec 20, 2026: continued fractions in any ordered field (page 0.9.2; 3605 → 3573).** Expansions, the term rule
  for comparing them, Euclid's expansion of p/q and its canonical form, Gosper's stream moves and the square-root
  classes are now stated over any ordered field and proved without choice. Two shared facts made this possible:
  casting whole numbers keeps sums and order (`OrderedFieldFacts.intCast_add`, `intCast_mul_natCast`,
  `intCast_le_intCast_of_le`, `intCast_lt_intCast_of_lt`), proved case by case on the sign, since core's
  `Lean.Grind.Ring.intCast_add` and `intCast_mul` reach choice. Euclid's recursion now states its own decrease in
  place of the default tactic, which reached choice through `omega`.
- **Dec 20, 2026: complex numbers from the constructive reals, and why complex, free of choice.** Page 9.2.5.4.54
  names the constructive reals on our own fractions (`ConstructiveReal = BracketConstructiveReal Fraction`) and the
  complex numbers on them (`ConstructiveComplex`); page 9.2.5.4.53's worked example moved off core `Rat`. Complex
  numbers over any commutative ring are now a commutative ring (page 7.2.2, `ComplexNumber.instCommutativeRing`, with the conjugate), and
  page 9.2.5.4.54 adds inverses for numbers and complex numbers apart from zero and the complex numbers as the maps
  that keep a quarter turn, all using `propext` and `Quot.sound` only. Page 4.4.29.32's why-complex proofs were stated
  on core `Rat` and are now proved for any commutative ring with a half and set at the constructive reals; their own
  complex records gave way to page 7.2.2's. `inv_le_inv_of_le` moved from page 9.2.5.4.17 to `OrderedFieldFacts`
  (core's own `Lean.Grind.Ring.mul_neg` reaches choice; `OrderedFieldFacts.mul_neg` does not). 57 names came off the
  list.
- **Dec 21, 2026: the proof language's shortcuts in any ordered field (3517 → 3473).** The chain bound and its
  join form (with a size valued in any ordered field, not only the fractions), the bend, the one-hump test and
  bound, and the split into turn and stretch are now stated over any ordered field and proved without choice. The
  search for the first index where a test holds scans upward for a decidable test in place of splitting on whether
  one exists.
- **Dec 21, 2026: the borrowed moves (3473 → 3439).** Page 9.2.5.1's moves are choice-free: group by layers and
  the cross product (their identities by `constructive_ring` in place of `grind`), the guards (off the wall and a
  positive slope over any field and any ordered field; the probabilistic sum and monotone composition over any
  ordered field), deferred division (homogeneous coordinates), swizzle over any commutative ring, and the mirror move
  `view_as_reflected` over any field, with its swizzle and flip settings over any ordered field (where 2 is not
  zero). Off the wall now follows by multiplying by an inverse instead of splitting on which factor is zero.
- **Dec 21, 2026: the proof language's camera and curve moves (3439 → 3393).** The reflective prover's three
  moves (swap, regroup, collapse) are choice-free once their matches list every case: a match that ends in a
  catch-all after overlapping patterns reached choice. Setting the stretch aside, what it keeps and drops (page
  9.2.5's camera and query moves), the hull and Bézier bounds and halving search (page 9.2.5.1's curves) are stated
  over any ordered field; push's short-step bounds and the leash step (morph) are proved by hand from
  p = 2·(p / 2) + p % 2. The weak bound from a strict one on the whole numbers reaches choice through core's
  `Std.LawfulOrderLT Int`, so `Int.le_of_lt` is used there instead.
- **Dec 21, 2026: the showcase, Gauss–Lucas and the reverse triangle (3393 → 3350).** Page 9.2.5.2's showcase
  proofs in the plane (Pythagoras, Cauchy–Schwarz, two-number AM–GM) and its roots page (Gauss–Lucas, the size
  leash of the fundamental theorem of algebra) are stated over any ordered field; √2's descent is proved over the
  whole numbers by hand. A product is zero only when a factor is, by multiplying by an inverse once equality is
  decided from the order. The reverse triangle bound (page 9.2.5.3.15) follows by one ring identity in place of
  `grind`.
- **Dec 21, 2026: AM–GM and Young's inequality (3350 → 3336).** Proof-golf pages 9.2.5.3.12 and 9.2.5.3.13 are
  stated over any ordered field: the tangent-line move, AM–GM for n numbers and Young's inequality for every
  rational pair of conjugate exponents, with each `grind` step replaced by one ring identity and the root step by a
  strict-power comparison. Jensen's inequality by a supporting line (page 9.2.5.2) followed over any ordered field
  (3336 → 3332).
- **Dec 21, 2026: Rouché, its zero count and Brouwer (3332 → 3250).** The octant reader (page 9.2.5.2) is stated
  over any ordered field, with `<` decided from `≤` (`OrderedFieldFacts.decLtOfDecLE`). Its 64 cases are replaced by
  two lemmas: every point off the origin meets the exact condition of the octant it reads (`oct_spec`), and a point
  meeting octant n's condition reads n (`oct_eq_of_inOct`); a turn by 45° then moves each condition to the next.
  The product rule for turn counts is proved on the whole numbers by hand: both sides agree modulo 8 and differ by
  less than 8. The worked checks run over the choice-free fractions (`Moves.Fraction`); core's `List.getD` and
  `List.countP_eq_zero` reach choice, so the page writes out its own small versions.
- **Dec 21, 2026: π as a number, over any ordered field (3250 → 3236).** The choice-free fractions now sit inside
  every ordered field (`Moves.Fraction.cast`, page 9.2.5.7): top over bottom, keeping sums, products, negatives,
  inverses, powers and order (the canonical embedding, `Rat.cast` in Mathlib). Casting whole numbers keeps products
  without choice (`OrderedFieldFacts.intCast_mul`; core's version reaches it). Machin's brackets (page 0.3.2), the
  bound on their gap and π itself (page 9.2.5.4.7) are stated over any ordered field with unbounded whole numbers.
  The digit checks are computed once on the fractions by `decide +kernel` and carried into the field by the
  embedding, so π to four and to fifty places holds in every such field without choice. Pages that still work over
  `Rat` name the field (`pi (α := Rat)`) until they move.
- **Dec 21, 2026: the ring prover's coefficients, the arctangent walk, cos (π/2) = 0 and Euler's identity over any
  ordered field (3236 → 3205).** `constructive_ring` used to keep a numeral as that many copies of 1, so the linear
  prover built on it ran out of room on constants in the hundreds. Each monomial now carries a whole-number
  coefficient that adds when like monomials meet (soundness from the choice-free casts of whole numbers), so large
  constants cost no more than small ones. With it the arctangent walk (page 9.2.5.4.11), Machin's angle and
  cos (π/2) = 0 (page 9.2.5.4.12) and Euler's identity (page 9.2.5.4.13) are stated over any ordered field with a
  whole-number ceiling (`OrderedFieldFacts.WholeCeiling`: the whole number above x is the least one; the fractions
  have one, read off the pair by whole-number division). The angle values of (5 + i)² and (239 + i)² are computed on
  the fractions and carried across by the embedding. The term-by-term bound on how far the cos and sin series move
  (`series_succ_close_of_points_close`) is now its own lemma, and the arctangent page's bound on the series uses it
  with exp 1's partial sums under 3.
- **Dec 21, 2026: the angle as an area, and area by substitution (3205 → 3191).** Gregory's sum as a number, the
  area under 1/(1 + s²) as Gregory's sum (page 9.2.5.4.35), the move yield equal area by substitution itself, and
  Machin's identity on areas with the angle area from 0 to 1 equal to a quarter of π (page 9.2.5.4.36) are stated
  over any ordered field with unbounded whole numbers. The turned slopes of 1/5, 5/12 and 1/239 are computed on the
  fractions and carried across; the order facts between the numbers are left to the linear prover, which now
  handles them at any size.
- **Dec 21, 2026: Euler's walk (3191 → 3185).** The walk (1 + iθ/n)ⁿ of page 9.2.5.2, its stretch and its turn,
  is stated over any ordered field; Bernoulli's inequality and the bound on powers below 1 were already generic, and
  the page's `grind` steps are written out.
- **Dec 21, 2026: Γ(1/2)² = π, √π and Stirling's formula (3185 → 3089).** The half square, the swap of order, the
  bell's area to infinity squared equal to a quarter of π (pages 9.2.5.4.37 to 39), the root of any number at least 0
  (page 9.2.5.4.40), and Stirling's step, remainder and constant (pages 9.2.5.4.41 to 43) are stated over any ordered
  field with unbounded whole numbers; the worked examples run on the fractions.
- **Dec 21, 2026: the rest of the limits pages (3089 → 2894).** Γ at the half steps, Wallis' sine powers, Γ with a
  rate, Β as a number, rows and columns on a rectangle, B(a, b)·Γ(a + b) = Γ(a)·Γ(b), Watson's lemma with its error
  and the far ends' sums (pages 9.2.5.4.44 to 52) are stated over any ordered field with unbounded whole numbers. The
  half-line curve of Watson's page carries its field as a parameter. `bracket_ring` now tries the linear prover both
  ways (which reads division by a whole number as a fraction coefficient) before falling back to `grind`, which took
  the last choice uses out of these pages; one identity that needs t·t⁻¹ = 1 inside a product is written out, and one
  case split on 0 < x uses the order's own decidable test. What is left of the limits on the list is the fractions'
  own instance of unbounded whole numbers and the ceiling fact behind it.
- **Dec 21, 2026: the leaning helix and the pages on it (2894 → 2560).** The leaning-helix page (4.4.20.1: the
  lean, the wall, spin, shape, the front, the zigzag, Doppler and the walker), the number-jobs page (0.4.4.1), the
  mass reading (4.4.20.1), the speed ruler (4.1.5) and the vector part of the doubling page (0.4.4.2) now work on the
  repo's own fractions (`Moves.Fraction`) instead of core Lean's, whose numerals already reach choice. The general
  prover these pages leaned on (`grind`, `omega`) is replaced by choice-free tactics added to the ring prover's page
  (page 9.2.5, `ConstructiveRing`):
  - `constructive_field`: an equation in a field with letters in the denominators. Each inverse d⁻¹ whose d is known
    to be nonzero is tied by d·d⁻¹ = 1; cofactors for the ties are worked out power by power, cofactors for the
    equations in context by division on leading terms (clearing an inverse first where it blocks the division),
    and the ring prover checks the result. Familiar names: `field_simp` then `ring`, `linear_combination`.
  - `constructive_nonzero`: `a ≠ b` or `False` from a hypothesis `e ≠ f` whose equation follows linearly.
  - `constructive_linarith_cases`: the linear prover after splitting `a ≠ b` into the two strict sides, `P ∨ Q`
    into its cases, `P ∧ Q` into its parts, and a disjunction goal by deciding its first comparison.
  - `constructive_arith`: these in turn, with `decide_closed` (a decision only on goals with no letters); the
    stand-in for `grind` and `omega` on arithmetic goals.
  Small supporting facts: `OrderedFieldFacts.lt_or_gt_of_ne`, the fractions' `Std.Associative` and
  `Std.LawfulLeftIdentity` for addition (so core Lean's list sums work on them), decidable equality for the
  leaning helix's value types, and an explicit decreasing measure where a recursion had relied on `omega`. The
  doubling page's largest identities (the sedenions, the octonion sizes, the grouping gap and the Jordan identity)
  still use `grind`, because the ring prover's normal forms outgrow memory there.
- **Dial pages and the last trunk examples on `Moves.Fraction`** (2555 → 2481 declarations still reaching choice).
  The dial audit, the dial survey (per-element odds, the k-rising products, the necklace counts), the dial wall and
  the new-ties pages now state their fractions as `Moves.Fraction` and prove their arithmetic with the
  choice-free provers; the two cached cuts of e and the slope examples among the move examples moved the same
  way. Integer division by 2 and 3 uses core Lean's `Int.mul_ediv_add_emod` and the remainder bounds, which rest
  on propositional extensionality only. The provers gained three things: division by a single fact when dividing
  by all of them at once stalls, products of two linear forms multiplied out in the integer linear prover, and a
  nonzero test for a product of two factors each known to be nonzero. New supporting fact:
  `OrderedFieldFacts.natCast_inj` (casting whole numbers is one to one).
- **The rest of the dial branch, and choice-free order instances for whole numbers** (2481 → 2314). The repetition,
  size, growth, pendulum, negative-odds, corner-weight, fractional power set, support-count, power set, zoom, fractal,
  order, chaos and entropy-knot pages now prove their arithmetic with the choice-free provers, on `Moves.Fraction`
  where they had used core Lean's fractions. Three causes of choice turned up that reach well beyond these pages:
  - Core Lean's order instances for `Nat` and `Int` (`Std.IsPreorder`, `Std.LawfulOrderLT`, `Lean.Grind.OrderedAdd`,
    `Lean.Grind.OrderedRing`) are proved with `omega`, and its `BEq Int` comes from a linear-order package; all of
    them reach choice. `OrderedFieldFacts` now gives the same classes from core's choice-free order lemmas, at a
    higher priority, so `≤`, `<` and `==` on whole numbers no longer bring choice into a page that imports it.
  - A definition by recursion on two arguments at once (`bose m (n + 1) + bose (m + 1) n`) is compiled to
    well-founded recursion, which reaches choice; the bosonic count is now built row by row with plain recursion on
    each argument. A match on two lists with a wildcard last case (`| _, _ => 1`) is compiled through a bit test
    that reaches choice; spelling out the empty cases avoids it.
  - The default `simp` set uses lemmas that reach choice (`Nat.right_eq_add`); a length step is now
    `Nat.succ.inj`, and membership steps name `List.mem_cons_self` and `List.mem_cons_of_mem`.
  The field prover gained: clearing the fractions in an equation from the context before dividing by it, a nonzero
  test that clears a quotient's inner fractions (d·D = N with N free of them), that handles inverses and products
  of nonzero factors, and that falls back on field reasoning (d = 0 would force 1 = 0 or break a hypothesis);
  division that tries the ties first when the facts in order stall; and exponents worked out by evaluation
  (`d ^ (0 + 1)`). New supporting facts: `OrderedFieldFacts.ne_zero_of_mul_eq` and `eq_zero_of_eq_sub_mul`.
  Left on the list then: the support-count gap's dichotomy (`support_count_gap`) splits on whether an unbounded
  search finds anything, which needs excluded middle; and the doubling map's bit-shift fact (`doubling_shift`) was
  stated with core Lean's `Nat.testBit`, whose bitwise definition uses well-founded recursion. Both were restated on
  Dec 21, 2026 (see below).
- **The shapes branch, and a Gröbner step in the field prover** (2314 → 2170). The hypersphere, cube-simplex, several
  waves, rule breakers and shape directions pages moved to `Moves.Fraction` and the choice-free provers; the two
  toric chart pages (P² and P¹ × P¹) dropped `simp_all` and `classical` for case-by-case proofs that settle each
  `if` from the facts. Causes found on the way: a match over an enumeration with a wildcard last case
  (`| _, _, v => v`) compiles through a bit test that reaches choice, so the chart changes now list all nine cases;
  a structure's derived decidable equality stalls the kernel on fractions, so the Eisenstein pairs decide equality
  part by part. The field prover gained:
  - a Gröbner completion of the facts with a record of how each new polynomial is made from them (Buchberger's
    algorithm with whole-number coefficients, so a certificate reads s·(lhs − rhs) = Σ Kᵢ·(pᵢ − qᵢ) with s ≠ 0;
    `eq_of_scaled_sub_eq` closes it). It finds x = y from x⁻¹ = y⁻¹, which dividing one leading term at a time
    cannot;
  - every hypothesis d ≠ 0 brings d's inverse in with its tie d·d⁻¹ = 1 (Rabinowitsch's trick), so t·v = 0 with
    t ≠ 0 gives v = 0;
  - `constructive_split_parts` takes apart `P ∧ Q` hypotheses and equations of pairs, and `constructive_arith`
    compares pairs part by part;
  - `constructive_ifs` settles each `if` the context decides, splits the rest and closes contradictory cases (the
    stand-in for `split` then `simp_all` then `grind`).
  New supporting facts: `OrderedFieldFacts.mul_left_cancel_of_ne_zero`.
- **The quantum branch, and a prover for rings whose products need not commute** (2170 → 2003). The quantum pages
  (why i, the checkerboard, e^(iπ), the averages and energy shifts of 3.1.8, reflection positivity, the action and
  its cut independence, entanglement, the forced product and its algebraic joint, tunnelling) moved to the
  choice-free provers. Most of their operators live in rings whose products need not commute (quaternions,
  matrices), which the commutative ring prover cannot read. New:
  - `constructive_noncomm_ring` reads both sides as sums of words (atoms in the order they are multiplied) with
    whole-number coefficients, which commute with everything, and proves the two equal by reflection when the sums
    cancel (`NExpr.eq_of_check`, with `natCast_central` and `intCast_central`). Familiar name: `noncomm_ring`.
  - `constructive_noncomm` finds whole-number multiples of the equations in context that give the goal, reading each
    word as one letter (`linear_combination` with constant coefficients), and checks the identity with the first.
  The Gröbner step now divides out the common factor of its certificate, and a scaled certificate over the
  integers closes by `eq_of_scaled_sub_eq_int`; conjunction goals split into their parts. The quantum-noise and
  entropy-noise pages stay on core Lean's fractions for now: they share list sums with the information-theory page
  (7.5.4) and its users, which move together.
- **The relativity branch, and core Lean's sign lemmas swapped out** (2003 → 1647). Ten pages used core Lean's
  `Ring.neg_mul` and `Ring.mul_neg`, which reach choice; they now use the fraction facts' own `neg_mul` and `mul_neg`
  (2003 → 1962). Then 32 of the 36 relativity pages (frames, boosts, the Lorentz pages, general relativity, the
  cell and wall pages, the fuzzy pages) moved to the choice-free provers. The nonzero test now keeps to the order
  routes outside a field, so goals about whole numbers no longer try field lemmas. A few steps that need the
  integer decision procedure's handling of absolute values and remainders keep it for now, so those theorems stay
  on the list. Four pages stay on core Lean's fractions for now: relativity itself reads the thermodynamics page's
  fractions, twisted boosts and the built turns are read by
  pages in other branches (electromagnetism, the move bridges) that still use them, and the one-joint-zero page
  needs facts about core fractions the provers do not yet read. General relativity's bridges page stays with the
  information-theory family (7.5.4), which moves together.
- **Most of the forces and fields branch, characteristic-zero numerals and symbolic powers** (1647 → 1565). The force
  reach, flux tube, new force, Lee–Yang wall, cluster and spill, soliton rungs, dial potential and dark sector pages
  moved to the choice-free provers. Two additions to them: the nonzero test knows that a positive numeral is not zero
  in any ring of characteristic zero (`OrderedFieldFacts.charZero_ofNat_ne_zero`, from core Lean's `IsCharP`), and the
  arithmetic prover, as a last try, opens powers with a symbolic exponent (aⁿ⁺¹ into aⁿ·a) and tries again, which
  closes the inductive steps on matrix and product powers. Retried with these, more of the relativity pages' leftover
  steps went through too. The thermodynamics and electromagnetism pages, the diamond lattice and the point processes
  stay on core Lean's fractions for now: thermodynamics is read by the information-theory page (7.5.4) and the
  chemistry pages, electromagnetism reads thermodynamics and twisted boosts, and the diamond lattice reads the
  statistics page; they move with that family.
- **Leftover `grind` and `omega` steps retried across the library** (1565 → 1355). With the symbolic-power and
  characteristic-zero additions, every page that no longer uses core Lean's fractions had its remaining `grind` and
  `omega` steps retried with the choice-free provers (code only; comments and strings left alone). Steps the provers
  still cannot close keep their old tactic for now, and a few pages whose retries ran out of time or memory were left
  as they were (doubling, the fair field equation, the dial sweep, Clifford's pages, the Hopf invariant one page,
  Fermat's route and counterexample map, the fuzzy Griffiths page).
- **The famous-problems branch** (1355 → 1310). The Yang–Mills gap and P versus NP pages moved to the choice-free
  fractions and provers. The Fermat pages (the n = 3 and n = 4 cases and Frey's pieces) still read core Lean's
  fractions through their numerators and denominators, so they keep them for now; their whole-number steps moved
  to the choice-free provers, except the n = 3 descent step, whose retry ran out of time.
- **Finance, most of chemistry, and the move examples** (1310 → 1247). The finance page, the chemistry pages on
  quantum numbers, conservation, the periodic table, bonding, Gibbs energy and equilibrium, and the move examples page
  moved to the choice-free fractions and provers. The chemistry pages on gases, rates, acids, electrochemistry,
  organic chemistry, biochemistry and stoichiometry read the thermodynamics or information-theory pages and move
  with that family; the consensus page reads the information-theory page too. The Lean wrappers page, which many
  proof-language pages read, stays on core Lean's fractions for now.
- **The information-theory family, together** (1247 → 493). Twenty-three pages that share definitions moved at once:
  information theory (7.5.4) and the full information page, thermodynamics, statistics, measure and probability,
  graph theory, game theory, consensus, the quantum-noise and entropy-noise pages, relativity, twisted boosts,
  electromagnetism, the general-relativity bridges, the diamond lattice, the point processes, and the chemistry
  pages on gases, rates, acids, electrochemistry, organic chemistry, biochemistry and stoichiometry. New:
  `OrderedFieldFacts.div_lt_of_lt_mul` (a < b·c with c > 0 gives a / c < b). Steps that used core Lean's
  simplifier facts about fractions now finish with the ring prover; casts of whole numbers go through
  `OrderedFieldFacts.natCast_add`, `natCast_inj` and `natCast_pos`.
- **Sets, logic, numerics, the formal logarithm and the jet solver** (493 → 420). The logic and sets page,
  combinatorics, the numerical pages, differential geometry, Tate's formal logarithm and the jet solver moved to the
  choice-free fractions and provers. A few theorems keep core Lean's fractions for now because their proofs read a
  fraction's numerator and denominator (the gain-and-lose page's rational-root step, the fraction dial's count on
  the sets-from-the-operation page) or rest on such a theorem (the numerical pages' gamma bounds). The built turns and the one-joint-zero page stay on core Lean's fractions for now: their proofs lean on
  its simplifier facts in ways the provers do not yet cover.
- **Pages whose retries were too heavy at first** (420 → 368). Retried one page at a time: the Clifford page, the dial
  sweep, the Hopf invariant one page and Fermat's counterexample map now use the choice-free provers. One Clifford
  step, associativity of the multivector product, keeps `grind`: the choice-free provers run past the time limit on
  it. The doubling, fair-field-equation and fuzzy Griffiths pages still run past it as a whole and wait.
- **Definitions that pulled many theorems in** (368 → 315). Core Lean's `List.getD` reaches choice through
  `Nat.land` (its compiled lookup tests bits), so the combinatorics, elliptic counting, knot and partition pages
  now look list entries up with the ring prover's structural `atomAt`. The knot page's state pairing spelled out
  its catch-all case, which compiled through the same bit test. Equality of Eisenstein integers on the n = 3
  Fermat page is decided part by part, and its contradiction steps use `Decidable.byContradiction`; the page's
  remaining steps wait on gcd facts from `WholeNumberFacts`. Two single steps: the algebraic joint's wall step and
  the fuzzy Griffiths membership `ones ∈ signs` no longer go through core Lean's whole-number order package.
- **The gcd of signed whole numbers** (315 → 306). `WholeNumberFacts` gained a sixth section: core Lean's facts
  about `Int.gcd` (it divides both, common divisors divide it, coprimality through products and powers, the gcd of
  powers, of products with a common factor, and of the two numbers divided by their gcd, adding a multiple keeps
  it) proved again from the whole-number ones, with core's names and arguments, so a page changes `Int.x` into
  `WholeNumberFacts.Int.x`. Every one rests on propext and Quot.sound at most. Two whole-number facts came with them:
  the gcd of k-th powers is the k-th power of the gcd, and a common factor comes out of the gcd. The Fermat pages
  now use them; the n = 3 descent's remaining steps still lean on the integer decision procedure's handling of
  remainders and are the next work there.
- **Remainders and quotients by a number** (306 → 294). The linear prover with case splits,
  `constructive_linarith_cases`, now handles `t % c` and `t / c` for a positive numeral c on whole and signed whole
  numbers, the step `omega` was used for most often: when the plain try fails, it adds t % c + c·(t / c) = t,
  0 ≤ t % c and t % c < c (core Lean's `Int.emod_add_mul_ediv`, `Int.emod_nonneg`, `Int.emod_lt_of_pos`,
  `Nat.mod_add_div` and `Nat.mod_lt`, all free of choice), reads the remainder and the quotient as letters of their
  own, and tries again. `constructive_remainders` runs that step alone. With it, the remaining `omega` steps across
  the library were retried; those it still cannot close keep `omega` for now.
- **Three more last tries in the arithmetic prover** (294 → 257). `constructive_arith` now also compares two sides
  that are the same operation part by part (two quotients with the same denominator), reads casts of 0 and 1 as the
  numbers, and clears products and quotients by zero (the new `OrderedFieldFacts.div_zero`, from the field's
  convention that 0⁻¹ = 0), each followed by the provers again. With these the remaining `grind` steps across the
  library were retried; those still out of reach keep `grind` for now.
- **Four steps that called core Lean's field and order lemmas** (257 → 251). Core Lean's `Field.inv_mul` and
  `Field.of_mul_eq_zero` reach choice through `Classical.em`, and two ordered-ring facts reach it through its sign
  lemmas: the holomorphic gluing page uses `OrderedFieldFacts.inv_mul_rev`, the conventions page
  `OrderedFieldFacts.mul_ne_zero`, and the reflection-positivity page builds its two sign facts from
  `OrderedFieldFacts.mul_pos` and `mul_nonneg` with the linear prover.
- **The Fermat pages' whole-number steps** (251 → 226). `WholeNumberFacts` gained the facts those pages took from
  core Lean: coprime powers (`Coprime.pow`, `Coprime.pow_right`), a positive number's gcd is positive, aⁿ ∣ bⁿ exactly
  when a ∣ b for n ≠ 0 (whole and signed), and for a > 1 equal powers have equal exponents. Each keeps core's name
  and arguments, and the Fermat and logic pages now use them.
- **Two theorems restated, by the maintainer's decision** (226 → 224). `support_count_gap` claimed that every set built
  over atoms is on one side of the count gap. That either-or asks whether an endless search finds anything, which
  needs excluded middle, so it now states each side's consequence on its own: if supports stop, the count is at
  most polynomial; if they keep occurring, it is exponential at the middle. This says less than before: that every
  set falls on one side is no longer claimed, so "a half-exponential count belongs to no set" now holds for sets
  whose supports are known to stop or known to keep occurring. No other theorem used the old either-or. The doubling
  map's bit shift, `doubling_shift`, is now stated with the page's own `binaryDigit` (built by halving, one step at
  a time) and 2·x in place of core Lean's `Nat.testBit` and x <<< 1; it says the same thing.
- **Seventy-one more, page by page (224 → 153).** Ring identities that still used `grind` (path names, fresh look,
  the Riemann counting pages, Hückel and Möbius counts, congruence monoids, the Tate operator) now go through the
  constructive provers, with the noncommutative one for the path-name chains. Parity steps use two new whole-number
  facts, `succ_mod_two_of_mod_two_eq_zero` and `succ_mod_two_of_mod_two_eq_one`, and `two_mul_add_one_ne_two_mul`
  (an odd number is never even) for whole and signed numbers, in place of `omega`; this clears Hopf invariant one,
  the dial-zero unique splitting and the XOR fold. Matches with a catch-all case now list their cases (the many-cell
  dot product, the both-part of an alignment), and bounded integer searches read a finite table with `decide` (the
  Beraha numbers on the Lee–Yang cluster page). Three statements now name the characteristic: the logistic fold
  (`fold_eq`, `logistic_fold`, `logistic_iter_fold`) and the two new-force ratios `vector_over_tensor` and
  `every_rung_four_thirds` assume a field of characteristic zero, as their pages' sections and the original
  statements over the reals already did. In characteristic 2 these identities hold only by a case split on whether
  2 = 0, which needs excluded middle; no use of them is in characteristic 2. (Dec 27, 2026: the three facts on the
  logistic fold now cover every field again, characteristic 2 included. They ask only that `2 = 0` can be decided,
  `[Decidable ((2 : K) = 0)]`, as it can in every field with decidable equality and, with excluded middle, in any field;
  where 2 = 0 both sides are 0.)
- **Whole numbers that wrap round n, and thirty-nine more (153 → 114).** `WholeNumberFacts.FinRing.commRing` gives
  `Fin n` its commutative ring with no step reaching choice: the same adding, multiplying and casts as core's ring,
  with a negative times a number and the cast of a negative integer proved from the ring rules themselves, and powers
  by repeated multiplication (core's fast power recursion reaches choice). It has a higher priority, so the
  abstract-algebra, Lie-group and algebraic-joint pages that count in `Fin n` use it. A new field fact,
  `OrderedFieldFacts.mul_inv_of_ne_zero` ((a·b)⁻¹ = a⁻¹·b⁻¹ for nonzero a and b, with no case split), clears the
  two-port lens and the population and behaviour pages. Two statements now carry the hypothesis that makes them
  constructive, and say less than before: `Ecology.tsallis_two` assumes both diversities are nonzero (they are at
  least 1 in use), and `CellBiology.ci_hsa_field` assumes equality in the field can be decided (true of fractions,
  not of the constructive reals), since "one of two factors is zero" needs that decision. No other theorem used
  either.
- **Fifteen more (114 → 99).** The numerical-analysis and complex-analysis bounds, the elliptic turning, the
  translation dilation, the conventions' worked example and the casts of the sets page now read on `Moves.Fraction`
  instead of core `Rat` (same statements, on the choice-free fractions). The fuzzy Griffiths pinning reads list
  membership by its cases instead of deciding it (deciding membership of an integer goes through an order package
  that reaches choice). The grouping gap and sizes of the octonions, the Jordan identity, the sedenion facts and the
  3×3 dial homomorphism are still open for a different reason: they hold in every
  commutative ring, but the constructive ring prover's normal forms outgrow memory on them, so they wait on a leaner
  prover.
- **Two more pages onto choice-free fractions (99 → 71).** The one-joint-zero page (the fifth-power placement on
  Gaussian fractions and the all-or-nothing map) and the smooth-turn round of the turns-built page now read on
  `Moves.Fraction`; their statements are unchanged, on the choice-free fractions. The all-or-nothing map reads its two
  values by the size of 0 and of 1 (`qn_zero`, `qn_one_ne`) instead of simplifying with core fraction lemmas.
- **The Frey curve's pieces and the exponent-4 descent (71 → 46).** The parity and remainder steps of the Frey
  normalization, the minimal model and the bad prime at 2 now go through small whole-number facts instead of `omega`:
  `WholeNumberFacts.Int.emod_eq_of_eq_add_mul` (a = r + m·k leaves the remainder of r), `emod_four_cases`,
  `emod_four_of_odd`, `neg_emod_four_of_emod_four_eq_one` and `neg_emod_two_of_emod_two_eq_zero`, shared by the Frey
  page and the Fermat route (one proof each). The circle-operation restatement on that page reads on
  `Moves.Fraction`. Fermat's descent for x⁴ + y⁴ = z² (`no_x4_y4_z2`, `fermat4`) is choice-free: squares mod 4 by
  cases, the coprime split of a pair through a new `WholeNumberFacts.exists_coprime`, and coprimeness passed to
  divisors through `Coprime.coprime_dvd_left` and `coprime_dvd_right`, in place of core's versions, which reach choice
  through the gcd lemmas. The full route to Fermat's Last Theorem still waits on the exponent-3 descent.
- **Fermat for cubes, the octonions and sedenions, and the last fraction pages (46 → 2).** Three changes to the
  provers and the fractions carried the rest:
  - The linear prover (`constructive_linarith`) now rounds over the whole numbers: when no plain combination of the
    facts gives a contradiction, it divides each fact by the common factor of its coefficients and rounds the constant
    down (`lin_tighten`), eliminating first a letter with coefficient ±1 in an equation (the equality step of the omega
    test). The search runs on the linear forms alone and only the facts the final contradiction uses get proofs. This
    settles the parity and odd/even steps `omega` used to take (x + y even when both are odd, p + q even against p + q
    odd). Its case splits now name a hypothesis by itself rather than by its name, so a shadowed `this` is split
    correctly.
  - The ring prover (`constructive_ring`) keeps each list of monomials in order and adds two lists by merging them in
    one pass (`Poly.merge`, structural recursion, no sorting step and no well-founded recursion); the order only makes
    it fast, and soundness never uses it. Degen's eight-square identity (`oc_sizes_multiply`) now checks in seconds,
    and the sedenion facts, the octonion grouping gap and Jordan identity, the 3×3 dial homomorphism (now for every
    commutative ring and every k at once, with no case split on k = 0) and the Clifford grouping go through it.
  - The fractions gained `intCast_inj`, `mk_mul_den` (a/b times b is a), `exists_mk` and `intCast_pow`, so a page that
    read a fraction's top and bottom works with any pair that names it and divides by the gcd itself when it needs
    lowest terms (`WholeNumberFacts.Int.gcd_ediv_gcd_ediv_gcd`). Fermat's theorem for cubes in its circle-operation
    form, the fourth-power form and the tick's fraction channels read on `Moves.Fraction`.

  Fermat's theorem for cubes (`Fermat3.flt3`, with Euler's descent and the Eisenstein integers built from scratch) is
  now constructive, and with it the route pages that rest on it (`FermatRoute.flt_of_prime_case`,
  `CounterexampleMap.flt_of_deep_arrows`). Residues mod 9 are read by a whole-number witness below 9
  (`emod_natCast_witness`) and a check of the nine cases.
- **The last two (2 → 0), Dec 22, 2026.** Two declarations about core Lean's own fractions, the instance of unbounded
  whole numbers for `Rat` (`instWholeNumbersUnboundedRat`) and `le_ceil_toNat`, which used only that instance, were
  removed by the maintainer's decision: nothing in the library, the topic files, the Mathlib edition or the docs used
  them once the pages read on `Moves.Fraction`. With the list empty, `tools/choice_known.txt` and
  `tools/choice_known.py` were retired and the check became a plain rule: no declaration in the core library reaches
  choice.
- **The count gap whole again, Dec 22, 2026.** What the either-or was used for, that no set has a half-exponential
  count, is now proved without excluded middle as a refusal: `no_count_between_polynomial_and_exponential` (page
  1.4.5.1) takes a count that beats every polynomial and stays below 2^m at 2m atoms from some point on, and reaches a
  contradiction. The either-or itself is still not claimed.
- **Theorems no fraction could meet, Dec 22, 2026.** Seven theorems asked for a fraction with a property no fraction has
  (a square equal to −1; t² + 2t = 1; t² = 1 − t; t³ + t² + t = 1), so they were true and said nothing:
  `ThermoFused.wick_den` and `lens_fixed_point`, `DiamondLattice.golden_slope` and `ising_slope`,
  `GraphTheory.golden_fixed`, `golden_slope` and `ising_fixed`. They keep their names and now hold over any commutative
  ring or field (`ising_fixed` also asks for 2 ≠ 0, true of the fractions). Each has a witness theorem beside it that
  meets every hypothesis in the field of 41 elements (`WrapAroundField`, on page 9.2.5's wrap-round ring), so none
  can go empty again without the build failing.
- **One fact, one name, Dec 25, 2026.** `ThermoFused.wick_den` was dropped as a repeat of `ShapeDependencies.turn_den`;
  its witness, `ThermoFused.wick_den_witness`, stays on the thermodynamics page (5.2.1).
- **Next:** the brackets themselves onto the fractions (page 9.2.5.4.3); the facts about `Rat` itself (`Rat.num`, `mkRat`) get fraction versions as the pages need them.

## Assumptions

The check sees what Lean records as used (`getUsedConstants` of each declaration's type and value). A name that
only appears in a comment is not a dependency. Counting by declaration, not by line, is what the to-do list tracked while it existed.

## Known vs new

Known: constructive mathematics (Brouwer, Bishop), constructive reals (Bishop 1967; CoRN in Coq), and
`#print axioms` in Lean, which lists the axioms a declaration rests on. New here: the same walk run over a whole
library on every build as a list that can only shrink.
