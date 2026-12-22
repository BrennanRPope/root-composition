# Choice-free numbers: the batch brief

**What this is:** the shared instructions for the sessions that take the number pages (9.2.5.4.\*) off the choice
to-do list in parallel, one batch of pages each (split on Dec 18, 2026). Status: finished, kept as a record; the to-do list was emptied on
Dec 22, 2026 and the check is now a plain rule. Parent:
[CHOICE-FREE.md](CHOICE-FREE.md). Each session is told its batch letter and pages; everything else is here.

## Batches

| Batch | Pages (9.2.5.4.n) | Theme |
|---|---|---|
| main thread | 1 to 5, 14, 53, Limits, and the shared files (OrderedFieldFacts, WholeNumberFacts, Check, choice_known.txt) | the bottom of the chain |
| A | 15 to 25 | integrals, curves and Γ's first steps |
| B | 26 to 34 | boxes, logs and Γ of a number |
| C | 35 to 40, 47 to 51 | Γ(1/2)², Beta and Watson |
| D | 6 to 13, 52 | log, π, angles and Euler's identity |
| E | 41 to 46 | Stirling, Wallis and sinh |

## The brief

Repo: github.com/BrennanRPope/root-composition. Read CLAUDE.md, README.md, INDEX.md, docs/SETUP.md and docs/CHOICE-FREE.md first.

The bar (Dec 17, 2026): everything in Root Composition is constructive and does not rely on choice. Lean's check #check_choice_free (lean-library/Check.lean) fails the build if a declaration reaches Classical.choice and isn't on lean-library/tools/choice_known.txt. That list may only shrink.

Why these pages still reach choice, and what moves them:
1. Core Lean's fractions (Rat) reach choice even in their arithmetic (Rat.instSub, Rat.add, instFieldRat). So a statement about Rat reaches choice whatever its proof does. A declaration only comes off the list once it is stated over a general ordered field. Use this bundle (see Lean_9_2_5_4__Limits.lean and Topics/Lean_0_3_1__E.lean for worked examples):
   open Lean.Grind
   variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
   For casts: attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast OrderedFieldFacts.decEqOfDecLE
2. Tactics that reach choice: grind, omega, simp with arithmetic lemmas, by_contra, Classical.em, WellFounded.fix, ac_rfl, and core Rat lemmas (Rat.le_trans etc.). Choice-free replacements: constructive_ring (ring identities, works on Nat too), constructive_linarith (linear facts only; for products write a calc with constructive_ring identities), decide, by_cases on a Decidable fact, structural recursion, rfl/show, the facts in Foundations/Lean_9_2_5__OrderedFieldFacts.lean (le_trans, mul_pos, div_mul_cancel, one_div_le_one_div, ...), whole-number gcd and coprime facts in Foundations/Lean_9_2_5__WholeNumberFacts.lean (core's `Nat.gcd_*` and `Nat.Coprime.*` lemmas reach choice), and Nat lemmas such as Nat.le_of_add_le_add_right, Nat.add_left_cancel, Nat.sub_add_cancel, Nat.lt_or_ge, Nat.le_total.
3. Brackets: Bracket α only needs [Sub α] [Zero α] [LE α] [LT α]; ofRat, le_trans and e need the full bundle. At Rat, a goal produced by a full-bundle lemma can carry a second form of the same instance, and grind then fails to match it: restate the goal with show first.

Your job, in order, inside your pages only:
(a) Every lemma whose statement is only about fractions (no brackets): restate it over the bundle above and prove it without choice. Rat call sites keep working because α is inferred. Cached exact values (theorems named cached_..., proved by decide +kernel) stay at Rat.
(b) Every bracket-level definition or theorem whose upstream pieces are already general (check what it uses): make it general the same way.
(c) Everything else: replace grind, omega and simp-with-arithmetic by the choice-free tactics above, keeping each theorem's name and statement. This makes the later generalisation mechanical even where the count doesn't move yet.
Keep every theorem name and statement that other pages use (a statement may gain α, no other change). Don't edit files outside your batch. If you need a new general fact (a field or order fact), put it in a section at the top of your page headed "-- To move to OrderedFieldFacts" and list it in your report; the main thread moves it, so shared files stay in one place.

Rules (the project's standing rules, with reasons in docs/DECISIONS.md):
- Better later: pick the long-term-better option over the quicker one, always.
- Refactor relentlessly: take any inconsistency or chance to centralise at once, and list it in your report.
- One proof per fact: check docs/PROOF-INDEX.md before proving anything; never two proofs of one fact. Deletes wait for the maintainer's approval: list them.
- No real numbers (Real, Complex, Float, Mathlib) anywhere; core Lean only.
- Global, geometric proofs; no case-by-case splitting at arbitrary ranges.
- No axiom changes, no version change, never call the theory "the law", move names are the maintainer's call.
- Commits end with: Co-Authored-By: Claude <noreply@anthropic.com>

Build and checks (from the repo root):
- Install Lean as docs/SETUP.md step 3 says (elan, toolchain from lean-library/lean-toolchain, v4.37.0-rc1).
- While working: cd lean-library && lake build FusedAlgebra.Foundations.<Module> (one page), then lake build FusedAlgebra (everything that depends on it).
- Check one declaration: a scratch file with import <Module> and #print axioms <name>, run with LEAN_PATH=$PWD/build lean scratch.lean in lean-library. Classical.choice must not appear.
- Full build: bash lean-library/build.sh (runs Check.lean). When it lists names that no longer reach choice, run python3 tools/choice_known.py from the repo root, then rerun Check (cd lean-library && LEAN_PATH=$PWD/build lean Check.lean). It must pass with no new names: never add a name to choice_known.txt.
- After the build: cp lean-library/build/theorems.tsv lean-library/theorems.tsv; (cd lean-library && python3 tools/theorems_md.py); for t in assumptions tree proof_index move_counts cached_values saved_outputs; do python3 tools/$t.py; done; then python3 tools/precheck.py, which must end "All steps passed".
- Add a dated bullet to docs/CHOICE-FREE.md's progress list (what moved, how many names came off).

Branch and merge:
- Work on your own branch, claude/choice-numbers-<your letter>. Merge to main only when the full build, Check and precheck pass and the choice list only shrank.
- Before pushing, git fetch and merge main. Generated files (theorems.tsv, assumptions.csv, docs lists, choice_known.txt) will conflict with the other batches: take either side, rebuild, rerun choice_known.py and the generators, and precheck again. Other batches are working on other pages at the same time, so expect main to move. Since Dec 18, 2026 the numbers of page 9.2.5.4.53 are `BracketConstructiveReal` (namespace `BracketConstructiveReals`, tactic `bracket_constructive_real_ring`), renamed from `BracketComputableReal`: when main's rename meets your edits, keep your change and the new name. The same day `OrderedFieldFacts.Archimedean` became `OrderedFieldFacts.WholeNumbersUnbounded` (same fields, `wholeAbove` and `le_wholeAbove`; names say what they mean, not who), so use the new name.
- After pushing, check CI on main (Actions: CI, Reality Check, Release) and fix at once if it goes red.

Report back (short, plain words, first line the result): how many names came off the list, which pages are fully choice-free, what still reaches choice and why (usually an upstream page still on Rat), facts you parked under "To move to OrderedFieldFacts", refactors you took, anything that needs the maintainer's approval (deletes, names), and the commit on main.
