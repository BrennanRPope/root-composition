# The naming rule

**What this is.** One rule for every name in the Lean code, in the three packages: the main library ([lean-library](../lean-library/)), the physics built on it ([lean-causal-composition](../lean-causal-composition/)) and the Mathlib edition ([lean-library-mathlib](../lean-library-mathlib/)). In force since Dec 25, 2026. What each project word means and where it comes from is on [NAMES.md](NAMES.md); words that mean something else elsewhere are on [NAMING-COLLISIONS.md](NAMING-COLLISIONS.md).

> **Name whatever you build in whole words. Name a proof move, and any fact listed in the proof index, by a sentence of whole words. Name every other fact by spelling its statement.**

## Which kind is it?

Case is Lean's: `UpperCamel` for structures, types and tests that are true or false, `lowerCamel` for functions and fields, `snake_case` for facts.

| What you are naming | How | Example |
|---|---|---|
| a function, structure or field | whole words from [words.txt](naming/words.txt); no digits, no abbreviations beyond the ones printed mathematics uses (`exp`, `log`, `gcd`) | `sumOverRange`, `TwoByTwoMatrix`, `intercept` |
| Lean's own operation on a new type | its standard name | `Pair.mul`, `Matrix.inv` |
| the circle operation | `circ`, and `circK` with a dial: the only two short names | `circ a b`, `circK k a b` |
| a proof move, on the [move list](move-labels.tsv) | a sentence opening `yield_` for a proved fact, `view_as_` for a change of view, `is_` for a test, and nothing else opens like that; or a plain verb for a move that changes the shape ([the scheme for moves](../topics/9__reviews/9_2_5__proof-moves/README.md)) | `yield_aggregate_equal_by_regrouped_composition` |
| an instance, when it needs a name | `inst`, then whole words | `instPairSum` |
| a fact in the [proof index](PROOF-INDEX.md) | a sentence of whole words, the conclusion first, `equal` for = | `hidden_order_forces_adding` |
| any other fact | what its statement names, joined by the [standard pieces](naming/pieces.tsv), the conclusion first, then `of` and each named hypothesis | `circ_eq_add_add_mul`, `circK_comm` |

In a spelled name, `slope` stands for a written-out `1 + k * a`, and `wall` for `-1 / k`. A statement too long to spell usually has a definition hiding in it: name that first.

No name ends in a prime mark. If two facts would get the same name, say what sets them apart.

## Variables

- **A value gets one letter, and the letter has a role:** `k` is the dial and nothing else; `a b c d` are elements; `x y z` any value; `i j n` counts; `m` a slope in y = m·x + b, or a second count; `f g` an arbitrary function.
- **A hypothesis gets words** that say what the caller has to supply: `holds_at_one`, `positive`, `slope_nonzero`, not `h1` or `hx`. So does a test passed in: `(property : R → Prop)`.
- An argument nobody refers to may be `_`.

## One name for one thing

- **One word per meaning.** [retired.tsv](naming/retired.tsv) has the words that lost, and the word to use: 1 + k·a is the *slope*, not the lift or the stretch.
- **Naming the operation.** In a listed move, `composition` is the operation on any dial. In a fact about one of its two functions, `circ` or `circK` says which. So the *composition power* of a move is the `circK_power` of a fact, and the two aggregates are `circ_aggregate` on dial 1 and `circK_aggregate` on any dial.
- **One definition per thing.** Before adding a function or structure, look for it. Two types may each have a `size`; one matrix type should not be defined twice.
- **One fact, one name, in every package.** The Mathlib edition uses the core library's name for the same fact, and Mathlib's own name for anything Mathlib already has.
- **The words** are standard in mathematics, physics, computer science or engineering, in American spelling, and never a person's name.

## The check

`python3 tools/names.py --check` runs on every push. It reads every Lean file in the three package folders, their tests and build checks too, and holds the names a change adds or renames to the rule. It says what is wrong with them:

- a word missing from [words.txt](naming/words.txt). Add it in the same pull request if it is a good one;
- a part of a small fact that is neither a piece nor something its statement names. A piece may be added to [pieces.tsv](naming/pieces.tsv) only if Mathlib or core Lean already spells names with it;
- `yield_`, `view_as_` or `is_` on something that is not a listed move;
- a retired word, a prime mark, the wrong case, a hypothesis not named in words, or `k` used as a count;
- one full name declared in two files of the same package.

`python3 tools/names.py --why NAME` explains one name. Tests: [test_names.py](../tools/tests/test_names.py), and [test_rename.py](../tools/tests/test_rename.py) for the renaming script.

Names from before the rule are let through by a list in each package: [math](../lean-library/tools/old_names.txt), [physics](../lean-causal-composition/tools/old_names.txt), [Mathlib edition](../lean-library-mathlib/tools/old_names.txt). The lists only shrink: a finished name comes off with `python3 tools/names.py`, and on a pull request CI fails if a list has a line that main doesn't. A renamed name may keep a line for its `variables`, never for the name itself, so an old name can't be swapped for a new one that also breaks the rule. When a change makes the check itself stricter, a name that main already has, and that already breaks the stricter rule there, may go on a list; a name the change brings in may not.

**Left to the reviewer:** whether the words are the best ones, whether a sentence says what the statement says, whether a name matches its neighbours, whether two names sit too close, whether a thing is defined twice, and whether it does one job.

**What the script can't see.** It reads the text of the files, not Lean's own parse, so these are the reviewer's too:

- the letters of values: `(val : Nat)` passes, so the roles under Variables are the reviewer's to check;
- hypotheses declared by `variable`, after the colon (`: ∀ positive : 0 < x, …`) or in square brackets (`[h : Fact (0 < x)]`);
- functions defined inside another one, by `where` or `let rec`;
- a field whose type starts on the next line, and a declaration after an attribute with brackets two deep;
- a hypothesis whose type has no relation sign and isn't a test defined in this repo or one of Lean's usual ones (`IsUnit x`, `Even n` are seen);
- the case of a definition or a field that doesn't say what it hands back;
- `k` used as a count when its type isn't `Nat` or `Fin`, or beside `circK k`;
- the cases of an inductive type, a structure's constructor, notations, macros, `opaque` and `axiom` (CI refuses both) and the names of tactics;
- Lean files under `topics/`, which follow the rule as they are touched.

## Renaming an old name

1. **One job?** Say in one sentence what the function or structure does. If its honest name needs "and", or two verbs, it does two jobs. Don't hide that behind a vaguer name: leave the old name and raise how it could be split.
2. `python3 tools/rename.py PACKAGE OLD NEW "what it is"` changes the name everywhere it is used, in the Lean files and the live pages, and adds a dated line to [renames.tsv](naming/renames.tsv), the one list of old and new names. It prints every file that still holds the old name and why, such as a file with its own fact of that name.
3. In the two core packages, keep the old name working for now with a `deprecated_alias` line ([math](../lean-library/FusedAlgebra/Lean_9_4_1__Deprecated.lean); the physics package has its own). When an old name was for one number system and the new one works on any, the line says which: `deprecated_alias OrderDial.M2 := CircleOp.TwoByTwoMatrix on Int`, with parentheses around a system of more than one word, `on (CircleOp.ComplexNumber Int)`. Give the line the day the script wrote in renames.tsv (the day in UTC): `since "2026-12-26"`. The Mathlib edition keeps no aliases. A name that no release ever had needs no line, since nobody can have built on it: look for it at the last release's tag, and say so in the pull request.
4. `python3 tools/rename.py --verify origin/main` shows that no statement or proof changed: every Lean file has the same number of words and symbols as before, and each one that differs is on the list. In the files of `deprecated_alias` lines it checks that every old name is still there and stands for the same fact.
5. Build both core packages, run `python3 tools/theorem_lists.py` and `python3 tools/assumptions.py`, take the finished names off the lists with `python3 tools/names.py`, then run `python3 tools/precheck.py`.
6. The pull request lists the old and new names, with the ones you weren't sure of marked, so the reviewer judges those first.

Dated history, such as changelogs and old reviews, keeps the old names. So do pages and data drawn from the library as it stood on an earlier day: the landscape page (0.4.1), the shape dependencies (2.2.8), the proof engine (9.2.1) and the proof gallery (9.2.2).

## Where it comes from

The pieces and the use of upper and lower case are [Mathlib's naming conventions](https://mathlib.org/contribute/naming.html), with a few pieces from core Lean's names for lists and numbers. The rule leaves Mathlib's way in three places: whatever is built gets whole words, listed facts are sentences, and hypotheses are named in words. Reason: a function is read far from where it is defined, so its name has to explain itself; a small fact is looked up from its statement, so its name has to be predictable; and a fact people cite should say what it means. The alternatives weighed were a short style for functions, Mathlib's style throughout, whole-word sentences for every fact, and a rule by how far a name is used.
