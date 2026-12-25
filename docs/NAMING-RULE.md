# The naming rule

**What this is.** One rule for every name in the Lean code, in the three packages: the main library ([lean-library](../lean-library/)), the physics built on it ([lean-causal-composition](../lean-causal-composition/)) and the Mathlib edition ([lean-library-mathlib](../lean-library-mathlib/)). In force since Dec 25, 2026. What each project word means and where it comes from is on [NAMES.md](NAMES.md); words that mean something else elsewhere are on [NAMING-COLLISIONS.md](NAMING-COLLISIONS.md).

> **Name whatever you build in whole words. Name a proof move, and any fact listed in the proof index, by a sentence of whole words. Name every other fact by spelling its statement.**

## Which kind is it?

Case is Lean's: `UpperCamel` for structures and for tests that are true or false, `lowerCamel` for functions and fields, `snake_case` for facts.

| What you are naming | How | Example |
|---|---|---|
| a function, structure or field | whole words from [words.txt](naming/words.txt); no digits, no abbreviations | `sumOverRange`, `TwoByTwoMatrix`, `intercept` |
| Lean's own operation on a new type | its standard name | `Pair.mul`, `Matrix.inv` |
| the circle operation | `circ`, and `circK` with a dial: the only two short names | `circ a b`, `circK k a b` |
| a proof move, on the [move list](move-labels.tsv) | its sentence, usually opening `yield_`, `view_as_` or `is_`; nothing else opens like that | `yield_aggregate_equal_by_regrouped_composition` |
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
- **One definition per thing.** Before adding a function or structure, look for it. Two types may each have a `size`; one matrix type should not be defined twice.
- **One fact, one name, in every package.** The Mathlib edition uses the core library's name for the same fact, and Mathlib's own name for anything Mathlib already has.
- **The words** are standard in mathematics, physics, computer science or engineering, in American spelling, and never a person's name.

## The check

`python3 tools/names.py --check` runs on every push. It holds every name a change adds or renames to the rule, and says what is wrong with it:

- a word missing from [words.txt](naming/words.txt). Add it in the same pull request if it is a good one;
- a part of a small fact that is neither a piece nor something its statement names;
- `yield_`, `view_as_` or `is_` on something that is not a listed move;
- a retired word, a prime mark, a short hypothesis, or `k` used as a count.

`python3 tools/names.py --why NAME` explains one name. Tests: [test_names.py](../tools/tests/test_names.py), and [test_rename.py](../tools/tests/test_rename.py) for the renaming script.

Names from before the rule are let through by a list in each package: [math](../lean-library/tools/old_names.txt), [physics](../lean-causal-composition/tools/old_names.txt), [Mathlib edition](../lean-library-mathlib/tools/old_names.txt). The lists only shrink, and a finished name comes off with `python3 tools/names.py`.

**Left to the reviewer:** whether the words are the best ones, whether a sentence says what the statement says, and whether two names sit too close. The script reads the text of the files, so it can't see hypotheses declared by `variable`, the cases of an inductive type, or two definitions of one thing. Lean files under `topics/` follow the rule as they are touched; the script doesn't read them.

## Renaming an old name

1. **One job?** Say in one sentence what the function or structure does. If its honest name needs "and", or two verbs, it does two jobs. Don't hide that behind a vaguer name: leave the old name and raise how it could be split.
2. `python3 tools/rename.py PACKAGE OLD NEW "what it is"` changes the name everywhere it is used, in the Lean files and the live pages, and adds a line to [renames.tsv](naming/renames.tsv), the one list of old and new names. It reports files that declare their own fact of the same name, which it leaves alone.
3. In the two core packages, keep the old name working for now with a `deprecated_alias` line ([math](../lean-library/FusedAlgebra/Lean_9_4_1__Deprecated.lean); the physics package has its own). The Mathlib edition keeps no aliases.
4. `python3 tools/rename.py --verify origin/main` shows that no statement or proof changed: every Lean file has the same number of words and symbols as before, and each one that differs is on the list.
5. Build both core packages, run `python3 tools/theorem_lists.py` and `python3 tools/assumptions.py`, take the finished names off the lists with `python3 tools/names.py`, then run `python3 tools/precheck.py`.
6. The pull request lists the old and new names, with the ones you weren't sure of marked, so the reviewer judges those first.

Dated history, such as changelogs and old reviews, keeps the old names.

## Where it comes from

The pieces and the use of upper and lower case are [Mathlib's naming conventions](https://mathlib.org/contribute/naming.html), with a few pieces from core Lean's names for lists and numbers. The rule leaves Mathlib's way in three places: whatever is built gets whole words, listed facts are sentences, and hypotheses are named in words. Reason: a function is read far from where it is defined, so its name has to explain itself; a small fact is looked up from its statement, so its name has to be predictable; and a fact people cite should say what it means. The alternatives weighed were a short style for functions, Mathlib's style throughout, whole-word sentences for every fact, and a rule by how far a name is used.
