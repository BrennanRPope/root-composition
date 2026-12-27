# Unit tests

**What this is.** Where the project's unit tests live, when a change needs one, and how to write one. Status: started
Dec 25, 2026 with a small first set. Parent: [CONTRIBUTING.md](../CONTRIBUTING.md). What else CI checks is on
[CI-COVERAGE.md](CI-COVERAGE.md).

## Why there are tests when Lean checks every proof

Lean makes sure that a proof fits its statement. Two things are left over:

- **Does a definition say what we mean?** A theorem about the wrong thing can still be proved. A test says it in plain
  numbers: 3 and 4 on dial 2 make 31.
- **Do the repo's own tools work?** Every merge leans on scripts such as `tools/sides.py`, and no proof looks at them.

For the core definitions the proofs themselves are a strong net: break one, and proofs in the same file fail as well. The
test adds the meaning in plain numbers, and it still holds if a definition and its theorems are changed together. The tools
have no such net, so their tests matter most.

A test is not a second proof. It works out one value and compares it. It proves nothing, so it never appears in the
theorem lists.

## Where a test goes

| What you are testing | Where the test goes |
|---|---|
| a definition in the math library, `lean-library/FusedAlgebra/…/Lean_<code>__<Name>.lean` | `lean-library/FusedAlgebraTest/Lean_<code>__<Name>.lean`, the same file name |
| a definition in the physics library, `lean-causal-composition/CausalComposition/…/Lean_<code>__<Name>.lean` | `lean-causal-composition/CausalCompositionTest/Lean_<code>__<Name>.lean`, the same file name |
| a build check in `lean-library/LibraryChecks.lean` | `lean-library/FusedAlgebraTest/LibraryChecks.lean`, on small theorems made up for the test |
| a whole check command, with the list of known cases it reads | the same folder, on a small library written to a temporary folder: `LibraryChecksRepeatedFacts.lean` is the pattern, and `SmallLibrary.lean` does the writing and compiling |
| a tool, `tools/<name>.py` | `tools/tests/test_<name>.py` |
| how a move is called | not here: its one example in `Lean_9_2_5__MoveExamples.lean` |
| a number or a picture on a page | not here: the page's own check script ([CI-COVERAGE.md](CI-COVERAGE.md)) |

Every file in these folders is run, so there is no list to add it to.

## When a change needs one

- **A new definition that others will build on, or a changed one:** a test with values you worked out by hand.
- **A new rule in a tool, or a changed one:** a test that breaks the rule and sees the tool catch it.
- **A bug in either:** a test that fails before the fix and passes after it.

A renamed theorem or a reworded page needs none, and neither do most new theorems: Lean has already checked them. Give a
theorem a worked example only when the example does one of these:

- **it shows what the statement says in plain numbers.** Slopes multiply: on dial 2 the slopes of 3 and 4 are 7 and 9, and
  the slope of 31 is 63.
- **it shows that its hypotheses can be met.** A theorem whose hypotheses nothing satisfies is still proved and says nothing.
  Use the theorem on actual values: `example : … := circK_rescale 6 2 3 1 2 (by decide)`.
- **it shows why a hypothesis is there.** 5 divides every middle layer of the 5-cube, but 4 doesn't divide the 6 in the
  middle of the 4-cube, so the lemma has to ask for a prime.

Start with the theorems other proofs lean on most. A move has its one example already, in `Lean_9_2_5__MoveExamples.lean`,
so don't write a second one here.

## How to write one

**For a definition,** use Lean's own `#guard`, one line per value, with the working in a comment above it:

```lean
-- 3 and 4 on dial 2: 3 + 4 + 2·12 = 31.
#guard circK (2 : Int) 3 4 = 31
```

- Work the value out by hand from the definition's plain words. A value copied from what Lean printed tests nothing.
- Pick values that would come out differently if the definition were wrong. 2 and 2 can't tell adding from multiplying.
- Give each branch of the definition a value: every line of a `match`, every side of an `if`.
- Try the edges that apply: dial 0, dial 1, a negative dial, the number 0, an empty list, a list of one, and the wall, where
  1 + k·a is 0.
- If order matters, test both orders.
- Count with whole numbers, integers and the project's own fractions (`Moves.Fraction`): no real numbers, no choice.
- For a number given by shrinking brackets, `SmallBrackets.lean` has a few that are exact by the third step, with the ends above 0,
  below 0, on both sides of it, and starting at 0, and one that closes in evenly on any fraction you give it.
  `SmallNumberCurves.lean` has a line whose heights are such numbers.
- For an area by boxes, `SmallHeights.lean` has a height t·(top − t) between any two ends, and `SmallShells.lean` a flat height whose
  areas grow toward both ends and close in on 3.
- For a walk or a curve, `SmallCurves.lean` has one of each, whose places, lengths and faces can be worked out by hand, with a step of any
  size and a word read as a number.
- For a whole-number table or a log of two tied readings, `lean-causal-composition/CausalCompositionTest/SmallTables.lean` writes a table
  row by row, reads it back as rows, and has two turns, a log whose answers read their run alone, a list of arrows and the four ends of
  two pairs.
- For a number that can't be printed, such as a constructive real, write an `example` that proves two particular numbers
  equal, or unequal by a step at which their brackets lie apart (`Lean_9_2_5_4_53__BracketConstructiveReals.lean`).
- No theorems about the mathematics in these files. A fact worth proving goes in the library, once.

**For a tool,** use Python's own `unittest`. Build a small repo in a temporary folder, break one thing, run the real tool
there, and check that it fails and says why. Test one repo that is in order too, so a tool that always complains is caught.
[test_sides.py](../tools/tests/test_sides.py) is the pattern, and `small_repo.py` next to it makes the folder.

**Then see it fail.** Change the definition or the tool on a copy and run the test. A test that still passes isn't testing it.
For a definition, a script makes the wrong copies: see [Trying wrong versions](#trying-wrong-versions).

## Running them

```
(cd lean-library && lake test)               # the math definitions; needs Lean (SETUP.md)
(cd lean-causal-composition && lake test)    # the physics definitions, the same way
python3 -m unittest discover -s tools/tests  # the tools; needs nothing but Python
```

CI runs all three on every push and pull request. `python3 tools/precheck.py` runs the last, and the first two with `--lean`.

To see which definitions have no test yet, after `lake test` in `lean-library`:

```
python3 tools/untested_definitions.py        # the foundation pages, by name; --all adds the rest of the math library
```

It covers every definition that hands back a value, and reads what Lean recorded when it compiled the tests, so there is no
list to keep and a rename changes nothing. It is a report, not a gate: a gap doesn't fail.

## Trying wrong versions

After `lake test`, give the script the name of a library file, without `Lean_`, and the definitions to try, or none for all:

```
python3 tools/wrong_versions.py 0_7__SlopeIntercept lawMap   # --physics for the physics package
```

It makes wrong versions of each definition, one slip each: a sign, number or name taken for another, one side of an "and" or a
line left out, a minus lost, two things turned round, a name held at 0 or 1. It tries the definition's examples on every one,
and prints those that no example catches. Read them one by one. Some are the same function written another way, or change a line
that no input reaches. The others are gaps: add an example that tells them apart.

Run it by hand, on the files a change touches. It takes seconds for most files, and minutes for a search that calls itself.
It is a report, not a check, and nothing depends on it. It only knows the slips it makes, so think up a few of your own as well.

Each definition gets one line that adds up: so many wrong versions, of which so many were caught, not caught, and couldn't be
judged. The last are named with the reason: they ran out of time, called themselves without end, met one of Lean's own limits,
or took Lean down. "2 more can't use a copy" means that two examples fail on a copy of the definition as it stands, mostly
because they reach it in another way, so they were set aside. A definition that can't be copied is named, to be looked at by hand.

The script ends with exit code 1 when it couldn't do all its work: at once when it doesn't know the page or the name, or when
Lean can't run at all, as before `lake test`; and at the end when Lean went down on a wrong version or a definition's own
examples took too long.

If a test shows that a definition or an axiom is wrong, don't change either to make it pass. Open an issue with the value you
expected and the value you got.

## Next steps

Not tested yet, most fundamental first:

- **The rest of the math library,** a file at a time, starting with the files most others build on.
  `python3 tools/untested_definitions.py --all` counts them by file.
- **The other files of the proof moves:** on page 9.2.5.1 `Animate`, `Curves`, `InvariantDerivative`, `LevelSets` and
  `ViewAsMirror`; on page 9.2.5 `CameraQuery`, `MoveCounts`, `Reflect`, `TryMoves`, `WholeNumberFacts` and `WrapAroundField`.
- **Conditions inside one proof** (page 9.2.5.9.1.7, `SameCurve`): `Paced`, `Fits`, `Ready`, `FineFor`, `Choices` and `Written`. Each only
  gathers what one step of that proof hands to the next, and nothing else builds on them, so they can wait.
- **The physics definitions,** where a definition is furthest from the plain words it stands for. The tables, turns,
  write orders, logs and ticks that the pages under 3.3.3.4 share have tests; the other files that most others build on come next.
- **The tool that keeps the list of claims** (`claims.py`).
