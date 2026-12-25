## What this changes

<!-- One or two sentences: what a reader will see that they didn't before. -->

## What existing work this builds on

<!-- Papers, books, arXiv numbers, mathlib names. Author, year, where. -->

-

## What is new

<!-- What goes beyond the literature, labeled plainly, with how sure we are
     ("proved in Lean", "checked numerically", "not found stated"). Write "Nothing new" if so. -->

-

## Assumptions

<!-- Setting (numbers, rings, fields), sign conventions, anything taken on trust. -->

-

## How it was checked

<!-- Which checks you ran (python3 tools/run_checks.py <paths>), and the Lean build if the library changed.
     See docs/SETUP.md. -->

-

## Checklist

<!-- What the reviewer reads for is in docs/REVIEW.md. -->

- [ ] Builds on published work first, and every source is cited above
- [ ] The write-up has an "Assumptions" section, and each new result is marked known or new (a "Known vs new" section, or a row in docs/KNOWN-VS-NEW.md)
- [ ] Names follow the literature; naming collisions checked, and any new one added to docs/NAMING-COLLISIONS.md
- [ ] CI passes: the Lean library builds with no `sorry` and standard axioms only, ASSUMPTIONS.md is current, and every topic check passes (the mathlib workflow passes too if the port is touched)
- [ ] Pictures: a labeled figure for each result, with the script that makes it
- [ ] Saved check output (`*_output.txt`) updated for any check whose results changed, and every changed file's hash updated in its folder's `SHA256SUMS`
- [ ] New pages carry a tree code and a status mark (W, O, S or X), and are registered in docs/TREE.tsv
- [ ] INDEX.md updated if a topic or page was added
- [ ] VERSION not changed
- [ ] No theorem removed or weakened, or each one is explained above
- [ ] No change to a workflow, a check, its list of exceptions or docs/REVIEW.md, or each one is named above
- [ ] If an AI assistant wrote part of this, the parts are named above

By opening this pull request, I agree that the code is contributed under the Apache License 2.0 and everything else under CC BY 4.0, as described in [CONTRIBUTING.md](https://github.com/BrennanRPope/root-composition/blob/main/CONTRIBUTING.md#licensing-of-contributions).
