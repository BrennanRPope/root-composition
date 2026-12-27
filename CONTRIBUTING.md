# Contributing to Fused Hyperoperation Algebra

Thank you for helping. This is a research project in mathematics, run like an open source software project: every
result sits in a folder with its write-up, its checks and its pictures, CI rebuilds the proofs on every push, and
changes come in as pull requests. You don't need to be a professional mathematician to help. A clearer sentence, a
missing citation or a check that catches a slip is as welcome as a new theorem.

This page says how to get set up, what kinds of help are most useful, what every change needs, and how a change gets
in. The [code of conduct](CODE_OF_CONDUCT.md) applies to every part of the project, and
[docs/GOVERNANCE.md](docs/GOVERNANCE.md) says who decides what.

## Contents

- [Ways to help](#ways-to-help)
- [How we work](#how-we-work)
- [Sharing an idea that isn't finished](#sharing-an-idea-that-isnt-finished)
- [Get set up](#get-set-up)
- [Design principles](#design-principles)
- [What every change needs](#what-every-change-needs)
- [Tree codes and status marks](#tree-codes-and-status-marks)
- [How to add a topic](#how-to-add-a-topic)
- [Checks, saved output and SHA256SUMS](#checks-saved-output-and-sha256sums)
- [Lean proofs](#lean-proofs)
- [Proposing a result](#proposing-a-result)
- [Reporting a mistake](#reporting-a-mistake)
- [Commits and pull requests](#commits-and-pull-requests)
- [Releases](#releases)
- [Licensing of contributions](#licensing-of-contributions)
- [Getting help](#getting-help)

## Ways to help

**Where to start.** [docs/OPEN-TASKS.md](docs/OPEN-TASKS.md) lists work you can pick up without knowing the whole
theory: claims whose every dependency is already proved, claims one step away, and pages with a named gap. The
[claims map](docs/CLAIMS-MAP.md) shows the same thing as a picture: what rests on what, coloured by how sure it is.
Both are generated from the claims table, so they are never stale on main. (Taken from the PFR and Equational
Theories projects, whose blueprints and "outstanding tasks" lists let newcomers take a single piece.)

Roughly from smallest to largest:

- **Fix a slip.** A broken link, a typo, a stale number, a sentence that doesn't say what it means. Open a pull request
  directly; no issue needed.
- **Find the literature.** Many results here are marked "not found in the literature". If you know where one is
  already done, say so: that is one of the most useful things anyone can do for this project (see
  [Design principles](#design-principles)). Use the [error report](.github/ISSUE_TEMPLATE/error-report.yml) form, or
  fix the write-up's Known vs new section in a pull request.
- **Report a mistake** in a claim, a proof or a check. See [Reporting a mistake](#reporting-a-mistake).
- **Add a check.** A write-up whose numbers have no check script (docs/CI-COVERAGE.md lists them) can get one.
- **Formalize a result in Lean.** Many results are checked only numerically. Moving one into the library turns
  evidence into proof.
- **Add an Assumptions section** to an older write-up. `python3 tools/assumption_sections.py` lists the ones that
  still lack one.
- **Propose a new result or topic.** See [Proposing a result](#proposing-a-result) and
  [How to add a topic](#how-to-add-a-topic).

Issues labeled `good first issue` are small and self-contained, and `help wanted` marks work the maintainer would like
help with.

## How we work

Work is tracked in [GitHub Issues](https://github.com/BrennanRPope/root-composition/issues), one issue per
piece of work, including each lead on the README's short list.

1. **Pick an issue.** Comment `/claim` on it to say you're taking it, so two people don't do the same work. A small
   bot marks it `status: running` and assigns it to you; comment `/release` to give it back.
2. **Open a pull request** that says `Closes #N` in its description. Merging it closes the issue.
3. **Status labels** show where each open issue stands:
   - `status: backlog`: not started; free to pick up.
   - `status: running`: someone is working on it.
   - `status: needs Brennan`: waiting on a decision from the maintainer.

A closed issue is done. If you want to work on something with no issue yet, open one first.

## Sharing an idea that isn't finished

The Polymath projects found that a group thinks best when people share small steps early, and their rules work here
too (unproven Dec 1, 2026):

- **Half-baked is welcome.** "It's OK for a mathematical thought to be tentative, incomplete, or even incorrect."
  Post it in the **Research** category of [Discussions](https://github.com/BrennanRPope/root-composition/discussions)
  as soon as someone else could pick it up from where you are.
- **One step at a time.** Each post should be one small piece of progress, said as plainly as you can. If it's messy,
  give the rough plan first.
- **Long material goes in the repo.** A worked argument becomes a page (start it as W or O on the tree); the
  discussion keeps a short summary and a link.
- **Anyone can sum up.** When a discussion gets long, anyone may post a short "where this stands" summary.
- **Criticise the argument, not the person.** Be polite and constructive; the [code of conduct](CODE_OF_CONDUCT.md)
  applies.
- **Say where an idea came from.** The working conjectures that steer the project are kept in [docs/INTUITIONS.md](docs/INTUITIONS.md) as part
  of the story, misses included. A discussion that steers the work is linked from the page it led to, and the
  people in it are credited there and in [CONTRIBUTORS.md](CONTRIBUTORS.md).

## Get set up

[docs/SETUP.md](docs/SETUP.md) takes a fresh machine to the same results CI shows: the Python packages, the pinned
Lean version, and the commands for the checks and the Lean build. The short version:

```
python3 -m pip install -r tools/requirements-checks.txt
python3 tools/run_checks.py --framework        # expect: every framework check passes.
bash lean-causal-composition/build.sh          # both Lean packages; needs Lean, see docs/SETUP.md
```

**Before you push,** run `python3 tools/precheck.py`. It rebuilds every generated file (the tree, CLAIMS.md, the
claims map and open tasks, the coverage map) and runs the framework checks, so CI doesn't go red over a file you
forgot. Add `--lean` if you changed the Lean library, or `--check` to change nothing and only report. Run it after
your last change and before each push to a pull request, and push when it ends "All steps passed". `--fast`
leaves out the framework checks and takes seconds. A framework check that fails only because a Python library is
missing on your machine is reported as skipped; CI installs the libraries and runs it.

## Design principles

The project's first design principle is to build on published work, and most of the rules below come from it.

The reason behind each standing rule, and the date it was adopted, is in [docs/DECISIONS.md](docs/DECISIONS.md).

### Write for contributors

Every page is written for an outside contributor or researcher. State goals, decisions, results and open questions
the way the project would state them to someone joining it: no quotes of individuals, no call or chat notes, no
personal remarks, and no notes addressed to whoever works on the page next. Where work is unfinished, give it a
"Next steps" or "Future work" section. The journey of a result, misses included, is welcome; tell it as the steps
that were taken.

### Build on published work first

Follow the existing literature wherever possible: its names, notation, conventions and results. Don't invent new ones.
Anything that goes beyond the literature is welcome, but it has to be labeled clearly as new.

- Every claim is marked **known** (with the published work it rests on) or **new**, labeled plainly. The running tally
  [docs/KNOWN-VS-NEW.md](docs/KNOWN-VS-NEW.md) does this for the whole project; a write-up can also carry its own
  Known vs new section.
- Names follow the literature, so mult-add is the *circle operation* of ring theory. Where one of our names still
  means something else elsewhere, [NAMING-COLLISIONS.md](docs/NAMING-COLLISIONS.md) says so.
- When an idea turns out to be a case of an existing theory, say so and use that theory's language.

### The other design principles

- **New facts go to the goals.** Try each not-in-print result against quantum gravity and the theory of everything
  first, then the Millennium problems, and record the outcome in `topics/9__reviews/9_3_4__new-facts-levers/`.
- **Look at the dial map first.** For any problem, find the neighbouring work on `topics/1__dials/1_1_1__dial-map/` before starting.
- **Neighbours include Mathlib.** Search Mathlib's Lean proofs, not just papers, for lemmas to depend on or borrow;
  record useful links in `topics/9__reviews/9_1_4__mathlib-map/`.
- **Watch for new dials** in the Root Composition vein, and add any you find to the dial map.

### How results are made and labeled

- **Prove it in Lean as soon as it is exact.** Any piece of the model clear enough to state as a theorem goes into
  Lean right away. Numerical checks are one-time runs
  with saved output and a picture, kept out of CI so CI stays quick. Every report says which parts went into Lean and
  which stayed numerical.
- **Write the rule-it-out test first.** Before a run, write down what result would kill the idea, then run it, and
  keep the negatives, as in test-driven development.
- **Let the moves pick the number system.** Before calculating, write the moves the problem makes, square each, and
  read the sign: a move that squares to −1 (or Δ = p² + 4q < 0) wants complex numbers, +1 (Δ > 0) split, 0 dual;
  moves that stop commuting but still group want the quaternions or the four-part join; moves that fail to group are
  octonion territory, outside the operation. Read results back as reals. The rule, the job of each system and worked
  examples are on [0.4.4.1](topics/0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md).
- **Ask before anything goes into the axioms or the core results.** A proved theorem does not change them by itself.
  After each one, the maintainer decides whether and how to add it, with what that would change; pieces added by hand stay
  marked *unproven* until they are derived. Read
  [docs/AXIOMS.md](docs/AXIOMS.md) before proposing any addition, update it in the same push as any addition the maintainer
  approves, and add an entry to [docs/AXIOM-CHANGELOG.md](docs/AXIOM-CHANGELOG.md), the running list of every change
  to the axioms and core results, with what it fixed and what it broke.
- **Keep one list of axioms.** Only [docs/AXIOMS.md](docs/AXIOMS.md) says how many axioms there are or lists them; every
  other page links there, so a change to the axioms is made in one place and no other page goes out of date.
- **Label every forced fit.** Trying a fit is fine, and a forced fit is never passed off as a result. When a parameter, piece or form is chosen to match a target instead of derived, the page
  is flagged **forced fit** on the tree and the claim in the `forced-fit` column of the claims table, each saying what
  was tuned, against what, and where it broke ([docs/TREE.md](docs/TREE.md)).

### Saying no more than is shown

Six house rules from the Dec 15, 2026 review, one for each way a sentence here has said more than its evidence. A reviewer checks a change against them.

1. **Say which step Lean checks.** Beside a physics or modelling result, "Lean: X" is not enough when X is only the last algebra step. Write "Lean checks the last step; *the field equation* is a hypothesis", naming what enters as a hypothesis.
2. **Name the chosen piece in the opening.** A page that chose or fitted a form (a cost, a size, a rule picked to give γ = 1) says so in its first lines, not only in a lower section. Never write "nothing tuned" or "from the axioms alone" when a piece was chosen.
3. **Keep "proved" for proofs.** A hand argument is "shown by hand"; a result resting on interval arithmetic or other computation is "computer-assisted"; neither is refereed until it is; and "proved in Lean" means a Lean theorem with no named input standing in for the hard step.
4. **No counts that stand in for depth.** Don't put "65 checks, 22 Lean theorems" beside a claim, or a theorem total in a citation or summary. Where a count is really needed, generate it and say what kind of statements it counts (most are short identities).
5. **Names don't speak for statements.** Where a Lean name or page title promises more than the statement (`NoFreyCurve`, "Rouché", "a proof language"), the sentence beside it says what is actually stated: a reduction, a discrete or sampled version, a vocabulary of named lemmas.
6. **Current state first, history after.** A current-facing description (README, FOR-MATHEMATICIANS, AXIOMS, an S page's opening) says what holds now in one place. Dated notes ("Dec 9: …") go in the changelogs or the page's own history section, and open problems are marked as future work, apart from results.

Also: "not found in print" says which searches it rests on ("in the searches recorded on this page"); "new" in the novelty column means a real search found nothing, not that the reading is ours.

### Test against observations, not against another theory's readings

When a page tests the theory against data, compare its predictions with what was observed, refitted with our own
model where that is possible. Don't compare against a number someone already inferred from the data with general
relativity or another theory (a mass fitted with Einstein's waveforms, a shadow size calibrated with Kerr simulations),
because that number already assumes the answer. (An early reading of the GW250114 ringdown did this; the rule
came out of that.) Where the raw data or the refit is out of
reach, say so and mark the comparison as unproven, for example in a short "Raw or unproven" table on the page
([4.4.29.29](topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_29__spin-check/README.md) has one). Prefer
quantities the other theory's reading can't move, like a ratio that cancels the fitted mass.

### Write affine maps as y = mx + b

When a page writes an affine map, use school algebra's letters: y = m·x + b, slope m, intercept b. The element a on
dial k is the line with slope m = 1 + k·a (the lift) and intercept b = a. Where b would clash with the operation's second
element, write m_b and b_b, or rename the elements a₁, a₂. Where the letters don't fit (a third letter for the plane
law, matrices, tensors), say so rather than force them. The page
[`topics/0__trunk/0_7__slope-intercept/`](topics/0__trunk/0_7__slope-intercept/README.md) has the full map and the
places it strains.

One more rule runs through the whole project: an outcome must be geometric, with a geometric underpinning we're sure
of, before it counts as a result.

## What every change needs

1. **Start from published work.** Before working something out from scratch, look for where it is already done, in
   papers, textbooks or mathlib. If it exists, build on it and use its language.
2. **Cite sources.** Give author, year and where it appeared (journal, book, arXiv number, or mathlib name) for every
   result the change rests on. Credit prior work by name, and when something turns out to be a rediscovery, say so
   plainly and name who found it first.
3. **Known vs new, for every result the change adds:** either a "Known vs new" section in the write-up, next to its
   Assumptions section, or a row in the running tally [the running tally](docs/KNOWN-VS-NEW.md). Either way:
   - *Known*: what is already in the literature, with citations.
   - *New*: what this change adds, labeled plainly, with how sure we are ("proved in Lean", "checked numerically",
     "not found stated in the literature", and so on). If nothing is new, say so. A clean re-derivation of known math
     is still useful when it is labeled that way.
4. **An Assumptions section** in every new write-up that says what is assumed: the setting (numbers, rings, fields),
   sign conventions, which claims are only checked numerically, and anything taken on trust. Many older write-ups
   don't have one yet; adding them is a 1.0 item in [docs/ROADMAP.md](docs/ROADMAP.md).
5. **Lean names follow [the naming rule](docs/NAMING-RULE.md)**: whole words for what you build, a sentence for a move or a
   listed fact, the statement spelled out for every other fact, and words for hypotheses. CI checks the names you add.
   **Follow existing names.** Use the standard name and symbol for a thing when one exists. For example, the circle
   operation is written ∘ₖ on the page, always with its subscript, because a bare ∘ is function composition. If a
   name you use means something else elsewhere, add a row to [NAMING-COLLISIONS.md](docs/NAMING-COLLISIONS.md).
6. **Lean proofs: no `sorry`, standard axioms only** (propext, Classical.choice, Quot.sound). each package's `build.sh`
   checks this for the core library (both packages) through `Check.lean`, and the CI workflow runs it on every push and pull request,
   along with the framework checks. The Mathlib build workflow checks the mathlib edition on GitHub.
   **No choice**: no declaration in the core library may reach `Classical.choice`, directly or through what it
   uses (`by_contra`, `Classical.em`, `grind`, `omega` and core lemmas about `Rat` all do). `#check_choice_free` in
   `Check.lean` fails the build otherwise, with no list of exceptions; use the repo's own provers
   (`constructive_ring`, `constructive_linarith`, `constructive_field`) and fractions (`Moves.Fraction`). The Mathlib
   edition and the topic files that import Mathlib sit outside the check. See
   [docs/CHOICE-FREE.md](docs/CHOICE-FREE.md).
7. **A labeled picture for each result.** Label the axes, the curves and the key points, so the result can be seen and
   not only read. Keep the script that makes the figure next to it.
8. **Both sides, for a shared piece.** A result that quantum theory and gravity are both meant to stand on needs one proved quantum
   result and one proved relativity result that rest on it, in [docs/shared-pieces.tsv](docs/shared-pieces.tsv). The build follows the
   proofs and fails if a side is missing or a named result doesn't use the piece, so that the two halves of the theory can't drift
   apart unnoticed. A new Lean file in the joint work also says what it is. [docs/BOTH-SIDES.md](docs/BOTH-SIDES.md) has the rule and
   how a piece gets on the list.
9. **A test for a new or changed definition or tool.** Proofs don't show that a definition says what we mean, or that a
   script works. [docs/TESTS.md](docs/TESTS.md) says where a test goes and when a change needs one.
10. **Honest status.** Numeric checks are evidence, not proof; only the Lean library proves anything. Say which one a
   claim rests on, and never state more than the evidence shows.

A pull request that is missing one of these can still be opened. Say what is missing and why.

## Tree codes and status marks

Every page has a code that says where it hangs on the repo's tree, and a mark that says its state
([docs/TREE.md](docs/TREE.md) has the whole scheme). `3.3.1-O` is main branch 3 (quantum), branch line 3.3 (the Born
rule), page 1, and it is open. The number never changes; the mark moves:

- **W** working: someone is on it now.
- **O** open: saved with a named gap; anyone may pick it up. The page says what's missing.
- **S** solid: settled, proved in Lean or checked by a framework check, with the geometric underpinning sure.
- **X** dead end, kept: the road stops here, and the page stays because it marks a bound of the operation.
- **Forced fit (F flag):** beside any mark, for a page where a parameter, piece or form was chosen to match a target
  instead of derived. Mark it F in docs/TREE.tsv's `fit` column, add `· **forced fit**` to the tree header, and add a
  `## Forced fit` section (Tuned / Against / Where it broke). Claims use the `forced-fit` column of docs/claims.csv.
  Trying a fit is welcome; labelling it is required. Before proposing any addition to the operation
  itself, read [docs/AXIOMS.md](docs/AXIOMS.md). Any change to the axioms or the core results also adds an entry on top of
  [docs/AXIOM-CHANGELOG.md](docs/AXIOM-CHANGELOG.md) in the same push.

These marks replace the old DRAFT label. Nothing on a W or O page is claimed as a discovery unless it is proved, and a
negative answer is a settled page too (X). Whether a page is S or X is the maintainer's call, so a pull request may
suggest a new mark but should say why.

A new page starts as W (or O if you stop with a gap named).


**Under review.** A drafted proposal (an axiom, a core result or a rule) can go to main with the status "under
review": it is readable and testable but not adopted, and anything that uses it says "rests on proposed axiom N, under
review" (or the like) in its heading and doc comments. The status is defined in docs/AXIOMS.md, section "Under review";
the reason is in docs/DECISIONS.md.
## How to add a topic

A topic is one question, with its answer and its evidence, in one folder.

1. **Pick the branch and the code.** Folders sit under `topics/<branch>/`, one of `0__trunk` (the operation), `1__dials`,
   `2__shapes`, `3__quantum`, `4__gravity`, `5__fields`, `6__big-problems`, `7__pure-math`, `8__applied` or
   `9__reviews`. Pick the branch line in [docs/TREE.md](docs/TREE.md) and take the next free number on it (or under the
   page your question grows from); numbers are never reused. Pages that aren't topics (glossaries, ledgers, plans) go
   in `docs/`. Look at the dial map and INDEX.md first: the question may belong in an existing page as a new section.
2. **Write the README.** Name the folder with the code in underscores, a double underscore, then lowercase words with
   hyphens: `3_3_2__my-question`. A Lean file in it is `Lean_3_3_2__MyName.lean`. A skeleton:

   ```
   # <the question, in plain words>

   **Tree [3.3.2-W](../../../docs/TREE.md)** · working · 3 Quantum › 3.3 Born rule and probability

   > **Names:** some words or symbols on this page (...) also mean something else in standard math, physics or
   > computing, or inside this project. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

   **<date>.** <One paragraph: the verdict first, then what it rests on.>

   Checked: <N> checks (`checks.py`, output in `checks_output.txt`)<, M Lean theorems (`lean/<File>.lean`)>.

   ![<what the picture shows>](<figure>.png)

   ## <sections of the argument>

   ## Assumptions

   ## Known vs new
   ```

   Leave out the Names note if no name on the page collides. Keep the write-up readable by someone who has only read
   the README's [plain-words opening](README.md#it-starts-with-y--mx--b).
3. **Add a check script,** `checks.py`, that tests every claim it can, and save its output next to it (see the next
   section).
4. **Add the pictures** and the script that draws them (`figures.py` by convention). The script saves every
   figure as a 256-colour palette PNG itself, when it makes it, so only small figures ever reach the repo.
   With matplotlib, import the one shared saver, [tools/figure_save.py](tools/figure_save.py), and call
   `save_small(fig, path, dpi=..., bbox_inches=...)` where you would call `fig.savefig`:

   ```python
   import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
   from figure_save import save_small
   ```

   The saver warns when words in a picture run over each other. Fix those before you commit, and look at the picture
   at the size of a phone.

   A script that does without matplotlib can draw with [tools/draw_small.py](tools/draw_small.py), which needs only Pillow and
   whose canvas the same saver takes. It takes a Pillow image too: `save_small(image, path)`.

   Don't copy the saver into a script; the check below fails on a copy. An older script that still calls
   `savefig` straight to a PNG moves onto the saver when it is next changed.

   `tools/shrink_figures.py --check` in CI only catches a figure that slipped through (and a copied saver); it
   isn't the way to make one small. A figure whose colours visibly band at 256 colours (a smooth rainbow shading) goes on
   `tools/figures_full_colour.txt` instead, by running `python3 tools/shrink_figures.py`.
5. **Register it.** Add its row to [docs/TREE.tsv](docs/TREE.tsv) and to its branch line's table in INDEX.md with a
   one-line verdict, then run `python3 tools/tree.py`.
6. **Record the novelty.** Known vs new in the README or a row in docs/KNOWN-VS-NEW.md. If anything is marked new,
   try it against the main goals and add a line to `topics/9__reviews/9_3_4__new-facts-levers/`.
7. **Keep large generated data out of git** (see [docs/DATA.md](docs/DATA.md)): commit the script that makes it, and a
   small summary file if the checks need one.

**A README for every named effort**, so that any piece can later be split off into a section of its own. Every page, and every named
piece of work inside one (a subfolder with its own checks, data or Lean, such as a referee's recheck or a follow-up
study), has a README.md in its own folder. It opens with a short **What this is**: the purpose in two or three lines,
the status, and links to the parent page and to the main page or file. Plain data folders (caches, raw downloads,
build output) don't need one. Don't move files to make room; the README goes where the work already is.

## Checks, saved output and SHA256SUMS

**How checks work.** A check script should print one line per claim it tests, starting with PASS or FAIL, and end with
a count such as `29/29 pass`. Its output is saved next to it as `<script>_output.txt` (so `checks.py` saves
`checks_output.txt`). [`tools/run_checks.py`](tools/run_checks.py) runs a script in its own folder and fails if it
exits with an error, prints a FAIL line, or passes fewer claims than its saved output says.

**Save the output** after writing or changing a check, then confirm it through the runner. Running a new script you
wrote directly, as below, is fine, because it names no old working folder. For any existing check, use the runner
instead, as [docs/SETUP.md](docs/SETUP.md) says: some older scripts name the author's working folder, and only the
runner points them at the repo.

```
cd topics/<branch>/<page> && python3 checks.py > checks_output.txt && cd -
python3 tools/run_checks.py topics/<branch>/<page>/checks.py
```

**Which run it joins.** Every script is in exactly one of three runs. A script named `checks*.py` is a research check
automatically; a check with another name needs a line in [`tools/extra_checks.txt`](tools/extra_checks.txt). A script
that takes over about a minute goes in [`tools/checks_slow.txt`](tools/checks_slow.txt) with its time. The framework
checks, which CI runs on every push, are listed in [`tools/checks_framework.txt`](tools/checks_framework.txt): they
test the framework itself, and adding to that list is the maintainer's call. A check that needs a Python package not
in [`tools/requirements-checks.txt`](tools/requirements-checks.txt) should say so in the pull request.

**Never make a check pass by weakening it.** If a claim turns out false, the write-up changes, not the test. A script
that records a miss on purpose goes in `tools/checks_retired.txt`, so CI never shows red on purpose. The whole script stops
running then, its passing checks too. When one check records a miss and the others still matter, list that check in
`tools/checks_known_misses.txt` instead, and the script keeps running: the miss is reported as MISS, and the run fails if any
other check fails or if the miss ever starts passing. Such a script ends without an error and gives its total as a pass count
("9/10 passed"), not as a count of failures. Either way the page says what missed.

**SHA256SUMS.** Many newer folders carry a `SHA256SUMS` file: the SHA-256 hash of each file in the folder, one per
line, so a reader can confirm the files are the ones the write-up describes. To verify a folder, run
`sha256sum -c SHA256SUMS` inside it (on macOS, `shasum -a 256 -c SHA256SUMS`). **If you change any file a SHA256SUMS
lists, regenerate the hash for that file** and commit both. Keep the same file order and paths relative to the folder:

```
cd topics/<branch>/<page>
sha256sum README.md checks.py checks_output.txt > SHA256SUMS   # list every file it listed before, plus any new ones
sha256sum -c SHA256SUMS
```

Adding a SHA256SUMS to a new topic is optional. If you add one, list the write-up, the scripts, their saved output and
the figures.

## Lean proofs

- Before suggesting or starting a proof of a known theorem, check the [proof index](docs/PROOF-INDEX.md): it lists every known theorem the repo already proves, where, whether it is written in
  moves yet, and the results proved more than once. When a proof lands, add or update its row in
  `docs/proof-index.tsv` in the same push and run `python3 tools/proof_index.py` (CI runs it with `--check`, which
  also checks that every file and Lean name in the table exists). When a fact leaves a row, read the row's
  statement again: it may claim more than the facts still named prove. `python3 tools/precheck.py` names such rows, as a warning. Don't delete a duplicate without the maintainer's approval,
  other than a repeated Lean fact that the review confirms ([REVIEW.md](docs/REVIEW.md#a-repeat-that-is-taken-out)).
- Each row of the proof index is a proof of one claim. A new row takes the next free id (P...), the claim it proves (an existing K row of
  `docs/supporting-claims.tsv`, or a new one with the next free K id), its route (`proof novelty`: known, reframing,
  unsure; new only after a literature search) and its scope (general, special case, value). A new move needs a row
  in `docs/move-labels.tsv` and a new field a row in `docs/fields.tsv`. Put new rows of `docs/proof-index.tsv` and
  `docs/supporting-claims.tsv` beside their page's other rows, not at the end, so that two changes don't add at the same place;
  no script needs the ids in order. Run `python3 tools/data_model.py --check`
  (CI does); every word is defined in `docs/terms.tsv` and the model is described in
  [docs/data-model](docs/data-model/README.md).
- The library is two packages, both core Lean 4 only (no Mathlib), at the version pinned in `lean-library/lean-toolchain`:
  the mathematics in [`lean-library/`](lean-library/README.md) and the physics, Causal Composition, in
  [`lean-causal-composition/`](lean-causal-composition/README.md). Physics may import mathematics, never the reverse
  ([docs/MATH-AND-PHYSICS.md](docs/MATH-AND-PHYSICS.md)).
- Put a new file under `lean-library/FusedAlgebra/Topics/`, or under `lean-causal-composition/CausalComposition/Topics/` when it
  says something about nature or uses a physics axiom or reading. Start it with `import FusedAlgebra.Lean_0_1__Base` and
  `open CircleOp`, and add an `import` line for it to the package's root file (`FusedAlgebra.lean` or
  `CausalComposition.lean`), the one list of its files (the build works out the order from the imports, and fails if a file
  there is not imported). A new tree branch or an exception gets a line in `docs/sides.tsv`; `python3 tools/sides.py --move`
  puts a misplaced file right.
- After `bash lean-causal-composition/build.sh` passes (it builds both), regenerate the theorem lists and the ledger and commit what they write:

  ```
  python3 tools/theorem_lists.py
  python3 tools/assumptions.py
  ```

- Work that needs Mathlib goes in [`lean-library-mathlib/`](lean-library-mathlib/PORTING-GUIDE.md) or the
  [Mathlib map](topics/9__reviews/9_1_4__mathlib-map/README.md); CI builds both.
- A topic folder may keep its own copy of the Lean file it was first written in; `tools/topic_lean.py` checks that
  those still build.

## Proposing a result

Open an issue with the [propose a result](.github/ISSUE_TEMPLATE/propose-result.yml) form before writing a whole
topic, so the idea can be placed on the dial map and checked against the literature first. Say what the result is,
what it builds on, what you think is new, and what evidence you have (a proof, a check, a picture). Small additions to
an existing topic can go straight to a pull request.

A result that holds up gets its own folder and tree code. If it could help working mathematicians (a formal check,
a sharp open question, a measurable number, a negative result that saves effort), it may also join the "What's here
that could help mathematicians" catalogue in [docs/FOR-MATHEMATICIANS.md](docs/FOR-MATHEMATICIANS.md#whats-here-that-could-help-mathematicians), with its status and an honest novelty label.
A lead goes on the README's "Leads worth a first look" only if it clears the five boxes in
[docs/LEADS.md](docs/LEADS.md); every lead, open or closed, is kept in that file.

## Reporting a mistake

Anyone can report a problem; you don't need to be a contributor. [Open an issue](https://github.com/BrennanRPope/root-composition/issues/new/choose)
and pick the form that fits:

- **[Report a mistake](.github/ISSUE_TEMPLATE/error-report.yml):** a claim, proof, check, citation or novelty label that
  looks wrong, or a script that doesn't do what it says.
- **[Challenge a claim](.github/ISSUE_TEMPLATE/challenge-claim.yml):** one of the core claims in
  [docs/CLAIMS.md](docs/CLAIMS.md) (C01, C02, …) looks false, overstated, mislabeled or already known.
- **[Setup problem](.github/ISSUE_TEMPLATE/setup-problem.yml):** a check or the Lean build fails on your machine.
- **Questions and ideas** go in [Discussions](https://github.com/BrennanRPope/root-composition/discussions): anything from "what does this page mean" to a new
  idea. When an idea is ready to be written up, the [propose a result](.github/ISSUE_TEMPLATE/propose-result.yml) form
  turns it into tracked work.

For a mistake, use the [error report](.github/ISSUE_TEMPLATE/error-report.yml) form. Point to the file and the line or section, say
what you think is wrong, and, if you can, how to see it: a counterexample, a source, or a check that fails. Reports
that a "new" result is already known are especially welcome, with the citation.

A check that fails on your machine but passes in CI is usually a setup problem: use the
[setup problem](.github/ISSUE_TEMPLATE/setup-problem.yml) form.

## Commits and pull requests

Every change reaches main through a pull request that passes CI and a review. It then goes in by itself, unless it holds
something the maintainer decides. [docs/REVIEW.md](docs/REVIEW.md) has the path, what waits and what the reviewer checks.

- **Branch from main** and open the pull request against main. The [pull request template](.github/pull_request_template.md)
  asks for the items in [What every change needs](#what-every-change-needs) as a checklist.
- **CI has to pass** ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)): the Lean library builds with no `sorry`
  and standard axioms only, ASSUMPTIONS.md and theorems.tsv are current, every topic Lean file still builds, and the
  framework checks pass. If your change touches research or slow checks, run those too
  (`python3 tools/run_checks.py <paths>`) and say so in the pull request.
- **Commit messages** follow the repo's style: the topic or area, a colon, what changed in plain words, and the page's tree
  code and mark when it helps. For example: `boolean-lattice (0.1.2-O): the Lucas corner weights at n = 5`.
- **Keep a pull request to one topic or one kind of change** where you can. A long pull request is fine when it is
  one piece of work.
- **Don't change VERSION or add a release section to CHANGELOG.md.** Releases are the maintainer's call
  ([Releases](#releases)).
- **Don't change math claims you didn't check.** Correcting a result is welcome, with the evidence in the pull request.
- **AI assistants** are welcome as tools; much of this project was built with them. [CLAUDE.md](CLAUDE.md) is the
  short guide for coding agents. You are responsible for what you submit: run the checks, read the diff, and say in
  the pull request which parts an assistant wrote.

## Releases

Releases are made automatically, and cutting one is the maintainer's call. To cut one, add a `## vX.Y.Z` section to
[CHANGELOG.md](CHANGELOG.md), set the same number in [VERSION](VERSION) and in `version:` in
[CITATION.cff](CITATION.cff), and merge that pull request. The release workflow then tags it and publishes the GitHub release,
and Zenodo archives that snapshot under a new permanent DOI. Merges that leave VERSION unchanged make no release. An axiom change alone doesn't call for one: it goes to main
when ready, and a release waits for a result worth announcing, decided by the maintainer. The
[version history](CHANGELOG.md#version-history) at the top of CHANGELOG.md lists every release with its DOI; once
Zenodo mints a new one, add it there.

## Licensing of contributions

By contributing, you agree that your contribution is licensed the same way as the rest of the project:

- **Code** (Lean files, Python checks and scripts, page-building code) under the [Apache License 2.0](LICENSE), as
  its section 5 describes.
- **Everything else** (write-ups, notes, pages, figures, generated data) under
  [CC BY 4.0](LICENSE-docs).

There is no separate contributor agreement. Data copied in from outside keeps its own source's terms; say where it
came from (see [docs/DATA.md](docs/DATA.md)).

## Getting help

Ask in [Discussions](https://github.com/BrennanRPope/root-composition/discussions) (the [question](.github/ISSUE_TEMPLATE/question.yml) form still works). For how to fork or reuse the work, see
[docs/FORKING.md](docs/FORKING.md); for how to cite it, [CITATION.cff](CITATION.cff).
