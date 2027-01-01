# Project decisions

**What this is.** The project's standing decisions for contributors: each rule, when it was adopted and why. The rules
themselves are applied in [CONTRIBUTING.md](../CONTRIBUTING.md), and the tools that enforce some of them are named
beside each one. This page is the place to look up the reason behind a rule; it is kept by hand, newest decisions
within each group last. Changes to the axioms and core results have their own log,
[AXIOM-CHANGELOG.md](AXIOM-CHANGELOG.md), and releases are described in [CHANGELOG.md](../CHANGELOG.md).

## Scope and claims

- **An idea, not a catalog** (Nov 30, 2026). The work stays one theory. Each addition must explain something it was
  not built for; a fact added only for its own sake stays out of the core. Reason: a theory is a compression, and a
  catalog of facts does not compress.
- **Geometric before it counts** (Nov 30, 2026). An outcome counts as a result only with a geometric underpinning the
  project is sure of, so every operation carries its picture beside its equation.
- **Core claims are listed and reviewable** (Nov 30, 2026). [claims.csv](claims.csv) lists the claims the theory
  stands on, with evidence, novelty and importance labels ([IMPORTANCE.md](IMPORTANCE.md), Dec 1, 2026). Reason: a
  reader should be able to review the theory claim by claim.
- **Saying no more than is shown** (Dec 16, 2026). Six house rules against overclaiming, in
  [CONTRIBUTING.md](../CONTRIBUTING.md#saying-no-more-than-is-shown), adopted after a review found sentences that said
  more than their evidence.
- **Test against observations, not another theory's readings** (Dec 2, 2026). Compare predictions with observations
  refitted with the project's own model; where that can't be done, mark the comparison unproven. Reason: a number
  already inferred with another theory assumes the answer.
- **Label forced fits** (Dec 1, 2026). A parameter, piece or form chosen to match a target is flagged as a forced fit,
  with what was tuned, against what, and where it broke. Reason: trying fits is how one learns where a model fails,
  and that is only useful when the fit is visible.
- **Fit labels** (Dec 3, 2026). Derived, partly derived, adapted, unproven, the same labels as the companion
  Reality Check repo ([REALITY-CHECK.md](REALITY-CHECK.md)). "Unproven" replaced the older "borrowed".
- **Known versus new** (Nov 25, 2026). Build on published work first, follow the literature's names and notation, and
  label anything beyond it as new ([KNOWN-VS-NEW.md](KNOWN-VS-NEW.md)).

## Axioms and words

- **"Axioms" and "core results", not "the law"** (Dec 1, 2026). The theory's starting assumptions are axioms, listed
  only in [AXIOMS.md](AXIOMS.md); the main path from them to what is observed is the core results (Dec 4, 2026). Reason:
  "law" was ambiguous. Lean identifiers and older file names keep the old word; folders were renamed (Dec 5, 2026).
- **The mathematics and the physics are kept apart** (Dec 25, 2026). Root Composition is the mathematics; the physics built on
  it is called Causal Composition. AXIOMS.md has a part for each, the Lean proofs are two packages in one repo, and physics may
  use mathematics, never the reverse; CI checks it ([MATH-AND-PHYSICS.md](MATH-AND-PHYSICS.md)). Reason: the mathematics should
  stand on its own, whatever becomes of the physics, and a reader should see at once what rests on an assumption about nature.
  One repo, because the physics changes with the mathematics it uses.
- **One list of axioms** (Dec 2, 2026). Only AXIOMS.md says how many axioms there are or lists them. Reason: one place
  to change, nothing else goes stale.
- **Drafted proposals go to main "under review"** (Dec 21, 2026). A drafted proposal, an axiom, a core result or a
  rule, goes to main with the status "under review", defined once in [AXIOMS.md](AXIOMS.md#under-review-proposed-axioms-not-adopted):
  readable and testable in the open, not adopted, not counted, holding up nothing adopted, and passing its status on
  to every result that uses it. It is adopted or withdrawn only by the maintainer. Reason: proposals kept on branches
  are hard to find and build on, and a status that says plainly "not adopted" keeps them from being mistaken for
  axioms. The first use was the proposed axiom 8, withdrawn on Dec 28, 2026. A withdrawn proposal is
  kept as it was in AXIOMS.md, section "Withdrawn proposals".
- **An axiom change log** (Dec 2, 2026). Every change to the axioms or core results gets an entry in
  [AXIOM-CHANGELOG.md](AXIOM-CHANGELOG.md): what changed, why, what it fixed, what it put at risk.
- **Nothing added to the axioms or core results without the maintainer's approval** (Dec 1, 2026). A proved theorem
  does not change them by itself.
- **Single-purpose, composable axioms** (Dec 14, 2026). Axioms assume as little as possible, rest on the finite work
  rather than on continuous numbers, and each does one job. An axiom that needs much careful qualifying should be
  split; a chain of parts used together may keep one name when its links are easy to see. The same holds for the
  physics axioms and named assumptions (Dec 17, 2026): several assumptions holding up one axiom is a sign it should be
  split or derived.
- **Number systems are chosen by the problem's moves** (Dec 4, 2026). Before calculating, square each move and read
  the sign; see [0.4.4.1](../topics/0__trunk/0_4_4__operation-at-levels/0_4_4_1__number-jobs/README.md).
- **Notation: y = mx + b** (Nov 30, 2026). Affine maps are written with school algebra's letters
  ([0.7](../topics/0__trunk/0_7__slope-intercept/README.md)).
- **No person names for things** (Dec 18, 2026). New moves, fields, pages and results get descriptive names, not
  eponyms; where a standard name is an eponym, the doc comment says "also called ...". Existing names are changed as
  pages are touched. Credit to the people behind a result stays in the text and citations. On Dec 19, 2026 the names
  on the number pages reworked that week were changed this way: `centralBinomialRatio` (Wallis ratio),
  `doubleArctanBracket` (twice Gregory's sum), `logFactorialConstant` (Stirling's constant),
  `LaplaceExpansionSetting` (Watson's lemma), `turned_slope_second_order` (Taylor remainder), `prime_power_congruence`
  (Fermat's little theorem), `doubleCopyTurnCoef` and `turn_coef_*` (Kerr–Schild coefficient), `nodal_scaling_derivative`
  (Euler operator), and page 9.2.5.4.11's file and namespace `ArctanAngle` (was Gregory angle).
- **One name for the turn at every dial** (Dec 20, 2026). Multiplying by a size-one value of the dial's plane is a
  **turn** at any dial; its kind is an **elliptic, parabolic or hyperbolic turn** by the sign of Δ = k² − 4d, the kind
  word never standing alone. Rotation, shear, squeeze and boost are glosses only, and "boost" is used only when a chain
  composes changes of frame. A step is a turn and a stretch (the size part, not a fourth kind), and a turn's amount is
  its reading on the log ruler. Lean names keep their words; doc comments carry the kind. Reason: it is one operation at
  different dial settings, so it gets one name with the dial as a qualifier; three nouns suggested three operations, and
  "boost" read as a Lorentz boost where the chain composes no frames (4.4.31). See NAMING-COLLISIONS.md.

- **Core result 2.11 rests on a hidden order, and steps on arrows are a core result of their own, 2.16** (Dec 29, 2026). Three named readings are adopted in [AXIOMS.md](AXIOMS.md#1-the-physics-axioms):
  *a hidden order*, in three parts; *a far step that adds*, put in by hand; and *any two pages can share a table*, proved for pages of two whole numbers each and put in by hand for longer ones. The last is named and not held back
  because ordinary quantum theory works that way and there is a way it might be proved. Reason for the change as a whole: it is the likeliest picture of what the theory is after, one root under both the quantum and the relativity side. It is
  adopted as that, not as something derived. Two results and not one with two halves, because the arrows need the last two readings and the pull doesn't, and because a reason for that adding may come from the pull.
- ***A far step that adds* asks for any true mix, not the sum and the difference** (Dec 31, 2026). In [AXIOMS.md](AXIOMS.md#1-the-physics-axioms) the reading says: some of each of two pages, neither amount nought, not exactly one whole together. Core result 2.16
  follows, with the same conclusion. Reason: a reading put in by hand should ask for no more than its proof needs, and half a clock's tick has such a mix in it.
- **A point is a unit of the grid and not a particle, and a particle passes from point to neighbour** (Dec 29, 2026). Adopted in [AXIOMS.md](AXIOMS.md#1-the-physics-axioms) as two readings beside axiom 2a.
  Reason: the axioms start from points, and the words need one meaning each. That the points stay was withdrawn the same day, and that free points come and go is under review.
- **An event is shared by two or more points, each a neighbour of the others, and is the same event for each of them** (Dec 29, 2026). Adopted in [AXIOMS.md](AXIOMS.md#1-the-physics-axioms) as the named reading *what an event is*.
  Reason: the log is read as made of events, and the word needs one meaning. It is a reading and not an axiom, since nothing rests on it and the axioms speak of updates. How a particle takes part is left open.
- **An entangled pair is written in a hidden order** (Dec 25, 2026; a weaker thing than the named reading above: here the log does write one end first, and no answer shows which). Of the four ways out on page
  [3.3.3.4](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/README.md), the work builds on the first: the log
  writes one end first, and no answer shows which. A working choice, not an axiom, and open to change. Reason: it keeps one
  value per reading and an append-only log and holds determinism as a principle; all chance moves to the start.
  It needs a writer that can use a far entry, starts spread evenly that can't be read, and one direction for each strand, free of loops
  ([3.3.3.4.2](../topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_2__pairs-in-a-square/README.md)).

## Proofs and Root Composition Language

- **Prove in Lean as soon as a statement is exact; write the rule-it-out test first** (Dec 1, 2026).
- **Core Lean 4 only** in the core library, unless a file says otherwise.
- **Root Composition Language** (Dec 11, 2026). Proofs are written as chains of named moves. Move and field names are
  precise and unique, use formal mathematical terms rather than person names or picture words, and are checked against
  standard names in mathematics, physics, computer science and engineering (Dec 14, 2026). Each move does one thing;
  general moves with parameters are preferred to near-duplicates. Each public move and field has a plain-words and a
  formal doc comment (Dec 13, 2026). Before adding a move, check whether it could be a field (Dec 13, 2026). A move
  that only renames a Mathlib lemma is kept only when its name fits the language and reads better.
- **One naming rule for the Lean code** (Dec 25, 2026). What is built gets whole words; a move or a fact in the proof
  index gets a sentence of whole words; every other fact spells its statement; hypotheses get words, values keep letters
  with fixed roles; `circ` and `circK` are the only short names. It holds in all three packages, and old names are changed
  in small batches. Reason: consistency first, then code that can be maintained because its names explain themselves. The
  rule and its check are on [NAMING-RULE.md](NAMING-RULE.md). When the check gets stricter, a name main already has, and
  that already breaks the stricter rule there, may go on a list of old names; a name the change brings in may not (also
  Dec 25, 2026). Reason: the check has to be able to improve without every older name being changed the same day.
- **Expression language and proof language** (Dec 21, 2026). Root Composition Language is the name of the whole. What
  hands back an object is its expression language, what hands back a proved fact is its proof language, and Lean is the
  host language. Defined once, on [page 9.2.5](../topics/9__reviews/9_2_5__proof-moves/README.md#the-three-names); other
  pages link there. The abbreviation RCL is for the whole only. Reason: one name was covering both, so a sentence
  about proofs could silently mean the numbers and curves too.
- **The proof language rests on the expression language** (Dec 23, 2026). A core move is a fact about an expression
  that can be built, such as a composition, a chain, a limit or a cover by pieces. Every other entry of the move list is
  a recipe (a core move with its settings filled in), a named theorem or a general tool, and
  [move-labels.tsv](move-labels.tsv) says which. The core is on
  [page 9.2.5.9](../topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/README.md). Reason: one list holding all four kinds
  read as a collection of parts, and a reader could not see which few moves the rest are built from.
- **A chain is not its aggregate** (Dec 24, 2026). A chain is links composed in order, each link still there. Its
  aggregate is the one result of composing them, and a sum is the aggregate on dial 0. In Lean the chain is a structure
  with fields `operation`, `identity` and `links`, and `aggregate` is read off it. Reason: one word had covered both, and
  many different chains have the same aggregate, so a statement about one is not a statement about the other. Names of
  moves and facts follow the same rule: they say aggregate where the statement is about the aggregate.
- **Record, log, structure, snapshot and layer aggregates** (Dec 24, 2026). A record is anything written down once and never
  changed. The log is the steps in order, each entry a record of one fundamental shape, with nothing erased and an undo
  kept as one more entry. The structure is what replaying the log builds, each line, plane and volume a piece of its own.
  A snapshot is the entire structure at one step, worked out from the log; it becomes a record only if it is written down,
  which adds no information. The layer aggregates are the totals, one for each order of directions, and were called the
  layer record before. Defined on
  [page 9.2.5.9.1.5](../topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_5__full-structure/README.md#the-words-record-log-structure-snapshot-layer-aggregates).
  Reason: a record keeps what it was given, while the totals forget some swaps and undone steps. Record and snapshot
  also mean here what they mean in computing.
- **Candidate moves** (Dec 11, 2026). One-off proof tricks are recorded as candidates with a use count and promoted
  only once a real proof uses them. Reason: promotions are hard to reverse, so the move set is kept clean.
- **Proof index** (Dec 11, 2026). [PROOF-INDEX.md](PROOF-INDEX.md) lists every known theorem the repo proves, so none is
  proved twice. Duplicates are marked, and none is deleted without the maintainer's approval.
- **One proof per fact** (Dec 14, 2026). Where a proof already exists, a proof in the proof language replaces it rather
  than sitting beside it.
- **Global proofs preferred** (Dec 10, 2026). One argument for a whole range; split into regions only where a nameable
  change in shape occurs, never at arbitrary number ranges.
- **Geometric proofs preferred** (Dec 13, 2026). Every step shows both the equation and what it does to the shape.
- **Derive, don't cite** (Dec 16, 2026). In the Lee–Yang work and wherever possible, a known fact is derived from the
  repo's finite work rather than cited; otherwise it is marked plainly as an assumption.
- **No real numbers in Root Composition Language** (Dec 14, 2026). No move or field may reach Real, Complex, Float or
  Mathlib; `#check_real_free` checks every build ([REAL-FREE.md](REAL-FREE.md)).
- **No choice** (Dec 17, 2026). Everything in Root Composition is to be constructive; no new declaration may reach
  `Classical.choice`, and the to-do list only shrinks ([CHOICE-FREE.md](CHOICE-FREE.md)). The project's own reals are
  called constructive reals (Dec 18, 2026). Since Dec 22, 2026 the rule is plain: the to-do list is empty, so no
  declaration in the core library may reach choice and there is no list of exceptions. Reason: the last uses were
  rewritten, and two unused declarations about core Lean's `Rat` were removed by the maintainer's decision; a list
  that can only be empty adds nothing.
- **Cached values** (Dec 12, 2026). A concrete value another proof needs is stated once as a `cached_` theorem
  ([CACHED-VALUES.md](CACHED-VALUES.md)).
- **Linters** (Dec 17, 2026). Four extra checks run as warnings only ([LINTERS.md](LINTERS.md)); none becomes a build
  failure without the maintainer's approval.

## Repository and process

- **The repo is a tree** (Nov 30, 2026). Every page has a permanent code and a status mark ([TREE.md](TREE.md)).
- **A README for every named effort** (Dec 10, 2026), so any piece can later be split off on its own.
- **Data model** (Dec 15, 2026). The unit of the claims table is a claim; proofs, theorems, moves, fields, axioms,
  pages and terms are joined to it ([data-model](data-model/README.md)).
- **256-colour figures** (Dec 15 to 16, 2026). Every script saves its figures as 256-colour palette PNGs when it makes
  them, through the one shared saver. Reason: keep the repository small; every release is archived whole.
- **No running counts that go stale** (Dec 14, 2026). Link to a list instead of writing how many items it holds.
  Generated lists carry no running totals either (Dec 27, 2026): the script prints them. Reason: a total changes with nearly
  every new row, so any two open changes would clash on that line.
- **Refactor as soon as an inconsistency is noticed** (Dec 17, 2026). Take every chance to centralize or make things
  consistent, in code, proofs and prose, and say so in the change.
- **Prefer the option that is better in the long run** (Dec 17, 2026), over the quicker one.
- **Unit tests for definitions and tools** (Dec 25, 2026). A new or changed definition that others build on, and a new or
  changed rule in a tool, comes with a test ([TESTS.md](TESTS.md)). Reason: Lean checks that a proof fits its statement, not
  that a definition says what we mean, and nothing checked the tools that every merge leans on. Tests work out values and
  prove nothing, so one fact still has one proof. They use Lean's own `#guard` and Python's own `unittest`, with no new package.
- **No new repeated facts** (Dec 25, 2026). The build fails on a theorem that says what an earlier one already says; older
  repeats are on a list that only shrinks ([LINTERS.md](LINTERS.md)). Reason: repeats were being found and cleared by hand,
  and nothing stopped new ones from coming in.
- **Checks: only framework checks run on every push** (Nov 29, 2026); research and slow checks run by hand
  ([CI-COVERAGE.md](CI-COVERAGE.md)). Run `python3 tools/precheck.py` before opening or updating a pull request (Dec 16, 2026;
  reworded Dec 25). Reason: it finds a forgotten generated file in seconds, and CI takes much longer to say the same.
- **A recorded miss doesn't stop the checks beside it** (Dec 25, 2026). When one check records a miss and the others still
  matter, the check is listed in [tools/checks_known_misses.txt](../tools/checks_known_misses.txt) and the script keeps running;
  a script goes on the retired list only when it is a closed result as a whole. Reason: no run should show red on purpose, and
  one known miss shouldn't cost the checks around it.
- **A shared piece serves both sides** (Dec 26, 2026). A piece that quantum theory and gravity are meant to share needs a proved
  result on each side that rests on it, and the build checks it ([BOTH-SIDES.md](BOTH-SIDES.md)). A score against Reality Check's
  targets sits beside it and never holds up a change. Reason: the goal is one theory, and a piece can come to serve only one side
  without anybody noticing.
- **Every change goes through a reviewed pull request** (Dec 25, 2026). CI and a review by Claude Fable both pass before a
  merge ([REVIEW.md](REVIEW.md)). Reason: work arrives from many places at once, and a second reader who hasn't seen the
  author's reasoning catches sentences that say more than their proof.
- **An approved change goes into main by itself** (Dec 26, 2026), one at a time, each once main's own checks are green. Changes
  to the axioms or core results, to the version or to the path to main, and changes that take a result away, still wait for the
  maintainer ([what waits](REVIEW.md#what-waits-for-the-maintainer)). Reason: the review and the checks settle whether an
  ordinary change is right, and waiting for a second yes only held it up; the changes that wait are choices, not checks.
- **A confirmed repeat may go without waiting** (Dec 26, 2026). A fact that says what another one says is taken out with no
  second yes, when the change names the fact that stays and the review confirms, one by one, that it says the same or more,
  assumptions included ([how](REVIEW.md#a-repeat-that-is-taken-out)). Its proof-index row goes with it. Anything else that is
  taken away still waits. Reason: one proof per fact is already the rule, and whether two statements say the same is something a
  review can settle.
- **Releases** (Dec 15, 2026). Axiom changes go to main when ready, with no version change. A new version is released
  only for a result worth announcing, and only by the maintainer; each version should stand on its own as finished
  work, with open leads marked as future work.
- **Pages are written for contributors** (Dec 18, 2026). Pages state the project's goals, decisions, results and open
  questions as the project would state them to an outside contributor: no quotes of individuals, call notes or
  personal remarks. Decisions and their reasons are recorded here.
