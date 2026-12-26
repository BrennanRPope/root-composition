# Pull requests and review

**What this is.** How a change reaches main, and what its reviewer checks. Every change takes this path, whoever or
whatever wrote it. [CONTRIBUTING.md](../CONTRIBUTING.md) says what a change needs; this page says how it is read.

```
branch ──▶ pull request ──┬─▶ CI (proofs, lists, checks) ──┬──────────────────────────▶ main
                          └─▶ Fable review ────────────────┤                            ▲
              ▲                      │                     └─▶ the maintainer decides ──┘
              └──── changes asked ◀──┘                         (axioms, version, lost results, this path)
```

## The path

1. **Open a pull request** from a branch, one kind of change at a time, with the
   [template](../.github/pull_request_template.md) filled in. Run `python3 tools/precheck.py` first.
2. **CI and the review run side by side.** CI answers what a machine can settle. The review answers the rest: whether
   the change says what it proves.
3. **Changes asked?** Fix them on the same branch, or answer in the pull request why not. A new commit clears the review
   mark, so the new version is read again before it can merge.
4. **It goes into main by itself** once CI and the review both pass, unless something in it
   [waits for the maintainer](#what-waits-for-the-maintainer). One goes in at a time, and the next waits until main's own
   checks have passed with it in. To hold one back, turn it into a draft.

## What waits for the maintainer

A pull request stays open for the maintainer to merge, however good its review, when it

- **changes what [AXIOMS.md](AXIOMS.md) says:** an axiom or a core result added, retired or reworded, or what one rests on;
- **changes `VERSION`;**
- **takes a result away:** a Lean fact, a claim, a proof-index row or a page. A fact renamed with a row in
  [renames.tsv](naming/renames.tsv), one new fact for one old, isn't lost, and neither is
  [a repeat that the review confirms](#a-repeat-that-is-taken-out);
- **touches this path:** anything under `.github/`, this page, [GOVERNANCE.md](GOVERNANCE.md), or the two scripts below with
  what they import and their tests, or a new file in `tools/` that Python would load in place of one of its own modules;
- **has a decision in it that the review leaves to the maintainer,** in its own text: `Maintainer's call:` and what it is.

`python3 tools/maintainer_call.py` says which of the first four hold for a branch. [`auto_merge.py`](../tools/auto_merge.py)
asks the same script, and [`auto-merge.yml`](../.github/workflows/auto-merge.yml) runs it each time CI or a review ends, main's
own CI after a merge included, and once an hour. Each run, under Actions, says what went in and what the ones before it wait
for. It always runs main's own copy, never one from a pull request, and the rule on main holds for it as for everyone. The
maintainer can switch it off there. While one of main's own checks is failing, nothing goes in: rerun it, or fix it in a pull
request that the maintainer merges.

### A repeat that is taken out

A fact that is taken out because another one says the same or more doesn't hold a change back when both of these are there:

1. **The change names the fact that stays,** in a new row of [repeats.tsv](naming/repeats.tsv): both full names with their
   files, the date and what the fact says. The one that stays was there before the change and is still there after it. Main
   still has its file as it was when the branch began: if not, take main in, and the review looks again. It is a fact that
   other files can cite, in the mathematics library, or in the physics library when the dropped one wasn't mathematics. For
   one dropped from the Mathlib edition it is in that edition.
2. **The review confirms it:** the latest review of the last commit approves, wasn't dismissed, and has one line for each
   repeat, straight under its `Read by` line and before anything else, in exactly these words:

   ```
   Repeat: `Name.of.dropped` in `path/of/dropped.lean` is covered by `Name.of.kept` in `path/of/kept.lean`, assumptions included.
   ```

   It means that the reviewer has put the two statements side by side, and the one that stays says at least as much: the same
   conclusion or a stronger one, on the same numbers or wider ones, with no assumption that the dropped one didn't have.
   `python3 tools/maintainer_call.py` prints the lines still to be written, and with `--review review.json` it says what waits
   once that review is posted.

The repeat's row in the [proof index](PROOF-INDEX.md) may go with it when that row names nothing else and the index has the
fact that stays under the same claim. Everything else that is taken away waits as before: a fact with no such row or no such
line, a claim, a page, and anything on the axioms' page.

## The reviewer

The reviewer is Claude Fable, started fresh for each review. It gets the diff, a checkout of the branch and this page,
and nothing of what the author thinks of the change. It changes no files.

A review ends in one of two verdicts:

- **Approve.** Nothing must change. The commit that was read gets the mark `Fable review`.
- **Changes asked.** At least one finding must be fixed first. The mark shows as failed.

If Fable isn't available, the pull request waits. No other model stands in for it, and no mark means no merge.

A rule on the main branch enforces this. It lives in the repository's settings on GitHub, not in a file here: changes
reach main only through a pull request, and only when CI and `Fable review` have both passed on its latest commit.

## Running a review

Any Claude Code session with access to the repository can run one:

1. Start a subagent with the model set to `fable`. Give it the head commit, the base commit and this page, and leave out
   the pull request's own summary and any opinion of the change.
2. It returns one JSON object: `commit_id` (the head it read), `event` set to `COMMENT`, `body`, and `comments`, one per
   finding, each with `path`, `line`, `side` set to `RIGHT`, and `body`. The first line of `body` is exactly
   `Fable review: approve` or `Fable review: changes asked`. The second is exactly `Read by` and the model identifier
   the reviewer's own session states, in lower case with nothing after it, such as `Read by claude-fable-5-2`. The mark
   is refused unless it names a Fable model. The words `Maintainer's call:` in `body`, with a reason after them, keep this
   commit open for the maintainer, whatever a later review of it says, so write them only for that. A line that confirms a repeat goes straight under
   those two ([what it says](#a-repeat-that-is-taken-out)); leave it out if the fact that stays says less in any way. GitHub refuses a comment on a line outside the diff, so a finding there
   goes in `body` with its `path:line`.
3. Post it as it came: `gh api -X POST repos/OWNER/REPO/pulls/N/reviews --input review.json`.

[`fable-review.yml`](../.github/workflows/fable-review.yml) then sets the mark on the commit that was read. It listens
only to reviews from the maintainer's account, because anyone can review a public pull request. GitHub gives a pull
request from a fork read-only rights, so its mark can't be set; the maintainer first copies it to a branch here. A
branch that conflicts with main gets no mark until the conflict is resolved.

**What the mark does and doesn't show.** It shows that a review was posted for exactly this commit. It rests on the
session that ran the review being honest about who read it, because the same account opens and reviews. A pull request
that edits a workflow could also set the mark itself, as could a workflow on any other branch here, which is why the checklist
has an item for that and why only people trusted with the repository can push to it. A reviewer that runs on its own, outside
the author's session, would close that gap and could set the same mark. Until then, an approving review posted from the
maintainer's account is enough to move an ordinary change into main.

## What the reviewer checks

CI already rebuilds the proofs and fails on `sorry`, new axioms, choice, real numbers in the language, a theorem
that repeats an earlier one, a stale list or an oversized figure ([CI-COVERAGE.md](CI-COVERAGE.md)). Don't repeat that
work. Read for what CI can't see.

1. **The statement says what the page claims.** Open each Lean theorem the change names and compare it with the sentence:
   same hypotheses, same generality, no named input doing the hard step unsaid
   ([saying no more than is shown](../CONTRIBUTING.md#saying-no-more-than-is-shown)).
2. **Nothing lost or weakened.** Look for names gone from either `theorems.tsv`, and for a kept name with a new
   hypothesis or a smaller conclusion. Each one is explained in the pull request.
3. **Assumptions are in the open.** What is chosen, fitted or taken on trust is named on the page
   ([what every change needs](../CONTRIBUTING.md#what-every-change-needs)). No axiom or core result is added or changed
   without the maintainer's decision ([AXIOMS.md](AXIOMS.md)).
4. **One proof per fact.** The fact isn't already in the [proof index](PROOF-INDEX.md) under another name.
5. **It can be true and still be empty.** The hypotheses can hold together, and the theorem isn't only its definition
   read back.
6. **Known and new are labelled honestly,** with sources ([KNOWN-VS-NEW.md](KNOWN-VS-NEW.md)).
7. **Names** follow [the naming rule](NAMING-RULE.md) where its script can't look: the words are the best ones and not
   taken ([NAMING-COLLISIONS.md](NAMING-COLLISIONS.md)), a sentence says what the statement says, a hypothesis says what to
   supply, and nothing is defined twice. A new name matches its neighbours: the same word for the same thing as the names
   beside it in its file and namespace, in the same order and form. No name is a person's where a descriptive one exists. A
   line added to an `old_names.txt` is a must-fix, other than a renamed name's line that keeps only `variables` or, when the
   check itself gets stricter, a name main already has. So is a poor word added to `words.txt`.
8. **One job each.** A definition, function, field or move does one thing. Call out one that does two, such as a move that
   both does work and assembles other moves' work, or a name that needs "and" to be honest, and say how it would split.
   Different parameters for the same action are one job.
9. **Checks test the claim.** A check could fail if the claim were wrong, and compares with something other than itself.
10. **Tests came along.** If a definition or a tool changed, a test changed with it, and its expected value was worked out by
    hand ([TESTS.md](TESTS.md)).
11. **A shared piece does a real job on both sides.** For a new or changed row of [shared-pieces.tsv](shared-pieces.tsv), the build has
    checked that each named result rests on the piece ([BOTH-SIDES.md](BOTH-SIDES.md)). Judge what it can't: the result would say less
    without the piece, and it is about the side it is listed under, not a quantum result under a relativity label or the other way
    round. A step that is never used passes the build, so look for one. A file listed as one side only is about that
    side, and one listed as a link takes something from each. A name added to `one_sided_known.txt` after its first three, or a
    filled side emptied again, is a must-fix.
12. **The page reads for an outside contributor** ([DECISIONS.md](DECISIONS.md)): no quotes, session notes or counts that
    go stale; links and pictures match the text.
13. **`VERSION` is unchanged,** unless the maintainer is making a release.
14. **The rules guard themselves.** A change to `.github/workflows/`, to a check or its list of exceptions, or to this page
    says so in the pull request, and doesn't loosen a check or touch the `Fable review` mark unannounced.
15. **What the script can't see goes to the maintainer.** Write `Maintainer's call:` and what it is for a kept name whose
    statement got weaker, a fact made private, a claim that now says less, a warning turned into a build failure, a check
    loosened outside `.github/`, a rule or a standing decision changed, or a lead or a page closed.

## How a finding is written

`path:line`, what is wrong, the evidence, and what would fix it. Mark it **must fix** (wrong, overclaimed, lost,
hidden or against a rule linked here) or **could be better** (taste, polish, a next step). Only a must-fix holds a change back.
Say plainly what wasn't checked. An empty list is a fine result.
