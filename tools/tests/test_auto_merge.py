"""Tests of tools/auto_merge.py, which moves an approved pull request into main (docs/REVIEW.md).

A made-up GitHub stands in for the real one, so nothing is asked of it and nothing is merged.

    python3 -m unittest discover -s tools/tests
"""
import os
import re
import sys
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import auto_merge

GREEN = {name: "success" for name in auto_merge.REQUIRED}
APPROVE = "Fable review: approve\nRead by claude-fable-0\n"


def pull(number, draft=False, repo="o/r"):
    return dict(number=number, title=f"change {number}", draft=draft, base=dict(repo=dict(full_name="o/r")),
                head=dict(sha=f"commit{number}", repo=repo and dict(full_name=repo)))


def review(number, body=APPROVE, who="OWNER", commit=None, state="COMMENTED"):
    return dict(state=state, commit_id=commit or f"commit{number}", author_association=who, body=body)


class MadeUpGitHub:
    def __init__(self, *pulls, checks=None, marks=None, reviews=None, refuses=()):
        self.pulls, self.refuses = pulls, refuses
        self.all_checks = {"main": GREEN, **{p["head"]["sha"]: GREEN for p in pulls}, **(checks or {})}
        self.marks = {**{p["head"]["sha"]: "success" for p in pulls}, **(marks or {})}
        self.all_reviews = reviews or {}
        self.merged, self.started = [], []

    def main_commit(self): return "main"
    def open_pull_requests(self): return self.pulls
    def checks(self, commit): return self.all_checks[commit]
    def mark(self, commit): return self.marks[commit]
    def reviews(self, number): return self.all_reviews.get(number, [review(number)])
    def start(self, workflow): self.started.append(workflow)

    def merge(self, number, commit):
        if number in self.refuses:
            raise RuntimeError("merge conflict")
        self.merged.append((number, commit))
        return "newmaincommit"


class AutoMerge(unittest.TestCase):
    def go(self, github, reasons=None, dry_run=False):
        """Run it once. reasons: {commit: what the maintainer's list says}. Returns everything it said."""
        said = []
        def listed(main, head, said):
            self.confirmed = said
            found = (reasons or {}).get(head, [])
            if isinstance(found, Exception):
                raise found
            return found

        with mock.patch.object(auto_merge, "bring", lambda number, main: None), mock.patch.object(auto_merge.maintainer_call, "reasons", listed):
            self.took = auto_merge.run(github, dry_run, said.append)
        return "\n".join(said)

    def stays(self, github, why, **more):
        said = self.go(github, **more)
        self.assertEqual(github.merged, [], said)
        self.assertIn(why, said)

    def test_one_goes_in_and_main_is_checked(self):
        github = MadeUpGitHub(pull(1), pull(2))
        self.go(github)
        self.assertEqual(github.merged, [(1, "commit1")])
        self.assertEqual(github.started, ["ci.yml", "reality-check.yml"])

    def test_a_dry_run_changes_nothing(self):
        github = MadeUpGitHub(pull(1))
        self.assertIn("would go into main", self.go(github, dry_run=True))
        self.assertEqual((github.merged, github.started), ([], []))

    def test_nothing_goes_in_while_main_is_not_green(self):
        for ended in ("failure", "cancelled", None):
            with self.subTest(ended):
                github = MadeUpGitHub(pull(1), checks={"main": {**GREEN, auto_merge.REQUIRED[0]: ended}})
                self.stays(github, "isn't green")
                self.assertEqual(github.started, [])

    def test_checks_of_main_that_never_started_are_started(self):
        github = MadeUpGitHub(pull(1), checks={"main": {"release": "success"}})
        self.stays(github, "isn't green")
        self.assertEqual(github.started, ["ci.yml"])

    def test_each_required_check_counts(self):
        for name in auto_merge.REQUIRED:
            with self.subTest(name):
                self.stays(MadeUpGitHub(pull(1), checks={"commit1": {**GREEN, name: "failure"}}), name + ": failure")
                self.stays(MadeUpGitHub(pull(1), checks={"commit1": {n: "success" for n in GREEN if n != name}}), name + ": not started")

    def test_the_mark_counts(self):
        self.stays(MadeUpGitHub(pull(1), marks={"commit1": None}), "hasn't read its latest commit")
        self.stays(MadeUpGitHub(pull(1), marks={"commit1": "failure"}), "asked for changes")

    def test_a_draft_or_a_fork_stays(self):
        self.stays(MadeUpGitHub(pull(1, draft=True)), "it is a draft")
        self.stays(MadeUpGitHub(pull(1, repo="someone/r")), "from a fork")
        self.stays(MadeUpGitHub(pull(1, repo=None)), "from a fork")

    def test_what_is_the_maintainers_stays_and_the_next_goes(self):
        github = MadeUpGitHub(pull(1), pull(2))
        said = self.go(github, reasons={"commit1": ["it changes VERSION"]})
        self.assertIn("the maintainer decides: it changes VERSION", said)
        self.assertEqual(github.merged, [(2, "commit2")])

    def test_what_the_review_leaves_to_the_maintainer_stays(self):
        body = APPROVE + "Maintainer's call: a warning now fails the build\r\n\nThe rest holds."
        self.stays(MadeUpGitHub(pull(1), reviews={1: [review(1, body)]}), "a warning now fails the build")

    def test_that_line_is_seen_however_it_is_written(self):
        for line in ("- Maintainer's call: x", "**Maintainer's call:** x", "> maintainer’s call: x", "  1. MAINTAINER'S CALL - x", "Must fix. Maintainer's call: x",
                     "**Maintainer's** call: x", "Maintainer's  call: x"):
            with self.subTest(line):
                self.stays(MadeUpGitHub(pull(1), reviews={1: [review(1, APPROVE + line)]}), "to the maintainer: x")
        self.stays(MadeUpGitHub(pull(1), reviews={1: [review(1, APPROVE + "Maintainer's call:")]}), "no reason given")

    def test_words_inside_a_sentence_are_not_that_line(self):
        body = APPROVE + "Nothing here is the maintainer's call, it is a rename.\nMaintainers called it done."
        github = MadeUpGitHub(pull(1), reviews={1: [review(1, body)]})
        self.go(github)
        self.assertEqual(github.merged, [(1, "commit1")])

    def test_a_later_review_does_not_drop_it(self):
        self.stays(MadeUpGitHub(pull(1), reviews={1: [review(1, APPROVE + "Maintainer's call: x"), review(1)]}), "to the maintainer: x")

    def test_only_the_owners_reviews_of_this_commit_count(self):
        call = APPROVE + "Maintainer's call: something\n"
        github = MadeUpGitHub(pull(1), reviews={1: [review(1, call, commit="older"), review(1), review(1, call, who="NONE"),
                                                     review(1, "Maintainer's call: a comment")]})
        self.go(github)
        self.assertEqual(github.merged, [(1, "commit1")])

    def test_the_latest_fable_review_of_this_commit_confirms_repeats(self):
        def line(name):
            return f"Repeat: `{name}` in `a.lean` is covered by `y` in `b.lean`, assumptions included.\n"
        reviews = [review(1, APPROVE + line("before")), review(1, APPROVE + line("x")), review(1, APPROVE + line("older"), commit="older"),
                   review(1, APPROVE + line("anyone"), who="NONE"), review(1, line("a comment"))]
        self.go(MadeUpGitHub(pull(1), reviews={1: reviews}))
        self.assertEqual(self.confirmed, {("x", "a.lean", "y", "b.lean")})
        for later in (review(1), review(1, "Fable review: changes asked\nRead by claude-fable-0\n" + line("x")),
                      review(1, "Fable review: approve\nRead by another-model\n" + line("x")), review(1, "Fable review: approve\n" + line("x")),
                      review(1, "Fable review: approved\nRead by claude-fable-0\n" + line("x")), review(1, APPROVE + line("x"), state="DISMISSED")):
            with self.subTest(later):
                self.go(MadeUpGitHub(pull(1), reviews={1: reviews + [later]}))
                self.assertEqual(self.confirmed, set())

    def test_one_that_cannot_be_read_waits_and_the_next_goes(self):
        github = MadeUpGitHub(pull(1), pull(2))
        self.assertIn("couldn't be read", self.go(github, reasons={"commit1": KeyError("id")}))
        self.assertEqual(github.merged, [(2, "commit2")])

    def test_more_reviews_than_one_page_holds_wait(self):
        self.stays(MadeUpGitHub(pull(1), reviews={1: [review(1)] * 100}), "more reviews than one page holds")

    def test_a_refused_merge_does_not_stop_the_next(self):
        github = MadeUpGitHub(pull(1), pull(2), refuses=(1,))
        self.assertIn("GitHub refused the merge", self.go(github))
        self.assertEqual(github.merged, [(2, "commit2")])

    def test_the_command_line_passes_dry_run_on(self):
        for given, dry_run in ((["auto_merge.py", "--repo", "o/r", "--dry-run"], True), (["auto_merge.py", "--repo", "o/r"], False)):
            with mock.patch.object(sys, "argv", given), mock.patch.object(auto_merge, "run") as ran:
                auto_merge.main()
            self.assertEqual((ran.call_args.args[0].repo, ran.call_args.args[1]), ("o/r", dry_run))

    def test_the_required_checks_are_the_ones_ci_runs(self):
        self.assertEqual(len(auto_merge.REQUIRED), 3)       # the Lean libraries, the framework checks and the Mathlib version
        said = ""
        for workflow in ("ci.yml", "mathlib-build.yml"):       # ci.yml calls the second, so its check has both names
            with open(os.path.join(auto_merge.maintainer_call.ROOT, ".github", "workflows", workflow), encoding="utf-8") as f:
                said += f.read()
        for name in auto_merge.REQUIRED:
            for part in name.split(" / "):
                self.assertIn("name: " + part + "\n", said)

    def test_the_checks_on_main_end_by_asking_for_the_next_look(self):
        def workflow(name):
            with open(os.path.join(auto_merge.maintainer_call.ROOT, ".github", "workflows", name), encoding="utf-8") as f:
                return f.read()
        jobs = dict(re.findall(r"^  ([\w-]+):\n((?:    .*\n|\n)+)", workflow("ci.yml").split("\njobs:\n")[1], re.M))
        last = jobs.pop("next-merge")
        needs = re.search(r"^    needs: \[(.*)\]$", last, re.M).group(1).split(", ")
        self.assertEqual(sorted(needs), sorted(jobs))       # after every other job, and only if they all passed
        self.assertIn("    if: github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/main'\n", last)
        self.assertEqual(re.findall(r"^ +(?:- )?(?:run|uses): (.*)$", last, re.M),       # its only step
                         ['gh api "repos/$GITHUB_REPOSITORY/actions/workflows/auto-merge.yml/dispatches" -X POST -f ref=main'])
        self.assertEqual(re.findall(r"^      (\w[\w-]*: \w+)", last, re.M), ["actions: write"])       # its only permission
        self.assertIn("\n  workflow_dispatch:\n", workflow("auto-merge.yml"))


class AskingGitHub(unittest.TestCase):
    """What is asked of the real GitHub, and how its answers are read. gh itself is never run."""

    def ask(self, answer):
        github, self.asked = auto_merge.GitHub("o/r"), []

        def api(path, *args):
            self.asked.append((path, *args))
            return answer
        github.api = api
        return github

    def test_only_checks_by_github_actions_count_and_the_latest_wins(self):
        def one(number, name, ended, app="github-actions"):
            return dict(id=number, name=name, conclusion=ended, app=dict(slug=app))
        github = self.ask(dict(check_runs=[one(9, "a", "failure"), one(3, "a", "success"), one(4, "b", None), one(5, "c", "success", "other-app")]))
        self.assertEqual(github.checks("abc"), {"a": "failure", "b": None})

    def test_only_the_mark_of_that_name_counts(self):
        other = dict(context="Something else", state="success")
        self.assertEqual(self.ask(dict(statuses=[other, dict(context="Fable review", state="failure")])).mark("abc"), "failure")
        self.assertIsNone(self.ask(dict(statuses=[other])).mark("abc"))

    def test_a_merge_names_the_commit_that_was_read(self):
        self.assertEqual(self.ask(dict(sha="new")).merge(7, "abc"), "new")
        self.assertEqual(self.asked, [("pulls/7/merge", "-X", "PUT", "-f", "merge_method=merge", "-f", "sha=abc")])

    def test_only_pull_requests_into_main_and_workflows_on_main(self):
        self.ask([]).open_pull_requests()
        self.assertIn("base=main", self.asked[0][0])
        self.ask(None).start("ci.yml")
        self.assertEqual(self.asked, [("actions/workflows/ci.yml/dispatches", "-X", "POST", "-f", "ref=main")])

    def test_an_error_from_gh_is_raised(self):
        with mock.patch.object(auto_merge.subprocess, "run", return_value=mock.Mock(returncode=1, stdout="", stderr="no")):
            with self.assertRaises(RuntimeError):
                auto_merge.GitHub("o/r").main_commit()


if __name__ == "__main__":
    unittest.main()
