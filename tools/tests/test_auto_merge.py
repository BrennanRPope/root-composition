"""Tests of tools/auto_merge.py, which moves an approved pull request into main (docs/REVIEW.md).

A made-up GitHub stands in for the real one, so nothing is asked of it and nothing is merged.

    python3 -m unittest discover -s tools/tests
"""
import os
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


def review(number, body=APPROVE, who="OWNER", commit=None):
    return dict(commit_id=commit or f"commit{number}", author_association=who, body=body)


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
    def fetch(self, number, main): pass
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
        with mock.patch.object(auto_merge.maintainer_call, "reasons", lambda base, head: (reasons or {}).get(head, [])):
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

    def test_only_the_latest_review_of_this_commit_by_the_owner_counts(self):
        call = APPROVE + "Maintainer's call: something\n"
        github = MadeUpGitHub(pull(1), reviews={1: [review(1, call), review(1, call, commit="older"), review(1),
                                                     review(1, call, who="NONE"), review(1, "Maintainer's call: a comment")]})
        self.go(github)
        self.assertEqual(github.merged, [(1, "commit1")])

    def test_a_refused_merge_does_not_stop_the_next(self):
        github = MadeUpGitHub(pull(1), pull(2), refuses=(1,))
        self.assertIn("GitHub refused the merge", self.go(github))
        self.assertEqual(github.merged, [(2, "commit2")])

    def test_the_required_checks_are_the_ones_ci_runs(self):
        with open(os.path.join(auto_merge.maintainer_call.ROOT, ".github", "workflows", "ci.yml"), encoding="utf-8") as f:
            ci = f.read()
        for name in auto_merge.REQUIRED:
            self.assertIn("name: " + name.split(" / ")[0] + "\n", ci)


if __name__ == "__main__":
    unittest.main()
