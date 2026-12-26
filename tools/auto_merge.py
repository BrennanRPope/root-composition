"""Merges the next approved pull request into main (docs/REVIEW.md, "The path"). .github/workflows/auto-merge.yml runs it.

One pull request at a time, the lowest number first, and only while main's own checks are green, so that two changes that
pass apart and clash together are found before a third goes in. A pull request goes in when
  - it is open, not a draft, from a branch of this repo, and asks to go into main;
  - its latest commit has the mark `Fable review` and every required check passed;
  - tools/maintainer_call.py finds nothing in it for the maintainer, beyond repeats that its latest review confirms, and no
    review of it names anything;
  - GitHub allows it. The rule on main holds for this script as for everyone, with no way round it.
It reads pull requests as data and runs nothing from them. A merge made by a workflow starts no other workflow, so it starts
main's checks itself.

    python3 tools/auto_merge.py --dry-run        # say what would happen, change nothing (needs GH_TOKEN or a signed-in gh)
"""
import argparse
import json
import os
import re
import subprocess
import sys

import maintainer_call

MARK = "Fable review"
REQUIRED = ("Lean libraries (core Lean, no mathlib)", "Framework checks (tools/checks_framework.txt)",
            "Mathlib version (lean-library-mathlib) / Mathlib library and proof complexity")
ON_MAIN = ("ci.yml", "reality-check.yml")       # what a push to main starts, apart from a release, which only the maintainer makes
# Read loosely, anywhere before a colon or at the start of a line, with any marks and any apostrophe, because words that aren't seen
# let the change in and words seen by mistake only leave it to the maintainer.
WORDS = r"maintainer\W{0,3}s\W{1,5}call"
CALL = re.compile(rf"(?:^[\W\d_]*{WORDS}\b|{WORDS}\W{{0,3}}?:)[^\w\n]*(.*?)[ \t\r]*$", re.M | re.I)
APPROVAL = re.compile(r"Fable review: approve\r?\nRead by claude-fable-[0-9a-z.-]+\r?(?:\n|\Z)")      # the first two lines, as fable-review.yml wants them


class GitHub:
    """The few things asked of GitHub, through gh."""

    def __init__(self, repo):
        self.repo = repo

    def api(self, path, *args):
        r = subprocess.run(["gh", "api", f"repos/{self.repo}/{path}", *args], capture_output=True, text=True)
        if r.returncode:
            raise RuntimeError(r.stderr.strip() or r.stdout.strip())
        return json.loads(r.stdout) if r.stdout.strip() else None

    def main_commit(self):
        return self.api("branches/main")["commit"]["sha"]

    def open_pull_requests(self):
        return self.api("pulls?state=open&base=main&sort=created&direction=asc&per_page=100")

    def checks(self, commit):
        """{name: how its latest run ended, None while it runs}, set by GitHub Actions and by nothing else."""
        runs = self.api(f"commits/{commit}/check-runs?filter=latest&per_page=100")["check_runs"]
        return {r["name"]: r["conclusion"] for r in sorted(runs, key=lambda r: r["id"]) if r["app"]["slug"] == "github-actions"}

    def mark(self, commit):
        """The state of the review mark on a commit, or None."""
        return next((s["state"] for s in self.api(f"commits/{commit}/status?per_page=100")["statuses"] if s["context"] == MARK), None)

    def reviews(self, number):
        return self.api(f"pulls/{number}/reviews?per_page=100")

    def merge(self, number, commit):
        return self.api(f"pulls/{number}/merge", "-X", "PUT", "-f", "merge_method=merge", "-f", f"sha={commit}")["sha"]

    def start(self, workflow):
        self.api(f"actions/workflows/{workflow}/dispatches", "-X", "POST", "-f", "ref=main")


def bring(number, main):
    """Get a pull request's commits into this clone. The diff makes git ask for all the text it lacks at once, not file by file."""
    maintainer_call.git("fetch", "--quiet", "--no-tags", "origin", main, f"+refs/pull/{number}/head:refs/pull/{number}")
    maintainer_call.git("diff", "--shortstat", f"{main}...refs/pull/{number}", "--", "*.lean", "*.csv", "*.tsv", maintainer_call.AXIOMS)


def not_passed(checks):
    """The required checks that haven't passed, in words."""
    return [f"{name}: {checks.get(name) or 'running' if name in checks else 'not started'}" for name in REQUIRED
            if checks.get(name) != "success"]


def fable_reviews(reviews, commit):
    """Every Fable review of this commit from the maintainer's account, the oldest first."""
    return [r for r in reviews if r["commit_id"] == commit and r["author_association"] == "OWNER"
            and (r["body"] or "").startswith("Fable review:")]


def named_by_review(reviews, commit):
    """What any Fable review of this commit leaves to the maintainer."""
    return [why or "no reason given" for r in fable_reviews(reviews, commit) for why in CALL.findall(r["body"])]


def confirmed_by_review(reviews, commit):
    """The repeats that the latest Fable review of this commit confirms. It counts only if it is what set the mark: an approval
    by a Fable model, as fable-review.yml reads it, that wasn't dismissed since."""
    latest = (fable_reviews(reviews, commit) or [None])[-1]
    if not latest or latest["state"] == "DISMISSED" or not APPROVAL.match(latest["body"]):
        return set()
    return maintainer_call.confirmed(latest["body"])


def why_not(github, pr, main):
    """Why this pull request doesn't go in now, one line each. An empty list: it does."""
    commit = pr["head"]["sha"]
    if pr["draft"]:
        return ["it is a draft"]
    if not pr["head"]["repo"] or pr["head"]["repo"]["full_name"] != pr["base"]["repo"]["full_name"]:
        return ["it comes from a fork"]
    if (mark := github.mark(commit)) != "success":
        return ["Fable asked for changes" if mark == "failure" else "Fable hasn't read its latest commit"]
    if left := not_passed(github.checks(commit)):
        return left
    reviews = github.reviews(pr["number"])
    if len(reviews) >= 100:
        return ["it has more reviews than one page holds, so the maintainer decides"]
    bring(pr["number"], main)
    return (["the maintainer decides: " + why for why in maintainer_call.reasons(main, commit, confirmed_by_review(reviews, commit))]
            + ["the review leaves this to the maintainer: " + why for why in named_by_review(reviews, commit)])


def run(github, dry_run=False, say=print):
    """Merge the first pull request that may go in. Returns its number, or None."""
    main = github.main_commit()
    checks = github.checks(main)
    if left := not_passed(checks):
        say(f"Main ({main[:8]}) isn't green, so nothing goes in: " + "; ".join(left))
        if not any(name in checks for name in REQUIRED) and not dry_run:
            github.start(ON_MAIN[0])
            say("Its checks had never started, so they do now.")
        return None
    for pr in github.open_pull_requests():
        title = f"#{pr['number']} {pr['title']}"
        try:
            why = why_not(github, pr, main)
        except Exception as e:      # one that can't be read waits, and doesn't hold up the others
            why = [f"it couldn't be read, so it waits: {type(e).__name__}: {e}"]
        if why:
            say(f"{title}\n" + "\n".join("  - " + w for w in why))
            continue
        if dry_run:
            say(f"{title}\n  would go into main")
            return pr["number"]
        try:
            merged = github.merge(pr["number"], pr["head"]["sha"])
        except RuntimeError as e:       # a conflict with main, or a commit that came in meanwhile
            say(f"{title}\n  - GitHub refused the merge: {e}")
            continue
        say(f"{title}\n  went into main as {merged[:8]}")
        for workflow in ON_MAIN:
            github.start(workflow)
        return pr["number"]
    say("Nothing else is ready.")
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", "BrennanRPope/root-composition"))
    ap.add_argument("--dry-run", action="store_true")
    a = ap.parse_args()
    run(GitHub(a.repo), a.dry_run)


if __name__ == "__main__":
    sys.exit(main())
