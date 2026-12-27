"""Tests of tools/proof_index.py, which writes docs/PROOF-INDEX.md from docs/proof-index.tsv.

The list carries no running totals: a total changes with every row, so any two changes that each add a row would clash on
that line. A test adds one row and looks at every line that changed. The rows to read again are tested on made-up rows, and
the comparison with main in a small repo of its own. How tests work here: docs/TESTS.md.

    python3 -m unittest discover -s tools/tests
"""
import subprocess
import sys
import unittest

from changed_lines import changed_lines
from small_repo import REAL_TOOLS, SmallRepo

sys.path.insert(0, REAL_TOOLS)
import proof_index


class ProofIndex(unittest.TestCase):
    @staticmethod
    def row(number):
        return {"id": f"P000{number}", "name": f"Result {number}", "statement": "a = a", "lean": "", "moves": "", "copy": "",
                "moves version": "", "duplicate": "", "keep": "", "proof novelty": "known", "scope": "general",
                "file": f"topics/0__trunk/0_{number}__page/README.md"}

    def test_a_new_proof_adds_only_its_own_line(self):
        gone, new = changed_lines(proof_index.render([self.row(1)]), proof_index.render([self.row(1), self.row(2)]))
        self.assertEqual(gone, [])
        self.assertEqual(len(new), 1)
        self.assertTrue(new[0].startswith("| P0002 | Result 2 |"))

    def test_the_totals_are_counted_from_the_rows(self):
        port = dict(self.row(2), copy="P0001", scope="value")
        self.assertEqual(proof_index.totals([self.row(1), port]),
                         "2 rows: 1 places in core Lean or on pages, 1 Mathlib ports; 0 rows written in moves; "
                         "0 results proved in more than one place. By route: 2 known. By scope: 1 general, 1 value.")


class ReadAgain(unittest.TestCase):
    """A row that keeps its statement after losing a fact is one to read again."""
    RENAMES = {"sum_old": {"sum_mid"}, "sum_mid": {"sum_new"}, "product_old": {"product_new"}}

    @staticmethod
    def row(lean, statement="the sum; the product"):
        return {"id": "P0001", "statement": statement, "lean": lean}

    def left(self, before, now):
        return [left for _, left in proof_index.read_again([before], [now], self.RENAMES)]

    def test_it_speaks_when_a_fact_leaves_and_the_statement_stays(self):
        self.assertEqual(self.left(self.row("sum_old, product_old"), self.row("sum_old")), [["product_old"]])

    def test_it_speaks_when_another_fact_takes_the_place(self):
        self.assertEqual(self.left(self.row("sum_old"), self.row("other")), [["sum_old"]])

    def test_a_rename_is_no_loss(self):
        self.assertEqual(self.left(self.row("Page.product_old"), self.row("product_new")), [])

    def test_two_renames_in_a_row_are_no_loss(self):
        self.assertEqual(self.left(self.row("sum_old"), self.row("Page.sum_new")), [])

    def test_a_rename_to_a_name_that_is_not_in_the_row_is_a_loss(self):
        self.assertEqual(self.left(self.row("sum_old, product_old"), self.row("sum_new")), [["product_old"]])

    def test_it_is_quiet_once_the_statement_is_cut(self):
        self.assertEqual(self.left(self.row("sum_old, product_old"), self.row("sum_old", "the sum")), [])

    def test_it_is_quiet_once_the_name_is_back(self):
        self.assertEqual(self.left(self.row("sum_old, product_old"), self.row("product_new, sum_new")), [])

    def test_a_new_row_and_a_row_that_gains_a_fact_are_quiet(self):
        self.assertEqual(proof_index.read_again([], [self.row("sum_old")], {}), [])
        self.assertEqual(self.left(self.row("sum_old"), self.row("sum_old, product_old")), [])


class ComparedWithMain(SmallRepo):
    """The warning compares with the commit where the branch left main, and never fails."""
    TOOLS = ("proof_index.py",)
    HEAD = "id\tclaim\tname\tstatement\tform\tfile\tlean\tmoves\tmoves version\tcopy\tduplicate\tkeep\tproof novelty\tscope\n"
    FILES = {
        "docs/proof-index.tsv": HEAD, "docs/moves-versions.tsv": "version\tdate\tcommit\tregister\tadded\n",
        "docs/naming/renames.tsv": "package\told\tnew\tdate\twhat it is\n",
        "lean-library/FusedAlgebra/Foundations/Lean_9_2_5__MoveExamples.lean": "",
        "topics/0__trunk/A.lean": "theorem sum_fact\ntheorem product_fact\n",
    }

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args], cwd=self.root, check=True,
                       capture_output=True)

    def table(self, lean):
        self.write("docs/proof-index.tsv", self.HEAD + "\t".join(
            ["P0001", "K001", "Result", "the sum; the product", "lean", "topics/0__trunk/A.lean", lean] + [""] * 5
            + ["known", "general"]) + "\n")

    def ask(self, *args):
        return subprocess.run([sys.executable, "tools/proof_index.py", *args], cwd=self.root, capture_output=True, text=True)

    def setUp(self):
        super().setUp()
        self.table("sum_fact, product_fact")
        self.git("init", "-q", "-b", "main")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "start")
        self.git("checkout", "-q", "-b", "work")

    def test_the_warning_names_the_row_and_does_not_fail(self):
        self.table("sum_fact")
        done = self.ask("--base", "main")
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        self.assertIn("Read P0001 again (line 2): product_fact left the row", done.stdout)
        self.assertEqual(self.ask("--check", "--base", "main").returncode, 0)

    def test_what_main_did_since_is_not_this_branch(self):
        self.git("checkout", "-q", "main")
        self.write("topics/0__trunk/A.lean", self.read("topics/0__trunk/A.lean") + "theorem third_fact\n")
        self.table("sum_fact, product_fact, third_fact")
        self.git("commit", "-q", "-a", "-m", "main goes on")
        self.git("checkout", "-q", "work")
        self.assertNotIn("again (line", self.ask("--base", "main").stdout)

    def test_without_main_it_says_so_and_does_not_fail(self):
        for args in (("--base", "origin/main"), ("--base",)):
            done = self.ask(*args)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
            self.assertIn("not compared", done.stdout)


if __name__ == "__main__":
    unittest.main()
