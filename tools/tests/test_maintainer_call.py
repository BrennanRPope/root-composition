"""Tests of tools/maintainer_call.py, which says what in a change is the maintainer's to decide (docs/REVIEW.md).

Each test makes a small repo with two commits and asks the tool about the change between them. Nothing in this repo is changed.

    python3 -m unittest discover -s tools/tests
"""
import os
import subprocess

from small_repo import SmallRepo

LEAN = "lean-library/FusedAlgebra/Lean_0_1__Base.lean"
OTHER = "lean-library/FusedAlgebra/Lean_0_2__Other.lean"
RENAMES = "docs/naming/renames.tsv"
HEADER = "package\told\tnew\tdate\twhat it is\n"
NOTHING = "Nothing here waits for the maintainer.\n"


class MaintainerCall(SmallRepo):
    TOOLS = ("maintainer_call.py", "names.py", "lean_packages.py")
    FILES = {
        LEAN: "namespace Circle\ntheorem one : 1 = 1 := rfl\ntheorem two : 2 = 2 := rfl\ndef three := 3\nend Circle\n",
        OTHER: "theorem four : 4 = 4 := rfl\n",
        "docs/AXIOMS.md": "Axiom 1. Lean: `one`, `Circle.one`, `one_more`.\n",
        "docs/claims.csv": "\ufeffid,claim\nC1,\"first, with a comma\"\nC2,second\n",
        "docs/TREE.tsv": "code\tstatus\n0.1\tS\n0.2\tO\n",
        RENAMES: HEADER,
        "docs/REVIEW.md": "How a change reaches main.\n",
        "VERSION": "1.0.0\n",
        "README.md": "A repo.\n",
    }

    def setUp(self):
        super().setUp()
        self.git("init", "-q", "-b", "main")
        self.commit()
        self.git("branch", "before")

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args], cwd=self.root, check=True, capture_output=True)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "a change")

    def says(self):
        self.commit()
        code, said = self.run_tool("maintainer_call.py", "--base", "before")
        self.assertEqual(code, 0, said)
        return said

    def edit(self, path, old, new):
        text = self.read(path)
        self.assertIn(old, text)
        self.write(path, text.replace(old, new))

    def test_an_ordinary_change_does_not_wait(self):
        self.edit(LEAN, "end Circle", "theorem five : 5 = 5 := rfl\nend Circle")
        self.edit("docs/TREE.tsv", "0.2\tO", "0.2\tS\n0.3\tW")
        self.edit("README.md", "A repo", "A small repo")
        self.assertEqual(self.says(), NOTHING)

    def test_the_axioms_page_waits(self):
        self.edit("docs/AXIOMS.md", "Axiom 1.", "Axiom 1, reworded.")
        self.assertIn("what the axioms' page says", self.says())

    def test_a_deleted_axioms_page_waits(self):
        os.remove(os.path.join(self.root, "docs/AXIOMS.md"))
        self.assertIn("what the axioms' page says", self.says())

    def test_version_waits(self):
        self.write("VERSION", "1.0.1\n")
        self.assertIn("changes VERSION", self.says())

    def test_a_lost_fact_waits(self):
        self.edit(LEAN, "theorem two : 2 = 2 := rfl\n", "")
        self.assertIn("Lean facts (Circle.two)", self.says())

    def test_a_lost_file_waits(self):
        os.remove(os.path.join(self.root, OTHER))
        self.assertIn("Lean facts (four)", self.says())

    def test_a_fact_turned_into_a_comment_waits(self):
        self.edit(OTHER, "theorem four", "-- theorem four")
        self.assertIn("Lean facts (four)", self.says())

    def test_a_moved_fact_is_not_lost(self):
        self.write(OTHER, "")
        self.write("topics/0__trunk/Four.lean", "theorem four : 4 = 4 := rfl\n")
        self.assertEqual(self.says(), NOTHING)

    def test_a_removed_function_does_not_wait(self):
        self.edit(LEAN, "def three := 3\n", "")
        self.assertEqual(self.says(), NOTHING)

    def test_a_listed_rename_is_not_lost_and_not_a_rewording(self):
        self.edit(LEAN, "theorem one", "theorem one_equal_one")
        self.write("docs/AXIOMS.md", "Axiom 1. Lean: `one_equal_one`, `Circle.one_equal_one`, `one_more`.\n")
        self.write(RENAMES, HEADER + "math\tCircle.one\tCircle.one_equal_one\tDec 26, 2026\tone\n")
        self.assertEqual(self.says(), NOTHING)

    def test_a_rename_that_is_not_listed_waits(self):
        self.edit(LEAN, "theorem one", "theorem one_equal_one")
        self.assertIn("Lean facts (Circle.one)", self.says())

    def test_a_rename_to_a_fact_that_was_already_there_is_a_loss(self):
        self.edit(LEAN, "theorem two : 2 = 2 := rfl\n", "")
        self.write(RENAMES, HEADER + "math\tCircle.two\tCircle.one\tDec 26, 2026\tone\n")
        self.assertIn("Lean facts (Circle.two)", self.says())

    def test_a_reworded_axiom_beside_a_rename_waits(self):
        self.edit(LEAN, "theorem one", "theorem one_equal_one")
        self.write("docs/AXIOMS.md", "Axiom 1, reworded. Lean: `one_equal_one`, `Circle.one_equal_one`, `one_more`.\n")
        self.write(RENAMES, HEADER + "math\tCircle.one\tCircle.one_equal_one\tDec 26, 2026\tone\n")
        self.assertIn("what the axioms' page says", self.says())

    def test_a_claim_or_a_page_taken_out_waits(self):
        self.edit("docs/claims.csv", "C2,second\n", "")
        self.edit("docs/TREE.tsv", "0.2\tO\n", "")
        said = self.says()
        self.assertIn("a claim out of docs/claims.csv (C2)", said)
        self.assertIn("a page out of docs/TREE.tsv (0.2)", said)

    def test_the_first_claim_counts_too(self):
        # The table opens with a byte order mark, which must not hide its first column.
        self.edit("docs/claims.csv", 'C1,"first, with a comma"\n', "")
        self.assertIn("(C1)", self.says())

    def test_the_path_to_main_waits(self):
        for path in ("docs/REVIEW.md", ".github/workflows/new.yml", "tools/maintainer_call.py", "tools/auto_merge.py"):
            with self.subTest(path):
                self.git("checkout", "-q", "-B", "main", "before")
                before = self.read(path) if self.exists(path) else ""
                self.write(path, before + "# more\n")
                self.assertIn(f"reviewed or merged ({path})", self.says())

    def test_what_main_did_meanwhile_is_not_this_change(self):
        self.edit("README.md", "A repo", "A small repo")
        self.commit()
        self.git("checkout", "-q", "before")
        self.write("VERSION", "1.0.1\n")
        self.commit()
        self.git("checkout", "-q", "main")
        code, said = self.run_tool("maintainer_call.py", "--base", "before")
        self.assertEqual((code, said), (0, NOTHING))
