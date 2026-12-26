"""Tests of tools/maintainer_call.py, which says what in a change is the maintainer's to decide (docs/REVIEW.md).

Each test makes a small repo with two commits and asks the tool about the change between them. Nothing in this repo is changed.

    python3 -m unittest discover -s tools/tests
"""
import ast
import os
import subprocess
import sys

from small_repo import REAL_TOOLS, SmallRepo

sys.path.insert(0, REAL_TOOLS)
import maintainer_call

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
        "docs/supporting-claims.tsv": "id\tname\nK1\tone\nK2\ttwo\n",
        "docs/proof-index.tsv": "id\tstatement\nP1\tan \"open quote\nP2\ttwo\n",
        RENAMES: HEADER + "math\tCircle.zero\tCircle.two\tDec 1, 2026\tan older rename\n",
        "docs/REVIEW.md": "How a change reaches main.\n",
        "VERSION": "1.0.0\n",
        "README.md": "A repo.\n",
        ".gitignore": "__pycache__/\n",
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

    def test_a_fact_inside_a_block_comment_waits(self):
        self.edit(OTHER, "theorem four : 4 = 4 := rfl\n", "/- out for now:\ntheorem four : 4 = 4 := rfl\n-/\n")
        self.assertIn("Lean facts (four)", self.says())

    def test_one_moved_fact_answers_for_one(self):
        # Two packages each have a fact of this name. Both lose it, and one copy turns up under topics/.
        physics = "lean-causal-composition/CausalComposition/Lean_3_1__Four.lean"
        self.write(physics, "theorem four : 4 = 4 := rfl\n")
        self.commit()
        self.git("branch", "-f", "before")
        self.write(OTHER, "")
        self.write(physics, "")
        self.write("topics/0__trunk/New.lean", "theorem four : 4 = 4 := rfl\n")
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

    def test_two_facts_folded_into_one_is_a_loss(self):
        self.write(LEAN, "namespace Circle\ntheorem both : 1 = 1 ∧ 2 = 2 := ⟨rfl, rfl⟩\ndef three := 3\nend Circle\n")
        self.write(RENAMES, HEADER + "".join(f"math\tCircle.{n}\tCircle.both\tDec 26, 2026\tboth\n" for n in ("one", "two")))
        self.assertIn("Lean facts (Circle.two)", self.says())

    def test_an_older_row_excuses_nothing(self):
        self.edit(LEAN, "theorem two", "theorem zero")
        self.commit()
        self.git("branch", "-f", "before")
        self.edit(LEAN, "theorem zero", "theorem two")
        self.assertIn("Lean facts (Circle.zero)", self.says())

    def test_a_row_whose_old_name_was_no_fact_excuses_nothing(self):
        self.edit(LEAN, "end Circle", "theorem always : 5 = 5 := rfl\nend Circle")
        self.edit("docs/AXIOMS.md", "`one_more`", "`always`")
        self.write(RENAMES, HEADER + "math\tone_more\tCircle.always\tDec 26, 2026\tnever a fact\n")
        self.assertIn("what the axioms' page says", self.says())

    def test_a_row_whose_new_name_is_no_fact_excuses_nothing(self):
        self.edit(LEAN, "def three", "def always := 1\ndef three")
        self.write("docs/AXIOMS.md", "Axiom 1. Lean: `always`, `Circle.one`, `one_more`.\n")
        self.edit(LEAN, "theorem one", "def one")
        self.write(RENAMES, HEADER + "math\tCircle.one\tCircle.always\tDec 26, 2026\tnot a fact\n")
        self.assertIn("what the axioms' page says", self.says())

    def test_a_renamed_word_in_an_axiom_s_own_sentence_waits(self):
        self.write("docs/AXIOMS.md", "There is one zero. Lean: `one`.\n")
        self.commit()
        self.git("branch", "-f", "before")
        self.edit(LEAN, "theorem one", "theorem another")
        self.write("docs/AXIOMS.md", "There is another zero. Lean: `another`.\n")
        self.write(RENAMES, HEADER + "math\tCircle.one\tCircle.another\tDec 26, 2026\tone\n")
        self.assertIn("what the axioms' page says", self.says())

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

    def test_every_table_counts(self):
        self.edit("docs/supporting-claims.tsv", "K2\ttwo\n", "")
        self.edit("docs/proof-index.tsv", "P2\ttwo\n", "")
        said = self.says()
        self.assertIn("a supporting claim out of docs/supporting-claims.tsv (K2)", said)
        self.assertIn("a proof out of docs/proof-index.tsv (P2)", said)

    def test_a_moved_version_waits(self):
        self.git("mv", "VERSION", "OLD-VERSION")
        self.assertIn("changes VERSION", self.says())

    def test_everything_the_merge_script_runs_is_on_the_path(self):
        seen, todo = set(), ["auto_merge"]
        while todo:
            name = todo.pop()
            path = os.path.join(REAL_TOOLS, name + ".py")
            if name in seen or not os.path.exists(path):
                continue
            seen.add(name)
            with open(path, encoding="utf-8") as f:
                for node in ast.parse(f.read()).body:       # what is imported as the file loads
                    if isinstance(node, ast.Import):
                        todo += [a.name for a in node.names]
                    elif isinstance(node, ast.ImportFrom):
                        todo.append(node.module)
        self.assertEqual(seen, {"auto_merge", "maintainer_call", "names", "lean_packages"})
        for name in seen:
            self.assertIn(f"tools/{name}.py", maintainer_call.MERGE_PATH)

    def test_a_file_that_would_stand_in_for_a_module_waits(self):
        for path in ("tools/json.py", "tools/subprocess/__init__.py", "tools/names/__init__.py", "tools/lean_packages.abi3.so",
                     "tools/__pycache__/names.cpython-313.pyc"):
            self.assertTrue(maintainer_call.on_merge_path(path), path)
        for path in ("tools/new_tool.py", "tools/tests/json_file.py", "topics/json.py", "tools/checks_slow.txt"):
            self.assertFalse(maintainer_call.on_merge_path(path), path)

    def test_the_path_to_main_waits(self):
        # Written out, so that taking one off the script's own list is seen.
        for path in ("docs/REVIEW.md", "docs/GOVERNANCE.md", ".github/workflows/new.yml", ".github/pull_request_template.md",
                     "tools/auto_merge.py", "tools/maintainer_call.py", "tools/names.py", "tools/lean_packages.py", "tools/json.py",
                     "tools/tests/test_auto_merge.py", "tools/tests/test_maintainer_call.py", "tools/tests/small_repo.py"):
            with self.subTest(path):
                self.git("checkout", "-q", "-f", "-B", "main", "before")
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
