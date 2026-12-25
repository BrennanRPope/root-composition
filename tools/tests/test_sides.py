"""Tests of tools/sides.py and tools/lean_packages.py, the wall between the mathematics and the physics.

Each test builds a small repo in a temporary folder, breaks one thing in it and runs the real tool there. Nothing in this
repo is read or changed, apart from copying the two tools. How tests work here: docs/TESTS.md.

    python3 -m unittest discover -s tools/tests
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, TOOLS)
import lean_packages as lp

COUNTING = "lean-library/FusedAlgebra/Topics/Lean_1_1__Counting.lean"
ORBITS = "lean-causal-composition/CausalComposition/Topics/Lean_4_1__Orbits.lean"

# A repo that is in order: one math page and one physics page, each with a library file and a claim.
REPO = {
    "docs/sides.tsv": "place\tside\thard\twhy\n1\tmath\t\tCounting.\n4\tphysics\t\tGravity.\n",
    "docs/TREE.tsv": "code\tpath\ttitle\n1.1\ttopics/1__counting/1_1__counting\tCounting\n4.1\ttopics/4__gravity/4_1__orbits\tOrbits\n",
    "docs/claims.csv": "id,page,depends,lean\nC01,1.1,,Counting.two\nC02,4.1,C01,Orbits.closed\n",
    COUNTING: "theorem two : 1 + 1 = 2 := rfl\n",
    ORBITS: "import FusedAlgebra.Topics.Lean_1_1__Counting\n",
    "lean-library/FusedAlgebra.lean": "import FusedAlgebra.Topics.Lean_1_1__Counting\n",
    "lean-causal-composition/CausalComposition.lean": "import CausalComposition.Topics.Lean_4_1__Orbits\n",
    "lean-library/theorems.tsv": "FusedAlgebra.Topics.Lean_1_1__Counting\tCounting.two\t\n",
    "lean-causal-composition/theorems.tsv": "CausalComposition.Topics.Lean_4_1__Orbits\tOrbits.closed\t\n",
    "topics/1__counting/1_1__counting/Draft.lean": "import FusedAlgebra.Topics.Lean_1_1__Counting\n",
    "topics/4__gravity/4_1__orbits/Draft.lean": "import CausalComposition.Topics.Lean_4_1__Orbits\n",
}


class SmallRepo(unittest.TestCase):
    def setUp(self):
        self.root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.root)
        for path, text in REPO.items():
            self.write(path, text)
        os.makedirs(os.path.join(self.root, "tools"))
        for tool in ("sides.py", "lean_packages.py"):
            shutil.copy(os.path.join(TOOLS, tool), os.path.join(self.root, "tools", tool))
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        self.sides()  # writes the tables of docs/MATH-AND-PHYSICS.md

    def write(self, path, text):
        full = os.path.join(self.root, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w", encoding="utf-8") as f:
            f.write(text)

    def read(self, path):
        with open(os.path.join(self.root, path), encoding="utf-8") as f:
            return f.read()

    def sides(self, *flags):
        r = subprocess.run([sys.executable, "tools/sides.py", *flags], cwd=self.root, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr

    def assert_caught(self, *words):
        code, said = self.sides("--check")
        self.assertEqual(code, 1, said)
        for word in words:
            self.assertIn(word, said)


class Check(SmallRepo):
    def test_a_repo_in_order_passes(self):
        code, said = self.sides("--check")
        self.assertEqual(code, 0, said)

    def test_a_math_page_importing_the_physics_is_caught(self):
        self.write("topics/1__counting/1_1__counting/Draft.lean", "import CausalComposition.Topics.Lean_4_1__Orbits\n")
        self.assert_caught("topics/1__counting/1_1__counting/Draft.lean", "imports the physics")

    def test_every_way_to_write_an_import_is_caught(self):
        for line in ("public import CausalComposition", "import all CausalComposition", "public meta import CausalComposition",
                     "import FusedAlgebra import CausalComposition"):
            with self.subTest(line):
                self.write("topics/1__counting/1_1__counting/Draft.lean", line + "\n")
                self.assert_caught("imports the physics")

    def test_a_math_library_file_importing_the_physics_is_caught(self):
        self.write(COUNTING, "import CausalComposition\n")
        self.assert_caught(COUNTING, "imports the physics")

    def test_a_math_claim_resting_on_a_physics_claim_is_caught(self):
        self.write("docs/claims.csv", "id,page,depends,lean\nC01,1.1,C02,Counting.two\nC02,4.1,,Orbits.closed\n")
        self.assert_caught("claim C01", "rests on the physics claim C02")

    def test_a_math_claim_naming_a_physics_theorem_is_caught(self):
        self.write("docs/claims.csv", "id,page,depends,lean\nC01,1.1,,Counting.two; Orbits.closed\nC02,4.1,C01,Orbits.closed\n")
        self.assert_caught("claim C01", "Orbits.closed")

    def test_a_rule_that_matches_nothing_is_caught(self):
        self.write("docs/sides.tsv", REPO["docs/sides.tsv"] + "9.9\tmath\t\tA page that is gone.\n")
        self.assert_caught("9.9 matches no page")

    def test_a_stale_page_is_caught(self):
        self.write("docs/MATH-AND-PHYSICS.md", self.read("docs/MATH-AND-PHYSICS.md") + "edited by hand\n")
        self.assert_caught("stale")


class Move(SmallRepo):
    def test_a_misplaced_file_is_caught_then_moved_with_every_mention_of_it(self):
        self.write("docs/sides.tsv", REPO["docs/sides.tsv"] + "4.1/Orbits\tmath\tyes\tOnly arithmetic.\n")
        self.assert_caught(ORBITS, "sits in the physics package")
        self.sides("--move")
        moved = "lean-library/FusedAlgebra/Topics/Lean_4_1__Orbits.lean"
        self.assertTrue(os.path.exists(os.path.join(self.root, moved)))
        self.assertFalse(os.path.exists(os.path.join(self.root, ORBITS)))
        self.assertEqual(self.read("topics/4__gravity/4_1__orbits/Draft.lean"), "import FusedAlgebra.Topics.Lean_4_1__Orbits\n")
        self.assertIn("import FusedAlgebra.Topics.Lean_4_1__Orbits\n", self.read("lean-library/FusedAlgebra.lean"))
        self.assertNotIn("Orbits", self.read("lean-causal-composition/CausalComposition.lean"))

    def test_moving_changes_nothing_when_all_is_in_place(self):
        code, said = self.sides("--move")
        self.assertEqual(code, 0, said)
        self.assertIn("0 library files moved, 0 files had mentions rewritten", said)


class MostExactRuleWins(unittest.TestCase):
    RULES = {"4": ("physics", "", ""), "4.2": ("math", "", ""), "4.2/Orbits": ("physics", "", "")}

    def test_a_page_takes_the_closest_rule_above_it(self):
        self.assertEqual(lp.side_of("4.7.1", rules=self.RULES), "physics")
        self.assertEqual(lp.side_of("4.2.1", rules=self.RULES), "math")

    def test_a_code_is_read_by_its_parts_not_its_letters(self):
        self.assertEqual(lp.side_of("4.20", rules=self.RULES), "physics")  # 4.20 is not under 4.2

    def test_a_file_named_by_a_rule_takes_that_rule(self):
        self.assertEqual(lp.side_of_file("x/Lean_4_2__Orbits.lean", self.RULES), "physics")
        self.assertEqual(lp.side_of_file("x/Lean_4_2__Counting.lean", self.RULES), "math")

    def test_a_place_with_no_rule_is_an_error(self):
        with self.assertRaises(KeyError):
            lp.side_of("7.1", rules=self.RULES)

    def test_a_file_name_without_a_code_is_an_error(self):
        with self.assertRaises(ValueError):
            lp.side_of_file("x/Orbits.lean", self.RULES)


if __name__ == "__main__":
    unittest.main()
