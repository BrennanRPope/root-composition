"""Tests of tools/rename.py, on a small made-up repo in a temporary folder (docs/NAMING-RULE.md, "Renaming an old name").

    python3 -m unittest discover -s tools/tests
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASE = "lean-library/FusedAlgebra/Base.lean"
USES = "lean-causal-composition/CausalComposition/Uses.lean"
OWN = "topics/own/Own.lean"
EDITION = "lean-library-mathlib/FusedAlgebra/Basic.lean"
EDITION_USE = "lean-library-mathlib/FusedAlgebra/Uses.lean"
OLD_NAMES = "lean-library/FusedAlgebra/Deprecated.lean"
OTHER = "topics/other/Other.lean"
LINKED = "topics/linked"
USE = "theorem used_here (a : R) : a = a := CircleOp.circ_lift a\n"
REPO = {
    BASE: "namespace CircleOp\ntheorem circ_lift (a : R) : a = a := p\ntheorem circ_lift' (a : R) : a = a := circ_lift a\ndef said := \"one\"\nend CircleOp\n",
    USES: "theorem used (a : R) : a = a := CircleOp.circ_lift a\n",
    OWN: "theorem circ_lift (a : Nat) : a = a := p\ntheorem two : 1 = 1 := (circ_lift 1).trans (CircleOp.circ_lift 1)\n",
    EDITION: "namespace CircleOp\ntheorem circ_lift (a : R) : a = a := p\nend CircleOp\n",
    EDITION_USE: USE,
    "lean-library-mathlib/README.md": "It rests on `circ_lift`.\n",
    OLD_NAMES: "deprecated_alias Older.circ_lift := CircleOp.circ_lift\ndeprecated_alias Older.fold := CircleOp.fold\n"
               "deprecated_alias Older.CircleOp.circ_lift := CircleOp.circ_lift\n",
    OTHER: "theorem other : 1 = 1 := (Other.circ_lift 1).trans (x.circ_lift my_circ_lift)\n",
    LINKED + "/lakefile.toml": '[[require]]\nname = "FusedAlgebra"\npath = "../../lean-library"\n',
    LINKED + "/Links/One.lean": "import Mathlib.Order\nimport FusedAlgebra.Base\n" + USE,
    "topics/loose/Loose.lean": "import Mathlib.Order\nimport FusedAlgebra.Basic\n" + USE,
    "docs/page.md": "It rests on `circ_lift`, not on `Other.circ_lift`.\n",
    "data.json": '{"name": "circ_lift"}\n',
    "CHANGELOG.md": "Added `circ_lift`.\n",
    "docs/naming/renames.tsv": "package\told\tnew\tdate\twhat it is\n",
}


class Rename(unittest.TestCase):
    def setUp(self):
        self.root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.root)
        os.makedirs(os.path.join(self.root, "tools"))
        for tool in ("names.py", "rename.py", "lean_packages.py"):
            shutil.copy(os.path.join(TOOLS, tool), os.path.join(self.root, "tools", tool))
        for rel, text in REPO.items():
            self.write(rel, text)
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "start")
        self.ran = self.run_tool("math", "CircleOp.circ_lift", "CircleOp.slope_of_circ", "slopes multiply")

    def write(self, rel, text):
        os.makedirs(os.path.dirname(os.path.join(self.root, rel)) or self.root, exist_ok=True)
        with open(os.path.join(self.root, rel), "w", encoding="utf-8") as f:
            f.write(text)

    def read(self, rel):
        with open(os.path.join(self.root, rel), encoding="utf-8") as f:
            return f.read()

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True)

    def run_tool(self, *args):
        return subprocess.run([sys.executable, "tools/rename.py", *args], cwd=self.root, capture_output=True, text=True)

    def test_every_use_is_renamed_and_nothing_near_it(self):
        self.assertEqual(self.read(BASE), REPO[BASE].replace("circ_lift ", "slope_of_circ "))       # circ_lift' is another name
        self.assertIn("CircleOp.slope_of_circ a", self.read(USES))
        self.assertEqual(self.read("docs/page.md"), "It rests on `slope_of_circ`, not on `Other.circ_lift`.\n")
        self.assertIn('"slope_of_circ"', self.read("data.json"))
        self.assertIn("math\tCircleOp.circ_lift\tCircleOp.slope_of_circ\t", self.read("docs/naming/renames.tsv"))

    def test_another_namespace_and_a_longer_name_are_left_alone(self):
        self.assertEqual(self.read(OTHER), REPO[OTHER].replace("x.circ_lift", "x.slope_of_circ"))

    def test_an_old_name_keeps_working(self):
        self.assertEqual(self.read(OLD_NAMES), REPO[OLD_NAMES].replace(":= CircleOp.circ_lift", ":= CircleOp.slope_of_circ"))

    def test_every_file_that_keeps_the_name_is_reported(self):
        for rel in (OWN, EDITION, EDITION_USE, OTHER, OLD_NAMES, "docs/page.md", "CHANGELOG.md", "topics/loose/Loose.lean"):
            self.assertRegex(self.ran.stdout, rf"still holds circ_lift \(.*\): {rel}")
        self.assertNotRegex(self.ran.stdout, f"still holds .*{USES}")

    def test_a_name_that_cannot_be_used_is_refused(self):
        self.git("add", ".")
        for old, new, why in (("CircleOp.gone", "CircleOp.new", "is not in the math package"),
                              ("CircleOp.slope_of_circ", "CircleOp.circ_lift'", "is already a name"),
                              ("CircleOp.slope_of_circ", "CircleOp.two words", "is not a Lean name")):
            ran = self.run_tool("math", old, new, "x")
            self.assertEqual(ran.returncode, 1)
            self.assertIn(why, ran.stderr)
        self.assertEqual(subprocess.run(["git", "diff", "--quiet"], cwd=self.root).returncode, 0, "a file was changed")

    def test_a_file_with_its_own_fact_keeps_it(self):
        self.assertEqual(self.read(OWN), REPO[OWN].replace("CircleOp.circ_lift", "CircleOp.slope_of_circ"))

    def test_the_other_edition_and_the_history_are_left_alone(self):
        for rel in (EDITION, EDITION_USE, "lean-library-mathlib/README.md"):
            self.assertEqual(self.read(rel), REPO[rel])
        self.assertEqual(self.read("CHANGELOG.md"), REPO["CHANGELOG.md"])

    def test_a_file_that_uses_mathlib_beside_the_core_library_is_renamed(self):
        self.assertIn("CircleOp.slope_of_circ a", self.read(LINKED + "/Links/One.lean"))
        self.assertEqual(self.read("topics/loose/Loose.lean"), REPO["topics/loose/Loose.lean"])       # built on the edition

    def verify_says(self, rel, text, why):
        was = self.read(rel)
        self.write(rel, text)
        ran = self.run_tool("--verify", "HEAD")
        self.write(rel, was)
        self.assertEqual(ran.returncode, 1, ran.stdout)
        self.assertIn(why, ran.stdout)

    def test_verify(self):
        self.write(OLD_NAMES, "deprecated_alias CircleOp.circ_lift := CircleOp.slope_of_circ\n" + self.read(OLD_NAMES))
        ran = self.run_tool("--verify", "HEAD")
        self.assertEqual(ran.returncode, 0, ran.stdout)
        self.verify_says(USES, self.read(USES).replace("a = a", "a = b"), "first other change: [('a', 'b')]")
        self.write(BASE, "/-- What it says. -/\n" + self.read(BASE))
        self.verify_says(BASE, self.read(BASE).replace('"one"', '"two"'), "first other change")
        ran = self.run_tool("--verify", "HEAD")
        self.assertEqual(ran.returncode, 0, ran.stdout)
        self.assertIn(f"{BASE}: a comment is reworded", ran.stdout)
        self.verify_says(USES, self.read(USES) + "theorem more : 1 = 1 := p\n", "first other change: []")

    def test_verify_reads_the_files_of_old_names(self):
        kept = self.read(OLD_NAMES)
        self.verify_says(OLD_NAMES, kept.replace("Older.circ_lift", "Older.slope_of_circ"), "the old name Older.circ_lift is gone")
        self.verify_says(OLD_NAMES, kept.replace(":= CircleOp.fold", ":= CircleOp.other"), "stands for CircleOp.other now")
        self.verify_says(OLD_NAMES, kept + "deprecated_alias A.b := A.c\n", "is not a row")


if __name__ == "__main__":
    unittest.main()
