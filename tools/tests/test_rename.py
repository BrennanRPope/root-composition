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
LINKED = "topics/linked"
USE = "theorem used_here (a : R) : a = a := CircleOp.circ_lift a\n"
REPO = {
    BASE: "namespace CircleOp\ntheorem circ_lift (a : R) : a = a := p\ntheorem circ_lift' (a : R) : a = a := circ_lift a\nend CircleOp\n",
    USES: "theorem used (a : R) : a = a := CircleOp.circ_lift a\n",
    OWN: "theorem circ_lift (a : Nat) : a = a := p\ntheorem two : 1 = 1 := (circ_lift 1).trans (CircleOp.circ_lift 1)\n",
    EDITION: "namespace CircleOp\ntheorem circ_lift (a : R) : a = a := p\nend CircleOp\n",
    LINKED + "/lakefile.toml": '[[require]]\nname = "FusedAlgebra"\npath = "../../lean-library"\n',
    LINKED + "/Links/One.lean": "import Mathlib.Order\nimport FusedAlgebra.Base\n" + USE,
    "topics/loose/Loose.lean": "import Mathlib.Order\nimport FusedAlgebra.Basic\n" + USE,
    "docs/page.md": "It rests on `circ_lift`.\n",
    "CHANGELOG.md": "Added `circ_lift`.\n",
    "docs/naming/renames.tsv": "package\told\tnew\twhat it is\n",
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
        self.run_tool("math", "CircleOp.circ_lift", "CircleOp.slope_of_circ", "slopes multiply")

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
        self.assertIn("`slope_of_circ`", self.read("docs/page.md"))

    def test_a_file_with_its_own_fact_keeps_it(self):
        self.assertEqual(self.read(OWN), REPO[OWN].replace("CircleOp.circ_lift", "CircleOp.slope_of_circ"))

    def test_the_other_edition_and_the_history_are_left_alone(self):
        self.assertEqual(self.read(EDITION), REPO[EDITION])
        self.assertEqual(self.read("CHANGELOG.md"), REPO["CHANGELOG.md"])

    def test_a_file_that_uses_mathlib_beside_the_core_library_is_renamed(self):
        self.assertIn("CircleOp.slope_of_circ a", self.read(LINKED + "/Links/One.lean"))
        self.assertEqual(self.read("topics/loose/Loose.lean"), REPO["topics/loose/Loose.lean"])       # built on the edition

    def test_verify(self):
        self.assertEqual(self.run_tool("--verify", "HEAD").returncode, 0)
        self.write(USES, self.read(USES).replace("a = a", "a = b"))
        self.assertEqual(self.run_tool("--verify", "HEAD").returncode, 1)


if __name__ == "__main__":
    unittest.main()
