"""Tests of tools/untested_definitions.py on small index files. How tests work here: docs/TESTS.md."""
import json
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import untested_definitions as ud

BASE = "FusedAlgebra.Lean_0_1__Base"
# Copied from the index that Lean 4.37.0-rc1 wrote for the rungs test, with its places left as they were.
WRITTEN_BY_LEAN = '''{"decls":{},"directImports":[],"module":"FusedAlgebraTest.Lean_0_2_1__Rungs","references":
[[0,"FusedAlgebra.Lean_0_2_1__Rungs","CircleOp.fexp"],{"definition":null,"usages":[[12,7,12,11],[13,7,13,11]]},
[0,"FusedAlgebra.Lean_0_2_1__Rungs","CircleOp.fpent"],{"definition":null,"usages":[[28,7,28,12],[29,7,29,12]]}],"version":6}'''


class UntestedDefinitions(unittest.TestCase):
    def used_in(self, text):
        with tempfile.NamedTemporaryFile("w", suffix=".ilean") as f:
            f.write(text)
            f.flush()
            return ud.used_by_tests([f.name])

    def used(self, *entries):
        return self.used_in(json.dumps({"references": [part for entry in entries for part in entry], "version": 6}))

    def test_an_index_as_lean_writes_it(self):
        self.assertEqual(self.used_in(WRITTEN_BY_LEAN), {"CircleOp.fexp", "CircleOp.fpent"})

    def test_an_index_in_another_layout_stops_the_report(self):
        for text in (WRITTEN_BY_LEAN.replace('"version":6', '"version":7'), '{"references": {}}'):
            with self.assertRaisesRegex(SystemExit, "layout"):
                self.used_in(text)

    def test_only_the_tests_that_are_still_there_are_read(self):
        with tempfile.TemporaryDirectory() as library:
            tests, built = (os.path.join(library, *p) for p in (["FusedAlgebraTest"], ["build", "FusedAlgebraTest"]))
            os.makedirs(tests)
            os.makedirs(built)
            with self.assertRaisesRegex(SystemExit, "Not compiled yet: any test"):
                ud.compiled_tests(library)
            for path in (os.path.join(tests, "Kept.lean"), os.path.join(built, "Kept.ilean"), os.path.join(built, "Deleted.ilean")):
                open(path, "w").close()
            self.assertEqual(ud.compiled_tests(library), [os.path.join(built, "Kept.ilean")])
            open(os.path.join(tests, "New.lean"), "w").close()
            with self.assertRaisesRegex(SystemExit, "Not compiled yet: New"):
                ud.compiled_tests(library)

    def test_a_name_counts_only_where_it_is_used(self):
        used = self.used(([0, BASE, "Op.circ"], {"definition": None, "usages": [[1, 2, 1, 6]]}),
                         ([0, BASE, "Op.power"], {"definition": [1, 2, 1, 6], "usages": []}),
                         ([1, "x"], {"definition": None, "usages": [[1, 2, 1, 6]]}))
        self.assertEqual(used, {"Op.circ"})

    def test_each_file_is_split_in_the_order_of_its_lines(self):
        rows = [(BASE, "third", "100"), (BASE, "first", "9"), (BASE, "second", "20")]
        self.assertEqual(ud.split_by_file(rows, {"second"}), {BASE: (["second"], ["first", "third"])})

    def test_foundation_pages_are_the_trunk_without_the_topics(self):
        self.assertTrue(ud.is_foundation(BASE))
        self.assertTrue(ud.is_foundation("FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept"))
        self.assertFalse(ud.is_foundation("FusedAlgebra.Topics.Lean_0_3_2__Pi"))
        self.assertFalse(ud.is_foundation("FusedAlgebra.Foundations.Lean_9_2_5__Moves"))


if __name__ == "__main__":
    unittest.main()
