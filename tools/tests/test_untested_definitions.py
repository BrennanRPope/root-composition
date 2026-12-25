"""Tests of tools/untested_definitions.py on a made-up compiled test. How tests work here: docs/TESTS.md."""
import json
import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import untested_definitions as ud

BASE = "FusedAlgebra.Lean_0_1__Base"


class UntestedDefinitions(unittest.TestCase):
    def used(self, *entries):
        with tempfile.NamedTemporaryFile("w", suffix=".ilean") as f:
            json.dump({"references": [part for entry in entries for part in entry]}, f)
            f.flush()
            return ud.used_by_tests([f.name])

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
