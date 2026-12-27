"""Tests of tools/proof_index.py, which writes docs/PROOF-INDEX.md from docs/proof-index.tsv.

The list carries no running totals: a total changes with every row, so any two changes that each add a row would clash on
that line. A test adds one row and looks at every line that changed. How tests work here: docs/TESTS.md.

    python3 -m unittest discover -s tools/tests
"""
import sys
import unittest

from changed_lines import changed_lines
from small_repo import REAL_TOOLS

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


if __name__ == "__main__":
    unittest.main()
