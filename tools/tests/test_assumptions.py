"""Tests of tools/assumptions.py, which writes ASSUMPTIONS.md and assumptions.csv from the two packages' theorem lists.

The list carries no running totals: a total changes with every row, so any two changes that each add a row would clash on
that line. A test adds one row and looks at every line that changed. How tests work here: docs/TESTS.md.

    python3 -m unittest discover -s tools/tests
"""
import sys
import unittest

from changed_lines import changed_lines
from small_repo import REAL_TOOLS

sys.path.insert(0, REAL_TOOLS)
import assumptions


class Assumptions(unittest.TestCase):
    ROWS = [("Shapes.Circle", "area", ["propext"]), ("Shapes.Circle", "size", []), ("Shapes.Square", "side", ["Quot.sound"])]

    def test_a_new_theorem_changes_only_its_own_module(self):
        before, _, _ = assumptions.ledger(self.ROWS)
        after, _, _ = assumptions.ledger(sorted(self.ROWS + [("Shapes.Square", "turn", [])]))
        self.assertEqual(changed_lines(before, after), (["| `Shapes.Square` | 1 | 0 |"], ["| `Shapes.Square` | 2 | 1 |"]))

    def test_every_theorem_keeps_its_row(self):
        _, table, _ = assumptions.ledger(self.ROWS)
        self.assertEqual(table.splitlines()[1:], ["Shapes.Circle,area,yes,,,", "Shapes.Circle,size,,,,", "Shapes.Square,side,,,yes,"])

    def test_the_first_use_of_an_axiom_shows(self):
        page, _, _ = assumptions.ledger(self.ROWS)
        self.assertIn("- **Standard axioms no theorem uses:** `Classical.choice`.", page)
        page, _, _ = assumptions.ledger(self.ROWS + [("Shapes.Square", "pick", ["Classical.choice"])])
        self.assertIn("- **Standard axioms no theorem uses:** none.", page)

    def test_a_non_standard_axiom_is_still_caught(self):
        page, _, bad = assumptions.ledger(self.ROWS + [("Shapes.Square", "wish", ["propext", "wishful"])])
        self.assertEqual(bad, [("Shapes.Square", "wish", ["wishful"])])
        self.assertIn("Some theorems use an axiom outside the standard three", page)
        self.assertIn("- `wish` (Shapes.Square): wishful", page)

    def test_the_totals_are_counted_from_the_rows(self):
        self.assertEqual(assumptions.totals(self.ROWS).splitlines(), [
            "3 theorems, 1 with no axiom at all", "1 use propext", "0 use Classical.choice", "1 use Quot.sound",
            "by combination: Quot.sound 1; no axiom 1; propext 1"])


if __name__ == "__main__":
    unittest.main()
