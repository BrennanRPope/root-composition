"""Tests of tools/claims_map.py, which writes docs/OPEN-TASKS.md from docs/claims.csv and docs/TREE.tsv.

The list carries no running totals: a total changes with every row, so any two changes that each add a row would clash on
that line. A test adds one row and looks at every line that changed. How tests work here: docs/TESTS.md.

    python3 -m unittest discover -s tools/tests
"""
import os
import sys
import tempfile
import unittest
from unittest import mock

from changed_lines import changed_lines
from small_repo import REAL_TOOLS

sys.path.insert(0, REAL_TOOLS)
import claims_map


class OpenTasks(unittest.TestCase):
    def claim(self, name, evidence="checked", depends=""):
        return {"id": name, "claim": f"Claim {name}", "page": "4.1", "evidence": evidence, "depends": depends, "checks": "",
                "kind": "result", "forced-fit": ""}

    def page(self, codes, rows=()):
        with tempfile.TemporaryDirectory() as folder:
            tree = os.path.join(folder, "TREE.tsv")
            with open(tree, "w", encoding="utf-8") as f:
                f.write("code\tstatus\tpath\ttitle\n")
                f.writelines(f"{code}\tO\ttopics/{code}\tPage {code}\n" for code in codes)
            with mock.patch.object(claims_map, "TREE", tree):
                return claims_map.tasks_md(rows, claims_map.states(rows))

    def test_a_new_open_page_adds_only_its_own_line(self):
        self.assertEqual(changed_lines(self.page(["4.1"]), self.page(["4.1", "4.2"])), ([], ["- [4.2](../topics/4.2/README.md) Page 4.2"]))

    def test_a_new_unblocked_claim_adds_only_its_own_line(self):
        before, after = [self.claim("C1")], [self.claim("C1"), self.claim("C2")]
        self.assertEqual(changed_lines(self.page([], before), self.page([], after)),
                         ([], ["- **C2** ([4.1](TREE.md)): Claim C2 Check: `none named`."]))

    def test_a_new_claim_one_step_away_adds_only_its_own_line(self):
        before = [self.claim("C1"), self.claim("C2", depends="C1")]
        after = before + [self.claim("C3", depends="C1")]
        self.assertEqual(changed_lines(self.page([], before), self.page([], after)), ([], ["- **C3** waits on **C1**: Claim C3"]))


if __name__ == "__main__":
    unittest.main()
