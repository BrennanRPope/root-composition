"""Tests of tools/both_sides_score.py, which Reality Check targets a shared piece helps to meet. How tests work here: docs/TESTS.md.

    python3 -m unittest discover -s tools/tests
"""
import unittest

from small_repo import SmallRepo

SHEET = """def answers : List Answer := [
  { id := "Q1", evidence := .partly, proofs := [``Waves.add, ``Waves.other],
    note := "It names ``Clocks.pull here, in the note only." },
  { id := "L1", evidence := .proved, proofs := [``Clocks.pull] },
  { id := "G1", evidence := .notYet, note := "Nothing yet." } ]
def theory : Theory := { met := [⟨.L1, l1⟩] }
"""
TARGETS = '''  t "Q1" .matter [.particles, .quantum] .W "waves"
  (t "L1" .light [.motion] .S "clocks").retire
  t "G1" .gravity [.gravity] .S "falling"
'''
OVERLAP = '  o "O1" [.gravity, .quantum] "both"\n'


class BothSidesScore(SmallRepo):
    TOOLS = ("both_sides_score.py",)

    def run_score(self, resting, sheet=SHEET, targets=TARGETS, overlap=OVERLAP):
        """What the tool says, and whether it ends well, when these theorems rest on the piece `Shared.piece`."""
        self.write("docs/shared-pieces.tsv", "# a note\npiece\tpage\nShared.piece\t1.1\n")
        self.write("lean-causal-composition/build/shared-pieces.tsv", "".join(f"Shared.piece\t{t}\n" for t in resting))
        self.write("lean-causal-composition/RootCompositionRealityCheck.lean", sheet)
        self.write("rc/RealityCheck/Targets.lean", targets)
        self.write("rc/RealityCheck/Overlap.lean", overlap)
        return self.run_tool("both_sides_score.py", "--reality-check", "rc")

    def score(self, resting, sheet=SHEET):
        """The row of the piece `Shared.piece`, when these theorems rest on it."""
        code, said = self.run_score(resting, sheet)
        self.assertEqual(code, 0, said)
        return next(line for line in said.splitlines() if "`Shared.piece`" in line)

    def test_it_says_how_much_it_read(self):
        self.assertIn("Read: 4 targets and 3 answers, 2 of them with proofs.", self.run_score([])[1])

    def test_lists_it_cannot_read_are_no_empty_score(self):
        for unread in ({"targets": "", "overlap": ""}, {"sheet": SHEET.replace("proofs :=", "shown by")}):
            code, said = self.run_score(["Waves.add"], **unread)
            self.assertNotEqual(code, 0, said)
            self.assertIn("there is no score", said)

    def test_no_answer_rests_on_it(self):
        self.assertEqual(self.score(["Elsewhere.fact"]), "| `Shared.piece` | none | none | not yet |")

    def test_a_target_whose_answer_is_not_met_is_only_started(self):
        self.assertEqual(self.score(["Waves.add"]), "| `Shared.piece` | started (Q1) | none | not yet |")

    def test_a_theorem_named_in_a_note_only_does_not_count(self):
        self.assertEqual(self.score(["Clocks.pull"]), "| `Shared.piece` | none | met (L1) | not yet |")

    def test_the_higher_mark_needs_a_met_target_on_both_sides(self):
        both = SHEET.replace("⟨.L1, l1⟩", "⟨.L1, l1⟩, ⟨.Q1, q1⟩")
        self.assertEqual(self.score(["Waves.add", "Clocks.pull"], both), "| `Shared.piece` | met (Q1) | met (L1) | yes |")

    def test_a_target_of_both_kinds_counts_on_both_sides(self):
        overlap = SHEET.replace('id := "Q1"', 'id := "O1"')
        self.assertEqual(self.score(["Waves.add"], overlap), "| `Shared.piece` | started (O1) | started (O1) | not yet |")

    def test_an_answer_can_name_the_piece_itself(self):
        self.assertEqual(self.score([], SHEET.replace("Waves.other", "Shared.piece")), "| `Shared.piece` | started (Q1) | none | not yet |")


if __name__ == "__main__":
    unittest.main()
