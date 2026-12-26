"""Tests of tools/wrong_versions.py, without Lean: small definitions, and a stand-in for Lean's answers. How tests work here:
docs/TESTS.md."""
import os
import re
import subprocess
import sys
import unittest
import unittest.mock

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import wrong_versions as wv

SOURCE = '''import Something

namespace Shapes
variable {R : Type}

/-- def notThis : a definition in a comment. -/
def area (width height : Nat) : Nat := width * height -- as usual

section
open Other
@[simp] partial def countDown : Nat → Nat
  | 0 => 0
  | n + 1 => countDown n
end

open Third in
/-- What the line above is for. -/
abbrev double (n : Nat) : Nat :=
  n + n

theorem area_zero : area 0 0 = 0 := rfl

def Shape.flip (s : Shape) : Shape where
  width := s.height
end Shapes

def outside := 1
'''


def bodies(signature, body):
    definition = wv.Definition("f", "", "", signature, body, [("", [])], 1)
    return [wrong for _, wrong in wv.wrong_versions(definition)]


class ReadingAFile(unittest.TestCase):
    def setUp(self):
        self.found = {d.name: d for d in wv.definitions(SOURCE)}

    def test_every_definition_is_found_and_nothing_else(self):
        self.assertEqual(list(self.found), ["area", "countDown", "double", "Shape.flip", "outside"])
        self.assertEqual(self.found["area"].line, 7)

    def test_a_definition_is_cut_where_its_body_starts(self):
        self.assertEqual(self.found["area"][3:5], (" (width height : Nat) : Nat ", ":= width * height"))
        self.assertEqual(self.found["countDown"][3:5], (" : Nat → Nat", "\n  | 0 => 0\n  | n + 1 => countDown n"))
        self.assertEqual(self.found["Shape.flip"].body, "where\n  width := s.height")
        # A `:=` in brackets is a default value, not the body.
        self.assertEqual(wv.split_at_body(" (n : Nat := 3) : Nat := n"), (" (n : Nat := 3) : Nat ", ":= n"))

    def test_what_stands_around_it_goes_with_it(self):
        self.assertEqual(self.found["area"].around, [("", []), ("Shapes", ["variable {R : Type}"])])
        self.assertEqual(self.found["countDown"].around[2], ("", ["open Other"]))
        self.assertEqual(len(self.found["double"].around), 2)
        self.assertEqual(self.found["outside"].around, [("", [])])

    def test_what_stands_before_it_goes_with_it(self):
        self.assertEqual((self.found["countDown"].attributes, self.found["countDown"].partial), ("@[simp] ", "partial "))
        self.assertEqual(self.found["double"].attributes, "open Third in\n@[reducible] ")
        self.assertEqual(self.found["Shape.flip"].attributes, "")


class MakingWrongVersions(unittest.TestCase):
    def has(self, signature, body, *wrong):
        made = bodies(signature, body)
        for one in wrong:
            self.assertIn(one, made)

    def test_one_thing_for_another(self):
        self.has(" (a b : Nat) : Nat ", ":= a + 1", ":= a * 1", ":= a - 1", ":= a + 0", ":= a + 2", ":= b + 1")
        self.has(" (a b : Nat) : Bool ", ":= a < b", ":= a ≤ b", ":= a > b", ":= b < b")
        self.has(" (point : P) : Nat ", ":= point.1 + point.width", ":= point.2 + point.width", ":= point.1 + point")

    def test_names_of_any_length(self):
        self.has(" (width height : Nat) : Nat ", ":= width * height", ":= height * height", ":= width * width")

    def test_one_side_left_out(self):
        self.has(" (a b : Nat) : Bool ", ":= (a > 0 && b > 0) || f a", ":= (  b > 0) || f a", ":= (a > 0  ) || f a",
                 ":=  f a")
        made = bodies(" (a b c : Bool) : Bool ", ":= a && b && c")
        for one in ("a && b", "a && c", "b && c"):
            self.assertIn(one, [" ".join(body[2:].split()) for body in made])

    def test_a_minus_lost_but_not_a_subtraction(self):
        self.has(" (a : Int) : Int ", ":= g (-1) a", ":= g (1) a")
        self.has(" (a : Int) : Int ", ":= if a < 0 then -a else a", ":= if a < 0 then a else a")
        self.assertNotIn(":= a  1", bodies(" (a : Int) : Int ", ":= a - 1"))

    def test_a_function_not_applied_or_turned_round(self):
        self.has(" (a b : P) : P ", ":= add a (neg b)", ":= add a (b)", ":= add (neg b) a", ":= a", ":= (neg b)")
        self.has(" (a b : P) : P ", ":= a.neg.add b", ":= a.neg")

    def test_a_line_or_an_answer_left_out(self):
        self.has(" (a : Nat) : Id Nat ", ":= do\n  let mut total := 0\n  total := total + a\n  return total",
                 ":= do\n  let mut total := 0\n  return total")
        self.has(" : Nat → Option Nat", "\n  | 0 => none\n  | n => some n", "\n  | 0 => some n\n  | n => some n",
                 "\n  | 0 => some []\n  | n => some n")
        self.has(" (kept : Array Nat) (next : Nat) : Array Nat ", ":= kept.push next", ":= #[next]")

    def test_one_value_in_place_of_a_name(self):
        self.has(" (k a : Nat) : Nat ", ":= f k a", ":= f 1 a", ":= f 0 a", ":= f k 1")

    def test_for_all_and_there_is(self):
        body = ":= ∀ k, ∃ b, f k a b = 0"
        self.has(" (a : R) : Prop ", body, ":= ∃ b, ∀ k, f k a b = 0", ":= ∀ k, ∃ b, f (insteadOf 1 k) a b = 0",
                 ":= ∀ k, ∃ b, f (insteadOf b k) a b = 0")
        for wrong in bodies(" (a : R) : Prop ", body):
            self.assertTrue(wrong.startswith((":= ∀ k, ∃ b,", ":= ∃ b, ∀ k,")), wrong)

    def test_the_pattern_of_a_case_is_left_alone(self):
        for body in bodies(" : Nat → Nat", "\n  | 0 => 5\n  | n + 1 => n"):
            self.assertTrue(body.startswith("\n  | 0 =>"), body)
            self.assertIn("\n  | n + 1 =>", body)

    def test_an_argument_with_no_name_is_left_alone(self):
        self.assertEqual(wv.names_in_scope(" (a : Nat) : Nat → Nat ", ":= fun _ => a"), {"a"})
        self.assertEqual([body for body in bodies(" (a : P) : R ", "where\n  rel a _ := f a") if "rel a a" in body], [])

    def test_a_proof_is_left_alone(self):
        body = ":= build (half n) (by\n    have := n\n    exact below n 1) (n + 1)\n  extra n"
        made = bodies(" (n : Nat) : Shape ", body)
        for wrong in made:
            self.assertIn("(by\n    have := n\n    exact below n 1)", wrong)
        self.assertIn(body.replace("n + 1", "n * 1"), made)
        self.assertIn(body.replace("\n  extra n", ""), made)

    def test_where_a_proof_ends(self):
        def proofs(body):
            return [body[start:end] for start, end in wv.spans_of_proofs(body)]
        self.assertEqual(proofs(":= ⟨a, by simp [b, c], d⟩"), ["by simp [b, c]"])
        self.assertEqual(proofs("where\n  up := by\n    omega\n\n    done\n  low := a"), ["by\n    omega\n\n    done"])
        self.assertEqual(proofs(":= f (fun i => by\n    exact (by omega)) a"), ["by\n    exact (by omega)"])
        self.assertEqual(proofs(":= nearby + by_two"), [])
        # A comma ends a proof only in brackets.
        whole = "by\n    have all : ∀ a b : Nat, a = b := h\n    exact all 1 2"
        self.assertEqual(proofs("where\n  up := " + whole + "\n  low := 1"), [whole])

    def test_two_slips_that_read_the_same_say_which_they_are(self):
        definition = wv.Definition("f", "", "", " (n : Nat) : Nat ", ":= g n n", [("", [])], 1)
        named = {what: wrong for what, wrong in wv.wrong_versions(definition)}
        self.assertEqual(named["line 1: n fixed at 1, in := g n n (place 1 of 2)"], ":= g 1 n")
        self.assertEqual(named["line 1: n fixed at 1, in := g n n (place 2 of 2)"], ":= g n 1")

    def test_each_is_made_once_and_the_right_one_never(self):
        body = ":= a + a * a - 1"
        made = bodies(" (a b : Nat) : Nat ", body)
        self.assertEqual(len(made), len(set(made)))
        self.assertNotIn(body, made)


class CopyingTheExamples(unittest.TestCase):
    TEST = '''/- About #guard area. -/
import Shapes

open Shapes

/-- A helper. -/
private def floor (n : Nat) : Nat := area n n
private def ceiling : Nat := 7

#guard area 2 3 = 6
#guard floor 2 = 4 -- through the helper
#guard ceiling = 7
#guard areaOfAll 3 = 2
example : Shapes.area 0
    1 = 0 := by decide
'''

    def examples(self, name="area", text=TEST):
        return wv.Examples(text, wv.Definition(name, "", "", "", "", [("", []), ("Shapes", [])], 1))

    def test_only_the_examples_that_use_the_definition(self):
        copied = [text for text, number in self.examples().copy_of_examples("area3q", ()) if number is not None]
        self.assertEqual(copied, ["#guard area3q 2 3 = 6", "#guard floor 2 = 4", "example : Shapes.area3q 0 1 = 0 := by decide"])

    def test_the_helpers_use_the_copy(self):
        others = [text for text, number in self.examples().copy_of_examples("area3q", ()) if number is None]
        self.assertEqual(others, ["open Shapes", "private def floor (n : Nat) : Nat := area3q n n", "private def ceiling : Nat := 7"])

    def test_the_name_in_every_way_it_is_written(self):
        flip = self.examples("Shape.flip")
        for written, copied in (("Shape.flip s", "Shape.flip1q s"), ("Shapes.Shape.flip s", "Shapes.Shape.flip1q s"),
                                ("s.flip", "s.flip1q"), ("(turn s).flip.width", "(turn s).flip1q.width"),
                                ("Shape.square.flip", "Shape.square.flip1q"), ("f (.flip s)", "f (.flip1q s)")):
            self.assertEqual(flip.renamed(written, "flip1q"), copied)
        for other in ("Card.flip s", "s.flipped", "myShape.flips"):
            self.assertEqual(flip.renamed(other, "flip1q"), other)

    def test_a_name_that_starts_afresh(self):
        far = wv.Examples("", wv.Definition("_root_.Line.Side.far", "", "", " : Nat ", ":= 1", [("", []), ("Shapes", [])], 1))
        self.assertEqual(far.renamed("Side.above.far x + Line.Side.far y + Other.above.far z", "far1q"),
                         "Side.above.far1q x + Line.Side.far1q y + Other.above.far z")
        self.assertIn("def _root_.Line.Side.far1q : Nat := 2", far.copy_of_definition("far1q", ":= 2"))

    def test_a_copy_calls_itself(self):
        definition = wv.Definition("down", "", "partial ", " : Nat → Nat", "\n  | n => down (n - 1)", [("", []), ("A", ["open B"])], 1)
        self.assertEqual(wv.Examples("", definition).copy_of_definition("down2q", definition.body),
                         "section\nnamespace A\nopen B\npartial def down2q : Nat → Nat\n  | n => down2q (n - 1)\nend A\nend\n")

    def test_the_proofs_in_a_structure_are_left_out(self):
        body = "where\n  low n := n\n  up n := by\n    have := n\n\n    omega\n  closes := by\n    omega"

        class OnlyProofs:
            examples = wv.Examples("", wv.Definition("f", "", "", "", "", [("", [])], 1))

            def verdicts(self, bodies, left_out):
                return {0: ("holds" if "low n := n" in bodies[0] else "not Lean", [])}

        self.assertEqual(wv.without_proofs(wv.Definition("f", "", "", "", body, [("", [])], 1), OnlyProofs()),
                         "where\n  low n := n\n  up := notProved\n  closes := notProved")


class ReadingLeansAnswers(unittest.TestCase):
    """The body says what Lean would make of the copy."""

    class LeanStandIn(wv.Lean):
        SAYS = {"wrong": "Expression", "unusable": "Unknown identifier", "tooMuch": "maximum recursion depth has been reached"}

        def errors(self, text):
            self.runs.append(text.count("def f"))
            if "forever" in text:
                return None
            lines, found = text.split("\n"), {}
            for k, line in enumerate(lines):
                if "misfit" in line:
                    found[k + 1] = "Type mismatch"
                for number, kind in ((n, kind) for n in range(9) for kind in self.SAYS):
                    if line.startswith("#guard") and f"f{number}q" in line and f"def f{number}q := {kind}" in text:
                        found[k + 1] = self.SAYS[kind]
            return found

    def verdicts(self, *bodies):
        definition = wv.Definition("f", "", "", " ", ":= right", [("", [])], 1)
        lean = self.LeanStandIn(wv.Examples("import A\n#guard f = 3\n", definition), "math")
        lean.runs = []
        out = lean.verdicts({k: ":= " + body for k, body in enumerate(bodies)})
        self.runs = lean.runs
        return [out[k][0] for k in range(len(bodies))]

    def test_caught_not_caught_and_not_lean(self):
        self.assertEqual(self.verdicts("wrong", "same", "misfit", "unusable"), ["caught", "holds", "not Lean", "not Lean"])
        self.assertEqual(self.runs, [4])

    def test_a_limit_of_leans_own_is_no_catch(self):
        self.assertEqual(self.verdicts("tooMuch", "wrong"), ["at a limit", "caught"])

    def test_every_way_lean_says_that_it_gave_up(self):
        for words in ("(deterministic) timeout at `whnf`, maximum number of heartbeats (40000) has been reached",
                      "maximum recursion depth has been reached", "(kernel) deterministic timeout",
                      "(kernel) excessive memory consumption detected",
                      "(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit"):
            self.assertRegex(words, wv.LIMIT)
        self.assertNotRegex("(kernel) declaration type mismatch", wv.LIMIT)

    def test_a_limit_doesnt_hide_a_catch(self):
        definition = wv.Definition("f", "", "", " ", ":= right", [("", [])], 1)
        slow, false = "(deterministic) timeout at `whnf`, maximum number of heartbeats (40000) has been reached", "Tactic `decide` proved"
        for first, second, in_copy, verdict in (
                (slow, slow, None, ("at a limit", [0, 1])), (slow, false, None, ("caught", [0, 1])),
                (slow, None, None, ("at a limit", [0])),
                (None, None, slow, ("at a limit", [slow])), (None, None, "Type mismatch", ("not Lean", ["Type mismatch"]))):
            lean = wv.Lean(wv.Examples("import A\nexample : f = 3 := a\nexample : f = 4 := b\n", definition), "math")

            def errors(text):
                lines = text.split("\n")
                said = {"def f0q": in_copy, "example : f0q = 3": first, "example : f0q = 4": second}
                return {k + 1: message for k, line in enumerate(lines) for start, message in said.items()
                        if message and line.startswith(start)}
            lean.errors = errors
            self.assertEqual(lean.verdicts({0: ":= wrong"})[0], verdict)

    def test_one_that_never_ends_doesnt_hide_the_others(self):
        self.assertEqual(self.verdicts("same", "wrong", "forever", "same"), ["holds", "caught", "stopped", "holds"])
        self.assertEqual(self.runs, [4, 2, 2, 1, 1])


class WhenLeanStopsEarly(unittest.TestCase):
    """A run that never happened must not read as a run in which everything was caught."""

    AT_ITS_END = subprocess.CompletedProcess([], 0, "that was the last line\n", "")

    def report(self, answer):
        """The report on f, where `answer` stands in for Lean: it gets the text of each run."""
        def run(command, **_):
            with open(command[-1], encoding="utf-8") as h:
                return answer(h.read())
        definition = wv.Definition("f", "", "", " (a b : Nat) : Nat ", ":= a + b", [("", [])], 1)
        with unittest.mock.patch.object(wv.subprocess, "run", run):
            return wv.report(definition, "import A\n#guard f 2 3 = 5\n", "math")

    def test_a_library_that_isnt_built(self):
        unbuilt = subprocess.CompletedProcess([], 1, "Copies.lean:1:0: error: object file 'A.olean' does not exist\n", "")
        with self.assertRaisesRegex(wv.CantRun, "A.olean' does not exist\nRun `lake test`"):
            self.report(lambda _: unbuilt)

    def test_lean_that_goes_down_without_a_word(self):
        with self.assertRaisesRegex(wv.CantRun, "code 134"):
            self.report(lambda _: subprocess.CompletedProcess([], 134, "", ""))

    def test_no_lean_at_all(self):
        def missing(_):
            raise FileNotFoundError
        with self.assertRaisesRegex(wv.CantRun, "no `lean`.*SETUP"):
            self.report(missing)

    def test_examples_that_take_too_long(self):
        def slow(_):
            raise subprocess.TimeoutExpired("lean", 1)
        lines, complete = self.report(slow)
        self.assertRegex(lines[0], "its own examples take more than .* nothing was tried")
        self.assertFalse(complete)

    def test_a_run_that_came_to_its_end(self):
        lines, complete = self.report(lambda _: self.AT_ITS_END)
        self.assertRegex(lines[0], r"^f \(line 1\): 1 examples, (\d+) wrong versions: 0 caught, \1 not caught$")
        self.assertTrue(complete)

    def test_one_wrong_version_that_never_ends(self):
        def answer(text):
            if ":= a * b" in text:
                raise subprocess.TimeoutExpired("lean", 1)
            return self.AT_ITS_END
        lines, complete = self.report(answer)
        self.assertRegex(lines[0], r"not caught, 1 couldn't be judged$")
        made, caught, through = map(int, re.search(r"(\d+) wrong versions: (\d+) caught, (\d+) not", lines[0]).groups())
        self.assertEqual(made, caught + through + 1)
        self.assertIn("    ran out of time: line 1: + → *, in := a + b", lines)
        self.assertTrue(complete)

    def test_one_wrong_version_that_calls_itself_without_end(self):
        deep = subprocess.CompletedProcess([], 134, "", "uncaught exception: deep recursion was detected at 'interpreter'\n")
        lines, complete = self.report(lambda text: deep if ":= a * b" in text else self.AT_ITS_END)
        self.assertIn("    called itself without end: line 1: + → *, in := a + b", lines)
        self.assertTrue(complete)

    def says(self, number, message):
        """Lean at its end, with this message on every example that uses that copy."""
        def answer(text):
            lines = text.split("\n")
            return subprocess.CompletedProcess([], 1, "".join(
                f"Copies.lean:{k + 1}:0: error: {message}\n" for k, line in enumerate(lines)
                if line.startswith("#guard") and f"f{number}q" in line) + "that was the last line\n", "")
        return answer

    def test_one_wrong_version_that_meets_a_limit(self):
        lines, complete = self.report(self.says(1, "maximum recursion depth has been reached"))
        self.assertRegex(lines[0], r": 0 caught, \d+ not caught, 1 couldn't be judged$")
        self.assertRegex(lines[-1], "^    met one of Lean's own limits: line 1: ")
        self.assertTrue(complete)

    def test_an_example_that_meets_a_limit_on_the_definition_as_it_stands(self):
        lines, _ = self.report(self.says(0, "maximum recursion depth has been reached"))
        self.assertRegex(lines[0], "its examples can't use a copy")

    def test_the_last_message_on_a_line_counts_when_the_first_is_a_limit(self):
        end = "that was the last line\n"
        said = "Copies.lean:3:0: error: maximum recursion depth\nCopies.lean:3:0: error: Expression\nCopies.lean:3:0: error: Other\n"
        with unittest.mock.patch.object(wv.subprocess, "run", lambda *_, **__: subprocess.CompletedProcess([], 1, said + end, "")):
            lean = wv.Lean(wv.Examples("", wv.Definition("f", "", "", "", "", [("", [])], 1)), "math")
            self.assertEqual(lean.errors(""), {3: "Expression"})

    def test_lean_that_goes_down_on_every_wrong_version(self):
        def answer(text):
            return self.AT_ITS_END if "def f0q" in text else subprocess.CompletedProcess([], 137, "", "")
        lines, complete = self.report(answer)
        self.assertRegex(lines[0], r"1 examples, none of its \d+ wrong versions could be judged$")
        self.assertIn("    took Lean down (it ended with code 137): line 1: + → *, in := a + b", lines)
        self.assertFalse(complete)


class TheWholeRun(unittest.TestCase):
    """What the script says at the end, on a page of the library, with a stand-in for each definition's report."""

    def run_on(self, *arguments, report=lambda *_: wv.Report(["as it should be"], True)):
        with unittest.mock.patch.object(wv, "report", report), unittest.mock.patch("builtins.print") as printed:
            wv.main(list(arguments))
        return [call.args[0] for call in printed.call_args_list]

    def test_one_definition_or_all(self):
        self.assertEqual(self.run_on("0_7__SlopeIntercept", "lawMap"), ["as it should be"])
        self.assertGreater(len(self.run_on("Lean_0_7__SlopeIntercept.lean")), 1)

    def test_it_fails_when_not_everything_could_be_tried(self):
        with self.assertRaisesRegex(SystemExit, "Not everything could be tried"):
            self.run_on("0_7__SlopeIntercept", report=lambda *_: wv.Report(["too slow"], False))

    def test_it_fails_when_lean_cant_run(self):
        def cant(*_):
            raise wv.CantRun("no Lean here")
        with self.assertRaisesRegex(SystemExit, "no Lean here"):
            self.run_on("0_7__SlopeIntercept", report=cant)

    def test_a_name_or_a_page_it_doesnt_know(self):
        with self.assertRaisesRegex(SystemExit, "no definition with the name lawMop"):
            self.run_on("0_7__SlopeIntercept", "lawMap", "lawMop")
        with self.assertRaisesRegex(SystemExit, "Lean_0_7__Nothing.lean needs a file"):
            self.run_on("0_7__Nothing")


if __name__ == "__main__":
    unittest.main()
