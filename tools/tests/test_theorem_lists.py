"""Tests of tools/theorem_lists.py, which lists every theorem beside the first words of its doc comment.

A theorem's words are looked up by its full name, since two namespaces in one file may use one last name. How tests work
here: docs/TESTS.md.

    python3 -m unittest discover -s tools/tests
"""
import sys
import unittest

from small_repo import REAL_TOOLS, SmallRepo

sys.path.insert(0, REAL_TOOLS)
import theorem_lists as tl


class DocComments(unittest.TestCase):
    def test_one_last_name_in_two_namespaces(self):
        text = """namespace Shapes
namespace Circle
/-- Two circles are equal. -/
theorem ext : True := trivial
end Circle

namespace Square
/-- Two squares are equal. -/
@[simp] theorem ext : True := trivial
theorem side : True := trivial
end Square

/-- Outside both. -/
theorem ext : True := trivial
end Shapes
"""
        self.assertEqual(tl.doc_comments(text), {"Shapes.Circle.ext": "Two circles are equal.",
                                                 "Shapes.Square.ext": "Two squares are equal.", "Shapes.ext": "Outside both."})

    def test_a_dotted_name_and_a_name_from_the_root(self):
        text = """namespace Shapes
/-- Written with a dot. -/
theorem Circle.ext : True := trivial
/-- Meant for another
place. -/
theorem _root_.Moves.close : True := trivial
end Shapes
"""
        self.assertEqual(tl.doc_comments(text), {"Shapes.Circle.ext": "Written with a dot.", "Moves.close": "Meant for another place."})

    def test_sections_are_not_part_of_a_name(self):
        text = """namespace Shapes
section Finite
/-- In a section. -/
theorem count : True := trivial
end Finite
section
/-- In one with no name. -/
theorem size : True := trivial
end
end Shapes
/-- After the end. -/
theorem last : True := trivial
"""
        self.assertEqual(sorted(tl.doc_comments(text)), ["Shapes.count", "Shapes.size", "last"])

    def test_a_comment_opens_no_namespace(self):
        text = """/- A comment, with /- another inside -/ and this line:
namespace Prose
-/
-- namespace Line
namespace Shapes
def quoted := "a string, and this line:
namespace Quoted
"
/-- Words with "a quote" in them.
end of the line -/
theorem count : True := trivial
end Shapes
"""
        self.assertEqual(tl.doc_comments(text), {"Shapes.count": 'Words with "a quote" in them. end of the line'})

    def test_a_lone_quote_mark_hides_nothing(self):
        for quote in ('/- five inches, 5" -/', '-- five inches, 5"', "def mark := '\"'"):
            text = f"""namespace Shapes
{quote}
namespace Circle
/-- Two circles are equal. -/
theorem ext : True := trivial
end Circle
/-- "Quoted" words. -/
theorem size : True := trivial
end Shapes
"""
            self.assertEqual(tl.doc_comments(text), {"Shapes.Circle.ext": "Two circles are equal.", "Shapes.size": '"Quoted" words.'}, quote)

    def test_every_end_closes_its_own(self):
        for opened in ("mutual", "section", "noncomputable section", "public section"):
            text = f"""namespace Shapes
{opened}
/-- Inside. -/
theorem inner : True := trivial
end
/-- After it. -/
theorem outer : True := trivial
  namespace Circle
/-- In a namespace that is set in. -/
theorem ext : True := trivial
  end Circle
end Shapes
"""
            self.assertEqual(sorted(tl.doc_comments(text)), ["Shapes.Circle.ext", "Shapes.inner", "Shapes.outer"], opened)

    def test_words_and_attributes_in_front(self):
        text = """/-- Two attributes. -/
@[simp] @[ext]
theorem one : True := trivial
/-- With a word in front. -/
protected theorem two : True := trivial
/-- A definition isn't a theorem. -/
def three := 3
theorem four : True := trivial
"""
        self.assertEqual(tl.doc_comments(text), {"one": "Two attributes.", "two": "With a word in front."})

    def test_a_field_with_its_own_comment(self):
        text = """namespace Shapes
/-- A ring of clocks. -/
structure Ring where
  /-- How many there are. -/
  size : Nat
  /-- There is one at least. -/
  size_pos : 0 < size
  closes : True
  /-- Told by both. -/
  (near far : True)
/-- Not a field. -/
theorem closes : True := trivial
end Shapes
"""
        self.assertEqual(tl.doc_comments(text), {
            "Shapes.Ring.size": "How many there are.", "Shapes.Ring.size_pos": "There is one at least.",
            "Shapes.Ring.near": "Told by both.", "Shapes.Ring.far": "Told by both.", "Shapes.closes": "Not a field."})


class TheListIsChecked(SmallRepo):
    TOOLS = ("theorem_lists.py", "lean_packages.py", "names.py")
    FILES = {
        "lean-library/FusedAlgebra/Topics/Lean_1_1__Shapes.lean":
            "namespace Circle\n/-- Two circles are equal. -/\ntheorem ext : True := trivial\nend Circle\n"
            "namespace Square\n/-- Two squares are equal. -/\ntheorem ext : True := trivial\nend Square\n",
        "lean-library/build/theorems.tsv":
            "FusedAlgebra.Topics.Lean_1_1__Shapes\tCircle.ext\t\nFusedAlgebra.Topics.Lean_1_1__Shapes\tSquare.ext\t\n",
        "lean-causal-composition/CausalComposition/Topics/Lean_4_1__Orbits.lean": "theorem closed : True := trivial\n",
        "lean-causal-composition/build/theorems.tsv": "CausalComposition.Topics.Lean_4_1__Orbits\tclosed\t\n",
    }
    LIST = "lean-library/THEOREMS.md"

    def test_a_namesakes_words_are_caught(self):
        self.run_tool("theorem_lists.py")
        self.assertIn("- `Circle.ext`: Two circles are equal.\n- `Square.ext`: Two squares are equal.\n", self.read(self.LIST))
        self.assertEqual(self.run_tool("theorem_lists.py", "--check")[0], 0)
        self.write(self.LIST, self.read(self.LIST).replace("Two circles", "Two squares"))
        code, said = self.run_tool("theorem_lists.py", "--check")
        self.assertEqual(code, 1)
        self.assertIn("lean-library/THEOREMS.md is stale", said)


if __name__ == "__main__":
    unittest.main()
