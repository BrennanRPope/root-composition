"""Tests of tools/theorem_lists.py, which lists every theorem beside the first words of its doc comment.

A theorem's words are looked up by its full name, since two namespaces in one file may use one last name. How tests work
here: docs/TESTS.md.

    python3 -m unittest discover -s tools/tests
"""
import sys
import unittest

from small_repo import REAL_TOOLS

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
/-- Words with "a quote" in them.
end of the line -/
theorem count : True := trivial
end Shapes
"""
        self.assertEqual(tl.doc_comments(text), {"Shapes.count": 'Words with "a quote" in them. end of the line'})


if __name__ == "__main__":
    unittest.main()
