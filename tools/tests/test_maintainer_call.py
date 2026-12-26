"""Tests of tools/maintainer_call.py, which says what in a change is the maintainer's to decide (docs/REVIEW.md).

Each test makes a small repo with two commits and asks the tool about the change between them. Nothing in this repo is changed.

    python3 -m unittest discover -s tools/tests
"""
import ast
import json
import os
import subprocess
import sys

from small_repo import REAL_TOOLS, SmallRepo

sys.path.insert(0, REAL_TOOLS)
import maintainer_call

LEAN = "lean-library/FusedAlgebra/Lean_0_1__Base.lean"
OTHER = "lean-library/FusedAlgebra/Lean_0_2__Other.lean"
RENAMES = "docs/naming/renames.tsv"
HEADER = "package\told\tnew\tdate\twhat it is\n"
REPEATS = "docs/naming/repeats.tsv"
DROPS = "dropped\tfrom\tstays\tin\tdate\twhat it says\n"
PROOFS = "id\tclaim\tform\tfile\tlean\n"
NOTHING = "Nothing here waits for the maintainer.\n"


class MaintainerCall(SmallRepo):
    TOOLS = ("maintainer_call.py", "names.py", "lean_packages.py")
    FILES = {
        LEAN: "namespace Circle\ntheorem one : 1 = 1 := rfl\ntheorem two : 2 = 2 := rfl\ndef three := 3\nend Circle\n",
        OTHER: "theorem four : 4 = 4 := rfl\n",
        "docs/AXIOMS.md": "Axiom 1. Lean: `one`, `Circle.one`, `one_more`.\n",
        "docs/claims.csv": "\ufeffid,claim\nC1,\"first, with a comma\"\nC2,second\n",
        "docs/TREE.tsv": "code\tstatus\n0.1\tS\n0.2\tO\n",
        "docs/supporting-claims.tsv": "id\tname\nK1\tone\nK2\ttwo\n",
        "docs/proof-index.tsv": "id\tstatement\nP1\tan \"open quote\nP2\ttwo\n",
        RENAMES: HEADER + "math\tCircle.zero\tCircle.two\tDec 1, 2026\tan older rename\n",
        REPEATS: DROPS,
        "docs/REVIEW.md": "How a change reaches main.\n",
        "VERSION": "1.0.0\n",
        "README.md": "A repo.\n",
        ".gitignore": "__pycache__/\nreview.json\n",
    }

    def setUp(self):
        super().setUp()
        self.git("init", "-q", "-b", "main")
        self.commit()
        self.git("branch", "before")

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args], cwd=self.root, check=True, capture_output=True)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "a change")

    def says(self):
        self.commit()
        code, said = self.run_tool("maintainer_call.py", "--base", "before")
        self.assertEqual(code, 0, said)
        return said

    def edit(self, path, old, new):
        text = self.read(path)
        self.assertIn(old, text)
        self.write(path, text.replace(old, new))

    def test_an_ordinary_change_does_not_wait(self):
        self.edit(LEAN, "end Circle", "theorem five : 5 = 5 := rfl\nend Circle")
        self.edit("docs/TREE.tsv", "0.2\tO", "0.2\tS\n0.3\tW")
        self.edit("README.md", "A repo", "A small repo")
        self.assertEqual(self.says(), NOTHING)

    def test_the_axioms_page_waits(self):
        self.edit("docs/AXIOMS.md", "Axiom 1.", "Axiom 1, reworded.")
        self.assertIn("what the axioms' page says", self.says())

    def test_a_deleted_axioms_page_waits(self):
        os.remove(os.path.join(self.root, "docs/AXIOMS.md"))
        self.assertIn("what the axioms' page says", self.says())

    def test_version_waits(self):
        self.write("VERSION", "1.0.1\n")
        self.assertIn("changes VERSION", self.says())

    def test_a_lost_fact_waits(self):
        self.edit(LEAN, "theorem two : 2 = 2 := rfl\n", "")
        self.assertIn("Lean facts (Circle.two)", self.says())

    def test_a_lost_file_waits(self):
        os.remove(os.path.join(self.root, OTHER))
        self.assertIn("Lean facts (four)", self.says())

    def test_a_fact_turned_into_a_comment_waits(self):
        self.edit(OTHER, "theorem four", "-- theorem four")
        self.assertIn("Lean facts (four)", self.says())

    def test_a_fact_inside_a_block_comment_waits(self):
        self.edit(OTHER, "theorem four : 4 = 4 := rfl\n", "/- out for now:\ntheorem four : 4 = 4 := rfl\n-/\n")
        self.assertIn("Lean facts (four)", self.says())

    def test_one_moved_fact_answers_for_one(self):
        # Two packages each have a fact of this name. Both lose it, and one copy turns up under topics/.
        physics = "lean-causal-composition/CausalComposition/Lean_3_1__Four.lean"
        self.write(physics, "theorem four : 4 = 4 := rfl\n")
        self.commit()
        self.git("branch", "-f", "before")
        self.write(OTHER, "")
        self.write(physics, "")
        self.write("topics/0__trunk/New.lean", "theorem four : 4 = 4 := rfl\n")
        self.assertIn("Lean facts (four)", self.says())

    def test_a_moved_fact_is_not_lost(self):
        self.write(OTHER, "")
        self.write("topics/0__trunk/Four.lean", "theorem four : 4 = 4 := rfl\n")
        self.assertEqual(self.says(), NOTHING)

    def test_a_removed_function_does_not_wait(self):
        self.edit(LEAN, "def three := 3\n", "")
        self.assertEqual(self.says(), NOTHING)

    def test_a_listed_rename_is_not_lost_and_not_a_rewording(self):
        self.edit(LEAN, "theorem one", "theorem one_equal_one")
        self.write("docs/AXIOMS.md", "Axiom 1. Lean: `one_equal_one`, `Circle.one_equal_one`, `one_more`.\n")
        self.write(RENAMES, HEADER + "math\tCircle.one\tCircle.one_equal_one\tDec 26, 2026\tone\n")
        self.assertEqual(self.says(), NOTHING)

    def test_a_rename_that_is_not_listed_waits(self):
        self.edit(LEAN, "theorem one", "theorem one_equal_one")
        self.assertIn("Lean facts (Circle.one)", self.says())

    def test_a_rename_to_a_fact_that_was_already_there_is_a_loss(self):
        self.edit(LEAN, "theorem two : 2 = 2 := rfl\n", "")
        self.write(RENAMES, HEADER + "math\tCircle.two\tCircle.one\tDec 26, 2026\tone\n")
        self.assertIn("Lean facts (Circle.two)", self.says())

    def test_two_facts_folded_into_one_is_a_loss(self):
        self.write(LEAN, "namespace Circle\ntheorem both : 1 = 1 ∧ 2 = 2 := ⟨rfl, rfl⟩\ndef three := 3\nend Circle\n")
        self.write(RENAMES, HEADER + "".join(f"math\tCircle.{n}\tCircle.both\tDec 26, 2026\tboth\n" for n in ("one", "two")))
        self.assertIn("Lean facts (Circle.two)", self.says())

    def test_an_older_row_excuses_nothing(self):
        self.edit(LEAN, "theorem two", "theorem zero")
        self.commit()
        self.git("branch", "-f", "before")
        self.edit(LEAN, "theorem zero", "theorem two")
        self.assertIn("Lean facts (Circle.zero)", self.says())

    def test_a_row_whose_old_name_was_no_fact_excuses_nothing(self):
        self.edit(LEAN, "end Circle", "theorem always : 5 = 5 := rfl\nend Circle")
        self.edit("docs/AXIOMS.md", "`one_more`", "`always`")
        self.write(RENAMES, HEADER + "math\tone_more\tCircle.always\tDec 26, 2026\tnever a fact\n")
        self.assertIn("what the axioms' page says", self.says())

    def test_a_row_whose_new_name_is_no_fact_excuses_nothing(self):
        self.edit(LEAN, "def three", "def always := 1\ndef three")
        self.write("docs/AXIOMS.md", "Axiom 1. Lean: `always`, `Circle.one`, `one_more`.\n")
        self.edit(LEAN, "theorem one", "def one")
        self.write(RENAMES, HEADER + "math\tCircle.one\tCircle.always\tDec 26, 2026\tnot a fact\n")
        self.assertIn("what the axioms' page says", self.says())

    def test_a_renamed_word_in_an_axiom_s_own_sentence_waits(self):
        self.write("docs/AXIOMS.md", "There is one zero. Lean: `one`.\n")
        self.commit()
        self.git("branch", "-f", "before")
        self.edit(LEAN, "theorem one", "theorem another")
        self.write("docs/AXIOMS.md", "There is another zero. Lean: `another`.\n")
        self.write(RENAMES, HEADER + "math\tCircle.one\tCircle.another\tDec 26, 2026\tone\n")
        self.assertIn("what the axioms' page says", self.says())

    def test_a_reworded_axiom_beside_a_rename_waits(self):
        self.edit(LEAN, "theorem one", "theorem one_equal_one")
        self.write("docs/AXIOMS.md", "Axiom 1, reworded. Lean: `one_equal_one`, `Circle.one_equal_one`, `one_more`.\n")
        self.write(RENAMES, HEADER + "math\tCircle.one\tCircle.one_equal_one\tDec 26, 2026\tone\n")
        self.assertIn("what the axioms' page says", self.says())

    def test_a_claim_or_a_page_taken_out_waits(self):
        self.edit("docs/claims.csv", "C2,second\n", "")
        self.edit("docs/TREE.tsv", "0.2\tO\n", "")
        said = self.says()
        self.assertIn("a claim out of docs/claims.csv (C2)", said)
        self.assertIn("a page out of docs/TREE.tsv (0.2)", said)

    def test_the_first_claim_counts_too(self):
        # The table opens with a byte order mark, which must not hide its first column.
        self.edit("docs/claims.csv", 'C1,"first, with a comma"\n', "")
        self.assertIn("(C1)", self.says())

    def test_every_table_counts(self):
        self.edit("docs/supporting-claims.tsv", "K2\ttwo\n", "")
        self.edit("docs/proof-index.tsv", "P2\ttwo\n", "")
        said = self.says()
        self.assertIn("a supporting claim out of docs/supporting-claims.tsv (K2)", said)
        self.assertIn("a proof out of docs/proof-index.tsv (P2)", said)

    def drop_two(self, dropped="Circle.two", file=LEAN, stays="four", stays_in=OTHER):
        """Take Circle.two out and name four as the fact that stays, or whatever the row should say."""
        self.edit(LEAN, "theorem two : 2 = 2 := rfl\n", "")
        self.write(REPEATS, DROPS + "\t".join((dropped, file, stays, stays_in, "Dec 26, 2026", "a number equals itself")) + "\n")

    def line(self, dropped="Circle.two", file=LEAN, stays="four", stays_in=OTHER):
        return f"Repeat: `{dropped}` in `{file}` is covered by `{stays}` in `{stays_in}`, assumptions included."

    def reviewed(self, *lines):
        """What the tool says once a review holds these lines."""
        self.commit()
        self.write("review.json", json.dumps(dict(body="\n".join(("Fable review: approve", "Read by claude-fable-0", *lines)))))
        code, said = self.run_tool("maintainer_call.py", "--base", "before", "--review", "review.json")
        self.assertEqual(code, 0, said)
        return said

    def test_a_repeat_that_the_review_confirms_goes(self):
        self.drop_two()
        for lines in ((self.line(),), ("", "- " + self.line() + "  \r", "The rest."), (self.line("other"), "", self.line(), "The rest.")):
            self.assertEqual(self.reviewed(*lines), NOTHING)

    def test_the_line_counts_only_at_the_top(self):
        self.drop_two()
        for above in ("What holds up.", "Not confirmed:", "```", "<!--", "<pre>", "> A quotation"):
            with self.subTest(above):
                self.assertIn("doesn't confirm (Circle.two)", self.reviewed(above, self.line()))

    def test_a_repeat_that_the_review_does_not_confirm_waits(self):
        self.drop_two()
        said = self.reviewed("All good.")
        self.assertIn("repeats that the review doesn't confirm (Circle.two)", said)
        self.assertIn("  " + self.line() + "\n", said)      # the line to write

    def test_only_the_exact_sentence_confirms(self):
        self.drop_two()
        for line in (self.line(stays="Circle.one", stays_in=LEAN), self.line(dropped="two"), self.line(file=OTHER), self.line(stays_in=LEAN),
                     self.line().replace(", assumptions included", ""), self.line() + " Nearly.", "Not so: " + self.line(), "> " + self.line(), "    " + self.line(),
                     self.line().replace(" is covered", "\nis covered"), "All\x0b" + self.line(), "All\u2028" + self.line(),
                     self.line().replace("is covered", "isn't covered"), self.line().lower()):
            with self.subTest(line):
                self.assertIn("doesn't confirm (Circle.two)", self.reviewed(line))

    def test_a_repeat_with_no_row_waits_whatever_the_review_says(self):
        self.edit(LEAN, "theorem two : 2 = 2 := rfl\n", "")
        self.assertIn("Lean facts (Circle.two)", self.reviewed(self.line()))

    def test_a_row_from_an_earlier_change_excuses_nothing(self):
        self.write(REPEATS, DROPS + f"Circle.two\t{LEAN}\tfour\t{OTHER}\tDec 1, 2026\tan older row\n")
        self.commit()
        self.git("branch", "-f", "before")
        self.edit(LEAN, "theorem two : 2 = 2 := rfl\n", "")
        self.assertIn("Lean facts (Circle.two)", self.reviewed(self.line()))

    def test_a_row_that_is_not_true_excuses_nothing(self):
        for row in (dict(stays="five"), dict(stays="Circle.three", stays_in=LEAN), dict(stays_in=LEAN), dict(stays="Circle.two", stays_in=LEAN),
                    dict(file=OTHER), dict(dropped="two")):
            with self.subTest(row):
                self.git("checkout", "-q", "-f", "-B", "main", "before")
                self.drop_two(**row)
                self.assertIn("Lean facts (Circle.two)", self.reviewed(self.line(**row)))

    def test_a_fact_that_comes_with_the_change_does_not_stay(self):
        self.edit(OTHER, "theorem four", "theorem five : 5 = 5 := rfl\ntheorem four")
        self.drop_two(stays="five")
        self.assertIn("Lean facts (Circle.two)", self.reviewed(self.line(stays="five")))

    def test_two_facts_that_each_name_the_other_both_wait(self):
        self.drop_two()
        self.write(OTHER, "")
        self.write(REPEATS, self.read(REPEATS) + f"four\t{OTHER}\tCircle.two\t{LEAN}\tDec 26, 2026\tthe other way round\n")
        self.assertIn("Lean facts (Circle.two, four)", self.reviewed(self.line(), self.line("four", OTHER, "Circle.two", LEAN)))

    def test_a_fact_that_main_dropped_meanwhile_does_not_stay(self):
        self.drop_two()
        self.commit()
        self.git("checkout", "-q", "before")
        self.write(OTHER, "")
        self.commit()
        self.git("checkout", "-q", "main")
        self.assertIn("Lean facts (Circle.two)", self.reviewed(self.line()))

    def meanwhile(self, path, text):
        """Commit the change, then write this file on main, which moved on after the branch began."""
        self.commit()
        self.git("checkout", "-q", "before")
        self.write(path, text)
        self.commit()
        self.git("checkout", "-q", "main")

    def test_a_fact_that_main_reworded_meanwhile_does_not_stay(self):
        # A new line above the fact can change what it says too, so any change of its file on main holds the change open.
        for text in ("theorem four (h : 0 = 0) : 4 = 4 := rfl\n", "variable (h : 0 = 0)\ninclude h\ntheorem four : 4 = 4 := rfl\n",
                     "private theorem four : 4 = 4 := rfl\n", "theorem four : 4 = 4 := by decide\n"):
            with self.subTest(text):
                self.git("checkout", "-q", "-f", "-B", "main", "before")
                self.git("branch", "-f", "start")
                self.drop_two()
                self.meanwhile(OTHER, text)
                self.assertIn("Lean facts (Circle.two)", self.reviewed(self.line()))
                self.git("branch", "-f", "before", "start")

    def test_other_changes_on_main_change_nothing(self):
        self.drop_two()
        self.meanwhile("lean-library/FusedAlgebra/Lean_0_3__New.lean", "theorem five : 5 = 5 := rfl\n")
        self.assertEqual(self.reviewed(self.line()), NOTHING)

    def test_a_kept_fact_that_the_change_moves_within_its_file_still_stays(self):
        self.drop_two()
        self.write(OTHER, "theorem five : 5 = 5 := rfl\n\ntheorem four : 4 = 4 := by decide\n")
        self.assertEqual(self.reviewed(self.line()), NOTHING)

    def test_a_fact_that_both_sides_added_did_not_stay(self):
        five = self.read(OTHER) + "theorem five : 5 = 5 := rfl\n"
        self.drop_two(stays="five")
        self.write(OTHER, five)
        self.meanwhile(OTHER, five)
        self.assertIn("Lean facts (Circle.two)", self.reviewed(self.line(stays="five")))

    def test_a_private_fact_does_not_stay(self):
        for mark in ("private ", "@[simp]\nprivate ", "@[four]\nprivate "):
            with self.subTest(mark):
                self.git("checkout", "-q", "-f", "main")
                self.write(LEAN, self.FILES[LEAN])
                self.write(REPEATS, DROPS)
                self.write(OTHER, mark + "theorem four : 4 = 4 := rfl\n")
                self.commit()
                self.git("branch", "-f", "before")
                self.drop_two()
                self.assertIn("Lean facts (Circle.two)", self.reviewed(self.line()))

    def test_where_the_fact_that_stays_may_be(self):
        physics, ported, topic = "lean-causal-composition/CausalComposition/P.lean", "lean-library-mathlib/FusedAlgebra/M.lean", "topics/0__trunk/T.lean"
        beside = "lean-library/FusedAlgebraTest/Lean_0_2__Other.lean"
        for path in (physics, ported, topic, beside):
            self.write(path, "theorem four : 4 = 4 := rfl\ntheorem two : 2 = 2 := rfl\n")
        self.commit()
        self.git("branch", "-f", "before")
        for file, stays_in, goes in ((physics, OTHER, True), (topic, OTHER, True), (topic, physics, True), (ported, ported, True), (ported, OTHER, False),
                                     (LEAN, physics, False), (LEAN, ported, False), (LEAN, topic, False), (LEAN, beside, False),
                                     (topic, ported, False), (topic, topic, False)):
            with self.subTest(file=file, stays_in=stays_in):
                self.git("checkout", "-q", "-f", "-B", "main", "before")
                dropped = "Circle.two" if file == LEAN else "two"
                self.edit(file, "theorem two : 2 = 2 := rfl\n", "")
                self.write(REPEATS, DROPS + f"{dropped}\t{file}\tfour\t{stays_in}\tDec 26, 2026\tx\n")
                said = self.reviewed(self.line(dropped, file, "four", stays_in))
                self.assertEqual(said, NOTHING) if goes else self.assertIn(f"Lean facts ({dropped})", said)

    def test_two_lost_facts_of_one_name_need_a_row_each(self):
        first, second = "topics/0__trunk/First.lean", "topics/0__trunk/Second.lean"
        for path in (first, second):
            self.write(path, "theorem two : 2 = 2 := rfl\n")
        self.commit()
        self.git("branch", "-f", "before")
        self.write(first, "")
        self.write(second, "")
        row = f"two\t{first}\tfour\t{OTHER}\tDec 26, 2026\t"
        self.write(REPEATS, DROPS + row + "x\n" + row + "the same again\n")
        self.assertIn("Lean facts (two)", self.reviewed(self.line("two", first), self.line("two", second)))
        self.write(REPEATS, DROPS + row + "x\n" + row.replace(first, second) + "x\n")
        self.assertEqual(self.reviewed(self.line("two", first), self.line("two", second)), NOTHING)
        self.write(second, "theorem two : 2 = 2 := rfl\n")      # this one is still there, so its row answers for nothing
        self.write(REPEATS, DROPS + row.replace(first, second) + "x\n")
        self.assertIn("Lean facts (two)", self.reviewed(self.line("two", second)))

    def test_one_row_answers_for_one_fact(self):
        self.edit(LEAN, "theorem one : 1 = 1 := rfl\n", "")
        self.drop_two()
        self.assertIn("Lean facts (Circle.one)", self.reviewed(self.line()))

    def test_a_confirmed_repeat_excuses_nothing_else(self):
        self.drop_two()
        self.write("VERSION", "1.0.1\n")
        self.edit("docs/claims.csv", "C2,second\n", "")
        self.edit("docs/AXIOMS.md", "Axiom 1.", "Axiom 1, reworded.")
        said = self.reviewed(self.line())
        for why in ("what the axioms' page says", "changes VERSION", "a claim out of"):
            self.assertIn(why, said)
        self.assertNotIn("Lean facts", said)

    def index(self, *rows):
        self.write("docs/proof-index.tsv", PROOFS + "".join("\t".join(r) + "\n" for r in rows))

    def index_row_goes(self, row, *left):
        """Drop Circle.two with its repeat confirmed, and take this index row out beside it."""
        self.git("checkout", "-q", "-f", "-B", "main", "before")
        self.index(row, *left)
        self.commit()
        self.git("branch", "-f", "before")
        self.drop_two()
        self.index(*left)
        return self.reviewed(self.line())

    def test_a_proof_index_row_goes_with_its_repeat(self):
        for stays in (("P2", "K1", "lean", OTHER, "four"), ("P2", "K1", "both", f"{OTHER}; topics/README.md", "three, four")):
            with self.subTest(stays):
                self.assertEqual(self.index_row_goes(("P1", "K1", "lean", LEAN, "two"), stays), NOTHING)

    def test_a_proof_index_row_waits_unless_the_kept_row_is_here_and_on_main(self):
        row, stays = ("P1", "K1", "lean", LEAN, "two"), ("P2", "K1", "lean", OTHER, "four")
        for before, after, on_main in (((row,), (stays,), (row,)), ((row, stays), (), (row, stays)), ((row, stays), (stays,), (row,))):
            with self.subTest(before=before, after=after, on_main=on_main):
                self.git("checkout", "-q", "-f", "-B", "main", "before")
                self.index(*before)
                self.commit()
                self.git("branch", "-f", "before")
                self.drop_two()
                self.index(*after)
                table = self.read("docs/proof-index.tsv")
                self.index(*on_main)
                there = self.read("docs/proof-index.tsv")
                self.write("docs/proof-index.tsv", table)
                self.meanwhile("docs/proof-index.tsv", there)
                self.assertIn("P1", self.reviewed(self.line()))

    def test_a_proof_index_name_that_fits_two_facts_waits(self):
        self.edit(LEAN, "end Circle", "theorem Other.two : 2 = 2 := rfl\nend Circle")
        self.commit()
        self.git("branch", "-f", "before")
        self.assertIn("(P1)", self.index_row_goes(("P1", "K1", "lean", LEAN, "two"), ("P2", "K1", "lean", OTHER, "four")))

    def test_a_proof_index_row_that_says_more_waits(self):
        stays = ("P2", "K1", "lean", OTHER, "four")
        for row, left in ((("P1", "K1", "lean", LEAN, "two, one"), stays),            # it names a fact that is still there
                          (("P1", "K1", "lean", LEAN, "two, gone"), stays),           # and one that never was
                          (("P1", "K1", "lean", LEAN, "wo"), stays),
                          (("P1", "K1", "lean", LEAN, ""), stays),
                          (("P1", "K1", "lean", LEAN + "; topics/README.md", "two"), stays),
                          (("P1", "K1", "lean", OTHER, "two"), stays),
                          (("P1", "K1", "both", LEAN, "two"), stays),                 # a proof on a page goes with it
                          (("P1", "K2", "lean", LEAN, "two"), stays),                 # no row is left for its claim
                          (("P1", "K1", "lean", LEAN, "two"), ("P2", "K1", "lean", OTHER, "five")),
                          (("P1", "K1", "lean", LEAN, "two"), ("P2", "K1", "lean", OTHER + ".old", "four")),
                          (("P1", "K1", "lean", LEAN, "two"), ("P2", "K1", "lean", LEAN, "four"))):
            with self.subTest(row=row, left=left):
                self.assertIn("a proof out of docs/proof-index.tsv (P1)", self.index_row_goes(row, left))

    def test_a_proof_index_row_waits_while_its_repeat_does(self):
        self.index(("P1", "K1", "lean", LEAN, "two"), ("P2", "K1", "lean", OTHER, "four"))
        self.commit()
        self.git("branch", "-f", "before")
        self.drop_two()
        self.index(("P2", "K1", "lean", OTHER, "four"))
        said = self.reviewed("All good.")
        self.assertIn("doesn't confirm (Circle.two)", said)
        self.assertIn("(P1)", said)

    def test_a_moved_version_waits(self):
        self.git("mv", "VERSION", "OLD-VERSION")
        self.assertIn("changes VERSION", self.says())

    def test_everything_the_merge_script_runs_is_on_the_path(self):
        seen, todo = set(), ["auto_merge"]
        while todo:
            name = todo.pop()
            path = os.path.join(REAL_TOOLS, name + ".py")
            if name in seen or not os.path.exists(path):
                continue
            seen.add(name)
            with open(path, encoding="utf-8") as f:
                for node in ast.parse(f.read()).body:       # what is imported as the file loads
                    if isinstance(node, ast.Import):
                        todo += [a.name for a in node.names]
                    elif isinstance(node, ast.ImportFrom):
                        todo.append(node.module)
        self.assertEqual(seen, {"auto_merge", "maintainer_call", "names", "lean_packages"})
        for name in seen:
            self.assertIn(f"tools/{name}.py", maintainer_call.MERGE_PATH)

    def test_a_file_that_would_stand_in_for_a_module_waits(self):
        for path in ("tools/json.py", "tools/subprocess/__init__.py", "tools/names/__init__.py", "tools/lean_packages.abi3.so",
                     "tools/__pycache__/names.cpython-313.pyc"):
            self.assertTrue(maintainer_call.on_merge_path(path), path)
        for path in ("tools/new_tool.py", "tools/tests/json_file.py", "topics/json.py", "tools/checks_slow.txt"):
            self.assertFalse(maintainer_call.on_merge_path(path), path)

    def test_the_path_to_main_waits(self):
        # Written out, so that taking one off the script's own list is seen.
        for path in ("docs/REVIEW.md", "docs/GOVERNANCE.md", ".github/workflows/new.yml", ".github/pull_request_template.md",
                     "tools/auto_merge.py", "tools/maintainer_call.py", "tools/names.py", "tools/lean_packages.py", "tools/json.py",
                     "tools/tests/test_auto_merge.py", "tools/tests/test_maintainer_call.py", "tools/tests/small_repo.py"):
            with self.subTest(path):
                self.git("checkout", "-q", "-f", "-B", "main", "before")
                before = self.read(path) if self.exists(path) else ""
                self.write(path, before + "# more\n")
                self.assertIn(f"reviewed or merged ({path})", self.says())

    def test_what_main_did_meanwhile_is_not_this_change(self):
        self.edit("README.md", "A repo", "A small repo")
        self.commit()
        self.git("checkout", "-q", "before")
        self.write("VERSION", "1.0.1\n")
        self.commit()
        self.git("checkout", "-q", "main")
        code, said = self.run_tool("maintainer_call.py", "--base", "before")
        self.assertEqual((code, said), (0, NOTHING))
