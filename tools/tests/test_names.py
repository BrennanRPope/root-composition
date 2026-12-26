"""Tests of tools/names.py, the check behind the naming rule (docs/NAMING-RULE.md).

Most tests read a few lines of made-up Lean, ask the rule about them and expect one particular reason. The last class runs
the whole script on a small made-up repo in a temporary folder. Nothing in this repo is changed.

    python3 -m unittest discover -s tools/tests
"""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOLS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, TOOLS)
import names

LISTED = "lean-library/FusedAlgebra/Listed.lean"


class NamingRule(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rule = names.Rule()
        cls.rule.words = {"sum", "over", "range", "two", "by", "matrix", "slope", "of", "composition", "something", "equal",
                          "slopes", "pair", "positive", "holds", "at", "one", "property", "above", "yield", "even", "lift", "a"}
        cls.rule.retired = {"lift": "slope"}
        cls.rule.listed = {(LISTED, "slope_of_composition"), (LISTED, "slope")}
        cls.rule.listed_names = {"slope_of_composition", "slope"}
        cls.rule.moves = {"yield_equal_slopes", "equal"}

    def reasons(self, lean, file="A.lean", side="math"):
        rows = names.read(names.plain(lean), side, file)
        self.rule.tests = names.tests(rows)
        return [w for d in rows for w in (self.rule.name(d), self.rule.variables(d)) if w]

    def good(self, lean, **kw):
        self.assertEqual(self.reasons(lean, **kw), [], lean)

    def bad(self, lean, why, **kw):
        """Exactly one thing is wrong, and it is this one."""
        found = self.reasons(lean, **kw)
        self.assertEqual(len(found), 1, (lean, found))
        self.assertIn(why, found[0])

    def test_what_is_built_has_whole_words(self):
        self.good("def sumOverRange (f : Nat → R) : Nat → R := g\nstructure TwoByTwoMatrix where\n  slope : R\n")
        self.bad("def rsum (f : Nat → R) : Nat → R := g\n", "not on docs/naming/words.txt")
        self.bad("structure M2 where\n  slope : R\n", "not on docs/naming/words.txt")
        self.bad("def sum_over_range (n : Nat) : Nat := n\n", "underscores")

    def test_a_field_has_whole_words(self):
        self.good("structure Pair where\n  slope : R\n  slope_pos : 0 < slope\n")
        self.bad("structure Pair where\n  slp : R\n", "'slp' is not on docs/naming/words.txt")
        self.bad("structure Pair where\n  slp_pos : R\n", "'slp' is neither a word nor a piece")
        self.bad("structure Pair where\n  Slope : R\n", "a field starts with a small letter")
        self.good("structure Pair where\n  Range : Type\n  property : R → Prop\n")

    def test_a_field_after_an_attribute_and_a_fields_own_hypotheses(self):
        self.bad("structure Pair where\n  @[simp] slp : R\n", "'slp' is not on")
        self.bad("structure Pair where\n  slope (h : 0 < 1) : R\n", "needs words")
        self.good("structure Pair where\n  slope (positive : 0 < 1) (x : R) : R\n")

    def test_a_constructor_is_not_a_field(self):
        self.assertEqual(self.full_names("structure Pair where\n  mk ::\n  slope : R\n"), ["Pair", "Pair.slope"])

    def test_a_named_instance_has_whole_words(self):
        self.good("instance instPairSum : Add Pair := p\n")
        self.bad("instance instPairAlg : Add Pair := p\n", "'alg' is not on")
        self.bad("instance pairSum : Add Pair := p\n", "opens with inst")
        self.bad("instance (priority := low) pairSum : Add Pair := p\n", "opens with inst")

    def test_upper_and_lower_case(self):
        self.good("def PairSlope (n : Nat) : Prop := p\ndef Matrix : Type := p\n")
        self.bad("def SumOverRange (n : Nat) : Nat := n\n", "starts with a small letter")
        self.bad("def slopeAbove (n : Nat) : Prop := p\n", "starts with a capital")
        self.bad("structure twoByTwoMatrix where\n", "a structure starts with a capital")

    def test_the_operation_keeps_its_two_short_names(self):
        self.good("def circK (k a b : R) : R := a\ndef circ (a b : R) : R := a\ndef circOverRange (n : Nat) : R := 0\n")
        self.bad("def circN (n : Nat) : R := 0\n", "'n' is not on")

    def test_an_operation_on_a_new_type_keeps_its_standard_name(self):
        self.good("def Pair.mul (x y : Pair) : Pair := x\n")

    def test_a_retired_word_is_refused(self):
        self.bad("def liftOverRange (n : Nat) : R := 0\n", "'lift' is retired, use 'slope'")

    def test_a_prime_mark_is_refused(self):
        self.bad("theorem circ_comm' (x y : N) : circ x y = circ y x := p\n", "prime mark")

    def test_a_small_fact_spells_its_statement(self):
        self.good("theorem circK_neg_one_one_sub (x y : R) : circK (-1) (1 - x) (1 - y) = 1 - x * y := p\n")
        self.good("theorem circ_eq_add_add_mul (x y : N) : x ◯ y = x + y + x * y := p\n")
        self.good("theorem slope_circK (k a b : R) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := p\n")
        self.bad("theorem two_slopes (x y : N) : x + y = y + x := p\n", "'slopes' is neither a piece")
        self.bad("theorem circ_comm (x y : N) : x + y = y + x := p\n", "'circ' is neither a piece")

    def test_a_value_does_not_lend_its_name_to_a_fact(self):
        self.good("theorem comm_of_holds (holds : 0 < 1) : 1 = 1 := p\n")
        self.bad("theorem comm_of_val (val : Nat) : 1 = 1 := p\n", "'val' is neither a piece")

    def test_a_listed_fact_is_a_sentence(self):
        self.good("theorem slope_of_composition (k a : R) : k = k := p\n", file=LISTED)
        self.bad("theorem slope_of_composition (k a : R) : k = k := p\n", "neither a piece")
        self.bad("theorem slope (k a : R) : k = k := p\n", "needs a sentence", file=LISTED)

    def test_the_mathlib_copy_may_use_the_listed_name(self):
        self.good("theorem slope_of_composition (k a : R) : k = k := p\n", side="mathlib")

    def test_only_a_listed_move_opens_like_one(self):
        self.good("theorem yield_equal_slopes (k : R) : k = k := p\ntheorem equal (k : R) : k = k := p\n")
        self.bad("theorem yield_something_equal (k : R) : k = k := p\n", "not on the move list")

    def test_a_hypothesis_has_words(self):
        self.good("theorem add_pos (x : R) (positive : 0 < x) (_ : x = x) : 0 < x + x := p\n")
        self.good("theorem add_pos (f : Nat → R) (x : R) : 0 < x + x := p\n")
        for binder in ("(h : 0 < x)", "(hx : 0 < x)", "(hpos : 0 < x)", "(hx' : (0 < x))", "{S : R → Prop}", "(h : IsUnit x)", "(ih : Even x)", "(a : 0 < x)"):
            self.bad(f"theorem add_pos (x : R) {binder} : 0 < x + x := p\n", "needs words")

    def test_a_hypothesis_that_uses_the_repos_own_test(self):
        self.bad("def Above (x : R) : Prop := p\ntheorem add_pos (x : R) (h : Above x) : 0 < x + x := p\n", "needs words")

    def test_k_is_the_dial(self):
        self.good("theorem circK_comm (k a b : Nat) : circK k a b = circK k b a := p\n")
        self.bad("theorem add_comm (k n : Nat) : k + n = n + k := p\n", "'k' is the dial")

    def full_names(self, lean):
        return [d["full"] for d in names.read(names.plain(lean), "math", "A.lean")]

    def test_comments_strings_and_scopes(self):
        self.assertEqual(self.full_names('/- theorem gone : x /- in -/ still -/\nnamespace A.B\nsection Named\n-- theorem no : x\n'
                                         'def s := "theorem no : x"\nend Named\ntheorem yes : 1 = 1 := p\nend A.B\ntheorem last : 1 = 1 := p\n'),
                         ["A.B.s", "A.B.yes", "last"])
        self.assertEqual(self.full_names("namespace A\nsection Named\ndef inside := 1\nend Named\nend A\n"), ["A.inside"])

    def test_what_may_stand_before_a_declaration(self):
        self.assertEqual(self.full_names("@[simp] @[inline] def a := 1\nnonrec theorem b : 1 = 1 := p\nopen Nat in theorem c : 1 = 1 := p\n"),
                         ["a", "b", "c"])
        self.assertEqual(self.full_names("theorem\n  a : 1 = 1 := p\npublic def b := 1\n@[expose] public meta def c := 1\n"
                                         "@[implemented_by foo [x]] def d := 1\ninstance (priority := (low + 1)) e : A := p\n"),
                         ["a", "b", "c", "d", "e"])
        self.assertEqual(self.full_names("class abbrev Two := A\nnamespace A\ndef _root_.B.d := 1\nend A\n"), ["Two", "B.d"])

    def test_the_shipped_lists(self):
        rule = names.Rule()
        self.assertFalse(set(rule.retired) & rule.words, "a retired word is still on words.txt")
        self.assertFalse(names.OPERATION & rule.words)
        with open(os.path.join(names.NAMING, "words.txt"), encoding="utf-8") as f:
            words = [ln.strip() for ln in f if not ln.startswith("#")]
        self.assertEqual(words, sorted(set(words)), "words.txt is in order, each word once")


BASE = "lean-library/FusedAlgebra/Base.lean"
OLD = "lean-library/tools/old_names.txt"
REPO = {
    BASE: "def rsum (n : Nat) : Nat := n\ndef sumOverRange (n : Nat) : Nat := n\n",
    OLD: "rsum name\n",
    "lean-causal-composition/CausalComposition/Uses.lean": "",
    "lean-library/FusedAlgebraTest/Base.lean": "#guard sumOverRange 1 = 1\n",
    "lean-library-mathlib/Edition.lean": "",
    "docs/proof-index.tsv": "file\tlean\n",
    "docs/naming/words.txt": "over\nrange\nsum\n",
    "docs/naming/retired.tsv": "word\tuse\twhy\n",
    "docs/naming/pieces.tsv": "piece\tstands for\neq\t=\n",
    "docs/naming/renames.tsv": "package\told\tnew\tdate\twhat it is\n",
    "tools/move_counts.py": "def register():\n    return []\n",
}


class WholeScript(unittest.TestCase):
    def setUp(self):
        self.root = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.root)
        for rel, text in REPO.items():
            self.write(rel, text)
        for tool in ("names.py", "lean_packages.py"):
            shutil.copy(os.path.join(TOOLS, tool), os.path.join(self.root, "tools", tool))

    def write(self, rel, text):
        path = os.path.join(self.root, rel)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(text)

    def old_names(self, rel=OLD):
        with open(os.path.join(self.root, rel), encoding="utf-8") as f:
            return [ln.strip() for ln in f if not ln.startswith("#")]

    def run_tool(self, *args):
        r = subprocess.run([sys.executable, "tools/names.py", *args], cwd=self.root, capture_output=True, text=True)
        return r.returncode, r.stdout + r.stderr

    def fails(self, why, *args):
        code, said = self.run_tool("--check", *args)
        self.assertEqual(code, 1, said)
        self.assertIn(why, said)

    def commit(self):
        for args in (["init", "-q"], ["add", "."], ["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "start"]):
            subprocess.run(["git", *args], cwd=self.root, check=True, capture_output=True)

    def test_a_repo_in_order_passes(self):
        self.assertEqual(self.run_tool("--check")[0], 0)

    def test_a_new_bad_name_fails(self):
        self.write(BASE, REPO[BASE] + "def rsumTwo (n : Nat) : Nat := n\n")
        self.fails("rsumTwo: ")

    def test_every_lean_file_of_every_package_is_read(self):
        for rel in ("lean-library/FusedAlgebraTest/New.lean", "lean-library/New.lean", "lean-causal-composition/New.lean",
                    "lean-causal-composition/CausalComposition/New.lean", "lean-library-mathlib/Deep/New.lean"):
            self.write(rel, "def rsumTwo (n : Nat) : Nat := n\n")
            self.fails(f"{rel}:1 rsumTwo: ")
            os.remove(os.path.join(self.root, rel))
        self.write("lean-library/FusedAlgebra/build/New.lean", "def rsumTwo (n : Nat) : Nat := n\n")
        self.fails("rsumTwo: ")
        shutil.rmtree(os.path.join(self.root, "lean-library/FusedAlgebra/build"))
        self.write("lean-library/build/New.lean", "def rsumTwo (n : Nat) : Nat := n\n")
        self.assertEqual(self.run_tool("--check")[0], 0)

    def test_a_name_in_a_comment_is_not_read(self):
        self.write(BASE, REPO[BASE] + "/-\ndef rsumTwo (n : Nat) : Nat := n\n-/\n")
        self.assertEqual(self.run_tool("--check")[0], 0)

    def test_check_changes_no_file(self):
        self.write(BASE, "def sumOverRange (n : Nat) : Nat := n\n")
        self.fails("finished or gone")
        self.assertEqual(self.old_names(), ["rsum name"])

    def test_a_finished_name_has_to_come_off_the_list(self):
        self.write(BASE, "def sumOverRange (n : Nat) : Nat := n\n")
        self.fails("finished or gone")
        self.assertEqual(self.run_tool()[0], 0)
        self.assertEqual(self.old_names(), [])
        self.assertEqual(self.run_tool("--check")[0], 0)

    def test_a_name_put_on_the_list_by_hand_fails(self):
        self.commit()
        self.write(BASE, REPO[BASE] + "def rsumTwo (n : Nat) : Nat := n\n")
        self.write(OLD, "rsum name\nrsumTwo name\n")
        self.assertEqual(self.run_tool("--check")[0], 0)
        self.fails("rsumTwo was not on this list before", "--base", "HEAD")

    def test_a_stricter_check_may_list_what_was_there_already(self):
        """The base has these two facts and no line for them, as if the check of its day let them through."""
        lean = "theorem eq (h : 1 = 1) : 1 = 1 := p\ntheorem two (positive : 1 = 1) : 1 = 1 := p\n"
        words = REPO["docs/naming/words.txt"] + "positive\n"
        self.write("docs/naming/words.txt", words)
        self.write(BASE, REPO[BASE] + lean)
        self.commit()
        self.write(OLD, "eq variables\nrsum name\ntwo name\n")
        self.assertEqual(self.run_tool("--check", "--base", "HEAD")[0], 0)
        self.write(BASE, REPO[BASE] + lean.replace("positive", "h"))           # an old name, but a hypothesis made worse now
        self.write(OLD, "eq variables\nrsum name\ntwo name+variables\n")
        self.fails("two was not on this list before", "--base", "HEAD")

    def test_the_base_is_judged_by_its_own_tests(self):
        """The hypothesis h is one only since this change made Range a test, so the old name was fine before."""
        lean = "def Range (n : Nat) : {} := p\ntheorem eq (h : Range 1) : 1 = 1 := p\n"
        self.write(BASE, lean.format("Type"))
        self.write(OLD, "")
        self.commit()
        self.write(BASE, lean.format("Prop"))
        self.write(OLD, "eq variables\n")
        self.assertEqual(self.run_tool("--check")[0], 0)
        self.fails("eq was not on this list before", "--base", "HEAD")

    def test_one_name_in_two_files_of_a_package_fails(self):
        self.write("lean-library/FusedAlgebraTest/New.lean", "structure Range where\n  sum : Nat\n")
        self.write("lean-library/New.lean", "structure Range where\n  sum : Nat\n")
        self.fails("\n1 things to put right")                       # said once, not again for each field
        os.remove(os.path.join(self.root, "lean-library/New.lean"))
        self.write("lean-library/FusedAlgebraTest/New.lean", "def rsum (rsm : Nat) : Nat := rsm\n")
        self.fails("already declares this name")
        os.remove(os.path.join(self.root, "lean-library/FusedAlgebraTest/New.lean"))
        self.write("lean-causal-composition/New.lean", REPO[BASE].splitlines()[1] + "\n")
        self.assertEqual(self.run_tool("--check")[0], 0)

    def test_a_line_widened_by_hand_fails(self):
        lean = "theorem two ({} : 1 = 1) : 1 = 1 := p\n"
        self.write("docs/naming/words.txt", REPO["docs/naming/words.txt"] + "positive\n")
        self.write(BASE, lean.format("positive"))
        self.write(OLD, "two name\n")
        self.commit()
        self.write(BASE, lean.format("h"))
        self.write(OLD, "two name+variables\n")
        self.assertEqual(self.run_tool("--check")[0], 0)
        self.fails("two was not on this list before", "--base", "HEAD")

    def test_a_base_that_git_does_not_know_fails(self):
        self.commit()
        self.fails("no such commit", "--base", "nosuchref")
        self.fails("needs a git commit", "--base")

    def test_a_base_from_before_the_lists_is_skipped(self):
        os.remove(os.path.join(self.root, OLD))
        self.commit()
        self.write(OLD, "rsum name\n")
        self.assertEqual(self.run_tool("--check", "--base", "HEAD")[0], 0)

    def rename(self, old, new):
        self.write("docs/naming/renames.tsv", REPO["docs/naming/renames.tsv"] + f"math\t{old}\t{new}\tDec 25, 2026\tx\n")

    def test_an_old_bad_name_cannot_become_a_new_bad_name(self):
        self.commit()
        self.write(BASE, REPO[BASE].replace("rsum", "rsumTwo"))
        self.rename("rsum", "rsumTwo")
        code, said = self.run_tool()
        self.assertEqual(code, 1, said)
        self.assertIn("rsumTwo: ", said)
        self.assertEqual(self.old_names(), [])
        self.fails("rsumTwo: ", "--base", "HEAD")
        self.write(OLD, "rsumTwo name\n")
        self.fails("rsumTwo was not on this list before", "--base", "HEAD")

    def test_a_renamed_name_keeps_its_old_variables_let_through(self):
        self.write(BASE, "theorem two (h : 1 = 1) : 1 = 1 := p\n")
        self.write(OLD, "two name+variables\n")
        self.commit()
        self.write(BASE, "theorem eq (h : 1 = 1) : 1 = 1 := p\n")
        self.rename("two", "eq")
        self.fails("eq: the hypothesis", "--base", "HEAD")       # --check lets nothing through that the lists don't have yet
        self.assertEqual(self.run_tool()[0], 0)
        self.assertEqual(self.old_names(), ["eq variables"])
        self.assertEqual(self.run_tool("--check", "--base", "HEAD")[0], 0)

    def test_the_table_of_renames_has_to_be_true(self):
        self.rename("rsum", "gone")
        self.fails("gone is not in the math package")
        self.fails("rsum is still in the math package")

    def test_a_physics_name_may_give_way_to_one_in_the_mathematics(self):
        row = "{}\tPair.sum\tsumOverRange\tDec 26, 2026\tx\n"
        self.write("docs/naming/renames.tsv", REPO["docs/naming/renames.tsv"] + row.format("physics"))
        self.assertNotIn("renames.tsv", self.run_tool("--check")[1])
        self.write("docs/naming/renames.tsv", REPO["docs/naming/renames.tsv"] + row.format("mathlib"))      # the edition stands alone
        self.fails("sumOverRange is not in the mathlib package")

    def test_a_new_name_may_be_one_lean_makes_for_a_structure(self):
        self.write(BASE, REPO[BASE] + "structure Range where\n  sum : Nat\n")
        self.rename("Pair.mk", "Range.mk")
        self.assertNotIn("Range.mk", self.run_tool("--check")[1])
        self.rename("pair_eq", "Range.ext")             # Lean makes this one only where the structure has @[ext]
        self.fails("Range.ext is not in the math package")
        self.write(BASE, REPO[BASE] + "@[ext] structure Range where\n  sum : Nat\n")
        self.assertNotIn("Range.ext", self.run_tool("--check")[1])
        self.rename("pair_eq", "Range.ext_iff")
        self.assertNotIn("Range.ext_iff", self.run_tool("--check")[1])
        self.rename("Pair.mk", "sumOverRange.mk")       # not a structure, so Lean makes no constructor for it
        self.fails("sumOverRange.mk is not in the math package")


if __name__ == "__main__":
    unittest.main()
