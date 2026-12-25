"""Tests of tools/names.py, the check behind the naming rule (docs/NAMING-RULE.md).

Each test reads a few lines of made-up Lean and asks the rule about them. Nothing in this repo is changed.

    python3 -m unittest discover -s tools/tests
"""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import names

LISTED = "lean-library/FusedAlgebra/Listed.lean"


class NamingRule(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rule = names.Rule()
        cls.rule.listed = {(LISTED, "slope_of_composition"), (LISTED, "absorb")}
        cls.rule.listed_names = {"slope_of_composition", "absorb"}
        cls.rule.moves = {"yield_equal_slopes"}

    def says(self, lean, file="A.lean", side="math"):
        """{name: (what is wrong with the name, what is wrong with its variables)}"""
        return {d["full"]: (self.rule.name(d), self.rule.variables(d)) for d in names.read(names.plain(lean), side, file)}

    def good(self, lean, **kw):
        for full, why in self.says(lean, **kw).items():
            self.assertEqual(why, (None, None), full)

    def bad(self, lean, **kw):
        self.assertTrue(any(w for why in self.says(lean, **kw).values() for w in why), lean)

    def test_what_is_built_has_whole_words(self):
        self.good("def sumOverRange (f : Nat → R) : Nat → R := g\nstructure TwoByTwoMatrix where\n  slope : R\n")
        self.bad("def rsum (f : Nat → R) : Nat → R := g\n")
        self.bad("structure M2 where\n  slope : R\n")
        self.bad("def sum_over_range (n : Nat) : Nat := n\n")

    def test_the_operation_keeps_its_two_short_names(self):
        self.good("def circK (k a b : R) : R := a\ndef circ (a b : R) : R := a\ndef circOverRange (n : Nat) : R := 0\n")
        self.bad("def circN (n : Nat) : R := 0\n")

    def test_an_operation_on_a_new_type_keeps_its_standard_name(self):
        self.good("def Pair.mul (x y : Pair) : Pair := x\n")

    def test_a_retired_word_is_refused(self):
        self.bad("def liftOverRange (n : Nat) : R := 0\n")

    def test_a_small_fact_spells_its_statement(self):
        self.good("theorem circK_neg_one_one_sub (x y : R) : circK (-1) (1 - x) (1 - y) = 1 - x * y := p\n")
        self.good("theorem circ_eq_add_add_mul (x y : N) : x ◯ y = x + y + x * y := p\n")
        self.good("theorem slope_circK (k a b : R) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := p\n")
        self.bad("theorem two_clusters (x y : N) : x + y = y + x := p\n")
        self.bad("theorem circ_comm' (x y : N) : circ x y = circ y x := p\n")
        self.bad("theorem circ_comm (x y : N) : x + y = y + x := p\n")     # names something its statement doesn't

    def test_a_listed_fact_is_a_sentence(self):
        self.good("theorem slope_of_composition (k a : R) : k = k := p\n", file=LISTED)
        self.bad("theorem slope_of_composition (k a : R) : k = k := p\n")
        self.bad("theorem absorb (k a : R) : k = k := p\n", file=LISTED)

    def test_the_mathlib_copy_may_use_the_listed_name(self):
        self.good("theorem slope_of_composition (k a : R) : k = k := p\n", side="mathlib")

    def test_only_a_listed_move_opens_like_one(self):
        self.good("theorem yield_equal_slopes (k : R) : k = k := p\n")
        self.bad("theorem yield_something_equal (k : R) : k = k := p\n")

    def test_a_hypothesis_has_words(self):
        self.good("theorem add_pos (x : R) (positive : 0 < x) (_ : x = x) : 0 < x + x := p\n")
        self.bad("theorem add_pos (x : R) (h : 0 < x) : 0 < x + x := p\n")
        self.bad("theorem add_pos (x : R) (hx : 0 < x) : 0 < x + x := p\n")
        self.bad("theorem add_pos {S : R → Prop} (x : R) : 0 < x + x := p\n")
        self.good("theorem add_pos (f : Nat → R) (x : R) : 0 < x + x := p\n")

    def test_k_is_the_dial(self):
        self.good("theorem circK_comm (k a b : Nat) : circK k a b = circK k b a := p\n")
        self.bad("theorem add_comm (k n : Nat) : k + n = n + k := p\n")

    def test_comments_strings_and_scopes(self):
        rows = names.read(names.plain('/- theorem gone : x /- in -/ still -/\nnamespace A.B\nsection\n-- theorem no : x\ndef s := "theorem no : x"\n'
                                      'end\ntheorem yes : 1 = 1 := p\nend A.B\ntheorem last : 1 = 1 := p\n'), "math", "A.lean")
        self.assertEqual([d["full"] for d in rows], ["A.B.s", "A.B.yes", "last"])

    def test_the_shipped_lists(self):
        rule = names.Rule()
        self.assertFalse(set(rule.retired) & rule.words, "a retired word is still on words.txt")
        self.assertFalse(names.OPERATION & rule.words)
        with open(os.path.join(names.NAMING, "words.txt"), encoding="utf-8") as f:
            words = [ln.strip() for ln in f if not ln.startswith("#")]
        self.assertEqual(words, sorted(set(words)), "words.txt is in order, each word once")


if __name__ == "__main__":
    unittest.main()
