"""Tests of tools/run_checks.py, which decides whether a check script passed. How tests work here: docs/TESTS.md.

    python3 -m unittest discover -s tools/tests
"""
import unittest

from small_repo import SmallRepo

CHECK, SAVED = "topics/1__counting/checks.py", "topics/1__counting/checks_output.txt"


def printing(*lines, then=""):
    """A check script that prints these lines."""
    return "".join(f"print({line!r})\n" for line in lines) + then


class RunChecks(SmallRepo):
    TOOLS = ("run_checks.py",)

    def verdict(self, script, saved=None, *args):
        self.write(CHECK, script)
        if saved is not None:
            self.write(SAVED, "\n".join(saved) + "\n")
        return self.run_tool("run_checks.py", *args)

    def assert_passes(self, script, saved=None):
        code, said = self.verdict(script, saved)
        self.assertEqual(code, 0, said)
        self.assertIn("1 of 1 check scripts pass", said)

    def assert_fails(self, script, saved=None, why=""):
        code, said = self.verdict(script, saved)
        self.assertEqual(code, 1, said)
        self.assertIn("0 of 1 check scripts pass", said)
        self.assertIn(why, said)


class OneScript(RunChecks):
    def test_the_same_output_as_saved_passes(self):
        self.assert_passes(printing("PASS a", "PASS b", "2/2 passed"), ["PASS a", "PASS b", "2/2 passed"])

    def test_a_script_with_no_saved_output_passes_when_nothing_fails(self):
        self.assert_passes(printing("PASS a"))

    def test_more_checks_than_saved_pass(self):
        self.assert_passes(printing("PASS a", "PASS b", "2/2 passed"), ["PASS a", "1/1 passed"])

    def test_a_crash_fails(self):
        self.assert_fails(printing("PASS a", then="raise SystemExit(2)\n"), ["PASS a"], "exit code 2")

    def test_a_script_that_never_ends_fails(self):
        code, said = self.verdict("import time\ntime.sleep(30)\n", None, "--timeout", "1")
        self.assertEqual(code, 1, said)
        self.assertIn("timed out after 1s", said)

    def test_a_failing_line_fails_however_it_is_written(self):
        for line in ("FAIL a", "  FAIL a", "FAILED a", "[FAIL] a", "K1a: FAIL a", "Q2_corollary FAIL a", "1 failed", "3 checks failed"):
            with self.subTest(line):
                self.assert_fails(printing("PASS b", line), why="failing line")

    def test_words_that_only_mention_failing_pass(self):
        for line in ("0 failed", "PASS a: 12 fail the older test, as they should",
                     "K2: PASS 12 fail the older test, as they should", "[PASS] K2 12 fail the older test, as they should",
                     "Springs FAIL to pull, as expected", "PASS a, where a slower clock would FAIL",
                     "101 PASS, 0 FAIL, of 101 checks"):
            with self.subTest(line):
                self.assert_passes(printing(line))

    def test_a_lower_total_than_saved_fails(self):
        self.assert_fails(printing("17 of 18 checks pass"), ["18 of 18 checks pass"], "pass count 17 is below the saved 18")

    def test_a_total_that_is_gone_fails(self):
        self.assert_fails(printing("done"), ["18/18"], "below the saved 18")

    def test_a_dropped_check_fails_when_no_total_is_printed(self):
        self.assert_fails(printing("PASS a"), ["PASS a", "PASS b"], "1 lines report a pass, and the saved output has 2")

    def test_a_dropped_check_fails_when_the_label_comes_first(self):
        self.assert_fails(printing("K1: PASS"), ["K1: PASS", "K2: PASS"], "1 lines report a pass, and the saved output has 2")

    def test_a_dropped_check_fails_when_a_fraction_could_pass_for_a_total(self):
        self.assert_fails(printing("PASS a", "the slope is 1/2"), ["PASS a", "PASS b", "the slope is 1/2"], "1 lines report a pass")


class ManyScripts(RunChecks):
    FILES = {
        "topics/1__counting/checks_quick.py": printing("PASS q"),
        "topics/1__counting/checks_core.py": printing("PASS c"),
        "topics/1__counting/checks_slow.py": printing("PASS s"),
        "topics/1__counting/checks_old.py": printing("FAIL o"),
        "tools/checks_framework.txt": "topics/1__counting/checks_core.py  the core\n",
        "tools/checks_slow.txt": "topics/1__counting/checks_slow.py  90 s\n",
        "tools/checks_retired.txt": "topics/1__counting/checks_old.py  closed\n",
    }

    def listed(self, *args):
        code, said = self.run_tool("run_checks.py", "--list", *args)
        self.assertEqual(code, 0, said)
        return [line.split("checks_")[1][:-3] for line in said.split()]

    def test_every_script_is_in_exactly_one_run_and_retired_ones_in_none(self):
        self.assertEqual(self.listed("--framework"), ["core"])
        self.assertEqual(self.listed("--research"), ["quick"])
        self.assertEqual(self.listed("--slow-only"), ["slow"])

    def test_the_parts_of_a_split_run_cover_it_once(self):
        self.assertEqual(sorted(self.listed("--shard", "1/2") + self.listed("--shard", "2/2")), ["core", "quick", "slow"])

    def test_one_failure_among_many_fails_the_run(self):
        self.write("topics/1__counting/checks_core.py", printing("FAIL c"))
        code, said = self.run_tool("run_checks.py")
        self.assertEqual(code, 1, said)
        self.assertIn("2 of 3 check scripts pass", said)

    def test_a_retired_script_still_runs_when_named(self):
        code, said = self.run_tool("run_checks.py", "topics/1__counting/checks_old.py")
        self.assertEqual(code, 1, said)

    def test_a_run_with_nothing_to_check_fails(self):
        self.write("tools/checks_framework.txt", "# none\n")
        code, said = self.run_tool("run_checks.py", "--framework")
        self.assertEqual(code, 1, said)
        self.assertIn("nothing was checked", said)

    def test_a_listed_script_that_is_gone_fails(self):
        self.write("tools/checks_framework.txt", "topics/1__counting/checks_gone.py  gone\n")
        code, said = self.run_tool("run_checks.py", "--framework")
        self.assertEqual(code, 1, said)
        self.assertIn("does not exist", said)

    def test_a_missing_library_has_its_own_exit_code_unless_something_else_fails_too(self):
        self.write("topics/1__counting/checks_quick.py", "import a_library_nobody_has\n")
        self.assertEqual(self.run_tool("run_checks.py")[0], 3)
        self.write("topics/1__counting/checks_core.py", printing("FAIL c"))
        self.assertEqual(self.run_tool("run_checks.py")[0], 1)

    def test_a_script_listed_as_needing_a_library_is_skipped_without_it(self):
        self.write("topics/1__counting/checks_quick.py", "import a_library_nobody_has\n")
        self.write("tools/checks_needing_packages.txt", "topics/1__counting/checks_quick.py a_library_nobody_has\n")
        code, said = self.run_tool("run_checks.py", "--research")
        self.assertEqual(code, 0, said)
        self.assertIn("SKIP", said)

    def quick_with_a_known_miss(self, *lines, then=""):
        """Run the quick script, whose check K1a is on the list of known misses, printing these lines."""
        self.write("tools/checks_known_misses.txt", "topics/1__counting/checks_quick.py K1a  the fit is off\n")
        self.write("topics/1__counting/checks_quick.py", printing(*lines, then=then))
        return self.run_tool("run_checks.py", "--research")

    def test_a_recorded_miss_is_not_a_failure_while_it_still_misses(self):
        for miss in ("K1a: FAIL", "[FAIL] K1a", "FAIL K1a the fit is off"):
            with self.subTest(miss):
                code, said = self.quick_with_a_known_miss(miss, "K1b: PASS")
                self.assertEqual(code, 0, said)
                self.assertIn("MISS (recorded", said)

    def test_a_recorded_miss_that_no_longer_misses_fails(self):
        code, said = self.quick_with_a_known_miss("K1a: PASS", "K1b: PASS")
        self.assertEqual(code, 1, said)
        self.assertIn("K1a no longer misses", said)

    def test_a_recorded_miss_has_one_verdict_and_it_is_its_own(self):
        for lines in (("done",), ("K1ab: FAIL",), ("FAIL K1ab",), ("FAIL K1a.2",), ("K1a: FAIL", "K1a: FAIL"), ("K1a: FAIL", "K1a: PASS")):
            with self.subTest(lines):
                code, said = self.quick_with_a_known_miss(*lines)
                self.assertEqual(code, 1, said)
                self.assertIn("which expects one FAIL line", said)

    def test_a_script_that_dies_is_reported_as_that_and_not_as_a_miss_that_is_gone(self):
        code, said = self.quick_with_a_known_miss(then="raise SystemExit(2)\n")
        self.assertEqual(code, 1, said)
        self.assertIn("exit code 2", said)
        self.assertNotIn("K1a", said)

    def test_a_miss_recorded_for_one_script_is_not_forgiven_in_another(self):
        self.write("topics/1__counting/checks_twin.py", printing("K1a: FAIL"))
        code, said = self.quick_with_a_known_miss("K1a: FAIL")
        self.assertEqual(code, 1, said)
        self.assertIn("1 of 2 check scripts pass", said)

    def test_a_recorded_miss_is_known_in_a_script_that_runs_alone_too(self):
        self.write("tools/checks_run_alone.txt", "topics/1__counting/checks_quick.py\n")
        code, said = self.quick_with_a_known_miss("K1a: FAIL")
        self.assertEqual(code, 0, said)

    def test_a_line_of_the_list_that_can_not_be_read_stops_the_run(self):
        for line, why in (("topics/1__counting/checks_gone.py K1a", "does not exist"),
                          ("topics/1__counting/checks_quick.py", "without saying which check"),
                          ("topics/1__counting/checks_old.py K1a", "which no run includes"),
                          ("tools/run_checks.py K1a", "which no run includes")):
            with self.subTest(line):
                self.write("tools/checks_known_misses.txt", line + "\n")
                code, said = self.run_tool("run_checks.py", "--research")
                self.assertEqual(code, 1, said)
                self.assertIn(why, said)

    def test_a_recorded_miss_forgives_no_other_check(self):
        self.write("tools/checks_known_misses.txt", "topics/1__counting/checks_quick.py K1a  the fit is off\n")
        self.write("topics/1__counting/checks_quick_output.txt", "K1a: FAIL\nK1b: PASS\n1/2 passed\n")
        for second in ("K1b: FAIL", "done"):
            with self.subTest(second):
                self.write("topics/1__counting/checks_quick.py", printing("K1a: FAIL", second, "0/2 passed"))
                self.assertEqual(self.run_tool("run_checks.py", "--research")[0], 1)

    def test_a_recorded_miss_forgives_no_other_check_when_nothing_is_saved(self):
        self.write("tools/checks_known_misses.txt", "topics/1__counting/checks_quick.py K1a  the fit is off\n")
        self.write("topics/1__counting/checks_quick.py", printing("K1a: FAIL", "K1b: FAIL"))
        code, said = self.run_tool("run_checks.py", "--research")
        self.assertEqual(code, 1, said)
        self.assertIn("1 failing line(s), first: K1b", said)

    def test_a_check_line_known_to_be_stale_is_the_only_one_forgiven(self):
        self.write("tools/checks_known_stale.txt", "topics/1__counting/checks_quick.py V7\n")
        self.write("topics/1__counting/checks_quick_output.txt", "PASS V6\nPASS V7\n")
        for stale in ("FAIL V7", "V7: FAIL", "[FAIL] V7"):
            with self.subTest(stale):
                self.write("topics/1__counting/checks_quick.py", printing("PASS V6", stale))
                code, said = self.run_tool("run_checks.py", "--research")
                self.assertEqual(code, 0, said)
                self.assertIn("STALE", said)
        self.write("topics/1__counting/checks_quick.py", printing("PASS V6", "FAIL V7.1"))
        self.assertEqual(self.run_tool("run_checks.py", "--research")[0], 1)
        self.write("topics/1__counting/checks_quick.py", printing("PASS V6", "FAIL V7", "FAIL V8"))
        self.assertEqual(self.run_tool("run_checks.py", "--research")[0], 1)


if __name__ == "__main__":
    unittest.main()
