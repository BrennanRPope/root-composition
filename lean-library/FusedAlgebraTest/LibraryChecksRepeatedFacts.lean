/-
  Tests of LibraryChecks: the whole command `#check_no_repeated_facts`, run on small libraries made up here, each with its own
  list of known repeats. SmallLibrary.lean writes, compiles and checks each one.
  When one theorem repeats another is tested in LibraryChecks.lean, next to this file. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallLibrary

namespace RepeatedFactsCommand

/-- The check on this library, with `known` as the list of known repeats, passes or fails as it should and says each of these things and none of those. -/
def expect (library : SmallLibrary.Library) (known : List String := []) (check := "#check_no_repeated_facts Small")
    (passes : Bool) (says : List String := []) (neverSays : List String := []) : IO Unit :=
  SmallLibrary.expect library [("tools/repeated_facts_known.txt", "# known\n" ++ "\n".intercalate known ++ "\n")] check passes says neverSays

def original := "theorem one_way (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
def repeatOfOriginal := "theorem another_way (x y : Nat) : x + y = y + x := Nat.add_comm x y\n"
def different := "theorem times (a b : Nat) : a * b = b * a := Nat.mul_comm a b\n"

-- Nothing repeated: it passes.
#eval expect [("Small.A", original ++ different)] (passes := true) (says := ["no new one (0 older"])

-- A new repeat fails, and it names the later one, the earlier one and the file that has the earlier one.
#eval expect [("Small.A", original ++ repeatOfOriginal)] (passes := false) (says := ["another_way repeats one_way (Small.A)"])
#eval expect [("Small.A", repeatOfOriginal ++ original)] (passes := false) (says := ["one_way repeats another_way (Small.A)"])

-- The same one passes once the list has it, and a second repeat still fails, on its own.
#eval expect [("Small.A", original ++ repeatOfOriginal)] (known := ["another_way"]) (passes := true) (says := ["no new one (1 older"])
#eval expect [("Small.A", original ++ repeatOfOriginal ++ "theorem third (a b : Nat) : a + b = b + a := one_way a b\n")]
  (known := ["another_way"]) (passes := false) (says := ["1 theorems say", "third repeats one_way"]) (neverSays := ["another_way repeats"])

-- A name on the list that no longer repeats anything has to come off, so the list only shrinks.
#eval expect [("Small.A", original ++ different)] (known := ["times"]) (passes := false) (says := ["take them off", "times"])

-- Across files the imported one is the earlier one, whatever the files are called.
#eval expect [("Small.Z", original), ("Small.A", "import Small.Z\n" ++ repeatOfOriginal)] (passes := false)
  (says := ["another_way repeats one_way (Small.Z)"])

-- Two files that don't import each other go by the file's name, here against the order they load in: Small.B loads first.
#eval expect [("Small.A", original), ("Small.B", repeatOfOriginal)] (passes := false) (says := ["another_way repeats one_way (Small.A)"])

-- The library built on top is the one that repeats, also where no import joins the two files. Only its own theorems are reported.
#eval expect [("Small.B", original ++ "theorem third (a b : Nat) : a + b = b + a := one_way a b\n"), ("Above.A", repeatOfOriginal)]
  (check := "#check_no_repeated_facts Above Small") (passes := false) (says := ["1 theorems say", "another_way repeats one_way (Small.B)"])
  (neverSays := ["third repeats"])

end RepeatedFactsCommand
