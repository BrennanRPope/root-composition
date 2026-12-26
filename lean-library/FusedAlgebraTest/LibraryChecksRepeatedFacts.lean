/-
  Tests of LibraryChecks: the whole command `#check_no_repeated_facts`, run on small libraries made up here, each with its own
  list of known repeats. Every test writes one in a temporary folder, compiles it and runs the check there, as Check.lean does.
  When one theorem repeats another is tested in LibraryChecks.lean, next to this file. How tests work here: docs/TESTS.md.
-/
import LibraryChecks

open Lean

namespace RepeatedFactsCommand

/-- A small library: its modules in the order they compile, each with its source. -/
abbrev Library := List (String × String)

/-- Compile the library, run `check` on it with `known` as the list of known repeats, and say whether it passed and what it said. -/
def runCheck (library : Library) (known : List String) (check : String) : IO (Bool × String) :=
  IO.FS.withTempDir fun dir => do
    let path := (← (← searchPathRef.get).mapM fun p => IO.FS.realPath p) ++ [dir / "build"]
    let lean (args : Array String) : IO IO.Process.Output := do
      IO.Process.output { cmd := (← IO.appPath).toString, args, cwd := dir, env := #[("LEAN_PATH", System.SearchPath.toString path)] }
    IO.FS.createDirAll (dir / "tools")
    IO.FS.writeFile (dir / "tools" / "repeated_facts_known.txt") ("# known\n" ++ "\n".intercalate known ++ "\n")
    for (module, source) in library do
      let compiled := dir / "build" / ((module.replace "." "/") ++ ".olean")
      if let some folder := compiled.parent then IO.FS.createDirAll folder
      IO.FS.writeFile (dir / s!"{module}.lean") source
      let done ← lean #[s!"{module}.lean", "-o", compiled.toString]
      unless done.exitCode == 0 do throw <| .userError s!"{module} doesn't compile: {done.stdout}{done.stderr}"
    -- imported last to first, so that nothing leans on the order the files load in
    let imports := "".intercalate (library.reverse.map fun (module, _) => s!"import {module}\n")
    IO.FS.writeFile (dir / "Check.lean") s!"import LibraryChecks\n{imports}{check}\n"
    let done ← lean #["Check.lean"]
    return (done.exitCode == 0, done.stdout ++ done.stderr)

/-- Fail the build unless the check passes, or fails, as it should, and says each of these things and none of those. -/
def expect (library : Library) (known : List String := []) (check := "#check_no_repeated_facts Small")
    (passes : Bool) (says : List String := []) (neverSays : List String := []) : IO Unit := do
  let (passed, said) ← runCheck library known check
  let has (part : String) : Bool := (said.splitOn part).length > 1
  unless passed == passes && says.all has && !neverSays.any has do
    throw <| .userError s!"expected the check to {if passes then "pass" else "fail"}; it said:\n{said}"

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
