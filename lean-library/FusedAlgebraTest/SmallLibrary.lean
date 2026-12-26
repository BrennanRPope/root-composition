/-
  A small library for tests of the build checks: written to a temporary folder, compiled there, and checked there the way
  Check.lean checks the real ones. How tests work here: docs/TESTS.md.
-/
import LibraryChecks

open Lean

namespace SmallLibrary

/-- A small library: its modules in the order they compile, each with its source. -/
abbrev Library := List (String × String)

/-- Compile the library in a package folder of its own, put `files` beside it (paths from that folder, so `../docs/` is the repo's
docs folder), run `check` there, and say whether it passed and what it said. -/
def runCheck (library : Library) (files : List (String × String)) (check : String) : IO (Bool × String) :=
  IO.FS.withTempDir fun repo => do
    let dir := repo / "package"
    let path := (← (← searchPathRef.get).mapM fun p => IO.FS.realPath p) ++ [dir / "build"]
    let lean (args : Array String) : IO IO.Process.Output := do
      IO.Process.output { cmd := (← IO.appPath).toString, args, cwd := dir, env := #[("LEAN_PATH", System.SearchPath.toString path)] }
    IO.FS.createDirAll (dir / "tools")
    IO.FS.createDirAll (repo / "docs")
    for (file, content) in files do IO.FS.writeFile (dir / file) content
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
def expect (library : Library) (files : List (String × String)) (check : String) (passes : Bool) (says neverSays : List String) : IO Unit := do
  let (passed, said) ← runCheck library files check
  let has (part : String) : Bool := (said.splitOn part).length > 1
  unless passed == passes && says.all has && !neverSays.any has do
    throw <| .userError s!"expected the check to {if passes then "pass" else "fail"}; it said:\n{said}"

end SmallLibrary
