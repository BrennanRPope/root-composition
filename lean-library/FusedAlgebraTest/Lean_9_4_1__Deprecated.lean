/-
  Unit tests of `deprecated_alias` (FusedAlgebra/Lean_9_4_1__Deprecated.lean): an old name stands for the new one, and its
  warning gives the right day. How the tests work: docs/TESTS.md.
-/
import FusedAlgebra.Lean_9_4_1__Deprecated

open Lean

/-- The new name and the day that the warning on an old name gives. -/
def warningOf (environment : Environment) (old : Name) : Option (Option Name × Option String) :=
  (Linter.deprecatedAttr.getParam? environment old).map fun entry => (entry.newName?, entry.since?)

run_cmd do
  let environment ← getEnv
  -- A name changed under the naming rule gives its own day.
  unless warningOf environment `CircleOp.circ_lift == some (some `CircleOp.slope_of_circ_equal_product_of_slopes, some "2026-12-25") do
    throwError "CircleOp.circ_lift: {warningOf environment `CircleOp.circ_lift}"
  -- One from the 1.0 rename, with no day on its line, gives that rename's day, and the name the fact has now.
  unless warningOf environment `MultAdd.mpow_lift == some (some `CircleOp.slope_of_circ_power_equal_power_of_slope, some "2026-11-25") do
    throwError "MultAdd.mpow_lift: {warningOf environment `MultAdd.mpow_lift}"
