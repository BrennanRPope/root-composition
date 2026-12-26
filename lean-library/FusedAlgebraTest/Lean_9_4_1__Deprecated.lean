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
  -- A name for one number system, given up for one that works on any, gives the new name and the day too.
  unless warningOf environment `OrderDial.M2.add == some (some `CircleOp.TwoByTwoMatrix.add, some "2026-12-26") do
    throwError "OrderDial.M2.add: {warningOf environment `OrderDial.M2.add}"

-- That old name keeps its number system: on whole numbers it is the new one, for a function and for a fact.
set_option linter.deprecated false in
example : OrderDial.M2.add = (CircleOp.TwoByTwoMatrix.add : OrderDial.M2 → OrderDial.M2 → CircleOp.TwoByTwoMatrix Int) := rfl
set_option linter.deprecated false in
example (x y : CircleOp.TwoByTwoMatrix Int) (first : x.topLeft = y.topLeft) (second : x.topRight = y.topRight)
    (third : x.bottomLeft = y.bottomLeft) (fourth : x.bottomRight = y.bottomRight) : x = y :=
  OrderDial.M2.ext' first second third fourth

-- So does one whose number system is itself the complex numbers, and a type's old name still names the type. Its parts are
-- read by their full old names: `a.re` doesn't find them when `a` is given the old type name.
set_option linter.deprecated false in
example : PiCircle.gma = (CircleOp.circ : CircleOp.ComplexNumber Int → CircleOp.ComplexNumber Int → CircleOp.ComplexNumber Int) := rfl
set_option linter.deprecated false in
example (a : PiCircle.G) : a = (⟨PiCircle.G.re a, PiCircle.G.im a⟩ : CircleOp.ComplexNumber Int) := rfl

-- The words `on` and `since` in those lines stay free to be names everywhere else.
example (on since : Nat) (same : on = since) : since = on := same.symm
