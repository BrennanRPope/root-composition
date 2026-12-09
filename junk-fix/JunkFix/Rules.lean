/-
JunkFix: the junk-value rules.

A junk value is the answer a total function gives outside its domain, because Lean has no
partial functions: `x / 0 = 0`, `Real.log 0 = 0`, `5 - 7 = 0` on `ℕ`. Each rule below names one
such function, the junk value it picks (its *convention*), and the *guards*: the propositions that
keep the input inside the domain. A use of the function is junk-free once its guards hold.

Core Lean only. The Mathlib rules are matched by name, so they cost nothing in a file without
Mathlib and switch on by themselves in a file that has it.
-/
module

public meta import Lean.Meta.Basic
public meta import Lean.Meta.AppBuilder

public meta section

open Lean Meta

namespace JunkFix

/-- One guard: the proposition that keeps a use out of the junk region, and the tactic that
usually proves it at a call site (the one the "auto" fix style writes into the new hypothesis). -/
structure Guard where
  prop : Expr
  tactic : Option String := none

/-- A use of a junk-prone function found in a statement. `guards` empty means no hypothesis can
rule the junk value out (`xs[i]!`, `l.head!`): the fix is to switch to the proof-carrying form. -/
structure Site where
  /-- Stable code, `JF01` … ; scripts key on it. -/
  code : String
  /-- Short name of the kind. -/
  kind : String
  /-- The junk value, as Mathlib or core states it. -/
  convention : String
  /-- The use itself. -/
  expr : Expr
  guards : Array Guard
  /-- For guard-less sites: what to write instead. -/
  manualFix : String := ""
  /-- When `guards` were split from one guard (`n ≠ 0`, `ħ ≠ 0` from `2 * n * ħ ≠ 0`), that one
  guard: a hypothesis or tactic proving it settles the site too. -/
  whole : Option Expr := none

/-- `0 : α`, if `α` has one. -/
def zeroOf? (α : Expr) : MetaM (Option Expr) := do
  try return some (← mkAppOptM ``OfNat.ofNat #[α, mkRawNatLit 0, none]) catch _ => return none

def numOf (α : Expr) (n : Nat) : MetaM Expr :=
  mkAppOptM ``OfNat.ofNat #[α, mkRawNatLit n, none]

/-- Is `α` one of the types whose subtraction truncates at zero? -/
def truncSubType (α : Expr) : MetaM Bool := do
  let α ← whnfR α
  return α.isConstOf ``Nat || α.isConstOf `NNReal || α.isConstOf `ENNReal

def isNatOrInt (α : Expr) : MetaM Bool := do
  let α ← whnfR α
  return α.isConstOf ``Nat || α.isConstOf ``Int

/-- The tactic that proves order and nonzero guards: `omega` on ℕ and ℤ, `positivity` elsewhere. -/
def orderTactic (α : Expr) : MetaM String := do
  return if ← isNatOrInt α then "omega" else "positivity"

def neZero (a : Expr) : MetaM Guard := do
  let α ← inferType a
  let some z ← zeroOf? α | throwError "no zero"
  return { prop := ← mkAppM ``Ne #[a, z], tactic := some (← orderTactic α) }

/-- Does `α` have an instance of the class named `cls` (when that class exists here)? -/
def hasInst (cls : Name) (α : Expr) : MetaM Bool := do
  unless (← getEnv).contains cls do return false
  try
    let ty ← mkAppM cls #[α]
    return (← synthInstance? ty).isSome
  catch _ => return false

/-- Is `α` of characteristic zero, so that a numeral `n > 0` is nonzero in it? The concrete number
types, or an instance of Mathlib's `CharZero` or core's `Lean.Grind.IsCharP α 0`. -/
def charZero (α : Expr) : MetaM Bool := do
  let α' ← whnfR α
  if [``Nat, ``Int, `Rat, `Real, `Complex, `NNReal, `ENNReal].any α'.isConstOf then return true
  if ← hasInst `CharZero α then return true
  unless (← getEnv).contains `Lean.Grind.IsCharP do return false
  try
    let ty ← mkAppM `Lean.Grind.IsCharP #[α, mkNatLit 0]
    return (← synthInstance? ty).isSome
  catch _ => return false

/-- Fields, where `a / b ≠ 0` and `a⁻¹ ≠ 0` follow from `a ≠ 0` and `b ≠ 0`: ℚ, ℝ, ℂ, ℝ≥0, and any
type with core's `Lean.Grind.Field` or Mathlib's `DivisionRing`. -/
def fieldType (α : Expr) : MetaM Bool := do
  let α' ← whnfR α
  if [`Rat, `Real, `Complex, `NNReal].any α'.isConstOf then return true
  hasInst `Lean.Grind.Field α <||> hasInst `DivisionRing α

/-- Types with no zero divisors, where `a * b ≠ 0` follows from `a ≠ 0` and `b ≠ 0`: ℕ, ℤ, the
fields above, and any type with Mathlib's `NoZeroDivisors`. -/
def noZeroDivType (α : Expr) : MetaM Bool := do
  let α' ← whnfR α
  if [``Nat, ``Int].any α'.isConstOf then return true
  fieldType α <||> hasInst `NoZeroDivisors α

/-- Guards that together give `a ≠ 0`, split into factors where that is valid: `2 * n * ħ ≠ 0`
becomes `n ≠ 0` and `ħ ≠ 0` (the numeral is settled later), `1 / t ≠ 0` becomes `t ≠ 0` in a
field, `x ^ n ≠ 0` becomes `x ≠ 0`. Each split guard is enough for the original; it is never
weaker. -/
partial def neZeroSplit (a : Expr) : MetaM (Array Guard) := do
  let α ← inferType a
  let e := a.consumeMData
  let args := e.getAppArgs
  match e.getAppFn.constName?, args.size with
  | some ``HMul.hMul, 6 =>
    if ← noZeroDivType α then return (← neZeroSplit args[4]!) ++ (← neZeroSplit args[5]!)
  | some ``HPow.hPow, 6 =>
    if (← noZeroDivType α) && (← whnfR (← inferType args[5]!)).isConstOf ``Nat then
      return ← neZeroSplit args[4]!
  | some ``Neg.neg, 3 =>
    if ← noZeroDivType α then return ← neZeroSplit args[2]!
  | some ``HDiv.hDiv, 6 =>
    if ← fieldType α then return (← neZeroSplit args[4]!) ++ (← neZeroSplit args[5]!)
  | some ``Inv.inv, 3 =>
    if ← fieldType α then return ← neZeroSplit args[2]!
  | _, _ => pure ()
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := args[1]!.rawNatLit? then
      if n ≠ 0 && (← charZero α) then return #[]
  return #[← neZero a]

def pos (a : Expr) : MetaM Guard := do
  let α ← inferType a
  let some z ← zeroOf? α | throwError "no zero"
  return { prop := ← mkAppM ``LT.lt #[z, a], tactic := some (← orderTactic α) }

def nonneg (a : Expr) : MetaM Guard := do
  let α ← inferType a
  let some z ← zeroOf? α | throwError "no zero"
  return { prop := ← mkAppM ``LE.le #[z, a], tactic := some (← orderTactic α) }

def leG (b a : Expr) (tac : Option String) : MetaM Guard := do
  return { prop := ← mkAppM ``LE.le #[b, a], tactic := tac }

def neG (a b : Expr) (tac : Option String) : MetaM Guard := do
  return { prop := ← mkAppM ``Ne #[a, b], tactic := tac }

def predG (n : Name) (args : Array Expr) (tac : Option String) : MetaM Guard := do
  let mut p ← mkAppM n args
  -- Fill trailing optional arguments with their defaults (`Summable f` has a summation filter).
  for _ in [0:4] do
    let t ← whnfR (← inferType p)
    let .forallE _ d _ _ := t | break
    let some v := d.getOptParamDefault? | break
    p := mkApp p v
  return { prop := p, tactic := tac }

/-- Match `e` against the rules. Never throws: a rule whose guard cannot be built here is skipped. -/
def detect (e : Expr) : MetaM (Option Site) := do
  let some c := e.getAppFn.constName? | return none
  let a := e.getAppArgs
  let mk (code kind conv : String) (gs : Array Guard) (manual := "") (whole : Option Expr := none) :
      Option Site :=
    some { code, kind, convention := conv, expr := e, guards := gs, manualFix := manual, whole }
  try
    match c, a.size with
    -- core arithmetic
    | ``HDiv.hDiv, 6 =>
      let some _ ← zeroOf? a[0]! | return none
      let gs ← neZeroSplit a[5]!
      if gs.isEmpty then return none
      return mk "JF01" "division by zero" "x / 0 = 0" gs (whole := some (← neZero a[5]!).prop)
    | ``Inv.inv, 3 =>
      let some _ ← zeroOf? a[0]! | return none
      let gs ← neZeroSplit a[2]!
      if gs.isEmpty then return none
      return mk "JF02" "inverse of zero" "0⁻¹ = 0" gs (whole := some (← neZero a[2]!).prop)
    | ``HMod.hMod, 6 =>
      let some _ ← zeroOf? a[0]! | return none
      let gs ← neZeroSplit a[5]!
      if gs.isEmpty then return none
      return mk "JF03" "remainder by zero" "x % 0 = x" gs (whole := some (← neZero a[5]!).prop)
    | ``HSub.hSub, 6 =>
      unless ← truncSubType a[0]! do return none
      return mk "JF04" "truncated subtraction" "a - b = 0 when a < b"
        #[← leG a[5]! a[4]! (some (← orderTactic a[0]!))]
    | ``Nat.pred, 1 => return mk "JF11" "predecessor of zero" "Nat.pred 0 = 0" #[← neZero a[0]!]
    | ``Int.toNat, 1 => return mk "JF10" "negative to ℕ" "Int.toNat n = 0 when n < 0" #[← nonneg a[0]!]
    -- panicking accessors: no hypothesis helps, the fix is the proof-carrying form
    | ``GetElem?.getElem!, _ =>
      return mk "JF19" "unchecked index" "xs[i]! is `default` when i is out of range" #[]
        "write `xs[i]` and prove the index is in range (`xs[i]'h`), or use `xs[i]?`"
    | ``List.head!, _ =>
      return mk "JF19" "unchecked head" "[].head! = default" #[]
        "write `l.head h` with `h : l ≠ []`, or use `l.head?`"
    | ``List.getLast!, _ =>
      return mk "JF19" "unchecked last" "[].getLast! = default" #[]
        "write `l.getLast h` with `h : l ≠ []`, or use `l.getLast?`"
    | ``Option.get!, _ =>
      return mk "JF19" "unchecked option" "none.get! = default" #[]
        "write `o.get h` with `h : o.isSome`, or match on `o`"
    -- Mathlib: real functions
    | `Real.log, 1 =>
      return mk "JF05" "logarithm outside (0, ∞)" "Real.log 0 = 0 and Real.log (-x) = Real.log x"
        #[← pos a[0]!]
    | `Real.logb, 2 =>
      let one ← numOf (← inferType a[0]!) 1
      return mk "JF20" "logarithm base or argument"
        "Real.logb b x = Real.log x / Real.log b, junk when b ≤ 0, b = 1 or x ≤ 0"
        #[← pos a[0]!, ← neG a[0]! one (some "norm_num"), ← pos a[1]!]
    | `Real.sqrt, 1 =>
      return mk "JF06" "square root of a negative" "Real.sqrt x = 0 when x < 0" #[← nonneg a[0]!]
    | `Real.rpow, 2 =>
      return mk "JF07" "real power of a negative base"
        "x ^ y for x < 0 is Real.exp (Real.log x * y) * Real.cos (y * π)" #[← nonneg a[0]!]
    | ``HPow.hPow, 6 =>
      let r ← whnfR a[0]!
      let s ← whnfR a[1]!
      unless r.isConstOf `Real && s.isConstOf `Real do return none
      return mk "JF07" "real power of a negative base"
        "x ^ y for x < 0 is Real.exp (Real.log x * y) * Real.cos (y * π)" #[← nonneg a[4]!]
    | `Real.arcsin, 1 | `Real.arccos, 1 =>
      let α ← inferType a[0]!
      let one ← numOf α 1
      let mone ← mkAppM ``Neg.neg #[one]
      return mk "JF08" "inverse sine or cosine outside [-1, 1]"
        "Real.arcsin and Real.arccos clamp their input to [-1, 1]"
        #[← leG mone a[0]! (some "linarith"), ← leG a[0]! one (some "linarith")]
    | `Real.tan, 1 =>
      let cos ← mkAppM `Real.cos #[a[0]!]
      return mk "JF09" "tangent where cosine is zero" "Real.tan x = 0 when Real.cos x = 0"
        #[← neZero cos]
    | `Complex.log, 1 =>
      return mk "JF18" "complex logarithm of zero" "Complex.log 0 = 0" #[← neZero a[0]!]
    | `Complex.arg, 1 =>
      return mk "JF18" "argument of zero" "Complex.arg 0 = 0" #[← neZero a[0]!]
    | `riemannZeta, 1 =>
      let one ← numOf (← inferType a[0]!) 1
      return mk "JF16" "zeta at its pole" "riemannZeta 1 = (γ - Real.log (4 * π)) / 2"
        #[← neG a[0]! one (some "norm_num")]
    | `Polynomial.natDegree, _ =>
      return mk "JF17" "degree of the zero polynomial" "Polynomial.natDegree 0 = 0"
        #[← neZero a[a.size - 1]!]
    -- Mathlib: analysis
    | `deriv, n =>
      -- The function and the point are the last two arguments; the instances before them have
      -- changed between Mathlib versions.
      if n < 3 then return none
      return mk "JF12" "derivative where not differentiable" "deriv f x = 0 when f is not differentiable at x"
        #[← predG `DifferentiableAt #[a[0]!, a[n - 2]!, a[n - 1]!] (some "fun_prop")]
    | `fderiv, _ =>
      if a.size < 3 then return none
      return mk "JF12" "derivative where not differentiable" "fderiv 𝕜 f x = 0 when f is not differentiable at x"
        #[← predG `DifferentiableAt #[a[0]!, a[a.size - 2]!, a[a.size - 1]!] (some "fun_prop")]
    | `MeasureTheory.integral, _ =>
      if a.size < 2 then return none
      return mk "JF13" "integral of a non-integrable function" "∫ x, f x ∂μ = 0 when f is not integrable"
        #[← predG `MeasureTheory.Integrable #[a[a.size - 1]!, a[a.size - 2]!] none]
    | `tsum, _ =>
      let some f := a.find? (·.isLambda)
        | return (mk "JF14" "sum of a non-summable series" "∑' n, f n = 0 when f is not summable"
            #[] "add `Summable f` as a hypothesis")
      return mk "JF14" "sum of a non-summable series" "∑' n, f n = 0 when f is not summable"
        #[← predG `Summable #[f] none]
    | `SupSet.sSup, 3 | `InfSet.sInf, 3 =>
      unless (← whnfR a[0]!).isConstOf `Real do return none
      let up := c == `SupSet.sSup
      return mk "JF15" (if up then "supremum of an empty or unbounded set" else "infimum of an empty or unbounded set")
        (if up then "sSup s = 0 on ℝ when s is empty or not bounded above"
         else "sInf s = 0 on ℝ when s is empty or not bounded below")
        #[← predG `Set.Nonempty #[a[2]!] none,
          ← predG (if up then `BddAbove else `BddBelow) #[a[2]!] none]
    | _, _ => return none
  catch _ => return none

/-- Every rule's code, kind and convention, for the docs and `#junk_rules`. -/
def ruleTable : Array (String × String × String) := #[
  ("JF01", "division by zero", "x / 0 = 0"),
  ("JF02", "inverse of zero", "0⁻¹ = 0"),
  ("JF03", "remainder by zero", "x % 0 = x"),
  ("JF04", "truncated subtraction (ℕ, ℝ≥0, ℝ≥0∞)", "a - b = 0 when a < b"),
  ("JF05", "Real.log outside (0, ∞)", "Real.log 0 = 0, Real.log (-x) = Real.log x"),
  ("JF06", "Real.sqrt of a negative", "Real.sqrt x = 0 when x < 0"),
  ("JF07", "real power of a negative base", "x ^ y for x < 0 uses Real.cos (y * π)"),
  ("JF08", "Real.arcsin, Real.arccos outside [-1, 1]", "the input is clamped"),
  ("JF09", "Real.tan where cos is 0", "Real.tan x = 0"),
  ("JF10", "Int.toNat of a negative", "Int.toNat n = 0"),
  ("JF11", "Nat.pred 0", "Nat.pred 0 = 0"),
  ("JF12", "deriv, fderiv where not differentiable", "the derivative is 0"),
  ("JF13", "integral of a non-integrable function", "the integral is 0"),
  ("JF14", "tsum of a non-summable series", "the sum is 0"),
  ("JF15", "sSup, sInf on ℝ of an empty or unbounded set", "the value is 0"),
  ("JF16", "riemannZeta at 1", "riemannZeta 1 = (γ - Real.log (4π)) / 2"),
  ("JF17", "Polynomial.natDegree 0", "natDegree 0 = 0"),
  ("JF18", "Complex.log, Complex.arg at 0", "the value is 0"),
  ("JF19", "xs[i]!, head!, getLast!, get!", "the value is `default`"),
  ("JF20", "Real.logb with a bad base or argument", "built from Real.log's junk values")
]

end JunkFix
