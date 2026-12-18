/-
  FusedAlgebra.Foundations.Lean_9_2_5__Reflect: the moves as programs on a syntax tree (tree 9.2.5)
  ================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md, section "Moves as programs". Core Lean 4 only.

  Brennan, Dec 9, 2026 (call): a proof move "I really think it's a function"; "closer to a programmatic function
  than ... a mathematical function". This file takes him at his word. A chain of compositions on one dial is
  written as a tree (`OpTerm`), the moves become functions on trees, and each function comes with a proof that it
  never changes what the tree means (`denote`). The normaliser runs regroup, swap and collapse together: it reads
  the tree's leaves into a list, drops the zeros and sorts what is left. Two chains are equal when their sorted
  lists are, and that is checked by running the program, not by searching for a proof. `circ_ac` is the tactic.

  Credit: the tree follows AlgebraicJoint's `OpTerm` (page 3.3.3.3.1, constructors `var` and `op`), cut down to
  one dial with `zero` in place of numbers. The method is reflection, the standard technique behind Lean's
  `ac_rfl`, `ring` and `omega`; nothing here is new as mathematics.

  Sections:
    1. The tree and what it means.
    2. Three moves as functions, each proved sound.
    3. The normaliser, proved sound.
    4. The tactic `circ_ac`: read the goal into trees, run the normaliser, compare.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves

namespace Moves.Reflect

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. The tree and what it means -/

/-- A chain of compositions on one dial, as a tree: leaves are numbered atoms or the empty element 0. -/
inductive OpTerm where
  | var : Nat → OpTerm
  | zero : OpTerm
  | op : OpTerm → OpTerm → OpTerm
  deriving Repr, DecidableEq, Inhabited

section Semiring
variable {R : Type} [CommSemiring R]

/-- What a tree means on dial k, with atom i read as `ρ i`. -/
def denote (k : R) (ρ : Nat → R) : OpTerm → R
  | .var i => ρ i
  | .zero => 0
  | .op a b => circK k (denote k ρ a) (denote k ρ b)

/-! ## 2. Three moves as functions, each proved sound -/

/-- **swap** as a function: exchange the two sides of the top composition. -/
def swapM : OpTerm → OpTerm
  | .op a b => .op b a
  | e => e

theorem swapM_sound (k : R) (ρ : Nat → R) (e : OpTerm) : denote k ρ (swapM e) = denote k ρ e := by
  cases e <;> simp only [swapM, denote]
  exact CircleOp.circK_comm k _ _

/-- **regroup** as a function: (a ∘ b) ∘ c becomes a ∘ (b ∘ c) at the top. -/
def regroupM : OpTerm → OpTerm
  | .op (.op a b) c => .op a (.op b c)
  | e => e

theorem regroupM_sound (k : R) (ρ : Nat → R) (e : OpTerm) : denote k ρ (regroupM e) = denote k ρ e := by
  match e with
  | .op (.op a b) c => simp only [regroupM, denote]; exact (CircleOp.circK_assoc k _ _ _).symm
  | .op (.var _) _ | .op .zero _ | .var _ | .zero => rfl

/-- **collapse** as a function: composing with 0 does nothing, so 0 ∘ a and a ∘ 0 become a. -/
def collapseM : OpTerm → OpTerm
  | .op .zero a => a
  | .op a .zero => a
  | e => e

theorem collapseM_sound (k : R) (ρ : Nat → R) (e : OpTerm) : denote k ρ (collapseM e) = denote k ρ e := by
  match e with
  | .op .zero a => simp only [collapseM, denote]; rw [CircleOp.circK_comm]; exact (CircleOp.circK_zero k _).symm
  | .op (.var _) .zero | .op (.op _ _) .zero => simp only [collapseM, denote]; exact (CircleOp.circK_zero k _).symm
  | .op (.var _) (.var _) | .op (.var _) (.op _ _) | .op (.op _ _) (.var _) | .op (.op _ _) (.op _ _)
  | .var _ | .zero => rfl

/-! ## 3. The normaliser: leaves into a sorted list -/

/-- The leaves of a tree, left to right, zeros dropped (regroup flattens, collapse drops). -/
def leaves : OpTerm → List Nat
  | .var i => [i]
  | .zero => []
  | .op a b => leaves a ++ leaves b

/-- Put one atom into a sorted list. -/
def insertAtom (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: l => if i ≤ j then i :: j :: l else j :: insertAtom i l

/-- Sort the atoms (swap puts them in order). -/
def sortAtoms : List Nat → List Nat
  | [] => []
  | i :: l => insertAtom i (sortAtoms l)

/-- **The normal form** of a tree: its atoms, sorted. On one dial this is all a chain remembers. -/
def normalForm (e : OpTerm) : List Nat := sortAtoms (leaves e)

/-- What a list of atoms means: compose them all, starting from 0. -/
def denoteList (k : R) (ρ : Nat → R) : List Nat → R
  | [] => 0
  | i :: l => circK k (ρ i) (denoteList k ρ l)

theorem denoteList_append (k : R) (ρ : Nat → R) (l₁ l₂ : List Nat) :
    denoteList k ρ (l₁ ++ l₂) = circK k (denoteList k ρ l₁) (denoteList k ρ l₂) := by
  induction l₁ with
  | nil => simp only [List.nil_append, denoteList]; rw [CircleOp.circK_comm]; exact (CircleOp.circK_zero k _).symm
  | cons i l ih => simp only [List.cons_append, denoteList]; rw [ih, CircleOp.circK_assoc]

theorem leaves_sound (k : R) (ρ : Nat → R) (e : OpTerm) : denote k ρ e = denoteList k ρ (leaves e) := by
  induction e with
  | var i => simp only [denote, leaves, denoteList]; exact (CircleOp.circK_zero k _).symm
  | zero => rfl
  | op a b iha ihb => simp only [denote, leaves]; rw [denoteList_append, iha, ihb]

/-- Swapping two neighbours deep in a chain: x ∘ (y ∘ r) = y ∘ (x ∘ r). -/
theorem swap_inner (k x y r : R) : circK k x (circK k y r) = circK k y (circK k x r) := by
  rw [← CircleOp.circK_assoc, CircleOp.circK_comm k x y, CircleOp.circK_assoc]

theorem insertAtom_sound (k : R) (ρ : Nat → R) (i : Nat) (l : List Nat) :
    denoteList k ρ (insertAtom i l) = denoteList k ρ (i :: l) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [insertAtom]
    split
    · rfl
    · simp only [denoteList] at *; rw [ih]; exact swap_inner k _ _ _

theorem sortAtoms_sound (k : R) (ρ : Nat → R) (l : List Nat) :
    denoteList k ρ (sortAtoms l) = denoteList k ρ l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [sortAtoms]; rw [insertAtom_sound]; simp only [denoteList]; rw [ih]

/-- **Soundness**: a tree means what its normal form means. -/
theorem normalForm_sound (k : R) (ρ : Nat → R) (e : OpTerm) : denote k ρ e = denoteList k ρ (normalForm e) := by
  rw [normalForm, sortAtoms_sound, leaves_sound]

/-- Two chains with the same normal form are equal, on every dial and for every reading of the atoms. -/
theorem eq_of_normalForm_eq (k : R) (ρ : Nat → R) (a b : OpTerm) (h : normalForm a = normalForm b) :
    denote k ρ a = denote k ρ b := by
  rw [normalForm_sound, normalForm_sound k ρ b, h]

end Semiring

/-! ## 4. The tactic: read the goal into trees and run the normaliser -/

open Lean Meta Elab Tactic

/-- Read an expression into a tree on dial `k`, collecting atoms. Compositions on another dial are atoms. -/
partial def reify (k : Expr) (e : Expr) : StateT (Array Expr) MetaM Expr := do
  if e.isAppOfArity ``CircleOp.circK 5 then
    let args := e.getAppArgs
    if ← isDefEq args[2]! k then
      let a ← reify k args[3]!
      let b ← reify k args[4]!
      return mkApp2 (mkConst ``OpTerm.op) a b
  if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).rawNatLit? == some 0 then
    return mkConst ``OpTerm.zero
  let atoms ← get
  match atoms.findIdx? (· == e) with
  | some i => return mkApp (mkConst ``OpTerm.var) (mkNatLit i)
  | none =>
    set (atoms.push e)
    return mkApp (mkConst ``OpTerm.var) (mkNatLit atoms.size)

/-- The first dial an expression composes on, if any. -/
partial def findDial? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``CircleOp.circK 5 then some (e.getArg! 2)
  else match e with
    | .app f a => (findDial? f).orElse fun _ => findDial? a
    | _ => none

/-- **circ_ac**: close a goal `lhs = rhs` between chains of compositions on one dial, equal up to grouping,
    order and composing with 0. It reads both sides into trees, runs the normaliser and compares the sorted lists
    by evaluation; the proof is `eq_of_normalForm_eq`.
    Not an RCL move: the tactic was dropped Dec 12, 2026 as a wrapper; with the `Std.Associative` and `Std.Commutative` instances on `circK k`, `constructive_ac` (page 9.2.5, the choice-free stand-in for core's `ac_rfl`, which reaches choice) does the same up to dropping zeros. -/
elab "circ_ac" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some (α, lhs, rhs) := ty.eq? | throwError "circ_ac: the goal is not an equation"
  let some k := (findDial? lhs).orElse fun _ => findDial? rhs
    | throwError "circ_ac: no composition `circK k _ _` in the goal"
  let ((tl, tr), atoms) ← (do return (← reify k lhs, ← reify k rhs)).run #[]
  let zero ← mkAppOptM ``OfNat.ofNat #[α, mkRawNatLit 0, none]
  let atomList ← mkListLit α atoms.toList
  let ρ ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    mkLambdaFVars #[i] (← mkAppM ``List.getD #[atomList, i, zero])
  let eqNorm ← mkEq (mkApp (mkConst ``normalForm) tl) (mkApp (mkConst ``normalForm) tr)
  let d ← mkDecide eqNorm
  let r ← withAtLeastTransparency .default <| whnf d
  unless r.isConstOf ``true do
    throwError "circ_ac: the two sides differ after regrouping, reordering and dropping zeros"
  let pf ← mkAppM ``eq_of_normalForm_eq #[k, ρ, tl, tr, ← mkDecideProof eqNorm]
  unless ← isDefEq (← inferType pf) ty do
    throwError "circ_ac: could not match the goal with the trees read from it"
  goal.assign pf

/-! ## The tactic at work -/

section Examples
variable {R : Type} [CommSemiring R]

example (k a b c : R) : circK k (circK k a b) c = circK k b (circK k c a) := by circ_ac

example (k a b : R) : circK k (circK k 0 a) (circK k b 0) = circK k b a := by circ_ac

/-- The twist identity from section 2 of ProofMoves, closed by evaluation. -/
example (t x y h k : R) :
    circK t (circK t (circK t x h) (circK t y k)) (circK t x y)
      = circK t (circK t (circK t x h) y) (circK t x (circK t y k)) := by circ_ac

end Examples

end Moves.Reflect
