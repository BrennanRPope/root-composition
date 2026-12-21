/-
  FusedAlgebra.Foundations.Lean_9_2_5__Reflect: the moves as programs on a syntax tree (tree 9.2.5)
  ================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md, section "Moves as programs". Core Lean 4 only.

  Brennan, Dec 9, 2026 (call): a proof move "I really think it's a function"; "closer to a programmatic function
  than ... a mathematical function". This file takes him at his word. A chain of compositions on one dial is
  written as a tree (`OpTerm`), the moves become functions on trees, and each function comes with a proof that it
  never changes what the tree means (`denote`). Running regroup, swap and collapse together is a normaliser: read
  the tree's leaves into a list, drop the zeros and compare what is left as a bag. That is checked by running the
  program, not by searching for a proof. Until Dec 18, 2026 this file had its own normaliser and tactic for one dial
  (`circ_ac`, leaves sorted); on Brennan's yes it merged into `constructive_ac` (page 9.2.5,
  Lean_9_2_5__ConstructiveRing.lean, section 5), which does the same for any operation with
  `Std.Associative`/`Std.Commutative` instances, drops the unit when there is a `Std.LawfulIdentity` instance
  (0 on every dial, ProofMoves), and needs no choice.

  Credit: the tree follows AlgebraicJoint's `OpTerm` (page 3.3.3.3.1, constructors `var` and `op`), cut down to
  one dial with `zero` in place of numbers. The method is reflection, the standard technique behind Lean's
  `ac_rfl`, `ring` and `omega`; nothing here is new as mathematics.

  Sections:
    1. The tree and what it means.
    2. Three moves as functions, each proved sound.
    (The normaliser and tactic, sections 3 and 4 until Dec 18, 2026, are now `constructive_ac`.)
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
  | .var i => .var i
  | .zero => .zero

theorem swapM_sound (k : R) (ρ : Nat → R) (e : OpTerm) : denote k ρ (swapM e) = denote k ρ e := by
  cases e <;> simp only [swapM, denote]
  exact CircleOp.circK_comm k _ _

/-- **regroup** as a function: (a ∘ b) ∘ c becomes a ∘ (b ∘ c) at the top. -/
def regroupM : OpTerm → OpTerm
  | .op (.op a b) c => .op a (.op b c)
  | .op (.var i) c => .op (.var i) c
  | .op .zero c => .op .zero c
  | .var i => .var i
  | .zero => .zero

theorem regroupM_sound (k : R) (ρ : Nat → R) (e : OpTerm) : denote k ρ (regroupM e) = denote k ρ e := by
  match e with
  | .op (.op a b) c => simp only [regroupM, denote]; exact (CircleOp.circK_assoc k _ _ _).symm
  | .op (.var _) _ | .op .zero _ | .var _ | .zero => rfl

/-- **collapse** as a function: composing with 0 does nothing, so 0 ∘ a and a ∘ 0 become a. -/
def collapseM : OpTerm → OpTerm
  | .op .zero a => a
  | .op (.var i) .zero => .var i
  | .op (.op a b) .zero => .op a b
  | .op (.var i) (.var j) => .op (.var i) (.var j)
  | .op (.var i) (.op a b) => .op (.var i) (.op a b)
  | .op (.op a b) (.var j) => .op (.op a b) (.var j)
  | .op (.op a b) (.op c d) => .op (.op a b) (.op c d)
  | .var i => .var i
  | .zero => .zero

theorem collapseM_sound (k : R) (ρ : Nat → R) (e : OpTerm) : denote k ρ (collapseM e) = denote k ρ e := by
  match e with
  | .op .zero a => simp only [collapseM, denote]; rw [CircleOp.circK_comm]; exact (CircleOp.circK_zero k _).symm
  | .op (.var _) .zero | .op (.op _ _) .zero => simp only [collapseM, denote]; exact (CircleOp.circK_zero k _).symm
  | .op (.var _) (.var _) | .op (.var _) (.op _ _) | .op (.op _ _) (.var _) | .op (.op _ _) (.op _ _)
  | .var _ | .zero => rfl

end Semiring

/-! ## The tactic at work -/

section Examples
variable {R : Type} [CommSemiring R]

example (k a b c : R) : circK k (circK k a b) c = circK k b (circK k c a) := by constructive_ac

example (k a b : R) : circK k (circK k 0 a) (circK k b 0) = circK k b a := by constructive_ac

/-- The twist identity from section 2 of ProofMoves, closed by evaluation. -/
example (t x y h k : R) :
    circK t (circK t (circK t x h) (circK t y k)) (circK t x y)
      = circK t (circK t (circK t x h) y) (circK t x (circK t y k)) := by constructive_ac

end Examples

end Moves.Reflect
