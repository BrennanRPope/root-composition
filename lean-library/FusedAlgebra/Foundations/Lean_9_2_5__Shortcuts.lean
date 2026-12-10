/-
  FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts: named chains of moves (tree 9.2.5)
  ==================================================================================

  Brennan, Dec 10, 2026: "If you see common chains of operations we may want to name them and create shortcuts
  like you would in programming".

  Three chains recur often enough to name.

  * **by_lines** (tactic). Prove an equation between elements by going to the lines: lift both sides, push the
    lift through every composition, turn and climb, then regroup and collapse. Before it, six proofs in
    `ProofMoves` opened with the same `apply by_lift; rw [lift_compose, …]`; with it, four of them are one word
    and the other two are one word and one move.
  * **by_slopes** (tactic). Read a statement about slopes 1 + k·a off the lines: write each 1 + k·a as a line's
    slope, push the lift through, multiply slopes. Four proofs in `ProofMoves` spelled this chain out.
  * **chain bound** (theorem). Tonight's Lee–Yang work (page 2.2.5, "The chain form"): when an error is a
    product of links, 1 + F = (1 + x₁)(1 + x₂)…, bound each link by its size and join the sizes with the
    operation itself: |F| ≤ |x₁| ∘₁ |x₂| ∘₁ …, and from below |1 + F| ≥ 1 − (|x₁| ∘₋₁ |x₂| ∘₋₁ …). Here a size
    is any function to the fractions that multiplies, never adds up to more than the parts, and ignores sign
    (an absolute value), so the theorem covers the complex absolute value Lee–Yang uses once Mathlib supplies it.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross

namespace Moves.Shortcuts

open CircleOp SlopeIntercept Lean.Grind Moves Moves.Borrowed

set_option linter.unusedSectionVars false

/-! ## 1. by_lines: lift, push through, regroup, collapse -/

/-- The dial of the first composition, turn or climb in an expression. -/
partial def dialOf? (e : Lean.Expr) : Option Lean.Expr :=
  if e.isAppOfArity ``CircleOp.circK 5 || e.isAppOfArity ``Moves.turn 5 || e.isAppOfArity ``CircleOp.wpow 5 then
    some (e.getArg! 2)
  else match e with
    | .app f a => (dialOf? f).orElse fun _ => dialOf? a
    | _ => none

open Lean Meta Elab Tactic in
/-- **by_lines**: prove `a = b` between elements through their lines: lift both sides, push the lift through
    every composition, turn and climb, then regroup and collapse. If that doesn't finish, the line goal is left
    for one more move (usually `swap`). -/
elab "by_lines" : tactic => withMainContext do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  let some k := dialOf? ty | throwError "by_lines: no composition, turn or climb on a dial in the goal"
  let kStx ← Term.exprToSyntax k
  evalTactic (← `(tactic| (apply by_lift (k := $kStx); simp only [lift_compose, lift_turn, lift_climb, iter_add,
      lift_zero, regroup, collapse_left, collapse_right])))

/-- **by_slopes**: prove a statement about slopes 1 + k·a by reading each as a line's slope. -/
macro "by_slopes" : tactic =>
  `(tactic| simp only [← stretch_lift, lift_compose, lift_turn, stretch_comp])

section Examples
variable {R : Type} [CommSemiring R]

-- The six `by_lift` proofs of `ProofMoves`, with the shortcut.
example (k a b c : R) : circK k (circK k a b) c = circK k a (circK k b c) := by by_lines
example (k a b : R) : circK k a b = circK k b a := by by_lines; rw [swap]
example (k a : R) : circK k a 0 = a := by by_lines
example (k c d v : R) : turn k d (turn k c v) = turn k (circK k c d) v := by by_lines
example (k a : R) (m n : Nat) : wpow k a (m + n) = circK k (wpow k a m) (wpow k a n) := by by_lines
example (k a a' : R) (h : lift k a ⊚ lift k a' = Aff.id) : circK k a a' = 0 := by by_lines; exact h

-- Two of the slope proofs.
example (k a b : R) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by by_slopes
example (k c v : R) : stretch (lift k (turn k c v)) = (1 + k * v) * (1 + k * c) := by by_slopes

-- A four-element regrouping that took a hand chain of five rewrites (`swap_middle`).
example (k a b c d : R) :
    circK k (circK k a b) (circK k c d) = circK k (circK k a c) (circK k b d) := by
  by_lines; rw [← regroup (lift k b), swap k b c, regroup]

end Examples

/-! ## 2. The chain bound: bound each link, join the bounds with the operation -/

section ChainBound
variable {R : Type} [CommRing R]

/-- A size: an absolute value with values in the fractions. -/
structure Size (R : Type) [CommRing R] where
  n : R → Rat
  nonneg : ∀ x, 0 ≤ n x
  mul : ∀ x y, n (x * y) = n x * n y
  add_le : ∀ x y, n (x + y) ≤ n x + n y
  neg : ∀ x, n (-x) = n x
  zero : n 0 = 0
  one : n 1 = 1

theorem mul_le_mul' {a a' b b' : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ a') (h2 : b ≤ b') :
    a * b ≤ a' * b' := by
  have := Rat.mul_le_mul_of_nonneg_left h2 ha
  have hb' : 0 ≤ b' := by grind
  have := Rat.mul_le_mul_of_nonneg_right h1 hb'
  grind

/-- The sizes of a chain's links, joined at k = 1, are never negative. -/
theorem chain_nonneg (N : Size R) : ∀ l : List R, 0 ≤ chain (1 : Rat) (l.map N.n)
  | [] => Rat.le_refl
  | a :: l => by
    simp only [List.map_cons, chain]; unfold circK
    have h1 := N.nonneg a; have h2 := chain_nonneg N l
    have := Rat.mul_nonneg h1 h2; grind

/-- **Chain bound, from above**: the size of a chain at k = 1 is at most its links' sizes joined at k = 1. -/
theorem chain_bound (N : Size R) : ∀ l : List R, N.n (chain 1 l) ≤ chain (1 : Rat) (l.map N.n)
  | [] => by simp only [chain, List.map_nil]; rw [N.zero]; exact Rat.le_refl
  | a :: l => by
    simp only [chain, List.map_cons]; unfold circK
    have ih := chain_bound N l
    have hc := chain_nonneg N l
    have e1 := N.add_le (a + chain 1 l) (1 * a * chain 1 l)
    have e2 := N.add_le a (chain 1 l)
    have e3 := N.mul (1 * a) (chain 1 l)
    have e4 := N.mul 1 a
    have hm := Rat.mul_le_mul_of_nonneg_left ih (N.nonneg a)
    rw [N.one] at e4
    grind

/-- The same, stated for an error F with 1 + F a product of 1 + xᵢ. -/
theorem chain_bound' (N : Size R) (F : R) (l : List R)
    (h : 1 + F = (l.map (fun x => 1 + x)).foldr (· * ·) 1) :
    N.n F ≤ chain (1 : Rat) (l.map N.n) := by
  have hs := stretch_chain (1 : R) l
  simp only [Semiring.one_mul] at hs
  have : F = chain 1 l := by grind
  rw [this]; exact chain_bound N l

/-- A size never drops by more than a link's size: n(1 + x) ≥ 1 − n(x). -/
theorem size_one_add (N : Size R) (x : R) : 1 - N.n x ≤ N.n (1 + x) := by
  have h := N.add_le (1 + x) (-x)
  have e : 1 + x + -x = 1 := by grind
  rw [e, N.one, N.neg] at h; grind

/-- **Chain bound, from below**: if every link has size at most 1, then
    n(1 + chain) ≥ 1 − (the links' sizes joined at k = −1), and that lower bound is never negative. -/
theorem chain_bound_below (N : Size R) : ∀ l : List R, (∀ x ∈ l, N.n x ≤ 1) →
    0 ≤ 1 - chain (-1 : Rat) (l.map N.n) ∧ 1 - chain (-1 : Rat) (l.map N.n) ≤ N.n (1 + chain 1 l)
  | [], _ => by simp only [chain, List.map_nil]; rw [show (1 : R) + 0 = 1 by grind, N.one]; grind
  | a :: l, hl => by
    have ha : N.n a ≤ 1 := hl a (List.mem_cons_self ..)
    have ⟨h0, ih⟩ := chain_bound_below N l (fun x hx => hl x (List.mem_cons_of_mem a hx))
    simp only [chain, List.map_cons]
    have sR := stretch_compose (-1 : Rat) (N.n a) (chain (-1) (l.map N.n))
    have sL := stretch_compose (1 : R) a (chain 1 l)
    simp only [Semiring.one_mul] at sL
    have e : N.n (1 + circK 1 a (chain 1 l)) = N.n (1 + a) * N.n (1 + chain 1 l) := by rw [sL, N.mul]
    have hlow := size_one_add N a
    have hp := mul_le_mul' (show 0 ≤ 1 - N.n a by grind) h0 hlow ih
    have hnn := Rat.mul_nonneg (show 0 ≤ 1 - N.n a by grind) h0
    constructor <;> grind

end ChainBound

end Moves.Shortcuts
