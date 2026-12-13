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

  Brennan, later the same night: "Let's add the shortcuts to our proof language and give them good names", and
  "I thought we were building our pieces as atomic moves". Four more, all as moves over fractions:

  * **chain_bound_by_links** (`chain_bound_by_links`, `chain_bound_by_links_below`; formerly join, `join_above`, `join_below`): the chain bound with any bound per link, not only its exact size.
  * **split** (`size2_cmul`, `turn_cmul`): a number as turn and stretch; stretches multiply and turns compose by
    multiplying arrows, so no logarithm is needed. Split, then join, is the Lee–Yang page's "lift-and-join".
  * **bend** (`bend_double`, `bend_relative`, `bend_from_turn`): curvature = stretch × cos(2 × turn), with a turn
    written as its arrow (c, s), so cos(2 × turn) = c² − s²; a bound on the turn bounds the curvature.
  * **is unimodal** (`IsUnimodal`, `is_unimodal`) and **yield bound by peak** (`yield_bound_by_peak`): a turn that moves one
    way passes the test, and then the values rise to one peak and fall, in steps. (First one move, "one hump".)

  What stays outside core Lean is calculus about particular functions (that sinh along a ray has this curvature,
  or the derivative version of yield bound by peak), which needs the real numbers.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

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
  have := yield_product_monotone_in_one_input .weak .second h2 ha
  have hb' : 0 ≤ b' := by grind
  have := yield_product_monotone_in_one_input .weak .first h1 hb'
  grind

/-- The sizes of a chain's links, joined at k = 1, are never negative. -/
theorem chain_nonneg (N : Size R) : ∀ l : List R, 0 ≤ chain (1 : Rat) (l.map N.n)
  | [] => Rat.le_refl
  | a :: l => by
    simp only [List.map_cons, chain]; unfold circK
    have h1 := N.nonneg a; have h2 := chain_nonneg N l
    have := yield_product_keeps_sign_above_zero .weak h1 h2; grind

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
    have hm := yield_product_monotone_in_one_input .weak .second ih (N.nonneg a)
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
    have hnn := yield_product_keeps_sign_above_zero .weak (show 0 ≤ 1 - N.n a by grind) h0
    constructor <;> grind

end ChainBound

/-! ## 3. join: bound each link by any bound, join the bounds with the operation

  The Lee–Yang page called this chain "lift-and-join": take each link apart into turn and stretch, bound it, and
  join the bounds at k = 1 (from above) or k = −1 (from below). The lift into turn and stretch needs the complex
  logarithm (Mathlib); the join, with any bound per link and not just its exact size, is here. -/

section Join
variable {R : Type} [CommRing R]

/-- **chain_bound_by_links** (from above): links x with bounds e (n(x) ≤ e): the chain of the links is at most the bounds joined
    at k = 1.
    Not an RCL move: the move yield bound by join was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `Finset.prod_le_prod`. -/
theorem chain_bound_by_links (N : Size R) : ∀ l : List (R × Rat), (∀ p ∈ l, N.n p.1 ≤ p.2) →
    0 ≤ chain (1 : Rat) (l.map Prod.snd) ∧ N.n (chain 1 (l.map Prod.fst)) ≤ chain (1 : Rat) (l.map Prod.snd)
  | [], _ => by simp only [chain, List.map_nil]; rw [N.zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | p :: l, hl => by
    have hp : N.n p.1 ≤ p.2 := hl p (List.mem_cons_self ..)
    have ⟨h0, ih⟩ := chain_bound_by_links N l (fun q hq => hl q (List.mem_cons_of_mem p hq))
    simp only [chain, List.map_cons]; unfold circK
    have hn := N.nonneg p.1
    have e1 := N.add_le (p.1 + chain 1 (l.map Prod.fst)) (1 * p.1 * chain 1 (l.map Prod.fst))
    have e2 := N.add_le p.1 (chain 1 (l.map Prod.fst))
    have e3 := N.mul (1 * p.1) (chain 1 (l.map Prod.fst))
    have e4 := N.mul 1 p.1
    rw [N.one] at e4
    have hm := mul_le_mul' hn (N.nonneg _) hp ih
    have hnn := yield_product_keeps_sign_above_zero .weak (show 0 ≤ p.2 by grind) h0
    constructor <;> grind

/-- Old name of `chain_bound_by_links`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem join_above (N : Size R) : ∀ l : List (R × Rat), (∀ p ∈ l, N.n p.1 ≤ p.2) →
    0 ≤ chain (1 : Rat) (l.map Prod.snd) ∧ N.n (chain 1 (l.map Prod.fst)) ≤ chain (1 : Rat) (l.map Prod.snd) := by
  intros; apply chain_bound_by_links <;> assumption

/-- **chain_bound_by_links_below** (from below): if every bound is at most 1, the size of 1 + chain is at least 1 − (the bounds joined
    at k = −1), and that lower bound is never negative. -/
theorem chain_bound_by_links_below (N : Size R) : ∀ l : List (R × Rat), (∀ p ∈ l, N.n p.1 ≤ p.2 ∧ p.2 ≤ 1) →
    0 ≤ 1 - chain (-1 : Rat) (l.map Prod.snd) ∧
      1 - chain (-1 : Rat) (l.map Prod.snd) ≤ N.n (1 + chain 1 (l.map Prod.fst))
  | [], _ => by simp only [chain, List.map_nil]; rw [show (1 : R) + 0 = 1 by grind, N.one]; grind
  | p :: l, hl => by
    have ⟨hp, hp1⟩ := hl p (List.mem_cons_self ..)
    have ⟨h0, ih⟩ := chain_bound_by_links_below N l (fun q hq => hl q (List.mem_cons_of_mem p hq))
    simp only [chain, List.map_cons]
    have sR := stretch_compose (-1 : Rat) p.2 (chain (-1) (l.map Prod.snd))
    have sL := stretch_compose (1 : R) p.1 (chain 1 (l.map Prod.fst))
    simp only [Semiring.one_mul] at sL
    have e : N.n (1 + circK 1 p.1 (chain 1 (l.map Prod.fst)))
        = N.n (1 + p.1) * N.n (1 + chain 1 (l.map Prod.fst)) := by rw [sL, N.mul]
    have hlow := size_one_add N p.1
    have hm := mul_le_mul' (show 0 ≤ 1 - p.2 by grind) h0 (show 1 - p.2 ≤ N.n (1 + p.1) by grind) ih
    have hnn := yield_product_keeps_sign_above_zero .weak (show 0 ≤ 1 - p.2 by grind) h0
    constructor <;> grind

/-- Old name of `chain_bound_by_links_below`, kept so earlier proofs still build (Brennan, Dec 10, 2026: "Rename all"). -/
theorem join_below (N : Size R) : ∀ l : List (R × Rat), (∀ p ∈ l, N.n p.1 ≤ p.2 ∧ p.2 ≤ 1) →
    0 ≤ 1 - chain (-1 : Rat) (l.map Prod.snd) ∧
      1 - chain (-1 : Rat) (l.map Prod.snd) ≤ N.n (1 + chain 1 (l.map Prod.fst)) := by
  intros; apply chain_bound_by_links_below <;> assumption

end Join

/-! ## 4. bend: a turn bound is a curvature bound

  The Lee–Yang page found that along a ray the curvature of the log-size is stretch × cos(2 × turn), where the
  turn A is how far a sinh-type factor turns away from the ray. Deriving that formula needs complex analysis
  (Mathlib). What makes it a shortcut is algebra, and that is here, with a turn written as its unit arrow (c, s):
  the double turn has cosine c² − s² (`bend_double`), the ray's own turn cancels and leaves the relative turn
  (`bend_relative`), and a bound on the turn bounds the curvature (`bend_from_turn`). -/

section Bend

/-- The cosine of twice a turn with unit arrow (c, s). -/
def cos2 (c s : Rat) : Rat := c * c - s * s

/-- A point r·(c, s), squared as a complex number, has real part r²·cos(2 × turn).
    Not an RCL move: the move bend was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `Complex.cos_two_mul`. -/
theorem bend_double (r c s : Rat) : (r * c) * (r * c) - (r * s) * (r * s) = r * r * cos2 c s := by
  unfold cos2; grind

/-- The ray's turn e cancels against the factor's turn f: the real part of e²·conj(f)² is the cosine of twice the
    relative turn, whose arrow is (c·c' + s·s', s·c' − c·s'). -/
theorem bend_relative (c s c' s' : Rat) :
    (c * c - s * s) * (c' * c' - s' * s') + (2 * c * s) * (2 * c' * s')
      = cos2 (c * c' + s * s') (s * c' - c * s') := by
  unfold cos2; grind

/-- **bend**: if the turn's cosine is at least c₀ ≥ 0 (the turn is at most the angle with cosine c₀), the
    curvature stretch × cos(2 × turn) is at least stretch × (2·c₀² − 1). -/
theorem bend_from_turn (stretch c s c₀ : Rat) (hst : 0 ≤ stretch) (hu : c * c + s * s = 1)
    (h0 : 0 ≤ c₀) (hc : c₀ ≤ c) : stretch * (2 * c₀ * c₀ - 1) ≤ stretch * cos2 c s := by
  have hsq := mul_le_mul' h0 h0 hc hc
  have : 2 * c₀ * c₀ - 1 ≤ cos2 c s := by unfold cos2; grind
  exact yield_product_monotone_in_one_input .weak .second this hst

end Bend

/-! ## 5. is unimodal, yield bound by peak: a one-way turn gives one peak

  The Lee–Yang page used this on both sides of the saddle: the slope has the sign of the cosine of a turn that only
  moves one way, so the slope changes sign at most once, and the function rises to one peak and then only falls.
  Brennan, Dec 10, 2026: move names "should be a verb", and "Split it that way": a test, **is unimodal** (the slope
  changes sign at most once, which a one-way turn guarantees), and a step that uses it, **yield bound by peak** (rise
  before, fall after). The two were first one move called "one hump" (`one_sign_change`, `one_hump`).
  Here in steps (values Sᵢ, slopes dᵢ = Sᵢ₊₁ − Sᵢ); the version with derivatives needs the mean value theorem
  (Mathlib). The cosine's sign is written as a threshold T on the turn. -/

section Unimodal

/-- The test: once a slope isn't positive, no later slope is (the slope changes sign at most once). -/
def IsUnimodal (d : Nat → Rat) : Prop := ∀ i j, i ≤ j → d i ≤ 0 → d j ≤ 0

/-- **is unimodal**: a turn that only grows crosses a threshold once, so the test passes.
    (Formerly `one_sign_change`, half of "one hump".) -/
theorem is_unimodal (t d : Nat → Rat) (T : Rat) (ht : ∀ i, t i ≤ t (i + 1))
    (hd : ∀ i, 0 < d i ↔ t i < T) : IsUnimodal d := by
  have mono : ∀ i n, t i ≤ t (i + n) := by
    intro i n; induction n with
    | zero => exact Rat.le_refl
    | succ n ih => exact Rat.le_trans ih (ht (i + n))
  intro i j hij hi
  have hT : ¬ t i < T := fun h => by have := (hd i).2 h; grind
  have hj := mono i (j - i)
  rw [Nat.add_sub_cancel' hij] at hj
  have : ¬ 0 < d j := fun h => by have := (hd j).1 h; grind
  grind

/-- After the first slope that isn't positive, the values never rise again. -/
theorem falls_after (S d : Nat → Rat) (hS : ∀ i, S (i + 1) = S i + d i)
    (once : IsUnimodal d) (i : Nat) (hi : d i ≤ 0) : ∀ n, S (i + n) ≤ S i := by
  intro n; induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have := once i (i + n) (Nat.le_add_right i n) hi
    rw [← Nat.add_assoc, hS]; grind

/-- Before a positive slope, the values only rise. -/
theorem rises_before (S d : Nat → Rat) (hS : ∀ i, S (i + 1) = S i + d i)
    (once : IsUnimodal d) (j : Nat) (hj : 0 < d j) : ∀ i, i ≤ j → S i ≤ S (j + 1) := by
  have pos : ∀ m, m ≤ j → 0 < d m := fun m hm => by
    have := Classical.em (d m ≤ 0)
    rcases this with h | h
    · have := once m j hm h; grind
    · grind
  intro i hi
  have key : ∀ n, i + n ≤ j + 1 → S i ≤ S (i + n) := by
    intro n; induction n with
    | zero => intro _; exact Rat.le_refl
    | succ n ih =>
      intro h
      have := pos (i + n) (by omega)
      rw [← Nat.add_assoc, hS]; have := ih (by omega); grind
  have := key (j + 1 - i) (by omega)
  rwa [Nat.add_sub_cancel' (by omega)] at this

/-- **yield bound by peak**: if the slopes pass the test, the values rise up to the last positive slope and fall after
    the first slope that isn't positive, so the peak bounds them all. (Formerly `one_hump`, the other half.) -/
theorem yield_bound_by_peak (d S : Nat → Rat) (hu : IsUnimodal d) (hS : ∀ i, S (i + 1) = S i + d i) :
    (∀ j, 0 < d j → ∀ i, i ≤ j → S i ≤ S (j + 1)) ∧ (∀ i, d i ≤ 0 → ∀ n, S (i + n) ≤ S i) :=
  ⟨rises_before S d hS hu, falls_after S d hS hu⟩

/-- The two together, as the Lee–Yang page uses them: a one-way turn, then yield bound by peak. -/
example (t d S : Nat → Rat) (T : Rat) (ht : ∀ i, t i ≤ t (i + 1)) (hd : ∀ i, 0 < d i ↔ t i < T)
    (hS : ∀ i, S (i + 1) = S i + d i) :
    (∀ j, 0 < d j → ∀ i, i ≤ j → S i ≤ S (j + 1)) ∧ (∀ i, d i ≤ 0 → ∀ n, S (i + n) ≤ S i) :=
  yield_bound_by_peak d S (is_unimodal t d T ht hd) hS

/-! ### is end peaked, yield bound by end (candidates, Dec 10, 2026)

  Brennan's naming scheme, Dec 10 (call): `is_` for a yes-or-no test, `yield_` for a move that changes no shape and
  hands back a proved fact to assemble later, a plain verb for a move that changes the shape. The mirror of the pair
  above: when the slopes change sign at most once, from falling to rising, the values sink to a valley and climb out,
  so the largest value sits at an end of the range, and the larger end bounds the whole range. -/

/-- The valley test on slopes: once a slope isn't negative, no later slope is. -/
def IsValley (d : Nat → Rat) : Prop := ∀ i j, i ≤ j → 0 ≤ d i → 0 ≤ d j

/-- The largest value of S on a ≤ i ≤ b sits at an end: every value is at most one of the two end values. -/
def IsEndPeaked (S : Nat → Rat) (a b : Nat) : Prop := ∀ i, a ≤ i → i ≤ b → S i ≤ S a ∨ S i ≤ S b

/-- **is end peaked**: values whose slopes pass the valley test have their largest value at an end of any range. -/
theorem is_end_peaked (S d : Nat → Rat) (hS : ∀ i, S (i + 1) = S i + d i) (hv : IsValley d) (a b : Nat) :
    IsEndPeaked S a b := by
  intro i hai hib
  by_cases h : 0 ≤ d i
  · right
    have key : ∀ n, S i ≤ S (i + n) := by
      intro n; induction n with
      | zero => exact Rat.le_refl
      | succ n ih =>
        have := hv i (i + n) (Nat.le_add_right i n) h
        rw [← Nat.add_assoc, hS]; grind
    have := key (b - i); rwa [Nat.add_sub_cancel' hib] at this
  · left
    have neg : ∀ m, m ≤ i → d m < 0 := fun m hm => by
      by_cases hm' : 0 ≤ d m
      · exact absurd (hv m i hm hm') h
      · grind
    have key : ∀ n, a + n ≤ i → S (a + n) ≤ S a := by
      intro n; induction n with
      | zero => intro _; exact Rat.le_refl
      | succ n ih =>
        intro hn
        have := neg (a + n) (by omega)
        rw [← Nat.add_assoc, hS]; have := ih (by omega); grind
    have := key (i - a) (by omega); rwa [Nat.add_sub_cancel' hai] at this

/-- **yield bound by end**: after the test, a bound at both ends bounds the whole range. -/
theorem yield_bound_by_end {S : Nat → Rat} {a b : Nat} {M : Rat} (he : IsEndPeaked S a b) (ha : S a ≤ M)
    (hb : S b ≤ M) : ∀ i, a ≤ i → i ≤ b → S i ≤ M := by
  intro i h1 h2
  rcases he i h1 h2 with h | h <;> grind

end Unimodal

/-! ## 6. split: a number as turn and stretch, without a logarithm

  The first half of "lift-and-join". A point (x, y) of the plane splits into a stretch (its squared size
  x² + y²) and a turn (its direction). No logarithm is needed: stretches multiply and turns compose by
  multiplying arrows, which is the complex product, so a chain of factors splits into a chain of stretches and a
  chain of turns. -/

section Split

/-- The complex product of two points, as pairs of fractions. -/
def cmul (z w : Rat × Rat) : Rat × Rat := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- The squared size (the stretch, squared). -/
def size2 (z : Rat × Rat) : Rat := z.1 * z.1 + z.2 * z.2

/-- **split, stretch part**: squared sizes multiply (Brahmagupta–Fibonacci).
    Not an RCL move: the move split was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `Complex.normSq_mul`. -/
theorem size2_cmul (z w : Rat × Rat) : size2 (cmul z w) = size2 z * size2 w := by
  unfold size2 cmul; simp only; grind

/-- **split, turn part**: unit arrows compose to a unit arrow. -/
theorem turn_cmul (z w : Rat × Rat) (hz : size2 z = 1) (hw : size2 w = 1) : size2 (cmul z w) = 1 := by
  rw [size2_cmul, hz, hw]; grind

/-- The conjugate: the same stretch, the turn backwards. -/
def conj (z : Rat × Rat) : Rat × Rat := (z.1, -z.2)

/-- The relative turn of z against w is z·conj(w), as `bend_relative` uses. -/
theorem relative_turn (c s c' s' : Rat) : cmul (c, s) (conj (c', s')) = (c * c' + s * s', s * c' - c * s') := by
  unfold cmul conj; simp only [Prod.mk.injEq]; constructor <;> grind

end Split

end Moves.Shortcuts
