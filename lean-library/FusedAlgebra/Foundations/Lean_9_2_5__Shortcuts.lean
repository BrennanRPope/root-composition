/-
  FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts: named chains of moves (tree 9.2.5)
  ==================================================================================

  Brennan, Dec 10, 2026: "If you see common chains of operations we may want to name them and create shortcuts
  like you would in programming".

  Three chains recur often enough to name.

  * **yield_equal_chains_by_equal_affine_maps** (tactic). Prove an equation between elements by going to the lines: lift both sides, push the
    lift through every composition, turn and climb, then regroup and collapse. Before it, six proofs in
    `ProofMoves` opened with the same `apply yield_equal_numbers_by_equal_affine_maps; rw [view_as_affine_map_compose, …]`; with it, four of them are one word
    and the other two are one word and one move.
  * **view as composed affine maps, slopes setting** (tactic `view_as_composed_affine_maps slopes`, was by_slopes; it lives in
    `ProofMoves` with its move). Read a statement about slopes 1 + k·a off the lines: write each 1 + k·a as a line's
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
  * **is unimodal** (`is_unimodal`, with a peak or valley setting, `Hump`) and **yield bound by unimodal maximum**
    (`yield_bound_by_unimodal_maximum`): a turn that moves one way passes the test, and then a bound at the one place
    the largest value can sit (the peak, or the two ends of a valley) bounds every value, in steps. (First one move,
    "one hump"; merged Dec 13, 2026 with is end peaked and yield bound by end.)

  What stays outside core Lean is calculus about particular functions (that sinh along a ray has this curvature,
  or the derivative version of yield bound by unimodal maximum), which needs the real numbers.

  Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_7__SlopeIntercept
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Shortcuts

open CircleOp SlopeIntercept Lean.Grind Moves Moves.Borrowed

set_option linter.unusedSectionVars false

/-! ## 1. yield_equal_chains_by_equal_affine_maps: lift, push through, regroup, collapse -/

/-- The dial of the first composition, turn or climb in an expression. -/
partial def dialOf? (e : Lean.Expr) : Option Lean.Expr :=
  if e.isAppOfArity ``CircleOp.circK 5 || e.isAppOfArity ``CircleOp.wpow 5 then
    some (e.getArg! 2)
  else match e with
    | .app f a => (dialOf? f).orElse fun _ => dialOf? a
    | _ => none

open Lean Meta Elab Tactic in
/-- **yield_equal_chains_by_equal_affine_maps**: prove `a = b` between elements through their lines: lift both sides, push the lift through
    every composition, turn and climb, then regroup and collapse. If that doesn't finish, the line goal is left
    for one more move (usually `swap`).
    Plain words: Prove two numbers equal by looking at both as lines and checking the lines match.
    Formal: a tactic: rewrites a goal a = b between elements on a dial by `view_as_affine_map`, pushes the view through every composition, turn and climb (`carry`), regroups and closes by `yield_equal_numbers_by_equal_affine_maps`; an unfinished line goal is left open.
    Was: by_lines (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Standard terms: faithful representation, equal images mean equal inputs (algebra; Mathlib `Function.Injective`); comparing by canonical form (computer science).
    Was: yield equal chains by equal lines (naming pass, Dec 14, 2026: "All of them").
-/
elab "yield_equal_chains_by_equal_affine_maps" : tactic => withMainContext do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  let some k := dialOf? ty | throwError "yield_equal_chains_by_equal_affine_maps: no composition or climb on a dial in the goal"
  let kStx ← Term.exprToSyntax k
  evalTactic (← `(tactic| (apply yield_equal_numbers_by_equal_affine_maps (k := $kStx); simp only [view_as_affine_map_compose, yield_affine_map_of_composition_power_equal_iterated_affine_map, iter_add,
      view_as_affine_map_zero, SlopeIntercept.Aff.comp_assoc, SlopeIntercept.Aff.id_comp, SlopeIntercept.Aff.comp_id])))

section Examples
variable {R : Type} [CommSemiring R]

-- The six `yield_equal_numbers_by_equal_affine_maps` proofs of `ProofMoves`, with the shortcut.
example (k a b c : R) : circK k (circK k a b) c = circK k a (circK k b c) := by yield_equal_chains_by_equal_affine_maps
example (k a b : R) : circK k a b = circK k b a := by yield_equal_chains_by_equal_affine_maps; rw [yield_commutator_equal_translation_by_cross_product_same_dial]
example (k a : R) : circK k a 0 = a := by yield_equal_chains_by_equal_affine_maps
example (k c d v : R) : circK k (circK k v c) d = circK k v (circK k c d) := by yield_equal_chains_by_equal_affine_maps
example (k a : R) (m n : Nat) : wpow k a (m + n) = circK k (wpow k a m) (wpow k a n) := by yield_equal_chains_by_equal_affine_maps
example (k a a' : R) (h : view_as_affine_map k a ⊚ view_as_affine_map k a' = Aff.id) : circK k a a' = 0 := by yield_equal_chains_by_equal_affine_maps; exact h

-- Two of the slope proofs.
example (k a b : R) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by view_as_composed_affine_maps slopes
example (k c v : R) : (view_as_affine_map k (circK k v c)).slope = (1 + k * v) * (1 + k * c) := by view_as_composed_affine_maps slopes

-- A four-element regrouping that took a hand chain of five rewrites (`swap_middle`).
example (k a b c d : R) :
    circK k (circK k a b) (circK k c d) = circK k (circK k a c) (circK k b d) := by
  yield_equal_chains_by_equal_affine_maps; rw [← SlopeIntercept.Aff.comp_assoc (view_as_affine_map k b), yield_commutator_equal_translation_by_cross_product_same_dial k b c, SlopeIntercept.Aff.comp_assoc]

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
  have hb' : 0 ≤ b' := by constructive_linarith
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
  have e : 1 + x + -x = 1 := by constructive_ring
  rw [e, N.one, N.neg] at h; constructive_linarith

/-- **Chain bound, from below**: if every link has size at most 1, then
    n(1 + chain) ≥ 1 − (the links' sizes joined at k = −1), and that lower bound is never negative. -/
theorem chain_bound_below (N : Size R) : ∀ l : List R, (∀ x ∈ l, N.n x ≤ 1) →
    0 ≤ 1 - chain (-1 : Rat) (l.map N.n) ∧ 1 - chain (-1 : Rat) (l.map N.n) ≤ N.n (1 + chain 1 l)
  | [], _ => by simp only [chain, List.map_nil]; rw [show (1 : R) + 0 = 1 by constructive_ring, N.one]; grind
  | a :: l, hl => by
    have ha : N.n a ≤ 1 := hl a (List.mem_cons_self ..)
    have ⟨h0, ih⟩ := chain_bound_below N l (fun x hx => hl x (List.mem_cons_of_mem a hx))
    simp only [chain, List.map_cons]
    have sR := CircleOp.circK_lift (-1 : Rat) (N.n a) (chain (-1) (l.map N.n))
    have sL := CircleOp.circK_lift (1 : R) a (chain 1 l)
    simp only [Semiring.one_mul] at sL
    have e : N.n (1 + circK 1 a (chain 1 l)) = N.n (1 + a) * N.n (1 + chain 1 l) := by rw [sL, N.mul]
    have hlow := size_one_add N a
    have hp := mul_le_mul' (show 0 ≤ 1 - N.n a by constructive_linarith) h0 hlow ih
    have hnn := yield_product_keeps_sign_above_zero .weak (show 0 ≤ 1 - N.n a by constructive_linarith) h0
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
    have hnn := yield_product_keeps_sign_above_zero .weak (show 0 ≤ p.2 by constructive_linarith) h0
    constructor <;> grind

-- `join_above`: same statement as `Moves.Shortcuts.chain_bound_by_links`, kept there (one proof per fact, Dec 17, 2026).

/-- **chain_bound_by_links_below** (from below): if every bound is at most 1, the size of 1 + chain is at least 1 − (the bounds joined
    at k = −1), and that lower bound is never negative. -/
theorem chain_bound_by_links_below (N : Size R) : ∀ l : List (R × Rat), (∀ p ∈ l, N.n p.1 ≤ p.2 ∧ p.2 ≤ 1) →
    0 ≤ 1 - chain (-1 : Rat) (l.map Prod.snd) ∧
      1 - chain (-1 : Rat) (l.map Prod.snd) ≤ N.n (1 + chain 1 (l.map Prod.fst))
  | [], _ => by simp only [chain, List.map_nil]; rw [show (1 : R) + 0 = 1 by constructive_ring, N.one]; grind
  | p :: l, hl => by
    have ⟨hp, hp1⟩ := hl p (List.mem_cons_self ..)
    have ⟨h0, ih⟩ := chain_bound_by_links_below N l (fun q hq => hl q (List.mem_cons_of_mem p hq))
    simp only [chain, List.map_cons]
    have sR := CircleOp.circK_lift (-1 : Rat) p.2 (chain (-1) (l.map Prod.snd))
    have sL := CircleOp.circK_lift (1 : R) p.1 (chain 1 (l.map Prod.fst))
    simp only [Semiring.one_mul] at sL
    have e : N.n (1 + circK 1 p.1 (chain 1 (l.map Prod.fst)))
        = N.n (1 + p.1) * N.n (1 + chain 1 (l.map Prod.fst)) := by rw [sL, N.mul]
    have hlow := size_one_add N p.1
    have hm := mul_le_mul' (show 0 ≤ 1 - p.2 by constructive_linarith) h0 (show 1 - p.2 ≤ N.n (1 + p.1) by constructive_linarith) ih
    have hnn := yield_product_keeps_sign_above_zero .weak (show 0 ≤ 1 - p.2 by constructive_linarith) h0
    constructor <;> grind

-- `join_below`: same statement as `Moves.Shortcuts.chain_bound_by_links_below`, kept there (one proof per fact, Dec 17, 2026).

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
  unfold cos2; constructive_ring

/-- The ray's turn e cancels against the factor's turn f: the real part of e²·conj(f)² is the cosine of twice the
    relative turn, whose arrow is (c·c' + s·s', s·c' − c·s'). -/
theorem bend_relative (c s c' s' : Rat) :
    (c * c - s * s) * (c' * c' - s' * s') + (2 * c * s) * (2 * c' * s')
      = cos2 (c * c' + s * s') (s * c' - c * s') := by
  unfold cos2; constructive_ring

/-- **bend**: if the turn's cosine is at least c₀ ≥ 0 (the turn is at most the angle with cosine c₀), the
    curvature stretch × cos(2 × turn) is at least stretch × (2·c₀² − 1). -/
theorem bend_from_turn (stretch c s c₀ : Rat) (hst : 0 ≤ stretch) (hu : c * c + s * s = 1)
    (h0 : 0 ≤ c₀) (hc : c₀ ≤ c) : stretch * (2 * c₀ * c₀ - 1) ≤ stretch * cos2 c s := by
  have hsq := mul_le_mul' h0 h0 hc hc
  have : 2 * c₀ * c₀ - 1 ≤ cos2 c s := by unfold cos2; constructive_linarith
  exact yield_product_monotone_in_one_input .weak .second this hst

end Bend

/-! ## 5. is unimodal, yield bound by unimodal maximum: a one-way turn gives one hump

  The Lee–Yang page used this on both sides of the saddle: the slope has the sign of the cosine of a turn that only
  moves one way, so the slope changes sign at most once, and the function rises to one peak and then only falls.
  Brennan, Dec 10, 2026: move names "should be a verb", and "Split it that way": a test, **is unimodal** (the slope
  changes sign at most once, which a one-way turn guarantees), and a step that uses it, **yield bound by peak** (rise
  before, fall after). The two were first one move called "one hump" (`one_sign_change`, `one_hump`).
  Dec 13, 2026 move review (Brennan: "Merge them"): the valley pair (is end peaked, yield bound by end) became the
  `.valley` setting of the same two moves, and the bound became **yield bound by unimodal maximum**.
  Here in steps (values Sᵢ, slopes dᵢ = Sᵢ₊₁ − Sᵢ); the version with derivatives needs the mean value theorem
  (Mathlib). The cosine's sign is written as a threshold T on the turn. -/

section Unimodal

/-- The peak test on slopes: once a slope isn't positive, no later slope is (the slope changes sign at most once). -/
def IsUnimodal (d : Nat → Rat) : Prop := ∀ i j, i ≤ j → d i ≤ 0 → d j ≤ 0

/-- The valley test on slopes: once a slope isn't negative, no later slope is. -/
def IsValley (d : Nat → Rat) : Prop := ∀ i j, i ≤ j → 0 ≤ d i → 0 ≤ d j

/-- Which way the one hump goes: `peak` rises then falls, `valley` falls then rises. -/
inductive Hump | peak | valley

/-- The sign a slope has before the turn: positive before a peak, negative before a valley. -/
def Hump.early : Hump → Rat → Prop
  | .peak, x => 0 < x
  | .valley, x => x < 0

/-- The one-sign-change test for each hump setting. -/
def IsUnimodalWith : Hump → (Nat → Rat) → Prop
  | .peak, d => IsUnimodal d
  | .valley, d => IsValley d

/-- Where the largest value on a ≤ i ≤ b can sit. For a peak: the first index from a whose slope isn't positive
    (or b, if every slope on the way is positive). For a valley: either end. -/
def Hump.top : Hump → (Nat → Rat) → Nat → Nat → Nat → Prop
  | .peak, d, a, b, j => a ≤ j ∧ j ≤ b ∧ (∀ k, a ≤ k → k < j → 0 < d k) ∧ (j < b → d j ≤ 0)
  | .valley, _, a, b, j => j = a ∨ j = b

/-- **is unimodal** (move; merged Dec 13, 2026 with *is end peaked*, Brennan: "Merge them").

    Plain words: if a turn only moves one way, the slope can change sign at most once, so the values make a single
    hump. The setting says which way the hump goes: a peak (up, then down) or a valley (down, then up).

    Formal: for a nondecreasing sequence tᵢ and a threshold T, if the slope dᵢ has its early sign (positive for
    `.peak`, negative for `.valley`) exactly when tᵢ < T, then d changes sign at most once:
    `IsUnimodalWith hump d`.

    Settings: `.peak` is the old *is unimodal* (`IsUnimodal`, formerly `one_sign_change`); `.valley` is the old
    *is end peaked* test (`IsValley`).

    Example: `is_unimodal .peak t d T ht hd : IsUnimodal d`. -/
theorem is_unimodal (hump : Hump) (t d : Nat → Rat) (T : Rat) (ht : ∀ i, t i ≤ t (i + 1))
    (hd : ∀ i, hump.early (d i) ↔ t i < T) : IsUnimodalWith hump d := by
  have mono : ∀ i n, t i ≤ t (i + n) := by
    intro i n; induction n with
    | zero => exact Rat.le_refl
    | succ n ih => exact Rat.le_trans ih (ht (i + n))
  have mono2 : ∀ i j, i ≤ j → t i ≤ t j := fun i j h => by
    have := mono i (j - i); rwa [Nat.add_sub_cancel' h] at this
  cases hump with
  | peak =>
    simp only [Hump.early] at hd
    intro i j hij hi
    have hT : ¬ t i < T := fun h => by have := (hd i).2 h; constructive_linarith
    have := mono2 i j hij
    have : ¬ 0 < d j := fun h => by have := (hd j).1 h; constructive_linarith
    constructive_linarith
  | valley =>
    simp only [Hump.early] at hd
    intro i j hij hi
    have hT : ¬ t i < T := fun h => by have := (hd i).2 h; constructive_linarith
    have := mono2 i j hij
    have : ¬ d j < 0 := fun h => by have := (hd j).1 h; constructive_linarith
    constructive_linarith

/-- After the first slope that isn't positive, the values never rise again. -/
theorem falls_after (S d : Nat → Rat) (hS : ∀ i, S (i + 1) = S i + d i)
    (once : IsUnimodal d) (i : Nat) (hi : d i ≤ 0) : ∀ n, S (i + n) ≤ S i := by
  intro n; induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have := once i (i + n) (Nat.le_add_right i n) hi
    rw [← Nat.add_assoc, hS]; constructive_linarith

/-- Before a positive slope, the values only rise. -/
theorem rises_before (S d : Nat → Rat) (hS : ∀ i, S (i + 1) = S i + d i)
    (once : IsUnimodal d) (j : Nat) (hj : 0 < d j) : ∀ i, i ≤ j → S i ≤ S (j + 1) := by
  have pos : ∀ m, m ≤ j → 0 < d m := fun m hm => by
    have := Classical.em (d m ≤ 0)
    rcases this with h | h
    · have := once m j hm h; constructive_linarith
    · constructive_linarith
  intro i hi
  have key : ∀ n, i + n ≤ j + 1 → S i ≤ S (i + n) := by
    intro n; induction n with
    | zero => intro _; exact Rat.le_refl
    | succ n ih =>
      intro h
      have := pos (i + n) (by constructive_linarith)
      rw [← Nat.add_assoc, hS]; have := ih (by constructive_linarith); constructive_linarith
  have := key (j + 1 - i) (by constructive_linarith)
  rwa [Nat.add_sub_cancel' (by constructive_linarith)] at this

/-- Under the valley test, every value on a ≤ i ≤ b is at most one of the two end values.
    (Formerly the move *is end peaked*; its conclusion now lives in `yield_bound_by_unimodal_maximum`.) -/
theorem end_peaked_of_valley (S d : Nat → Rat) (hS : ∀ i, S (i + 1) = S i + d i) (hv : IsValley d) (a b : Nat) :
    ∀ i, a ≤ i → i ≤ b → S i ≤ S a ∨ S i ≤ S b := by
  intro i hai hib
  by_cases h : 0 ≤ d i
  · right
    have key : ∀ n, S i ≤ S (i + n) := by
      intro n; induction n with
      | zero => exact Rat.le_refl
      | succ n ih =>
        have := hv i (i + n) (Nat.le_add_right i n) h
        rw [← Nat.add_assoc, hS]; constructive_linarith
    have := key (b - i); rwa [Nat.add_sub_cancel' hib] at this
  · left
    have neg : ∀ m, m ≤ i → d m < 0 := fun m hm => by
      by_cases hm' : 0 ≤ d m
      · exact absurd (hv m i hm hm') h
      · constructive_linarith
    have key : ∀ n, a + n ≤ i → S (a + n) ≤ S a := by
      intro n; induction n with
      | zero => intro _; exact Rat.le_refl
      | succ n ih =>
        intro hn
        have := neg (a + n) (by constructive_linarith)
        rw [← Nat.add_assoc, hS]; have := ih (by constructive_linarith); constructive_linarith
    have := key (i - a) (by constructive_linarith); rwa [Nat.add_sub_cancel' hai] at this

/-- The first index from a, up to a + n, where P holds (core Lean has no `Nat.find`). -/
theorem first_index_from (P : Nat → Prop) (a : Nat) :
    ∀ n, (∃ k, a ≤ k ∧ k ≤ a + n ∧ P k) → ∃ m, a ≤ m ∧ m ≤ a + n ∧ P m ∧ ∀ k, a ≤ k → k < m → ¬ P k := by
  intro n; induction n with
  | zero =>
    intro ⟨k, h1, h2, hk⟩
    exact ⟨k, h1, h2, hk, fun k' h1' h2' => absurd h2' (by constructive_linarith)⟩
  | succ n ih =>
    intro ⟨k, h1, h2, hk⟩
    rcases Classical.em (∃ k, a ≤ k ∧ k ≤ a + n ∧ P k) with hsm | hsm
    · obtain ⟨m, hm1, hm2, hm, hmin⟩ := ih hsm
      exact ⟨m, hm1, by constructive_linarith, hm, hmin⟩
    · refine ⟨k, h1, h2, hk, fun k' h1' h2' hk' => hsm ⟨k', h1', by constructive_linarith, hk'⟩⟩

/-- **yield bound by unimodal maximum** (move; merged Dec 13, 2026 from *yield bound by peak* and *yield bound by
    end*, Brennan: "Merge them").

    Plain words: when the values make a single hump, you only have to check the one place the largest value can be.
    For a peak that is the top of the hill; for a valley it is the two ends. A bound there bounds the whole range.

    Formal: let Sᵢ₊₁ = Sᵢ + dᵢ with `IsUnimodalWith hump d`. If S j ≤ M at every j with `hump.top d a b j`, then
    S i ≤ M for every a ≤ i ≤ b.

    Settings: `.peak` is the old *yield bound by peak* (rise up to the peak, fall after it); `.valley` is the old
    *yield bound by end* (a bound at both ends bounds the range).

    Example: `yield_bound_by_unimodal_maximum .valley S d hS hv a b M hM i h1 h2 : S i ≤ M`. -/
theorem yield_bound_by_unimodal_maximum (hump : Hump) (S d : Nat → Rat) (hS : ∀ i, S (i + 1) = S i + d i)
    (hu : IsUnimodalWith hump d) (a b : Nat) (M : Rat) (hM : ∀ j, hump.top d a b j → S j ≤ M) :
    ∀ i, a ≤ i → i ≤ b → S i ≤ M := by
  intro i hai hib
  cases hump with
  | valley =>
    rcases end_peaked_of_valley S d hS hu a b i hai hib with h | h
    · exact Rat.le_trans h (hM a (Or.inl rfl))
    · exact Rat.le_trans h (hM b (Or.inr rfl))
  | peak =>
    obtain ⟨m, hm1, hm2, hm, hmin⟩ := first_index_from (fun k => k = b ∨ d k ≤ 0) a (b - a)
      ⟨b, by constructive_linarith, by constructive_linarith, Or.inl rfl⟩
    have hmb : m ≤ b := by constructive_linarith
    have hpos : ∀ k, a ≤ k → k < m → 0 < d k := fun k h1 h2 => by
      have := hmin k h1 h2; grind
    have htop : Hump.top .peak d a b m :=
      ⟨hm1, hmb, hpos, fun hlt => by rcases hm with h | h <;> constructive_linarith⟩
    have hSm := hM m htop
    have hu' : IsUnimodal d := hu
    refine Rat.le_trans ?_ hSm
    by_cases him : i ≤ m
    · by_cases heq : i = m
      · subst heq; exact Rat.le_refl
      · have h1 := rises_before S d hS hu' (m - 1) (hpos (m - 1) (by omega) (by omega)) i (by omega)
        rwa [show m - 1 + 1 = m by omega] at h1
    · have hdm : d m ≤ 0 := htop.2.2.2 (by constructive_linarith)
      have h1 := falls_after S d hS hu' m hdm (i - m)
      rwa [Nat.add_sub_cancel' (by constructive_linarith)] at h1

/-- As the Lee–Yang page uses them: a one-way turn, then the peak setting. -/
example (t d S : Nat → Rat) (T : Rat) (ht : ∀ i, t i ≤ t (i + 1)) (hd : ∀ i, 0 < d i ↔ t i < T)
    (hS : ∀ i, S (i + 1) = S i + d i) (a b : Nat) (M : Rat) (hM : ∀ j, Hump.top .peak d a b j → S j ≤ M) :
    ∀ i, a ≤ i → i ≤ b → S i ≤ M :=
  yield_bound_by_unimodal_maximum .peak S d hS (is_unimodal .peak t d T ht hd) a b M hM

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
  unfold size2 cmul; simp only; constructive_ring

/-- **split, turn part**: unit arrows compose to a unit arrow. -/
theorem turn_cmul (z w : Rat × Rat) (hz : size2 z = 1) (hw : size2 w = 1) : size2 (cmul z w) = 1 := by
  rw [size2_cmul, hz, hw]; constructive_ring

/-- The conjugate: the same stretch, the turn backwards. -/
def conj (z : Rat × Rat) : Rat × Rat := (z.1, -z.2)

/-- The relative turn of z against w is z·conj(w), as `bend_relative` uses. -/
theorem relative_turn (c s c' s' : Rat) : cmul (c, s) (conj (c', s')) = (c * c' + s * s', s * c' - c * s') := by
  unfold cmul conj; simp only [Prod.mk.injEq]; constructor <;> constructive_ring

end Split

end Moves.Shortcuts
