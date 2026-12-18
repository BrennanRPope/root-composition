/-
  FusedAlgebra.Foundations.Lean_9_2_5_4__Limits: limits in moves (tree 9.2.5.4)

  Brennan, Dec 12, 2026 (relayed): "Work out limits". The gap under the Lee–Yang bounds (docs/LEE-YANG-BOUNDS.md):
  core Lean has fractions but no real-number type, so exp, log, cos, Gamma and integrals were out of reach, and a bound
  proved for "every finite cut" of a series could not be said of the function itself.

  **The idea.** A number that fractions can't hit exactly is given by its brackets: a lower fraction and an upper
  fraction for every step n, the lower ones only climbing, the upper ones only coming down, and the gap between them
  getting as small as you like. The number is what the brackets close on. Nothing infinite is stored: every step is a
  pair of fractions, in keeping with the finite, rational core (real models as its limit).

  **Order.** x ≤ y means every lower cut of x sits under every upper cut of y (same step index; the bracket's own
  order gives every pair of steps). `le_trans` is the one place the narrowing is used, and it is what makes this an
  order on the numbers rather than on the lists of cuts.

  **The moves (candidates).**
  * **yield upper bound of limit by every lower bracket end**: if every lower cut of x is at most q, then x ≤ q.
  * **yield lower bound of limit by every upper bracket end**: if every upper cut of x is at least q, then q ≤ x.
  These are the bridge from "every finite cut" to "the limit". With the order defined by cuts they are one line each,
  which is the point: once a number is its brackets, a bound on every cut is a bound on the number.

  **First use: e.** The brackets are the ones page 0.3.1 already proved (s N climbs, u N = s N + 1/(N!·N) comes down,
  every staircase (1 + 1/n)ⁿ sits under every u N). Packaged here as a number: e ≤ 3, every staircase ≤ e, and
  2.7182818 ≤ e ≤ 2.7182819, each by one of the two moves.

  Known math: nested intervals (Cantor, Weierstrass, Bolzano; the completeness of the real line). Mathlib builds the
  reals as Cauchy sequences (`Real`, `CauSeq`) and has `le_of_tendsto`, `ge_of_tendsto`, `ciSup_le`. Ours: brackets of
  fractions with no real-number type underneath, in core Lean, and the two moves. Core Lean only, no `sorry`.
-/
import FusedAlgebra.Topics.Lean_0_3_1__E
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Limits

open CircleOp.E CircleOp.Cube

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-- A number given by shrinking brackets of fractions: lower cuts that only climb, upper cuts that only come down,
    lower under upper at every step, and a gap that gets as small as you like. The ends are taken from an ordered
    field α (Dec 18, 2026, docs/CHOICE-FREE.md): the fractions page 9.2.5.7 builds, or core Lean's `Rat`, which the
    number pages still use (`Bracket Rat`). -/
structure Bracket (α : Type) [Sub α] [Zero α] [LE α] [LT α] where
  /-- **lo**: the lower cuts of the bracket.
      Plain words: The lower ends of a run of fractions that pins a number, rising step by step.
      Formal: lo : ℕ → α with lo n ≤ lo (n + 1) (`lo_up`) and lo n ≤ hi n (`lo_le_hi`).
      Standard terms: lower Dedekind cut, lower bound of a nested-interval sequence. -/
  lo : Nat → α
  /-- **hi**: the upper cuts of the bracket.
      Plain words: The upper ends of the same run, falling step by step.
      Formal: hi : ℕ → α with hi (n + 1) ≤ hi n (`hi_down`) and lo n ≤ hi n (`lo_le_hi`).
      Standard terms: upper Dedekind cut, upper bound of a nested-interval sequence. -/
  hi : Nat → α
  lo_le_hi : ∀ n, lo n ≤ hi n
  lo_up : ∀ n, lo n ≤ lo (n + 1)
  hi_down : ∀ n, hi (n + 1) ≤ hi n
  /-- **narrows**: the gap closes.
      Plain words: The gap between the ends gets below any fraction, so the bracket pins one number with no real
      numbers underneath.
      Formal: ∀ ε : α, 0 < ε → ∃ n, hi n − lo n ≤ ε.
      Standard terms: nested intervals with lengths tending to zero (analysis); interval arithmetic convergence
      (computer science). -/
  narrows : ∀ ε : α, 0 < ε → ∃ n, hi n - lo n ≤ ε

namespace Bracket

section Data
variable {α : Type} [Sub α] [Zero α] [LE α] [LT α]

/-- x ≤ y: every lower cut of x sits under the upper cut of y at the same step. -/
def Le (x y : Bracket α) : Prop := ∀ n, x.lo n ≤ y.hi n

instance : LE (Bracket α) := ⟨Le⟩

theorem le_refl (x : Bracket α) : x ≤ x := x.lo_le_hi

end Data

section Order
variable {α : Type} [Sub α] [Zero α] [LE α] [LT α] [Std.IsPreorder α]

theorem lo_mono (x : Bracket α) {n m : Nat} (h : n ≤ m) : x.lo n ≤ x.lo m := by
  induction m with
  | zero => have : n = 0 := by constructive_linarith
            subst this; exact Std.IsPreorder.le_refl _
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · exact Std.IsPreorder.le_trans _ _ _ (ih (by constructive_linarith)) (x.lo_up m)
    · have : n = m + 1 := by constructive_linarith
      subst this; exact Std.IsPreorder.le_refl _

theorem hi_anti (x : Bracket α) {n m : Nat} (h : n ≤ m) : x.hi m ≤ x.hi n := by
  induction m with
  | zero => have : n = 0 := by constructive_linarith
            subst this; exact Std.IsPreorder.le_refl _
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · exact Std.IsPreorder.le_trans _ _ _ (x.hi_down m) (ih (by constructive_linarith))
    · have : n = m + 1 := by constructive_linarith
      subst this; exact Std.IsPreorder.le_refl _

/-- Every lower cut sits under every upper cut, whatever the two steps. -/
theorem lo_le_hi_any (x : Bracket α) (n m : Nat) : x.lo n ≤ x.hi m :=
  Std.IsPreorder.le_trans _ _ _ (x.lo_mono (Nat.le_max_left n m))
    (Std.IsPreorder.le_trans _ _ _ (x.lo_le_hi (max n m)) (x.hi_anti (Nat.le_max_right n m)))

end Order

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- A fraction as a number: both cuts are the fraction itself. -/
def ofRat (q : α) : Bracket α where
  lo _ := q
  hi _ := q
  lo_le_hi _ := OrderedFieldFacts.le_refl
  lo_up _ := OrderedFieldFacts.le_refl
  hi_down _ := OrderedFieldFacts.le_refl
  narrows _ hε := ⟨0, by constructive_linarith⟩


/-- The order chains. This is where the narrowing is used: if x's cut stood above z's by a gap g, take a step where
    y's bracket is narrower than g; there x's cut is under y's top, y's bottom is under z's top, and the two ends
    cannot be more than g apart. -/
theorem le_trans {x y z : Bracket α} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  intro n
  apply OrderedFieldFacts.le_of_lt_imp_false
  intro hgap
  have h2 : (0 : α) < 2 := by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
  have hgap' : 0 < x.lo n - z.hi n := by constructive_linarith
  have hpos : 0 < (x.lo n - z.hi n) / 2 := by
    rw [OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_pos hgap' (OrderedFieldFacts.inv_pos_of_pos h2)
  have hhalf : (x.lo n - z.hi n) / 2 * 2 = x.lo n - z.hi n :=
    OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ne_of_gt h2)
  obtain ⟨m, hm⟩ := y.narrows ((x.lo n - z.hi n) / 2) hpos
  have w1 := y.lo_mono (Nat.le_max_right n m)
  have w2 := y.hi_anti (Nat.le_max_right n m)
  have a1 := x.lo_mono (Nat.le_max_left n m)
  have a2 := hxy (max n m)
  have a3 := hyz (max n m)
  have a4 := z.hi_anti (Nat.le_max_left n m)
  generalize (x.lo n - z.hi n) / 2 = g at *
  constructive_linarith

end Generic

/-- The bracket end on the far side of a line: the upper ends of x for `above`, the lower ends for `below`. A number is
    on a side of q when every one of its far-side ends is. -/
@[reducible] def _root_.Moves.LineSide.farEnd {α : Type} [Sub α] [Zero α] [LE α] [LT α] :
    LineSide → Bracket α → Nat → α
  | .above, x => x.hi
  | .below, x => x.lo

section Generic2
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- `side.holdsNumber q x`: the number x is on that side of the fraction q (q ≤ x for `above`, x ≤ q for `below`). -/
@[reducible] def _root_.Moves.LineSide.holdsNumber : LineSide → α → Bracket α → Prop
  | .above, q, x => ofRat q ≤ x
  | .below, q, x => x ≤ ofRat q

/-- **yield bound of limit by every bracket end** (candidate; merges yield upper bound of limit by every lower bracket end
    and yield lower bound of limit by every upper bracket end, Brennan, Dec 14, 2026: "As long as they're maintaining
    their single responsibility", "Just having different parameters"). One action, a limit keeps a bound; the side is
    the parameter.
    Interface: takes a side (`LineSide`: `below` for an upper bound, `above` for a lower bound), a number x (its
    brackets) and a fraction q, with every far-side bracket end of x on that side of q; returns x on that side of q.
    Plain words: If every upper end of a number's shrinking brackets is at least q, the number itself is at least q; if
    every lower end is at most q, the number is at most q.
    Formal: for side : LineSide, x : Bracket α and q : α, (∀ n, side.holds q (side.farEnd x n)) → side.holdsNumber q x;
    `below` reads (∀ n, x.lo n ≤ q) → x ≤ ofRat q, `above` reads (∀ n, q ≤ x.hi n) → ofRat q ≤ x.
    Settings: upper bound is `below` (`yield_upper_bound_of_limit_by_every_lower_bracket_end`); lower bound is `above`
    (`yield_lower_bound_of_limit_by_every_upper_bracket_end`).
    Familiar terms: a limit keeps non-strict bounds; the least upper bound of the lower ends is at most q (supremum
    bound), the greatest lower bound of the upper ends is at least q (infimum bound).
    Standard terms: a limit keeps non-strict bounds (analysis; Mathlib `le_of_tendsto`, `ge_of_tendsto`, on the real
    numbers); interval and ball arithmetic (computer science, numerical computing).
    Was: yield upper bound of limit by every lower bracket end and yield lower bound of limit by every upper bracket
    end (merged Dec 14, 2026). -/
theorem yield_bound_of_limit_by_every_bracket_end (side : LineSide) (x : Bracket α) (q : α)
    (h : ∀ n, side.holds q (side.farEnd x n)) : side.holdsNumber q x := by
  cases side <;> exact h

/-- Upper bound, a named setting of **yield bound of limit by every bracket end** (side `below`): if every lower
    bracket end of x is at most the fraction q, then x ≤ q.
    Plain words: If every lower end of a number's shrinking brackets is at most q, the number itself is at most q.
    Formal: for x : Bracket α and q : α, (∀ n, x.lo n ≤ q) → x ≤ ofRat q. Mathlib: `le_of_tendsto'`, `ciSup_le` (on the
    real numbers).
    Was: the move yield upper bound of limit by every lower bracket end (merged Dec 14, 2026); before that yield bound
    of limit by every lower bracket end (naming pass, Dec 14, 2026) and …by every cut (Dec 13, 2026). -/
theorem yield_upper_bound_of_limit_by_every_lower_bracket_end (x : Bracket α) (q : α) (h : ∀ n, x.lo n ≤ q) :
    x ≤ ofRat q :=
  yield_bound_of_limit_by_every_bracket_end .below x q h

/-- Lower bound, a named setting of **yield bound of limit by every bracket end** (side `above`): if every upper
    bracket end of x is at least the fraction q, then q ≤ x.
    Plain words: If every upper end of a number's shrinking brackets is at least q, the number itself is at least q.
    Formal: for x : Bracket α and q : α, (∀ n, q ≤ x.hi n) → ofRat q ≤ x. Mathlib: `ge_of_tendsto'`, `le_ciInf` (on the
    real numbers).
    Was: the move yield lower bound of limit by every upper bracket end (merged Dec 14, 2026); before that yield floor
    of limit by every upper bracket end (naming pass, Dec 14, 2026) and …by every cut (Dec 13, 2026). -/
theorem yield_lower_bound_of_limit_by_every_upper_bracket_end (x : Bracket α) (q : α) (h : ∀ n, q ≤ x.hi n) :
    ofRat q ≤ x :=
  yield_bound_of_limit_by_every_bracket_end .above x q h

end Generic2

end Bracket

open Bracket

/-! ## First use: e -/

/-- Every fraction has a whole number at or above it (whole numbers unbounded), for core Lean's `Rat`. -/
instance : OrderedFieldFacts.WholeNumbersUnbounded Rat where
  wholeAbove x := x.ceil.toNat
  le_wholeAbove x := by
    have h1 := @Rat.le_ceil x
    have h2 : (x.ceil : Int) ≤ (x.ceil.toNat : Int) := Int.self_le_toNat _
    have h3 : ((x.ceil : Int) : Rat) ≤ ((x.ceil.toNat : Int) : Rat) := Rat.intCast_le_intCast.mpr h2
    have h4 : (((x.ceil.toNat : Nat) : Int) : Rat) = ((x.ceil.toNat : Nat) : Rat) := Rat.intCast_natCast _
    show x ≤ ((x.ceil.toNat : Nat) : Rat)
    constructive_linarith

section GenericE
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- The gap of e's bracket at step N + 1 is at most 1/(N + 1). -/
theorem e_gap_le (N : Nat) : u (N + 1) - s (N + 1) ≤ (1 : α) / ((N : α) + 1) := by
  unfold u
  have hN : (0 : α) < (N : α) + 1 := by
    have := OrderedFieldFacts.natCast_nonneg (α := α) (a := N); have := OrderedFieldFacts.zero_lt_one (α := α)
    constructive_linarith
  have hF : (1 : α) ≤ (fact (N + 1) : α) := by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) (fact_pos (N + 1))
    rw [Semiring.natCast_one] at this; exact this
  have hle : (N : α) + 1 ≤ (fact (N + 1) : α) * ((N + 1 : Nat) : α) := by
    rw [Semiring.natCast_succ]
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right hF (OrderedFieldFacts.le_of_lt hN)
    constructive_linarith
  have := OrderedFieldFacts.one_div_le_one_div hN hle
  constructive_linarith

/-- e as a number: lower cuts s (n + 1) = 1/0! + … + 1/(n + 1)!, upper cuts u (n + 1), in any ordered field with whole numbers
    unbounded. -/
def e [OrderedFieldFacts.WholeNumbersUnbounded α] : Bracket α where
  lo n := s (n + 1)
  hi n := u (n + 1)
  lo_le_hi n := s_le_u (n + 1)
  lo_up n := s_mono (Nat.le_succ (n + 1))
  hi_down n := u_step (n + 1) (by constructive_linarith)
  narrows ε hε := by
    obtain ⟨N, hN⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge (1 / ε)
    refine ⟨N, OrderedFieldFacts.le_trans (e_gap_le N) ?_⟩
    have hpos : 0 < 1 / ε := OrderedFieldFacts.one_div_pos hε
    have h1 : 1 / ε ≤ (N : α) + 1 := by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
    have := OrderedFieldFacts.one_div_le_one_div hpos h1
    have h2 : 1 / (1 / ε) = ε := by
      rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul, OrderedFieldFacts.one_mul,
        OrderedFieldFacts.inv_inv]
    rw [h2] at this; exact this

/-- e ≤ 3, by **yield upper bound of limit by every lower bracket end**: every lower cut is under 3. -/
theorem e_le_three [OrderedFieldFacts.WholeNumbersUnbounded α] : (e : Bracket α) ≤ ofRat 3 :=
  yield_upper_bound_of_limit_by_every_lower_bracket_end e 3
    (fun n => OrderedFieldFacts.le_of_lt (s_lt_three (n + 1)))

/-- Every staircase (1 + 1/n)ⁿ is at most e, by **yield lower bound of limit by every upper bracket end**. -/
theorem stair_le_e [OrderedFieldFacts.WholeNumbersUnbounded α] (n : Nat) (hn : 1 ≤ n) : ofRat (stair n) ≤ (e : Bracket α) :=
  yield_lower_bound_of_limit_by_every_upper_bracket_end e (stair n) (fun m => stair_le_u n (m + 1) hn (by constructive_linarith))

end GenericE

/-- e to seven places: 2.7182818 ≤ e ≤ 2.7182819, each by one move and one kernel check of a cut, on the fractions of
    page 9.2.5.7 (whole-number pairs, free of choice). -/
theorem e_seven_places : ofRat (27182818 / 10000000 : Fraction) ≤ e ∧ (e : Bracket Fraction) ≤ ofRat (27182819 / 10000000) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (27182818 / 10000000 : Fraction) ≤ s 10 := by decide +kernel
    exact OrderedFieldFacts.le_trans hs (e.lo_le_hi_any 9 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : u 10 ≤ (27182819 / 10000000 : Fraction) := by decide +kernel
    exact OrderedFieldFacts.le_trans (e.lo_le_hi_any m 9) hu

end Moves.Limits
