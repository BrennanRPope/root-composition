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

namespace Moves.Limits

open CircleOp.E CircleOp.Cube

/-- A number given by shrinking brackets of fractions: lower cuts that only climb, upper cuts that only come down,
    lower under upper at every step, and a gap that gets as small as you like. -/
structure Bracket where
  /-- **lo**: the lower cuts of the bracket.
      Plain words: The lower ends of a run of fractions that pins a number, rising step by step.
      Formal: lo : ℕ → ℚ with lo n ≤ lo (n + 1) (`lo_up`) and lo n ≤ hi n (`lo_le_hi`).
      Standard terms: lower Dedekind cut, lower bound of a nested-interval sequence. -/
  lo : Nat → Rat
  /-- **hi**: the upper cuts of the bracket.
      Plain words: The upper ends of the same run, falling step by step.
      Formal: hi : ℕ → ℚ with hi (n + 1) ≤ hi n (`hi_down`) and lo n ≤ hi n (`lo_le_hi`).
      Standard terms: upper Dedekind cut, upper bound of a nested-interval sequence. -/
  hi : Nat → Rat
  lo_le_hi : ∀ n, lo n ≤ hi n
  lo_up : ∀ n, lo n ≤ lo (n + 1)
  hi_down : ∀ n, hi (n + 1) ≤ hi n
  /-- **narrows**: the gap closes.
      Plain words: The gap between the ends gets below any fraction, so the bracket pins one number with no real
      numbers underneath.
      Formal: ∀ ε : ℚ, 0 < ε → ∃ n, hi n − lo n ≤ ε.
      Standard terms: nested intervals with lengths tending to zero (analysis); interval arithmetic convergence
      (computer science). -/
  narrows : ∀ ε : Rat, 0 < ε → ∃ n, hi n - lo n ≤ ε

namespace Bracket

theorem lo_mono (x : Bracket) {n m : Nat} (h : n ≤ m) : x.lo n ≤ x.lo m := by
  induction m with
  | zero => have : n = 0 := by constructive_linarith
            subst this; exact Rat.le_refl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · exact Rat.le_trans (ih (by constructive_linarith)) (x.lo_up m)
    · have : n = m + 1 := by constructive_linarith
      subst this; exact Rat.le_refl

theorem hi_anti (x : Bracket) {n m : Nat} (h : n ≤ m) : x.hi m ≤ x.hi n := by
  induction m with
  | zero => have : n = 0 := by constructive_linarith
            subst this; exact Rat.le_refl
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h' | h'
    · exact Rat.le_trans (x.hi_down m) (ih (by constructive_linarith))
    · have : n = m + 1 := by constructive_linarith
      subst this; exact Rat.le_refl

/-- Every lower cut sits under every upper cut, whatever the two steps. -/
theorem lo_le_hi_any (x : Bracket) (n m : Nat) : x.lo n ≤ x.hi m :=
  Rat.le_trans (x.lo_mono (Nat.le_max_left n m))
    (Rat.le_trans (x.lo_le_hi (max n m)) (x.hi_anti (Nat.le_max_right n m)))

/-- A fraction as a number: both cuts are the fraction itself. -/
def ofRat (q : Rat) : Bracket where
  lo _ := q
  hi _ := q
  lo_le_hi _ := Rat.le_refl
  lo_up _ := Rat.le_refl
  hi_down _ := Rat.le_refl
  narrows _ hε := ⟨0, by grind⟩

/-- x ≤ y: every lower cut of x sits under the upper cut of y at the same step. -/
def Le (x y : Bracket) : Prop := ∀ n, x.lo n ≤ y.hi n

instance : LE Bracket := ⟨Le⟩

theorem le_refl (x : Bracket) : x ≤ x := x.lo_le_hi

/-- The order chains. This is where the narrowing is used: if x's cut stood above z's by a gap g, take a step where
    y's bracket is narrower than g; there x's cut is under y's top, y's bottom is under z's top, and the two ends
    cannot be more than g apart. -/
theorem le_trans {x y z : Bracket} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  intro n
  apply Rat.not_lt.mp
  intro hgap
  obtain ⟨m, hm⟩ := y.narrows ((x.lo n - z.hi n) / 2) (by grind)
  have w1 := y.lo_mono (Nat.le_max_right n m)
  have w2 := y.hi_anti (Nat.le_max_right n m)
  have a1 := x.lo_mono (Nat.le_max_left n m)
  have a2 := hxy (max n m)
  have a3 := hyz (max n m)
  have a4 := z.hi_anti (Nat.le_max_left n m)
  grind

/-- The bracket end on the far side of a line: the upper ends of x for `above`, the lower ends for `below`. A number is
    on a side of q when every one of its far-side ends is. -/
@[reducible] def _root_.Moves.LineSide.farEnd : LineSide → Bracket → Nat → Rat
  | .above, x => x.hi
  | .below, x => x.lo

/-- `side.holdsNumber q x`: the number x is on that side of the fraction q (q ≤ x for `above`, x ≤ q for `below`). -/
@[reducible] def _root_.Moves.LineSide.holdsNumber : LineSide → Rat → Bracket → Prop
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
    Formal: for side : LineSide, x : Bracket and q : Rat, (∀ n, side.holds q (side.farEnd x n)) → side.holdsNumber q x;
    `below` reads (∀ n, x.lo n ≤ q) → x ≤ ofRat q, `above` reads (∀ n, q ≤ x.hi n) → ofRat q ≤ x.
    Settings: upper bound is `below` (`yield_upper_bound_of_limit_by_every_lower_bracket_end`); lower bound is `above`
    (`yield_lower_bound_of_limit_by_every_upper_bracket_end`).
    Familiar terms: a limit keeps non-strict bounds; the least upper bound of the lower ends is at most q (supremum
    bound), the greatest lower bound of the upper ends is at least q (infimum bound).
    Standard terms: a limit keeps non-strict bounds (analysis; Mathlib `le_of_tendsto`, `ge_of_tendsto`, on the real
    numbers); interval and ball arithmetic (computer science, numerical computing).
    Was: yield upper bound of limit by every lower bracket end and yield lower bound of limit by every upper bracket
    end (merged Dec 14, 2026). -/
theorem yield_bound_of_limit_by_every_bracket_end (side : LineSide) (x : Bracket) (q : Rat)
    (h : ∀ n, side.holds q (side.farEnd x n)) : side.holdsNumber q x := by
  cases side <;> exact h

/-- Upper bound, a named setting of **yield bound of limit by every bracket end** (side `below`): if every lower
    bracket end of x is at most the fraction q, then x ≤ q.
    Plain words: If every lower end of a number's shrinking brackets is at most q, the number itself is at most q.
    Formal: for x : Bracket and q : Rat, (∀ n, x.lo n ≤ q) → x ≤ ofRat q. Mathlib: `le_of_tendsto'`, `ciSup_le` (on the
    real numbers).
    Was: the move yield upper bound of limit by every lower bracket end (merged Dec 14, 2026); before that yield bound
    of limit by every lower bracket end (naming pass, Dec 14, 2026) and …by every cut (Dec 13, 2026). -/
theorem yield_upper_bound_of_limit_by_every_lower_bracket_end (x : Bracket) (q : Rat) (h : ∀ n, x.lo n ≤ q) :
    x ≤ ofRat q :=
  yield_bound_of_limit_by_every_bracket_end .below x q h

/-- Lower bound, a named setting of **yield bound of limit by every bracket end** (side `above`): if every upper
    bracket end of x is at least the fraction q, then q ≤ x.
    Plain words: If every upper end of a number's shrinking brackets is at least q, the number itself is at least q.
    Formal: for x : Bracket and q : Rat, (∀ n, q ≤ x.hi n) → ofRat q ≤ x. Mathlib: `ge_of_tendsto'`, `le_ciInf` (on the
    real numbers).
    Was: the move yield lower bound of limit by every upper bracket end (merged Dec 14, 2026); before that yield floor
    of limit by every upper bracket end (naming pass, Dec 14, 2026) and …by every cut (Dec 13, 2026). -/
theorem yield_lower_bound_of_limit_by_every_upper_bracket_end (x : Bracket) (q : Rat) (h : ∀ n, q ≤ x.hi n) :
    ofRat q ≤ x :=
  yield_bound_of_limit_by_every_bracket_end .above x q h

end Bracket

open Bracket

/-! ## First use: e -/

/-- Every fraction has a whole number at or above it (the Archimedean step). -/
theorem exists_nat_ge (x : Rat) : ∃ n : Nat, x ≤ (n : Rat) := by
  refine ⟨x.ceil.toNat, ?_⟩
  have h1 := @Rat.le_ceil x
  have h2 : (x.ceil : Int) ≤ (x.ceil.toNat : Int) := Int.self_le_toNat _
  have h3 : ((x.ceil : Int) : Rat) ≤ ((x.ceil.toNat : Int) : Rat) := Rat.intCast_le_intCast.mpr h2
  have h4 : (((x.ceil.toNat : Nat) : Int) : Rat) = ((x.ceil.toNat : Nat) : Rat) := Rat.intCast_natCast _
  grind

/-- The gap of e's bracket at step N + 1 is at most 1/(N + 1). -/
theorem e_gap_le (N : Nat) : u (N + 1) - s (N + 1) ≤ 1 / ((N : Rat) + 1) := by
  unfold u
  have hN : (0 : Rat) < (N : Rat) + 1 := by have := Rat.natCast_nonneg (a := N); grind
  have hF : (1 : Rat) ≤ (fact (N + 1) : Rat) := by
    have := fact_pos (N + 1)
    exact Rat.natCast_le_natCast.mpr this
  have hle : (N : Rat) + 1 ≤ (fact (N + 1) : Rat) * ((N + 1 : Nat) : Rat) := by
    have := yield_product_monotone_in_one_input .weak .first hF (yield_weak_bound_from_strict_bound hN)
    push_cast at *; grind
  have := OrderedFieldFacts.one_div_le_one_div hN hle
  grind

/-- e as a number: lower cuts s (n + 1) = 1/0! + … + 1/(n + 1)!, upper cuts u (n + 1). -/
def e : Bracket where
  lo n := s (n + 1)
  hi n := u (n + 1)
  lo_le_hi n := s_le_u (n + 1)
  lo_up n := s_mono (Nat.le_succ (n + 1))
  hi_down n := u_step (n + 1) (by constructive_linarith)
  narrows ε hε := by
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε)
    refine ⟨N, Rat.le_trans (e_gap_le N) ?_⟩
    have hpos : 0 < 1 / ε := by rw [Rat.div_def, Rat.one_mul]; exact yield_inverse_keeps_sign_above_zero .strict hε
    have h1 : 1 / ε ≤ (N : Rat) + 1 := by grind
    have := OrderedFieldFacts.one_div_le_one_div hpos h1
    have h2 : 1 / (1 / ε) = ε := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_inv]
    grind

/-- e ≤ 3, by **yield upper bound of limit by every lower bracket end**: every lower cut is under 3. -/
theorem e_le_three : e ≤ ofRat 3 :=
  yield_upper_bound_of_limit_by_every_lower_bracket_end e 3 (fun n => yield_weak_bound_from_strict_bound (s_lt_three (n + 1)))

/-- Every staircase (1 + 1/n)ⁿ is at most e, by **yield lower bound of limit by every upper bracket end**. -/
theorem stair_le_e (n : Nat) (hn : 1 ≤ n) : ofRat (stair n) ≤ e :=
  yield_lower_bound_of_limit_by_every_upper_bracket_end e (stair n) (fun m => stair_le_u n (m + 1) hn (by constructive_linarith))

/-- e to seven places: 2.7182818 ≤ e ≤ 2.7182819, each by one move and one kernel check of a cut. -/
theorem e_seven_places : ofRat (27182818 / 10000000) ≤ e ∧ e ≤ ofRat (27182819 / 10000000) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (27182818 / 10000000 : Rat) ≤ s 10 := by rw [CircleOp.E.cached_e_lower_cut_s_at_10]; decide +kernel
    exact Rat.le_trans hs (e.lo_le_hi_any 9 m)
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : u 10 ≤ (27182819 / 10000000 : Rat) := by rw [CircleOp.E.cached_e_upper_cut_u_at_10]; decide +kernel
    exact Rat.le_trans (e.lo_le_hi_any m 9) hu

end Moves.Limits
