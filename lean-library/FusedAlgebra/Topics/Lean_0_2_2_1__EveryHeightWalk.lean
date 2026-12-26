/-
  FusedAlgebra.Topics.Lean_0_2_2_1__EveryHeightWalk: the walk behind e at every rung height
  ==========================================================================================

  Page 0.2.2.1 (e and the hypernatural logarithm at every rung height) builds
  e_s = 1 + E^s(1), with E(x) = e^x − 1, by one walk for every height s:

    walk n = E^n( g_s( L^n x ) ),   L(y) = log(1 + y),   g_s(y) = y / (1 − s·y/2).

  Walk in n steps toward 0 with L, shift by the height on the 1/y ruler with g_s,
  walk back out n steps with E. This file proves the part of the argument that does
  not care what E, g_s and L are: the walk falls step by step as soon as one step
  out after the shift sits below the shift one step further in. On the page that one
  inequality is the single fact "the ruler step 1/w − 1/(e^w − 1) grows as you walk
  in", true for every s > 0 and every start at once (a global proof, no split).

  Repeating a curve n times is core Lean's `Nat.repeat` (already used on the rung page,
  `fexp_base_iter`); this file adds no move for it. Number-level exp and log (from the
  t^s work) plug in later as F and L; see "Stub point" at the end.

  Core Lean 4 only, no `sorry`.
  Written Dec 14, 2026 without a local compiler; first built later, on a local machine.
-/

namespace EveryHeightWalk

variable {α : Type}

/-- **View a repeat as its first step taken inside.**
    Layman's: doing f n + 1 times is the same as doing f once and then n more times.
    Formal: `Nat.repeat f (n + 1) a = Nat.repeat f n (f a)`; core's definition peels the last
    step (`Nat.repeat f (n + 1) a = f (Nat.repeat f n a)`), this peels the first. Mathlib's
    `Function.iterate_succ_apply`. -/
theorem view_as_repeat_with_first_step_inside (f : α → α) :
    ∀ (n : Nat) (a : α), Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    show f (Nat.repeat f (n + 1) a) = f (Nat.repeat f n (f a))
    rw [ih a]

/-- **A repeat keeps order when each step does.**
    Layman's: if one step never swaps which of two inputs is bigger, then n steps never do.
    Formal: for any relation `le`, if `f` is monotone for `le` then so is `Nat.repeat f n`.
    Mathlib's `Monotone.iterate`. -/
theorem yield_repeat_monotone_by_monotone_step (le : α → α → Prop) (f : α → α)
    (hf : ∀ a b, le a b → le (f a) (f b)) :
    ∀ (n : Nat) (a b : α), le a b → le (Nat.repeat f n a) (Nat.repeat f n b) := by
  intro n
  induction n with
  | zero => intro a b h; exact h
  | succ n ih =>
    intro a b h
    show le (f (Nat.repeat f n a)) (f (Nat.repeat f n b))
    exact hf _ _ (ih a b h)

/-- **The height walk.** Layman's: walk in n steps with `L`, apply the height shift `G`,
    walk back out n steps with `F`. Formal: `heightWalk F G L x n = F^n (G (L^n x))`,
    with `F^n` written `Nat.repeat F n`. On page 0.2.2.1, F = e^x − 1, L = log(1 + y),
    G = y / (1 − s·y/2), and e_s = 1 + the walk's limit at x = 1 (Lévy 1928). -/
def heightWalk (F G L : α → α) (x : α) (n : Nat) : α :=
  Nat.repeat F n (G (Nat.repeat L n x))

/-- **The walk falls when one step out after the shift sits below the shift.**
    Layman's: if, at every point the inward walk reaches, stepping in, shifting and stepping
    back out lands at or below just shifting, then each longer walk ends at or below the
    shorter one, so the walks come down toward their limit from above.
    Formal: for any relation `le` (no transitivity needed), a monotone `F` and
    `le (F (G (L y))) (G y)` at every `y = L^n x`, `heightWalk F G L x (n + 1)` is at most
    `heightWalk F G L x n`. -/
theorem yield_height_walk_falls_by_step_below_shift (le : α → α → Prop) (F G L : α → α)
    (hF : ∀ a b, le a b → le (F a) (F b)) (x : α)
    (hstep : ∀ n, le (F (G (L (Nat.repeat L n x)))) (G (Nat.repeat L n x))) (n : Nat) :
    le (heightWalk F G L x (n + 1)) (heightWalk F G L x n) := by
  unfold heightWalk
  rw [view_as_repeat_with_first_step_inside F n]
  show le (Nat.repeat F n (F (G (L (Nat.repeat L n x))))) (Nat.repeat F n (G (Nat.repeat L n x)))
  exact yield_repeat_monotone_by_monotone_step le F hF n _ _ (hstep n)

/-- **The walk climbs when one step out after the shift sits above the shift.**
    Layman's: the mirror case, for heights below 0: each longer walk ends at or above the
    shorter one, so the walks come up toward their limit from below.
    Formal: as `yield_height_walk_falls_by_step_below_shift` with the inequality reversed. -/
theorem yield_height_walk_climbs_by_step_above_shift (le : α → α → Prop) (F G L : α → α)
    (hF : ∀ a b, le a b → le (F a) (F b)) (x : α)
    (hstep : ∀ n, le (G (Nat.repeat L n x)) (F (G (L (Nat.repeat L n x))))) (n : Nat) :
    le (heightWalk F G L x n) (heightWalk F G L x (n + 1)) := by
  unfold heightWalk
  rw [view_as_repeat_with_first_step_inside F n]
  show le (Nat.repeat F n (G (Nat.repeat L n x))) (Nat.repeat F n (F (G (L (Nat.repeat L n x)))))
  exact yield_repeat_monotone_by_monotone_step le F hF n _ _ (hstep n)

/-- **Walking in and back out returns you where you started.**
    Layman's: if a step out undoes a step in, then n steps in followed by n steps out is no
    trip at all. Formal: `F (L y) = y` for all `y` gives `Nat.repeat F n (Nat.repeat L n x) = x`. -/
theorem yield_repeat_out_undoes_repeat_in (F L : α → α) (hFL : ∀ y, F (L y) = y) :
    ∀ (n : Nat) (x : α), Nat.repeat F n (Nat.repeat L n x) = x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [view_as_repeat_with_first_step_inside F n]
    show Nat.repeat F n (F (L (Nat.repeat L n x))) = x
    rw [hFL, ih x]

/-- **At height 0 the walk is exact: e_0 = 2.**
    Layman's: with no shift (height 0, adding), walking in and back out lands exactly at the
    start, so every walk from 1 gives 1 and e at height 0 is 1 + 1 = 2.
    Formal: with `G = id` and `F (L y) = y`, `heightWalk F id L x n = x` for every `n`. -/
theorem yield_height_walk_exact_at_height_zero (F L : α → α) (hFL : ∀ y, F (L y) = y)
    (x : α) (n : Nat) : heightWalk F (fun y => y) L x n = x :=
  yield_repeat_out_undoes_repeat_in F L hFL n x

/-! ### Stub point

Next rounds plug the page's own maps in, once number-level exp and log are on main
(the t^s work):
* `F` = the number `e^y − 1`, monotone (from exp's monotonicity);
* `L` = the number `log(1 + y)`, with `F (L y) = y` (exp undoes log);
* `G` = `y / (1 − s·y/2)`, the shift by −s/2 on the 1/y ruler;
* the step inequality `F (G (L y)) ≤ G y` for s > 0 reduces to the ruler fact
  "1/w − 1/(e^w − 1) grows with w", proved from sinh(t)/t = Σ t^(2k)/(2k+1)! having
  nonnegative coefficients: S(d/2) ≤ S(b/2) ≤ S(a/2)·S(b/2) for 0 < a < b, d = b − a;
* the other side of the bracket: a tail bound from 1/log(1 + y) ≥ 1/y + 2/5 on (0, 1].
-/

end EveryHeightWalk
