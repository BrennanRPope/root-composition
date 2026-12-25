/-
# Area under a curved edge (9.2.5.9.1.1)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_1__curved-edges/

  Cut a curve into steps. The area under the stairs and the area beside them fill the rectangle up to one small corner
  per step (page 9.2.5.9.1, fill). This page bounds all the corners at once. Slide every corner sideways into one
  column: each is at most as wide as the widest step, and they stack without overlap up to the curve's total rise. So
  together they fit in one box, widest step × total rise, and finer steps squeeze that box to nothing.

  In moves: each corner is bounded by its own share of the column, and the shares add up to the whole rise (carry then
  collapse, read together as `within_of_start_within_of_steps_within`). No formula for the curve enters, and the steps may be
  uneven. The one setting is the total rise: the curve itself when it rises, steepness times length when only a
  steepness is known, and the sum of the two rises for a rising part minus a rising part.

  Known math: the estimate that makes a function of bounded variation Riemann integrable, and summation by parts. Ours:
  the route, as carry and collapse on the chain of steps, in core Lean with no real numbers and no choice.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9_1__LayerAggregates

namespace Moves.Layers

open CircleOp.E Lean.Grind LayerAggregates

section Corners
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **A sum stays within the total rise of whatever bounds its steps.** Plain words: if every term is no bigger, up or
    down, than the matching step of a staircase V, the whole sum is no bigger than V's climb. Formal:
    |c t| ≤ V (t+1) − V t for t < m gives |Σ_{t<m} c t| ≤ V m − V 0. The running sum of c kept in a band that opens by
    V's climb (`within_of_start_within_of_steps_within`, page 0.3.1); a helper, not a move. -/
theorem rsum_within_total_rise {c V : Nat → α} {m : Nat}
    (h : ∀ t, t < m → -(V (t + 1) - V t) ≤ c t ∧ c t ≤ V (t + 1) - V t) :
    -(V m - V 0) ≤ rsum c m ∧ rsum c m ≤ V m - V 0 :=
  within_of_start_within_of_steps_within (rsum c) (fun t => V t - V 0) m
    (by show -(V 0 - V 0) ≤ (0 : α) ∧ (0 : α) ≤ V 0 - V 0; constructor <;> constructive_linarith)
    fun t ht => by have := h t ht; simp only [rsum]; constructor <;> constructive_linarith

/-- **Steps all bounded by the same e**: m terms, each within e, add up to within m·e. The staircase V climbs e every
    time (V t = t·e). -/
theorem rsum_within_even_rise {c : Nat → α} {e : α} {m : Nat} (h : ∀ t, t < m → -e ≤ c t ∧ c t ≤ e) :
    -((m : α) * e) ≤ rsum c m ∧ rsum c m ≤ (m : α) * e := by
  have s : ∀ t : Nat, ((t + 1 : Nat) : α) * e - (t : α) * e = e := fun t => by
    rw [Semiring.natCast_succ]; constructive_ring
  have r := rsum_within_total_rise (c := c) (V := fun t => (t : α) * e) (m := m)
    fun t ht => by show -(((t + 1 : Nat) : α) * e - (t : α) * e) ≤ _ ∧ _ ≤ ((t + 1 : Nat) : α) * e - (t : α) * e; rw [s]; exact h t ht
  simp only [Semiring.natCast_zero] at r
  constructor <;> constructive_linarith

/-- **V keeps the total rise of y** over the steps 0, …, m: no step of y, up or down, is bigger than V's. Plain words: V
    is a meter that climbs at least as much as y moves. Formal: |y (t+1) − y t| ≤ V (t+1) − V t for t < m, so
    V m − V 0 is at least the total variation of y. Settings: `of_rising`, `of_falling`, `of_steepness`, `sub`. -/
def IsTotalRise (V y : Nat → α) (m : Nat) : Prop :=
  ∀ t, t < m → -(V (t + 1) - V t) ≤ y (t + 1) - y t ∧ y (t + 1) - y t ≤ V (t + 1) - V t

/-- A rising curve is its own total rise. -/
theorem IsTotalRise.of_rising {y : Nat → α} {m : Nat} (h : ∀ t, t < m → y t ≤ y (t + 1)) : IsTotalRise y y m :=
  fun t ht => by have := h t ht; constructor <;> (try dsimp only at *) <;> constructive_linarith

/-- A falling curve's total rise is its drop. -/
theorem IsTotalRise.of_falling {y : Nat → α} {m : Nat} (h : ∀ t, t < m → y (t + 1) ≤ y t) :
    IsTotalRise (fun t => -y t) y m :=
  fun t ht => by have := h t ht; constructor <;> (try dsimp only at *) <;> constructive_linarith

/-- A curve no steeper than L has total rise at most L times the length walked. -/
theorem IsTotalRise.of_steepness {x y : Nat → α} {L : α} {m : Nat}
    (h : ∀ t, t < m → -(L * (x (t + 1) - x t)) ≤ y (t + 1) - y t ∧ y (t + 1) - y t ≤ L * (x (t + 1) - x t)) :
    IsTotalRise (fun t => L * x t) y m :=
  fun t ht => by have := h t ht; constructor <;> (try dsimp only at *) <;> constructive_linarith

/-- **A curve that rises and falls**: one curve minus another moves at most as much as both together, so their total
    rises add. With `of_rising` twice, a rising part minus a rising part. -/
theorem IsTotalRise.sub {V W y z : Nat → α} {m : Nat} (hy : IsTotalRise V y m) (hz : IsTotalRise W z m) :
    IsTotalRise (fun t => V t + W t) (fun t => y t - z t) m :=
  fun t ht => by have := hy t ht; have := hz t ht; constructor <;> (try dsimp only at *) <;> constructive_linarith

/-- **yield corner sum within widest step times total rise** (candidate move, query level).

    Plain words: draw stairs along a curve. What the stairs miss is one small piece per step, and each piece fits in a
    box as wide as the step and as tall as the curve's rise there. Slide all the boxes into one column. The column is
    as wide as the widest step and as tall as the curve's total rise, and it holds everything the stairs missed.

    Formal: for walks x and V with x (t+1) − x t ≤ w and V t ≤ V (t+1), and pieces with
    |c t| ≤ (x (t+1) − x t)·(V (t+1) − V t) for t < m, returns |Σ_{t<m} c t| ≤ w·(V m − V 0). A flow step: the box
    bound widened to w, then `rsum_within_total_rise` with the staircase w·V.

    Recipes: a rising curve, V = y; a curve no steeper than L, V = L·x, which gives w·L·(length); a rising part u minus
    a rising part v, V = u + v (`IsTotalRise`). Uneven steps need nothing extra.

    Standard terms: the oscillation sum bound for functions of bounded variation (analysis); mesh times total variation,
    the first-order error of a Riemann sum (numerical analysis). -/
theorem yield_corner_sum_within_widest_step_times_total_rise {c x V : Nat → α} {w : α} {m : Nat}
    (hx : ∀ t, t < m → x (t + 1) - x t ≤ w) (hV : ∀ t, t < m → V t ≤ V (t + 1))
    (hc : ∀ t, t < m → -((x (t + 1) - x t) * (V (t + 1) - V t)) ≤ c t ∧ c t ≤ (x (t + 1) - x t) * (V (t + 1) - V t)) :
    -(w * (V m - V 0)) ≤ rsum c m ∧ rsum c m ≤ w * (V m - V 0) := by
  have r := rsum_within_total_rise (c := c) (V := fun t => w * V t) (m := m) fun t ht => by
    have wide := OrderedFieldFacts.mul_le_mul_of_nonneg_right (hx t ht)
      (show 0 ≤ V (t + 1) - V t by have := hV t ht; constructive_linarith)
    have := hc t ht
    constructor <;> constructive_linarith
  constructor <;> constructive_linarith

/-- The meter of a total rise never goes down. -/
theorem IsTotalRise.rises {V y : Nat → α} {m : Nat} (h : IsTotalRise V y m) (t : Nat) (ht : t < m) : V t ≤ V (t + 1) := by
  have := h t ht; constructive_linarith

/-- A step of width d ≥ 0 cuts a corner of size at most d times the meter's rise. -/
theorem corner_in_box {d r s : α} (hd : 0 ≤ d) (h : -s ≤ r ∧ r ≤ s) : -(d * s) ≤ d * r ∧ d * r ≤ d * s := by
  have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left h.2 hd
  have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left h.1 hd
  constructor <;> constructive_linarith

/-- **Any area with the curve's height is near the stairs**: if A grows over each step by the curve's height times the
    width, up to the box the curve moves in, then A's whole growth is within widest step × total rise of the sum of
    heights times widths. Any steps, any curve with a total rise. -/
theorem growth_near_sum_of_heights_times_widths {A x y V : Nat → α} {w : α} {m : Nat}
    (hx : ∀ t, t < m → x (t + 1) - x t ≤ w) (hV : ∀ t, t < m → V t ≤ V (t + 1))
    (hA : ∀ t, t < m → -((x (t + 1) - x t) * (V (t + 1) - V t)) ≤ A (t + 1) - A t - y t * (x (t + 1) - x t) ∧
      A (t + 1) - A t - y t * (x (t + 1) - x t) ≤ (x (t + 1) - x t) * (V (t + 1) - V t)) :
    -(w * (V m - V 0)) ≤ A m - A 0 - rsum (fun t => y t * (x (t + 1) - x t)) m ∧
      A m - A 0 - rsum (fun t => y t * (x (t + 1) - x t)) m ≤ w * (V m - V 0) := by
  rw [← rsum_telescope A, ← rsum_sub]
  exact yield_corner_sum_within_widest_step_times_total_rise hx hV hA

variable {ι : Type}

/-- **The two areas beside a curve fill its rectangle, up to widest step × total rise**: fill (page 9.2.5.9.1) with the
    corners slid into one column. The curve runs through the corners P 0, …, P m; it goes across in direction j and has
    total rise V in direction i. -/
theorem areas_beside_curve_fill_rectangle_within (P : Nat → ι → α) (i j : ι) {V : Nat → α} {w : α} {m : Nat}
    (hx : ∀ t, t < m → 0 ≤ P (t + 1) j - P t j ∧ P (t + 1) j - P t j ≤ w) (hV : IsTotalRise V (fun t => P t i) m) :
    -(w * (V m - V 0)) ≤ (P m i - P 0 i) * (P m j - P 0 j)
        - (rsum (fun t => (P t i - P 0 i) * (P (t + 1) j - P t j)) m + rsum (fun t => (P t j - P 0 j) * (P (t + 1) i - P t i)) m) ∧
      (P m i - P 0 i) * (P m j - P 0 j)
        - (rsum (fun t => (P t i - P 0 i) * (P (t + 1) j - P t j)) m + rsum (fun t => (P t j - P 0 j) * (P (t + 1) i - P t i)) m)
        ≤ w * (V m - V 0) := by
  have f := areas_beside_layerAggregatesThroughCorners_fill_rectangle P i j m
  have c := yield_corner_sum_within_widest_step_times_total_rise
    (c := fun t => (P (t + 1) i - P t i) * (P (t + 1) j - P t j)) (x := fun t => P t j)
    (fun t ht => (hx t ht).2) hV.rises fun t ht => by
      have b := corner_in_box (hx t ht).1 (hV t ht)
      constructor <;> constructive_linarith
  constructor <;> constructive_linarith

/-- **What a jump leaves open.** Take a jump of 2v in one go, or in two halves. Both go the same length, but the area of the
    jump against itself is 0 the first way and k·v² the second. So a rising curve alone does not fix every layer: a corner
    is small only when one of its two directions takes small steps there, and against itself a jump never does. -/
theorem face_of_jump_depends_on_cut (k v : α) :
    (layerAggregatesOfSteps k [fun _ : Unit => 2 * v]).length () = (layerAggregatesOfSteps k [fun _ : Unit => v, fun _ => v]).length () ∧
      (layerAggregatesOfSteps k [fun _ : Unit => 2 * v]).face () () = 0 ∧
      (layerAggregatesOfSteps k [fun _ : Unit => v, fun _ => v]).face () () = k * (v * v) := by
  refine ⟨?_, ?_, face_of_two_steps k _ _ () ()⟩
  · show 2 * v + 0 + k * (0 * 0 + 2 * v * 0) = v + (v + 0 + k * (0 * 0 + v * 0)) + k * (0 * (v + 0 + k * (0 * 0 + v * 0)) + v * (0 + 0 + k * (0 * 0)))
    constructive_ring
  · show (0 : α) + 0 + k * (0 * 0 + (2 * v * 0 + 0 * 0)) = 0
    constructive_ring

end Corners

end Moves.Layers
