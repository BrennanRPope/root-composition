/-
# Euler's identity, reworked in moves (9.2.5.2, showcase round 8)

The old proof (0.3.4, section 3) walks (1 + iπ/n)ⁿ in coordinates: a right triangle per step, a
stretch bound, a turn bound, then a triangle inequality and chord ≤ arc to turn the two bounds into
a bound on the point. In moves the walk is the **helix lift**: one step is the line of the element
i·θ/n, so it stretches by √(1 + t²) and turns by one small angle a (t = θ/n). Climbing n steps,

* the stretches multiply: the squared size is the climb of t² on dial 1, (1 + t²)ⁿ (split's
  stretch part, `size2_cmul`, carried up the climb);
* the turns add: the helix height is the climb of a on dial 0, n·a.

Two reads finish it. The stretch dies away (Bernoulli, both ways): 1 ≤ (1 + t²)ⁿ ≤ 1/(1 − θ²/n).
The turns add to θ: if one step turns by a with t − t³/3 ≤ a ≤ t, then θ − θt²/3 ≤ n·a ≤ θ. At
θ = π the point has size → 1 and turn → π: the half turn, −1.

Everything here is exact over the fractions, with no hypothesis, except the one fact about a single
step's turn (t − t³/3 ≤ a ≤ t, the sin < x < tan fact of the old proof), which is the one place the
circle's analysis enters. It is a hypothesis of `euler_turn` and `euler_walk`, in the way the
fundamental theorem of algebra (round 1) takes its analysis as hypotheses. The point is read by its
size and turn (polar form), so the old proof's triangle inequality and chord ≤ arc are not needed.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts
import FusedAlgebra.Topics.Lean_0_9__FractionCore
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5_3_13__GolfYoung
import FusedAlgebra.Foundations.Lean_9_2_5_4_1__ExpLogCos
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Euler

open CircleOp Moves Moves.Shortcuts

section Walk
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]
attribute [local instance] Semiring.natCast

/-- **lift**: one step is the point 1 + i·t; **climb**: n steps, each a complex product. -/
def climbC (t : α) : Nat → α × α
  | 0 => (1, 0)
  | n + 1 => cmul (climbC t n) (1, t)

/-- **The stretches multiply.** Move chain: split's stretch part (`size2_cmul`) at each step, unwrapped
along the climb, then read as the climb of t² on dial 1 (`stretch_climb`). -/
theorem euler_size (t : α) (n : Nat) : size2 (climbC t n) = (Aff.iter (view_as_affine_map 1 (t * t)) n).slope := by
  rw [stretch_climb]
  induction n with
  | zero => simp only [climbC, size2, Semiring.pow_zero]; constructive_ring
  | succ n ih => rw [climbC, size2_cmul, ih, view_as_power_with_one_factor_split_off]; simp only [size2]; constructive_ring

/-- **The turns add.** On the helix the height after n steps is the climb of the one-step turn a on
dial 0, which is n·a. -/
theorem euler_turns_add (a : α) : ∀ n : Nat, wpow 0 a n = (n : α) * a
  | 0 => by show (0 : α) = ((0 : Nat) : α) * a; rw [Semiring.natCast_zero, Semiring.zero_mul]
  | n + 1 => by rw [wpow, euler_turns_add a n, Semiring.natCast_succ]; unfold circK; constructive_ring

-- `pow_le_one_of` (A fraction in [0, 1] stays at most 1 when raised to a power): same statement as `Moves.Limits.pow_le_one_of_le_one`, kept there (one proof per fact, Dec 17, 2026).

/-- **Read the stretch: it dies away.** Bernoulli both ways. Upward, (1 + y)ⁿ ≥ 1 + ny ≥ 1. Downward,
(1 + y)ⁿ(1 − y)ⁿ = (1 − y²)ⁿ ≤ 1 and (1 − y)ⁿ ≥ 1 − ny, so (1 + y)ⁿ(1 − ny) ≤ 1. With y = θ²/n² this
pins the squared size between 1 and 1/(1 − θ²/n). -/
theorem euler_stretch_dies (y : α) (n : Nat) (h0 : 0 ≤ y) (hy : y ≤ 1) :
    1 ≤ (1 + y) ^ n ∧ (1 + y) ^ n * (1 - (n : α) * y) ≤ 1 := by
  have up := FractionCore.bernoulli y (by constructive_linarith) n
  have down := FractionCore.bernoulli (-y) (by constructive_linarith) n
  have hn : 0 ≤ (n : α) * y :=
    yield_product_keeps_sign_above_zero .weak (OrderedFieldFacts.natCast_nonneg (α := α) (a := n)) h0
  have hsq : (1 + y) ^ n * (1 + -y) ^ n ≤ 1 := by
    rw [← OrderedFieldFacts.mul_pow]
    have hlo := yield_product_keeps_sign_above_zero .weak (show (0 : α) ≤ 1 + y by constructive_linarith) (show (0 : α) ≤ 1 + -y by constructive_linarith)
    have hyy := yield_product_keeps_sign_above_zero .weak h0 h0
    dsimp only [Moves.Strictness.bound, Moves.Strictness.aboveZero] at hlo hyy
    exact Moves.Limits.pow_le_one_of_le_one hlo (by constructive_linarith) n
  have hp : 0 ≤ (1 + y) ^ n := yield_product_keeps_sign_above_zero_power .weak (by constructive_linarith)
  have hm := yield_product_monotone_in_one_input .weak .second down hp
  dsimp only [Moves.Strictness.bound, Moves.ProductInput.withFactor] at hm
  have e : (1 + y) ^ n * (1 + (n : α) * -y) = (1 + y) ^ n * (1 - (n : α) * y) := by constructive_ring
  rw [e] at hm
  generalize (1 + y) ^ n = P at up hsq hp hm ⊢
  generalize (1 + -y) ^ n = Q at hsq hm
  constructor <;> constructive_linarith

/-- **Read the turn: the turns add to θ.** If one step (t = θ/n, so n·t = θ) turns by a with
t − t³/3 ≤ a ≤ t, the helix height n·a sits between θ − θ·t²/3 and θ. -/
theorem euler_turn (θ t a : α) (n : Nat) (ht : (n : α) * t = θ)
    (ha : t - t * t * t / 3 ≤ a ∧ a ≤ t) :
    θ - θ * (t * t) / 3 ≤ wpow 0 a n ∧ wpow 0 a n ≤ θ := by
  have hn : (0 : α) ≤ n := OrderedFieldFacts.natCast_nonneg
  rw [euler_turns_add]
  have h1 := yield_product_monotone_in_one_input .weak .second ha.1 hn
  have h2 := yield_product_monotone_in_one_input .weak .second ha.2 hn
  dsimp only [Moves.Strictness.bound, Moves.ProductInput.withFactor] at h1 h2
  have e1 : (n : α) * (t - t * t * t / 3) = θ - θ * (t * t) / 3 := by
    rw [← ht, Field.div_eq_mul_inv, Field.div_eq_mul_inv]; constructive_ring
  have e2 : (n : α) * t = θ := ht
  rw [e1] at h1; rw [e2] at h2
  exact ⟨h1, h2⟩

/-- **The whole walk**, in moves: lift, climb (stretches multiply, turns add), read the stretch,
read the turn. For n steps of 1 + iθ/n, each no longer than 1 (θ ≤ n), the squared size is at least 1
and times (1 − θ²/n) at most 1, so once θ² < n it lies in [1, 1/(1 − θ²/n)]; the turn lies in
[θ − θ³/(3n²), θ]; both pinch as n grows, to size 1 and turn θ. At θ = π that is the half
turn, −1. -/
theorem euler_walk (θ t a : α) (n : Nat) (ht : (n : α) * t = θ) (hy : t * t ≤ 1)
    (ha : t - t * t * t / 3 ≤ a ∧ a ≤ t) :
    (1 ≤ size2 (climbC t n) ∧ size2 (climbC t n) * (1 - (n : α) * (t * t)) ≤ 1) ∧
    (θ - θ * (t * t) / 3 ≤ wpow 0 a n ∧ wpow 0 a n ≤ θ) := by
  rw [euler_size, stretch_climb, Semiring.one_mul]
  exact ⟨euler_stretch_dies (t * t) n (Moves.Missing.sq_nonneg t) hy, euler_turn θ t a n ht ha⟩

end Walk

end Moves.Euler
