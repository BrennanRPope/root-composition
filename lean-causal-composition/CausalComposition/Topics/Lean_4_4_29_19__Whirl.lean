/-
  4.4.29.19 The skipping-rope whirl: the exact pieces
  ===================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_19__whirl/README.md and its checks.py.
  Core Lean only (no mathlib), no `sorry`.

  A whirl is a circular wave on the rope: at one point the rope sits at (x, y) = (A·c, h·A·s) with c² + s² = 1, where
  h = 1 or −1 is the hand (h = 0 is a flat wave). It moves at (ẋ, ẏ) = (A·ω·s, −h·A·ω·c) and leans at
  (x', y') = (−A·q·s, h·A·q·c), and the rope's wave law gives T·q² = μ·ω². Proved:
    1. a whirl's turning L = μ·(x·ẏ − y·ẋ) and its energy E (twice it is μ(ẋ² + ẏ²) + T(x'² + y'²)) obey
       ω·L = −h·E: so one quantum, E = ħω, carries a whole spin ħ, never a half (`whirl_spin`);
    2. a flat wave carries no turning (`flat_no_spin`), and the two hands carry opposite turning (`hands_opposite`);
    3. on the operation's quaternion level, the full 2π turn about i lifts to −1, which moves no vector (q v q⁻¹ = v for
       q = −1) though it is not the identity; the 4π turn lifts to +1 (`two_pi_lift`, `minus_one_moves_nothing`,
       `four_pi_lift`). That is the arithmetic of Dirac's belt trick.
    4. where order matters, re-zeroing the clocks turns a loop's held turn H into g·H·g⁻¹, and the sign −1 survives
       every re-zeroing (`loop_conj`, `sign_flip_stays`, `held_half_turn`).
-/
import FusedAlgebra.Topics.Lean_0_4_4__LawNonComm
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_9_2__Loops

namespace Whirl
open Lean.Grind

section Ring
variable {R : Type} [CommRing R]

/-- The turning density μ·(x·ẏ − y·ẋ) of a whirl of hand h. -/
def turning (μ A ω c s h : R) : R := μ * ((A * c) * (-(h * A * ω * c)) - (h * A * s) * (A * ω * s))

/-- Twice the energy density: μ(ẋ² + ẏ²) + T(x'² + y'²). -/
def energy2 (μ T A ω q c s h : R) : R :=
  μ * ((A * ω * s) * (A * ω * s) + (h * A * ω * c) * (h * A * ω * c))
    + T * ((A * q * s) * (A * q * s) + (h * A * q * c) * (h * A * q * c))

theorem whirl_spin (μ T A ω q c s h : R) (hc : c * c + s * s = 1) (hh : h * h = 1) (hw : T * (q * q) = μ * (ω * ω)) :
    2 * (ω * turning μ A ω c s h) = -(h * energy2 μ T A ω q c s h) := by
  unfold turning energy2
  have e1 : (A * ω * s) * (A * ω * s) + (h * A * ω * c) * (h * A * ω * c) = A * A * (ω * ω) := by
    calc (A * ω * s) * (A * ω * s) + (h * A * ω * c) * (h * A * ω * c)
        = A * A * (ω * ω) * (s * s + (h * h) * (c * c)) := by constructive_ring
      _ = A * A * (ω * ω) := by rw [hh, Semiring.one_mul, Semiring.add_comm (s * s), hc, Semiring.mul_one]
  have e2 : (A * q * s) * (A * q * s) + (h * A * q * c) * (h * A * q * c) = A * A * (q * q) := by
    calc (A * q * s) * (A * q * s) + (h * A * q * c) * (h * A * q * c)
        = A * A * (q * q) * (s * s + (h * h) * (c * c)) := by constructive_ring
      _ = A * A * (q * q) := by rw [hh, Semiring.one_mul, Semiring.add_comm (s * s), hc, Semiring.mul_one]
  have e3 : (A * c) * (-(h * A * ω * c)) - (h * A * s) * (A * ω * s) = -(h * A * A * ω * (c * c + s * s)) := by constructive_ring
  rw [e1, e2, e3, hc]
  have e4 : T * (A * A * (q * q)) = A * A * (T * (q * q)) := by constructive_ring
  rw [e4, hw]; constructive_ring

theorem flat_no_spin (μ A ω c s : R) : turning μ A ω c s 0 = 0 := by unfold turning; constructive_ring

theorem hands_opposite (μ A ω c s h : R) : turning μ A ω c s (-h) = -turning μ A ω c s h := by
  unfold turning; constructive_ring

end Ring

open CircleOp.LawNonComm

def minusOne : Quat := ⟨-1, 0, 0, 0⟩
def plusOne : Quat := ⟨1, 0, 0, 0⟩

/-- The 2π turn about i lifts to i·i = −1. -/
theorem two_pi_lift : Quat.mul qi qi = minusOne := by decide

/-- ... and −1 moves no vector: (−1)·v·(−1) = v, though −1 is not the identity. -/
theorem minus_one_moves_nothing (v : Quat) : Quat.mul (Quat.mul minusOne v) minusOne = v := by
  cases v; simp only [Quat.mul, minusOne]; congr 1 <;> constructive_ring

theorem minus_one_not_identity : minusOne ≠ plusOne := by decide

/-- The 4π turn lifts to +1: two more steps of i come home. -/
theorem four_pi_lift : Quat.mul (Quat.mul qi qi) (Quat.mul qi qi) = plusOne := by decide

/-! ## The held turn around a loop, where order matters

  4.4.29.18 proved (commuting clocks) that a turn held around a loop can't be synced away. Where order matters,
  re-zeroing the clocks turns a loop's holonomy H into g·H·g⁻¹ (`loop_conj`, three links). The half-turn sign
  −1 commutes with everything, so it survives every re-zeroing (`sign_flip_stays`, `held_half_turn`): a knot turned
  once leaves −1 held around the loop of strings tying it in, and no sync removes it. -/
section Loop
variable {R : Type} [Ring R]

theorem loop_conj (g0 g1 g2 g0i g1i g2i L1 L2 L3 : R) (h1 : g1i * g1 = 1) (h2 : g2i * g2 = 1) :
    (g0 * L1 * g1i) * (g1 * L2 * g2i) * (g2 * L3 * g0i) = g0 * (L1 * L2 * L3) * g0i := by
  have c : ∀ a b X : R, a * b = 1 → a * (b * X) = X := fun a b X h => by
    rw [← Semiring.mul_assoc, h, Semiring.one_mul]
  simp only [Semiring.mul_assoc]
  rw [c g1i g1 _ h1, c g2i g2 _ h2]

/-- **Round a loop of any number of links** the held turn H is turned about by the first clock's change and nothing else:
    g 0 · H′ = H · g 0. The move intertwine (page 9.2.5.9), with the clocks' changes as rungs. -/
theorem turn_held_round_loop_turned_about_by_first_clock (L L' g : Nat → R) (m : Nat) (links_intertwined : ∀ i, i < m → g i * L' i = L i * g (i + 1)) (closed : g m = g 0) :
    g 0 * (CircleOp.Chain.mk (· * ·) 1 ((List.range m).map L')).aggregate = (CircleOp.Chain.mk (· * ·) 1 ((List.range m).map L)).aggregate * g 0 :=
  (Moves.yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining (op := (· * ·)) (e := (1 : R))
    L L' g m links_intertwined).trans (by rw [closed])

/-- **A half turn held round a loop of any number of links stays −1**, however the clocks are set again: −1 passes every turn. -/
theorem half_turn_held_round_loop_unchanged_by_clocks (L L' g : Nat → R) (m : Nat) (links_intertwined : ∀ i, i < m → g i * L' i = L i * g (i + 1)) (closed : g m = g 0)
    {undo : R} (undo_left : undo * g 0 = 1) (held : (CircleOp.Chain.mk (· * ·) 1 ((List.range m).map L)).aggregate = -1) :
    (CircleOp.Chain.mk (· * ·) 1 ((List.range m).map L')).aggregate = -1 :=
  (Moves.aggregate_unchanged_by_intertwined_links_when_start_commutes (op := (· * ·)) (e := (1 : R)) L L' g m links_intertwined closed
    (by rw [held, OrderedFieldFacts.neg_mul, OrderedFieldFacts.mul_neg, Semiring.one_mul, Semiring.mul_one])
    fun a b same => by rw [← Semiring.one_mul a, ← undo_left, Semiring.mul_assoc, same, ← Semiring.mul_assoc, undo_left, Semiring.one_mul]).trans held

theorem sign_flip_stays (g gi : R) (h : g * gi = 1) : g * (-1) * gi = -1 := by
  rw [OrderedFieldFacts.mul_neg, Semiring.mul_one, OrderedFieldFacts.neg_mul, h]

theorem held_half_turn (g0 g1 g2 g0i g1i g2i L1 L2 L3 : R) (h0 : g0 * g0i = 1) (h1 : g1i * g1 = 1)
    (h2 : g2i * g2 = 1) (hH : L1 * L2 * L3 = -1) :
    (g0 * L1 * g1i) * (g1 * L2 * g2i) * (g2 * L3 * g0i) = -1 := by
  rw [loop_conj g0 g1 g2 g0i g1i g2i L1 L2 L3 h1 h2, hH, sign_flip_stays g0 g0i h0]

end Loop


end Whirl
