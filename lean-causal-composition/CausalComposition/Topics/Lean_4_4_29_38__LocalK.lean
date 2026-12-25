-- Name note (Dec 8, 2026 review): The transport between dials depends only on its endpoints, so the connection is
--  flat by construction and loop triviality is automatic; no local gauge structure with curvature is formalised
--  here.
/-
  4.4.29.38 Local k: each cell carries its own dial. Proved pieces
  ===============================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_38__local-k/README.md
  and its checks.py, which checked these on numbers first. Core Lean only (no mathlib),
  no `sorry`.

  A value a on dial k has slope m = 1 + k·a (axiom 1, the lift). When every cell keeps its
  own dial, two cells can only be compared through something both dials agree on. What is
  proved here:

    1. Moving a value from dial k to dial k' while keeping its slope, a' = (k/k')·a, is the
       only move that keeps the slope (`transport_keeps_slope`, `transport_unique`), and it
       carries the operation on dial k to the operation on dial k' exactly
       (`transport_hom`). So a dial chosen cell by cell is a change of units, cell by cell.
    2. Carrying a value along a path of dials depends only on the two ends
       (`transport_compose`, `carry_slope`), so around any closed loop it comes back
       unchanged (`loop_trivial`, `carry_loop`). A dial field alone holds no turn around
       a loop: no curvature (the known result that a pure-gauge connection d ln k is flat).
    3. Two cells on different dials combine by multiplying slopes; the value of the result
       depends on which dial it is read on, its slope doesn't, and the slope is forced
       (`mixed_lift`, `mixed_unique`).
    4. The relative slope of two cells, the only thing sync sees (C69), doesn't change when
       both cells change dial (`relative_slope_regauge`).
    5. If instead the dial sets each cell's turn per entry (k = i·κ, every cell writing
       the same entry), κ is the cell's clock rate; a rate that keeps a share μ of itself
       and moves with the sync pull is exactly axiom 5's two-entry write with memory μ
       (`rate_dial_is_axiom5`).

  What is not proved here: anything about the runs (rings, the row, the per-cell cost),
  which are checked on numbers in the companion folder.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import CausalComposition.Topics.Lean_4_4_30__AppendOnly

namespace LocalK

open Lean.Grind
open CircleOp

set_option linter.unusedSectionVars false

section Dials
variable {K : Type} [Field K]

/-- Move a value from dial k to dial k', keeping its slope. -/
def transport (k k' a : K) : K := k * a / k'

/-- 1. The move keeps the slope: 1 + k'·a' = 1 + k·a. -/
theorem transport_keeps_slope (k k' a : K) (h : k' ≠ 0) :
    1 + k' * transport k k' a = 1 + k * a := by
  unfold transport; constructive_arith

/-- 1. It is the only move that keeps the slope. -/
theorem transport_unique (k k' a a' : K) (h : k' ≠ 0) (hs : 1 + k' * a' = 1 + k * a) :
    a' = transport k k' a := by
  unfold transport; constructive_arith

/-- 1. The move carries the operation on dial k to the operation on dial k'. -/
theorem transport_hom (k k' a b : K) (h : k' ≠ 0) :
    transport k k' (circK k a b) = circK k' (transport k k' a) (transport k k' b) := by
  unfold transport circK; constructive_arith

/-- 1. Moving back undoes it. -/
theorem transport_back (k k' a : K) (hk : k ≠ 0) (hk' : k' ≠ 0) :
    transport k' k (transport k k' a) = a := by
  unfold transport; constructive_arith

/-- 2. Two moves are one move: the path between the ends doesn't matter. -/
theorem transport_compose (k₁ k₂ k₃ a : K) (h₂ : k₂ ≠ 0) :
    transport k₂ k₃ (transport k₁ k₂ a) = transport k₁ k₃ a := by
  unfold transport; constructive_arith

/-- 2. Around a loop of three dials a value comes back unchanged. -/
theorem loop_trivial (k₁ k₂ k₃ a : K) (h₁ : k₁ ≠ 0) (h₂ : k₂ ≠ 0) (h₃ : k₃ ≠ 0) :
    transport k₃ k₁ (transport k₂ k₃ (transport k₁ k₂ a)) = a := by
  rw [transport_compose k₁ k₂ k₃ a h₂, transport_back k₁ k₃ a h₁ h₃]

/-- Carry a value from dial k along a path of dials, step by step. -/
def carry : K → List K → K → K
  | _, [], a => a
  | k, k' :: ks, a => carry k' ks (transport k k' a)

/-- The last dial of a path that starts at k. -/
def lastDial : K → List K → K
  | k, [] => k
  | _, k' :: ks => lastDial k' ks

/-- 2. Along any path of nonzero dials the slope never changes. -/
theorem carry_slope (k : K) (ks : List K) (a : K) (h : ∀ x ∈ ks, x ≠ 0) :
    1 + lastDial k ks * carry k ks a = 1 + k * a := by
  induction ks generalizing k a with
  | nil => rfl
  | cons k' ks ih =>
    have hk' : k' ≠ 0 := h k' (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, x ≠ 0 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    show 1 + lastDial k' ks * carry k' ks (transport k k' a) = 1 + k * a
    rw [ih k' (transport k k' a) hks, transport_keeps_slope k k' a hk']

/-- 2. So a value carried around any closed loop of nonzero dials comes back unchanged. -/
theorem carry_loop (k : K) (ks : List K) (a : K) (hk : k ≠ 0) (h : ∀ x ∈ ks, x ≠ 0)
    (hloop : lastDial k ks = k) : carry k ks a = a := by
  have hs := carry_slope k ks a h
  rw [hloop] at hs
  constructive_arith

/-- 3. A cell on dial k₁ meets a cell on dial k₂, the result read on dial k₃: its value. -/
def mixed (k₁ k₂ k₃ a b : K) : K := ((1 + k₁ * a) * (1 + k₂ * b) - 1) / k₃

/-- 3. Its slope is the product of the two slopes. -/
theorem mixed_lift (k₁ k₂ k₃ a b : K) (h : k₃ ≠ 0) :
    1 + k₃ * mixed k₁ k₂ k₃ a b = (1 + k₁ * a) * (1 + k₂ * b) := by
  unfold mixed; constructive_arith

/-- 3. And no other value on dial k₃ has that slope. -/
theorem mixed_unique (k₁ k₂ k₃ a b c : K) (h : k₃ ≠ 0)
    (hc : 1 + k₃ * c = (1 + k₁ * a) * (1 + k₂ * b)) : c = mixed k₁ k₂ k₃ a b := by
  unfold mixed; constructive_arith

/-- 3. On one shared dial it is the operation itself. -/
theorem mixed_same_dial (k a b : K) (h : k ≠ 0) : mixed k k k a b = circK k a b := by
  unfold mixed circK; constructive_arith

/-- 4. The relative slope of two cells is unchanged when both change dial. -/
theorem relative_slope_regauge (ki kj ki' kj' ai aj : K) (hi : ki' ≠ 0) (hj : kj' ≠ 0) :
    (1 + kj' * transport kj kj' aj) / (1 + ki' * transport ki ki' ai)
      = (1 + kj * aj) / (1 + ki * ai) := by
  rw [transport_keeps_slope kj kj' aj hj, transport_keeps_slope ki ki' ai hi]

end Dials

section Rates
variable {R : Type} [CommRing R] {ι : Type}

/-- 5. A cell's clock rate as its own dial: the rate keeps a share μ of itself and moves
with the sync pull F; the clock then turns by the new rate. -/
def rateStep (μ : R) (F : (ι → R) → ι → R) (θ κ : ι → R) : (ι → R) × (ι → R) :=
  let κ' := fun i => μ * κ i + F θ i
  (fun i => θ i + κ' i, κ')

/-- 5. With the rate read as the last step, κ = θ − θ_prev, that is axiom 5's write. -/
theorem rate_dial_is_axiom5 (μ : R) (F : (ι → R) → ι → R) (prev cur : ι → R) :
    (rateStep μ F cur (fun i => cur i - prev i)).1 = AppendOnly.write μ F prev cur := by
  funext i
  unfold rateStep AppendOnly.write
  constructive_arith

/-- 5. And the new rate is again the last step, so the reading holds at every step. -/
theorem rate_is_last_step (μ : R) (F : (ι → R) → ι → R) (θ κ : ι → R) :
    (rateStep μ F θ κ).2 = fun i => (rateStep μ F θ κ).1 i - θ i := by
  funext i
  unfold rateStep
  constructive_arith

end Rates

end LocalK
