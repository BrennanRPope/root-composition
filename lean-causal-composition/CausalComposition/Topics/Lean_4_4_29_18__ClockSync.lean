/-
  4.4.29.18 Local clocks that tend to agree: the exact pieces
  ===========================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md and its
  checks.py. Core Lean only (no mathlib), no `sorry`. Imports Base and 4.4.29.15 (RopeFromLaw).

  Folded into the axioms on Dec 1, 2026: turns are local and no clock is shared, but a synchronization process tends to make
  clocks the same.

  The local-turn assumption is made explicit here as a structure, `LocalClocks`: every point carries its own
  clock (its own zero of turn) with an inverse, and nothing else; there is no field for a shared clock. Proved:
    1. re-zeroing every clock leaves the link comparison covariant (`relink_covariant`, from
       `RopeFromLaw.link_covariant`);
    2. a turn held around a loop can't be synced away: re-zeroing the clocks leaves the loop product unchanged
       (`loop_invariant`; the holonomy, Wilson 1974), while a single link can always be synced to 1
       (`link_syncs_away`). So syncing removes every offset except the turns knots hold;
    3. springs in series: a clock offset x across a free link turn a, with link stiffness K and sync stiffness s,
       costs K(x − a)² + s·a² ≥ (Ks/(K+s))·x², with equality at the best a (`series_springs`). With s = 0 the
       links eat every offset and nothing syncs;
    4. the slope of the slope of a 1/r field is tidal: its three diagonal parts 3x² − r², 3y² − r², 3z² − r²
       sum to zero (`tidal_trace`), and on the line through the source they are 2r², −r², −r²
       (`tidal_axis_along`, `tidal_axis_across`): stretch two, squeeze one;
    5. the operation's ladder at second order: if rates multiply (the lift), the rate is exp(−U); the exact
       Schwarzschild rate in isotropic coordinates squared, ((1 − U/2)/(1 + U/2))², is 1 − 2U + 2U² − (3/2)U³ + …
       (`schwarzschild_g00`), against 1 − 2U + 2U² − (4/3)U³ + … for exp(−2U): both have PPN β = 1, and they first
       differ at U³.
-/
import FusedAlgebra.Lean_0_1__Base
import CausalComposition.Topics.Lean_4_4_29_15__RopeFromLaw
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace ClockSync

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

section Clocks
variable {R : Type} [CommRing R] {P : Type}

/-- The local-turn assumption, made explicit: each point has its own clock and its inverse; no shared clock. -/
structure LocalClocks (R : Type) [CommRing R] (P : Type) where
  clock : P → R
  inv : P → R
  inv_mul : ∀ p, inv p * clock p = 1

/-- A link L between x and y, seen after every point re-zeroes its own clock. -/
def relink (c : LocalClocks R P) (L : P → P → R) (x y : P) : R := c.clock x * L x y * c.inv y

/-- 1. The link comparison is covariant under re-zeroing every clock. -/
theorem relink_covariant (c : LocalClocks R P) (L : P → P → R) (x y : P) (X Y : R) :
    relink c L x y * (c.clock y * Y) - c.clock x * X = c.clock x * (L x y * Y - X) :=
  RopeFromLaw.link_covariant _ _ _ _ _ _ (c.inv_mul y)

/-- 2. A turn held around a loop x → y → z → x is unchanged by re-zeroing the clocks. -/
theorem loop_invariant (c : LocalClocks R P) (L : P → P → R) (x y z : P) :
    relink c L x y * relink c L y z * relink c L z x = L x y * L y z * L z x := by
  unfold relink
  have hx := c.inv_mul x; have hy := c.inv_mul y; have hz := c.inv_mul z
  have e : c.clock x * L x y * c.inv y * (c.clock y * L y z * c.inv z) * (c.clock z * L z x * c.inv x)
      = L x y * L y z * L z x * (c.inv x * c.clock x) * (c.inv y * c.clock y) * (c.inv z * c.clock z) := by
    constructive_ring
  rw [e, hx, hy, hz]; constructive_ring

/-- 2. The same round a loop of any number of places, p 0 → p 1 → … → p m = p 0. The move intertwine (page 9.2.5.9): each
    clock is a rung, and where order can be ignored the loop keeps its whole turn. -/
theorem turn_round_loop_unchanged_by_clocks (c : LocalClocks R P) (L : P → P → R) (p : Nat → P) (m : Nat) (closed : p m = p 0) :
    (Chain.mk (· * ·) 1 ((List.range m).map fun i => L (p i) (p (i + 1)))).aggregate
      = (Chain.mk (· * ·) 1 ((List.range m).map fun i => relink c L (p i) (p (i + 1)))).aggregate :=
  Moves.aggregate_unchanged_by_intertwined_links_when_start_commutes (op := (· * ·)) (e := (1 : R)) (fun i => relink c L (p i) (p (i + 1)))
    (fun i => L (p i) (p (i + 1))) (fun i => c.clock (p i)) m
    (fun i _ => by
      show c.clock (p i) * L (p i) (p (i + 1)) = c.clock (p i) * L (p i) (p (i + 1)) * c.inv (p (i + 1)) * c.clock (p (i + 1))
      rw [Semiring.mul_assoc _ (c.inv _), c.inv_mul, Semiring.mul_one])
    (congrArg c.clock closed) (CommSemiring.mul_comm _ _)
    fun a b same => by rw [← Semiring.one_mul a, ← c.inv_mul (p 0), Semiring.mul_assoc, same, ← Semiring.mul_assoc, c.inv_mul, Semiring.one_mul]

/-- 2. A single link can always be synced to 1: set the clock at y to clock x times the link. -/
theorem link_syncs_away (gx gxinv l linv : R) (hx : gxinv * gx = 1) (hl : linv * l = 1) :
    gx * l * (linv * gxinv) = 1 := by
  have e : gx * l * (linv * gxinv) = (linv * l) * (gxinv * gx) := by constructive_ring
  rw [e, hl, hx]; constructive_ring

end Clocks

section Springs
variable {R : Type} [CommRing R]

/-- 3. Springs in series: (K + s)·(K(x − a)² + s·a²) = K·s·x² + ((K + s)·a − K·x)². -/
theorem series_springs (K s x a : R) :
    (K + s) * (K * (x - a) ^ 2 + s * a ^ 2) = K * s * x ^ 2 + ((K + s) * a - K * x) ^ 2 := by
  constructive_ring

/-- 4. The tidal parts of a 1/r field sum to zero (r² = x² + y² + z²). -/
theorem tidal_trace (x y z r2 : R) (h : r2 = x ^ 2 + y ^ 2 + z ^ 2) :
    (3 * x ^ 2 - r2) + (3 * y ^ 2 - r2) + (3 * z ^ 2 - r2) = 0 := by
  subst h; constructive_ring

/-- 4. On the line through the source: stretch two along it ... -/
theorem tidal_axis_along (x : R) : 3 * x ^ 2 - (x ^ 2 + 0 ^ 2 + 0 ^ 2) = 2 * x ^ 2 := by constructive_ring

/-- 4. ... and squeeze one across it. -/
theorem tidal_axis_across (x : R) : 3 * 0 ^ 2 - (x ^ 2 + 0 ^ 2 + 0 ^ 2) = -(x ^ 2) := by constructive_ring

/-- 5. Schwarzschild's g00 in isotropic coordinates, ((1 − U/2)/(1 + U/2))², agrees with
    1 − 2U + 2U² − (3/2)U³ up to U⁴ (scaled by 8 to stay in a ring). -/
theorem schwarzschild_g00 (U : R) :
    (2 + U) ^ 2 * (2 - 4 * U + 4 * U ^ 2 - 3 * U ^ 3) - 2 * (2 - U) ^ 2 = -(U ^ 4 * (8 + 3 * U)) := by
  constructive_ring

end Springs

end ClockSync

