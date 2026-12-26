/-
  4.5.5 Penrose's spin networks: from angles to distances
  ========================================================

  Companion: topics/4__gravity/4_5_5__spin-networks/README.md, checks.py and figures.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. `grind` does the ring arithmetic.

  Brennan (Dec 1, 2026): "all right let's pick up where he left off", after a call about how
  Penrose got three-dimensional angles out of nothing but combining quantum spins. The page
  rebuilds Penrose's experiment and asks whether the operation takes it further. What is proved here,
  over any commutative ring, are the exact identities the page leans on (spins are ring elements;
  read j as a spin, 2j + 1 as the number of states):

    1. Dimensions multiply by the operation at k = 2 (`dim_lift`): (1 + 2a)(1 + 2b) = 1 + 2(a ∘₂ b),
       so the lift of spin j at k = 2 is its number of states 2j + 1.
    2. The Casimir is the operation's self-composition (`casimir_self`): a ∘₂ a = 2·a(a + 1), and the
       length L = j + 1/2 (half the lift) has L² = j(j + 1) + 1/4 (`length_sq`, written times 4).
    3. Penrose's two chances add to one (`transfer_sum`): (b + c − a + 1)(a + c − b) +
       (a + b − c)(a + b + c + 1) = 2a(2b + 1).
    4. The chance is plain geometry (`transfer_geometry`, `half_turn`): 4·(b + c − a + 1)(a + c − b)
       = (2c + 1)² − (2b + 1 − 2a)², which is 2AB(1 + cos θ) for a triangle with sides A = a,
       B = b + 1/2, C = c + 1/2 by the law of cosines.

  What is not proved here: the 6j symbol itself, the claim that it gives these chances (checked
  exactly in checks.py for 200 spin triples), the large-spin limit, Ponzano and Regge's formula,
  the sky and the signature checks. Those are checked in checks.py.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SpinNetworks

open CircleOp
open Lean.Grind

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

/-- Numbers of states multiply: the lift of spin j at dial 2 is 2j + 1. -/
theorem dim_lift (a b : R) : (1 + 2 * a) * (1 + 2 * b) = 1 + 2 * circK 2 a b := (slope_of_circK_equal_product_of_slopes 2 a b).symm

/-- The Casimir j(j + 1) is half the operation's self-composition at dial 2. -/
theorem casimir_self (j : R) : circK 2 j j = 2 * (j * (j + 1)) := by
  unfold circK; constructive_ring

/-- The length L = j + 1/2 squares to j(j + 1) + 1/4 (times 4: (2j + 1)² = 4 j(j + 1) + 1). -/
theorem length_sq (j : R) : (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 := by
  constructive_ring

/-- Penrose's experiment: the chances that b goes up or down (times 2a(2b + 1)) add to one. -/
theorem transfer_sum (a b c : R) :
    (b + c - a + 1) * (a + c - b) + (a + b - c) * (a + b + c + 1) = 2 * a * (2 * b + 1) := by
  constructive_ring

/-- The up chance (times 4a(2b + 1)) is (2c + 1)² − (2b + 1 − 2a)²: a difference of squares of
    lengths, the triangle with sides a, b + 1/2, c + 1/2. -/
theorem transfer_geometry (a b c : R) :
    4 * ((b + c - a + 1) * (a + c - b)) =
      (2 * c + 1) * (2 * c + 1) - (2 * b + 1 - 2 * a) * (2 * b + 1 - 2 * a) := by
  constructive_ring

/-- The law of cosines turned into the half turn: 2AB + (C² − A² − B²) = C² − (B − A)², so the
    chance (C² − (B − A)²)/(4AB) is (1 + cos θ)/2. -/
theorem half_turn (A B C : R) :
    2 * A * B + (C * C - A * A - B * B) = C * C - (B - A) * (B - A) := by
  constructive_ring

end SpinNetworks
