/-
  BooleanLattice: the circle operation lives on the corners of a cube (Nov 25, 2026)
  =============================================================================
  A chain of n circle operations is a sum over the 2ⁿ − 1 non-empty corners of the
  n-cube (the Boolean lattice Bₙ). The dial k weights a corner of rank m by k^(m−1);
  the plane's two dials (k, d) weight it by the Lucas numbers U_m(k, d). At k = −1
  the chain is inclusion–exclusion. In a poset's incidence algebra, the way back of
  the strict zeta function is the Möbius function (Rota, Hall).

  Companion: topics/0__trunk/0_1_2__boolean-lattice/README.md, checks.py (92 exact checks).
  Core Lean 4.37, imports the library's Base for `circK`.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross

namespace BooleanLattice
open CircleOp

section Comm
variable {R : Type} [Lean.Grind.CommRing R]

/-- Four steps: every non-empty corner of the 4-cube (the tesseract) once,
    a rank-m corner weighted k^(m−1). -/
theorem chain4_corners (k a b c d : R) :
    circK k (circK k (circK k a b) c) d =
      (a + b + c + d) + k * (a*b + a*c + a*d + b*c + b*d + c*d)
        + k * k * (a*b*c + a*b*d + a*c*d + b*c*d) + k * k * k * (a*b*c*d) := by
  rw [show circK k (circK k (circK k a b) c) d = (chain k [a, b, c, d]).aggregate by
    simp only [aggregate_cons, aggregate_nil, circK_zero, circK_assoc],
    Moves.Borrowed.yield_aggregate_equal_weighted_sum_of_elementary_symmetric_polynomials]
  simp only [List.length_cons, List.length_nil, Moves.Borrowed.layers, Moves.Borrowed.esymm]
  constructive_ring

/-- k = −1 is inclusion–exclusion: the chance that at least one of three
    independent events happens. -/
theorem incl_excl3 (p q r : R) :
    circK (-1) (circK (-1) p q) r = 1 - (1 - p) * (1 - q) * (1 - r) := by
  rw [circK_either, one_sub_circK_neg_one]

/-- The plane's law (x + y + k·xy)/(1 − d·xy) with k = α + β and d = αβ turns into
    multiplication under x ↦ (1 + αx)/(1 + βx). Stated cross-multiplied, so it
    holds in any commutative ring. -/
theorem plane_lift (α β x y : R) :
    let N := x + y + (α + β) * x * y
    let D := 1 - (α * β) * x * y
    (D + α * N) * ((1 + β * x) * (1 + β * y)) = ((1 + α * x) * (1 + α * y)) * (D + β * N) := by
  intro N D; dsimp only [N, D]; constructive_ring

/-- Three steps on the plane, numerator: corners weighted by the Lucas numbers
    U₁ = 1, U₂ = k, U₃ = k² − d. (The two-step law is N/D; one more step with z
    has numerator N + D·z + k·N·z.) -/
theorem plane_chain3_num (k d x y z : R) :
    let N := x + y + k * x * y
    let D := 1 - d * x * y
    N + D * z + k * N * z = (x + y + z) + k * (x*y + x*z + y*z) + (k * k - d) * (x*y*z) := by
  intro N D; dsimp only [N, D]; constructive_ring

/-- Three steps on the plane, denominator: 1 − d·(U₁·e₂ + U₂·e₃). -/
theorem plane_chain3_den (k d x y z : R) :
    let N := x + y + k * x * y
    let D := 1 - d * x * y
    D - d * N * z = 1 - d * ((x*y + x*z + y*z) + k * (x*y*z)) := by
  intro N D; dsimp only [N, D]; constructive_ring

/-- The tangent of a sum of three angles, (k, d) = (0, 1): odd corners with
    alternating signs over even corners. -/
theorem tangent3 (x y z : R) :
    let N := x + y
    let D := 1 - x * y
    (N + D * z) = (x + y + z) - x*y*z ∧ (D - N * z) = 1 - (x*y + x*z + y*z) := by
  intro N D; dsimp only [N, D]; constructor <;> constructive_ring

/-- Relativistic velocity addition, (k, d) = (0, −1): odd corners over even corners. -/
theorem velocity3 (x y z : R) :
    let N := x + y
    let D := 1 + x * y
    (N + D * z) = (x + y + z) + x*y*z ∧ (D + N * z) = 1 + (x*y + x*z + y*z) := by
  intro N D; dsimp only [N, D]; constructor <;> constructive_ring

end Comm

section NonComm
variable {R : Type} [Lean.Grind.Ring R]

/-- The circle operation with dial k in a ring where order matters (k written on the left). -/
def ncirc (k a b : R) : R := a + b + k * a * b

/-- Three steps when order matters: every non-empty corner of the cube once, its
    factors in chain order. -/
theorem nchain3_corners (k a b c : R) :
    ncirc k (ncirc k a b) c = (a + b + c) + k * (a * b + a * c + b * c) + k * k * (a * b * c) := by
  unfold ncirc
  -- Order matters here, so the steps are written out: distribute, then move c past the rank-2 corner a·b.
  simp only [Lean.Grind.Semiring.left_distrib, Lean.Grind.Semiring.right_distrib, Lean.Grind.Semiring.mul_assoc,
    Lean.Grind.Semiring.add_assoc]
  rw [← Lean.Grind.Semiring.add_assoc (k * (a * b)) c, Lean.Grind.Semiring.add_comm (k * (a * b)) c,
    Lean.Grind.Semiring.add_assoc c]

/-- Rota and Hall in one line: if no chain is longer than 2 steps (η³ = 0, as for the
    strict zeta function of a poset of rank 2), the way back of η under the circle
    operation is −η + η², the alternating count of chains; so 1 + (−η + η²) is the
    Möbius function. (For dial k, replace η by k·η.) -/
theorem way_back_of_strict_zeta (η : R) (h : η * η * η = 0) :
    ncirc 1 η (-η + η * η) = 0 := by
  unfold ncirc
  -- The identity with η generalised: x − x cancels, then x·x + x·(−x) = x·(x − x) = 0.
  have e : ∀ x : R, x + (-x + x * x) + 1 * x * (-x + x * x) = x * x * x := by
    intro x
    simp only [Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.left_distrib, Lean.Grind.Semiring.mul_assoc,
      ← Lean.Grind.Semiring.add_assoc]
    rw [Lean.Grind.Semiring.add_comm x (-x), Lean.Grind.Ring.neg_add_cancel, Lean.Grind.Semiring.add_comm 0,
      Lean.Grind.Semiring.add_zero, ← Lean.Grind.Semiring.left_distrib, Lean.Grind.Semiring.add_comm x (-x),
      Lean.Grind.Ring.neg_add_cancel, Lean.Grind.Semiring.mul_zero, Lean.Grind.Semiring.add_comm 0,
      Lean.Grind.Semiring.add_zero]
  rw [e, h]

end NonComm
end BooleanLattice
