/-
  Fused Hyperoperation Algebra: every point of the landscape is the circle operation (called mult-add before 1.0) in a number system.
  Core Lean 4.37 only (no mathlib), no `sorry`. Imports the shared library.

  Pick a new unit u with u² = k·u − q (so u + ū = k and u·ū = q). Numbers are a + b·u.
  Combine the two "tilted ones" 1 + x·u and 1 + y·u by the circle operation:
      (1 + x u)(1 + y u) = (1 − q x y) + (x + y + k x y)·u
  Read the result as a slope (u-part over real part) and you get exactly the landscape law
  at (k, q):  (x + y + k x y) / (1 − q x y).
  The norm N(a + b u) = a² + k a b + q b² multiplies, so each point carries its own geometry:
    turning country (k² < 4q)  : N is a sum of squares in disguise  -> Euclid (circles, rotation)
    border          (k² = 4q)  : N is one square                    -> Galileo (no length one way)
    two walls       (k² > 4q)  : N splits into two factors          -> Einstein (light cone = walls)
  Classical: Clifford (1873), Study, Yaglom "A Simple Non-Euclidean Geometry" (1979).

  LIBRARY NOTE: copied from simple-laws/lean/NumberPlane.lean (Nov 25) as Topics/Lean_0_4_2__NumberPlane.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Topics.Lean_0_4_1__Landscape
import FusedAlgebra.Topics.Lean_0_1_7__JetFields
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SimpleLaws
open CircleOp

/-! ### 1. The number system at (k, q): a + b·u with u² = k·u − q -/

/-- real part of (a + b u)(c + d u), a number on two dials (page 0.1.9); k plays no part in it -/
def mre (q a b c d : Int) : Int := (⟨a, b⟩ * ⟨c, d⟩ : QuadraticNumber 0 q).re
/-- u-part of (a + b u)(c + d u); q plays no part in it -/
def mu (k a b c d : Int) : Int := (⟨a, b⟩ * ⟨c, d⟩ : QuadraticNumber k 0).im

theorem mre_eq_mul_sub_mul_mul (q a b c d : Int) : mre q a b c d = a * c - q * b * d := rfl
theorem mu_eq_add_add_mul_mul (k a b c d : Int) : mu k a b c d = a * d + b * c + k * b * d := rfl

/-- the multiplication really is "u² = k u − q": expand (a + b u)(c + d u) and replace u² -/
theorem mul_rule (k q a b c d u : Int) (hu : u * u = k * u - q) :
    (a + b * u) * (c + d * u) = mre q a b c d + mu k a b c d * u := by
  simp only [mre_eq_mul_sub_mul_mul, mu_eq_add_add_mul_mul]
  have : (a + b * u) * (c + d * u) = a * c + (a * d + b * c) * u + b * d * (u * u) := by constructive_ring
  rw [this, hu]; constructive_ring

theorem mul_comm_re (q a b c d : Int) : mre q a b c d = mre q c d a b :=
  congrArg QuadraticNumber.re (QuadraticNumber.mul_comm (k := 0) (d := q) ⟨a, b⟩ ⟨c, d⟩)
theorem mul_comm_u (k a b c d : Int) : mu k a b c d = mu k c d a b :=
  congrArg QuadraticNumber.im (QuadraticNumber.mul_comm (k := k) (d := 0) ⟨a, b⟩ ⟨c, d⟩)

/-- associativity, real part and u-part -/
theorem mul_assoc_re (k q a b c d e f : Int) :
    mre q (mre q a b c d) (mu k a b c d) e f = mre q a b (mre q c d e f) (mu k c d e f) :=
  show (⟨a, b⟩ * ⟨c, d⟩ * ⟨e, f⟩ : QuadraticNumber k q).re = (⟨a, b⟩ * (⟨c, d⟩ * ⟨e, f⟩) : QuadraticNumber k q).re
  from congrArg QuadraticNumber.re (QuadraticNumber.mul_assoc ..)
theorem mul_assoc_u (k q a b c d e f : Int) :
    mu k (mre q a b c d) (mu k a b c d) e f = mu k a b (mre q c d e f) (mu k c d e f) :=
  show (⟨a, b⟩ * ⟨c, d⟩ * ⟨e, f⟩ : QuadraticNumber k q).im = (⟨a, b⟩ * (⟨c, d⟩ * ⟨e, f⟩) : QuadraticNumber k q).im
  from congrArg QuadraticNumber.im (QuadraticNumber.mul_assoc ..)

/-! ### 2. The main fact: the circle operation of tilted ones is the landscape law -/

/-- (1 + x u)(1 + y u): its real part is the landscape denominator -/
theorem tilted_re (q x y : Int) : mre q 1 x 1 y = LandscapeMap.den q x y := by
  unfold LandscapeMap.den; simp only [mre_eq_mul_sub_mul_mul]; constructive_ring

/-- ... and its u-part is the landscape numerator, x and y combined by the circle operation with dial k -/
theorem tilted_u (k x y : Int) : mu k 1 x 1 y = LandscapeMap.num k x y := by
  unfold LandscapeMap.num circK; simp only [mu_eq_add_add_mul_mul]; constructive_ring

/-- at the circle operation's own point (k, q) = (1, 0) the unit is idempotent (u² = u) and the
    u-part is the plain circle operation, with real part 1: nothing to divide by -/
theorem multadd_point_u (x y : Int) : mu 1 1 x 1 y = circ x y := by
  unfold circ; simp only [mu_eq_add_add_mul_mul]; constructive_ring
theorem multadd_point_re (x y : Int) : mre 0 1 x 1 y = 1 := by simp only [mre_eq_mul_sub_mul_mul]; constructive_ring

/-- the complex corner (0, 1), u = i: slopes add like tangents, (x + y)/(1 − x y) -/
theorem complex_point (x y : Int) : mu 0 1 x 1 y = x + y ∧ mre 1 1 x 1 y = 1 - x * y := by
  simp only [mu_eq_add_add_mul_mul, mre_eq_mul_sub_mul_mul]; constructor <;> constructive_ring

/-- the split corner (0, −1), u² = 1: velocity addition, (x + y)/(1 + x y) -/
theorem split_point (x y : Int) : mu 0 1 x 1 y = x + y ∧ mre (-1) 1 x 1 y = 1 + x * y := by
  simp only [mu_eq_add_add_mul_mul, mre_eq_mul_sub_mul_mul]; constructor <;> constructive_ring

/-- the dual corner (0, 0), u² = 0: Galileo's velocity addition, plain x + y over 1 -/
theorem dual_point (x y : Int) : mu 0 1 x 1 y = x + y ∧ mre 0 1 x 1 y = 1 := by
  simp only [mu_eq_add_add_mul_mul, mre_eq_mul_sub_mul_mul]; constructor <;> constructive_ring

/-! ### 3. The norm: each point's own Pythagoras -/

def norm (k q a b : Int) : Int := a * a + k * a * b + q * b * b

/-- the norm multiplies (the generalized Brahmagupta–Fibonacci identity) -/
theorem norm_of_product_equal_product_of_norms (k q a b c d : Int) :
    norm k q (mre q a b c d) (mu k a b c d) = norm k q a b * norm k q c d :=
  QuadraticNumber.norm_of_product_equal_product_of_norms (k := k) (d := q) ⟨a, b⟩ ⟨c, d⟩

/-- the norm is the number times its conjugate: with ū = k − u, (a + b u)(a + b ū) = N -/
theorem norm_conj (k q a b u : Int) (hu : u * u = k * u - q) :
    (a + b * u) * (a + b * (k - u)) = norm k q a b := by
  unfold norm
  have : (a + b * u) * (a + b * (k - u)) = a * a + k * a * b + b * b * (k * u - u * u) := by constructive_ring
  rw [this, hu]; constructive_ring

/-- 4·N splits as a square plus (4q − k²)·b²: the sign of 4q − k² picks the country -/
theorem four_norm (k q a b : Int) :
    4 * norm k q a b = (2 * a + k * b) * (2 * a + k * b) + (4 * q - k * k) * (b * b) := by
  unfold norm; constructive_ring

-- `sq_nonneg` (a square is never negative (core Lean has no lemma by this name, so we prove it)): same statement as `OrderedFieldFacts.mul_self_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- turning country: when 4q ≥ k² the norm is never negative (a true length) -/
theorem norm_nonneg_turning (k q a b : Int) (h : k * k ≤ 4 * q) : 0 ≤ 4 * norm k q a b := by
  rw [four_norm]
  have h1 : 0 ≤ (2 * a + k * b) * (2 * a + k * b) := OrderedFieldFacts.mul_self_nonneg _
  have h2 : 0 ≤ 4 * q - k * k := by constructive_linarith
  have h3 : 0 ≤ (4 * q - k * k) * (b * b) := Int.mul_nonneg h2 (OrderedFieldFacts.mul_self_nonneg b)
  constructive_linarith

/-- border: when k² = 4q the norm is one square, (2a + k b)²/4 (Galileo: lengths only one way) -/
theorem norm_border (k q a b : Int) (h : k * k = 4 * q) :
    4 * norm k q a b = (2 * a + k * b) * (2 * a + k * b) := by
  rw [four_norm, ← h]; constructive_ring

/-- two walls: write k = −(r + s), q = r s; the norm splits into two light-cone factors -/
theorem norm_walls (r s a b : Int) : norm (-(r + s)) (r * s) a b = (a - r * b) * (a - s * b) := by
  unfold norm; constructive_ring

/-- Pythagoras at the complex corner: a² + b² -/
theorem norm_complex (a b : Int) : norm 0 1 a b = a * a + b * b := by unfold norm; constructive_ring
/-- the spacetime interval at the split corner: a² − b² -/
theorem norm_split (a b : Int) : norm 0 (-1) a b = a * a - b * b := by unfold norm; constructive_ring
/-- Galileo at the dual corner: only a² survives -/
theorem norm_dual (a b : Int) : norm 0 0 a b = a * a := by unfold norm; constructive_ring

/-! ### 4. The circle operation's own geometry: its unit circle is Boyle's hyperbola -/

/-- at (1, 0) the norm is a·(a + b): in the coordinates X = a, Y = a + b it is X·Y -/
theorem norm_multadd (a b : Int) : norm 1 0 a b = a * (a + b) := by unfold norm; constructive_ring

/-- the tilted one 1 + x u at the circle operation's point has norm 1·(1 + x): its lift -/
theorem norm_multadd_tilted (x : Int) : norm 1 0 1 x = 1 + x := by unfold norm; constructive_ring

/-- the product of two tilted ones has norm (1 + x)(1 + y) = 1 + (x ◯ y) -/
theorem norm_multadd_lift (x y : Int) :
    norm 1 0 (mre 0 1 x 1 y) (mu 1 1 x 1 y) = 1 + circ x y := by
  unfold norm circ; simp only [mre_eq_mul_sub_mul_mul, mu_eq_add_add_mul_mul]; constructive_ring

/-- the unit circle N = 1 at the circle operation's point is the curve x ◯ y = 0, i.e. (1 + x)(1 + y) = 1:
    a hyperbola whose asymptotes are the walls x = −1 and y = −1 -/
theorem unit_circle_is_hyperbola (x y : Int) : circ x y = 0 ↔ (1 + x) * (1 + y) = 1 := by
  rw [← slope_of_circ_equal_product_of_slopes]
  constructor
  · intro h; rw [h]; rfl
  · intro h; constructive_linarith

end SimpleLaws
