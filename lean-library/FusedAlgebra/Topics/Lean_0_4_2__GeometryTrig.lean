/-
  Fused Hyperoperation Algebra: geometry and trigonometry out of the circle operation (called mult-add before 1.0).
  Core Lean 4.37 only (no mathlib), no `sorry`. Imports the library and NumberPlane.

  Geometry:  the corner square ab of (1 + a)(1 + b) is Euclid's gnomon (Elements II.4);
             the circle operation of a with itself is the L-shaped strip that grows a square,
             the circle operation applied three times is the cube's layers 3, 3, 1; Galileo's falling-body
             distances 1, 3, 5, 7 are exactly those gnomons.
  Pythagoras: 1 + x·i is the right triangle with legs 1 and x. Combining two of them by the circle operation adds
             their angles; the slopes combine by tangent addition (the landscape point (0, 1))
             and the squared hypotenuses multiply. Squaring one gives Euclid's triples.
  Trigonometry: the sine and cosine addition laws are the multiplication at (0, 1);
             cubing 1 + x·i sends the cube's layers 1, 3, 3, 1 alternately to the two axes
             (triple-angle formula); the law of cosines is the norm on the line q = 1, and
             real triangles exist exactly in the turning country of that line.

  LIBRARY NOTE: copied from simple-laws/lean/GeometryTrig.lean (Nov 25) as Topics/Lean_0_4_2__GeometryTrig.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Topics.Lean_0_4_2__NumberPlane
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SimpleLaws
open CircleOp

/-! ## Geometry -/

/-- the rectangle: (1 + a)(1 + b) = the unit square + two strips + the corner square -/
theorem rectangle_corner (a b : Int) : (1 + a) * (1 + b) = 1 + a + b + a * b := by
  rw [← slope_of_circ_equal_product_of_slopes, circ_def]; constructive_ring

/-- Euclid II.4, the gnomon: the circle operation of a with itself is the L-shaped strip 2a + a² -/
theorem gnomon (a : Int) : circ a a = 2 * a + a * a := by unfold circ; constructive_ring

/-- Euclid II.4 in full: (a + b)² = a² + 2ab + b² -/
theorem euclid_II_4 (a b : Int) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by constructive_ring

/-- the cube: the circle operation applied three times gives the layers 3, 3, 1 (with the unit cube, 1, 3, 3, 1) -/
theorem cube_layers (a : Int) : circ (circ a a) a = 3 * a + 3 * (a * a) + a * a * a := by
  simp only [← circK_one]
  rw [circK_assoc, ← Moves.Borrowed.aggregate_three, Moves.Borrowed.groupBy_three]; constructive_ring

/-- the box: three different sides give the corners a+b+c, ab+bc+ca, abc -/
theorem box_corners (a b c : Int) :
    circ (circ a b) c = (a + b + c) + (a * b + b * c + c * a) + a * b * c := by
  simp only [← circK_one]
  rw [circK_assoc, ← Moves.Borrowed.aggregate_three, Moves.Borrowed.groupBy_three]; constructive_ring

/-- Galileo's square-cube law (1638): grow every length by a; area grows by A = a ◯ a and
    volume by A ◯ a, so weight per unit of strength grows by the factor 1 + a -/
theorem square_cube (a : Int) : 1 + circ (circ a a) a = (1 + circ a a) * (1 + a) :=
  slope_of_circ_equal_product_of_slopes _ _

/-- Galileo's odd-number rule: the distances fallen in successive equal times -/
def fall : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * n + 1

/-- total distance after n equal times -/
def fallen : Nat → Nat
  | 0 => 0
  | n + 1 => fallen n + fall (n + 1)

/-- `fallen` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem fallen_eq_aggregate (n : Nat) : fallen n = (CircleOp.chain 0 ((List.range n).map (fun i => fall (i + 1)))).aggregate :=
  Moves.running_sum_eq_aggregate fallen _ rfl (fun _ => rfl) n

/-- each step's distance is the gnomon that grows an n-square into an (n+1)-square -/
theorem fall_is_gnomon (n : Nat) : (n + 1) * (n + 1) = n * n + fall (n + 1) := by
  simp only [fall]; constructive_ring

/-- so the distance fallen is the square of the time: d ∝ t² -/
theorem fallen_square (n : Nat) : fallen n = n * n := by
  have t := Moves.running_sum_telescopes 1 fallen (fun n => fall (n + 1)) (fun n => n * n) rfl (fun _ => rfl)
    (fun n => by simp only [fall]; constructive_ring) n
  simpa only [Nat.one_mul, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] using t

/-- the gnomon step is the circle operation's lift on Nat: (n ◯ n) + 1 = (n + 1)² -/
theorem gnomon_lift (n : Nat) : circ n n + 1 = (n + 1) * (n + 1) := circ_add_one n n

/-- Pythagoras by the "bride's chair": the square on a + b holds the tilted square on c and
    four right triangles of area ab/2. Given that area count, c² = a² + b². -/
theorem pythagoras_from_areas (a b c : Int) (h : (a + b) * (a + b) = c * c + 2 * a * b) :
    c * c = a * a + b * b := calc
  c * c = c * c + 2 * a * b - 2 * a * b := by constructive_ring
  _ = (a + b) * (a + b) - 2 * a * b := by rw [h]
  _ = a * a + b * b := by constructive_ring

/-- the right triangle 1 + x·i: combining two of them by the circle operation multiplies squared hypotenuses,
    (1 + x²)(1 + y²) = (1 − xy)² + (x + y)²; its new slope is (x + y)/(1 − xy) -/
theorem triangles_compose (x y : Int) :
    (1 + x * x) * (1 + y * y) = (1 - x * y) * (1 - x * y) + (x + y) * (x + y) := by constructive_ring

theorem triangles_compose_norm (x y : Int) :
    norm 0 1 (mre 1 1 x 1 y) (mu 0 1 x 1 y) = norm 0 1 1 x * norm 0 1 1 y := norm_of_product_equal_product_of_norms 0 1 1 x 1 y

/-- Euclid's triples: square the triangle q + p·i (circle power 2 in the complex lift) -/
theorem euclid_triple_parts (p q : Int) : mre 1 q p q p = q * q - p * p ∧ mu 0 q p q p = 2 * p * q := by
  simp only [mre_eq_mul_sub_mul_mul, mu_eq_add_add_mul_mul]; constructor <;> constructive_ring

theorem euclid_triple (p q : Int) :
    (q * q - p * p) * (q * q - p * p) + (2 * p * q) * (2 * p * q) = (q * q + p * p) * (q * q + p * p) := by
  constructive_ring

example : 3 * 3 + 4 * 4 = 5 * 5 ∧ 5 * 5 + 12 * 12 = 13 * 13 := by decide

/-! ## Trigonometry -/

/-- angle addition: (cos α + i sin α)(cos β + i sin β) at the complex point (0, 1) -/
theorem angle_addition (c1 s1 c2 s2 : Int) :
    mre 1 c1 s1 c2 s2 = c1 * c2 - s1 * s2 ∧ mu 0 c1 s1 c2 s2 = c1 * s2 + s1 * c2 := by
  simp only [mre_eq_mul_sub_mul_mul, mu_eq_add_add_mul_mul]; constructor <;> constructive_ring

/-- cos² + sin² = 1 survives angle addition: the unit circle is closed under the product -/
theorem unit_circle_closed (c1 s1 c2 s2 : Int)
    (h1 : c1 * c1 + s1 * s1 = 1) (h2 : c2 * c2 + s2 * s2 = 1) :
    (c1 * c2 - s1 * s2) * (c1 * c2 - s1 * s2) + (c1 * s2 + s1 * c2) * (c1 * s2 + s1 * c2) = 1 := by
  -- norms multiply (the number plane's norm_of_product_equal_product_of_norms at k = 0, q = 1), and both norms are 1
  calc (c1 * c2 - s1 * s2) * (c1 * c2 - s1 * s2) + (c1 * s2 + s1 * c2) * (c1 * s2 + s1 * c2)
      = norm 0 1 (mre 1 c1 s1 c2 s2) (mu 0 c1 s1 c2 s2) := by unfold norm; simp only [mre_eq_mul_sub_mul_mul, mu_eq_add_add_mul_mul]; constructive_ring
    _ = norm 0 1 c1 s1 * norm 0 1 c2 s2 := norm_of_product_equal_product_of_norms 0 1 c1 s1 c2 s2
    _ = (c1 * c1 + s1 * s1) * (c2 * c2 + s2 * s2) := by unfold norm; constructive_ring
    _ = 1 := by rw [h1, h2]; constructive_ring

/-- tangent addition is the landscape law at (0, 1): numerator x + y, denominator 1 − xy -/
theorem tangent_addition (x y : Int) :
    LandscapeMap.num 0 x y = x + y ∧ LandscapeMap.den 1 x y = 1 - x * y := by
  unfold LandscapeMap.num LandscapeMap.den circK; constructor <;> constructive_ring

/-- double angle: (1 + x i)² = (1 − x²) + 2x·i, so tan 2θ = 2t/(1 − t²) -/
theorem double_angle (x : Int) : mre 1 1 x 1 x = 1 - x * x ∧ mu 0 1 x 1 x = 2 * x := by
  simp only [mre_eq_mul_sub_mul_mul, mu_eq_add_add_mul_mul]; constructor <;> constructive_ring

/-- triple angle: (1 + x i)³ = (1 − 3x²) + (3x − x³)·i: the cube's layers 1, 3, 3, 1
    land alternately on the real and the i axis, with the signs of i², i³ -/
theorem triple_angle (x : Int) :
    mre 1 (mre 1 1 x 1 x) (mu 0 1 x 1 x) 1 x = 1 - 3 * (x * x) ∧
    mu 0 (mre 1 1 x 1 x) (mu 0 1 x 1 x) 1 x = 3 * x - x * x * x := by
  simp only [mre_eq_mul_sub_mul_mul, mu_eq_add_add_mul_mul]; constructor <;> constructive_ring

/-- the law of cosines is the norm on the line q = 1, with k = −2 cos C:
    c² = a² + k·ab + b². At k = 0 it is Pythagoras. -/
theorem law_of_cosines_norm (k a b : Int) : norm k 1 a b = a * a + k * a * b + b * b := by
  unfold norm; constructive_ring

-- `law_of_cosines_right_angle`: same statement as `SimpleLaws.norm_complex`, kept there (one proof per fact, Dec 17, 2026).

/-- on the border (k = ±2, angle 180° or 0°) the triangle is flat: c = a + b or c = a − b -/
theorem flat_triangle_open (a b : Int) : norm 2 1 a b = (a + b) * (a + b) := by unfold norm; constructive_ring
theorem flat_triangle_shut (a b : Int) : norm (-2) 1 a b = (a - b) * (a - b) := by unfold norm; constructive_ring

/-- inside the turning country (k² ≤ 4) every side-squared is a true length, never negative -/
theorem triangle_lengths_real (k a b : Int) (h : k * k ≤ 4) : 0 ≤ 4 * norm k 1 a b :=
  norm_nonneg_turning k 1 a b (by constructive_linarith)

/-- past the border (k² > 4, "cos C" beyond ±1) a side-squared can go negative:
    the triangles of relativity, where cosine becomes cosh -/
example : norm 3 1 1 (-1) = -1 := by decide

end SimpleLaws
