/-
  FusedAlgebra.Topics.Lean_2_1_1__CubeCorners: the corners of a cube, counted and weighed (tree 2.1.1, Dec 22, 2026)
  ================================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page: topics/2__shapes/2_1_1__tesseract/README.md.

  **The picture.** Cut a box with sides 1 + a₁, …, 1 + aₙ at 1 on every axis. It falls into one piece per corner of the
  n-cube. A corner is the list of axes that are switched on, so the corners are the sub-lists of the list of axes
  (`CircleOp.groups`), and its piece has size the product of its axes' aᵢ. The grade of a corner, its dimension, is how
  many axes are on.

    1. **Counting.** Grade k has "n choose k" corners (`countP_corners_of_grade`), read off the cube's own layers
       (`Cube.layer`): switch the last axis off or on.
    2. **Weighing.** Weights on corners: a point's own weights (`ofPoint`, and back, `toPoint_ofPoint`), adding up every
       corner inside a face (`zeta`), and evaluating at a point (`eval`).
    3. In box coordinates the operation, axis by axis, is plain multiplication (`zeta_ofPoint_circ`).
    4. With no interaction every soliton weight is 1 (`solitonWeights_one`).

  The count uses the same counting of a list by a yes-or-no test (`List.countP`) as the sizes of sets on page 7.1.5.1
  (`SetsFromOperation.counting`). Already in core, and cited rather than proved again: the pieces add up to the box
  (`CircleOp.one_add_foldCirc_eq_corners`) and the slopes multiply (`CircleOp.slope_of_circ_aggregate_equal_product_of_slopes`).

  Known mathematics: the number of k-subsets, the expansion of ∏(1 + aᵢ), the zeta transform on subsets (Rota 1964),
  Hirota's soliton weights (1971). First proved with Mathlib in topics/2__shapes/2_1_1__tesseract/TesseractCoords.lean.
-/
import FusedAlgebra.Lean_0_1_2__Cube
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace CircleOp.CubeCorners
open CircleOp CircleOp.Cube Lean.Grind

/-! ## 1. Counting the corners of each grade -/

/-- **There are "n choose k" corners of grade k**: among the sub-lists of a list of n axes, those with k entries number
    `layer n k`, the cube's k-th layer.
    Plain words: the ways to switch on k of n axes.
    Formal: C(n, k) as Pascal's rule builds it, for every n and k at once.
    Shape: an (n+1)-cube is two n-cubes; a corner of grade k + 1 is one of grade k + 1 in the first or of grade k in the
    second, with the new axis on. -/
theorem countP_corners_of_grade {ι : Type} : ∀ (axes : List ι) (k : Nat),
    (groups axes).countP (fun g => g.length == k) = layer axes.length k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | a :: axes, k => by
    rw [groups, List.countP_append, List.countP_map, countP_corners_of_grade axes k]
    cases k with
    | zero =>
      have h0 : ∀ l : List (List ι), l.countP ((fun g => g.length == 0) ∘ fun g => a :: g) = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [h0, layer_zero_right, layer_zero_right]
    | succ k =>
      have h1 : ((fun g : List ι => g.length == k + 1) ∘ fun g => a :: g) = fun g => g.length == k := rfl
      rw [h1, countP_corners_of_grade axes k, List.length_cons, layer_succ_succ, Nat.add_comm]

/-- The tesseract's layers are 1, 4, 6, 4, 1. -/
example : (List.range 5).map (fun k => (groups [0, 1, 2, 3]).countP fun g => g.length == k) = [1, 4, 6, 4, 1] := by decide

/-! ## 2. Weights on corners -/

section Semiring
variable {R ι : Type} [CommSemiring R]

/-- A point's own weights: a corner holds the product of the entries of its axes, the size of its piece of the box. -/
def ofPoint (a : ι → R) (g : List ι) : R := prodL (g.map a)

/-- Back to the point: read the corners with one axis on. -/
def toPoint (c : List ι → R) (i : ι) : R := c [i]

/-- Box coordinates (the zeta transform): add up the weights of every corner inside the face T. -/
def zeta (c : List ι → R) (T : List ι) : R := sumL ((groups T).map c)

/-- Evaluating weights at a point x: each corner's weight times x's piece there, added over the cube on the given axes. -/
def eval (axes : List ι) (x : ι → R) (c : List ι → R) : R := zeta (fun g => c g * ofPoint x g) axes

/-- **Nothing is lost going to corners and back.** Shape: the edges from the origin are the point's own coordinates. -/
theorem toPoint_ofPoint (a : ι → R) : toPoint (ofPoint a) = a := by
  funext i; show a i * 1 = a i; exact Semiring.mul_one _

/-- **Box coordinates of a point are the sizes of sub-boxes**: the corners inside T add up to ∏ (1 + aᵢ) over T.
    Shape: the pieces of the box with sides 1 + aᵢ, put back together. -/
theorem zeta_ofPoint (a : ι → R) (T : List ι) : zeta (ofPoint a) T = prodL (T.map fun i => 1 + a i) := by
  have h := one_add_foldCirc_eq_corners (T.map a)
  rw [groups_map, List.map_map, slope_of_circ_aggregate_equal_product_of_slopes, List.map_map] at h
  exact h.symm

/-- **Every weight 1, evaluated at x, is the box** ∏ (1 + xᵢ). -/
theorem eval_ones (axes : List ι) (x : ι → R) : eval axes x (fun _ => 1) = prodL (axes.map fun i => 1 + x i) := by
  rw [← zeta_ofPoint]; show zeta _ axes = zeta _ axes; congr 1; funext g; exact Semiring.one_mul _

/-- **In box coordinates the operation, axis by axis, is multiplication.**
    Shape: stretch every side of one box by the matching side of the other, and the sizes multiply. -/
theorem zeta_ofPoint_circ (a b : ι → R) (T : List ι) :
    zeta (ofPoint fun i => circ (a i) (b i)) T = zeta (ofPoint a) T * zeta (ofPoint b) T := by
  rw [zeta_ofPoint, zeta_ofPoint, zeta_ofPoint]
  induction T with
  | nil => simp only [List.map, prodL]; constructive_ring
  | cons i T ih => simp only [List.map, prodL]; rw [ih, slope_of_circ_equal_product_of_slopes]; constructive_ring

/-- Hirota's soliton weights: a corner gets the product of the interactions A i j over its pairs, i before j. -/
def solitonWeights (A : ι → ι → R) : List ι → R
  | [] => 1
  | i :: g => prodL (g.map (A i)) * solitonWeights A g

/-- **With no interaction every soliton weight is 1**, so the tau function is the plain box (`eval_ones`). -/
theorem solitonWeights_one : solitonWeights (fun _ _ : ι => (1 : R)) = fun _ => 1 := by
  funext g
  induction g with
  | nil => rfl
  | cons i g ih =>
    have h1 : ∀ l : List ι, prodL (l.map fun _ => (1 : R)) = 1 := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.map, prodL]; rw [ih]; exact Semiring.one_mul _
    show prodL (g.map fun _ => (1 : R)) * _ = 1
    rw [h1, ih]; exact Semiring.one_mul _

end Semiring

end CircleOp.CubeCorners
