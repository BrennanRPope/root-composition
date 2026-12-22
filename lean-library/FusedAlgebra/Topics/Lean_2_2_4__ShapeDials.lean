/-
  FusedAlgebra.Topics.Lean_2_2_4__ShapeDials: one roundness dial for every polytope (tree 2.2.4)
  ================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page: topics/2__shapes/2_2_4__shape-dials/README.md.

  1. **The face-power dial.** Give each face of a polytope a number at every point x, its face value; the polytope is where no
     face value is above r. Shape n is where the n-th powers of the face values average at most rⁿ. The polytope sits in
     every shape (`poly_subset_shape`), inside shape n no face value passes r by more than a factor m^(1/n)
     (`face_le_of_mem_shape`), and the polytope is exactly what all the shapes share (`mem_all_shapes_iff`). At n = 2 the
     shape is a ball (`shape_two`).
  2. **Depth is derived.** If one corner wins in two directions it wins in every mix of them, so shapes at mixed depth are
     weighted sums of shapes already there (`common_winner`). The odds bookkeeping is `chance_complement`, `odds_rescale`.
  3. **The dodecahedron's corner.** Three pentagons at a corner tie the angle θ between faces to the pentagon's corner α by
     cos θ·(1 + cos α) = cos α. That is the operation's undo: cos α ∘₁ (−cos θ) = 0 (`dihedral_iff_undo`). The 120-cell,
     the flat, the Seifert–Weber and the projective cases follow (`dihedral_corners`).
  4. **Holes and twists.** Gluing words multiply and add through the operation: 2 − χ adds under gluing (`genus_connected_sum`),
     and χ is the slope on dial −1 of 1 − χ, so it multiplies on products (`chi_product`, `one_sub_chi_product`). The sign of
     the curvature is the sign of χ (`curvature_sign`).

  **What replaced what.** The Mathlib files in the page's folder use real numbers, absolute values and square roots. Here face
  values are any not-negative numbers of an ordered field, √5 is any s with s·s = 5, and 2π in Gauss–Bonnet is any positive
  number, since only its sign is used.

  Known: each fact by itself is standard (power means, support functions, Coxeter's dihedral angles, Gauss–Bonnet, Künneth on
  counts). Ours: the one dial for every polytope and the operation readings in 3 and 4.
-/
import FusedAlgebra.Topics.Lean_7_1_5_1_1__PropertiesLog
import FusedAlgebra.Topics.Lean_0_9__FractionCore

namespace ShapeDials

open CircleOp Lean.Grind
open OrderedFieldFacts (WholeNumbersUnbounded)

attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## 1. The face-power dial -/

section Faces
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
variable {X : Type}

/-- The polytope at level r: no face value is above r. -/
def InPoly (faces : List (X → K)) (r : K) (x : X) : Prop := ∀ f ∈ faces, f x ≤ r

/-- Shape n at level r: the n-th powers of the m face values add to at most m·rⁿ. -/
def InShape (faces : List (X → K)) (r : K) (n : Nat) (x : X) : Prop :=
  sumL (faces.map fun f => f x ^ n) ≤ (faces.length : K) * r ^ n

theorem pow_le_pow {a b : K} (ha : 0 ≤ a) (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero]; exact OrderedFieldFacts.le_refl
  | n + 1 => by
    rw [Semiring.pow_succ, Semiring.pow_succ]
    exact OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_right (pow_le_pow ha h n) ha)
      (OrderedFieldFacts.mul_le_mul_of_nonneg_left h (OrderedFieldFacts.pow_nonneg (OrderedFieldFacts.le_trans ha h)))

/-- **The polytope sits inside every shape of the dial.** Shape: if every face value is at most r, so is any average. -/
theorem poly_subset_shape (faces : List (X → K)) (x : X) (h0 : ∀ f ∈ faces, 0 ≤ f x) {r : K} (h : InPoly faces r x)
    (n : Nat) : InShape faces r n x := by
  unfold InShape
  induction faces with
  | nil => show (0 : K) ≤ ((0 : Nat) : K) * _; rw [Semiring.natCast_zero, Semiring.zero_mul]; exact OrderedFieldFacts.le_refl
  | cons f faces ih =>
    have i := ih (fun g hg => h0 g (List.mem_cons_of_mem _ hg)) fun g hg => h g (List.mem_cons_of_mem _ hg)
    have p := pow_le_pow (h0 f List.mem_cons_self) (h f List.mem_cons_self) n
    show f x ^ n + sumL (faces.map _) ≤ ((faces.length + 1 : Nat) : K) * r ^ n
    rw [Semiring.natCast_succ, show ((faces.length : K) + 1) * r ^ n = faces.length * r ^ n + r ^ n by constructive_ring]
    constructive_linarith

/-- **Inside shape n every face value is at most m^(1/n)·r**, said without roots: (face value)ⁿ ≤ m·rⁿ. This is how fast the
    corners sharpen. -/
theorem face_le_of_mem_shape (faces : List (X → K)) (x : X) (h0 : ∀ f ∈ faces, 0 ≤ f x) {r : K} {n : Nat}
    (h : InShape faces r n x) (f : X → K) (hf : f ∈ faces) : f x ^ n ≤ (faces.length : K) * r ^ n := by
  refine OrderedFieldFacts.le_trans ?_ h
  clear h
  have sum0 : ∀ l : List (X → K), (∀ g ∈ l, 0 ≤ g x) → 0 ≤ sumL (l.map fun g => g x ^ n) := by
    intro l; induction l with
    | nil => intro _; exact OrderedFieldFacts.le_refl
    | cons g l ih =>
      intro hl
      exact OrderedFieldFacts.add_nonneg (OrderedFieldFacts.pow_nonneg (hl g List.mem_cons_self))
        (ih fun k hk => hl k (List.mem_cons_of_mem _ hk))
  induction faces with
  | nil => cases hf
  | cons g faces ih =>
    show f x ^ n ≤ g x ^ n + sumL (faces.map _)
    have hg := OrderedFieldFacts.pow_nonneg (n := n) (h0 g List.mem_cons_self)
    have hr := sum0 faces fun k hk => h0 k (List.mem_cons_of_mem _ hk)
    cases hf with
    | head => constructive_linarith
    | tail _ hf =>
      have := ih (fun k hk => h0 k (List.mem_cons_of_mem _ hk)) hf
      refine OrderedFieldFacts.le_trans this ?_
      generalize sumL (faces.map fun f => f x ^ n) = S
      clear hr this
      constructive_linarith

/-- **The sharp end of the dial: the polytope is exactly what all the shapes share.**
    Plain words: turn the roundness down and the shapes close in on the flat-faced solid, and on nothing smaller or larger.
    Formal: for face values that are not negative and r > 0, x is in shape n for every n exactly when no face value is above r.
    Shape: a face value of r·(1 + e) grows as (1 + e)ⁿ ≥ 1 + n·e (Bernoulli), which passes the number of faces at a step that
    can be named, so x has already been left out of that shape. -/
theorem mem_all_shapes_iff [WholeNumbersUnbounded K] (faces : List (X → K)) (x : X) (h0 : ∀ f ∈ faces, 0 ≤ f x) {r : K}
    (hr : 0 < r) : (∀ n, InShape faces r n x) ↔ InPoly faces r x := by
  refine ⟨fun h f hf => ?_, fun h => poly_subset_shape faces x h0 h⟩
  refine if c : f x ≤ r then c else ?_
  have c := OrderedFieldFacts.lt_of_not_le c
  -- f x = r·(1 + e) with e > 0
  obtain ⟨e, he⟩ : ∃ e, e = f x / r - 1 := ⟨_, rfl⟩
  have hfe : f x = (1 + e) * r := by
    rw [he, show 1 + (f x / r - 1) = f x / r by constructive_ring, OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ne_of_gt hr)]
  have epos : 0 < e := by
    refine OrderedFieldFacts.lt_of_not_le fun hle => ?_
    have := OrderedFieldFacts.mul_nonneg (show 0 ≤ -e by constructive_linarith) (OrderedFieldFacts.le_of_lt hr)
    rw [show -e * r = r - (1 + e) * r by constructive_ring, ← hfe] at this
    exact OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le c (by constructive_linarith))
  obtain ⟨n, hn⟩ : ∃ n : Nat, (faces.length : K) / e ≤ n := ⟨_, WholeNumbersUnbounded.le_wholeAbove _⟩
  have big := OrderedFieldFacts.mul_le_mul_of_nonneg_right hn (OrderedFieldFacts.le_of_lt epos)
  rw [OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ne_of_gt epos)] at big
  have b := FractionCore.bernoulli e (by constructive_linarith) n
  have hp := OrderedFieldFacts.pow_pos (n := n) hr
  have cap := face_le_of_mem_shape faces x h0 (h n) f hf
  rw [hfe, OrderedFieldFacts.mul_pow] at cap
  have cap := OrderedFieldFacts.le_of_mul_le_mul_right cap hp
  exact absurd (show (1 : K) ≤ 0 by constructive_linarith) fun h10 =>
    OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le (show (0 : K) < 1 by constructive_linarith) h10)

end Faces

section Ball
variable {K : Type} [CommRing K]

/-- Face number i's plain value at a point: its normal's entries times the point's, added over the axes. -/
def faceValue {ι : Type} (axes : List ι) (normal x : ι → K) : K := sumL (axes.map fun j => normal j * x j)

/-- If the normals add to zero along every axis, the face values add to zero at every point. Shape: a balanced shape
    has its centre of mass at the centre. -/
theorem sum_faceValue_eq_zero {ι : Type} (axes : List ι) (normals : List (ι → K)) (x : ι → K)
    (h : ∀ j, sumL (normals.map fun N => N j) = 0) : sumL (normals.map fun N => faceValue axes N x) = 0 := by
  have swap : ∀ axes : List ι, sumL (normals.map fun N => faceValue axes N x) =
      sumL (axes.map fun j => sumL (normals.map fun N => N j) * x j) := by
    intro axes; induction axes with
    | nil =>
      show sumL (normals.map fun _ => (0 : K)) = 0
      clear h; induction normals with
      | nil => rfl
      | cons N l ih => show 0 + sumL (l.map _) = 0; rw [ih]; constructive_ring
    | cons j axes ih =>
      show _ = sumL (normals.map fun N => N j) * x j + sumL (axes.map _)
      rw [← ih]; clear ih h
      induction normals with
      | nil => show (0 : K) = 0 * _ + 0; constructive_ring
      | cons N l ih =>
        show N j * x j + faceValue axes N x + sumL (l.map _) = (N j + sumL (l.map _)) * x j + (faceValue axes N x + sumL (l.map _))
        rw [ih]; constructive_ring
  rw [swap]
  induction axes with
  | nil => rfl
  | cons j axes ih => show sumL (normals.map _) * x j + sumL (axes.map _) = 0; rw [h, ih]; constructive_ring

/-- **The round point of the dial.** With offset a, face values vᵢ that add to zero and squares that add to c·|x|² (a balanced,
    evenly spread set of normals), the second powers of a + vᵢ add to m·a² + c·|x|².
    So shape 2, Σ (a + vᵢ)² ≤ m·(a + 1)², is the ball c·|x|² ≤ m·(2a + 1): the two sides differ by the same amount.
    Shape: Pythagoras; the offset and the balanced part are perpendicular. -/
theorem shape_two (values : List K) (a s : K) (balanced : sumL values = 0) (spread : sumL (values.map fun v => v * v) = s) :
    (values.length : K) * ((a + 1) * (a + 1)) - sumL (values.map fun v => (a + v) * (a + v)) =
      (values.length : K) * (2 * a + 1) - s := by
  have expand : ∀ l : List K, sumL (l.map fun v => (a + v) * (a + v)) =
      (l.length : K) * (a * a) + 2 * a * sumL l + sumL (l.map fun v => v * v) := by
    intro l; induction l with
    | nil => show (0 : K) = ((0 : Nat) : K) * _ + 2 * a * 0 + 0; rw [Semiring.natCast_zero]; constructive_ring
    | cons v l ih =>
      show (a + v) * (a + v) + sumL (l.map _) = ((l.length + 1 : Nat) : K) * _ + 2 * a * (v + sumL l) + (v * v + sumL (l.map _))
      rw [ih, Semiring.natCast_succ]; constructive_ring
  rw [expand, balanced, spread]; constructive_ring

end Ball

/-! ## 2. Depth is derived -/

section Depth
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

/-- **A common winner stays the winner in every mix.** If corner w reaches furthest in direction x and in direction y, it
    reaches furthest in l·x + m·y for all l, m ≥ 0, so the reach adds: this is the weighted (Minkowski) sum of two shapes.
    Formal: u i and v i are corner i's reach in directions x and y (reach is linear in the direction). -/
theorem common_winner {ι : Type} (u v : ι → K) (w : ι) (hu : ∀ i, u i ≤ u w) (hv : ∀ i, v i ≤ v w) {l m : K}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (i : ι) : l * u i + m * v i ≤ l * u w + m * v w := by
  have h1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (hu i) hl
  have h2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (hv i) hm
  constructive_linarith

/-- **Flipping the odds flips the chance**: odds 1/t give the chance 1 − t/(1 + t), the mirror of the depth path. -/
theorem chance_complement {t : K} (ht : 0 < t) : (1 / t) / (1 + 1 / t) = 1 - t / (1 + t) := by
  have h0 : t ≠ 0 := OrderedFieldFacts.ne_of_gt ht
  have h1 : 1 + t ≠ 0 := OrderedFieldFacts.ne_of_gt (by constructive_linarith)
  have h2 : 1 + 1 / t ≠ 0 := OrderedFieldFacts.ne_of_gt (by have := OrderedFieldFacts.one_div_pos ht; constructive_linarith)
  constructive_field

/-- **Resizing the two corner shapes only rescales the odds**: with sizes α and β, odds t·(α/β) give weights in the ratio t
    again, so the mixed shape is the same up to size. -/
theorem odds_rescale {t α β : K} (ht : 0 < t) (hα : 0 < α) (hβ : 0 < β) :
    (t * (α / β) / (1 + t * (α / β))) * β / ((1 / (1 + t * (α / β))) * α) = t := by
  have hα' := OrderedFieldFacts.ne_of_gt hα
  have hβ' := OrderedFieldFacts.ne_of_gt hβ
  obtain ⟨q, hq⟩ : ∃ q, q = t * (α / β) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ OrderedFieldFacts.mul_pos ht (by
    rw [OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_pos hα (OrderedFieldFacts.inv_pos_of_pos hβ))
  have h1 : 1 + q ≠ 0 := OrderedFieldFacts.ne_of_gt (by constructive_linarith)
  have hqβ : q * β = t * α := by rw [hq]; constructive_field
  rw [← hq]
  have e : q / (1 + q) * β = 1 / (1 + q) * α * t := by
    calc q / (1 + q) * β = 1 / (1 + q) * (q * β) := by constructive_field
      _ = _ := by rw [hqβ]; constructive_ring
  have h2 : 1 / (1 + q) * α ≠ 0 := OrderedFieldFacts.ne_of_gt
    (OrderedFieldFacts.mul_pos (OrderedFieldFacts.one_div_pos (by constructive_linarith)) hα)
  rw [e]
  generalize 1 / (1 + q) * α = d at h2 ⊢
  constructive_field

end Depth

/-! ## 3. The dodecahedron's corner -/

section Dodecahedron

/-- **The angle between faces undoes the angle of a face.** Three equal faces meeting at a corner, with face corner α and
    angle θ between faces, satisfy cos θ·(1 + cos α) = cos α; that says cos α ∘₁ (−cos θ) = 0.
    Shape: on dial 1, stepping by cos α and then by −cos θ comes back to the start. -/
theorem dihedral_iff_undo {R : Type} [CommRing R] (c d : R) : d * (1 + c) = c ↔ circK 1 c (-d) = 0 := by
  have e : circK 1 c (-d) = c - d * (1 + c) := by unfold circK; constructive_ring
  rw [e]
  constructor
  · intro h; rw [h]; constructive_ring
  · intro h
    calc d * (1 + c) = c - (c - d * (1 + c)) := by constructive_ring
      _ = c := by rw [h]; constructive_ring

/-- **The four dodecahedra**, by the cosine of their pentagon's corner. With q = 1/4 (q·4 = 1), h = 1/2, w = 1/3 and s = √5:
    - 120-cell and Poincaré's space: face corner −1/3, faces at 120° (cosine −1/2);
    - Seifert–Weber's space: face corner 1/√5 = s/5, faces at 72° (cosine (√5 − 1)/4);
    - projective space: face corner −1/2, faces at 180° (cosine −1);
    - flat: face corner 108° (cosine (1 − √5)/4), cosine −1/√5 = −s/5 between faces. -/
theorem dihedral_corners {R : Type} [CommRing R] (h w q f s : R) (hh : h * 2 = 1) (hw : w * 3 = 1) (hq : q * 4 = 1)
    (hf : f * 5 = 1) (hs : s * s = 5) :
    circK 1 (-w) (- -h) = 0 ∧ circK 1 (s * f) (-((s - 1) * q)) = 0 ∧ circK 1 (-h) (- -1) = 0 ∧
      circK 1 ((1 - s) * q) (- -(s * f)) = 0 := by
  have hw' : w = 2 * h * w := by rw [show 2 * h = h * 2 by constructive_ring, hh]; constructive_ring
  have h3 : h = h * w * 3 := by rw [Semiring.mul_assoc, hw]; constructive_ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold circK
    calc -w + - -h + 1 * -w * - -h = -(2 * h * w) + h * w * 3 - h * w := by rw [← hw', ← h3]; constructive_ring
      _ = 0 := by constructive_ring
  · unfold circK
    calc s * f + -((s - 1) * q) + 1 * (s * f) * -((s - 1) * q)
        = s * f - (s - 1) * q - (s * s) * f * q + s * f * q := by constructive_ring
      _ = s * f * (1 - q * 4) - (s - 1) * q * (1 - f * 5) := by rw [hs]; constructive_ring
      _ = 0 := by rw [hq, hf]; constructive_ring
  · unfold circK
    calc -h + - -1 + 1 * -h * - -1 = 1 - h * 2 := by constructive_ring
      _ = 0 := by rw [hh]; constructive_ring
  · unfold circK
    calc (1 - s) * q + - -(s * f) + 1 * ((1 - s) * q) * - -(s * f)
        = (1 - s) * q + s * f + s * f * q - (s * s) * f * q := by constructive_ring
      _ = (1 - s) * q * (1 - f * 5) + s * f * (1 - q * 4) := by rw [hs]; constructive_ring
      _ = 0 := by rw [hq, hf]; constructive_ring

/-- **Counting the 120-cell twice**: 120 cells with 30 edges and 12 faces each, 3 cells to an edge and 2 to a face; and the
    alternating count of its surface is 0. -/
theorem incidences_120cell : 120 * 30 = 1200 * 3 ∧ 120 * 12 = 720 * 2 ∧ (600 : Int) - 1200 + 720 - 120 = 0 := by decide

/-- **χ = 0 for the three closed gluings of a dodecahedron**: corner classes − edge classes + 6 face pairs − 1 cell. -/
theorem gluing_chi : (5 : Int) - 10 + 6 - 1 = 0 ∧ (1 : Int) - 6 + 6 - 1 = 0 ∧ (10 : Int) - 15 + 6 - 1 = 0 := by decide

end Dodecahedron

/-! ## 4. Holes and twists -/

section Holes
variable {R : Type} [CommRing R]

/-- χ of a polygon with its edges glued in pairs: corner classes − edge pairs + 1 face. -/
def gluedChi (V E : R) : R := V - E + 1

/-- **Gluing two surfaces together adds their holes and twists**: writing one gluing word after another shares one corner class,
    so χ = χ₁ + χ₂ − 2, and the count 2 − χ adds. -/
theorem genus_connected_sum (V₁ V₂ E₁ E₂ : R) :
    2 - gluedChi (V₁ + V₂ - 1) (E₁ + E₂) = (2 - gluedChi V₁ E₁) + (2 - gluedChi V₂ E₂) := by
  unfold gluedChi; constructive_ring

/-- χ of a shape made of cells: each cell counts (−1)^(its dimension). -/
def cellChi (dims : List Nat) : R := sumL (dims.map fun d => (-1) ^ d)

/-- **χ multiplies on products.** A cell of the product is a pair of cells and its dimension is the sum of theirs.
    Shape: a grid of cells; signs multiply because dimensions add. -/
theorem chi_product (X Y : List Nat) :
    cellChi (R := R) (X.flatMap fun d => Y.map fun e => d + e) = cellChi X * cellChi Y := by
  unfold cellChi
  induction X with
  | nil => show (0 : R) = 0 * _; constructive_ring
  | cons d X ih =>
    have row : ∀ Y : List Nat, sumL ((Y.map fun e => d + e).map fun d => (-1 : R) ^ d) =
        (-1) ^ d * sumL (Y.map fun d => (-1 : R) ^ d) := by
      intro Y; induction Y with
      | nil => show (0 : R) = _ * 0; constructive_ring
      | cons e Y ih2 =>
        show (-1 : R) ^ (d + e) + sumL (List.map _ (Y.map _)) = _ * ((-1) ^ e + sumL (Y.map _))
        rw [ih2, Semiring.pow_add]; constructive_ring
    rw [List.flatMap_cons, List.map_append, sumL_append, ih, row]
    show _ = ((-1) ^ d + sumL (X.map _)) * _; constructive_ring

/-- **So 1 − χ composes with the operation at k = −1**: χ is the slope 1 − (1 − χ), and slopes multiply. -/
theorem one_sub_chi_product (a b : R) : circK (-1) (1 - a) (1 - b) = 1 - a * b := by unfold circK; constructive_ring

/-- **The sign of the curvature is the sign of χ** (Gauss–Bonnet read for signs): if curvature × area = c·χ with the area and c
    positive (c = 2π), the curvature is positive, zero or negative exactly when χ is.
    Shape: two scales with the same zero, stretched by positive amounts. -/
theorem curvature_sign {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    [DecidableLE K] {κ A c χ : K} (hA : 0 < A) (hc : 0 < c) (h : κ * A = c * χ) :
    (0 < κ ↔ 0 < χ) ∧ (κ = 0 ↔ χ = 0) ∧ (κ < 0 ↔ χ < 0) := by
  -- a positive stretch keeps "above 0"
  have pos : ∀ {a b x y : K}, 0 < a → 0 < b → x * a = b * y → 0 < x → 0 < y := by
    intro a b x y ha hb e hx
    refine OrderedFieldFacts.lt_of_not_le fun hy => ?_
    have h1 := OrderedFieldFacts.mul_pos hx ha
    have h2 := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hb) (show 0 ≤ -y by constructive_linarith)
    rw [e] at h1; rw [show b * -y = -(b * y) by constructive_ring] at h2
    exact OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le h1 (by constructive_linarith))
  have h' : χ * c = A * κ := by
    calc χ * c = c * χ := by constructive_ring
      _ = κ * A := h.symm
      _ = A * κ := by constructive_ring
  have hn : -κ * A = c * -χ := by calc -κ * A = -(κ * A) := by constructive_ring
                                     _ = _ := by rw [h]; constructive_ring
  have hn' : -χ * c = A * -κ := by calc -χ * c = -(χ * c) := by constructive_ring
                                      _ = _ := by rw [h']; constructive_ring
  have p1 := pos hA hc h
  have p2 := pos hc hA h'
  have n1 := pos hA hc hn
  have n2 := pos hc hA hn'
  have flip : ∀ {x : K}, x < 0 ↔ 0 < -x := by intro x; constructor <;> intro _ <;> constructive_linarith
  have neg : κ < 0 ↔ χ < 0 := by rw [flip, flip]; exact ⟨n1, n2⟩
  refine ⟨⟨p1, p2⟩, ⟨fun e => ?_, fun e => ?_⟩, neg⟩
  · rw [e, Semiring.zero_mul] at h
    exact (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h.symm).elim
      (fun z => absurd z (OrderedFieldFacts.ne_of_gt hc)) fun z => z
  · rw [e, Semiring.mul_zero] at h
    exact (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h).elim (fun z => z)
      fun z => absurd z (OrderedFieldFacts.ne_of_gt hA)

end Holes
end ShapeDials
