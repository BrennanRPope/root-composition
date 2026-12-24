/-
  FusedAlgebra.Foundations.Lean_9_2_5_9_1__Vectors: how layer aggregates relate to a vector (tree 9.2.5.9.1)
  ==========================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/README.md, "How layer aggregates relate to a vector".
  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice).

  The lengths of a walk are a vector: joining walks adds them, on every dial (`length_compose`). The layer aggregates as a whole
  joins like a vector only on dial 0. On any other dial order counts, and joining is a group that is not commutative, with
  the vectors of lengths as what is left when everything else is forgotten.

  Known mathematics: the tensor algebra's unipotent group, its dilations, the Heisenberg group as its first two layers in two
  directions, and a group acting on a space of places.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9_1_2__Recomposition

namespace Moves.Layers

open CircleOp CircleOp.E Lean.Grind LayerAggregates

set_option linter.unusedSectionVars false

variable {R ι : Type} [CommRing R]

/-! ## 1. When joining is adding -/

/-- **On dial 0 joining layer aggregates is adding vectors**, entry by entry. But there a chain of steps makes nothing beyond its
    lengths (`yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum`): no history is kept. -/
theorem entry_compose_dial_zero (a b : LayerAggregates R ι) (w : List ι) : (compose 0 a b).entry w = a.entry w + b.entry w := by
  show a.entry w + b.entry w + 0 * _ = _; constructive_ring

/-- **Order stops counting only on dial 0.** Plain words: with two directions or more, right then up and up then right leave
    the same layer aggregates exactly when the dial is 0. Formal: compose k is commutative on layer aggregates if and only if k = 0. -/
theorem compose_comm_iff_dial_eq_zero [DecidableEq ι] {i j : ι} (hij : i ≠ j) (k : R) :
    (∀ a b : LayerAggregates R ι, compose k a b = compose k b a) ↔ k = 0 := by
  constructor
  · intro h
    have e := (steps_commute_iff k (along i 1) (along j 1)).mp (h _ _) i j
    unfold along at e
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hij, ite_eq_right (Ne.symm hij)] at e
    calc k = k * (1 * 1) := by constructive_ring
      _ = k * (0 * 0) := e
      _ = 0 := by constructive_ring
  · rintro rfl a b
    apply LayerAggregates.ext; funext w
    rw [entry_compose_dial_zero, entry_compose_dial_zero]; constructive_ring

/-! ## 2. What takes the place of scaling -/

/-- **stretch**: the layer aggregates of the walk drawn c times as large.
    Plain words: lengths grow c times, areas c·c times, volumes c·c·c times. Formal: the entry at a word of n letters times cⁿ.
    Standard terms: the dilation of a Carnot group, or of the tensor algebra; on lengths, scalar multiplication. -/
def LayerAggregates.stretch (c : R) (a : LayerAggregates R ι) : LayerAggregates R ι where
  entry w := c ^ w.length * a.entry w
  empty := by rw [a.empty]; constructive_ring

theorem cutSum_stretch (c : R) : ∀ (a b : List ι → R) (w : List ι),
    cutSum (fun u => c ^ u.length * a u) (fun u => c ^ u.length * b u) w = c ^ w.length * cutSum a b w
  | a, b, [] => by simp only [cutSum, List.length_nil, Semiring.pow_zero]; constructive_ring
  | a, b, i :: w => by
    have e : cutSum (fun u => c ^ (i :: u).length * a (i :: u)) (fun u => c ^ u.length * b u) w
        = c * cutSum (fun u => c ^ u.length * a (i :: u)) (fun u => c ^ u.length * b u) w := by
      have l := cutSum_add_mul_left c (fun u => c ^ u.length * b u) (fun u => c ^ u.length * a (i :: u)) (fun _ => 0) w
      rw [cutSum_of_zero_after _ (fun _ => 0) w fun _ _ => rfl] at l
      rw [show (fun u : List ι => c ^ (i :: u).length * a (i :: u)) = fun u => c * (c ^ u.length * a (i :: u)) + 0 from
        funext fun u => by rw [List.length_cons, Semiring.pow_succ]; constructive_ring, l]; constructive_ring
    simp only [cutSum]
    rw [e, cutSum_stretch c (fun u => a (i :: u)) b w, List.length_cons, List.length_nil, Semiring.pow_succ, Semiring.pow_zero]; constructive_ring

/-- **Stretching goes through joining**, on every dial: c·(u + v) = c·u + c·v, read on layer aggregates. The other half of the vector
    rules, (c + d)·u = c·u + d·u, fails: a step twice as long is not the step taken twice (`face_of_jump_depends_on_cut`). -/
theorem stretch_compose (c k : R) (a b : LayerAggregates R ι) : (compose k a b).stretch c = compose k (a.stretch c) (b.stretch c) := by
  apply LayerAggregates.ext; funext w
  show c ^ w.length * (a.entry w + b.entry w + k * cutSum a.entry b.entry w) = _ + _ + k * cutSum (fun u => c ^ u.length * a.entry u) (fun u => c ^ u.length * b.entry u) w
  rw [cutSum_stretch]
  show _ = c ^ w.length * a.entry w + c ^ w.length * b.entry w + _
  constructive_ring

/-- **timesDial**: every entry times k. -/
def timesDial (k : R) (a : LayerAggregates R ι) : LayerAggregates R ι := ⟨fun w => k * a.entry w, by rw [a.empty]; constructive_ring⟩

/-- **Any dial read in units of 1/k is dial 1**: k·(a ∘ₖ b) = (k·a) ∘₁ (k·b). So, where k has an undo, there are only two kinds of
    joining: dial 0's, which adds, and dial 1's. -/
theorem timesDial_compose (k : R) (a b : LayerAggregates R ι) : timesDial k (compose k a b) = compose 1 (timesDial k a) (timesDial k b) := by
  apply LayerAggregates.ext; funext w
  have l := cutSum_add_mul_left k (fun u => k * b.entry u) a.entry (fun _ => 0) w
  have r := cutSum_add_mul_right k (fun _ => 0) b.entry a.entry w
  rw [cutSum_of_zero_after _ (fun _ => 0) w fun _ _ => rfl] at l
  rw [cutSum_zero_right] at r
  rw [show (fun u => k * a.entry u + 0) = fun u => k * a.entry u from funext fun u => by constructive_ring] at l
  rw [show (fun u => 0 + k * b.entry u) = fun u => k * b.entry u from funext fun u => by constructive_ring] at r
  show k * (a.entry w + b.entry w + k * cutSum a.entry b.entry w) = k * a.entry w + k * b.entry w + 1 * cutSum (fun u => k * a.entry u) (fun u => k * b.entry u) w
  rw [l, r]; constructive_ring

/-! ## 3. Two directions, two layers: the Heisenberg group -/

/-- **upperTriangular**: two lengths and the face between them, set in a 3 by 3 matrix with 1 on the diagonal and 0 below:
    k·(length i) and length j just above the diagonal, face i j in the corner. -/
def upperTriangular (k : R) (a : LayerAggregates R ι) (i j : ι) : Fin 3 → Fin 3 → R
  | 0, 0 => 1 | 0, 1 => k * a.length i | 0, 2 => a.face i j
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => a.length j
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

/-- **Two lengths and one face join by the rule of the Heisenberg group**: the matrix of a composition is the product of the
    matrices, on every dial. On dial 0 the entry k·(length i) is 0 and the rule only adds. Standard terms: the Heisenberg group,
    upper triangular 3 by 3 matrices. -/
theorem upperTriangular_compose (k : R) (a b : LayerAggregates R ι) (i j : ι) (r c : Fin 3) :
    upperTriangular k (compose k a b) i j r c = upperTriangular k a i j r 0 * upperTriangular k b i j 0 c
      + upperTriangular k a i j r 1 * upperTriangular k b i j 1 c + upperTriangular k a i j r 2 * upperTriangular k b i j 2 c := by
  match r, c with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [upperTriangular, length_compose, face_compose]; constructive_ring

/-! ## 4. Places and layer aggregates -/

/-- **Between two places there are many sets of layer aggregates, one closed loop apart.**
    Plain words: point plus arrow gives a point, and between two points there is exactly one arrow. With lengths alone that is
    so. Layer aggregates remember more than where the walk ended, so many of them join the same two places: any two differ by a walk
    that goes nowhere.
    Formal: from a start p, the layer aggregates a and b stop at one place exactly when b = a ∘ₖ z with every length of z equal to 0.
    Standard terms: the vectors act simply transitively on an affine space; the layer aggregates act on it too, and the closed loops are
    what fixes every place. -/
theorem stop_eq_iff_differ_by_closed_loop (k : R) (p : ι → R) (a b : LayerAggregates R ι) :
    (PlacedAggregates.mk p a).stop = (PlacedAggregates.mk p b).stop ↔ ∃ z : LayerAggregates R ι, (∀ i, z.length i = 0) ∧ b = compose k a z := by
  have words : ∀ z : List ι → R, z [] = 0 → ((∀ i, z [i] = 0) ↔ ∀ w : List ι, w.length ≤ 1 → z w = 0) := fun z z0 =>
    ⟨fun h w hw => match w, hw with | [], _ => z0 | [i], _ => h i, fun h i => h [i] (Nat.le_refl 1)⟩
  constructor
  · intro h
    obtain ⟨z, hz, e⟩ := (agree_up_to_layer_iff k a b 1).mp fun w hw => match w, hw with
      | [], _ => by rw [a.empty, b.empty]
      | [i], _ => by
        have := congrFun h i
        show a.length i = b.length i
        calc a.length i = (p i + a.length i) - p i := by constructive_ring
          _ = (p i + b.length i) - p i := congrArg (· - p i) this
          _ = _ := by constructive_ring
    exact ⟨z, fun i => hz [i] (Nat.le_refl 1), e⟩
  · rintro ⟨z, hz, rfl⟩
    funext i
    show p i + a.length i = p i + (compose k a z).length i
    rw [length_compose, hz i]; constructive_ring

end Moves.Layers
