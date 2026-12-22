/-
  FusedAlgebra.Topics.Toric.Lean_2_1_1__PointCounts: how many points P¹ × P¹ and P² have (tree 2.1.1)
  =====================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page: topics/2__shapes/2_1_1__tesseract/.
  Companion to `Lean_2_1_1__ToricCharts.lean` (P¹ × P¹) and `Lean_2_1_1__ProjectivePlane.lean` (P²), which glue the
  charts and count the pieces of the fan as polynomials (`fan_count`). Here the points themselves are listed and counted.

  **The one step.** A line closes up into a circle by adding one point at infinity, so its count goes from q to 1 + q:
  the slope of q on dial 1. Two closed lines multiply their slopes, which is the operation's lift, so
  P¹ × P¹ has 1 + (q ∘₁ q) = (q + 1)² points (`card_P1_prod_P1`). The plane P² is the flat plane q² with a closed line
  1 + q round its edge, q² + q + 1 (`card_plane`).

  **Counting without choice.** A set is finite when there is a list that holds each point once (`IsEnumeration`). Two such
  lists always have the same length (`IsEnumeration.length_eq`), so the count belongs to the set, not to the list. Nothing
  about multiplication in K is used, so the counts hold for any set of q coordinates, a field or not.

  Known: both counts are textbook projective geometry. Ours: reading "add the point at infinity" as the slope 1 + q. First
  proved here with Mathlib (`MultAdd.Toric.card_P1_prod_P1`, `MultAdd.Toric.P2.card_plane` in lean-library-mathlib).
-/
import FusedAlgebra.Topics.Toric.Lean_2_1_1__ToricCharts
import FusedAlgebra.Topics.Toric.Lean_2_1_1__ProjectivePlane
import FusedAlgebra.Topics.Lean_7_1_5_1__UnionsOnDials
import FusedAlgebra.Foundations.Lean_9_2_5_3_10__GolfPigeonhole

namespace CircleOp.Toric

open CircleOp

variable {α β : Type}

/-- **A list that holds every point once.**
    Plain words: a roll call with nobody missing and nobody called twice.
    Formal: l has no repeats and every a : α is in l; a type with one is finite.
    Standard terms: an enumeration (mathematics; Mathlib `Fintype`, `Finset.univ`); a table with a unique key and full
    coverage (SQL). -/
def IsEnumeration (l : List α) : Prop := l.Nodup ∧ ∀ a, a ∈ l

/-- Two roll calls of the same set have the same length, so the count is the set's own. -/
theorem IsEnumeration.length_eq [DecidableEq α] {l m : List α} (hl : IsEnumeration l) (hm : IsEnumeration m) :
    l.length = m.length :=
  (Moves.ProofGolf.Pigeonhole.perm_of_nodup_of_mem_iff hl.1 hm.1 fun a => ⟨fun _ => hm.2 a, fun _ => hl.2 a⟩).length_eq

/-- Renaming points one to one keeps a list free of repeats. -/
theorem nodup_map {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  SetsFromOperation.nodup_map_of_inj hf h

/-- **Add the point at infinity**: a line of points becomes a closed line. Shape: join the two ends in one new point. -/
def withInfinity (l : List α) : List (Option α) := none :: l.map some

theorem isEnumeration_withInfinity {l : List α} (h : IsEnumeration l) : IsEnumeration (withInfinity l) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hn => ?_, nodup_map (fun _ _ e => Option.some.inj e) h.1⟩, fun a => ?_⟩
  · obtain ⟨_, _, e⟩ := List.mem_map.mp hn; cases e
  · match a with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (h.2 a))

/-- **The closed line has slope-many points**: 1 + q, the slope of q on dial 1. -/
theorem length_withInfinity (l : List α) : (withInfinity l).length = 1 + 1 * l.length := by
  rw [withInfinity, List.length_cons, List.length_map, Nat.one_mul, Nat.add_comm]

theorem isEnumeration_pairs {l : List α} {m : List β} (hl : IsEnumeration l) (hm : IsEnumeration m) :
    IsEnumeration (SetsFromOperation.pairs l m) := by
  refine ⟨?_, fun p => List.mem_flatMap.mpr ⟨p.1, hl.2 _, List.mem_map.mpr ⟨p.2, hm.2 _, rfl⟩⟩⟩
  have h := hl.1
  clear hl
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    show (m.map (fun v => (a, v)) ++ SetsFromOperation.pairs l m).Nodup
    refine List.nodup_append.mpr ⟨nodup_map (fun _ _ e => congrArg Prod.snd e) hm.1, ih hl, fun x hx y hy e => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, hu, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    have e' : a = u := congrArg Prod.fst e
    exact ha (e' ▸ hu)

theorem length_pairs (l : List α) (m : List β) : (SetsFromOperation.pairs l m).length = l.length * m.length := by
  have h := SetsFromOperation.card_columns l m (fun _ => true)
  rw [List.countP_true] at h
  exact (congrFun List.countP_true _).symm.trans h

variable {K : Type}

/-- **P¹ × P¹ has (q + 1)² points**: list a line's q coordinates once, and the pairs of points on two closed lines are
    listed once, 1 + (q ∘₁ q) of them.
    Plain words: a torus-shaped grid of two closed lines has one row and one column more than the flat q × q grid.
    Formal: from an enumeration of K of length q, one of P¹(K) × P¹(K) of length 1 + (q ∘₁ q) = (q + 1)².
    Shape: the lift. Each closed line is a slope 1 + q, and side by side the slopes multiply. -/
theorem card_P1_prod_P1 {l : List K} (h : IsEnumeration l) :
    IsEnumeration (α := P1 K × P1 K) (SetsFromOperation.pairs (withInfinity l) (withInfinity l)) ∧
      (SetsFromOperation.pairs (withInfinity l) (withInfinity l)).length = 1 + 1 * circK 1 l.length l.length ∧
      1 + 1 * circK 1 l.length l.length = (l.length + 1) ^ 2 := by
  refine ⟨isEnumeration_pairs (isEnumeration_withInfinity h) (isEnumeration_withInfinity h), ?_, ?_⟩
  · rw [length_pairs, length_withInfinity]; exact (circK_lift 1 l.length l.length).symm
  · rw [circK_lift]; constructive_ring

namespace P2

/-- The points of P²: the flat plane, then the closed line at infinity. -/
def planePoints (l : List K) : List (Point K) :=
  (SetsFromOperation.pairs l l).map .inl ++ (withInfinity l).map .inr

/-- **P² has q² + q + 1 points**: the flat plane of q² points and a closed line of 1 + q points round its edge.
    Plain words: to close a flat plane up, add one point for every direction you can walk off in; there are q + 1.
    Formal: from an enumeration of K of length q, one of P²(K) of length q² + q + 1.
    Shape: q² is the cross term of the grid, and the edge is the slope 1 + q. -/
theorem card_plane {l : List K} (h : IsEnumeration l) :
    IsEnumeration (planePoints l) ∧ (planePoints l).length = l.length ^ 2 + l.length + 1 := by
  have h1 := isEnumeration_pairs h h
  have h2 := isEnumeration_withInfinity h
  refine ⟨⟨List.nodup_append.mpr ⟨nodup_map (fun _ _ e => Sum.inl.inj e) h1.1,
    nodup_map (fun _ _ e => Sum.inr.inj e) h2.1, fun x hx y hy e => ?_⟩, fun p => ?_⟩, ?_⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases e
  · match p with
    | .inl p => exact List.mem_append_left _ (List.mem_map_of_mem (h1.2 p))
    | .inr p => exact List.mem_append_right _ (List.mem_map_of_mem (h2.2 p))
  · rw [planePoints, List.length_append, List.length_map, List.length_map, length_pairs, length_withInfinity]
    constructive_ring

/-- The clock of three hours: 16 points on P¹ × P¹ and 13 on P². -/
example : (planePoints [(0 : Fin 3), 1, 2]).length = 13 ∧
    (SetsFromOperation.pairs (withInfinity [(0 : Fin 3), 1, 2]) (withInfinity [(0 : Fin 3), 1, 2])).length = 16 := by
  decide

end P2
end CircleOp.Toric
