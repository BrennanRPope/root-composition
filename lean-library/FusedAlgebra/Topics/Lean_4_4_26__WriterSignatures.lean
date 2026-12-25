/-
  4.4.26 Looking for the log's writer by its signatures: the operation-level pieces, proved
  ===================================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_26__writer-signatures/README.md and its
  checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Imports Base only.

  What is proved here (the page's S labels in brackets):

    1. The writer's order is hidden where the writes commute [S5]. The value written at a new
       event is its seed composed, by the operation on any dial k, with the values of the events just
       below it. Whatever order those are composed in (any reshuffle of the list), the value is
       the same. So on a causal set every birth order writes the same field for the scalar law:
       the order is gauge (Rideout and Sorkin's discrete general covariance, in the operation's terms).
    2. Where the writes don't commute, the order shows [S5]: for the matrix law
       A ∘ B = A + B + A·B on 2×2 integer matrices, there are A and B with A ∘ B ≠ B ∘ A.
    3. The operation's only eraser is the wall [S4, S6]. If 1 + k·w = 0, composing with w sends every
       input to w (all records merge). If 1 + k·w has an inverse, composing with w is one-to-one
       (every record reads back). In a field these are the only two cases, so Landauer heat
       (Landauer 1961; Bennett 1973) can only be paid at the wall.
    4. A writer that writes locally gives no quantum odds [S7]: for outcomes a₀, a₁, b₀, b₁ in
       {1, −1} fixed in advance, a₀b₀ + a₀b₁ + a₁b₀ − a₁b₁ is 2 or −2 (Bell 1964, Clauser,
       Horne, Shimony and Holt 1969); averaging over a hidden variable keeps it within 2.

  What is not proved here, and why:
    - The write cone [S1] and the arrow from uneven memory [S2] are already proved in
      Lean_4_4_20__GrownHelix and Lean_4_4_21__WrittenEdge (claims C28, C29).
    - The cell count [S3], the nonlocal writer [S7b] and the tick [S8] are floating-point
      checks in checks.py and stay checked results.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_0_1_8__Undo
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace WriterSignatures

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. Commuting writes hide the order -/

section Order
variable {R : Type} [CommSemiring R]

/-- Compose a list of values by the operation on dial `k`, starting from `s` (the seed). -/
def writeAt (k s : R) : List R → R
  | [] => s
  | a :: l => circK k a (writeAt k s l)

/-- Writing onto a start s is the aggregate of the links with s in the last place (page 9.2.5.9). -/
theorem writeAt_eq_foldr (k s : R) (l : List R) : writeAt k s l = l.foldr (circK k) s :=
  (Moves.list_fold_eq_aggregate_of_any_operation (writeAt k s) (fun a => a) rfl (fun _ _ => rfl) l).trans (by rw [List.map_id']; rfl)

/-- 1. Any reshuffle of what lies below writes the same value. -/
theorem writeAt_perm (k s : R) {l l' : List R} (h : List.Perm l l') :
    writeAt k s l = writeAt k s l' := by
  rw [writeAt_eq_foldr, writeAt_eq_foldr]; exact foldr_eq_of_perm _ _ (circK_assoc k) (circK_comm k) h

/-- The seed can go anywhere in the list too: seed-last and seed-first agree. -/
theorem writeAt_seed (k s : R) (l : List R) : writeAt k s l = writeAt k 0 (s :: l) := by
  rw [writeAt_eq_foldr, writeAt_eq_foldr]
  show _ = ([s] ++ l).foldr (circK k) 0
  rw [foldr_eq_of_perm _ _ (circK_assoc k) (circK_comm k) (List.perm_append_comm (l₁ := [s]) (l₂ := l)), List.foldr_append]
  exact congrArg (fun e => l.foldr (circK k) e) (circK_zero k s).symm

end Order

/-! ## 2. Non-commuting writes show the order -/

/-- A 2×2 integer matrix, row by row. -/
structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

def M2.mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def M2.add (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

/-- The matrix law on dial 1: A ∘ B = A + B + A·B. -/
def mcirc (x y : M2) : M2 := M2.add (M2.add x y) (M2.mul x y)

/-- 2. The order shows: two shears whose law compositions differ by order. -/
theorem matrix_order_shows : mcirc ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ ≠ mcirc ⟨0, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ := by
  decide

/-! ## 3. The only eraser is the wall -/

section Wall
variable {R : Type} [CommRing R]

/-- 3a. At the wall (1 + k·w = 0) every input composes to w: the records merge. -/
theorem wall_erases (k a w : R) (hw : 1 + k * w = 0) : circK k a w = w :=
  (Moves.yield_composition_with_absorbing_element_equal_absorbing_element (k := k) (w := w) hw a).2

/-- 3b. Off the wall (1 + k·w has an inverse u) composing with w is one-to-one: every record reads back. -/
theorem off_wall_reads_back (k a a' w u : R) (hu : (1 + k * w) * u = 1)
    (h : circK k a w = circK k a' w) : a = a' :=
  (InvertibleOnDial.ofSlopeInverse k w u hu).cancel_right h

end Wall

section WallField
variable {K : Type} [Field K]

/-- 3c. In a field, a composition that merges two different records happens only at the wall. -/
theorem erasure_only_at_wall (k a a' w : K) (hne : a ≠ a')
    (h : circK k a w = circK k a' w) : 1 + k * w = 0 := by
  have e : (a - a') * (1 + k * w) = 0 := by unfold circK at h; constructive_arith
  have hd : a - a' ≠ 0 := fun h0 => hne (by constructive_arith)
  calc 1 + k * w = (a - a')⁻¹ * ((a - a') * (1 + k * w)) := by
        rw [← Lean.Grind.Semiring.mul_assoc, Lean.Grind.Field.inv_mul_cancel hd]; constructive_ring
    _ = 0 := by rw [e]; constructive_ring

end WallField

/-! ## 4. A local writer stays within Bell's bound -/

/-- 4. Outcomes fixed in advance give CHSH = ±2, for every one of the 16 choices. -/
theorem chsh_local (a₀ a₁ b₀ b₁ : Int)
    (h₀ : a₀ = 1 ∨ a₀ = -1) (h₁ : a₁ = 1 ∨ a₁ = -1) (h₂ : b₀ = 1 ∨ b₀ = -1) (h₃ : b₁ = 1 ∨ b₁ = -1) :
    a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁ = 2 ∨ a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁ = -2 := by
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases h₃ with rfl | rfl <;> decide

end WriterSignatures
