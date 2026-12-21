/-
  FusedAlgebra.Foundations.Lean_9_2_5_1__ViewAsMirror: one mirror move, any number of parts, the mirror as its
  parameter (tree 9.2.5.1)

  The flip (`view_as_mirror_about_half`, page 9.2.5.3.8) and `swizzle` (page 9.2.5.1) were merged into one move with
  the mirror as its parameter (Dec 12, 2026), for pairs, triples or any number of parts, since one move with an open
  parameter is more useful than a move per case.

  **The move.** A point with n parts is a map `Fin n → K`, over any field K. A flat mirror is given by a normal `nrm` (not zero) and a
  level c: it is every point x with nrm·x = c (a line when n = 2, a plane when n = 3). `view_as_reflected nrm c p`
  mirrors p across it. One job: a reflection. It is its own undo and leaves the mirror where it is.

  **Both old moves are settings of it, exactly.**
  * swizzle is the mirror across the diagonal line y = x (normal (1, −1), level 0): (a, b) goes to (b, a).
  * the flip is the mirror across the line x = 1/2 (normal (1, 0), level 1/2): a number a, seen as (a, 0), goes to
    (1 − a, 0), which is a ◯[−2] 1, the operation on dial −2 with 1.
  * in three parts, the mirror across the plane z = 0 sends (a, b, d) to (a, b, −d).

  `swizzle` and `view_as_mirror_about_half` stay as named settings, proved equal to this move, so every proof that uses
  them still builds.

  Known math: the reflection p − 2(nrm·p − c)/(nrm·nrm) · nrm across a hyperplane is textbook linear algebra
  (Householder reflections are the case c = 0). Ours: naming it as the one view-as move behind both old moves.

  Core Lean only, no `sorry`, and no axiom of choice: the move is stated over any field, and the swizzle and flip settings over any
  ordered field (where 2 is not zero).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates
import FusedAlgebra.Foundations.Lean_9_2_5_3_8__GolfCantor
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Borrowed

open Lean.Grind

/-- A part number below 2 is 0 or 1. -/
private theorem fin2_cases : ∀ i : Nat, i < 2 → i = 0 ∨ i = 1
  | 0, _ => .inl rfl
  | 1, _ => .inr rfl
  | k + 2, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 2 k))

/-- A part number below 3 is 0, 1 or 2. -/
private theorem fin3_cases : ∀ i : Nat, i < 3 → i = 0 ∨ i = 1 ∨ i = 2
  | 0, _ => .inl rfl
  | 1, _ => .inr (.inl rfl)
  | 2, _ => .inr (.inr rfl)
  | k + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 k))

section Field
variable {K : Type} [Field K]

/-- The dot product of two points with n parts. -/
def dotParts : {n : Nat} → (Fin n → K) → (Fin n → K) → K
  | 0, _, _ => 0
  | _ + 1, u, v => u 0 * v 0 + dotParts (fun i => u i.succ) (fun i => v i.succ)

/-- Sliding p along u by t changes u·p by t·(u·u). -/
theorem dotParts_slide : ∀ {n : Nat} (u p : Fin n → K) (t : K),
    dotParts u (fun i => p i - t * u i) = dotParts u p - t * dotParts u u
  | 0, _, _, _ => by simp only [dotParts]; constructive_ring
  | _ + 1, u, p, t => by
    simp only [dotParts]
    rw [dotParts_slide (fun i => u i.succ) (fun i => p i.succ) t]; constructive_ring

/-- **view as reflected** (candidate): mirror the point p across the flat mirror nrm·x = c, for points with any
    number of parts (a line for pairs, a plane for triples). It is its own undo and keeps the mirror in place.

    Familiar names are this move with fixed settings:
    * **flip** (`view_as_mirror_about_half`, a ↦ 1 − a) is `view_as_reflected (pairParts 1 0) (1/2)`, the mirror across
      x = 1/2, with a seen as (a, 0) (`view_as_reflected_half_is_flip`);
    * **swizzle** ((a, b) ↦ (b, a)) is `view_as_reflected (pairParts 1 (-1)) 0`, the mirror across y = x
      (`view_as_reflected_diagonal_is_swizzle`).
    Plain words: Reflect a point across a flat mirror; doing it twice puts the point back.
    Formal: for a normal nrm : Fin n → K and a level c, the reflection of p across the mirror nrm·x = c; it is its own undo and fixes every point of the mirror.
Mathlib: `Module.reflection` (its own undo: `Module.reflection_reflection`).
    Standard terms: reflection across a hyperplane, Householder reflection (linear algebra; Mathlib `reflection`); `reflect` (graphics, GLSL and Three.js `Vector3.reflect`); parity, mirror symmetry (physics).
    Was: view as mirrored (naming pass, Dec 14, 2026). -/
def view_as_reflected {n : Nat} (nrm : Fin n → K) (c : K) (p : Fin n → K) : Fin n → K :=
  fun i => p i - 2 * (dotParts nrm p - c) / dotParts nrm nrm * nrm i

/-- Points on the mirror stay where they are. -/
theorem view_as_reflected_keeps_mirror {n : Nat} (nrm : Fin n → K) (c : K) (p : Fin n → K)
    (hp : dotParts nrm p = c) : view_as_reflected nrm c p = p := by
  funext i; unfold view_as_reflected
  rw [hp, show c - c = 0 by constructive_ring, Field.div_eq_mul_inv]; constructive_ring

/-- Dividing by a nonzero number and multiplying back gives the number again. -/
private theorem div_mul_cancel' {a b : K} (hb : b ≠ 0) : a / b * b = a := by
  rw [Field.div_eq_mul_inv]
  calc a * b⁻¹ * b = a * (b⁻¹ * b) := by constructive_ring
    _ = a := by rw [Field.inv_mul_cancel hb]; constructive_ring

/-- Mirroring twice gives back the point: the move is its own undo. -/
theorem view_as_reflected_twice {n : Nat} (nrm : Fin n → K) (c : K) (hn : dotParts nrm nrm ≠ 0)
    (p : Fin n → K) : view_as_reflected nrm c (view_as_reflected nrm c p) = p := by
  funext i
  unfold view_as_reflected
  generalize ht : 2 * (dotParts nrm p - c) / dotParts nrm nrm = t
  have ht' : t * dotParts nrm nrm = 2 * (dotParts nrm p - c) := by rw [← ht]; exact div_mul_cancel' hn
  rw [dotParts_slide nrm p t]
  have hs : 2 * (dotParts nrm p - t * dotParts nrm nrm - c) = -t * dotParts nrm nrm := by
    rw [show 2 * (dotParts nrm p - t * dotParts nrm nrm - c)
        = 2 * (dotParts nrm p - c) - 2 * (t * dotParts nrm nrm) by constructive_ring, ← ht']
    constructive_ring
  have hd : -t * dotParts nrm nrm / dotParts nrm nrm = -t := by
    rw [Field.div_eq_mul_inv]
    calc -t * dotParts nrm nrm * (dotParts nrm nrm)⁻¹ = -t * (dotParts nrm nrm * (dotParts nrm nrm)⁻¹) := by
          constructive_ring
      _ = -t := by rw [Field.mul_inv_cancel hn]; constructive_ring
  rw [hs, hd]; constructive_ring

/-- A point with two parts. -/
def pairParts (a b : K) : Fin 2 → K := fun i => if i.val = 0 then a else b

/-- A point with three parts. -/
def tripleParts (a b d : K) : Fin 3 → K := fun i => if i.val = 0 then a else if i.val = 1 then b else d

/-- In three parts the same move mirrors across a plane: across z = 0, (a, b, d) goes to (a, b, −d). -/
theorem view_as_reflected_floor (a b d : K) :
    view_as_reflected (tripleParts 0 0 1) 0 (tripleParts a b d) = tripleParts a b (-d) := by
  funext ⟨i, hi⟩
  have hs : 2 * ((0 * a + (0 * b + (1 * d + 0))) - 0) / (0 * 0 + (0 * 0 + (1 * 1 + 0))) = 2 * d := by
    rw [show (0 : K) * 0 + (0 * 0 + (1 * 1 + 0)) = 1 by constructive_ring, Field.div_eq_mul_inv]
    have h1 : (1 : K)⁻¹ = 1 := by
      calc (1 : K)⁻¹ = 1 * (1 : K)⁻¹ := by constructive_ring
        _ = 1 := Field.mul_inv_cancel (Field.zero_ne_one (α := K)).symm
    rw [h1]; constructive_ring
  rcases fin3_cases i hi with rfl | rfl | rfl
  · show a - 2 * ((0 * a + (0 * b + (1 * d + 0))) - 0) / (0 * 0 + (0 * 0 + (1 * 1 + 0))) * 0 = a
    constructive_ring
  · show b - 2 * ((0 * a + (0 * b + (1 * d + 0))) - 0) / (0 * 0 + (0 * 0 + (1 * 1 + 0))) * 0 = b
    constructive_ring
  · show d - 2 * ((0 * a + (0 * b + (1 * d + 0))) - 0) / (0 * 0 + (0 * 0 + (1 * 1 + 0))) * 1 = -d
    rw [hs]; constructive_ring

end Field

/-! ## The named settings

The swizzle and flip settings divide by 2, so they are stated over an ordered field, where 2 is
not zero. Each one checks the parts one by one: part 0, part 1, and so on. -/

section Settings
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] Ring.intCast

omit [DecidableLE K] in
/-- Two is not zero in an ordered field. -/
private theorem two_ne_zero' : (2 : K) ≠ 0 := fun h => by
  have : (0 : K) < 2 := by constructive_linarith
  rw [h] at this; exact OrderedFieldFacts.lt_irrefl _ this

omit [DecidableLE K] in
/-- 2·x/2 = x. -/
private theorem two_mul_div_two (x : K) : 2 * x / 2 = x := by
  rw [Field.div_eq_mul_inv]
  calc 2 * x * (2 : K)⁻¹ = x * (2 * (2 : K)⁻¹) := by constructive_ring
    _ = x := by rw [Field.mul_inv_cancel two_ne_zero']; constructive_ring

/-- swizzle is the mirror across the diagonal line y = x. -/
theorem view_as_reflected_diagonal_is_swizzle (z : K × K) :
    view_as_reflected (pairParts 1 (-1)) 0 (pairParts z.1 z.2) = pairParts (swizzle z).1 (swizzle z).2 := by
  funext ⟨i, hi⟩
  have hs : 2 * ((1 * z.1 + (-1 * z.2 + 0)) - 0) / (1 * 1 + (-1 * -1 + 0)) = z.1 - z.2 := by
    rw [show (1 : K) * 1 + (-1 * -1 + 0) = 2 by constructive_ring,
      show (1 * z.1 + (-1 * z.2 + 0)) - 0 = z.1 - z.2 by constructive_ring, two_mul_div_two]
  rcases fin2_cases i hi with rfl | rfl
  · show z.1 - 2 * ((1 * z.1 + (-1 * z.2 + 0)) - 0) / (1 * 1 + (-1 * -1 + 0)) * 1 = z.2
    rw [hs]; constructive_ring
  · show z.2 - 2 * ((1 * z.1 + (-1 * z.2 + 0)) - 0) / (1 * 1 + (-1 * -1 + 0)) * -1 = z.1
    rw [hs]; constructive_ring

/-- The flip is the mirror across the line x = 1/2: a whole number a, seen as (a, 0), goes to (a ◯[−2] 1, 0). -/
theorem view_as_reflected_half_is_flip (a : Int) :
    view_as_reflected (pairParts 1 0) (1 / 2) (pairParts ((a : Int) : K) 0) =
      pairParts (((CircleOp.circK (-2) a 1 : Int)) : K) 0 := by
  rw [Moves.ProofGolf.Cantor.view_as_mirror_about_half]
  funext ⟨i, hi⟩
  have hc : ((1 - a : Int) : K) = 1 - (a : K) := by
    rw [Int.sub_eq_add_neg, Int.add_comm, OrderedFieldFacts.intCast_add, Ring.intCast_neg, Ring.intCast_one]
    constructive_ring
  have hs : 2 * ((1 * (a : K) + (0 * 0 + 0)) - 1 / 2) / (1 * 1 + (0 * 0 + 0)) = 2 * (a : K) - 1 := by
    rw [show (1 : K) * 1 + (0 * 0 + 0) = 1 by constructive_ring, Field.div_eq_mul_inv _ (1 : K),
      Field.div_eq_mul_inv (1 : K) 2]
    have h1 : (1 : K)⁻¹ = 1 := by
      calc (1 : K)⁻¹ = 1 * (1 : K)⁻¹ := by constructive_ring
        _ = 1 := Field.mul_inv_cancel (Field.zero_ne_one (α := K)).symm
    have h2 : (2 : K) * (2 : K)⁻¹ = 1 := Field.mul_inv_cancel two_ne_zero'
    rw [h1]
    calc 2 * (1 * (a : K) + (0 * 0 + 0) - 1 * (2 : K)⁻¹) * 1 = 2 * (a : K) - 2 * (2 : K)⁻¹ := by constructive_ring
      _ = 2 * (a : K) - 1 := by rw [h2]
  rcases fin2_cases i hi with rfl | rfl
  · show (a : K) - 2 * ((1 * (a : K) + (0 * 0 + 0)) - 1 / 2) / (1 * 1 + (0 * 0 + 0)) * 1 = ((1 - a : Int) : K)
    rw [hs, hc]; constructive_ring
  · show (0 : K) - 2 * ((1 * (a : K) + (0 * 0 + 0)) - 1 / 2) / (1 * 1 + (0 * 0 + 0)) * 0 = 0
    constructive_ring

end Settings

end Moves.Borrowed
