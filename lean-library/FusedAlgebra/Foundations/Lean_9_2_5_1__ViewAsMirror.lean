/-
  FusedAlgebra.Foundations.Lean_9_2_5_1__ViewAsMirror: one mirror move, any number of parts, the mirror as its
  parameter (tree 9.2.5.1)

  Brennan, Dec 12, 2026 (call), on the flip (`view_as_mirror_about_half`, page 9.2.5.3.8) and `swizzle` (page 9.2.5.1):
  "let's merge those into the same move. and then have a parameter". Asked whether the same move should work for
  pairs, triples or more, with the mirror as the parameter: "Yeah, I think so. I feel like it would be much more useful
  that way." Earlier on the same call he floated "view as flipped" with a parameter for where it flips from.

  **The move.** A point with n parts is a map `Fin n → Rat`. A flat mirror is given by a normal `nrm` (not zero) and a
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

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates
import FusedAlgebra.Foundations.Lean_9_2_5_3_8__GolfCantor
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Borrowed

/-- The dot product of two points with n parts. -/
def dotParts : {n : Nat} → (Fin n → Rat) → (Fin n → Rat) → Rat
  | 0, _, _ => 0
  | _ + 1, u, v => u 0 * v 0 + dotParts (fun i => u i.succ) (fun i => v i.succ)

/-- Sliding p along u by t changes u·p by t·(u·u). -/
theorem dotParts_slide : ∀ {n : Nat} (u p : Fin n → Rat) (t : Rat),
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
    Formal: for a normal nrm : Fin n → Rat and a level c, the reflection of p across the mirror nrm·x = c; it is its own undo and fixes every point of the mirror.
Mathlib: `Module.reflection` (its own undo: `Module.reflection_reflection`).
    Standard terms: reflection across a hyperplane, Householder reflection (linear algebra; Mathlib `reflection`); `reflect` (graphics, GLSL and Three.js `Vector3.reflect`); parity, mirror symmetry (physics).
    Was: view as mirrored (naming pass, Dec 14, 2026: "All of them"). -/
def view_as_reflected {n : Nat} (nrm : Fin n → Rat) (c : Rat) (p : Fin n → Rat) : Fin n → Rat :=
  fun i => p i - 2 * (dotParts nrm p - c) / dotParts nrm nrm * nrm i

/-- Points on the mirror stay where they are. -/
theorem view_as_reflected_keeps_mirror {n : Nat} (nrm : Fin n → Rat) (c : Rat) (p : Fin n → Rat)
    (hp : dotParts nrm p = c) : view_as_reflected nrm c p = p := by
  funext i; unfold view_as_reflected; rw [hp]; constructive_linarith

/-- Mirroring twice gives back the point: the move is its own undo. -/
theorem view_as_reflected_twice {n : Nat} (nrm : Fin n → Rat) (c : Rat) (hn : dotParts nrm nrm ≠ 0)
    (p : Fin n → Rat) : view_as_reflected nrm c (view_as_reflected nrm c p) = p := by
  funext i
  unfold view_as_reflected
  generalize ht : 2 * (dotParts nrm p - c) / dotParts nrm nrm = t
  have ht' : t * dotParts nrm nrm = 2 * (dotParts nrm p - c) := by rw [← ht]; exact Rat.div_mul_cancel hn
  rw [dotParts_slide nrm p t]
  have hs : 2 * (dotParts nrm p - t * dotParts nrm nrm - c) = -t * dotParts nrm nrm := by constructive_linarith
  rw [hs, Rat.mul_div_cancel hn]; constructive_ring

/-- A point with two parts. -/
def pairParts (a b : Rat) : Fin 2 → Rat := fun i => if i.val = 0 then a else b

/-- A point with three parts. -/
def tripleParts (a b d : Rat) : Fin 3 → Rat := fun i => if i.val = 0 then a else if i.val = 1 then b else d

/-- swizzle is the mirror across the diagonal line y = x. -/
theorem view_as_reflected_diagonal_is_swizzle (z : Rat × Rat) :
    view_as_reflected (pairParts 1 (-1)) 0 (pairParts z.1 z.2) = pairParts (swizzle z).1 (swizzle z).2 := by
  funext ⟨i, hi⟩
  unfold view_as_reflected swizzle pairParts
  simp only [dotParts, Fin.succ]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp <;> grind

/-- The flip is the mirror across the line x = 1/2: a whole number a, seen as (a, 0), goes to (a ◯[−2] 1, 0). -/
theorem view_as_reflected_half_is_flip (a : Int) :
    view_as_reflected (pairParts 1 0) (1 / 2) (pairParts (a : Rat) 0) =
      pairParts ((CircleOp.circK (-2) a 1 : Int) : Rat) 0 := by
  rw [Moves.ProofGolf.Cantor.view_as_mirror_about_half]
  funext ⟨i, hi⟩
  unfold view_as_reflected pairParts
  simp only [dotParts, Fin.succ]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp <;> push_cast <;> grind

/-- In three parts the same move mirrors across a plane: across z = 0, (a, b, d) goes to (a, b, −d). -/
theorem view_as_reflected_floor (a b d : Rat) :
    view_as_reflected (tripleParts 0 0 1) 0 (tripleParts a b d) = tripleParts a b (-d) := by
  funext ⟨i, hi⟩
  unfold view_as_reflected tripleParts
  simp only [dotParts, Fin.succ]
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp <;> grind

end Moves.Borrowed
