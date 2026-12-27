/-
  Tests of Lean_6_5_1__FreyPieces: when the Frey curve's node splits, on 7 + 32 = 39 and 3 + 32 = 35. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.Fermat.Lean_6_5_1__FreyPieces

open FreyPieces

-- A = 7 and B = 32 give a2 = (32 − 7 − 1)/4 = 6 and a4 = −(7·32)/16 = −14.
#guard a2of 7 32 = 6
#guard a4of 7 32 = -14

-- 7 divides A, so it divides a4 and the crossing mod 7 is at the origin. The difference 32 − 7 = 25 is the square of 5, so the node
-- splits. The slopes are 2 and −3: they add to −1 and multiply to −6 = −a2.
example : ∃ m n, ∀ X Y : Int, (7 : Int) ∣ Y * Y + X * Y - (X * X * X + 6 * (X * X) + -14 * X) - ((Y - m * X) * (Y - n * X) - X * X * X) :=
  (node_splits_into_two_lines_exactly_when_difference_is_square_modulo_odd_number (A := 7) (B := 32) (by decide) (by decide) (by decide)).2
    ⟨5, by decide⟩
#guard ([(1, 2), (1, -3), (2, 4), (3, 5), (-2, 6)] : List (Int × Int)).all fun (X, Y) =>
  (Y * Y + X * Y - (X * X * X + 6 * (X * X) + -14 * X) - ((Y - 2 * X) * (Y + 3 * X) - X * X * X)) % 7 = 0

-- The same on the clock with 7 hours, where 4 is half of 1 and a4 = −14 reads 0.
example : ∃ m n, ∀ X Y : Fin 7, Y * Y + X * Y - (X * X * X + 6 * (X * X) + 0 * X) = (Y - m * X) * (Y - n * X) - X * X * X :=
  (node_splits_into_two_lines_exactly_when_difference_is_square (half := 4) (A := 0) (B := 4) (by decide) (by decide) rfl).2 ⟨5, by decide⟩
-- The number system decides: 2 is no square among 0, 1 and 2 on the clock with 3 hours, where 2 is its own half.
example : ¬ ∃ m n, ∀ X Y : Fin 3, Y * Y + X * Y - (X * X * X + 1 * (X * X) + 0 * X) = (Y - m * X) * (Y - n * X) - X * X * X := fun lines =>
  absurd ((node_splits_into_two_lines_exactly_when_difference_is_square (half := 2) (A := 0) (B := 2) (by decide) (by decide) rfl).1 lines)
    (by decide)

-- A = 3 and B = 32 give a2 = 7 and a4 = −6. 3 divides A, and 29 leaves 2, while squares leave 0 or 1, so the node at 3 doesn't
-- split: t² + t − 7 leaves 2, 1 and 2.
#guard a2of 3 32 = 7
#guard a4of 3 32 = -6
#guard ((List.range 3).map fun s => s * s % 3) = [0, 1, 1]
#guard (([0, 1, 2] : List Int).map fun t => (t * t + t - 7) % 3) = [2, 1, 2]
example : ¬ ∃ m n : Fin 3, ∀ X Y : Fin 3, Y * Y + X * Y - (X * X * X + 7 * (X * X) - 6 * X) - ((Y - m * X) * (Y - n * X) - X * X * X) = 0 := by
  decide

-- 7 divides the sum 35 and not 3·32, so 7 doesn't divide a4 = −6 and the crossing mod 7 isn't at the origin. T² + T − 7 has the root
-- 0 there, which says nothing about the curve: the crossing is at (6, 4), and its two directions solve v² + v − 4 = 0, which has no
-- root mod 7.
example : ∃ t : Int, (7 : Int) ∣ t * t + t - 7 :=
  (exists_dvd_mul_self_add_sub_iff_exists_dvd_mul_self_sub (A := 3) (B := 32) (by decide) (by decide)).2 ⟨1, by decide⟩
#guard (-6 : Int) % 7 = 1
#guard ((4 * 4 + 6 * 4 - (6 * 6 * 6 + 7 * (6 * 6) - 6 * 6)) % 7, (2 * 4 + 6) % 7, (4 - (3 * (6 * 6) + 14 * 6 - 6)) % 7) = ((0, 0, 0) : Int × Int × Int)
#guard ((List.range 7).filter fun v => (v * v + v + 3) % 7 = 0) = []

-- The number has to be odd. Mod 2 the difference 29 is a square, yet t² + t − 7 is always odd.
#guard (29 - 1 * 1) % 2 = 0
#guard (([0, 1] : List Int).map fun t => (t * t + t - 7) % 2) = [1, 1]
