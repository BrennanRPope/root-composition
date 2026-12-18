/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_7__GolfBezout: proof golf, Bézout by the least (tree 9.2.5.3.7)

  Brennan, Dec 11, 2026, picking the next hole: "Bézout".

  Bézout's identity: for whole numbers a and b, not both 0, some a·x + b·y equals gcd(a, b). The proof in moves: of
  all the positive numbers a·x + b·y can make, take the least (yield minimum witness), d. Divide any other one by d: the
  remainder is also of the form a·x + b·y and smaller than d, so it must be 0. So d divides a and b (each is a·x + b·y),
  and every common divisor of a and b divides d. So d is the gcd. The classic well-ordering proof (Bachet 1624 for
  coprime pairs; Bézout 1779 for polynomials).

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_3__ProofGolf

namespace Moves.ProofGolf.Bezout

open Moves.ProofGolf

/-- What a and b make: the numbers a·x + b·y. -/
def Makes (a b n : Int) : Prop := ∃ x y : Int, n = a * x + b * y

/-- **Bézout by the least**: the least positive number that a and b make is their gcd. -/
theorem bezout {a b : Int} (h : a ≠ 0 ∨ b ≠ 0) : ∃ x y : Int, a * x + b * y = Int.gcd a b := by
  -- "a and b make n" is not a test that can be checked directly, so this proof decides it classically; the
  -- constructive Bézout is WholeNumberFacts.bezout (Euclid's walk).
  classical
  obtain ⟨d, ⟨hd, x, y, hxy⟩, hmin⟩ := yield_minimum_witness (P := fun n : Nat => 0 < n ∧ Makes a b n)
    ⟨a.natAbs + b.natAbs, by omega, a.sign, b.sign, by rw [Int.mul_sign_self, Int.mul_sign_self]; push_cast; rfl⟩
  -- everything a and b make is a multiple of d: the remainder is made too, and smaller than d
  have hdiv : ∀ u v : Int, (d : Int) ∣ a * u + b * v := fun u v => by
    have h0 := Int.emod_nonneg (a * u + b * v) (b := d) (by constructive_linarith)
    have h1 := Int.emod_lt_of_pos (a * u + b * v) (b := d) (by constructive_linarith)
    have hr : Makes a b ((a * u + b * v) % d) := ⟨u - (a * u + b * v) / d * x, v - (a * u + b * v) / d * y, by
      rw [Int.emod_def, hxy]; grind⟩
    refine Int.dvd_of_emod_eq_zero (Classical.byContradiction fun hne => hmin ((a * u + b * v) % d).toNat
      (by omega) ⟨by omega, by rw [Int.toNat_of_nonneg h0]; exact hr⟩)
  refine ⟨x, y, ?_⟩
  rw [← hxy, Int.natCast_inj]
  refine Nat.dvd_antisymm (Int.dvd_gcd (by simpa using hdiv 1 0) (by simpa using hdiv 0 1)) ?_
  exact Int.natCast_dvd_natCast.1 (hxy ▸ Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_left a b))
    (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right a b)))

/-! ## Examples: a = 12, b = 42 -/

/-- 12 and 42 make 12, 42, 30, 18, 6, … and nothing positive below 6; 6 = 12·(−3) + 42·1 is their gcd. -/
example : (12 : Int) * (-3) + 42 * 1 = Int.gcd 12 42 := by decide
example : Int.gcd 12 42 = 6 := by decide

end Moves.ProofGolf.Bezout
