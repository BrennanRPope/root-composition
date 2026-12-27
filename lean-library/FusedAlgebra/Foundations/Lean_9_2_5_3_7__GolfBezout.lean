/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_7__GolfBezout: proof golf, Bézout by the least (tree 9.2.5.3.7)

  Picked as the next hole on Dec 11, 2026.

  Bézout's identity: for whole numbers a and b, not both 0, some a·x + b·y equals gcd(a, b). The proof in moves: of
  all the positive numbers a·x + b·y can make, take the least (yield minimum witness), d. Divide any other one by d: the
  remainder is also of the form a·x + b·y and smaller than d, so it must be 0. So d divides a and b (each is a·x + b·y),
  and every common divisor of a and b divides d. So d is the gcd. The classic well-ordering proof (Bachet 1624 for
  coprime pairs; Bézout 1779 for polynomials).

  Dec 18, 2026: the Lean proof below now comes from Euclid's walk (WholeNumberFacts), so the repo has one Bézout and it
  needs no choice; the least-number proof is kept in the git history and on the README.

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_3__ProofGolf
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

namespace Moves.ProofGolf.Bezout

open Moves.ProofGolf

/-- What a and b make: the numbers a·x + b·y. -/
def Makes (a b n : Int) : Prop := ∃ x y : Int, n = a * x + b * y

/-- **Bézout's identity**: some a·x + b·y is gcd(a, b). Since Dec 18, 2026 this comes from Euclid's walk in
    WholeNumberFacts (`WholeNumberFacts.bezout`), one proof per fact and no choice. The least-number proof this page was built for (Dec 11, 2026)
    decided "a and b make n" classically; it is in the git history (commit 1eab66ab) and told on the page's README. -/
theorem bezout {a b : Int} (_h : a ≠ 0 ∨ b ≠ 0) : ∃ x y : Int, a * x + b * y = Int.gcd a b := by
  obtain ⟨x, y, e⟩ := WholeNumberFacts.bezout a.natAbs b.natAbs
  refine ⟨a.sign * x, b.sign * y, ?_⟩
  show a * (a.sign * x) + b * (b.sign * y) = ((Nat.gcd a.natAbs b.natAbs : Nat) : Int)
  rw [e, ← Int.mul_sign_self a, ← Int.mul_sign_self b]
  constructive_ring

/-! ## Examples: a = 12, b = 42 -/

/-- 12 and 42 make 12, 42, 30, 18, 6, … and nothing positive below 6; 6 = 12·(−3) + 42·1 is their gcd. -/
example : (12 : Int) * (-3) + 42 * 1 = Int.gcd 12 42 := by decide
example : Int.gcd 12 42 = 6 := by decide

end Moves.ProofGolf.Bezout

namespace Moves.Fraction

/-- **Lowest terms**: every fraction is m/n for whole numbers with x·m + y·n = 1, so m and n share no factor. -/
theorem exists_ofInt_mul_eq_ofInt_and_mul_add_mul_eq_one (u : Fraction) : ∃ m n x y : Int, Fraction.ofInt n * u = Fraction.ofInt m ∧ x * m + y * n = 1 := by
  induction u using Quotient.ind with | _ p =>
  obtain ⟨a, b, b_pos⟩ := p
  obtain ⟨x, y, e⟩ := ProofGolf.Bezout.bezout (a := a) (b := b) (.inr (Int.ne_of_gt b_pos))
  obtain ⟨m, hm⟩ := WholeNumberFacts.Int.gcd_dvd_left a b
  obtain ⟨n, hn⟩ := WholeNumberFacts.Int.gcd_dvd_right a b
  generalize ((Int.gcd a b : Nat) : Int) = g at *
  have g_ne : g ≠ 0 := fun h => Int.ne_of_gt b_pos (by rw [hn, h, Int.zero_mul])
  refine ⟨m, n, x, y, Quotient.sound ?_, Int.eq_of_mul_eq_mul_left g_ne ?_⟩
  · show n * a * 1 = m * (1 * b)
    calc n * a * 1 = n * (g * m) * 1 := by rw [← hm]
      _ = m * (1 * (g * n)) := by constructive_ring
      _ = _ := by rw [← hn]
  · calc g * (x * m + y * n) = (g * m) * x + (g * n) * y := by constructive_ring
      _ = g * 1 := by rw [← hm, ← hn, e, Int.mul_one]

end Moves.Fraction
