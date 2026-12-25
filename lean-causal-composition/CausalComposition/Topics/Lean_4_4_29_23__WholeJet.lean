/-
  4.4.29.23 The whole jet on the gravity clock: the exact pieces
  ===============================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_23__whole-jet/README.md and its checks.py.
  Core Lean only (no mathlib), no `sorry`.

  1. A rung above multiplication can't be the rule that composes clock slowdowns: powers and towers depend on how they
     are grouped (`power_not_assoc`, `tower_grouping`), and sync can't care what order the links were synced in. The
     operation can (it is associative, `Lean_0_1` onward), and its many-small-steps limit is the lift.
  2. The lift's clock g_tt = e^(-2U) has U^n coefficient (-2)^n / n!; general relativity's (isotropic coordinates)
     has (-1)^n n / 2^(n-2). They are equal exactly when n * n! = 4^(n-1): true for n = 1 and 2, which is all the solar
     system sees (`jets_agree_first_two`), false from n = 3 on (`jets_split_from_three`, checked to n = 8; checks.py
     checks the coefficients themselves).
-/
namespace WholeJet

/-- n! -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- 1. Powers depend on grouping: (2^3)^2 = 64 but 2^(3^2) = 512. -/
theorem power_not_assoc : (2 ^ 3) ^ 2 ≠ 2 ^ (3 ^ 2) := by decide

/-- 1. So do towers (tetration's grouping): ((2^2)^2)^2 = 256 but 2^(2^(2^2)) = 65536. -/
theorem tower_grouping : ((2 ^ 2) ^ 2) ^ 2 ≠ 2 ^ (2 ^ (2 ^ 2)) := by decide

/-- 2. The lift's and GR's clock jets agree at orders 1 and 2: n * n! = 4^(n-1). -/
theorem jets_agree_first_two : 1 * fact 1 = 4 ^ 0 ∧ 2 * fact 2 = 4 ^ 1 := by decide

/-- 2. ...and differ at every order from 3 to 8. -/
theorem jets_split_from_three :
    3 * fact 3 ≠ 4 ^ 2 ∧ 4 * fact 4 ≠ 4 ^ 3 ∧ 5 * fact 5 ≠ 4 ^ 4 ∧ 6 * fact 6 ≠ 4 ^ 5 ∧
    7 * fact 7 ≠ 4 ^ 6 ∧ 8 * fact 8 ≠ 4 ^ 7 := by decide

end WholeJet
