import FusedAlgebra.Foundations.Lean_9_2_5_4_39__GammaHalfSquare

/-!
# The root of a number, and Γ(1/2) = √π (page 9.2.5.4.40)

Page 24 built the q-th root of a
fraction (`rootNum`, √4 = 2) by halving. A number such as π is not a fraction, so its root could not be written, and
page 39 had to state Γ(1/2) · Γ(1/2) ≈ π as a square. This page takes the q-th root of any number X ≥ 0:

* `rootOfNumber Q X`: the q-th root of X ≥ 0 (q = Q + 1). At step k, take the halving root of X's lower bracket end
  (raised to 0 if it is below) for a lower end, and the halving root of X's upper bracket end for an upper end. The
  two roots close in because the q-th powers of the two ends close in, and two numbers ≥ 0 whose q-th powers are
  close are close: (h − l)^q ≤ h^q − l^q.
* `rootOfNumber_pow`: its q-th power is X. `equal_rootOfNumber_of_pow`: it is the only number ≥ 0 that is.
  `rootOfNumber_ofRat`: on a fraction it is page 24's root.
* `gamma_half_equal_sqrt_pi`: **Γ(1/2) ≈ √π** (`rootOfNumber 1 pi`), from page 39's square and Γ(1/2) ≥ 0.

Known math: q-th roots of nonnegative reals, by nested intervals, and Γ(1/2) = √π. Mathlib: `Real.sqrt`,
`NNReal.rpow`, `Real.Gamma_one_half_eq`. Ours: on brackets of fractions in core Lean, no `sorry`. Assumptions: none
beyond the pages it builds on.
-/

namespace Moves.Limits.RootOfNumber

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Gamma Moves.Limits.FractionPowers Moves.Limits.ToInfinity
open Moves.Limits.GammaFractions Moves.Limits.GammaHalfSquare Moves.Limits.PiNumber Moves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] maxOfLe Semiring.natCast

/-! ## Powers of fractions -/

/-- **(x − y)^q ≤ x^q − y^q** for 0 ≤ y ≤ x: the gap between two q-th powers is at least the q-th power of the gap. -/
theorem pow_sub_le_sub_pow {x y : α} (hy : 0 ≤ y) (hxy : y ≤ x) : ∀ Q : Nat, (x - y) ^ (Q + 1) ≤ x ^ (Q + 1) - y ^ (Q + 1)
  | 0 => by rw [Nat.zero_add, OrderedFieldFacts.pow_one, OrderedFieldFacts.pow_one, OrderedFieldFacts.pow_one]; exact OrderedFieldFacts.le_refl
  | Q + 1 => by
    have ih := pow_sub_le_sub_pow hy hxy Q
    have hd : 0 ≤ x - y := by constructive_linarith
    have hx : 0 ≤ x := by constructive_linarith
    have hA := (pow_between hd (show x - y ≤ x by constructive_linarith) (Q + 1)).1
    have hC := OrderedFieldFacts.pow_nonneg (n := Q + 1) hy
    have k1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show x - y ≤ x by constructive_linarith) hA
    have k2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right ih hx
    have k3 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hxy hC
    rw [OrderedFieldFacts.pow_succ (x - y), OrderedFieldFacts.pow_succ x, OrderedFieldFacts.pow_succ y]
    generalize (x - y) ^ (Q + 1) = A at *
    generalize x ^ (Q + 1) = B at *
    generalize y ^ (Q + 1) = C at *
    constructive_linarith

/-- 0 ≤ b and a^q ≤ b^q give a ≤ b. -/
theorem le_of_pow_le {a b : α} (hb : 0 ≤ b) (Q : Nat) (h : a ^ (Q + 1) ≤ b ^ (Q + 1)) : a ≤ b := by
  apply OrderedFieldFacts.le_of_lt_imp_false
  intro hn
  have := pow_gap_pos hb hn Q
  constructive_linarith

/-- The halving cuts for a fraction's root are (1 + T)/2^m apart at step m. -/
theorem rootCuts_width (Q : Nat) {T : α} (hT : 0 ≤ T) : ∀ m,
    (rootCuts Q T m).2 - (rootCuts Q T m).1 = (1 + T) * (1 / 2) ^ m
  | 0 => by show 1 + T - 0 = (1 + T) * (1 / 2) ^ 0; rw [OrderedFieldFacts.pow_zero]; constructive_linarith
  | m + 1 => by
    have ih := rootCuts_width Q hT m
    have s := (rootCuts_step Q hT m).2.2
    rw [OrderedFieldFacts.pow_succ]
    generalize (1 / 2 : α) ^ m = h at *
    constructive_linarith

/-- The error bound at step m, for fractions up to X0 − 1: the slope of t^q on [0, X0] times X0/2^m. -/
def rootError (Q : Nat) (X0 : α) (m : Nat) : α := powSlope X0 (Q + 1) * (X0 * (1 / 2) ^ m)


theorem half_pow_nonneg (m : Nat) : (0 : α) ≤ (1 / 2) ^ m :=
  yield_product_keeps_sign_above_zero_power .weak (by constructive_linarith)


theorem rootError_halves (Q : Nat) (X0 : α) (m : Nat) : rootError Q X0 (m + 1) * 2 ≤ rootError Q X0 m := by
  simp only [rootError]
  rw [OrderedFieldFacts.pow_succ]
  generalize (1 / 2 : α) ^ m = h
  generalize powSlope X0 (Q + 1) = L
  constructive_linarith

/-- Past any step n, the error bound gets as small as you like. -/
theorem rootError_small (Q : Nat) (X0 : α) (n : Nat) (ε : α) (hε : 0 < ε) :
    ∃ j, rootError Q X0 (j + n) ≤ ε :=
  halving_to_zero (fun j => rootError Q X0 (j + n)) (fun j => by
    have := rootError_halves Q X0 (j + n)
    rw [show j + 1 + n = j + n + 1 by constructive_linarith]; exact this) ε hε

/-- The lower halving cut's q-th power is within the error bound of T, for 1 + T ≤ X0. -/
theorem root_lo_pow_close (Q : Nat) {T X0 : α} (hT : 0 ≤ T) (hX : 1 + T ≤ X0) (m : Nat) :
    T ≤ (rootCuts Q T m).1 ^ (Q + 1) + rootError Q X0 m := by
  have inv := rootCuts_inv Q hT m
  have sl := (slope_pow (X := X0) (Q + 1)) (rootCuts Q T m).1 (rootCuts Q T m).2 inv.1 inv.2.1
    (OrderedFieldFacts.le_trans inv.2.2.1 hX)
  have s1 := sl.1
  simp only at s1
  rw [rootCuts_width Q hT m] at s1
  have hL := powSlope_nonneg (show 0 ≤ X0 by constructive_linarith) (Q + 1)
  have w := OrderedFieldFacts.mul_le_mul_of_nonneg_right hX (half_pow_nonneg m)
  have w2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left w hL
  have t := inv.2.2.2.2
  simp only [rootError]
  constructive_linarith

/-- The upper halving cut's q-th power is within the error bound of T, for 1 + T ≤ X0. -/
theorem root_hi_pow_close (Q : Nat) {T X0 : α} (hT : 0 ≤ T) (hX : 1 + T ≤ X0) (m : Nat) :
    (rootCuts Q T m).2 ^ (Q + 1) ≤ T + rootError Q X0 m := by
  have inv := rootCuts_inv Q hT m
  have sl := (slope_pow (X := X0) (Q + 1)) (rootCuts Q T m).1 (rootCuts Q T m).2 inv.1 inv.2.1
    (OrderedFieldFacts.le_trans inv.2.2.1 hX)
  have s1 := sl.1
  simp only at s1
  rw [rootCuts_width Q hT m] at s1
  have hL := powSlope_nonneg (show 0 ≤ X0 by constructive_linarith) (Q + 1)
  have w := OrderedFieldFacts.mul_le_mul_of_nonneg_right hX (half_pow_nonneg m)
  have w2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left w hL
  have t := inv.2.2.2.1
  simp only [rootError]
  constructive_linarith

/-! ## The ends of the root of a number -/


theorem hi_nonneg' (X : Bracket α) (hX : ofRat (0 : α) ≤ X) (k : Nat) : 0 ≤ X.hi k := hX k

theorem loPos_nonneg (X : Bracket α) (k : Nat) : (0 : α) ≤ max 0 (X.lo k) := OrderedFieldFacts.le_max_left _ _

theorem loPos_le_hi (X : Bracket α) (hX : ofRat (0 : α) ≤ X) (k j : Nat) : max 0 (X.lo k) ≤ X.hi j :=
  OrderedFieldFacts.max_le (hi_nonneg' X hX j) (X.lo_le_hi_any k j)


section Ends

variable (Q : Nat) (X : Bracket α) (hX : ofRat (0 : α) ≤ X)

/-- Step k's lower end: the halving root's lower cut of X's lower bracket end, raised to 0 if below. -/
def rootLo (k : Nat) : α := (rootCuts Q (max 0 (X.lo k)) k).1

/-- Step k's upper end: the halving root's upper cut of X's upper bracket end. -/
def rootHi (k : Nat) : α := (rootCuts Q (X.hi k) k).2

include hX

omit hX in
theorem rootLo_nonneg (k : Nat) : 0 ≤ rootLo Q X k := (rootCuts_inv Q (loPos_nonneg X k) k).1

theorem rootHi_nonneg (k : Nat) : 0 ≤ rootHi Q X k :=
  OrderedFieldFacts.le_trans (rootCuts_inv Q (hi_nonneg' X hX k) k).1 (rootCuts_inv Q (hi_nonneg' X hX k) k).2.1

omit hX in
theorem rootLo_pow_le (k : Nat) : rootLo Q X k ^ (Q + 1) ≤ max 0 (X.lo k) :=
  (rootCuts_inv Q (loPos_nonneg X k) k).2.2.2.1

theorem rootHi_pow_above (k : Nat) : X.hi k < rootHi Q X k ^ (Q + 1) :=
  (rootCuts_inv Q (hi_nonneg' X hX k) k).2.2.2.2

/-- Every lower end sits under every upper end. -/
theorem rootLo_le_rootHi (k j : Nat) : rootLo Q X k ≤ rootHi Q X j := by
  have a := rootLo_pow_le Q X k
  have b := rootHi_pow_above Q X hX j
  have c := loPos_le_hi X hX k j
  exact le_of_pow_le (rootHi_nonneg Q X hX j) Q (by constructive_linarith)

theorem rootLo_close (k : Nat) : max 0 (X.lo k) ≤ rootLo Q X k ^ (Q + 1) + rootError Q (1 + X.hi 0) k :=
  root_lo_pow_close Q (loPos_nonneg X k) (by have := loPos_le_hi X hX k 0; constructive_linarith) k

theorem rootHi_close (k : Nat) : rootHi Q X k ^ (Q + 1) ≤ X.hi k + rootError Q (1 + X.hi 0) k :=
  root_hi_pow_close Q (hi_nonneg' X hX k) (by have := X.hi_anti (Nat.zero_le k); constructive_linarith) k

/-- The two ends close in: their q-th powers do, and (h − l)^q ≤ h^q − l^q. -/
theorem root_ends_close (ε : α) (hε : 0 < ε) : ∃ k, rootHi Q X k - rootLo Q X k ≤ ε := by
  have he : (0 : α) < ε ^ (Q + 1) := yield_product_keeps_sign_above_zero_power .strict hε
  obtain ⟨k1, hk1⟩ := X.narrows (ε ^ (Q + 1) / 2) (by constructive_linarith)
  obtain ⟨j, hj⟩ := rootError_small Q (1 + X.hi 0) k1 (ε ^ (Q + 1) / 4) (by constructive_linarith)
  refine ⟨j + k1, ?_⟩
  by_cases hc : rootHi Q X (j + k1) ≤ rootLo Q X (j + k1)
  · constructive_linarith
  · have g := pow_sub_le_sub_pow (rootLo_nonneg Q X (j + k1)) (show rootLo Q X (j + k1) ≤ rootHi Q X (j + k1) by constructive_linarith) Q
    have c1 := rootLo_close Q X hX (j + k1)
    have c2 := rootHi_close Q X hX (j + k1)
    have w := gap_anti X (show k1 ≤ j + k1 by constructive_linarith)
    have l := OrderedFieldFacts.le_of_lt hε
    have m0 := OrderedFieldFacts.le_max_right 0 (X.lo (j + k1))
    apply le_of_pow_le l Q
    generalize rootError Q (1 + X.hi 0) (j + k1) = r at *
    generalize ε ^ (Q + 1) = e at *
    constructive_linarith

end Ends

/-- The largest of a 0, …, a n is one of them, so it keeps any property they all have. -/
theorem runMax_keeps (a : Nat → α) (P : α → Prop) : ∀ n, (∀ k, k ≤ n → P (a k)) → P (runMax a n)
  | 0, h => h 0 (Nat.le_refl 0)
  | n + 1, h => by
    have ih := runMax_keeps a P n (fun k hk => h k (by constructive_linarith))
    unfold runMax
    split
    · exact h (n + 1) (Nat.le_refl _)
    · exact ih

/-! ## The root of a number -/

/-- **The q-th root of a number X ≥ 0** (q = Q + 1). Layman's: the number whose q-th power is X; for Q = 1 the
    square root, √X. At each step take the root of X's lower bracket end and the root of its upper bracket end;
    those roots close in on one number.
    Formal: the number with lower cuts the halving roots of max(0, X.lo k) and upper cuts the halving roots of
    X.hi k (`ofConsistentCuts`). Familiar names: the nth root, √X, X^(1/q); on fractions it is page 24's `rootNum`
    (`rootOfNumber_ofRat`). Mathlib: `Real.sqrt`, `NNReal.rpow` with exponent 1/q. -/
def rootOfNumber (Q : Nat) (X : Bracket α) (hX : ofRat (0 : α) ≤ X) : Bracket α :=
  ofConsistentCuts (rootLo Q X) (rootHi Q X) (rootLo_le_rootHi Q X hX) (root_ends_close Q X hX)

/-- A root is at or above 0. -/
theorem rootOfNumber_nonneg (Q : Nat) {X : Bracket α} (hX : ofRat (0 : α) ≤ X) : ofRat (0 : α) ≤ rootOfNumber Q X hX := fun n =>
  show (0 : α) ≤ runMin (rootHi Q X) n from le_runMin _ n (fun k _ => rootHi_nonneg Q X hX k)

/-- **(X^(1/q))^q = X.** At step n, the root's later lower end to the q-th power and X's lower end raised to 0 sit in
    the two brackets and are as close as you like. -/
theorem rootOfNumber_pow (Q : Nat) {X : Bracket α} (hX : ofRat (0 : α) ≤ X) : powNum (rootOfNumber Q X hX) (Q + 1) ≈ X := by
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  obtain ⟨j, hj⟩ := rootError_small Q (1 + X.hi 0) n ε hε
  let m := j + n
  let R := rootOfNumber Q X hX
  have hp := powNum_holds (holds_lo_later R (Nat.le_add_left n j)) (Q + 1)
  have hRlo : R.lo m = runMax (rootLo Q X) m := rfl
  have up : R.lo m ^ (Q + 1) ≤ max 0 (X.lo m) := by
    rw [hRlo]
    apply runMax_keeps (rootLo Q X) (fun y => y ^ (Q + 1) ≤ max 0 (X.lo m)) m
    intro k hk
    have a := rootLo_pow_le Q X k
    have b := X.lo_mono hk
    show rootLo Q X k ^ (Q + 1) ≤ max 0 (X.lo m)
    exact OrderedFieldFacts.le_trans a (OrderedFieldFacts.max_le (OrderedFieldFacts.le_max_left _ _)
      (OrderedFieldFacts.le_trans b (OrderedFieldFacts.le_max_right _ _)))
  have down : rootLo Q X m ^ (Q + 1) ≤ R.lo m ^ (Q + 1) := by
    rw [hRlo]
    exact pow_le_pow_of_le (rootLo_nonneg Q X m) (le_runMax _ m m (Nat.le_refl m)) (Q + 1)
  have c := rootLo_close Q X hX m
  have hq : X.Holds n (max 0 (X.lo m)) := by
    have a := X.lo_mono (Nat.le_add_left n j)
    have b := loPos_le_hi X hX m n
    exact ⟨OrderedFieldFacts.le_trans a (OrderedFieldFacts.le_max_right _ _), b⟩
  refine ⟨_, _, hp, hq, by constructive_linarith, by constructive_linarith⟩

/-- **The root is the only number ≥ 0 with that power**: x ≥ 0 and x^q ≈ X give x ≈ X^(1/q). -/
theorem equal_rootOfNumber_of_pow {x : Bracket α} (hx : ofRat (0 : α) ≤ x) (Q : Nat) {X : Bracket α} (hX : ofRat (0 : α) ≤ X)
    (h : powNum x (Q + 1) ≈ X) : x ≈ rootOfNumber Q X hX :=
  yield_equal_nonnegative_numbers_by_equal_positive_powers hx (rootOfNumber_nonneg Q hX) Q
    (equal_trans h (equal_symm (rootOfNumber_pow Q hX)))

/-- **On a fraction it is page 24's root.** -/
theorem rootOfNumber_ofRat (Q : Nat) {T : α} (hT : 0 ≤ T) (h0 : ofRat (0 : α) ≤ ofRat T) :
    rootOfNumber Q (ofRat T) h0 ≈ rootNum Q T hT :=
  equal_root_of_pow (rootOfNumber_nonneg Q h0) Q hT (rootOfNumber_pow Q h0)

end Generic

/-! ## Γ(1/2) = √π -/

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]

/-- x · x is x². -/
theorem powNum_two (x : Bracket α) : powNum x 2 ≈ mul x x :=
  mul_congr (powNum_one x) (equal_refl x)

/-- The area to infinity of areas at or above 0 is at or above 0. -/
theorem toInfinity_nonneg (A : OutwardAreas α) (h : ∀ j, ofRat (0 : α) ≤ A.area j) : ofRat (0 : α) ≤ A.toInfinity := fun n =>
  show (0 : α) ≤ runMin A.cutHi n from le_runMin _ n (fun k _ => by
    have a := h (diagonalPair k).1 (diagonalPair k).2
    have t := A.tail_nonneg (diagonalPair k).1
    show (0 : α) ≤ (A.area (diagonalPair k).1).hi (diagonalPair k).2 + A.tail (diagonalPair k).1
    have a' : (0 : α) ≤ (A.area (diagonalPair k).1).hi (diagonalPair k).2 := a
    constructive_linarith)

end Generic
section GenericNumber1
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe minOfLe
set_option linter.unusedSectionVars false


/-- Γ(1/2) ≥ 0: twice an area of a curve at or above 0. -/
theorem gamma_half_nonneg : ofRat (0 : α) ≤ gammaAtFraction 0 1 := fun n => by
  have h := toInfinity_nonneg (fracOutward (α := α) 0 1) bell_outward_nonneg n
  have h' : (0 : α) ≤ (fracOutward (α := α) 0 1).toInfinity.hi n := h
  have hc : (0 : α) ≤ ((1 : Nat) : α) + 1 := by rw [Semiring.natCast_one]; constructive_linarith
  show (0 : α) ≤ (scale (((1 : Nat) : α) + 1) (fracOutward (α := α) 0 1).toInfinity).hi n
  unfold scale
  simp only [dite_eq_left hc]
  show (0 : α) ≤ (((1 : Nat) : α) + 1) * (fracOutward (α := α) 0 1).toInfinity.hi n
  exact OrderedFieldFacts.mul_nonneg hc h'

/-- **Γ(1/2) = √π.** Γ(1/2) ≥ 0 and its square is π (page 39), and √π is the only number ≥ 0 whose square is π. -/
theorem gamma_half_equal_sqrt_pi : gammaAtFraction 0 1 ≈ rootOfNumber 1 (pi (α := α)) pi_nonneg :=
  equal_rootOfNumber_of_pow gamma_half_nonneg 1 pi_nonneg
    (equal_trans (powNum_two _) gamma_half_squared_equal_pi)

end GenericNumber1
end Moves.Limits.RootOfNumber
