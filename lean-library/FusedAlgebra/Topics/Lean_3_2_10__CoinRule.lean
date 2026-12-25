/-
  FusedAlgebra.Topics.Lean_3_2_10__CoinRule: an independent coin leaves the leftover alone only at dial 0 (tree 3.2.10)
  ======================================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/3__quantum/3_2__spin-i-tie/3_2_10__lean-proof/README.md.

  Toss a coin that has nothing to do with a system. The coin rule asks that what is left of the joint uncertainty, once
  the system's own is taken away, is the coin's own uncertainty. When uncertainties compose by the operation, what is left is
  b + k·a·b: the coin's own strip and the corner box k·a·b. The rule holds exactly when the corner is empty
  (`coin_rule_iff`), so with both uncertainties not zero it forces k = 0. Tsallis entropy composes on dial k = 1 − q
  (`InfoFused.tsallis`), so every q ≠ 1 breaks the rule (`tsallis_breaks_coin_rule`) and only Shannon's q = 1 is left.

  Known: Tsallis entropy's pseudo-additivity (Tsallis 1988) and additivity as the mark of Shannon and Rényi entropy.
  Ours: the reading by the corner of the operation's box.
-/
import FusedAlgebra.Topics.Lean_7_5_4__InformationTheory
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves

namespace CoinRule

open CircleOp Lean.Grind

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableEq K]

/-- **The coin rule holds exactly when the corner is empty**: (a ∘ₖ b) − a = b if and only if k·a·b = 0.
    Shape: the box on a and b is two strips and a corner; taking a's strip away leaves b's strip and the corner. -/
theorem coin_rule_iff {R : Type} [CommRing R] (k a b : R) : circK k a b - a = b ↔ k * a * b = 0 := by
  have e : circK k a b - a = b + k * a * b := by
    rw [show circK k a b = (1 + k * a) * b + a from Moves.compose_apply k a b]; constructive_ring
  rw [e]
  constructor <;> intro h
  · calc k * a * b = b + k * a * b - b := by constructive_ring
      _ = 0 := by rw [h]; constructive_ring
  · rw [h]; constructive_ring

/-- **The coin rule forces the dial to 0** when both parts are uncertain. -/
theorem coin_forces_dial_zero {k a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (h : circK k a b - a = b) : k = 0 := by
  have h := (coin_rule_iff k a b).1 h
  refine (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h).elim (fun h => ?_) fun h => absurd h hb
  exact (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h).elim (fun h => h) fun h => absurd h ha

/-- **Tsallis entropy with q ≠ 1 breaks the coin rule.** With k = 1 − q, P and Q the sums of q-th powers of two independent
    parts, S_A = (P − 1)/k and S_B = (Q − 1)/k not zero, and the joint S_AB from the product P·Q: S_AB − S_A is not S_B. -/
theorem tsallis_breaks_coin_rule {k P Q SA SB SAB : Moves.Fraction} (hk : k ≠ 0) (hA : k * SA = P - 1) (hB : k * SB = Q - 1)
    (hAB : k * SAB = P * Q - 1) (hA0 : SA ≠ 0) (hB0 : SB ≠ 0) : SAB - SA ≠ SB := by
  intro h
  have e := InfoFused.tsallis k P Q SA SB SAB hA hB hAB
  have e' : SAB = circK k SA SB := by
    have z : k * (SAB - circK k SA SB) = 0 := by
      calc _ = k * SAB - k * circK k SA SB := by constructive_ring
        _ = 0 := by rw [e]; constructive_ring
    refine (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z).elim (fun h => absurd h hk) fun h => ?_
    calc SAB = SAB - circK k SA SB + circK k SA SB := by constructive_ring
      _ = _ := by rw [h]; constructive_ring
  exact hk (coin_forces_dial_zero hA0 hB0 (e' ▸ h))

end
end CoinRule
