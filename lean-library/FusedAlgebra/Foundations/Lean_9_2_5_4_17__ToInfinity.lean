/-
# Out to infinity (9.2.5.4.17)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_17__to-infinity/

  Brennan (Dec 13, 2026): "Yes build those 5 steps". This is step 4 of 5 toward Gamma. Step 3 (9.2.5.4.16) took the
  area under a curve whose heights are numbers, out to a fraction X. Here the area goes out to infinity.

  The picture: take the areas out to the ends 0, 1, 2, …. Past the j-th end, every later area stays within a tail of
  the j-th one, and the tails shrink to nothing (`OutwardAreas`). The area out to infinity is a number built from cuts
  that never cross: each pair (j, n) gives area j's step-n bracket widened by tail j, and a walk down the diagonals
  (`diagonalPair`) visits every pair, so no choice is needed (`OutwardAreas.toInfinity`). If a number Y is within the
  tail of every area out to an end, the area out to infinity is Y (**yield area to infinity equal by tail bound**,
  candidate move). One argument for every curve; no case split.

  First check: ∫₀^∞ e^(−t) dt = 1 (`area_under_exp_neg_to_infinity`). The area out to the j-th end is 1 − e^(−j)
  (step 3), and 0 ≤ e^(−j) ≤ 2/(1 + j) (`exp_neg_between_zero_and_two_over`), because e^(−x)·e^x is 1 and e^x is at
  least 1 + x. Read on partial sums: their product is within a shrinking term of 1 (`product_gap_le`).

  Known math: all of it (an improper integral as the limit of the integrals out to X; ∫₀^∞ e^(−t) dt = 1; the
  diagonal walk is Cantor's pairing). Mathlib: `MeasureTheory.intervalIntegral_tendsto_integral_Ioi`,
  `integral_exp_neg_Ioi_zero`, `Nat.unpair` (Lebesgue, on ℝ). Ours: the same on brackets of fractions in core Lean,
  with every rate written down. Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_16__NumberCurves

namespace Moves.Limits.ToInfinity

open Moves.Limits Moves.Limits.Bracket Moves.Limits.SeriesProduct Moves.Limits.NumberCurves CircleOp.E Moves

/-! ## Walking every pair of whole numbers -/

/-- One step of the walk through pairs: down a diagonal, then to the start of the next. -/
def diagonalStep : Nat × Nat → Nat × Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

/-- The i-th pair on the walk (0,0), (1,0), (0,1), (2,0), (1,1), (0,2), …. -/
def diagonalPair : Nat → Nat × Nat
  | 0 => (0, 0)
  | i + 1 => diagonalStep (diagonalPair i)

theorem diagonalPair_walk : ∀ c i a b, diagonalPair i = (a + c, b) → diagonalPair (i + c) = (a, b + c)
  | 0, i, a, b, h => by simpa using h
  | c + 1, i, a, b, h => by
    have := diagonalPair_walk c i (a + 1) b (by rw [h]; congr 1; constructive_linarith)
    show diagonalStep (diagonalPair (i + c)) = _
    rw [this]; simp only [diagonalStep]; congr 1

theorem diagonalPair_reaches_start : ∀ s, ∃ i, diagonalPair i = (s, 0)
  | 0 => ⟨0, rfl⟩
  | s + 1 => by
    obtain ⟨i, hi⟩ := diagonalPair_reaches_start s
    have := diagonalPair_walk s i 0 0 (by rw [hi]; congr 1; constructive_linarith)
    refine ⟨i + s + 1, ?_⟩
    show diagonalStep (diagonalPair (i + s)) = _
    rw [this]; simp only [diagonalStep]; congr 1; constructive_linarith

/-- Every pair of whole numbers is on the walk. -/
theorem diagonalPair_onto (a b : Nat) : ∃ i, diagonalPair i = (a, b) := by
  obtain ⟨i, hi⟩ := diagonalPair_reaches_start (a + b)
  exact ⟨i + b, by have := diagonalPair_walk b i a 0 hi; simpa using this⟩

/-! ## Areas out to farther and farther ends -/

/-- **Areas out to farther ends**: area j is the area out to the j-th end; past end j, every later area stays within
    tail j of it (both ways), and the tails get as small as you like. -/
structure OutwardAreas (α : Type := Rat) [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [Lean.Grind.OrderedRing α] [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α] where
  /-- **area**: the area out to each end.
      Plain words: The area out to end 0, 1, 2, ..., each a number pinned by a bracket.
      Formal: area : ℕ → Bracket; area j is the area out to the j-th end.
      Standard terms: partial integral ∫₀^{x_j} (analysis); truncated integral. -/
  area : Nat → Bracket α
  /-- **tail**: the error bound past each end.
      Plain words: A fraction that bounds everything past end j, and shrinks below any fraction.
      Formal: tail : ℕ → ℚ with 0 ≤ tail j (`tail_nonneg`) and ∀ ε > 0, ∃ j, tail j ≤ ε (`tail_small`).
      Standard terms: tail bound (analysis); truncation error (numerical analysis). -/
  tail : Nat → α
  tail_nonneg : ∀ j, 0 ≤ tail j
  tail_small : ∀ ε : α, 0 < ε → ∃ j, tail j ≤ ε
  /-- **settle**: later areas stay within the tail of earlier ones.
      Plain words: Areas further out stay within the tail of earlier ones, so the area to infinity carries its own
      error bound.
      Formal: ∀ j m, j ≤ m → area j ≤ area m + tail j ∧ area m ≤ area j + tail j.
      Standard terms: Cauchy condition for an improper integral (analysis). -/
  settle : ∀ j m, j ≤ m → area j ≤ add (area m) (ofRat (tail j)) ∧ area m ≤ add (area j) (ofRat (tail j))

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

namespace OutwardAreas

/-- Lower cut i: walk to pair (j, n), take area j's lower cut at step n, less the tail. -/
def cutLo (A : OutwardAreas α) (i : Nat) : α :=
  (A.area (diagonalPair i).1).lo (diagonalPair i).2 - A.tail (diagonalPair i).1

/-- Upper cut i: area j's upper cut at step n, plus the tail. -/
def cutHi (A : OutwardAreas α) (i : Nat) : α :=
  (A.area (diagonalPair i).1).hi (diagonalPair i).2 + A.tail (diagonalPair i).1

/-- Any lower cut of area j less its tail sits under any upper cut of area j' plus its tail. -/
theorem pair_cuts_never_cross (A : OutwardAreas α) (j n j' n' : Nat) :
    (A.area j).lo n - A.tail j ≤ (A.area j').hi n' + A.tail j' := by
  have l1 := (A.area j).lo_mono (Nat.le_max_left n n')
  have h1 := (A.area j').hi_anti (Nat.le_max_right n n')
  have t1 := A.tail_nonneg j
  have t2 := A.tail_nonneg j'
  rcases Nat.le_total j j' with h | h
  · have s := (A.settle j j' h).1 (max n n')
    simp only [add, ofRat] at s
    constructive_linarith
  · have s := (A.settle j' j h).2 (max n n')
    simp only [add, ofRat] at s
    constructive_linarith

theorem cuts_never_cross (A : OutwardAreas α) (k i : Nat) : A.cutLo k ≤ A.cutHi i :=
  A.pair_cuts_never_cross _ _ _ _

theorem cuts_close (A : OutwardAreas α) (ε : α) (hε : 0 < ε) : ∃ k, A.cutHi k - A.cutLo k ≤ ε := by
  obtain ⟨j, hj⟩ := A.tail_small (ε / 4) (by constructive_linarith)
  obtain ⟨n, hn⟩ := (A.area j).narrows (ε / 2) (by constructive_linarith)
  obtain ⟨i, hi⟩ := diagonalPair_onto j n
  refine ⟨i, ?_⟩
  simp only [cutLo, cutHi, hi]
  constructive_linarith

/-- **The area out to infinity**, as a number: built from the cuts of every area, widened by its tail. -/
def toInfinity (A : OutwardAreas α) : Bracket α :=
  ofConsistentCuts A.cutLo A.cutHi A.cuts_never_cross A.cuts_close

end OutwardAreas

/-- x ≤ y once x ≤ y + ε for every ε above 0. -/
theorem le_of_le_add_small {x y : Bracket α} (h : ∀ ε : α, 0 < ε → x ≤ add y (ofRat ε)) : x ≤ y := by
  intro n
  apply OrderedFieldFacts.le_of_lt_imp_false
  intro hn
  have h2 := h ((x.lo n - y.hi n) / 2) (by constructive_linarith) n
  simp only [add, ofRat] at h2
  constructive_linarith

/-- **Carrying an order out to the limit**: if L₁ is within s j of a j from above, a j ≤ b j, b j is within t j of L₂
    from below, and s j + t j gets as small as you like, then L₁ ≤ L₂. Plain words: an order that holds at every end
    holds out at infinity, once the two leftovers shrink. The one step that carries a bound out to infinity; the
    comparison test (page 9.2.5.4.51) and the moment bounds (page 9.2.5.4.44) call it. -/
theorem le_of_le_at_ends_within_tails {L₁ L₂ : Bracket α} (a b : Nat → Bracket α) (s t : Nat → α)
    (h1 : ∀ j, L₁ ≤ add (a j) (ofRat (s j))) (hab : ∀ j, a j ≤ b j) (h2 : ∀ j, b j ≤ add L₂ (ofRat (t j)))
    (hsmall : ∀ ε : α, 0 < ε → ∃ j, s j + t j ≤ ε) : L₁ ≤ L₂ := by
  apply le_of_le_add_small
  intro ε hε
  obtain ⟨j, hj⟩ := hsmall ε hε
  refine le_trans (h1 j) (le_trans (add_le_add (le_trans (hab j) (h2 j)) (le_refl (ofRat (s j)))) ?_)
  intro n
  have e := L₂.lo_le_hi n
  show L₂.lo n + t j + s j ≤ L₂.hi n + ε
  constructive_linarith

/-- **yield area to end within tail bound of area to infinity** (candidate move, query level).

    Layman's: the area out to any end is within that end's leftover of the whole area out to infinity. Use it to
    trade the area to infinity for an area you can work out, at a known cost.

    Formal: for outward areas A and any j, A.area j ≤ A.toInfinity + A.tail j and A.toInfinity ≤ A.area j +
    A.tail j. Known: ∫₀^X f is within ∫_X^∞ |f| of ∫₀^∞ f. Mathlib: `MeasureTheory.integral_Ioi_eq_integral_Ioc_add_Ioi`
    (for the split; the bound is then `norm_integral_le_integral_norm`).
    Was: yield area within tail of area to infinity (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Was also the helper `area_near_toInfinity` here, the same statement (one proof per fact, Dec 17, 2026).
  -/
theorem yield_area_to_end_within_tail_bound_of_area_to_infinity (A : OutwardAreas α) (j : Nat) :
    A.area j ≤ add A.toInfinity (ofRat (A.tail j)) ∧ A.toInfinity ≤ add (A.area j) (ofRat (A.tail j)) := by
  constructor
  · intro n
    show (A.area j).lo n ≤ runMin A.cutHi n + A.tail j
    have := le_runMin A.cutHi (p := (A.area j).lo n - A.tail j) n (fun i _ => by
      simp only [OutwardAreas.cutHi]; exact A.pair_cuts_never_cross j n _ _)
    constructive_linarith
  · intro n
    show runMax A.cutLo n ≤ (A.area j).hi n + A.tail j
    exact runMax_le A.cutLo n (fun i _ => by
      simp only [OutwardAreas.cutLo]; exact A.pair_cuts_never_cross _ _ j n)

/-- **yield area to infinity equal by shrinking bound** (candidate; merges the tail-bound and shrinking-bound forms, Brennan's move
    review, Dec 14, 2026: "Merge them"): if a number Y is within b j of the area out to the j-th end, and the tail and b j together get as small as you like, then the area out to infinity is Y.
    Interface: takes outward areas A, a number Y and bounds b : ℕ → ℚ with, for every ε > 0, some j where
    tail j + b j ≤ ε, and area j within b j of Y for every j; returns A.toInfinity ≈ Y.
    Plain words: The areas out to farther and farther ends close in on Y, so the whole area is Y. The gap to Y can be the tail itself (the tail-bound setting,
    `yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound`, b = tail) or any gap that shrinks.
    Formal: for A : OutwardAreas, Y : Bracket, b : ℕ → ℚ, (∀ ε > 0, ∃ j, A.tail j + b j ≤ ε) →
    (∀ j, A.area j ≤ Y + b j ∧ Y ≤ A.area j + b j) → A.toInfinity ≈ Y. Familiar name: the improper integral is the
    limit of the integrals out to X; Mathlib states such limits with `Filter.Tendsto` and
    `MeasureTheory.intervalIntegral_tendsto_integral_Ioi`.
    Was: yield area to infinity equal by tail bound (now its tail-bound setting). -/
theorem yield_area_to_infinity_equal_by_shrinking_bound (A : OutwardAreas α) (Y : Bracket α) (b : Nat → α)
    (hsmall : ∀ ε : α, 0 < ε → ∃ j, A.tail j + b j ≤ ε)
    (hY : ∀ j, A.area j ≤ add Y (ofRat (b j)) ∧ Y ≤ add (A.area j) (ofRat (b j))) :
    A.toInfinity ≈ Y := by
  constructor
  · apply le_of_le_add_small
    intro ε hε
    obtain ⟨j, hj⟩ := hsmall ε hε
    refine le_trans (yield_area_to_end_within_tail_bound_of_area_to_infinity A j).2 (le_trans (add_le_add (hY j).1 (le_refl _)) ?_)
    intro n
    show Y.lo n + b j + A.tail j ≤ Y.hi n + ε
    have := Y.lo_le_hi n; constructive_linarith
  · apply le_of_le_add_small
    intro ε hε
    obtain ⟨j, hj⟩ := hsmall ε hε
    refine le_trans (hY j).2 (le_trans (add_le_add (yield_area_to_end_within_tail_bound_of_area_to_infinity A j).1 (le_refl _)) ?_)
    intro n
    show A.toInfinity.lo n + A.tail j + b j ≤ A.toInfinity.hi n + ε
    have := A.toInfinity.lo_le_hi n; constructive_linarith

/-- **The tail-bound setting** of `yield_area_to_infinity_equal_by_shrinking_bound`: if a number Y is within tail j of the area out to
    the j-th end, for every j, then the area out to infinity is Y (b = tail; the tail gets as small as you like).
    Plain words: When the area out to each end is close to Y, and the leftover past that end is what keeps them
    apart, the whole area out to infinity is exactly Y.
    Formal: for A : OutwardAreas and Y : Bracket, (∀ j, A.area j ≤ Y + A.tail j ∧ Y ≤ A.area j + A.tail j) →
    A.toInfinity ≈ Y. Was: yield area to infinity equal by tail bound (merged, Brennan's move review, Dec 14, 2026). -/
theorem yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound (A : OutwardAreas α) (Y : Bracket α)
    (hY : ∀ j, A.area j ≤ add Y (ofRat (A.tail j)) ∧ Y ≤ add (A.area j) (ofRat (A.tail j))) :
    A.toInfinity ≈ Y :=
  yield_area_to_infinity_equal_by_shrinking_bound A Y A.tail (fun ε hε => by
    obtain ⟨j, hj⟩ := A.tail_small (ε / 2) (by constructive_linarith)
    exact ⟨j, by constructive_linarith⟩) hY

/-- Areas that all sit within b j of one number Y settle among themselves within 2·b j, when b shrinks. -/
theorem settle_of_shared_bound (A : Nat → Bracket α) (Y : Bracket α) (b : Nat → α)
    (hb : ∀ j m, j ≤ m → b m ≤ b j)
    (hY : ∀ j, A j ≤ add Y (ofRat (b j)) ∧ Y ≤ add (A j) (ofRat (b j))) (j m : Nat) (h : j ≤ m) :
    A j ≤ add (A m) (ofRat (2 * b j)) ∧ A m ≤ add (A j) (ofRat (2 * b j)) := by
  have hbm := hb j m h
  constructor
  · refine le_trans (hY j).1 (le_trans (add_le_add (hY m).2 (le_refl (ofRat (b j)))) ?_)
    intro n
    have := (A m).lo_le_hi n
    simp only [add, ofRat]; constructive_linarith
  · refine le_trans (hY m).1 (le_trans (add_le_add (hY j).2 (le_refl (ofRat (b m)))) ?_)
    intro n
    have := (A j).lo_le_hi n
    simp only [add, ofRat]; constructive_linarith

/-! ## First check: ∫₀^∞ e^(−t) dt = 1 -/

-- `inv_le_inv_of_le` (a bigger positive element has a smaller inverse) moved to `OrderedFieldFacts` (Dec 20, 2026).

/-- Past some point, twice a term of the series of c ≥ 0 is at most 1. -/
theorem expTerm_eventually_at_most_half (c : α) (hc : 0 ≤ c) :
    ∃ K, expStart c ≤ K ∧ ∀ N, K ≤ N → 2 * expTerm c N ≤ 1 := by
  have hhalf : ∀ j, expTerm c (j + 1 + expStart c) * 2 ≤ expTerm c (j + expStart c) := fun j => by
    have := expTerm_half hc (show expStart c ≤ j + expStart c by constructive_linarith)
    rw [show j + 1 + expStart c = (j + expStart c) + 1 by constructive_linarith]; exact this
  obtain ⟨j, hj⟩ := halving_to_zero (fun j => expTerm c (j + expStart c)) hhalf (1 / 2) (by constructive_linarith)
  refine ⟨j + expStart c, by constructive_linarith, fun N hN => ?_⟩
  have hdec : ∀ i, expTerm c (i + 1 + expStart c) ≤ expTerm c (i + expStart c) := fun i => by
    have := hhalf i; have := expTerm_nonneg hc (i + 1 + expStart c); constructive_linarith
  have := antitone_of_step (fun i => expTerm c (i + expStart c)) hdec (show j ≤ N - expStart c by constructive_linarith)
  simp only [show N - expStart c + expStart c = N by constructive_linarith] at this
  constructive_linarith

/-- Far enough along, the partial sums of e^(−x) (x ≥ 0) are at least 0, and times 1 + x at most 2: e^(−x) times
    e^x is 1, and e^x is at least 1 + x. -/
theorem expSum_neg_eventually_bounded (x : α) (hx : 0 ≤ x) :
    ∃ K, ∀ N, K ≤ N → 0 ≤ expSum (-x) N ∧ expSum (-x) N * (1 + x) ≤ 2 := by
  have hc : 0 ≤ size x + size (-x) := OrderedFieldFacts.add_nonneg (size_nonneg x) (size_nonneg (-x))
  obtain ⟨K, hK, hT⟩ := expTerm_eventually_at_most_half _ hc
  refine ⟨K, fun N hN => ?_⟩
  have hg := product_gap_le x (-x) (show expStart (size x + size (-x)) ≤ N by constructive_linarith)
  have ht := hT N hN
  have hz : x + -x = 0 := by constructive_linarith
  rw [hz] at hg
  have hs : 2 ≤ N := by have : 2 ≤ expStart (size x + size (-x)) := by simp only [expStart]; constructive_linarith
                        constructive_linarith
  have h1 : expSum (0 : α) N = 1 := by
    have := expSum_zero_succ (α := α) (N - 1); rw [show N - 1 + 1 = N by constructive_linarith] at this; exact this
  rw [h1] at hg
  have h2 : expSum x 2 = 1 + x := by
    rw [show expSum x 2 = 0 + expTerm x 0 + expTerm x 1 from rfl, expTerm_one_eq_self]
    show 0 + 1 + x = 1 + x; constructive_ring
  have hS : 1 + x ≤ expSum x N := h2 ▸ expSum_mono hx hs
  have hpos : 0 ≤ expSum (-x) N := by
    apply OrderedFieldFacts.le_of_lt_imp_false
    intro hneg
    have : 0 < expSum x N * -expSum (-x) N := yield_product_keeps_sign_above_zero .strict (show 0 < expSum x N by constructive_linarith)
      (show 0 < -expSum (-x) N by constructive_linarith)
    constructive_linarith
  refine ⟨hpos, ?_⟩
  have m := yield_product_monotone_in_one_input .weak .second hS hpos
  simp only [ProductInput.withFactor, Strictness.bound] at m
  constructive_linarith

/-- 0 ≤ e^(−x) ≤ 2/(1 + x) for every fraction x ≥ 0. -/
theorem exp_neg_between_zero_and_two_over (x : α) (hx : 0 ≤ x) :
    ofRat (0 : α) ≤ exp (-x) ∧ exp (-x) ≤ ofRat (2 * (1 + x)⁻¹) := by
  obtain ⟨K, hK⟩ := expSum_neg_eventually_bounded x hx
  have hp : (0 : α) < 1 + x := by constructive_linarith
  have hi := inv_nonneg_of_pos hp
  have e1 := OrderedFieldFacts.mul_inv_cancel (1 + x) (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  constructor
  · intro n
    obtain ⟨N0, hN0⟩ := expSum_holds_in_exp (-x) n
    have h := hN0 (max N0 K) (Nat.le_max_left _ _)
    have b := hK (max N0 K) (Nat.le_max_right _ _)
    show (0 : α) ≤ (exp (-x)).hi n
    exact OrderedFieldFacts.le_trans b.1 h.2
  · intro n
    obtain ⟨N0, hN0⟩ := expSum_holds_in_exp (-x) n
    have h := hN0 (max N0 K) (Nat.le_max_left _ _)
    have b := hK (max N0 K) (Nat.le_max_right _ _)
    have m := yield_product_monotone_in_one_input .weak .first b.2 hi
    simp only [ProductInput.withFactor, Strictness.bound] at m
    have a1 : expSum (-x) (max N0 K) * (1 + x) * (1 + x)⁻¹ = expSum (-x) (max N0 K) * ((1 + x) * (1 + x)⁻¹) := by
      constructive_linarith
    rw [a1, e1] at m
    show (exp (-x)).lo n ≤ 2 * (1 + x)⁻¹
    have := h.1
    constructive_linarith

/-- The bound 2/(1 + j) on e^(−j) at the j-th end. -/
def expNegTailBound (j : Nat) : α := 2 * (1 + (j : α))⁻¹

theorem expNegTailBound_nonneg (j : Nat) : (0 : α) ≤ expNegTailBound j := by
  have := inv_nonneg_of_pos (show (0 : α) < 1 + (j : α) by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := j); constructive_linarith)
  simp only [expNegTailBound]; constructive_linarith

theorem expNegTailBound_shrinks (j m : Nat) (h : j ≤ m) : expNegTailBound (α := α) m ≤ expNegTailBound j := by
  have hj := OrderedFieldFacts.natCast_nonneg (α := α) (a := j)
  have hjm : (j : α) ≤ (m : α) := OrderedFieldFacts.natCast_le_natCast_of_le h
  have := OrderedFieldFacts.inv_le_inv_of_le (show (0 : α) < 1 + (j : α) by constructive_linarith) (show 1 + (j : α) ≤ 1 + (m : α) by constructive_linarith)
  simp only [expNegTailBound]; constructive_linarith

theorem expNegTailBound_small (ε : α) (hε : 0 < ε) : ∃ j, 2 * expNegTailBound j ≤ ε := by
  obtain ⟨j, hj⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge (4 * ε⁻¹)
  refine ⟨j, ?_⟩
  have hjn := OrderedFieldFacts.natCast_nonneg (α := α) (a := j)
  have hp : (0 : α) < 1 + (j : α) := by constructive_linarith
  have hi := inv_nonneg_of_pos hp
  have e1 := OrderedFieldFacts.mul_inv_cancel (1 + (j : α)) (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have e2 := OrderedFieldFacts.mul_inv_cancel ε (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  -- 4 ≤ ε · (1 + j)
  have m1 := yield_product_monotone_in_one_input .weak .second hj (show 0 ≤ ε by constructive_linarith)
  simp only [ProductInput.withFactor, Strictness.bound] at m1
  have a1 : ε * (4 * ε⁻¹) = 4 * (ε * ε⁻¹) := by constructive_linarith
  rw [a1, e2] at m1
  have h4 : 4 ≤ ε * (1 + (j : α)) := by constructive_linarith
  have m2 := yield_product_monotone_in_one_input .weak .first h4 hi
  simp only [ProductInput.withFactor, Strictness.bound] at m2
  have a2 : ε * (1 + (j : α)) * (1 + (j : α))⁻¹ = ε * ((1 + (j : α)) * (1 + (j : α))⁻¹) := by constructive_linarith
  rw [a2, e1] at m2
  simp only [expNegTailBound]; constructive_linarith

/-- The area under e^(−t) from 0 out to the j-th end, j. -/
def expNegArea (j : Nat) : Bracket α :=
  (expNegCurve (j : α) OrderedFieldFacts.natCast_nonneg).area OrderedFieldFacts.natCast_nonneg

/-- Each area out to the j-th end is within 2/(1 + j) of 1. -/
theorem expNegArea_near_one (j : Nat) :
    expNegArea j ≤ add (ofRat (1 : α)) (ofRat (expNegTailBound j)) ∧
      ofRat (1 : α) ≤ add (expNegArea j) (ofRat (expNegTailBound j)) := by
  have hA := area_under_exp_neg_from_zero (j : α) OrderedFieldFacts.natCast_nonneg
  have hb := exp_neg_between_zero_and_two_over (j : α) OrderedFieldFacts.natCast_nonneg
  have h0 := expNegTailBound_nonneg (α := α) j
  constructor
  · refine le_trans hA.1 ?_
    intro n
    have := hb.1 n
    simp only [sub, add, neg, ofRat] at this ⊢
    constructive_linarith
  · refine le_trans ?_ (add_le_add hA.2 (le_refl _))
    intro n
    have := hb.2 n
    simp only [sub, add, neg, ofRat, expNegTailBound] at this ⊢
    constructive_linarith

/-- The areas under e^(−t) out to the ends 0, 1, 2, …, each settling within 4/(1 + j) of the later ones. -/
def expNegOutward : OutwardAreas α where
  area := expNegArea
  tail j := 2 * expNegTailBound j
  tail_nonneg j := by have := expNegTailBound_nonneg (α := α) j; constructive_linarith
  tail_small := expNegTailBound_small
  settle := settle_of_shared_bound expNegArea (ofRat (1 : α)) expNegTailBound expNegTailBound_shrinks expNegArea_near_one

/-- **∫₀^∞ e^(−t) dt = 1**, by **yield area to infinity equal by tail bound**. -/
theorem area_under_exp_neg_to_infinity : (expNegOutward (α := α)).toInfinity ≈ ofRat (1 : α) := by
  apply yield_area_to_infinity_equal_by_shrinking_bound_with_tail_bound
  intro j
  have h := expNegArea_near_one (α := α) j
  have h0 := expNegTailBound_nonneg (α := α) j
  constructor
  · refine le_trans h.1 (add_le_add (le_refl _) ?_)
    intro n; show expNegTailBound j ≤ 2 * expNegTailBound j; constructive_linarith
  · refine le_trans h.2 (add_le_add (le_refl _) ?_)
    intro n; show expNegTailBound j ≤ 2 * expNegTailBound j; constructive_linarith

end Generic

end Moves.Limits.ToInfinity
