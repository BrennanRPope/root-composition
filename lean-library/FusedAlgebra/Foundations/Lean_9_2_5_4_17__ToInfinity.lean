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
    have := diagonalPair_walk c i (a + 1) b (by rw [h]; congr 1; omega)
    show diagonalStep (diagonalPair (i + c)) = _
    rw [this]; simp only [diagonalStep]; congr 1

theorem diagonalPair_reaches_start : ∀ s, ∃ i, diagonalPair i = (s, 0)
  | 0 => ⟨0, rfl⟩
  | s + 1 => by
    obtain ⟨i, hi⟩ := diagonalPair_reaches_start s
    have := diagonalPair_walk s i 0 0 (by rw [hi]; congr 1; omega)
    refine ⟨i + s + 1, ?_⟩
    show diagonalStep (diagonalPair (i + s)) = _
    rw [this]; simp only [diagonalStep]; congr 1; omega

/-- Every pair of whole numbers is on the walk. -/
theorem diagonalPair_onto (a b : Nat) : ∃ i, diagonalPair i = (a, b) := by
  obtain ⟨i, hi⟩ := diagonalPair_reaches_start (a + b)
  exact ⟨i + b, by have := diagonalPair_walk b i a 0 hi; simpa using this⟩

/-! ## Areas out to farther and farther ends -/

/-- **Areas out to farther ends**: area j is the area out to the j-th end; past end j, every later area stays within
    tail j of it (both ways), and the tails get as small as you like. -/
structure OutwardAreas where
  area : Nat → Bracket
  tail : Nat → Rat
  tail_nonneg : ∀ j, 0 ≤ tail j
  tail_small : ∀ ε : Rat, 0 < ε → ∃ j, tail j ≤ ε
  settle : ∀ j m, j ≤ m → area j ≤ add (area m) (ofRat (tail j)) ∧ area m ≤ add (area j) (ofRat (tail j))

namespace OutwardAreas

/-- Lower cut i: walk to pair (j, n), take area j's lower cut at step n, less the tail. -/
def cutLo (A : OutwardAreas) (i : Nat) : Rat :=
  (A.area (diagonalPair i).1).lo (diagonalPair i).2 - A.tail (diagonalPair i).1

/-- Upper cut i: area j's upper cut at step n, plus the tail. -/
def cutHi (A : OutwardAreas) (i : Nat) : Rat :=
  (A.area (diagonalPair i).1).hi (diagonalPair i).2 + A.tail (diagonalPair i).1

/-- Any lower cut of area j less its tail sits under any upper cut of area j' plus its tail. -/
theorem pair_cuts_never_cross (A : OutwardAreas) (j n j' n' : Nat) :
    (A.area j).lo n - A.tail j ≤ (A.area j').hi n' + A.tail j' := by
  have l1 := (A.area j).lo_mono (Nat.le_max_left n n')
  have h1 := (A.area j').hi_anti (Nat.le_max_right n n')
  have t1 := A.tail_nonneg j
  have t2 := A.tail_nonneg j'
  rcases Nat.le_total j j' with h | h
  · have s := (A.settle j j' h).1 (max n n')
    simp only [add, ofRat] at s
    grind
  · have s := (A.settle j' j h).2 (max n n')
    simp only [add, ofRat] at s
    grind

theorem cuts_never_cross (A : OutwardAreas) (k i : Nat) : A.cutLo k ≤ A.cutHi i :=
  A.pair_cuts_never_cross _ _ _ _

theorem cuts_close (A : OutwardAreas) (ε : Rat) (hε : 0 < ε) : ∃ k, A.cutHi k - A.cutLo k ≤ ε := by
  obtain ⟨j, hj⟩ := A.tail_small (ε / 4) (by grind)
  obtain ⟨n, hn⟩ := (A.area j).narrows (ε / 2) (by grind)
  obtain ⟨i, hi⟩ := diagonalPair_onto j n
  refine ⟨i, ?_⟩
  simp only [cutLo, cutHi, hi]
  grind

/-- **The area out to infinity**, as a number: built from the cuts of every area, widened by its tail. -/
def toInfinity (A : OutwardAreas) : Bracket :=
  ofConsistentCuts A.cutLo A.cutHi A.cuts_never_cross A.cuts_close

end OutwardAreas

/-- **yield area to infinity equal by tail bound** (candidate): if a number Y is within tail j of the area out to the
    j-th end, for every j, then the area out to infinity is Y.
    Interface: takes outward areas A and a number Y with area j ≤ Y + tail j and Y ≤ area j + tail j for every j;
    returns A.toInfinity ≈ Y.
    Plain words: When the area out to each end is close to Y, and the leftover past that end is what keeps them
    apart, the whole area out to infinity is exactly Y.
    Formal: for A : OutwardAreas and Y : Bracket, (∀ j, A.area j ≤ Y + A.tail j ∧ Y ≤ A.area j + A.tail j) →
    A.toInfinity ≈ Y. Familiar name: an improper integral is the limit of the integrals out to X, as X → ∞.
    Mathlib: `MeasureTheory.intervalIntegral_tendsto_integral_Ioi` (Lebesgue, on ℝ). -/
theorem yield_area_to_infinity_equal_by_tail_bound (A : OutwardAreas) (Y : Bracket)
    (hY : ∀ j, A.area j ≤ add Y (ofRat (A.tail j)) ∧ Y ≤ add (A.area j) (ofRat (A.tail j))) :
    A.toInfinity ≈ Y := by
  constructor
  · intro n
    apply runMax_le
    intro i _
    show A.cutLo i ≤ Y.hi n
    simp only [OutwardAreas.cutLo]
    have l1 := (A.area (diagonalPair i).1).lo_mono (Nat.le_max_left (diagonalPair i).2 n)
    have h1 := Y.hi_anti (Nat.le_max_right (diagonalPair i).2 n)
    have s := (hY (diagonalPair i).1).1 (max (diagonalPair i).2 n)
    simp only [add, ofRat] at s
    grind
  · intro n
    apply le_runMin
    intro i _
    show Y.lo n ≤ A.cutHi i
    simp only [OutwardAreas.cutHi]
    have l1 := Y.lo_mono (Nat.le_max_right (diagonalPair i).2 n)
    have h1 := (A.area (diagonalPair i).1).hi_anti (Nat.le_max_left (diagonalPair i).2 n)
    have s := (hY (diagonalPair i).1).2 (max (diagonalPair i).2 n)
    simp only [add, ofRat] at s
    grind

/-- Areas that all sit within b j of one number Y settle among themselves within 2·b j, when b shrinks. -/
theorem settle_of_shared_bound (A : Nat → Bracket) (Y : Bracket) (b : Nat → Rat)
    (hb : ∀ j m, j ≤ m → b m ≤ b j)
    (hY : ∀ j, A j ≤ add Y (ofRat (b j)) ∧ Y ≤ add (A j) (ofRat (b j))) (j m : Nat) (h : j ≤ m) :
    A j ≤ add (A m) (ofRat (2 * b j)) ∧ A m ≤ add (A j) (ofRat (2 * b j)) := by
  have hbm := hb j m h
  constructor
  · refine le_trans (hY j).1 (le_trans (add_le_add (hY m).2 (le_refl (ofRat (b j)))) ?_)
    intro n
    have := (A m).lo_le_hi n
    simp only [add, ofRat]; grind
  · refine le_trans (hY m).1 (le_trans (add_le_add (hY j).2 (le_refl (ofRat (b m)))) ?_)
    intro n
    have := (A j).lo_le_hi n
    simp only [add, ofRat]; grind

/-! ## First check: ∫₀^∞ e^(−t) dt = 1 -/

/-- A bigger positive fraction has a smaller inverse. -/
theorem inv_le_inv_of_le {p q : Rat} (hp : 0 < p) (h : p ≤ q) : q⁻¹ ≤ p⁻¹ := by
  have hq : 0 < q := by grind
  have hpi := inv_nonneg_of_pos hp
  have hqi := inv_nonneg_of_pos hq
  have hw := yield_product_keeps_sign_above_zero .weak hqi hpi
  have m := yield_product_monotone_in_one_input .weak .first h hw
  simp only [ProductInput.withFactor] at m
  have ep := yield_equal_one_from_product_with_inverse .second p (by grind)
  have eq := yield_equal_one_from_product_with_inverse .second q (by grind)
  simp only [ProductInput.inverseProductIsOne] at ep eq
  have a1 : p * (q⁻¹ * p⁻¹) = q⁻¹ * (p * p⁻¹) := by grind
  have a2 : q * (q⁻¹ * p⁻¹) = (q * q⁻¹) * p⁻¹ := by grind
  rw [a1, ep] at m; rw [a2, eq] at m
  grind

/-- Past some point, twice a term of the series of c ≥ 0 is at most 1. -/
theorem expTerm_eventually_at_most_half (c : Rat) (hc : 0 ≤ c) :
    ∃ K, expStart c ≤ K ∧ ∀ N, K ≤ N → 2 * expTerm c N ≤ 1 := by
  have hhalf : ∀ j, expTerm c (j + 1 + expStart c) * 2 ≤ expTerm c (j + expStart c) := fun j => by
    have := expTerm_half hc (show expStart c ≤ j + expStart c by omega)
    rw [show j + 1 + expStart c = (j + expStart c) + 1 by omega]; exact this
  obtain ⟨j, hj⟩ := halving_to_zero (fun j => expTerm c (j + expStart c)) hhalf (1 / 2) (by decide +kernel)
  refine ⟨j + expStart c, by omega, fun N hN => ?_⟩
  have hdec : ∀ i, expTerm c (i + 1 + expStart c) ≤ expTerm c (i + expStart c) := fun i => by
    have := hhalf i; have := expTerm_nonneg hc (i + 1 + expStart c); grind
  have := antitone_of_step (fun i => expTerm c (i + expStart c)) hdec (show j ≤ N - expStart c by omega)
  simp only [show N - expStart c + expStart c = N by omega] at this
  grind

/-- Far enough along, the partial sums of e^(−x) (x ≥ 0) are at least 0, and times 1 + x at most 2: e^(−x) times
    e^x is 1, and e^x is at least 1 + x. -/
theorem expSum_neg_eventually_bounded (x : Rat) (hx : 0 ≤ x) :
    ∃ K, ∀ N, K ≤ N → 0 ≤ expSum (-x) N ∧ expSum (-x) N * (1 + x) ≤ 2 := by
  have hc : 0 ≤ size x + size (-x) := Rat.add_nonneg (size_nonneg x) (size_nonneg (-x))
  obtain ⟨K, hK, hT⟩ := expTerm_eventually_at_most_half _ hc
  refine ⟨K, fun N hN => ?_⟩
  have hg := product_gap_le x (-x) (show expStart (size x + size (-x)) ≤ N by omega)
  have ht := hT N hN
  have hz : x + -x = 0 := by grind
  rw [hz] at hg
  have hs : 2 ≤ N := by have : 2 ≤ expStart (size x + size (-x)) := by simp only [expStart]; omega
                        omega
  have h1 : expSum 0 N = 1 := by
    have := expSum_zero_succ (N - 1); rw [show N - 1 + 1 = N by omega] at this; exact this
  rw [h1] at hg
  have h2 : expSum x 2 = 1 + x := by simp [expSum, expTerm]; grind
  have hS : 1 + x ≤ expSum x N := h2 ▸ expSum_mono hx hs
  have hpos : 0 ≤ expSum (-x) N := by
    apply Rat.not_lt.mp
    intro hneg
    have := yield_product_keeps_sign_above_zero .strict (show 0 < expSum x N by grind)
      (show 0 < -expSum (-x) N by grind)
    grind
  refine ⟨hpos, ?_⟩
  have m := yield_product_monotone_in_one_input .weak .second hS hpos
  simp only [ProductInput.withFactor] at m
  grind

/-- 0 ≤ e^(−x) ≤ 2/(1 + x) for every fraction x ≥ 0. -/
theorem exp_neg_between_zero_and_two_over (x : Rat) (hx : 0 ≤ x) :
    ofRat 0 ≤ exp (-x) ∧ exp (-x) ≤ ofRat (2 * (1 + x)⁻¹) := by
  obtain ⟨K, hK⟩ := expSum_neg_eventually_bounded x hx
  have hp : (0 : Rat) < 1 + x := by grind
  have hi := inv_nonneg_of_pos hp
  have e1 := yield_equal_one_from_product_with_inverse .second (1 + x) (by grind)
  simp only [ProductInput.inverseProductIsOne] at e1
  constructor
  · intro n
    obtain ⟨N0, hN0⟩ := expSum_holds_in_exp (-x) n
    have h := hN0 (max N0 K) (Nat.le_max_left _ _)
    have b := hK (max N0 K) (Nat.le_max_right _ _)
    show (0 : Rat) ≤ (exp (-x)).hi n
    exact Rat.le_trans b.1 h.2
  · intro n
    obtain ⟨N0, hN0⟩ := expSum_holds_in_exp (-x) n
    have h := hN0 (max N0 K) (Nat.le_max_left _ _)
    have b := hK (max N0 K) (Nat.le_max_right _ _)
    have m := yield_product_monotone_in_one_input .weak .first b.2 hi
    simp only [ProductInput.withFactor] at m
    have a1 : expSum (-x) (max N0 K) * (1 + x) * (1 + x)⁻¹ = expSum (-x) (max N0 K) * ((1 + x) * (1 + x)⁻¹) := by
      grind
    rw [a1, e1] at m
    show (exp (-x)).lo n ≤ 2 * (1 + x)⁻¹
    have := h.1
    grind

/-- The bound 2/(1 + j) on e^(−j) at the j-th end. -/
def expNegTailBound (j : Nat) : Rat := 2 * (1 + (j : Rat))⁻¹

theorem expNegTailBound_nonneg (j : Nat) : 0 ≤ expNegTailBound j := by
  have := inv_nonneg_of_pos (show (0 : Rat) < 1 + (j : Rat) by have := Rat.natCast_nonneg (a := j); grind)
  simp only [expNegTailBound]; grind

theorem expNegTailBound_shrinks (j m : Nat) (h : j ≤ m) : expNegTailBound m ≤ expNegTailBound j := by
  have hj := Rat.natCast_nonneg (a := j)
  have hjm : (j : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr h
  have := inv_le_inv_of_le (show (0 : Rat) < 1 + (j : Rat) by grind) (show 1 + (j : Rat) ≤ 1 + (m : Rat) by grind)
  simp only [expNegTailBound]; grind

theorem expNegTailBound_small (ε : Rat) (hε : 0 < ε) : ∃ j, 2 * expNegTailBound j ≤ ε := by
  obtain ⟨j, hj⟩ := exists_nat_ge (4 * ε⁻¹)
  refine ⟨j, ?_⟩
  have hjn := Rat.natCast_nonneg (a := j)
  have hp : (0 : Rat) < 1 + (j : Rat) := by grind
  have hi := inv_nonneg_of_pos hp
  have e1 := yield_equal_one_from_product_with_inverse .second (1 + (j : Rat)) (by grind)
  have e2 := yield_equal_one_from_product_with_inverse .second ε (by grind)
  simp only [ProductInput.inverseProductIsOne] at e1 e2
  -- 4 ≤ ε · (1 + j)
  have m1 := yield_product_monotone_in_one_input .weak .second hj (show 0 ≤ ε by grind)
  simp only [ProductInput.withFactor] at m1
  have a1 : ε * (4 * ε⁻¹) = 4 * (ε * ε⁻¹) := by grind
  rw [a1, e2] at m1
  have h4 : 4 ≤ ε * (1 + (j : Rat)) := by grind
  have m2 := yield_product_monotone_in_one_input .weak .first h4 hi
  simp only [ProductInput.withFactor] at m2
  have a2 : ε * (1 + (j : Rat)) * (1 + (j : Rat))⁻¹ = ε * ((1 + (j : Rat)) * (1 + (j : Rat))⁻¹) := by grind
  rw [a2, e1] at m2
  simp only [expNegTailBound]; grind

/-- The area under e^(−t) from 0 out to the j-th end, j. -/
def expNegArea (j : Nat) : Bracket :=
  (expNegCurve (j : Rat) Rat.natCast_nonneg).area Rat.natCast_nonneg

/-- Each area out to the j-th end is within 2/(1 + j) of 1. -/
theorem expNegArea_near_one (j : Nat) :
    expNegArea j ≤ add (ofRat 1) (ofRat (expNegTailBound j)) ∧
      ofRat 1 ≤ add (expNegArea j) (ofRat (expNegTailBound j)) := by
  have hA := area_under_exp_neg_from_zero (j : Rat) Rat.natCast_nonneg
  have hb := exp_neg_between_zero_and_two_over (j : Rat) Rat.natCast_nonneg
  have h0 := expNegTailBound_nonneg j
  constructor
  · refine le_trans hA.1 ?_
    intro n
    have := hb.1 n
    simp only [sub, add, neg, ofRat] at this ⊢
    grind
  · refine le_trans ?_ (add_le_add hA.2 (le_refl _))
    intro n
    have := hb.2 n
    simp only [sub, add, neg, ofRat, expNegTailBound] at this ⊢
    grind

/-- The areas under e^(−t) out to the ends 0, 1, 2, …, each settling within 4/(1 + j) of the later ones. -/
def expNegOutward : OutwardAreas where
  area := expNegArea
  tail j := 2 * expNegTailBound j
  tail_nonneg j := by have := expNegTailBound_nonneg j; grind
  tail_small := expNegTailBound_small
  settle := settle_of_shared_bound expNegArea (ofRat 1) expNegTailBound expNegTailBound_shrinks expNegArea_near_one

/-- **∫₀^∞ e^(−t) dt = 1**, by **yield area to infinity equal by tail bound**. -/
theorem area_under_exp_neg_to_infinity : expNegOutward.toInfinity ≈ ofRat 1 := by
  apply yield_area_to_infinity_equal_by_tail_bound
  intro j
  have h := expNegArea_near_one j
  have h0 := expNegTailBound_nonneg j
  constructor
  · refine le_trans h.1 (add_le_add (le_refl _) ?_)
    intro n; show expNegTailBound j ≤ 2 * expNegTailBound j; grind
  · refine le_trans h.2 (add_le_add (le_refl _) ?_)
    intro n; show expNegTailBound j ≤ 2 * expNegTailBound j; grind

end Moves.Limits.ToInfinity
