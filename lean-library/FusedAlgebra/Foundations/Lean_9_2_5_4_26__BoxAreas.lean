import FusedAlgebra.Foundations.Lean_9_2_5_4_25__NegativePowers
import FusedAlgebra.Foundations.Lean_9_2_5_4_23__GammaSameFraction


/-!
# Box areas: the area under number heights (page 9.2.5.4.26)

Brennan, Dec 14, 2026: "Yes, build those" (negative powers, then Γ written as an integral over t). The t-form of Γ
has heights that are numbers (brackets), not fractions, so the left sums of page 9.2.5.4.14 can't see them. Here the
area is set by honest boxes: a **floor** on a piece [x, y] is a fraction at or below every height there, a
**ceiling** one at or above. The merge (`yield_lower_box_sum_at_most_upper_box_sum`) says any floor sum is at most
any ceiling sum, however the two cut [a, b]. When the halving grids' floor and ceiling sums close in, they pin one
number, the area (`BoxHeights.area`); any honest floor sum is below it, any ceiling sum above, and the squeeze move
(`yield_equal_area_of_box_heights_by_squeeze`) reads it off. Same heights, same area.

Heights that are a rising number times a falling one, both at or above 0 (`RisingFalling`), always close in: the
floor and ceiling sums differ by at most 2·(top rise)(top fall) plus the cuts' slack, and both go to 0 together. Γ's
t-height t^(s−1)·e^(−t) on [α, β] with α > 0 is of this kind. Check: the flat height 1 on [0, 1] has area 1.

Known math: this is the Darboux integral (lower and upper sums, common refinement), and monotone times monotone is
integrable. Mathlib: `MeasureTheory.integral`, `intervalIntegral`, `MonotoneOn.intervalIntegrable`. Ours: on brackets
of fractions in core Lean, no `sorry`.
-/

namespace Moves.Limits.BoxAreas

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.ToInfinity
open Moves.Limits.NumberCurves Moves.Limits.NumberCurveRules Moves.Limits.NegativePowers CircleOp.E Moves
/-- **Heights on [a, b]**: a number at each point of [a, b] (over any ordered type with a subtraction and a zero). -/
abbrev Heights {α : Type} [Sub α] [Zero α] [LE α] [LT α] (a b : α) := (t : α) → a ≤ t ∧ t ≤ b → Bracket α

variable {a b : Rat}

/-- **A floor on a box.** Layman's: h is never above the heights anywhere on [x, y].
    Formal: ofRat h ≤ H t for every t in [x, y] ∩ [a, b]. -/
def IsFloorOn (H : Heights a b) (x y h : Rat) : Prop :=
  ∀ t (ht : a ≤ t ∧ t ≤ b), x ≤ t → t ≤ y → ofRat h ≤ H t ht

/-- **A ceiling on a box.** Layman's: h is never below the heights anywhere on [x, y]. -/
def IsCeilingOn (H : Heights a b) (x y h : Rat) : Prop :=
  ∀ t (ht : a ≤ t ∧ t ≤ b), x ≤ t → t ≤ y → H t ht ≤ ofRat h

/-- A fraction under a number and another over it: the first is at most the second. -/
theorem le_of_ofRat_between {x : Bracket Rat} {p q : Rat} (hp : ofRat p ≤ x) (hq : x ≤ ofRat q) : p ≤ q := by
  by_cases h : p ≤ q
  · exact h
  · exfalso
    obtain ⟨n, hn⟩ := x.narrows ((p - q) / 2) (by grind)
    have h1 : p ≤ x.hi n := hp n
    have h2 : x.lo n ≤ q := hq n
    grind

/-- A floor on one box is at most a ceiling on any box that touches it. -/
theorem floor_le_ceiling_of_touching {H : Heights a b} {x y h x' y' h' : Rat}
    (hf : IsFloorOn H x y h) (hc : IsCeilingOn H x' y' h') (ha : a ≤ x) (ha' : a ≤ x') (hy : y ≤ b) (hy' : y' ≤ b)
    (h1 : x ≤ y) (h2 : x' ≤ y') (h3 : x ≤ y') (h4 : x' ≤ y) : h ≤ h' := by
  rcases Rat.le_total (a := x) (b := x') with hxx | hxx
  · exact le_of_ofRat_between (hf x' ⟨ha', by grind⟩ hxx h4) (hc x' ⟨ha', by grind⟩ Rat.le_refl h2)
  · exact le_of_ofRat_between (hf x ⟨ha, by grind⟩ Rat.le_refl h1) (hc x ⟨ha, by grind⟩ hxx h3)

/-! ## Cutting into boxes -/

/-- **Box sum of pieces.** A piece (p, x, y, h) runs from the previous end s to p, lies in the box [x, y] and has height
    h; the sum adds h · (p − s). -/
def pieceSum : Rat → List (Rat × Rat × Rat × Rat) → Rat
  | _, [] => 0
  | s, (p, _, _, h) :: rest => h * (p - s) + pieceSum p rest

/-- Where the pieces end. -/
def pieceEnd : Rat → List (Rat × Rat × Rat × Rat) → Rat
  | s, [] => s
  | _, (p, _, _, _) :: rest => pieceEnd p rest

/-- Pieces in order from s, each inside its box, each box inside [a, b], each height passing the test P on its box. -/
def Pieces (a b : Rat) (P : Rat → Rat → Rat → Prop) : Rat → List (Rat × Rat × Rat × Rat) → Prop
  | _, [] => True
  | s, (p, x, y, h) :: rest => a ≤ x ∧ x ≤ s ∧ s ≤ p ∧ p ≤ y ∧ y ≤ b ∧ P x y h ∧ Pieces a b P p rest

theorem le_pieceEnd {P : Rat → Rat → Rat → Prop} : ∀ (L : List (Rat × Rat × Rat × Rat)) (s : Rat),
    Pieces a b P s L → s ≤ pieceEnd s L
  | [], s, _ => by simp only [pieceEnd]; exact Rat.le_refl
  | (p, x, y, h) :: rest, s, hL => by
    simp only [Pieces] at hL
    have := le_pieceEnd rest p hL.2.2.2.2.2.2
    simp only [pieceEnd]; grind

/-- Pieces that end where they start have box sum 0. -/
theorem pieceSum_flat {P : Rat → Rat → Rat → Prop} : ∀ (L : List (Rat × Rat × Rat × Rat)) (s : Rat),
    Pieces a b P s L → pieceEnd s L = s → pieceSum s L = 0
  | [], s, _, _ => by simp only [pieceSum]
  | (p, x, y, h) :: rest, s, hL, he => by
    simp only [Pieces] at hL
    simp only [pieceEnd] at he
    have hp := le_pieceEnd rest p hL.2.2.2.2.2.2
    have hps : p = s := by grind
    subst hps
    have := pieceSum_flat rest p hL.2.2.2.2.2.2 he
    simp only [pieceSum]; grind

/-- The two-list walk behind `yield_lower_box_sum_at_most_upper_box_sum`. -/
theorem floor_sum_le_ceiling_sum (H : Heights a b) : ∀ (N : Nat) (L U : List (Rat × Rat × Rat × Rat)) (s : Rat),
    L.length + U.length ≤ N → Pieces a b (IsFloorOn H) s L → Pieces a b (IsCeilingOn H) s U →
    pieceEnd s L = pieceEnd s U → pieceSum s L ≤ pieceSum s U := by
  intro N
  induction N with
  | zero =>
    intro L U s hN _ _ _
    cases L with
    | nil => cases U with
      | nil => simp only [pieceSum]; exact Rat.le_refl
      | cons _ _ => simp at hN
    | cons _ _ => simp at hN
  | succ N ih =>
    intro L U s hN hL hU he
    cases L with
    | nil =>
      have := pieceSum_flat U s hU (by simp only [pieceEnd] at he; exact he.symm)
      simp only [pieceSum]; grind
    | cons lp L' =>
      cases U with
      | nil =>
        have := pieceSum_flat (lp :: L') s hL (by simp only [pieceEnd] at he; exact he)
        simp only [pieceSum] at this ⊢; grind
      | cons up U' =>
        obtain ⟨p, x, y, h⟩ := lp
        obtain ⟨r, x', y', h'⟩ := up
        have hL0 := hL
        have hU0 := hU
        simp only [Pieces] at hL hU
        obtain ⟨ha, hxs, hsp, hpy, hyb, hf, hL'⟩ := hL
        obtain ⟨ha', hxs', hsr, hry, hyb', hc, hU'⟩ := hU
        simp only [pieceEnd] at he
        simp only [List.length_cons] at hN
        rcases Rat.le_total (a := p) (b := r) with hpr | hrp
        · have hh := floor_le_ceiling_of_touching hf hc ha ha' hyb hyb' (by grind) (by grind) (by grind) (by grind)
          have m := yield_product_monotone_in_one_input .weak .first hh (show 0 ≤ p - s by grind)
          simp only [ProductInput.withFactor] at m
          have m' : h * (p - s) ≤ h' * (p - s) := m
          have hU2 : Pieces a b (IsCeilingOn H) p ((r, x', y', h') :: U') := by
            simp only [Pieces]; exact ⟨ha', by grind, hpr, hry, hyb', hc, hU'⟩
          have := ih L' ((r, x', y', h') :: U') p (by simp only [List.length_cons]; constructive_linarith) hL' hU2
            (by simp only [pieceEnd]; exact he)
          simp only [pieceSum] at this ⊢
          grind
        · have hh := floor_le_ceiling_of_touching hf hc ha ha' hyb hyb' (by grind) (by grind) (by grind) (by grind)
          have m := yield_product_monotone_in_one_input .weak .first hh (show 0 ≤ r - s by grind)
          simp only [ProductInput.withFactor] at m
          have m' : h * (r - s) ≤ h' * (r - s) := m
          have hL2 : Pieces a b (IsFloorOn H) r ((p, x, y, h) :: L') := by
            simp only [Pieces]; exact ⟨ha, by grind, hrp, hpy, hyb, hf, hL'⟩
          have := ih ((p, x, y, h) :: L') U' r (by simp only [List.length_cons]; constructive_linarith) hL2 hU'
            (by simp only [pieceEnd]; exact he)
          simp only [pieceSum] at this ⊢
          grind

/-- **yield lower box sum at most upper box sum** (candidate move, query level).

    Layman's: cut [a, b] into boxes one way and put under each box a height that is never above the curve there; cut it
    any other way and put over each box a height that is never below the curve. The first total area is at most the
    second, however the two cuttings sit against each other.

    Formal: for pieces L (floors) and U (ceilings) of the heights H that start at the same point and end at the same
    point, pieceSum L ≤ pieceSum U. Proof: walk both lists from the left; cut the longer first box where the shorter
    one ends (the area is the same), compare the two first boxes (they touch, so floor ≤ ceiling), and go on.
    Familiar name: every lower Darboux sum is at most every upper Darboux sum (common refinement). Mathlib: no single
    lemma; `MeasureTheory` builds the integral another way.
    Standard terms: lower and upper Darboux sums (analysis; Mathlib `BoxIntegral`); left and right Riemann sums, interval bounds (numerical computing).
    Was: yield floor box sum at most ceiling box sum (naming pass, Dec 14, 2026: "All of them"). -/
theorem yield_lower_box_sum_at_most_upper_box_sum (H : Heights a b) {L U : List (Rat × Rat × Rat × Rat)} {s : Rat}
    (hL : Pieces a b (IsFloorOn H) s L) (hU : Pieces a b (IsCeilingOn H) s U) (he : pieceEnd s L = pieceEnd s U) :
    pieceSum s L ≤ pieceSum s U :=
  floor_sum_le_ceiling_sum H _ L U s (Nat.le_refl _) hL hU he

/-! ## Even grids -/

-- `rsum_front`: same statement as `CircleOp.E.rsum_shift`, kept there (one proof per fact, Dec 17, 2026).

theorem boxPoint_succ (a b : Rat) (n i : Nat) : boxPoint a b n (i + 1) = boxPoint a b n i + boxWidth a b n := by
  simp only [boxPoint]; push_cast; grind

theorem boxPoint_zero (a b : Rat) (n : Nat) : boxPoint a b n 0 = a := by simp only [boxPoint]; push_cast; grind

theorem boxPoint_count (a b : Rat) (n : Nat) : boxPoint a b n (boxCount n) = b := by
  have := boxWidth_mul_count a b n; simp only [boxPoint]; grind

theorem boxPoint_mono {a b : Rat} (hab : a ≤ b) (n : Nat) {i j : Nat} (h : i ≤ j) : boxPoint a b n i ≤ boxPoint a b n j := by
  have hw := boxWidth_nonneg hab n
  have hij : (i : Rat) ≤ (j : Rat) := by exact_mod_cast h
  have m := yield_product_monotone_in_one_input .weak .first hij hw
  simp only [ProductInput.withFactor] at m
  have m' : (i : Rat) * boxWidth a b n ≤ (j : Rat) * boxWidth a b n := m
  simp only [boxPoint]; grind

theorem boxPoint_in {a b : Rat} (hab : a ≤ b) (n : Nat) {i : Nat} (h : i ≤ boxCount n) :
    a ≤ boxPoint a b n i ∧ boxPoint a b n i ≤ b := by
  have h0 := boxPoint_mono hab n (Nat.zero_le i)
  have h1 := boxPoint_mono hab n h
  rw [boxPoint_zero] at h0; rw [boxPoint_count] at h1
  exact ⟨h0, h1⟩

/-- The grid's pieces from point i, c boxes, with heights h on each box. -/
def gridPieces (a b : Rat) (n : Nat) (h : Rat → Rat → Rat) : Nat → Nat → List (Rat × Rat × Rat × Rat)
  | _, 0 => []
  | i, c + 1 => (boxPoint a b n (i + 1), boxPoint a b n i, boxPoint a b n (i + 1),
      h (boxPoint a b n i) (boxPoint a b n (i + 1))) :: gridPieces a b n h (i + 1) c

/-- **Grid sum**: the box sum over the 2ⁿ even boxes, with heights h on each box. -/
def gridSum (a b : Rat) (h : Rat → Rat → Rat) (n : Nat) : Rat :=
  rsum (fun k => h (boxPoint a b n k) (boxPoint a b n (k + 1)) * boxWidth a b n) (boxCount n)

theorem gridPieces_end (a b : Rat) (n : Nat) (h : Rat → Rat → Rat) :
    ∀ c i, pieceEnd (boxPoint a b n i) (gridPieces a b n h i c) = boxPoint a b n (i + c)
  | 0, i => by simp only [gridPieces, pieceEnd, Nat.add_zero]
  | c + 1, i => by
    simp only [gridPieces, pieceEnd]; rw [gridPieces_end a b n h c (i + 1)]
    rw [show i + 1 + c = i + (c + 1) by constructive_linarith]

theorem gridPieces_sum (a b : Rat) (n : Nat) (h : Rat → Rat → Rat) :
    ∀ c i, pieceSum (boxPoint a b n i) (gridPieces a b n h i c) =
      rsum (fun k => h (boxPoint a b n (i + k)) (boxPoint a b n (i + k + 1)) * boxWidth a b n) c
  | 0, i => by simp only [gridPieces, pieceSum, rsum]
  | c + 1, i => by
    simp only [gridPieces, pieceSum]
    rw [gridPieces_sum a b n h c (i + 1), CircleOp.E.rsum_shift, boxPoint_succ a b n i]
    have e : ∀ k, i + 1 + k = i + (k + 1) := fun k => by constructive_linarith
    simp only [e, Nat.add_zero]
    grind

theorem gridPieces_ok {a b : Rat} (hab : a ≤ b) (n : Nat) (h : Rat → Rat → Rat) (P : Rat → Rat → Rat → Prop)
    (hP : ∀ k, k < boxCount n → P (boxPoint a b n k) (boxPoint a b n (k + 1)) (h (boxPoint a b n k) (boxPoint a b n (k + 1)))) :
    ∀ c i, i + c ≤ boxCount n → Pieces a b P (boxPoint a b n i) (gridPieces a b n h i c)
  | 0, i, _ => by simp only [gridPieces, Pieces]
  | c + 1, i, hc => by
    simp only [gridPieces, Pieces]
    have h1 := boxPoint_in hab n (show i ≤ boxCount n by constructive_linarith)
    have h2 := boxPoint_in hab n (show i + 1 ≤ boxCount n by constructive_linarith)
    have h3 := boxPoint_mono hab n (show i ≤ i + 1 by constructive_linarith)
    exact ⟨h1.1, Rat.le_refl, h3, Rat.le_refl, h2.2, hP i (by constructive_linarith), gridPieces_ok hab n h P hP c (i + 1) (by constructive_linarith)⟩

theorem gridSum_eq_pieceSum (a b : Rat) (h : Rat → Rat → Rat) (n : Nat) :
    gridSum a b h n = pieceSum a (gridPieces a b n h 0 (boxCount n)) := by
  have := gridPieces_sum a b n h (boxCount n) 0
  rw [boxPoint_zero] at this
  rw [this]; unfold gridSum; simp only [Nat.zero_add]

theorem gridPieces_end' (a b : Rat) (h : Rat → Rat → Rat) (n : Nat) :
    pieceEnd a (gridPieces a b n h 0 (boxCount n)) = b := by
  have := gridPieces_end a b n h (boxCount n) 0
  rw [boxPoint_zero, Nat.zero_add, boxPoint_count] at this; exact this

theorem gridPieces_ok' {a b : Rat} (hab : a ≤ b) (n : Nat) (h : Rat → Rat → Rat) (P : Rat → Rat → Rat → Prop)
    (hP : ∀ x y, a ≤ x → x ≤ y → y ≤ b → P x y (h x y)) :
    Pieces a b P a (gridPieces a b n h 0 (boxCount n)) := by
  have := gridPieces_ok hab n h P (fun k hk => by
    have h1 := boxPoint_in hab n (show k ≤ boxCount n by constructive_linarith)
    have h2 := boxPoint_in hab n (show k + 1 ≤ boxCount n by constructive_linarith)
    exact hP _ _ h1.1 (boxPoint_mono hab n (by constructive_linarith)) h2.2) (boxCount n) 0 (by constructive_linarith)
  rw [boxPoint_zero] at this; exact this

/-! ## Heights with floors and ceilings, and their area -/

/-- **Box heights on [a, b].** Layman's: a curve whose heights are numbers, together with a rule that gives, for any box
    and any precision, a fraction under the curve on that box and a fraction over it; on fine enough even grids the
    two box sums close in.

    Formal: heights H on [a, b]; floor m x y is a floor and ceiling m x y a ceiling of H on [x, y]; for each ε > 0, from
    some grid on, some precision brings the grid's ceiling sum within ε of its floor sum. Familiar name: a Darboux
    integrable function, with the lower and upper sums computed from fractions. -/
structure BoxHeights (a b : Rat) where
  le : a ≤ b
  height : Heights a b
  floor : Nat → Rat → Rat → Rat
  ceiling : Nat → Rat → Rat → Rat
  floor_ok : ∀ m x y, a ≤ x → x ≤ y → y ≤ b → IsFloorOn height x y (floor m x y)
  ceiling_ok : ∀ m x y, a ≤ x → x ≤ y → y ≤ b → IsCeilingOn height x y (ceiling m x y)
  closes : ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → ∃ m, gridSum a b (ceiling m) n - gridSum a b (floor m) n ≤ ε

namespace BoxHeights

variable (B : BoxHeights a b)

/-- Floor cut i: walk to pair (n, m), take the floor sum on grid n at precision m. -/
def cutLo (i : Nat) : Rat := gridSum a b (B.floor (diagonalPair i).2) (diagonalPair i).1

/-- Ceiling cut i. -/
def cutHi (i : Nat) : Rat := gridSum a b (B.ceiling (diagonalPair i).2) (diagonalPair i).1

theorem floor_sum_le_grid_ceiling {L : List (Rat × Rat × Rat × Rat)} (hL : Pieces a b (IsFloorOn B.height) a L)
    (he : pieceEnd a L = b) (n m : Nat) : pieceSum a L ≤ gridSum a b (B.ceiling m) n := by
  rw [gridSum_eq_pieceSum]
  exact yield_lower_box_sum_at_most_upper_box_sum B.height hL
    (gridPieces_ok' B.le n _ _ (fun x y h1 h2 h3 => B.ceiling_ok m x y h1 h2 h3)) (by rw [he, gridPieces_end'])

theorem grid_floor_le_ceiling_sum {U : List (Rat × Rat × Rat × Rat)} (hU : Pieces a b (IsCeilingOn B.height) a U)
    (he : pieceEnd a U = b) (n m : Nat) : gridSum a b (B.floor m) n ≤ pieceSum a U := by
  rw [gridSum_eq_pieceSum]
  exact yield_lower_box_sum_at_most_upper_box_sum B.height
    (gridPieces_ok' B.le n _ _ (fun x y h1 h2 h3 => B.floor_ok m x y h1 h2 h3)) hU (by rw [he, gridPieces_end'])

theorem grid_floor_le_grid_ceiling (n m n' m' : Nat) : gridSum a b (B.floor m) n ≤ gridSum a b (B.ceiling m') n' := by
  have := B.grid_floor_le_ceiling_sum (gridPieces_ok' B.le n' _ _ (fun x y h1 h2 h3 => B.ceiling_ok m' x y h1 h2 h3))
    (gridPieces_end' a b _ n') n m
  rw [← gridSum_eq_pieceSum] at this; exact this

/-- **The area under box heights.** Layman's: the number that the floor sums and the ceiling sums close in on.
    Formal: `ofConsistentCuts` over every pair (grid, precision), walked along the diagonals. -/
def area : Bracket Rat :=
  ofConsistentCuts B.cutLo B.cutHi (fun k j => B.grid_floor_le_grid_ceiling _ _ _ _)
    (fun ε hε => by
      obtain ⟨N, hN⟩ := B.closes ε hε
      obtain ⟨m, hm⟩ := hN N (Nat.le_refl N)
      obtain ⟨i, hi⟩ := diagonalPair_onto N m
      exact ⟨i, by unfold cutHi cutLo; rw [hi]; exact hm⟩)

/-- Any floor sum, over any cutting of [a, b], is under the area. -/
theorem floor_sum_le_area {L : List (Rat × Rat × Rat × Rat)} (hL : Pieces a b (IsFloorOn B.height) a L)
    (he : pieceEnd a L = b) : ofRat (pieceSum a L) ≤ B.area := fun n =>
  le_runMin B.cutHi n (fun _ _ => B.floor_sum_le_grid_ceiling hL he _ _)

/-- Any ceiling sum, over any cutting of [a, b], is over the area. -/
theorem area_le_ceiling_sum {U : List (Rat × Rat × Rat × Rat)} (hU : Pieces a b (IsCeilingOn B.height) a U)
    (he : pieceEnd a U = b) : B.area ≤ ofRat (pieceSum a U) := fun n =>
  runMax_le B.cutLo n (fun _ _ => B.grid_floor_le_ceiling_sum hU he _ _)

/-- **yield equal area of box heights by squeeze** (candidate move, query level).

    Layman's: a number that sits over every floor sum and under every ceiling sum on the even grids is the area.

    Formal: if ofRat (floor sum on grid n at precision m) ≤ Y ≤ ofRat (ceiling sum) for every n and m, then
    B.area ≈ Y. Nothing more is needed: the area's cuts are those sums. Familiar name: the squeeze (sandwich) rule for
    the Darboux integral. Mathlib: `le_antisymm` with `intervalIntegral` bounds. -/
theorem yield_equal_area_of_box_heights_by_squeeze (Y : Bracket Rat)
    (h : ∀ n m, ofRat (gridSum a b (B.floor m) n) ≤ Y ∧ Y ≤ ofRat (gridSum a b (B.ceiling m) n)) : B.area ≈ Y :=
  ⟨fun n => runMax_le B.cutLo n (fun _ _ => (h _ _).1 n), fun n => le_runMin B.cutHi n (fun _ _ => (h _ _).2 n)⟩

/-- **Same heights, same area**: two ways of giving floors and ceilings to the same heights give one area. -/
theorem area_equal_of_same_heights (B B' : BoxHeights a b) (hH : ∀ t ht, B.height t ht ≈ B'.height t ht) :
    B.area ≈ B'.area := by
  apply Bracket.equal_symm
  apply B'.yield_equal_area_of_box_heights_by_squeeze B.area
  intro n m
  constructor
  · rw [gridSum_eq_pieceSum]
    exact B.floor_sum_le_area (gridPieces_ok' B.le n _ _ (fun x y h1 h2 h3 t ht ht1 ht2 =>
      Bracket.le_trans (B'.floor_ok m x y h1 h2 h3 t ht ht1 ht2) (hH t ht).2)) (gridPieces_end' a b _ n)
  · rw [gridSum_eq_pieceSum]
    exact B.area_le_ceiling_sum (gridPieces_ok' B.le n _ _ (fun x y h1 h2 h3 t ht ht1 ht2 =>
      Bracket.le_trans (hH t ht).1 (B'.ceiling_ok m x y h1 h2 h3 t ht ht1 ht2))) (gridPieces_end' a b _ n)

end BoxHeights

/-! ## Rising times falling -/

theorem lo_le_hi_of_le {x y : Bracket Rat} (h : x ≤ y) (m n : Nat) : x.lo m ≤ y.hi n :=
  Rat.le_trans (x.lo_mono (Nat.le_max_left m n)) (Rat.le_trans (h (max m n)) (y.hi_anti (Nat.le_max_right m n)))

/-- **Products keep order** for numbers at least 0: x ≤ x' and y ≤ y' give x·y ≤ x'·y'. Mathlib: `mul_le_mul`. -/
theorem bracket_mul_le_mul_of_nonneg {x x' y y' : Bracket Rat} (hx0 : ofRat (0 : Rat) ≤ x) (hy0 : ofRat (0 : Rat) ≤ y) (hx : x ≤ x') (hy : y ≤ y') :
    mul x y ≤ mul x' y' := by
  apply le_of_points_with_slack
  intro n ε hε
  have a1 : (0 : Rat) ≤ x.hi n := hx0 n
  have a2 : (0 : Rat) ≤ y.hi n := hy0 n
  have a3 : (0 : Rat) ≤ x'.hi n := Bracket.le_trans hx0 hx n
  have a4 : (0 : Rat) ≤ y'.hi n := Bracket.le_trans hy0 hy n
  have a5 : x.lo n ≤ x'.hi n := hx n
  have a6 : y.lo n ≤ y'.hi n := hy n
  have a7 := x.lo_le_hi n
  have a8 := y.lo_le_hi n
  have p1 : max (x.lo n) 0 ≤ x'.hi n := by grind
  have p2 : max (y.lo n) 0 ≤ y'.hi n := by grind
  have m1 := yield_product_monotone_in_one_input .weak .first p1 (show 0 ≤ max (y.lo n) 0 by grind)
  have m2 := yield_product_monotone_in_one_input .weak .second p2 a3
  simp only [ProductInput.withFactor] at m1 m2
  have m1' : max (x.lo n) 0 * max (y.lo n) 0 ≤ x'.hi n * max (y.lo n) 0 := m1
  have m2' : x'.hi n * max (y.lo n) 0 ≤ x'.hi n * y'.hi n := m2
  refine ⟨_, _, mul_holds (p := max (x.lo n) 0) (q := max (y.lo n) 0) ⟨by grind, by grind⟩ ⟨by grind, by grind⟩,
    mul_holds (p := x'.hi n) (q := y'.hi n) ⟨x'.lo_le_hi n, Rat.le_refl⟩ ⟨y'.lo_le_hi n, Rat.le_refl⟩, by grind⟩

/-- A number's lower cut at a point of [a, b], as a fraction-valued rule on all fractions (0 off [a, b]). -/
def loAt (F : Heights a b) (m : Nat) (x : Rat) : Rat := if h : a ≤ x ∧ x ≤ b then (F x h).lo m else 0

/-- A number's upper cut at a point of [a, b] (0 off [a, b]). -/
def hiAt (F : Heights a b) (m : Nat) (x : Rat) : Rat := if h : a ≤ x ∧ x ≤ b then (F x h).hi m else 0

theorem loAt_of {F : Heights a b} {m : Nat} {x : Rat} (h : a ≤ x ∧ x ≤ b) : loAt F m x = (F x h).lo m := by
  unfold loAt; rw [dite_eq_left h]

theorem hiAt_of {F : Heights a b} {m : Nat} {x : Rat} (h : a ≤ x ∧ x ≤ b) : hiAt F m x = (F x h).hi m := by
  unfold hiAt; rw [dite_eq_left h]

theorem gap_eventually (F : Heights a b) {δ : Rat} (hδ : 0 < δ) (x : Rat) :
    ∃ m0, ∀ m, m0 ≤ m → hiAt F m x - loAt F m x ≤ δ := by
  by_cases h : a ≤ x ∧ x ≤ b
  · obtain ⟨m0, hm0⟩ := (F x h).narrows δ hδ
    exact ⟨m0, fun m hm => by rw [hiAt_of h, loAt_of h]; exact Rat.le_trans (gap_anti _ hm) hm0⟩
  · exact ⟨0, fun m _ => by unfold hiAt loAt; rw [dite_eq_right h, dite_eq_right h]; grind⟩

/-- Finitely many rules that each settle below δ all settle below δ from one step on. -/
theorem eventually_all (g : Nat → Nat → Rat) (δ : Rat) (h : ∀ k, ∃ m0, ∀ m, m0 ≤ m → g k m ≤ δ) :
    ∀ N, ∃ M, ∀ m, M ≤ m → ∀ k, k ≤ N → g k m ≤ δ
  | 0 => by
    obtain ⟨m0, hm0⟩ := h 0
    exact ⟨m0, fun m hm k hk => by have : k = 0 := by constructive_linarith
                                   subst this; exact hm0 m hm⟩
  | N + 1 => by
    obtain ⟨M, hM⟩ := eventually_all g δ h N
    obtain ⟨m0, hm0⟩ := h (N + 1)
    exact ⟨max M m0, fun m hm k hk => by
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · exact hM m (by omega) k (by omega)
      · have : k = N + 1 := by constructive_linarith
        subst this; exact hm0 m (by omega)⟩

/-- **The rising-falling telescope.** For A rising across each step (A k ≤ A' (k+1)) and B falling across each step
    (B (k+1) ≤ B' k), with A' within δ of A and B' within δ of B, Σ_{k<N} (A'(k+1) B'(k) − A(k) B(k+1)) is at most
    2αβ + N δ (α + β), where α bounds A and β bounds B'. The sum telescopes: what is left is the two ends and the N
    slips of size δ. -/
theorem rising_falling_telescope (A A' B B' : Nat → Rat) (N : Nat) {α β δ : Rat} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA0 : ∀ k, k ≤ N → 0 ≤ A k) (hAle : ∀ k, k ≤ N → A k ≤ α) (hAA : ∀ k, k < N → A k ≤ A' (k + 1))
    (hAd : ∀ k, k ≤ N → A' k - A k ≤ δ)
    (hB0 : ∀ k, k ≤ N → 0 ≤ B k) (hBB' : ∀ k, k ≤ N → B k ≤ B' k) (hBle : ∀ k, k ≤ N → B' k ≤ β)
    (hBB : ∀ k, k < N → B (k + 1) ≤ B' k) (hBd : ∀ k, k ≤ N → B' k - B k ≤ δ) :
    rsum (fun k => A' (k + 1) * B' k - A k * B (k + 1)) N ≤ 2 * (α * β) + (N : Rat) * (δ * (α + β)) := by
  let g : Nat → Rat := fun k => β * A k - α * B k + (k : Rat) * (δ * (α + β))
  have step : ∀ k, k < N → A' (k + 1) * B' k - A k * B (k + 1) ≤ g (k + 1) - g k := by
    intro k hk
    have e1 := hAA k hk
    have e2 := hBB k hk
    have t1 := yield_product_monotone_in_one_input .weak .second (hBle k (by constructive_linarith)) (show 0 ≤ A' (k + 1) - A k by grind)
    have t2 := yield_product_monotone_in_one_input .weak .first (hAle k (by constructive_linarith)) (show 0 ≤ B' k - B (k + 1) by grind)
    have t3 := yield_product_monotone_in_one_input .weak .second (hAd (k + 1) (by constructive_linarith)) hβ
    have t4 := yield_product_monotone_in_one_input .weak .second (hBd k (by constructive_linarith)) hα
    simp only [ProductInput.withFactor] at t1 t2 t3 t4
    have t1' : (A' (k + 1) - A k) * B' k ≤ (A' (k + 1) - A k) * β := t1
    have t2' : A k * (B' k - B (k + 1)) ≤ α * (B' k - B (k + 1)) := t2
    have t3' : β * (A' (k + 1) - A (k + 1)) ≤ β * δ := t3
    have t4' : α * (B' k - B k) ≤ α * δ := t4
    simp only [g]; push_cast; grind
  have hs := CircleOp.E.rsum_le _ _ N step
  rw [rsum_telescope g N] at hs
  have t5 := yield_product_monotone_in_one_input .weak .second (hAle N (Nat.le_refl N)) hβ
  have t6 := yield_product_monotone_in_one_input .weak .second (Rat.le_trans (hBB' 0 (by constructive_linarith)) (hBle 0 (by constructive_linarith))) hα
  have t7 := yield_product_monotone_in_one_input .weak .second (hB0 N (Nat.le_refl N)) hα
  have t8 := yield_product_monotone_in_one_input .weak .second (hA0 0 (by constructive_linarith)) hβ
  simp only [ProductInput.withFactor] at t5 t6 t7 t8
  have t5' : β * A N ≤ β * α := t5
  have t6' : α * B 0 ≤ α * β := t6
  have t7' : α * 0 ≤ α * B N := t7
  have t8' : β * 0 ≤ β * A 0 := t8
  simp only [g] at hs; push_cast at hs; grind

/-- **Rising times falling on [a, b].** Layman's: a curve that is one rising number-curve times one falling one, both
    never below 0. Formal: heights F t · G t with F rising, G falling, both ≥ 0. Floor on [x, y]: F's lower cut at x
    times G's lower cut at y (each kept at least 0); ceiling: F's upper cut at y times G's upper cut at x. -/
structure RisingFalling (a b : Rat) where
  le : a ≤ b
  rising : Heights a b
  falling : Heights a b
  rising_nonneg : ∀ t ht, ofRat (0 : Rat) ≤ rising t ht
  falling_nonneg : ∀ t ht, ofRat (0 : Rat) ≤ falling t ht
  rises : ∀ x y hx hy, x ≤ y → rising x hx ≤ rising y hy
  falls : ∀ x y hx hy, x ≤ y → falling y hy ≤ falling x hx
  /-- **The corner height** (a field; Brennan's move review, Dec 14, 2026: "Make it a field"; it replaces the move
      yield rising falling area at most corner box). Every height is at most the rising part at the right end times
      the falling part at the left end: the corner of the box the hill fits under. Filled in from the fields above,
      so a new rising-times-falling height carries it for free. -/
  height_at_most_corner : ∀ t ht, mul (rising t ht) (falling t ht) ≤
      mul (rising b ⟨le, Rat.le_refl⟩) (falling a ⟨Rat.le_refl, le⟩) :=
    fun t ht => bracket_mul_le_mul_of_nonneg (rising_nonneg t ht) (falling_nonneg t ht)
      (rises t b ht ⟨le, Rat.le_refl⟩ ht.2) (falls a t ⟨Rat.le_refl, le⟩ ht ht.1)

namespace RisingFalling

variable (R : RisingFalling a b)

def height : Heights a b := fun t ht => mul (R.rising t ht) (R.falling t ht)

def floor (m : Nat) (x y : Rat) : Rat := max (loAt R.rising m x) 0 * max (loAt R.falling m y) 0

def ceiling (m : Nat) (x y : Rat) : Rat := hiAt R.rising m y * hiAt R.falling m x

theorem ofRat_max_lo_le (x : Bracket Rat) (hx : ofRat (0 : Rat) ≤ x) (m : Nat) : ofRat (max (x.lo m) 0) ≤ x := fun n => by
  have a1 : (0 : Rat) ≤ x.hi n := hx n
  have a2 := x.lo_le_hi_any m n
  show max (x.lo m) 0 ≤ x.hi n; grind

theorem le_ofRat_hi (x : Bracket Rat) (m : Nat) : x ≤ ofRat (x.hi m) := fun n => x.lo_le_hi_any n m

theorem floor_ok (m : Nat) (x y : Rat) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    IsFloorOn R.height x y (R.floor m x y) := by
  intro t ht h1 h2
  have hxin : a ≤ x ∧ x ≤ b := ⟨hx, by grind⟩
  have hyin : a ≤ y ∧ y ≤ b := ⟨by grind, hy⟩
  unfold floor; rw [loAt_of hxin, loAt_of hyin]
  refine Bracket.le_trans (mul_ofRat _ _).2 (bracket_mul_le_mul_of_nonneg (fun _ => by show (0 : Rat) ≤ max _ 0; grind)
    (fun _ => by show (0 : Rat) ≤ max _ 0; grind) ?_ ?_)
  · exact Bracket.le_trans (ofRat_max_lo_le _ (R.rising_nonneg x hxin) m) (R.rises x t hxin ht h1)
  · exact Bracket.le_trans (ofRat_max_lo_le _ (R.falling_nonneg y hyin) m) (R.falls t y ht hyin h2)

theorem ceiling_ok (m : Nat) (x y : Rat) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    IsCeilingOn R.height x y (R.ceiling m x y) := by
  intro t ht h1 h2
  have hxin : a ≤ x ∧ x ≤ b := ⟨hx, by grind⟩
  have hyin : a ≤ y ∧ y ≤ b := ⟨by grind, hy⟩
  unfold ceiling; rw [hiAt_of hxin, hiAt_of hyin]
  exact Bracket.le_trans (bracket_mul_le_mul_of_nonneg (R.rising_nonneg t ht) (R.falling_nonneg t ht)
    (Bracket.le_trans (R.rises t y ht hyin h2) (le_ofRat_hi _ m))
    (Bracket.le_trans (R.falls x t hxin ht h1) (le_ofRat_hi _ m))) (mul_ofRat _ _).1

theorem gridSum_gap (h h' : Rat → Rat → Rat) (n : Nat) :
    gridSum a b h' n - gridSum a b h n =
      rsum (fun k => h' (boxPoint a b n k) (boxPoint a b n (k + 1)) - h (boxPoint a b n k) (boxPoint a b n (k + 1)))
        (boxCount n) * boxWidth a b n := by
  unfold gridSum
  rw [← rsum_sub, ← rsum_mul_right]
  apply rsum_congr; intro k _; grind

/-- The floor and ceiling sums close in: the gap on grid n at a fine enough precision is at most 2αβ·(box width) plus
    (b − a) δ (α + β), from `rising_falling_telescope`. -/
theorem closes (ε : Rat) (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → ∃ m, gridSum a b (R.ceiling m) n - gridSum a b (R.floor m) n ≤ ε := by
  have hb : a ≤ b ∧ b ≤ b := ⟨R.le, Rat.le_refl⟩
  have ha : a ≤ a ∧ a ≤ b := ⟨Rat.le_refl, R.le⟩
  let α := (R.rising b hb).hi 0
  let β := (R.falling a ha).hi 0 + 1
  have hα : 0 ≤ α := R.rising_nonneg b hb 0
  have hβ : 0 ≤ β := by have : (0 : Rat) ≤ (R.falling a ha).hi 0 := R.falling_nonneg a ha 0
                        grind
  let K := (b - a) * (α + β)
  have hK : 0 ≤ K := by
    have := yield_product_monotone_in_one_input .weak .second (show 0 ≤ α + β by grind) (show 0 ≤ b - a by grind [R.le])
    simp only [ProductInput.withFactor] at this
    have : (b - a) * 0 ≤ (b - a) * (α + β) := this
    grind
  let D := 2 * K + 2 + 2 * ε
  have hD : 0 < D := by grind
  let δ := ε * D⁻¹
  have hDi := inv_pos_rat hD
  have hδ : 0 < δ := Rat.mul_pos hε hDi
  have hδD : δ * D = ε := by
    have := mul_inv_one hD; show ε * D⁻¹ * D = ε; grind
  have hδ1 : δ ≤ 1 := by
    have := yield_product_monotone_in_one_input .weak .first (show ε ≤ D by grind) (Rat.le_of_lt hDi)
    simp only [ProductInput.withFactor] at this
    have : ε * D⁻¹ ≤ D * D⁻¹ := this
    have := mul_inv_one hD; show ε * D⁻¹ ≤ 1; grind
  have hδK : δ * K ≤ ε / 2 := by
    have := yield_product_monotone_in_one_input .weak .second (show (0 : Rat) ≤ 2 + 2 * ε by grind) (Rat.le_of_lt hδ)
    simp only [ProductInput.withFactor] at this
    have : δ * 0 ≤ δ * (2 + 2 * ε) := this
    have e : δ * D = 2 * (δ * K) + δ * (2 + 2 * ε) := by show δ * (2 * K + 2 + 2 * ε) = _; grind
    grind
  have hhalf : ∀ j, 2 * (α * β) * boxWidth a b (j + 1) * 2 ≤ 2 * (α * β) * boxWidth a b j := by
    intro j; simp only [boxWidth]; grind
  have hαβ : 0 ≤ α * β := by
    have := yield_product_monotone_in_one_input .weak .second hβ hα
    simp only [ProductInput.withFactor] at this
    have : α * 0 ≤ α * β := this
    grind
  have hnn : ∀ j, 0 ≤ 2 * (α * β) * boxWidth a b j := by
    intro j
    have := yield_product_monotone_in_one_input .weak .second (boxWidth_nonneg R.le j) (show 0 ≤ 2 * (α * β) by grind)
    simp only [ProductInput.withFactor] at this
    have : 2 * (α * β) * 0 ≤ 2 * (α * β) * boxWidth a b j := this
    grind
  obtain ⟨N0, hN0⟩ := halving_to_zero (fun j => 2 * (α * β) * boxWidth a b j) hhalf (ε / 2) (by grind)
  refine ⟨N0, fun n hn => ?_⟩
  have hw := halving_antitone (g := fun j => 2 * (α * β) * boxWidth a b j) hhalf hnn hn
  obtain ⟨M1, hM1⟩ := eventually_all (fun k m => hiAt R.rising m (boxPoint a b n k) - loAt R.rising m (boxPoint a b n k))
    δ (fun k => gap_eventually R.rising hδ _) (boxCount n)
  obtain ⟨M2, hM2⟩ := eventually_all (fun k m => hiAt R.falling m (boxPoint a b n k) - loAt R.falling m (boxPoint a b n k))
    δ (fun k => gap_eventually R.falling hδ _) (boxCount n)
  let m := max M1 M2
  have gF := hM1 m (Nat.le_max_left M1 M2)
  have gG := hM2 m (Nat.le_max_right M1 M2)

  refine ⟨m, ?_⟩
  let t := fun k => boxPoint a b n k
  have tin : ∀ k, k ≤ boxCount n → a ≤ t k ∧ t k ≤ b := fun k hk => boxPoint_in R.le n hk
  let A := fun k => max (loAt R.rising m (t k)) 0
  let A' := fun k => hiAt R.rising m (t k)
  let B := fun k => max (loAt R.falling m (t k)) 0
  let B' := fun k => hiAt R.falling m (t k)
  have tel := rising_falling_telescope A A' B B' (boxCount n) (α := α) (β := β) (δ := δ) hα hβ
    (fun k _ => by simp only [A]; grind)
    (fun k hk => by
      simp only [A]; rw [loAt_of (tin k hk)]
      have := lo_le_hi_of_le (R.rises (t k) b (tin k hk) hb (tin k hk).2) m 0
      grind)
    (fun k hk => by
      simp only [A, A']; rw [loAt_of (tin k (by constructive_linarith)), hiAt_of (tin (k + 1) hk)]
      have := R.rises (t k) (t (k + 1)) (tin k (by constructive_linarith)) (tin (k + 1) hk) (boxPoint_mono R.le n (by constructive_linarith)) m
      have : (0 : Rat) ≤ (R.rising (t (k + 1)) (tin (k + 1) hk)).hi m := R.rising_nonneg _ _ m
      grind)
    (fun k hk => by
      have := gF k hk
      simp only [A, A']; rw [loAt_of (tin k hk), hiAt_of (tin k hk)] at *
      grind)
    (fun k _ => by simp only [B]; grind)
    (fun k hk => by
      simp only [B, B']; rw [loAt_of (tin k hk), hiAt_of (tin k hk)]
      have := (R.falling (t k) (tin k hk)).lo_le_hi m
      have : (0 : Rat) ≤ (R.falling (t k) (tin k hk)).hi m := R.falling_nonneg _ _ m
      grind)
    (fun k hk => by
      have g := gG k hk
      simp only [B']; rw [loAt_of (tin k hk), hiAt_of (tin k hk)] at g; rw [hiAt_of (tin k hk)]
      have := lo_le_hi_of_le (R.falls a (t k) ha (tin k hk) (tin k hk).1) m 0
      show _ ≤ (R.falling a ha).hi 0 + 1
      grind)
    (fun k hk => by
      simp only [B, B']; rw [loAt_of (tin (k + 1) hk), hiAt_of (tin k (by constructive_linarith))]
      have := R.falls (t k) (t (k + 1)) (tin k (by constructive_linarith)) (tin (k + 1) hk) (boxPoint_mono R.le n (by constructive_linarith)) m
      have : (0 : Rat) ≤ (R.falling (t k) (tin k (by constructive_linarith))).hi m := R.falling_nonneg _ _ m
      grind)
    (fun k hk => by
      have := gG k hk
      simp only [B, B']; rw [loAt_of (tin k hk), hiAt_of (tin k hk)] at *
      grind)
  rw [gridSum_gap]
  have hS : rsum (fun k => R.ceiling m (boxPoint a b n k) (boxPoint a b n (k + 1)) -
      R.floor m (boxPoint a b n k) (boxPoint a b n (k + 1))) (boxCount n) =
      rsum (fun k => A' (k + 1) * B' k - A k * B (k + 1)) (boxCount n) := by
    apply rsum_congr; intro k _; simp only [ceiling, floor, A, A', B, B', t]
  rw [hS]
  have hwn := boxWidth_nonneg R.le n
  have m1 := yield_product_monotone_in_one_input .weak .first tel hwn
  simp only [ProductInput.withFactor] at m1
  have m1' : rsum (fun k => A' (k + 1) * B' k - A k * B (k + 1)) (boxCount n) * boxWidth a b n ≤
      (2 * (α * β) + (boxCount n : Rat) * (δ * (α + β))) * boxWidth a b n := m1
  have hc := boxWidth_mul_count a b n
  have e2 : (2 * (α * β) + (boxCount n : Rat) * (δ * (α + β))) * boxWidth a b n =
      2 * (α * β) * boxWidth a b n + (boxWidth a b n * (boxCount n : Rat)) * (δ * (α + β)) := by grind
  rw [hc] at e2
  have e3 : (b - a) * (δ * (α + β)) = δ * K := by show _ = δ * ((b - a) * (α + β)); grind
  grind

/-- Rising times falling, as box heights. -/
def toBoxHeights : BoxHeights a b where
  le := R.le
  height := R.height
  floor := R.floor
  ceiling := R.ceiling
  floor_ok := R.floor_ok
  ceiling_ok := R.ceiling_ok
  closes := R.closes

end RisingFalling

/-! ## Check: a flat height 1 on [0, 1] has area 1 -/

/-- Grid boxes whose heights are all c add up to c·(b − a). -/
theorem gridSum_flat {a b : Rat} (hab : a ≤ b) (h : Rat → Rat → Rat) (c : Rat) (n : Nat)
    (hc : ∀ x y, a ≤ x ∧ x ≤ b → a ≤ y ∧ y ≤ b → h x y = c) : gridSum a b h n = c * (b - a) := by
  unfold gridSum
  rw [rsum_congr (g := fun _ => c * boxWidth a b n) _ (fun k hk =>
    by rw [hc _ _ (boxPoint_in hab n (by constructive_linarith)) (boxPoint_in hab n (by constructive_linarith))]), rsum_const,
    ← boxWidth_mul_count a b n]
  grind

/-- The height 1 on [0, 1], as rising (flat) times falling (flat). -/
def flatOne : RisingFalling 0 1 where
  le := by grind
  rising _ _ := ofRat (1 : Rat)
  falling _ _ := ofRat (1 : Rat)
  rising_nonneg _ _ := fun _ => (by grind : (0 : Rat) ≤ 1)
  falling_nonneg _ _ := fun _ => (by grind : (0 : Rat) ≤ 1)
  rises _ _ _ _ _ := Bracket.le_refl _
  falls _ _ _ _ _ := Bracket.le_refl _

/-- **Check**: the area of the flat height 1 on [0, 1] is 1. -/
theorem flatOne_area_equal_one : flatOne.toBoxHeights.area ≈ ofRat (1 : Rat) :=
  flatOne.toBoxHeights.yield_equal_area_of_box_heights_by_squeeze (ofRat (1 : Rat)) fun n m => by
    have hf : gridSum 0 1 (flatOne.floor m) n = 1 * (1 - 0) := gridSum_flat (by grind) _ 1 n
      (fun x y hx hy => by
        simp only [RisingFalling.floor, loAt_of hx, loAt_of hy, flatOne, ofRat]; grind)
    have hc : gridSum 0 1 (flatOne.ceiling m) n = 1 * (1 - 0) := gridSum_flat (by grind) _ 1 n
      (fun x y hx hy => by
        simp only [RisingFalling.ceiling, hiAt_of hx, hiAt_of hy, flatOne, ofRat]; grind)
    show ofRat (gridSum 0 1 (flatOne.floor m) n) ≤ ofRat (1 : Rat) ∧ ofRat (1 : Rat) ≤ ofRat (gridSum 0 1 (flatOne.ceiling m) n)
    rw [hf, hc]
    exact ⟨fun _ => (by grind : (1 : Rat) * (1 - 0) ≤ 1), fun _ => (by grind : (1 : Rat) ≤ 1 * (1 - 0))⟩
end Moves.Limits.BoxAreas
