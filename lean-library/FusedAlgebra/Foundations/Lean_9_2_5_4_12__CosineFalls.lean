/-
# The cosine falls from 0 to π (9.2.5.4.12)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_4__limits/9_2_5_4_12__cos-half-pi/

  Turn an arrow from flat to a half turn and its shadow gets shorter the whole way. For numbers A and B with 0 ≤ A,
  A + q ≤ B ≤ π, cos B is below cos A by at least q³/64 (`cosine_falls_from_zero_to_half_turn`). One argument covers the
  whole range:

  * cos A − cos B = 4·sin M·sin Q·sin V, with M = (A + B)/4, Q = π/2 − M and V = (B − A)/2. All of it is angles adding
    (page 9.2.5.4.10): V turns A into 2M and 2M into B, and M and Q make a quarter turn.
  * Each of the three angles lies between a share of q and a quarter turn. There the sine is at least half its angle,
    because t − t³/6 ≥ t/2 while t² ≤ 3 (`one_div_two_mul_le_sinOfNumber`).

  The gap q³/64 is what a constructive proof needs: it says how far apart the two shadows are, not only that they differ.

  Known math: cos is strictly decreasing on [0, π], from cos A − cos B = 2·sin((A + B)/2)·sin((B − A)/2). Mathlib:
  `Real.strictAntiOn_cos`. Ours: the same on brackets of fractions, with the gap written down.
  Core Lean only, no `sorry`.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_4_12__CosHalfPi
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__NotNegative
import FusedAlgebra.Foundations.Lean_9_2_5_4_25__NegativePowers

namespace Moves.Limits.CosineFalls

open Moves.Limits Moves.Limits.Bracket Moves.Limits.CosOfNumber Moves.Limits.Trig Moves.Limits.CosHalfPi
open Moves.ProofGolf.Alternating CircleOp.E Moves.Limits.SeriesProduct
open Moves.Limits.BracketConstructiveReals Moves

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE maxOfLe

/-- The odd terms t, t³/3!, t⁵/5!, … never grow while t² ≤ 6. -/
theorem sinTerm_succ_le {t : α} (nonneg : 0 ≤ t) (small : t * t ≤ 6) (i : Nat) : sinTerm t (i + 1) ≤ sinTerm t i := by
  have cast := OrderedFieldFacts.natCast_nonneg (α := α) (a := i)
  have two_i : ((2 * i + 1 : Nat) : α) = 2 * (i : α) + 1 := by
    rw [Semiring.natCast_succ, OrderedFieldFacts.natCast_mul, ← Semiring.ofNat_eq_natCast (n := 2)]
  have two_i' : ((2 * i + 1 + 1 : Nat) : α) = 2 * (i : α) + 2 := by
    rw [Semiring.natCast_succ, two_i]; constructive_ring
  obtain ⟨u, hu⟩ : ∃ u, u = (2 * (i : α) + 1 + 1)⁻¹ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (2 * (i : α) + 2 + 1)⁻¹ := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; exact inv_nonneg_of_pos (by constructive_linarith)
  have v0 : 0 ≤ v := by rw [hv]; exact inv_nonneg_of_pos (by constructive_linarith)
  have cu : (2 * (i : α) + 1 + 1) * u = 1 := by rw [hu]; exact OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have cv : (2 * (i : α) + 2 + 1) * v = 1 := by rw [hv]; exact OrderedFieldFacts.mul_inv_cancel _ (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have iu := OrderedFieldFacts.mul_nonneg cast u0
  have iv := OrderedFieldFacts.mul_nonneg cast v0
  have u1 : u ≤ 1 / 2 := by constructive_linarith
  have v1 : v ≤ 1 / 3 := by constructive_linarith
  have uv : u * v ≤ 1 / 6 := by
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_right u1 v0
    constructive_linarith
  have factor : t * t * (u * v) ≤ 1 := by
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left uv (OrderedFieldFacts.mul_self_nonneg t)
    constructive_linarith
  have step := OrderedFieldFacts.mul_le_mul_of_nonneg_left factor (expTerm_nonneg nonneg (2 * i + 1))
  have e : sinTerm t (i + 1) = expTerm t (2 * i + 1) * (t * t * (u * v)) := by
    show expTerm t (2 * i + 1) * (t * (((2 * i + 1 : Nat) : α) + 1)⁻¹) * (t * (((2 * i + 1 + 1 : Nat) : α) + 1)⁻¹) = _
    rw [two_i, two_i', ← hu, ← hv]; constructive_ring
  rw [e]
  show _ ≤ expTerm t (2 * i + 1)
  constructive_linarith

/-- Half of t is below every even partial sum of sin t's series from the fourth on, for 0 ≤ t and t² ≤ 3: the sum starts
    t − t³/6 and never drops under that. -/
theorem one_div_two_mul_le_rsum_sp {t : α} (nonneg : 0 ≤ t) (small : t * t ≤ 3) (n : Nat) : 1 / 2 * t ≤ rsum (sp t) (2 * (2 + n)) := by
  have b := (altSum_bracket 2 n (sinTerm t) (fun i => expTerm_nonneg nonneg _)
    (sinTerm_succ_le nonneg (by constructive_linarith))).1
  rw [rsum_sp_even]
  have first : altSum (sinTerm t) 2 = t - t * t * t / 6 := by
    show expTerm t 1 - (expTerm t 3 - 0) = _
    simp only [expTerm]
    have z : ((0 : Nat) : α) = 0 := Semiring.natCast_zero
    have o : ((1 : Nat) : α) = 1 := Semiring.natCast_one
    have w : ((2 : Nat) : α) = 2 := (Semiring.ofNat_eq_natCast (n := 2)).symm
    rw [z, o, w]
    constructive_field
  have cube := OrderedFieldFacts.mul_le_mul_of_nonneg_right small nonneg
  have sign : ((-1 : α)) ^ 2 = 1 := by constructive_ring
  rw [sign, first] at b
  constructive_linarith

/-- **sin X is at least half of any fraction below X**, for X between that fraction q ≥ 0 and 8/5.
    Plain words: up to a little past a quarter turn, the height of the arrow is more than half the angle.
    Formal: 0 ≤ q ≤ X ≤ 8/5 gives q/2 ≤ sin X, because t − t³/6 ≥ t/2 there. -/
theorem one_div_two_mul_le_sinOfNumber {X : Bracket α} {q : α} (nonneg : 0 ≤ q) (above : ofRat q ≤ X) (below : X ≤ ofRat (8 / 5)) :
    ofRat (1 / 2 * q) ≤ sinOfNumber X := by
  intro n
  obtain ⟨s, hs⟩ : ∃ s, s = max (X.lo n) q := ⟨_, rfl⟩
  have qs : q ≤ s := hs ▸ OrderedFieldFacts.le_max_right _ _
  have s1 : s ≤ 8 / 5 := hs ▸ OrderedFieldFacts.max_le (below n) (le_trans above below 0)
  have s0 : 0 ≤ s := OrderedFieldFacts.le_trans nonneg qs
  have inside : X.Holds n s := ⟨hs ▸ OrderedFieldFacts.le_max_left _ _, hs ▸ OrderedFieldFacts.max_le (X.lo_le_hi n) (above n)⟩
  have sq : s * s ≤ 3 := by
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left s1 s0
    constructive_linarith
  have h := sinOfNumber_holds X inside (N := 2 * (2 + (n + expStart (cutBound X)))) (by constructive_linarith)
  have low := one_div_two_mul_le_rsum_sp s0 sq (n + expStart (cutBound X))
  show 1 / 2 * q ≤ _
  exact OrderedFieldFacts.le_trans (by constructive_linarith) (OrderedFieldFacts.le_trans low h.2)

/-- **The cosine falls all the way from 0 to π**: if 0 ≤ A, A + q ≤ B and B ≤ π for a fraction q ≥ 0, then cos B is below cos A
    by at least q³/64.
    Plain words: turn the arrow further, anywhere in the first half turn, and its shadow is shorter by an amount you can name.
    Formal: cos A − cos B = 4·sin((A + B)/4)·sin(π/2 − (A + B)/4)·sin((B − A)/2), and each of the three angles lies between a fraction
    of q and a quarter turn, where the sine is at least half its angle. One argument for the whole range, with no cases.
    Shape: the chord between two points of the upper half circle leans the same way everywhere.
    Standard terms: cos is strictly decreasing on [0, π] (Mathlib `Real.strictAntiOn_cos`), with a modulus. -/
theorem cosine_falls_from_zero_to_half_turn [OrderedFieldFacts.WholeCeiling α] {A B : Bracket α} {q : α} (gap_nonneg : 0 ≤ q) (from_zero : ofRat 0 ≤ A)
    (apart : add A (ofRat q) ≤ B) (to_half_turn : B ≤ pi) :
    add (cosOfNumber B) (ofRat (q * q * q / 64)) ≤ cosOfNumber A := by
  let P := NonnegPart.ofConstructiveReals (α := α)
  let r := BracketConstructiveReal.ofQ (α := α)
  let num := BracketConstructiveReal.mk (α := α)
  let C := fun X : Bracket α => num (cosOfNumber X)
  let S := fun X : Bracket α => num (sinOfNumber X)
  have cos_add : ∀ X Y Z, Z ≈ add X Y → C Z = C X * C Y - S X * S Y := fun X Y Z h =>
    BracketConstructiveReal.sound (equal_trans (cosOfNumber_congr h) (cosOfNumber_add_equal X Y))
  have sin_add : ∀ X Y Z, Z ≈ add X Y → S Z = S X * C Y + C X * S Y := fun X Y Z h =>
    BracketConstructiveReal.sound (equal_trans (sinOfNumber_congr h) (sinOfNumber_add_equal X Y))
  have unit : ∀ X, C X * C X + S X * S X = 1 := fun X => BracketConstructiveReal.sound (cos_sq_add_sin_sq_of_number X)
  -- the numbers as elements of the ring of constructive reals; f is a quarter, h a quarter turn
  obtain ⟨a, ha⟩ : ∃ a, a = num A := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = num B := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = num halfPi := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = r (1 / 4) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = b - (a + r q) := ⟨_, rfl⟩
  have four : f + f + f + f = 1 := by
    rw [hf]; show r _ + r _ + r _ + r _ = r 1
    rw [← BracketConstructiveReal.ofQ_add, ← BracketConstructiveReal.ofQ_add, ← BracketConstructiveReal.ofQ_add]
    exact congrArg r (by constructive_field)
  have Pf : P.nonneg f := hf ▸ ⟨ofRat (1 / 4), rfl, fun _ => (by constructive_linarith : (0 : α) ≤ 1 / 4)⟩
  have Pq : P.nonneg (r q) := ⟨ofRat q, rfl, fun _ => gap_nonneg⟩
  have Pa : P.nonneg a := by
    have := (NonnegPart.le_iff_nonneg _ _).1 from_zero
    rwa [show num A - num (ofRat 0) = a by rw [ha]; show num A - 0 = _; constructive_ring] at this
  have Pg : P.nonneg g := by
    have := (NonnegPart.le_iff_nonneg _ _).1 apart
    rw [hg, ha, hb]; exact this
  have Ph : P.nonneg (h + h - b) := by
    have := (NonnegPart.le_iff_nonneg _ _).1 to_half_turn
    rw [BracketConstructiveReal.sound pi_equal_halfPi_add_halfPi] at this
    rw [hh, hb]; exact this
  have quarter_turn_below : P.nonneg (r (8 / 5) - h) := by
    have : P.nonneg (num (ofRat (16 / 5)) - num pi) := (NonnegPart.le_iff_nonneg _ _).1
      (le_trans pi_four_places.2 fun _ => (by constructive_linarith : (31416 / 10000 : α) ≤ 16 / 5))
    refine P.nonneg_of_two NonnegPart.half_add_half ?_
    rw [show num pi = h + h from hh ▸ BracketConstructiveReal.sound pi_equal_halfPi_add_halfPi] at this
    have e : num (ofRat (16 / 5)) = r (8 / 5) + r (8 / 5) := by
      rw [← BracketConstructiveReal.ofQ_add]; exact congrArg r (by constructive_field)
    rw [e] at this
    rwa [show r (8 / 5) - h + (r (8 / 5) - h) = r (8 / 5) + r (8 / 5) - (h + h) by constructive_ring]
  -- the three angles: M = (A + B)/4, Q = π/2 − M and V = (B − A)/2
  obtain ⟨M, hM⟩ : ∃ M : Bracket α, num M = f * (a + b) := ⟨mul (ofRat (1 / 4)) (add A B), by rw [hf, ha, hb]; rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Bracket α, num Q = h - f * (a + b) := ⟨sub halfPi M, by rw [hh, ← hM]; rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Bracket α, num V = (f + f) * (b - a) :=
    ⟨mul (add (ofRat (1 / 4)) (ofRat (1 / 4))) (sub B A), by rw [hf, ha, hb]; rfl⟩
  -- each sine is at least half its angle's floor
  have height : ∀ (X : Bracket α) (x s : BracketConstructiveReal α) (t : α), num X = x → r t = s → 0 ≤ t → P.nonneg (x - s) →
      P.nonneg (h - x) → P.nonneg (S X - r (1 / 2 * t)) := by
    intro X x s t hx hs t0 low high
    refine (NonnegPart.le_iff_nonneg _ _).1 (one_div_two_mul_le_sinOfNumber t0 ((NonnegPart.le_iff_nonneg _ _).2 ?_) ((NonnegPart.le_iff_nonneg _ _).2 ?_))
    · show P.nonneg (num X - r t); rwa [hx, hs]
    · show P.nonneg (r (8 / 5) - num X)
      rw [hx, show r (8 / 5) - x = (r (8 / 5) - h) + (h - x) by constructive_ring]
      exact P.add quarter_turn_below high
  have r4 : r (1 / 4 * q) = f * r q := by rw [hf]; exact BracketConstructiveReal.ofQ_mul _ _
  have r2 : r (1 / 2 * q) = (f + f) * r q := by
    rw [hf, ← BracketConstructiveReal.ofQ_add, ← BracketConstructiveReal.ofQ_mul]; exact congrArg r (by constructive_field)
  have quarter : ∀ x : BracketConstructiveReal α, x = (f + f + f + f) * x := fun x => by rw [four]; constructive_ring
  have bg : b = g + a + r q := by rw [hg]; constructive_ring
  have hSM := height M _ _ _ hM r4 (by constructive_linarith)
    (by rw [bg, show f * (a + (g + a + r q)) - f * r q = f * (a + a + g) by constructive_ring]; exact P.mul Pf (P.add (P.add Pa Pa) Pg))
    (by
      have : h - f * (a + b) = f * ((h + h - b) + (h + h - b) + (g + r q)) := by rw [hg]; exact (congrArg (· - _) (quarter h)).trans (by constructive_ring)
      rw [this]; exact P.mul Pf (P.add (P.add Ph Ph) (P.add Pg Pq)))
  have hSQ := height Q _ _ _ hQ r4 (by constructive_linarith)
    (by
      have : h - f * (a + b) - f * r q = f * ((h + h - b) + (h + h - b) + g) := by
        rw [hg]; exact (congrArg (· - _ - _) (quarter h)).trans (by constructive_ring)
      rw [this]; exact P.mul Pf (P.add (P.add Ph Ph) Pg))
    (by rw [show h - (h - f * (a + b)) = f * (a + b) by constructive_ring, bg]; exact P.mul Pf (P.add Pa (P.add (P.add Pg Pa) Pq)))
  have hSV := height V _ _ _ hV r2 (by constructive_linarith)
    (by rw [show (f + f) * (b - a) - (f + f) * r q = (f + f) * g by rw [hg]; constructive_ring]; exact P.mul (P.add Pf Pf) Pg)
    (by
      have : h - (f + f) * (b - a) = (f + f) * ((h + h - b) + a) := (congrArg (· - _) (quarter h)).trans (by constructive_ring)
      rw [this]; exact P.mul (P.add Pf Pf) (P.add Ph Pa))
  -- the angles add up: A + V = M + M, M + M + V = B and M + Q = π/2
  have turn1 : add M M ≈ add A V := BracketConstructiveReal.exact (by
    show num M + num M = num A + num V
    rw [hM, hV, ← ha]; exact (by constructive_ring : _ = (f + f + f + f) * a + (f + f) * (b - a)).trans (by rw [← quarter a]))
  have turn2 : B ≈ add (add M M) V := BracketConstructiveReal.exact (by
    show num B = num M + num M + num V
    rw [hM, hV, ← hb]; exact (quarter b).trans (by constructive_ring))
  have turn3 : halfPi ≈ add M Q := BracketConstructiveReal.exact (by
    show num halfPi = num M + num Q
    rw [hM, hQ, ← hh]; constructive_ring)
  have c1 := cos_add _ _ _ turn1
  have s1 := sin_add _ _ _ turn1
  have c2 := cos_add _ _ _ turn2
  have c3 := cos_add _ _ _ turn3
  have s3 := sin_add _ _ _ turn3
  have s4 := sin_add _ _ _ (equal_refl (add M M))
  have c0 : C halfPi = 0 := BracketConstructiveReal.sound cos_halfPi_equal_zero
  have s0 : S halfPi = 1 := BracketConstructiveReal.sound sin_halfPi_equal_one
  have uV := unit V
  -- cos A − cos B is twice the sine of the middle angle times sin V, and that sine is 2·sin M·sin Q
  have drop : C A - C B = 2 * S (add M M) * S V := by
    rw [c2, c1, s1]
    calc C A - ((C A * C V - S A * S V) * C V - (S A * C V + C A * S V) * S V)
        = C A * (C V * C V + S V * S V) - ((C A * C V - S A * S V) * C V - (S A * C V + C A * S V) * S V) := by rw [uV]; constructive_ring
      _ = 2 * (S A * C V + C A * S V) * S V := by constructive_ring
  have turned : C M = S Q := by
    rw [c0] at c3; rw [s0] at s3
    calc C M = C M * (S M * C Q + C M * S Q) := by rw [← s3]; constructive_ring
      _ = S M * (C M * C Q - S M * S Q) + (C M * C M + S M * S M) * S Q := by constructive_ring
      _ = S Q := by rw [← c3, unit M]; constructive_ring
  refine (NonnegPart.le_iff_nonneg _ _).2 ?_
  show P.nonneg (C A - (C B + r (q * q * q / 64)))
  obtain ⟨m, hm⟩ : ∃ m, m = r (1 / 2 * (1 / 4 * q)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = r (1 / 2 * (1 / 2 * q)) := ⟨_, rfl⟩
  have Pm : P.nonneg m := hm ▸ ⟨ofRat _, rfl, fun _ => (by constructive_linarith : (0 : α) ≤ 1 / 2 * (1 / 4 * q))⟩
  have Pv : P.nonneg v := hv ▸ ⟨ofRat _, rfl, fun _ => (by constructive_linarith : (0 : α) ≤ 1 / 2 * (1 / 2 * q))⟩
  have cube : r (q * q * q / 64) = 4 * (m * m * v) := by
    have e : (4 : BracketConstructiveReal α) = r 4 := rfl
    rw [hm, hv, e, ← BracketConstructiveReal.ofQ_mul, ← BracketConstructiveReal.ofQ_mul, ← BracketConstructiveReal.ofQ_mul]
    exact congrArg r (by constructive_field)
  rw [← hm] at hSM hSQ; rw [← hv] at hSV
  have PSQ : P.nonneg (S Q) := by have := P.add hSQ Pm; rwa [show S Q - m + m = S Q by constructive_ring] at this
  have PSV : P.nonneg (S V) := by have := P.add hSV Pv; rwa [show S V - v + v = S V by constructive_ring] at this
  have e : C A - (C B + r (q * q * q / 64)) =
      2 * (2 * ((S M - m) * (S Q * S V) + m * ((S Q - m) * S V) + m * m * (S V - v))) := by
    rw [cube]
    calc C A - (C B + 4 * (m * m * v)) = (C A - C B) - 4 * (m * m * v) := by constructive_ring
      _ = 2 * (S M * S Q + S Q * S M) * S V - 4 * (m * m * v) := by rw [drop, s4, turned]
      _ = _ := by constructive_ring
  rw [e]
  exact P.two_mul (P.two_mul (P.add (P.add (P.mul hSM (P.mul PSQ PSV)) (P.mul Pm (P.mul hSQ PSV))) (P.mul (P.mul Pm Pm) hSV)))

/-- **The quarter turn is the first place where the cosine is 0**: q short of π/2, the cosine is still at least q³/64.
    Plain words: the arrow keeps a shadow until it stands straight up.
    Formal: 0 ≤ A and A + q ≤ π/2 give q³/64 ≤ cos A. Mathlib: `Real.cos_pos_of_mem_Ioo`. -/
theorem cosine_stays_above_zero_before_quarter_turn [OrderedFieldFacts.WholeCeiling α] {A : Bracket α} {q : α} (gap_nonneg : 0 ≤ q)
    (from_zero : ofRat 0 ≤ A) (before : add A (ofRat q) ≤ halfPi) : ofRat (q * q * q / 64) ≤ cosOfNumber A := by
  have quarter_nonneg : ofRat (0 : α) ≤ halfPi := le_trans from_zero (le_trans (fun n => by
    have := A.lo_le_hi n; show A.lo n ≤ A.hi n + q; constructive_linarith) before)
  have within : halfPi ≤ pi (α := α) := le_trans (y := add halfPi (ofRat 0)) (add_zero _).2
    (le_trans (add_le_add (le_refl _) quarter_nonneg) pi_equal_halfPi_add_halfPi.2)
  refine le_trans ?_ (cosine_falls_from_zero_to_half_turn gap_nonneg from_zero before within)
  refine le_trans (y := add (ofRat 0) (ofRat (q * q * q / 64))) (fun _ => ?_) (add_le_add cos_halfPi_equal_zero.2 (le_refl _))
  show q * q * q / 64 ≤ 0 + q * q * q / 64
  constructive_linarith

end Generic
end Moves.Limits.CosineFalls
