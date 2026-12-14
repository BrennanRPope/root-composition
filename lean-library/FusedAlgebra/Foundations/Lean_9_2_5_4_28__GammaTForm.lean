import FusedAlgebra.Foundations.Lean_9_2_5_4_27__CurveBoxes

/-!
# Γ's t-form on [α, β] by power substitution (page 9.2.5.4.28)

Brennan, Dec 14, 2026: "Yes, build those" (negative powers, then Γ written as an integral over t). Γ's usual form
is ∫ t^(s−1) e^(−t) dt. At a fraction s = (n + 1)/q its height t^(n/q)·t^(−Q/q)·e^(−t) is a number at each t
(fraction powers, pages 9.2.5.4.24 and 9.2.5.4.25), rising times falling, so it has a box area (page 9.2.5.4.26).
Substituting t = u^q turns it into q times the area of u^n·e^(−u^q), the height page 9.2.5.4.21 built Γ at
fractions from (`yield_equal_area_by_power_substitution`).

The proof: cut [α, β] into the m-th halving grid u_k; the t-cuts u_k^q cut [α^q, β^q]. Each t-piece has width
u_{k+1}^q − u_k^q, between q·u_k^Q·w and q·u_{k+1}^Q·w, and on it the t-height is the u-side's falling part times
a power of u. So every t-floor sum is at least q times a u-floor sum and every t-ceiling sum at most q times a
u-ceiling sum, and the u-sums close in.

This page keeps α > 0: near t = 0 the factor t^(−Q/q) blows up; page 9.2.5.4.29 handles that end.

Known math: substitution in an integral. Ours: on brackets of fractions in core Lean, no `sorry`.
-/

namespace Moves.Limits.GammaTForm

open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.SeriesProduct Moves.Limits.NumberCurves
open Moves.Limits.NumberCurveRules Moves.Limits.BoxAreas Moves.Limits.CurveBoxes Moves.Limits.NegativePowers
open Moves.Limits.FractionPowers Moves.Limits.GammaFractions Moves.Limits.ToInfinity CircleOp.E Moves

/-! ## Small pieces -/

theorem mul_ofRat_equal_scale (c : Rat) (x : Bracket) : mul (ofRat c) x ≈ scale c x :=
  yield_equal_by_shared_point_at_every_step _ _ fun n =>
    ⟨c * x.lo n, mul_holds (ofRat_holds c n) ⟨Rat.le_refl, x.lo_le_hi n⟩, scale_holds c ⟨Rat.le_refl, x.lo_le_hi n⟩⟩

theorem ofRat_le_scale {c p : Rat} {x : Bracket} (hc : 0 ≤ c) (h : ofRat p ≤ x) : ofRat (c * p) ≤ scale c x :=
  le_trans (fun k => by show c * p ≤ (scale c (ofRat p)).hi k; rw [(scale_ofRat c p k).2]; exact Rat.le_refl)
    (scale_le_scale_of_nonneg hc h)

theorem scale_le_ofRat {c p : Rat} {x : Bracket} (hc : 0 ≤ c) (h : x ≤ ofRat p) : scale c x ≤ ofRat (c * p) :=
  le_trans (scale_le_scale_of_nonneg hc h)
    (fun k => by show (scale c (ofRat p)).lo k ≤ c * p; rw [(scale_ofRat c p k).1]; exact Rat.le_refl)

theorem zero_le_mul {x y : Bracket} (hx : ofRat 0 ≤ x) (hy : ofRat 0 ≤ y) : ofRat 0 ≤ mul x y :=
  le_trans (by have := (mul_ofRat 0 0).2; rwa [show (0 : Rat) * 0 = 0 by grind] at this) (bracket_mul_le_mul_of_nonneg (le_refl _) (le_refl _) hx hy)

theorem zero_le_scale {c : Rat} {x : Bracket} (hc : 0 ≤ c) (hx : ofRat 0 ≤ x) : ofRat 0 ≤ scale c x := by
  have := ofRat_le_scale hc hx
  rwa [show c * 0 = 0 by grind] at this

/-- **Powers across a step**: for 0 ≤ v ≤ u, q·v^Q·(u − v) ≤ u^q − v^q ≤ q·u^Q·(u − v), with q = Q + 1. -/
theorem pow_succ_sub_between {u v : Rat} (hv : 0 ≤ v) (h : v ≤ u) : ∀ Q : Nat,
    ((Q : Rat) + 1) * v ^ Q * (u - v) ≤ u ^ (Q + 1) - v ^ (Q + 1) ∧
      u ^ (Q + 1) - v ^ (Q + 1) ≤ ((Q : Rat) + 1) * u ^ Q * (u - v)
  | 0 => by simp only [Rat.pow_succ, Rat.pow_zero]; push_cast; constructor <;> grind
  | Q + 1 => by
    have ih := pow_succ_sub_between hv h Q
    have hu : 0 ≤ u := Rat.le_trans hv h
    have huv : 0 ≤ u - v := by grind
    have pv := (Moves.Limits.Gamma.pow_between hv (Rat.le_refl) Q).1
    have pq := Moves.Limits.Gamma.pow_between hv h (Q + 1)
    have L0 : 0 ≤ ((Q : Rat) + 1) * v ^ Q * (u - v) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by have := Rat.natCast_nonneg (a := Q); grind) pv) huv
    have h1 := Rat.mul_le_mul_of_nonneg_left ih.1 hu
    have h2 := Rat.mul_le_mul_of_nonneg_left ih.2 hu
    have h3 := Rat.mul_le_mul_of_nonneg_right h L0
    have h4 := Rat.mul_le_mul_of_nonneg_right pq.2 huv
    simp only [Rat.pow_succ] at *
    push_cast
    constructor <;> grind


/-- u^(n+Q) = u^n · u^Q. -/
theorem pow_add_split (u : Rat) (n : Nat) : ∀ Q : Nat, u ^ (n + Q) = u ^ n * u ^ Q
  | 0 => by simp only [Nat.add_zero, Rat.pow_zero]; grind
  | Q + 1 => by rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, pow_add_split u n Q]; grind

theorem lt_le_trans {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

theorem pow_pos_of_pos {u : Rat} (hu : 0 < u) (Q : Nat) : 0 < u ^ Q :=
  yield_product_keeps_sign_above_zero_power .strict hu

/-- A bigger factor, a bigger scaled number (for numbers at or above 0). -/
theorem scale_le_scale_of_factor {c c' : Rat} (hc : 0 ≤ c) (h : c ≤ c') {x : Bracket} (hx : ofRat 0 ≤ x) :
    scale c x ≤ scale c' x :=
  le_trans (equal_symm (mul_ofRat_equal_scale c x)).1
    (le_trans (bracket_mul_le_mul_of_nonneg (fun _ => hc) hx (fun _ => h) (le_refl x)) (mul_ofRat_equal_scale c' x).1)

/-! ## The u-side: u^n e^(−u^q) as u^(n+Q) times u^(−Q) e^(−u^q) on [α, β] -/

section USide

variable (n Q : Nat) {α β : Rat} (hα : 0 < α) (hαβ : α ≤ β)

/-- The u-side as rising u^(n+Q) times falling u^(−Q)·e^(−u^q), on [α, β] with α > 0. -/
def uSide : RisingFalling α β where
  le := hαβ
  rising u _ := ofRat (u ^ (n + Q))
  falling u _ := scale ((u ^ Q)⁻¹) (exp (-(u ^ (Q + 1))))
  rising_nonneg u hu := fun _ => (Moves.Limits.Gamma.pow_between (Rat.le_of_lt (lt_le_trans hα hu.1))
    (Rat.le_refl) (n + Q)).1
  falling_nonneg u hu := zero_le_scale
    (Rat.le_of_lt (inv_pos_rat (pow_pos_of_pos (lt_le_trans hα hu.1) Q)))
    (exp_neg_between_zero_and_two_over _ (Moves.Limits.Gamma.pow_between
      (Rat.le_of_lt (lt_le_trans hα hu.1)) (Rat.le_refl) (Q + 1)).1).1
  rises x y hx hy hxy := fun _ => pow_le_pow_of_le (Rat.le_of_lt (lt_le_trans hα hx.1)) hxy (n + Q)
  falls x y hx hy hxy := by
    have x0 : 0 < x := lt_le_trans hα hx.1
    have y0 : 0 < y := lt_le_trans x0 hxy
    have px := pow_pos_of_pos x0 Q
    have py := pow_pos_of_pos y0 Q
    have pxy := pow_le_pow_of_le (Rat.le_of_lt x0) hxy Q
    have qx := (Moves.Limits.Gamma.pow_between (Rat.le_of_lt x0) (Rat.le_refl) (Q + 1)).1
    have qxy := pow_le_pow_of_le (Rat.le_of_lt x0) hxy (Q + 1)
    have ex := (exp_neg_between_zero_and_two_over _ qx).1
    exact le_trans (scale_le_scale_of_nonneg (Rat.le_of_lt (inv_pos_rat py)) (exp_neg_antitone qx qxy))
      (scale_le_scale_of_factor (Rat.le_of_lt (inv_pos_rat py)) (inv_le_inv_of_le px pxy) ex)

/-- The u-side's heights are u^n e^(−u^q). -/
theorem uSide_height (u : Rat) (hu : α ≤ u ∧ u ≤ β) :
    (uSide n Q hα hαβ).height u hu ≈ scale (u ^ n) (exp (-(u ^ (Q + 1)))) := by
  have u0 : 0 < u := lt_le_trans hα hu.1
  have e1 := mul_ofRat_equal_scale (u ^ (n + Q)) (scale ((u ^ Q)⁻¹) (exp (-(u ^ (Q + 1)))))
  have e2 := Moves.Limits.GammaStep.scale_scale (u ^ (n + Q)) ((u ^ Q)⁻¹) (exp (-(u ^ (Q + 1))))
  have e3 : u ^ (n + Q) * (u ^ Q)⁻¹ = u ^ n := by
    rw [pow_add_split, Rat.mul_assoc, mul_inv_one (pow_pos_of_pos u0 Q)]; grind
  rw [e3] at e2
  exact equal_trans e1 e2

/-- The Γ-fraction curve on [α, β]. -/
def uCurve : NumberCurve α β :=
  (fracCurve n Q β (Rat.le_trans (Rat.le_of_lt hα) hαβ)).restrict α β (Rat.le_of_lt hα) Rat.le_refl

theorem uCurve_area_equal_uSide :
    (uCurve n Q hα hαβ).area hαβ ≈ (uSide n Q hα hαβ).toBoxHeights.area :=
  yield_equal_area_of_number_curve_and_box_heights_by_pointwise_equal_heights _ hαβ _ fun u hu => by
    have h1 := uSide_height n Q hα hαβ u hu
    have h2 := fracCurve_value n Q β (Rat.le_trans (Rat.le_of_lt hα) hαβ) u
      ⟨Rat.le_trans (Rat.le_of_lt hα) hu.1, hu.2⟩
    exact equal_trans h1 (equal_symm h2)

end USide


/-! ## The t-side: t^(n/q) times t^(−Q/q) e^(−t) on [α^q, β^q] -/

theorem tPos {α β : Rat} (hα : 0 < α) (Q : Nat) {t : Rat} (ht : α ^ (Q + 1) ≤ t ∧ t ≤ β ^ (Q + 1)) : 0 < t :=
  lt_le_trans (pow_pos_of_pos hα (Q + 1)) ht.1

section TSide

variable (n Q : Nat) {α β : Rat} (hα : 0 < α) (hαβ : α ≤ β)

/-- **Γ's t-height** t^(s−1) e^(−t), s = (n + 1)/q, as rising t^(n/q) times falling t^(−Q/q)·e^(−t). -/
def tSide : RisingFalling (α ^ (Q + 1)) (β ^ (Q + 1)) where
  le := pow_le_pow_of_le (Rat.le_of_lt hα) hαβ (Q + 1)
  rising t ht := fracPow t (Rat.le_of_lt (tPos hα Q ht)) n Q
  falling t ht := mul (fracPowNeg t (tPos hα Q ht) Q Q) (exp (-t))
  rising_nonneg _ _ := fracPow_nonneg _ n Q
  falling_nonneg t ht := zero_le_mul (fracPowNeg_nonneg _ _ Q Q)
    (exp_neg_between_zero_and_two_over t (Rat.le_of_lt (tPos hα Q ht))).1
  rises _ _ _ _ hxy := fracPow_le_fracPow _ _ hxy n Q
  falls _ y hx hy hxy := bracket_mul_le_mul_of_nonneg (fracPowNeg_nonneg _ _ Q Q)
    (exp_neg_between_zero_and_two_over y (Rat.le_of_lt (tPos hα Q hy))).1 (fracPowNeg_anti _ _ hxy Q Q)
    (exp_neg_antitone (Rat.le_of_lt (tPos hα Q hx)) hxy)

/-- **Γ's t-form on [α^q, β^q]**: the area under t^(s−1) e^(−t). -/
def tArea : Bracket := (tSide n Q hα hαβ).toBoxHeights.area

theorem pow_in (Q : Nat) {α β u : Rat} (hα : 0 < α) (hu : α ≤ u ∧ u ≤ β) : α ^ (Q + 1) ≤ u ^ (Q + 1) ∧ u ^ (Q + 1) ≤ β ^ (Q + 1) :=
  ⟨pow_le_pow_of_le (Rat.le_of_lt hα) hu.1 (Q + 1),
    pow_le_pow_of_le (Rat.le_of_lt (lt_le_trans hα hu.1)) hu.2 (Q + 1)⟩

/-- At t = u^q the rising part is exactly u^n. -/
theorem tSide_rising_at_power {u : Rat} (hu : α ≤ u ∧ u ≤ β) :
    (tSide n Q hα hαβ).rising (u ^ (Q + 1)) (pow_in Q hα hu) ≈ ofRat (u ^ n) :=
  fracPow_of_power (Rat.le_of_lt (lt_le_trans hα hu.1)) n Q _

/-- At t = u^q the falling part is the u-side's u^(−Q) e^(−u^q). -/
theorem tSide_falling_at_power {u : Rat} (hu : α ≤ u ∧ u ≤ β) :
    (tSide n Q hα hαβ).falling (u ^ (Q + 1)) (pow_in Q hα hu) ≈ (uSide n Q hα hαβ).falling u hu :=
  equal_trans (mul_congr (fracPowNeg_of_power (lt_le_trans hα hu.1) Q Q _) (equal_refl _))
    (mul_ofRat_equal_scale _ _)

/-- A t-floor on [x^q, y^q], from the u-side's floor cut at y. -/
def tFloor (m : Nat) (x y : Rat) : Rat := x ^ n * max (loAt (uSide n Q hα hαβ).falling m y) 0

/-- A t-ceiling on [x^q, y^q], from the u-side's ceiling cut at x. -/
def tCeiling (m : Nat) (x y : Rat) : Rat := y ^ n * hiAt (uSide n Q hα hαβ).falling m x

theorem tFloor_ok (m : Nat) {x y : Rat} (hx : α ≤ x ∧ x ≤ β) (hy : α ≤ y ∧ y ≤ β) :
    IsFloorOn (tSide n Q hα hαβ).height (x ^ (Q + 1)) (y ^ (Q + 1)) (tFloor n Q hα hαβ m x y) := by
  intro t ht h1 h2
  have x0 : 0 ≤ x := Rat.le_of_lt (lt_le_trans hα hx.1)
  have hxn := (Moves.Limits.Gamma.pow_between x0 (Rat.le_refl) n).1
  unfold tFloor; rw [loAt_of hy]
  refine Bracket.le_trans (mul_ofRat _ _).2 (bracket_mul_le_mul_of_nonneg (fun _ => hxn)
    (fun _ => by show (0 : Rat) ≤ max _ 0; grind) ?_ ?_)
  · exact Bracket.le_trans (tSide_rising_at_power n Q hα hαβ hx).2 ((tSide n Q hα hαβ).rises _ t _ ht h1)
  · exact Bracket.le_trans (RisingFalling.ofRat_max_lo_le _ ((uSide n Q hα hαβ).falling_nonneg y hy) m)
      (Bracket.le_trans (tSide_falling_at_power n Q hα hαβ hy).2 ((tSide n Q hα hαβ).falls t _ ht _ h2))

theorem tCeiling_ok (m : Nat) {x y : Rat} (hx : α ≤ x ∧ x ≤ β) (hy : α ≤ y ∧ y ≤ β) :
    IsCeilingOn (tSide n Q hα hαβ).height (x ^ (Q + 1)) (y ^ (Q + 1)) (tCeiling n Q hα hαβ m x y) := by
  intro t ht h1 h2
  unfold tCeiling; rw [hiAt_of hx]
  exact Bracket.le_trans (bracket_mul_le_mul_of_nonneg ((tSide n Q hα hαβ).rising_nonneg t ht)
    ((tSide n Q hα hαβ).falling_nonneg t ht)
    (Bracket.le_trans ((tSide n Q hα hαβ).rises t _ ht _ h2) (tSide_rising_at_power n Q hα hαβ hy).1)
    (Bracket.le_trans ((tSide n Q hα hαβ).falls _ t _ ht h1)
      (Bracket.le_trans (tSide_falling_at_power n Q hα hαβ hx).1 (RisingFalling.le_ofRat_hi _ m)))) (mul_ofRat _ _).1

end TSide


/-! ## Pieces along a map: the t-cuts u_k^q of a u-grid -/

/-- Pieces whose cuts are p 0, p 1, p 2, …, with height h k on the k-th. -/
def mapPieces (p h : Nat → Rat) : Nat → Nat → List (Rat × Rat × Rat × Rat)
  | _, 0 => []
  | i, c + 1 => (p (i + 1), p i, p (i + 1), h i) :: mapPieces p h (i + 1) c

theorem mapPieces_end (p h : Nat → Rat) : ∀ c i, pieceEnd (p i) (mapPieces p h i c) = p (i + c)
  | 0, i => by simp only [mapPieces, pieceEnd, Nat.add_zero]
  | c + 1, i => by
    simp only [mapPieces, pieceEnd]; rw [mapPieces_end p h c (i + 1)]
    rw [show i + 1 + c = i + (c + 1) by omega]

theorem mapPieces_sum (p h : Nat → Rat) : ∀ c i,
    pieceSum (p i) (mapPieces p h i c) = rsum (fun k => h (i + k) * (p (i + k + 1) - p (i + k))) c
  | 0, i => by simp only [mapPieces, pieceSum, rsum]
  | c + 1, i => by
    simp only [mapPieces, pieceSum]
    rw [mapPieces_sum p h c (i + 1), rsum_front]
    have e : ∀ k, i + 1 + k = i + (k + 1) := fun k => by omega
    simp only [e, Nat.add_zero]

theorem mapPieces_ok {A B : Rat} (p h : Nat → Rat) (N : Nat) (P : Rat → Rat → Rat → Prop)
    (hin : ∀ k, k ≤ N → A ≤ p k ∧ p k ≤ B) (hmono : ∀ k, k < N → p k ≤ p (k + 1))
    (hP : ∀ k, k < N → P (p k) (p (k + 1)) (h k)) :
    ∀ c i, i + c ≤ N → Pieces A B P (p i) (mapPieces p h i c)
  | 0, _, _ => by simp only [mapPieces, Pieces]
  | c + 1, i, hc => by
    simp only [mapPieces, Pieces]
    exact ⟨(hin i (by omega)).1, Rat.le_refl, hmono i (by omega), Rat.le_refl, (hin (i + 1) (by omega)).2,
      hP i (by omega), mapPieces_ok p h N P hin hmono hP c (i + 1) (by omega)⟩

/-- x ≤ y when, for every ε > 0, some fraction U sits over x and some fraction L under y with U − L ≤ ε. -/
theorem le_of_close_fraction_bounds {x y : Bracket}
    (h : ∀ ε : Rat, 0 < ε → ∃ L U, x ≤ ofRat U ∧ ofRat L ≤ y ∧ U - L ≤ ε) : x ≤ y := by
  intro k
  by_cases hc : x.lo k ≤ y.hi k
  · exact hc
  · obtain ⟨L, U, h1, h2, h3⟩ := h ((x.lo k - y.hi k) / 2) (by grind)
    have a1 : x.lo k ≤ U := h1 k
    have a2 : L ≤ y.hi k := h2 k
    grind

/-! ## The two box sums, term by term -/

theorem nonneg_pow {x : Rat} (x0 : 0 ≤ x) (k : Nat) : 0 ≤ x ^ k := (Moves.Limits.Gamma.pow_between x0 Rat.le_refl k).1

/-- One floor piece: q·(u-floor)·w is under (t-floor)·Δt, since Δt ≥ q·u^Q·w. -/
theorem floor_term {x w D M : Rat} (n Q : Nat) (x0 : 0 ≤ x) (M0 : 0 ≤ M)
    (hD : ((Q : Rat) + 1) * x ^ Q * w ≤ D) :
    ((Q : Rat) + 1) * (max (x ^ (n + Q)) 0 * M * w) ≤ x ^ n * M * D := by
  have pn := nonneg_pow x0 n
  have pQ := nonneg_pow x0 Q
  have e : max (x ^ (n + Q)) 0 = x ^ n * x ^ Q := by
    rw [pow_add_split]; have := Rat.mul_nonneg pn pQ; grind
  rw [e]
  have := Rat.mul_le_mul_of_nonneg_left hD (Rat.mul_nonneg pn M0)
  have e2 : ((Q : Rat) + 1) * (x ^ n * x ^ Q * M * w) = x ^ n * M * (((Q : Rat) + 1) * x ^ Q * w) := by grind
  rw [e2]; exact this

/-- One ceiling piece: (t-ceiling)·Δt is under q·(u-ceiling)·w, since Δt ≤ q·u^Q·w. -/
theorem ceiling_term {y w D H : Rat} (n Q : Nat) (y0 : 0 ≤ y) (H0 : 0 ≤ H)
    (hD : D ≤ ((Q : Rat) + 1) * y ^ Q * w) :
    y ^ n * H * D ≤ ((Q : Rat) + 1) * (y ^ (n + Q) * H * w) := by
  have pn := nonneg_pow y0 n
  have := Rat.mul_le_mul_of_nonneg_left hD (Rat.mul_nonneg pn H0)
  have e2 : ((Q : Rat) + 1) * (y ^ (n + Q) * H * w) = y ^ n * H * (((Q : Rat) + 1) * y ^ Q * w) := by
    rw [pow_add_split]; grind
  rw [e2]; exact this

/-- The t-cuts u_k^q of a u-grid run from α^q to β^q, in order. -/
theorem tCuts_ok (Q : Nat) {α β : Rat} (hα : 0 < α) (hαβ : α ≤ β) (N : Nat) (h : Nat → Rat)
    (P : Rat → Rat → Rat → Prop)
    (hP : ∀ k, k < boxCount N → P (boxPoint α β N k ^ (Q + 1)) (boxPoint α β N (k + 1) ^ (Q + 1)) (h k)) :
    Pieces (α ^ (Q + 1)) (β ^ (Q + 1)) P (α ^ (Q + 1))
        (mapPieces (fun k => boxPoint α β N k ^ (Q + 1)) h 0 (boxCount N)) ∧
      pieceEnd (α ^ (Q + 1)) (mapPieces (fun k => boxPoint α β N k ^ (Q + 1)) h 0 (boxCount N)) = β ^ (Q + 1) := by
  have ok := mapPieces_ok (A := α ^ (Q + 1)) (B := β ^ (Q + 1)) (fun k => boxPoint α β N k ^ (Q + 1)) h
    (boxCount N) P (fun k hk => pow_in Q hα (boxPoint_in hαβ N hk))
    (fun k hk => pow_le_pow_of_le (Rat.le_of_lt (lt_le_trans hα (boxPoint_in hαβ N (show k ≤ boxCount N by omega)).1))
      (boxPoint_mono hαβ N (by omega)) (Q + 1)) hP (boxCount N) 0 (by omega)
  have en := mapPieces_end (fun k => boxPoint α β N k ^ (Q + 1)) h (boxCount N) 0
  simp only [boxPoint_zero, Nat.zero_add, boxPoint_count] at ok en
  exact ⟨ok, en⟩

theorem tCuts_sum (Q : Nat) {α β : Rat} (N : Nat) (h : Nat → Rat) :
    pieceSum (α ^ (Q + 1)) (mapPieces (fun k => boxPoint α β N k ^ (Q + 1)) h 0 (boxCount N)) =
      rsum (fun k => h k * (boxPoint α β N (k + 1) ^ (Q + 1) - boxPoint α β N k ^ (Q + 1))) (boxCount N) := by
  have := mapPieces_sum (fun k => boxPoint α β N k ^ (Q + 1)) h (boxCount N) 0
  simp only [boxPoint_zero, Nat.zero_add] at this
  exact this

section Compare

variable (n Q : Nat) {α β : Rat} (hα : 0 < α) (hαβ : α ≤ β)

/-- Any floor grid sum of the u-side is under its area; any ceiling grid sum over it. -/
theorem uSide_between (N m : Nat) :
    ofRat (gridSum α β ((uSide n Q hα hαβ).floor m) N) ≤ (uSide n Q hα hαβ).toBoxHeights.area ∧
      (uSide n Q hα hαβ).toBoxHeights.area ≤ ofRat (gridSum α β ((uSide n Q hα hαβ).ceiling m) N) := by
  have hL := grid_pieces_from_start hαβ N ((uSide n Q hα hαβ).floor m) (IsFloorOn (uSide n Q hα hαβ).height)
    (fun k hk => (uSide n Q hα hαβ).floor_ok m _ _ (boxPoint_in hαβ N (show k ≤ boxCount N by omega)).1
      (boxPoint_mono hαβ N (by omega)) (boxPoint_in hαβ N (show k + 1 ≤ boxCount N by omega)).2)
  have hU := grid_pieces_from_start hαβ N ((uSide n Q hα hαβ).ceiling m) (IsCeilingOn (uSide n Q hα hαβ).height)
    (fun k hk => (uSide n Q hα hαβ).ceiling_ok m _ _ (boxPoint_in hαβ N (show k ≤ boxCount N by omega)).1
      (boxPoint_mono hαβ N (by omega)) (boxPoint_in hαβ N (show k + 1 ≤ boxCount N by omega)).2)
  rw [gridSum_eq_pieceSum, gridSum_eq_pieceSum]
  exact ⟨(uSide n Q hα hαβ).toBoxHeights.floor_sum_le_area hL (gridPieces_end' α β _ N),
    (uSide n Q hα hαβ).toBoxHeights.area_le_ceiling_sum hU (gridPieces_end' α β _ N)⟩

/-- q times a u-floor grid sum is under the t-area. -/
theorem scaled_floor_le_tArea (N m : Nat) :
    ofRat (((Q : Rat) + 1) * gridSum α β ((uSide n Q hα hαβ).floor m) N) ≤ tArea n Q hα hαβ := by
  have hc := tCuts_ok Q hα hαβ N (fun k => tFloor n Q hα hαβ m (boxPoint α β N k) (boxPoint α β N (k + 1)))
    (IsFloorOn (tSide n Q hα hαβ).height) (fun k hk =>
      tFloor_ok n Q hα hαβ m (boxPoint_in hαβ N (show k ≤ boxCount N by omega))
        (boxPoint_in hαβ N (show k + 1 ≤ boxCount N by omega)))
  refine Bracket.le_trans ?_ ((tSide n Q hα hαβ).toBoxHeights.floor_sum_le_area hc.1 hc.2)
  intro j
  show ((Q : Rat) + 1) * gridSum α β ((uSide n Q hα hαβ).floor m) N ≤ pieceSum _ _
  rw [tCuts_sum]
  unfold gridSum
  rw [← rsum_mul]
  apply rsum_ge_sum_le
  intro k hk
  have hx := boxPoint_in hαβ N (show k ≤ boxCount N by omega)
  have hy := boxPoint_in hαβ N (show k + 1 ≤ boxCount N by omega)
  have x0 : 0 ≤ boxPoint α β N k := Rat.le_of_lt (lt_le_trans hα hx.1)
  have hw := boxPoint_succ α β N k
  have hpow := (pow_succ_sub_between x0 (show boxPoint α β N k ≤ boxPoint α β N (k + 1) by
    have := boxWidth_nonneg hαβ N; grind) Q).1
  unfold RisingFalling.floor tFloor
  rw [loAt_of hx]
  have e : boxPoint α β N (k + 1) - boxPoint α β N k = boxWidth α β N := by grind
  rw [e] at hpow
  exact floor_term n Q x0 (by grind) hpow

/-- The t-area is under q times any u-ceiling grid sum. -/
theorem tArea_le_scaled_ceiling (N m : Nat) :
    tArea n Q hα hαβ ≤ ofRat (((Q : Rat) + 1) * gridSum α β ((uSide n Q hα hαβ).ceiling m) N) := by
  have hc := tCuts_ok Q hα hαβ N (fun k => tCeiling n Q hα hαβ m (boxPoint α β N k) (boxPoint α β N (k + 1)))
    (IsCeilingOn (tSide n Q hα hαβ).height) (fun k hk =>
      tCeiling_ok n Q hα hαβ m (boxPoint_in hαβ N (show k ≤ boxCount N by omega))
        (boxPoint_in hαβ N (show k + 1 ≤ boxCount N by omega)))
  refine Bracket.le_trans ((tSide n Q hα hαβ).toBoxHeights.area_le_ceiling_sum hc.1 hc.2) ?_
  intro j
  show pieceSum _ _ ≤ ((Q : Rat) + 1) * gridSum α β ((uSide n Q hα hαβ).ceiling m) N
  rw [tCuts_sum]
  unfold gridSum
  rw [← rsum_mul]
  apply rsum_ge_sum_le
  intro k hk
  have hx := boxPoint_in hαβ N (show k ≤ boxCount N by omega)
  have hy := boxPoint_in hαβ N (show k + 1 ≤ boxCount N by omega)
  have x0 : 0 ≤ boxPoint α β N k := Rat.le_of_lt (lt_le_trans hα hx.1)
  have y0 : 0 ≤ boxPoint α β N (k + 1) := Rat.le_of_lt (lt_le_trans hα hy.1)
  have hw := boxPoint_succ α β N k
  have hpow := (pow_succ_sub_between x0 (show boxPoint α β N k ≤ boxPoint α β N (k + 1) by
    have := boxWidth_nonneg hαβ N; grind) Q).2
  unfold RisingFalling.ceiling tCeiling
  rw [hiAt_of hy]
  have e : boxPoint α β N (k + 1) - boxPoint α β N k = boxWidth α β N := by grind
  rw [e] at hpow
  have H0 : (0 : Rat) ≤ hiAt (uSide n Q hα hαβ).falling m (boxPoint α β N k) := by
    rw [hiAt_of hx]; exact (uSide n Q hα hαβ).falling_nonneg _ _ m
  exact ceiling_term n Q y0 H0 hpow

/-- Floor and ceiling q-sums close in on each other. -/
theorem scaled_sums_close (ε : Rat) (hε : 0 < ε) : ∃ N m,
    ((Q : Rat) + 1) * gridSum α β ((uSide n Q hα hαβ).ceiling m) N -
      ((Q : Rat) + 1) * gridSum α β ((uSide n Q hα hαβ).floor m) N ≤ ε := by
  have hq : (0 : Rat) < (Q : Rat) + 1 := by have : (0 : Rat) ≤ (Q : Rat) := (by exact_mod_cast Nat.zero_le Q); grind
  obtain ⟨N, hN⟩ := (uSide n Q hα hαβ).closes (ε * ((Q : Rat) + 1)⁻¹) (Rat.mul_pos hε (inv_pos_rat hq))
  obtain ⟨m, hm⟩ := hN N (Nat.le_refl N)
  refine ⟨N, m, ?_⟩
  have h1 := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt hq)
  have h2 := mul_inv_one hq
  have e : ((Q : Rat) + 1) * (ε * ((Q : Rat) + 1)⁻¹) = ε := by
    rw [show ((Q : Rat) + 1) * (ε * ((Q : Rat) + 1)⁻¹) = ε * (((Q : Rat) + 1) * ((Q : Rat) + 1)⁻¹) by grind, h2]; grind
  rw [e] at h1
  grind

/-- **yield equal area by power substitution** (candidate move, query level).

    Layman's: stretching the ruler by t = u^q changes an area only by the stretch: the area of Γ's height
    t^(s−1)·e^(−t), s = (n + 1)/q, between α^q and β^q is q times the area of u^n·e^(−u^q) between α and β.
    Use it to move an area from the t-ruler to the u-ruler, where the heights are fractions.

    Formal: for 0 < α ≤ β, q = Q + 1, with t-heights t^(n/q)·t^(−Q/q)·e^(−t) on [α^q, β^q] (fraction powers of
    pages 9.2.5.4.24 and 9.2.5.4.25), their box area ≈ q · ∫_α^β u^n e^(−u^q) du (the number curve of page
    9.2.5.4.21 restricted to [α, β]). Known: change of variables, ∫ f(t) dt = ∫ f(φ(u)) φ′(u) du.
    Mathlib: `intervalIntegral.integral_comp_mul_deriv`. -/
theorem yield_equal_area_by_power_substitution :
    tArea n Q hα hαβ ≈ scale ((Q : Rat) + 1) ((uCurve n Q hα hαβ).area hαβ) := by
  have hq : (0 : Rat) ≤ (Q : Rat) + 1 := by have : (0 : Rat) ≤ (Q : Rat) := (by exact_mod_cast Nat.zero_le Q); grind
  refine equal_trans ?_ (equal_symm (scale_congr_of_nonneg hq (uCurve_area_equal_uSide n Q hα hαβ)))
  constructor
  · apply le_of_close_fraction_bounds
    intro ε hε
    obtain ⟨N, m, h⟩ := scaled_sums_close n Q hα hαβ ε hε
    exact ⟨_, _, tArea_le_scaled_ceiling n Q hα hαβ N m,
      ofRat_le_scale hq (uSide_between n Q hα hαβ N m).1, h⟩
  · apply le_of_close_fraction_bounds
    intro ε hε
    obtain ⟨N, m, h⟩ := scaled_sums_close n Q hα hαβ ε hε
    exact ⟨_, _, scale_le_ofRat hq (uSide_between n Q hα hαβ N m).2,
      scaled_floor_le_tArea n Q hα hαβ N m, h⟩

end Compare

end Moves.Limits.GammaTForm
