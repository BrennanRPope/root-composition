import FusedAlgebra.Foundations.Lean_9_2_5_4_24__FractionPowers

/-!
# Negative powers t^(−p/q) (page 9.2.5.4.25)

Brennan, Dec 14, 2026: "Yes, build those" (negative powers, then Γ written as an integral over t). For a number
x ≥ c > 0, one over x is a number (`invNum`): its cuts are one over x's cuts the other way round, and the bottom one is
kept from 0 by c/2. Then t^(−p/q) = 1 / t^(p/q) (`fracPowNeg`) for a fraction t > 0, and the rules follow from one
fact: a number has only one inverse (`inv_unique`).

Proved here: x · (1/x) = 1; 1/(xy) = (1/x)(1/y); bigger number, smaller inverse; t^(p/q) rises with t and t^(−p/q)
falls; t^(−p/q) · t^(p/q) = 1; t^(−a) t^(−b) = t^(−(a+b)) and t^(a+b) t^(−b) = t^a; t^(−p/q) depends only on the
fraction; the q-th root of u^q is u (so (u^q)^(p/q) = u^p exactly); check 4^(−1/2) = 1/2.

Known math, all of it. Mathlib: `Real.rpow_neg`, `inv_inv`, `mul_inv`, `NNReal.rpow`. Ours: on brackets of fractions in
core Lean, no `sorry`.
-/

namespace Moves.Limits.NegativePowers

open Moves.Limits Moves.Limits.Bracket Moves.Limits.FractionPowers Moves.Limits.ToInfinity Moves

/-! ## One over a number -/

theorem le_hi_of_ofRat_le {x : Bracket Rat} {c : Rat} (hx : ofRat c ≤ x) (n : Nat) : c ≤ x.hi n := hx n

theorem inv_pos_rat {p : Rat} (hp : 0 < p) : 0 < p⁻¹ := yield_inverse_keeps_sign_above_zero .strict hp

theorem mul_inv_one {p : Rat} (hp : 0 < p) : p * p⁻¹ = 1 := by
  have h := yield_equal_one_from_product_with_inverse .second p (by grind)
  simp only [ProductInput.inverseProductIsOne] at h; exact h

/-- 1/p − 1/q ≤ (q − p) / (c d) when p ≥ c > 0 and q ≥ d > 0, with q ≥ p. -/
theorem inv_sub_inv_le {p q c d : Rat} (hc : 0 < c) (hd : 0 < d) (hp : c ≤ p) (hq : d ≤ q) (hpq : p ≤ q) :
    p⁻¹ - q⁻¹ ≤ (q - p) * (c⁻¹ * d⁻¹) := by
  have hp0 : 0 < p := by grind
  have hq0 : 0 < q := by grind
  have ip := inv_le_inv_of_le hc hp
  have iq := inv_le_inv_of_le hd hq
  have ep := mul_inv_one hp0
  have eq := mul_inv_one hq0
  have pi0 := inv_pos_rat hp0
  have qi0 := inv_pos_rat hq0
  -- p⁻¹ − q⁻¹ = (q − p) · p⁻¹ q⁻¹
  have e : p⁻¹ - q⁻¹ = (q - p) * (p⁻¹ * q⁻¹) := by
    have a : (q - p) * (p⁻¹ * q⁻¹) = (q * q⁻¹) * p⁻¹ - (p * p⁻¹) * q⁻¹ := by grind
    rw [a, ep, eq]; grind
  rw [e]
  have w : 0 ≤ q - p := by grind
  have m1 := yield_product_monotone_in_one_input .weak .first ip (Rat.le_of_lt qi0)
  simp only [ProductInput.withFactor] at m1
  have m2 := yield_product_monotone_in_one_input .weak .second iq (Rat.le_of_lt (inv_pos_rat hc))
  simp only [ProductInput.withFactor] at m2
  have m3 := yield_product_monotone_in_one_input .weak .second (Rat.le_trans m1 m2) w
  simp only [ProductInput.withFactor] at m3
  exact m3

/-- **One over a number** x ≥ c > 0. The bottom cut is 1 over x's top cut; the top cut is 1 over x's bottom cut,
    with the bottom cut held up to at least c/2 so it never divides by 0. -/
def invNum (x : Bracket Rat) (c : Rat) (hc : 0 < c) (hx : ofRat c ≤ x) : Bracket Rat where
  lo n := (x.hi n)⁻¹
  hi n := (max (x.lo n) (c / 2))⁻¹
  lo_le_hi n := by
    have h1 := le_hi_of_ofRat_le hx n
    have h2 := x.lo_le_hi n
    exact inv_le_inv_of_le (show 0 < max (x.lo n) (c / 2) by grind) (by grind)
  lo_up n := by
    have h1 := le_hi_of_ofRat_le hx (n + 1)
    exact inv_le_inv_of_le (by grind) (x.hi_down n)
  hi_down n := by
    have h := x.lo_up n
    exact inv_le_inv_of_le (show 0 < max (x.lo n) (c / 2) by grind) (by grind)
  narrows ε hε := by
    have hc2 : 0 < c / 2 := by grind
    have hk : 0 < ε * (c / 2 * c) := Rat.mul_pos hε (Rat.mul_pos hc2 hc)
    obtain ⟨n, hn⟩ := x.narrows _ hk
    refine ⟨n, ?_⟩
    have h1 := le_hi_of_ofRat_le hx n
    have h2 := x.lo_le_hi n
    have b := inv_sub_inv_le hc2 hc (show c / 2 ≤ max (x.lo n) (c / 2) by grind) h1 (by grind)
    have w : x.hi n - max (x.lo n) (c / 2) ≤ ε * (c / 2 * c) := by grind
    have hw0 : 0 ≤ x.hi n - max (x.lo n) (c / 2) := by grind
    have m := yield_product_monotone_in_one_input .weak .second w
      (Rat.le_of_lt (Rat.mul_pos (inv_pos_rat hc2) (inv_pos_rat hc)))
    simp only [ProductInput.withFactor] at m
    have m' : (c / 2)⁻¹ * c⁻¹ * (x.hi n - max (x.lo n) (c / 2)) ≤ (c / 2)⁻¹ * c⁻¹ * (ε * (c / 2 * c)) := m
    have e : (c / 2)⁻¹ * c⁻¹ * (ε * (c / 2 * c)) = ε * ((c / 2) * (c / 2)⁻¹) * (c * c⁻¹) := by grind
    rw [e, mul_inv_one hc2, mul_inv_one hc] at m'
    grind

theorem invNum_holds_lo (x : Bracket Rat) {c : Rat} (hc : 0 < c) (hx : ofRat c ≤ x) (n : Nat) :
    (invNum x c hc hx).Holds n (x.hi n)⁻¹ := ⟨Rat.le_refl, (invNum x c hc hx).lo_le_hi n⟩

/-- x · (1/x) = 1. -/
theorem mul_invNum (x : Bracket Rat) {c : Rat} (hc : 0 < c) (hx : ofRat c ≤ x) :
    mul x (invNum x c hc hx) ≈ ofRat (1 : Rat) := by
  apply (equal_ofRat_iff _ _).2
  intro n
  have h := mul_holds (holds_hi' x n) (invNum_holds_lo x hc hx n)
  have h1 := le_hi_of_ofRat_le hx n
  rw [mul_inv_one (show 0 < x.hi n by grind)] at h
  exact h

/-- **A number has only one inverse**: if x · y = 1 then y = 1/x. -/
theorem inv_unique {x y : Bracket Rat} {c : Rat} (hc : 0 < c) (hx : ofRat c ≤ x) (h : mul x y ≈ ofRat (1 : Rat)) :
    y ≈ invNum x c hc hx :=
  -- y = y·1 = y·(x·(1/x)) = (y·x)·(1/x) = 1·(1/x)
  equal_trans (equal_symm (mul_one y))
    (equal_trans (mul_congr (equal_refl y) (equal_symm (mul_invNum x hc hx)))
      (equal_trans (equal_symm (mul_assoc _ _ _))
        (equal_trans (mul_congr (equal_trans (mul_comm _ _) h) (equal_refl _))
          (equal_trans (mul_comm _ _) (mul_one _)))))

/-- Equal numbers have equal inverses, whatever floors were used. -/
theorem invNum_congr {x x' : Bracket Rat} {c c' : Rat} (hc : 0 < c) (hc' : 0 < c') (hx : ofRat c ≤ x)
    (hx' : ofRat c' ≤ x') (h : x ≈ x') : invNum x c hc hx ≈ invNum x' c' hc' hx' :=
  inv_unique hc' hx' (equal_trans (mul_congr (equal_symm h) (equal_refl _)) (mul_invNum x hc hx))

/-- Products of numbers ≥ c and ≥ d are ≥ c·d. -/
theorem ofRat_mul_le {x y : Bracket Rat} {c d : Rat} (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : ofRat c ≤ x) (hy : ofRat d ≤ y) :
    ofRat (c * d) ≤ mul x y := by
  intro n
  have h := mul_holds (holds_hi' x n) (holds_hi' y n)
  have m := yield_product_monotone_in_one_input .weak .first (le_hi_of_ofRat_le hx n) hd
  simp only [ProductInput.withFactor] at m
  have m2 := yield_product_monotone_in_one_input .weak .second (le_hi_of_ofRat_le hy n)
    (Rat.le_trans hc (le_hi_of_ofRat_le hx n))
  simp only [ProductInput.withFactor] at m2
  show c * d ≤ _
  exact Rat.le_trans m (Rat.le_trans m2 h.2)

/-- 1/(xy) = (1/x)(1/y). -/
theorem invNum_mul {x y : Bracket Rat} {c d : Rat} (hc : 0 < c) (hd : 0 < d) (hx : ofRat c ≤ x) (hy : ofRat d ≤ y) :
    invNum (mul x y) (c * d) (Rat.mul_pos hc hd) (ofRat_mul_le (Rat.le_of_lt hc) (Rat.le_of_lt hd) hx hy) ≈
      mul (invNum x c hc hx) (invNum y d hd hy) := by
  apply equal_symm
  apply inv_unique
  -- (xy)(x⁻¹y⁻¹) = (x x⁻¹)(y y⁻¹) = 1
  have r : mul (mul x y) (mul (invNum x c hc hx) (invNum y d hd hy)) ≈
      mul (mul x (invNum x c hc hx)) (mul y (invNum y d hd hy)) :=
    yield_equal_by_shared_point_at_every_step _ _ fun n =>
      ⟨x.lo n * y.lo n * ((invNum x c hc hx).lo n * (invNum y d hd hy).lo n),
        mul_holds (mul_holds (holds_lo x n) (holds_lo y n)) (mul_holds (holds_lo _ n) (holds_lo _ n)),
        by rw [show x.lo n * y.lo n * ((invNum x c hc hx).lo n * (invNum y d hd hy).lo n) =
              x.lo n * (invNum x c hc hx).lo n * (y.lo n * (invNum y d hd hy).lo n) by grind]
           exact mul_holds (mul_holds (holds_lo x n) (holds_lo _ n)) (mul_holds (holds_lo y n) (holds_lo _ n))⟩
  refine equal_trans r (equal_trans (mul_congr (mul_invNum x hc hx) (mul_invNum y hd hy)) ?_)
  have := mul_ofRat_equal (1 : Rat) 1
  rwa [show (1 : Rat) * 1 = 1 by decide +kernel] at this

/-- **Bigger number, smaller inverse.** -/
theorem invNum_anti {x y : Bracket Rat} {c d : Rat} (hc : 0 < c) (hd : 0 < d) (hx : ofRat c ≤ x) (hy : ofRat d ≤ y)
    (h : x ≤ y) : invNum y d hd hy ≤ invNum x c hc hx := by
  intro n
  show (y.hi n)⁻¹ ≤ (max (x.lo n) (c / 2))⁻¹
  have h1 := le_hi_of_ofRat_le hx n
  have h2 := le_hi_of_ofRat_le hy n
  have h3 : x.lo n ≤ y.hi n := h n
  have h4 := le_hi_of_ofRat_le (le_trans hx h) n
  exact inv_le_inv_of_le (show 0 < max (x.lo n) (c / 2) by grind) (by grind)

theorem invNum_nonneg (x : Bracket Rat) {c : Rat} (hc : 0 < c) (hx : ofRat c ≤ x) : ofRat (0 : Rat) ≤ invNum x c hc hx := by
  intro n
  show (0 : Rat) ≤ (max (x.lo n) (c / 2))⁻¹
  exact Rat.le_of_lt (inv_pos_rat (show 0 < max (x.lo n) (c / 2) by grind))

/-- One over a fraction is one over it. -/
theorem invNum_ofRat {p : Rat} (hp : 0 < p) (hx : ofRat p ≤ ofRat p) :
    invNum (ofRat p) p hp hx ≈ ofRat p⁻¹ := by
  apply equal_symm; apply inv_unique
  have := mul_ofRat_equal p p⁻¹
  rwa [mul_inv_one hp] at this

/-! ## Powers rise -/

/-- **Bigger number, bigger power** (for numbers ≥ 0). -/
theorem powNum_le_powNum {x y : Bracket Rat} (hx : ofRat (0 : Rat) ≤ x) (h : x ≤ y) (k : Nat) : powNum x k ≤ powNum y k := by
  intro n
  have hy : ofRat (0 : Rat) ≤ y := le_trans hx h
  have px := powNum_holds (holds_hi' x n) k
  have py := powNum_holds (holds_hi' y n) k
  have h0 : (0 : Rat) ≤ x.hi n := hx n
  -- point max(x.lo, 0) for x, y.hi for y
  have qx : x.Holds n (max (x.lo n) 0) := ⟨by grind, by have := x.lo_le_hi n; grind⟩
  have pqx := powNum_holds qx k
  have hxy : max (x.lo n) 0 ≤ y.hi n := by
    have a : x.lo n ≤ y.hi n := h n; have b : (0 : Rat) ≤ y.hi n := hy n; grind
  have e := pow_le_pow_of_le (show (0 : Rat) ≤ max (x.lo n) 0 by grind) hxy k
  exact Rat.le_trans pqx.1 (Rat.le_trans e py.2)

/-- The q-th root rises with T. -/
theorem rootNum_le_rootNum (Q : Nat) {T T' : Rat} (hT : 0 ≤ T) (hT' : 0 ≤ T') (h : T ≤ T') :
    rootNum Q T hT ≤ rootNum Q T' hT' :=
  le_of_powNum_le (rootNum_nonneg Q hT) (rootNum_nonneg Q hT') Q
    (le_of_equal_le (equal_symm (rootNum_pow Q hT)) (equal_symm (rootNum_pow Q hT')) (fun _ => h))

/-- **t^(p/q) rises with t.** -/
theorem fracPow_le_fracPow {T T' : Rat} (hT : 0 ≤ T) (hT' : 0 ≤ T') (h : T ≤ T') (p Q : Nat) :
    fracPow T hT p Q ≤ fracPow T' hT' p Q :=
  powNum_le_powNum (rootNum_nonneg Q hT) (rootNum_le_rootNum Q hT hT' h) p

theorem fracPow_nonneg {T : Rat} (hT : 0 ≤ T) (p Q : Nat) : ofRat (0 : Rat) ≤ fracPow T hT p Q :=
  powNum_nonneg (rootNum_nonneg Q hT) p

/-- **The q-th root of u^q is u**, for a fraction u ≥ 0; so (u^q)^(p/q) = u^p exactly. -/
theorem fracPow_of_power {u : Rat} (hu : 0 ≤ u) (p Q : Nat) (hT : 0 ≤ u ^ (Q + 1)) :
    fracPow (u ^ (Q + 1)) hT p Q ≈ ofRat (u ^ p) := by
  have r : ofRat u ≈ rootNum Q (u ^ (Q + 1)) hT := equal_root_of_pow (fun _ => hu) Q hT (powNum_ofRat u (Q + 1))
  exact equal_trans (powNum_congr (equal_symm r) p) (powNum_ofRat u p)

/-- A floor for t^(p/q) when t > 0: m^p, with m = t/(1 + t) (m ≤ 1 and m ≤ t, so m^q ≤ t). -/
def powFloor (T : Rat) (p : Nat) : Rat := (T * (1 + T)⁻¹) ^ p

theorem floor_facts {T : Rat} (hT : 0 < T) : 0 < T * (1 + T)⁻¹ ∧ T * (1 + T)⁻¹ ≤ 1 ∧ T * (1 + T)⁻¹ ≤ T := by
  have h1 : 0 < 1 + T := by grind
  have i0 := inv_pos_rat h1
  have e := mul_inv_one h1
  have pos := Rat.mul_pos hT i0
  -- T (1+T)⁻¹ ≤ 1 since T ≤ 1 + T
  have a := yield_product_monotone_in_one_input .weak .first (show T ≤ 1 + T by grind) (Rat.le_of_lt i0)
  simp only [ProductInput.withFactor] at a
  rw [e] at a
  -- (1+T)⁻¹ ≤ 1, so T (1+T)⁻¹ ≤ T
  have b : (1 + T)⁻¹ ≤ 1 := by
    have := inv_le_inv_of_le (show (0 : Rat) < 1 by decide) (show 1 ≤ 1 + T by grind)
    rwa [show (1 : Rat)⁻¹ = 1 by decide +kernel] at this
  have c := yield_product_monotone_in_one_input .weak .second b (Rat.le_of_lt hT)
  simp only [ProductInput.withFactor] at c
  exact ⟨pos, a, by grind⟩

theorem pow_le_self_of_le_one {m : Rat} (h0 : 0 ≤ m) (h1 : m ≤ 1) : ∀ Q : Nat, m ^ (Q + 1) ≤ m
  | 0 => by rw [Rat.pow_succ, Rat.pow_zero]; grind
  | Q + 1 => by
    have ih := pow_le_self_of_le_one h0 h1 Q
    have := yield_product_monotone_in_one_input .weak .first ih h0
    simp only [ProductInput.withFactor] at this
    have m2 := yield_product_monotone_in_one_input .weak .second h1 h0
    simp only [ProductInput.withFactor] at m2
    rw [Rat.pow_succ]; grind

theorem powFloor_pos {T : Rat} (hT : 0 < T) (p : Nat) : 0 < powFloor T p :=
  yield_product_keeps_sign_above_zero_power .strict (floor_facts hT).1

/-- t^(p/q) ≥ (t/(1 + t))^p > 0 for t > 0. -/
theorem powFloor_le_fracPow {T : Rat} (hT : 0 < T) (p Q : Nat) :
    ofRat (powFloor T p) ≤ fracPow T (Rat.le_of_lt hT) p Q := by
  have ff := floor_facts hT
  have m0 : ofRat (0 : Rat) ≤ ofRat (T * (1 + T)⁻¹) := fun _ => Rat.le_of_lt ff.1
  have r : ofRat (T * (1 + T)⁻¹) ≤ rootNum Q T (Rat.le_of_lt hT) := by
    apply le_of_powNum_le m0 (rootNum_nonneg Q _) Q
    refine le_of_equal_le (equal_symm (powNum_ofRat _ (Q + 1))) (equal_symm (rootNum_pow Q _)) ?_
    intro _
    exact Rat.le_trans (pow_le_self_of_le_one (Rat.le_of_lt ff.1) ff.2.1 Q) ff.2.2
  exact le_of_equal_le (powNum_ofRat _ p) (equal_refl _) (powNum_le_powNum m0 r p)

/-! ## t^(−p/q) -/

/-- **t^(−p/q)** for a fraction t > 0: one over t^(p/q). -/
def fracPowNeg (T : Rat) (hT : 0 < T) (p Q : Nat) : Bracket Rat :=
  invNum (fracPow T (Rat.le_of_lt hT) p Q) (powFloor T p) (powFloor_pos hT p) (powFloor_le_fracPow hT p Q)

/-- t^(−p/q) · t^(p/q) = 1. -/
theorem fracPowNeg_mul_fracPow (T : Rat) (hT : 0 < T) (p Q : Nat) :
    mul (fracPowNeg T hT p Q) (fracPow T (Rat.le_of_lt hT) p Q) ≈ ofRat (1 : Rat) :=
  equal_trans (mul_comm _ _) (mul_invNum _ _ _)

/-- **t^(−p/q) depends only on the fraction**: t^(−kp/kq) = t^(−p/q). -/
theorem fracPowNeg_depends_only_on_fraction (T : Rat) (hT : 0 < T) (p Q K : Nat) :
    fracPowNeg T hT ((K + 1) * p) ((K + 1) * Q + K) ≈ fracPowNeg T hT p Q :=
  invNum_congr _ _ _ _ (fracPow_depends_only_on_fraction T _ p Q K)

/-- **Negative exponents add**: t^(−a) · t^(−b) = t^(−(a+b)), over any two denominators. -/
theorem fracPowNeg_mul (T : Rat) (hT : 0 < T) (p Q p' Q' : Nat) :
    mul (fracPowNeg T hT p Q) (fracPowNeg T hT p' Q') ≈
      fracPowNeg T hT ((Q' + 1) * p + (Q + 1) * p') ((Q' + 1) * Q + Q') :=
  equal_trans (equal_symm (invNum_mul _ _ _ _))
    (invNum_congr _ _ _ _ (fracPow_mul T _ p Q p' Q'))

/-- **t^(a+b) · t^(−b) = t^a** (same denominator; put any two fractions over one first). -/
theorem fracPow_mul_fracPowNeg (T : Rat) (hT : 0 < T) (a b Q : Nat) :
    mul (fracPow T (Rat.le_of_lt hT) (a + b) Q) (fracPowNeg T hT b Q) ≈ fracPow T (Rat.le_of_lt hT) a Q :=
  -- t^(a+b) t^(−b) = (t^a t^b) t^(−b) = t^a (t^b t^(−b)) = t^a
  equal_trans (mul_congr (equal_symm (fracPow_mul_same_denominator T _ a b Q)) (equal_refl _))
    (equal_trans (mul_assoc _ _ _)
      (equal_trans (mul_congr (equal_refl _) (mul_invNum _ _ _)) (mul_one _)))

/-- **t^(−p/q) falls as t rises.** -/
theorem fracPowNeg_anti {T T' : Rat} (hT : 0 < T) (hT' : 0 < T') (h : T ≤ T') (p Q : Nat) :
    fracPowNeg T' hT' p Q ≤ fracPowNeg T hT p Q :=
  invNum_anti _ _ _ _ (fracPow_le_fracPow _ _ h p Q)

theorem fracPowNeg_nonneg (T : Rat) (hT : 0 < T) (p Q : Nat) : ofRat (0 : Rat) ≤ fracPowNeg T hT p Q :=
  invNum_nonneg _ _ _

/-- (u^q)^(−p/q) = 1/u^p exactly, for a fraction u > 0. -/
theorem fracPowNeg_of_power {u : Rat} (hu : 0 < u) (p Q : Nat) (hT : 0 < u ^ (Q + 1)) :
    fracPowNeg (u ^ (Q + 1)) hT p Q ≈ ofRat (u ^ p)⁻¹ := by
  have hp : 0 < u ^ p := yield_product_keeps_sign_above_zero_power .strict hu
  apply equal_symm
  apply inv_unique (powFloor_pos hT p) (powFloor_le_fracPow hT p Q)
  refine equal_trans (mul_congr (fracPow_of_power (Rat.le_of_lt hu) p Q _) (equal_refl _)) ?_
  have := mul_ofRat_equal (u ^ p) (u ^ p)⁻¹
  rwa [mul_inv_one hp] at this

/-- Check: **4^(−1/2) = 1/2.** -/
theorem fracPowNeg_four_half_equal_half : fracPowNeg 4 (by decide +kernel) 1 1 ≈ ofRat (1 / 2 : Rat) := by
  apply equal_symm
  apply inv_unique (powFloor_pos (by decide +kernel) 1) (powFloor_le_fracPow (by decide +kernel) 1 1)
  refine equal_trans (mul_congr fracPow_four_half_equal_two (equal_refl _)) ?_
  have := mul_ofRat_equal (2 : Rat) (1 / 2)
  rwa [show (2 : Rat) * (1 / 2) = 1 by decide +kernel] at this

end Moves.Limits.NegativePowers
