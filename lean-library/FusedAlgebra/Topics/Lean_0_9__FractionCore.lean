/-
  0.9 Fractions underneath: what stays exact and what becomes a limit
  ===================================================================

  Companion: topics/0__trunk/0_9__fractions-underneath/README.md and checks.py. Core Lean 4.37.0-rc1 only
  (no mathlib), no `sorry`. Every number is a whole number or a fraction (`Rat`); no real number is used.

  Brennan, Dec 8, 2026, 00:57 CT (main chat): "Let's correct the smoothness assumption next". His plan
  (Dec 7 call): a finite or rational core, with real-number (smooth) models proved as its limit; "I think
  space is grainy underneath, so we definitely don't wanna assume that it's smooth" (Dec 4).

  What this file shows, on fractions alone:
    A. Turns. Turns of a cell (value pairs c² + s² = 1) with fraction parts close under multiplication
       (`turn_closed`), and every fraction t gives one, with sine sp t = 2t/(1 + t²) (`turn_param`).
    B. Boosts. A change to a moving frame with fraction parts (g² − h² = 1) closes under composition
       (`boost_closed`), keeps t² − x² (`boost_keeps_interval`), comes from any fraction half-speed t
       (`boost_param`) with speed sp t (`boost_speed`), and half-speeds compose by velocity addition, the
       operation at its wall (`boost_half`). So the relativity principle holds exactly on fractions.
    C. The limit. Exact fraction boosts and turns come within 2/N of every speed and every sine, for every N
       (`boosts_dense`, by a discrete intermediate-value step `ivt` and the bounds `sp_mono`, `sp_lip`).
    D. Only limits. Some smooth values are never exact on fractions: a boost at half light speed
       (`half_speed_not_exact`), an eighth of a turn (`eighth_turn_not_exact`) and Tsirelson's 2√2
       (`tsirelson_not_exact`), all from "no fraction squares to 2 or 3" (`no_rat_root2`, `no_rat_root3`).

  Known vs new: rational points on the circle and hyperbola (Diophantus; the half-angle substitution), the
  rational Lorentz group and its density, and the irrationality of √2 and √3 are classical. Ours: reading
  them as the fraction core of axioms 2 and 6, with the smooth statements as their limit.
-/

namespace FractionCore

/-- A fraction times itself is never negative. -/
theorem sq_nonneg (c : Rat) : 0 ≤ c * c := by
  rcases @Rat.le_total 0 c with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -c := by grind
    have := Rat.mul_nonneg h' h'; grind

/-! ## A. Turns with fraction parts -/

/-- Multiplying two turns (c, s): complex multiplication. -/
def tmul (x y : Rat × Rat) : Rat × Rat := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
/-- Turns with fraction parts close under multiplication. -/
theorem turn_closed (x y : Rat × Rat) (hx : x.1 * x.1 + x.2 * x.2 = 1) (hy : y.1 * y.1 + y.2 * y.2 = 1) :
    (tmul x y).1 * (tmul x y).1 + (tmul x y).2 * (tmul x y).2 = 1 := by
  simp only [tmul]
  have : (x.1 * y.1 - x.2 * y.2) * (x.1 * y.1 - x.2 * y.2) + (x.1 * y.2 + x.2 * y.1) * (x.1 * y.2 + x.2 * y.1)
      = (x.1 * x.1 + x.2 * x.2) * (y.1 * y.1 + y.2 * y.2) := by grind
  rw [this, hx, hy, Rat.mul_one]
/-- Every fraction t gives a turn with fraction parts (the half-angle substitution). -/
theorem turn_param (t : Rat) :
    ((1 - t * t) / (1 + t * t)) * ((1 - t * t) / (1 + t * t)) + (2 * t / (1 + t * t)) * (2 * t / (1 + t * t)) = 1 := by
  have h : 1 + t * t ≠ 0 := by have := sq_nonneg t; grind
  grind

/-! ## B. Boosts with fraction parts -/

/-- Composing two changes of moving frame (g, h), g² − h² = 1. -/
def bmul (x y : Rat × Rat) : Rat × Rat := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
/-- Boosts with fraction parts close under composition. -/
theorem boost_closed (x y : Rat × Rat) (hx : x.1 * x.1 - x.2 * x.2 = 1) (hy : y.1 * y.1 - y.2 * y.2 = 1) :
    (bmul x y).1 * (bmul x y).1 - (bmul x y).2 * (bmul x y).2 = 1 := by
  simp only [bmul]
  have : (x.1 * y.1 + x.2 * y.2) * (x.1 * y.1 + x.2 * y.2) - (x.1 * y.2 + x.2 * y.1) * (x.1 * y.2 + x.2 * y.1)
      = (x.1 * x.1 - x.2 * x.2) * (y.1 * y.1 - y.2 * y.2) := by grind
  rw [this, hx, hy, Rat.mul_one]

/-- A boost keeps t² − x² for every event (t, x) with fraction coordinates. -/
theorem boost_keeps_interval (g h t x : Rat) (hb : g * g - h * h = 1) :
    (g * t + h * x) * (g * t + h * x) - (h * t + g * x) * (h * t + g * x) = t * t - x * x := by
  have : (g * t + h * x) * (g * t + h * x) - (h * t + g * x) * (h * t + g * x) = (g * g - h * h) * (t * t - x * x) := by
    grind
  rw [this, hb, Rat.one_mul]

/-- Every fraction half-speed t (t² ≠ 1) gives a boost with fraction parts. -/
theorem boost_param (t : Rat) (h : t * t ≠ 1) :
    ((1 + t * t) / (1 - t * t)) * ((1 + t * t) / (1 - t * t)) - (2 * t / (1 - t * t)) * (2 * t / (1 - t * t)) = 1 := by
  have h' : 1 - t * t ≠ 0 := by grind
  grind
/-- The speed h/g of that boost is sp t = 2t/(1 + t²). -/
theorem boost_speed (t : Rat) (h : t * t ≠ 1) :
    (2 * t / (1 - t * t)) / ((1 + t * t) / (1 - t * t)) = 2 * t / (1 + t * t) := by
  have h1 : 1 - t * t ≠ 0 := by grind
  have h2 : 1 + t * t ≠ 0 := by have := sq_nonneg t; grind
  grind

/-- Half-speeds compose by velocity addition, u = (s + t)/(1 + s·t), the operation at its wall. -/
theorem boost_half (s t : Rat) (hs : s * s ≠ 1) (ht : t * t ≠ 1) (hst : 1 + s * t ≠ 0) :
    let u := (s + t) / (1 + s * t)
    bmul ((1 + s * s) / (1 - s * s), 2 * s / (1 - s * s)) ((1 + t * t) / (1 - t * t), 2 * t / (1 - t * t))
      = ((1 + u * u) / (1 - u * u), 2 * u / (1 - u * u)) := by
  intro u
  have hs' : 1 - s * s ≠ 0 := by grind
  have ht' : 1 - t * t ≠ 0 := by grind
  have hu : 1 - u * u ≠ 0 := by
    have : 1 - u * u = (1 - s * s) * (1 - t * t) / ((1 + s * t) * (1 + s * t)) := by simp only [u]; grind
    rw [this]; grind
  simp only [bmul, Prod.mk.injEq, u] at *
  constructor <;> grind

/-! ## C. The limit: exact fraction boosts and turns come within 2/N of every speed -/

/-- The speed of half-speed t, and the sine of the turn with half-angle tangent t. -/
def sp (t : Rat) : Rat := 2 * t / (1 + t * t)
/-- 1 + x² is positive. -/
theorem den_pos (x : Rat) : 0 < 1 + x * x := by have := sq_nonneg x; grind
/-- The gap between two speeds. -/
theorem sp_diff (x y : Rat) : sp y - sp x = 2 * (y - x) * (1 - x * y) / ((1 + x * x) * (1 + y * y)) := by
  have hx := den_pos x; have hy := den_pos y
  simp only [sp]; grind
/-- a ≤ c·D gives a/D ≤ c for positive D. -/
theorem div_le_of (a c D : Rat) (hD : 0 < D) (h : a ≤ c * D) : a / D ≤ c := by
  rcases @Rat.le_total (a / D) c with h1 | h1
  · exact h1
  · rcases Rat.le_iff_lt_or_eq.mp h1 with h2 | h2
    · exact absurd ((Rat.lt_div_iff hD).mp h2) (by grind)
    · grind
/-- c·D ≤ a gives c ≤ a/D for positive D. -/
theorem le_div_of (a c D : Rat) (hD : 0 < D) (h : c * D ≤ a) : c ≤ a / D := by
  rcases @Rat.le_total c (a / D) with h1 | h1
  · exact h1
  · rcases Rat.le_iff_lt_or_eq.mp h1 with h2 | h2
    · exact absurd ((Rat.div_lt_iff hD).mp h2) (by grind)
    · grind
/-- Speed grows with half-speed on [0, 1]. -/
theorem sp_mono (x y : Rat) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : sp x ≤ sp y := by
  have hD : 0 < (1 + x * x) * (1 + y * y) := Rat.mul_pos (den_pos x) (den_pos y)
  have hxy1 : x * y ≤ 1 := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hy hx
    rw [Rat.mul_one] at h1
    grind
  have h2 : (0 : Rat) ≤ 2 * (y - x) := by grind
  have h3 : (0 : Rat) ≤ 1 - x * y := by grind
  have hN : 0 ≤ 2 * (y - x) * (1 - x * y) := Rat.mul_nonneg h2 h3
  have h4 : 0 ≤ 2 * (y - x) * (1 - x * y) / ((1 + x * x) * (1 + y * y)) :=
    le_div_of _ 0 _ hD (by rw [Rat.zero_mul]; exact hN)
  rw [← sp_diff] at h4; grind
/-- Speed grows at most twice as fast as half-speed on [0, 1]. -/
theorem sp_lip (x y : Rat) (hx : 0 ≤ x) (hxy : x ≤ y) (_hy : y ≤ 1) : sp y - sp x ≤ 2 * (y - x) := by
  have hD : 0 < (1 + x * x) * (1 + y * y) := Rat.mul_pos (den_pos x) (den_pos y)
  have hxy0 : 0 ≤ x * y := Rat.mul_nonneg hx (by grind)
  have hD1 : 1 ≤ (1 + x * x) * (1 + y * y) := by
    have := sq_nonneg x; have := sq_nonneg y; have := Rat.mul_nonneg (sq_nonneg x) (sq_nonneg y); grind
  have h2 : 0 ≤ 2 * (y - x) := by grind
  have key : 2 * (y - x) * (1 - x * y) ≤ 2 * (y - x) * ((1 + x * x) * (1 + y * y)) := by
    apply Rat.mul_le_mul_of_nonneg_left _ h2; grind
  rw [sp_diff]; exact div_le_of _ _ _ hD key
/-- A discrete intermediate-value step: a list that starts at or below v and ends above it crosses v somewhere. -/
theorem ivt (g : Nat → Rat) (v : Rat) : ∀ m : Nat, g 0 ≤ v → v < g m → ∃ k, k < m ∧ g k ≤ v ∧ v < g (k + 1) := by
  intro m
  induction m with
  | zero => intro h0 h1; exact absurd h1 (by grind)
  | succ m ih =>
    intro h0 h1
    rcases @Rat.le_total (g m) v with h | h
    · exact ⟨m, by omega, h, h1⟩
    · rcases Rat.le_iff_lt_or_eq.mp h with h2 | h2
      · obtain ⟨k, hk, hk1, hk2⟩ := ih h0 h2; exact ⟨k, by omega, hk1, hk2⟩
      · exact ⟨m, by omega, by grind, h1⟩
/-- **The limit.** For every speed v in [0, 1) and every N there is an exact fraction boost (half-speed t,
    0 ≤ t < 1) whose speed is within 2/N below v. Negative speeds follow by the mirror sp(−t) = −sp t. The same
    statement reads for turns: sp t is the sine of the turn with half-angle tangent t. -/
theorem boosts_dense (v : Rat) (hv0 : 0 ≤ v) (hv1 : v < 1) (N : Nat) (hN : 0 < N) :
    ∃ t : Rat, 0 ≤ t ∧ t < 1 ∧ sp t ≤ v ∧ v - sp t ≤ 2 / N := by
  have hNq : (0 : Rat) < N := by exact_mod_cast hN
  let g : Nat → Rat := fun k => sp ((k : Rat) / N)
  have g0 : g 0 = 0 := by simp only [g, sp]; grind
  have gN : g N = 1 := by simp only [g, sp]; grind
  obtain ⟨k, hk, hk1, hk2⟩ := ivt g v N (by grind) (by grind)
  have hkq : (k : Rat) + 1 ≤ N := by exact_mod_cast hk
  have hk0 : (0 : Rat) ≤ k := by exact_mod_cast Nat.zero_le k
  have t0 : 0 ≤ (k : Rat) / N := le_div_of _ _ _ hNq (by rw [Rat.zero_mul]; exact hk0)
  have t1 : ((k : Rat) + 1) / N ≤ 1 := div_le_of _ _ _ hNq (by rw [Rat.one_mul]; exact hkq)
  have tt : (k : Rat) / N ≤ ((k : Rat) + 1) / N := by
    have e : ((k : Rat) + 1) / N = (k : Rat) / N + 1 / N := by grind
    have : (0 : Rat) ≤ 1 / N := le_div_of _ _ _ hNq (by rw [Rat.zero_mul]; decide)
    grind
  have tlt : (k : Rat) / N < 1 := by
    have e : ((k : Rat) + 1) / N = (k : Rat) / N + 1 / N := by grind
    have : (0 : Rat) < 1 / N := (Rat.lt_div_iff hNq).mpr (by rw [Rat.zero_mul]; decide)
    grind
  refine ⟨(k : Rat) / N, t0, tlt, hk1, ?_⟩
  have hl := sp_lip ((k : Rat) / N) (((k : Rat) + 1) / N) t0 tt t1
  have e : ((k : Rat) + 1) / N - (k : Rat) / N = 1 / N := by grind
  have hk2' : v < sp (((k : Rat) + 1) / N) := by
    have : g (k + 1) = sp (((k : Rat) + 1) / N) := by simp only [g]; push_cast; rfl
    rw [← this]; exact hk2
  have e2 : 2 * (1 / (N : Rat)) = 2 / N := by grind
  grind

/-! ## D. Only limits: smooth values no fraction reaches -/

/-- If 3 divides x², it divides x. -/
theorem dvd3_of_sq (x : Int) (h : 3 ∣ x * x) : 3 ∣ x := by
  have hx : x = 3 * (x / 3) + x % 3 := by omega
  have hr : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  generalize x / 3 = a at hx
  generalize x % 3 = r at hx hr
  subst hx
  have e : (3 * a + r) * (3 * a + r) = 3 * (3 * a * a + 2 * a * r) + r * r := by grind
  rw [e] at h
  generalize 3 * a * a + 2 * a * r = m at h
  rcases hr with rfl | rfl | rfl <;> omega
/-- If 2 divides x², it divides x. -/
theorem dvd2_of_sq (x : Int) (h : 2 ∣ x * x) : 2 ∣ x := by
  have hx : x = 2 * (x / 2) + x % 2 := by omega
  have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
  generalize x / 2 = a at hx
  generalize x % 2 = r at hx hr
  subst hx
  have e : (2 * a + r) * (2 * a + r) = 2 * (2 * a * a + 2 * a * r) + r * r := by grind
  rw [e] at h
  generalize 2 * a * a + 2 * a * r = m at h
  rcases hr with rfl | rfl <;> omega

/-- Descent: 3·p² = q² has no whole-number solution with q ≠ 0. -/
theorem no_int_root3 : ∀ n : Nat, ∀ p q : Int, q.natAbs = n → q ≠ 0 → 3 * p * p ≠ q * q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p q hn hq h
    have h3q : 3 ∣ q := dvd3_of_sq q ⟨p * p, by grind⟩
    obtain ⟨r, rfl⟩ := h3q
    have hpr : p * p = 3 * r * r := by grind
    have h3p : 3 ∣ p := dvd3_of_sq p ⟨r * r, by grind⟩
    obtain ⟨s, rfl⟩ := h3p
    have hr0 : r ≠ 0 := by intro h0; apply hq; rw [h0]; rfl
    exact ih r.natAbs (by omega) s r rfl hr0 (by grind)

/-- Descent: 2·p² = q² has no whole-number solution with q ≠ 0. -/
theorem no_int_root2 : ∀ n : Nat, ∀ p q : Int, q.natAbs = n → q ≠ 0 → 2 * p * p ≠ q * q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p q hn hq h
    have h2q : 2 ∣ q := dvd2_of_sq q ⟨p * p, by grind⟩
    obtain ⟨r, rfl⟩ := h2q
    have hpr : p * p = 2 * r * r := by grind
    have h2p : 2 ∣ p := dvd2_of_sq p ⟨r * r, by grind⟩
    obtain ⟨s, rfl⟩ := h2p
    have hr0 : r ≠ 0 := by intro h0; apply hq; rw [h0]; rfl
    exact ih r.natAbs (by omega) s r rfl hr0 (by grind)

/-- No fraction squares to 3. -/
theorem no_rat_root3 (x : Rat) : x * x ≠ 3 := by
  intro h
  rw [Rat.mul_def', show (3 : Rat) = mkRat 3 1 by rfl] at h
  have hd : x.den * x.den ≠ 0 := Nat.mul_ne_zero x.den_nz x.den_nz
  have hi := (Rat.mkRat_eq_iff hd (by decide)).mp h
  push_cast at hi
  have hn : x.num ≠ 0 := by intro h0; rw [h0] at hi; have := x.den_nz; grind
  exact no_int_root3 _ x.den x.num rfl hn (by grind)

/-- No fraction squares to 2. -/
theorem no_rat_root2 (x : Rat) : x * x ≠ 2 := by
  intro h
  rw [Rat.mul_def', show (2 : Rat) = mkRat 2 1 by rfl] at h
  have hd : x.den * x.den ≠ 0 := Nat.mul_ne_zero x.den_nz x.den_nz
  have hi := (Rat.mkRat_eq_iff hd (by decide)).mp h
  push_cast at hi
  have hn : x.num ≠ 0 := by intro h0; rw [h0] at hi; have := x.den_nz; grind
  exact no_int_root2 _ x.den x.num rfl hn (by grind)

/-- No exact fraction boost moves at half light speed: speed h/g = 1/2 means g = 2h, and then 3h² = 1. -/
theorem half_speed_not_exact : ¬ ∃ g h : Rat, g * g - h * h = 1 ∧ g = 2 * h := by
  rintro ⟨g, h, hb, rfl⟩
  exact no_rat_root3 (3 * h) (by grind)

/-- No turn with fraction parts is an eighth of a full turn (cosine equal to sine). -/
theorem eighth_turn_not_exact : ¬ ∃ c : Rat, c * c + c * c = 1 := by
  rintro ⟨c, hc⟩
  exact no_rat_root2 (2 * c) (by grind)

/-- Tsirelson's value 2√2 is no fraction: no fraction squares to 8. -/
theorem tsirelson_not_exact : ¬ ∃ s : Rat, s * s = 8 := by
  rintro ⟨s, hs⟩
  exact no_rat_root2 (s / 2) (by grind)

end FractionCore
