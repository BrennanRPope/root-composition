-- Name note (Dec 8, 2026 review): No primes or unique factorisation appear: the theorems work for any list of
--  nonzero fractions, and op_adds and opn_arrow take the slopes' exponent form as hypotheses. That the exponent map
--  is one to one is not proved here.
import FusedAlgebra.Topics.Lean_0_4_4_5_1__PullByPosition
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5_3_13__GolfYoung
import FusedAlgebra.Foundations.Lean_9_2_5_4_29__GammaTFormToInfinity
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

/-
  0.9.1 Prime exponents: the fraction core with one axis per prime
  ================================================================

  Companion: topics/0__trunk/0_9__fractions-underneath/0_9_1__prime-exponents/README.md and checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Every number is an `Int`, a `Nat` or a `Rat`.

  Brennan, Dec 8, 2026 (math channel, on a voice call): "I want to see what we get if we start I think it might be
  more intuitive to work that way than with these decimals", "specifically, I think the operations just might be
  simpler", "My only concern here is verbosity."

  A nonzero fraction is a sign times a product of primes to whole-number powers, 2³·5⁻¹ = 8/5. Its exponents form an
  arrow with one axis per prime. Multiplying fractions adds arrows. Here the primes are any list of nonzero
  fractions `ps` and an arrow is a function `v : Nat → Int`, axis i belonging to the i-th entry of `ps`;
  `ev ps v` is the fraction the arrow names.

    A. Arrows. `zp p e` is p to a whole-number power e, negative allowed. Powers add (`zp_add`), so the fraction of
       a sum of arrows is the product of the fractions (`ev_add`), the zero arrow names 1 (`ev_zero`), the reversed
       arrow names the reciprocal (`ev_neg`), n times an arrow names the n-th power (`ev_smul`), and no arrow names
       0 (`ev_ne`).
    B. The operation is adding arrows. Write each element by its slope's arrow, 1 + k·a = ev ps v. Then
       a ∘ₖ b has the arrow v + w (`op_adds`), the element whose arrow is −v undoes a (`op_undo`), composing a
       with itself n times multiplies its arrow by n (`opn_arrow`), and the wall −1/k has no arrow at all
       (`wall_has_no_arrow`). The dial k appears only in the shift a ↦ 1 + k·a.
    C. The cost: the shift by one. A whole number and the next share no prime factor (`shift_shares_no_prime`), and
       1 + p/q = (p + q)/q keeps the denominator's axes but shares no numerator axis with p/q
       (`shift_keeps_denominator`). So reading a value as a slope moves its numerator onto fresh axes; adding has
       no rule on arrows.
    D. Pulls. If the arrows of two pulls differ by an even arrow, the pulls' ratio is a square and a turn passes
       between them (`even_square`, `even_transports`, with 0.4.4.5.1's `transport_pulls`). An odd step on the axis
       of 2 blocks it (`odd_two_blocks`). The general converse is unique factorisation (known; checked).
    E. Boosts (the split plane). Every fraction boost is the boost of its Doppler factor r = g + h
       (`boost_is_boostOf`), and boosts compose by multiplying Doppler factors (`boostOf_mul`), so by adding their
       arrows (`boosts_add`). The rapidity of a fraction boost is an arrow with one axis per prime.
    F. Turns (the complex plane). Every fraction turn is z/z̄ for a Gaussian fraction z (`turn_is_turnOf`), turns
       compose by multiplying the z's (`turnOf_mul`), a real z gives no turn (`turnOf_real`), z̄ gives the reverse
       turn (`turnOf_conj`), and 1 + i gives the quarter turn (`turnOf_quarter`). So a turn's arrow lives on the
       Gaussian primes up to real factors: 1 + i makes the quarter turns, each prime 1 mod 4 one axis
       (2 + i ↦ (3/5, 4/5), 3 + 2i ↦ (5/13, 12/13)), primes 3 mod 4 nothing. That those axes are independent is
       known (rational points on the circle form ℤ/4 × a free group); checked in checks.py.
    G. Drift (the dual plane). For dual values (a, b) with a ≠ 0, sizes multiply and the ghost ratio b/a adds
       (`dual_ratio`). Arrows help the size and leave the ghost part as plain adding.

  Known vs new: unique factorisation of fractions, p-adic exponents (Gauss, Disquisitiones 1801); rational points on
  the circle as z/z̄ and their group ℤ/4 × free on primes 1 mod 4 (classical; Tan, Math. Mag. 69 (1996) 163–171);
  boosts by Doppler factor (Bondi's k-calculus, 1964); a whole number and its successor are coprime (Euclid). Ours:
  reading the operation, pulls, turns, boosts and drift in these coordinates, and the finding that every plane but
  the dual one becomes a lattice of arrows while the operation's cost sits in the one shift a ↦ 1 + k·a
  (reframing).
-/

namespace PrimeExponents

open Lean.Grind
open FractionCore (opk tmul bmul)
open GainLose (umul)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## A. Arrows: whole-number powers and their sums -/

theorem pow_ne (p : Rat) (hp : p ≠ 0) : ∀ a : Nat, p ^ a ≠ 0
  | 0 => by simp
  | n + 1 => by
    intro h; rw [Rat.pow_succ] at h
    rcases Rat.mul_eq_zero.1 h with h | h
    · exact pow_ne p hp n h
    · exact hp h

/-- p to a whole-number power, negative allowed: p^(e⁺) / p^(e⁻). -/
def zp (p : Rat) (e : Int) : Rat := p ^ e.toNat / p ^ (-e).toNat

theorem ratio_eq (p : Rat) (hp : p ≠ 0) (a b c d : Nat) (h : a + d = c + b) : p ^ a / p ^ b = p ^ c / p ^ d := by
  have hb := pow_ne p hp b; have hd := pow_ne p hp d
  have e : p ^ a * p ^ d = p ^ c * p ^ b := by
    have : p ^ (a + d) = p ^ (c + b) := by rw [h]
    grind
  grind

/-- Any pair of whole numbers whose difference is e names the same power. -/
theorem zp_rep (p : Rat) (hp : p ≠ 0) (e : Int) (a b : Nat) (h : (a : Int) - b = e) : zp p e = p ^ a / p ^ b :=
  ratio_eq p hp _ _ _ _ (by omega)

theorem zp_add (p : Rat) (hp : p ≠ 0) (e f : Int) : zp p (e + f) = zp p e * zp p f := by
  rw [zp_rep p hp (e + f) (e.toNat + f.toNat) ((-e).toNat + (-f).toNat) (by omega)]
  have h1 := pow_ne p hp (-e).toNat; have h2 := pow_ne p hp (-f).toNat
  unfold zp
  have : p ^ (e.toNat + f.toNat) = p ^ e.toNat * p ^ f.toNat := by grind
  have : p ^ ((-e).toNat + (-f).toNat) = p ^ (-e).toNat * p ^ (-f).toNat := by grind
  grind

theorem zp_zero (p : Rat) : zp p 0 = 1 := by simp [zp]; constructive_linarith

theorem zp_ne (p : Rat) (hp : p ≠ 0) (e : Int) : zp p e ≠ 0 := by
  unfold zp; have h1 := pow_ne p hp e.toNat; have h2 := pow_ne p hp (-e).toNat; grind

theorem zp_nat (p : Rat) (n : Nat) : zp p (n : Int) = p ^ n := by simp [zp]; constructive_linarith

theorem zp_smul (p : Rat) (hp : p ≠ 0) (e : Int) : ∀ n : Nat, zp p ((n : Int) * e) = (zp p e) ^ n
  | 0 => by simp [zp_zero]
  | n + 1 => by
    have : ((n + 1 : Nat) : Int) * e = (n : Int) * e + e := by grind
    rw [this, zp_add p hp, zp_smul p hp e n, Rat.pow_succ]

/-- The fraction an arrow names: axis i belongs to the i-th entry of `ps`. -/
def ev : List Rat → (Nat → Int) → Rat
  | [], _ => 1
  | p :: ps, v => zp p (v 0) * ev ps (fun i => v (i + 1))

def vadd (v w : Nat → Int) : Nat → Int := fun i => v i + w i
def vneg (v : Nat → Int) : Nat → Int := fun i => - v i
def vsmul (n : Nat) (v : Nat → Int) : Nat → Int := fun i => (n : Int) * v i

/-- Multiplying fractions adds arrows. -/
theorem ev_add : ∀ (ps : List Rat), (∀ p ∈ ps, p ≠ 0) → ∀ v w, ev ps (vadd v w) = ev ps v * ev ps w
  | [], _, v, w => by simp [ev]
  | p :: ps, h, v, w => by
    have hp : p ≠ 0 := h p (by simp)
    have ht : ∀ q ∈ ps, q ≠ 0 := fun q hq => h q (by simp [hq])
    show zp p (v 0 + w 0) * ev ps (fun i => v (i + 1) + w (i + 1)) = zp p (v 0) * ev ps (fun i => v (i + 1)) * (zp p (w 0) * ev ps (fun i => w (i + 1)))
    rw [zp_add p hp]
    have := ev_add ps ht (fun i => v (i + 1)) (fun i => w (i + 1))
    change ev ps (fun i => v (i + 1) + w (i + 1)) = _ at this
    rw [this]; constructive_ring

theorem ev_zero : ∀ (ps : List Rat), ev ps (fun _ => 0) = 1
  | [] => rfl
  | p :: ps => by simp [ev, zp_zero, ev_zero ps]

/-- No arrow names 0. -/
theorem ev_ne : ∀ (ps : List Rat), (∀ p ∈ ps, p ≠ 0) → ∀ v, ev ps v ≠ 0
  | [], _, v => by simp [ev]
  | p :: ps, h, v => by
    have hp : p ≠ 0 := h p (by simp)
    have ht : ∀ q ∈ ps, q ≠ 0 := fun q hq => h q (by simp [hq])
    simp only [ev]
    intro h0
    rcases Rat.mul_eq_zero.1 h0 with h0 | h0
    · exact zp_ne p hp _ h0
    · exact ev_ne ps ht _ h0

/-- The reversed arrow names the reciprocal. -/
theorem ev_neg (ps : List Rat) (h : ∀ p ∈ ps, p ≠ 0) (v : Nat → Int) : ev ps (vneg v) * ev ps v = 1 := by
  rw [← ev_add ps h]
  have : vadd (vneg v) v = fun _ => 0 := by funext i; simp [vadd, vneg]; constructive_linarith
  rw [this, ev_zero]

/-- n times an arrow names the n-th power. -/
theorem ev_smul : ∀ (ps : List Rat), (∀ p ∈ ps, p ≠ 0) → ∀ (n : Nat) v, ev ps (vsmul n v) = (ev ps v) ^ n
  | [], _, n, v => by simp [ev, Moves.Limits.GammaTFormToInfinity.one_pow_rat]
  | p :: ps, h, n, v => by
    have hp : p ≠ 0 := h p (by simp)
    have ht : ∀ q ∈ ps, q ≠ 0 := fun q hq => h q (by simp [hq])
    show zp p ((n : Int) * v 0) * ev ps (fun i => (n : Int) * v (i + 1)) = (zp p (v 0) * ev ps (fun i => v (i + 1))) ^ n
    rw [zp_smul p hp]
    have := ev_smul ps ht n (fun i => v (i + 1))
    change ev ps (fun i => (n : Int) * v (i + 1)) = _ at this
    rw [this, Moves.ProofGolf.Young.mul_pow]

/-! ## B. The operation is adding arrows (on slopes) -/

/-- If the slopes 1 + k·a and 1 + k·b have arrows v and w, then a ∘ₖ b has the arrow v + w. -/
theorem op_adds (ps : List Rat) (h : ∀ p ∈ ps, p ≠ 0) (k a b : Rat) (v w : Nat → Int)
    (ha : 1 + k * a = ev ps v) (hb : 1 + k * b = ev ps w) : 1 + k * opk k a b = ev ps (vadd v w) := by
  rw [ev_add ps h, ← ha, ← hb]; unfold opk; constructive_ring

/-- The element whose slope has the reversed arrow undoes a. -/
theorem op_undo (ps : List Rat) (h : ∀ p ∈ ps, p ≠ 0) (k a : Rat) (hk : k ≠ 0) (v : Nat → Int)
    (ha : 1 + k * a = ev ps v) : opk k a ((ev ps (vneg v) - 1) / k) = 0 := by
  have hb : 1 + k * ((ev ps (vneg v) - 1) / k) = ev ps (vneg v) := by grind
  have e := op_adds ps h k a _ v (vneg v) ha hb
  have : vadd v (vneg v) = fun _ => 0 := by funext i; simp [vadd, vneg]; constructive_linarith
  rw [this, ev_zero] at e
  have : k * opk k a ((ev ps (vneg v) - 1) / k) = 0 := by constructive_linarith
  rcases Rat.mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hk
  · exact h1

/-- a composed with itself n times. -/
def opn (k a : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => opk k (opn k a n) a

theorem opn_slope (k a : Rat) : ∀ n : Nat, 1 + k * opn k a n = (1 + k * a) ^ n
  | 0 => by simp [opn]; constructive_ring
  | n + 1 => by
    have ih := opn_slope k a n
    simp only [opn, opk, Rat.pow_succ]
    rw [← ih]; constructive_ring

/-- Composing a with itself n times multiplies its arrow by n. -/
theorem opn_arrow (ps : List Rat) (h : ∀ p ∈ ps, p ≠ 0) (k a : Rat) (v : Nat → Int)
    (ha : 1 + k * a = ev ps v) (n : Nat) : 1 + k * opn k a n = ev ps (vsmul n v) := by
  rw [opn_slope, ev_smul ps h, ha]

/-- The wall −1/k has slope 0, and no arrow names 0: the wall is not a point of the lattice. -/
theorem wall_has_no_arrow (ps : List Rat) (h : ∀ p ∈ ps, p ≠ 0) (k : Rat) (hk : k ≠ 0) :
    ¬ ∃ v, 1 + k * (-1 / k) = ev ps v := by
  intro ⟨v, hv⟩
  have : 1 + k * (-1 / k) = 0 := by grind
  exact ev_ne ps h v (hv ▸ this)

/-! ## C. The cost: the shift by one -/

/-- A whole number and the next share no prime factor: any common divisor is 1. -/
theorem shift_shares_no_prime (n d : Nat) (h1 : d ∣ n) (h2 : d ∣ n + 1) : d = 1 :=
  Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h2)

/-- For a fraction p/q, 1 + p/q = (p + q)/q keeps the denominator, and any factor the new numerator shares with
    the old one divides q. For a reduced fraction that factor is 1: the shift replaces every numerator axis. -/
theorem shift_keeps_denominator (p q d : Nat) (h1 : d ∣ p) (h2 : d ∣ p + q) : d ∣ q :=
  (Nat.dvd_add_right h1).1 h2

/-! ## D. Pulls: the square rule as a parity rule -/

/-- If two arrows differ by an even arrow 2u, their fractions differ by the square of u's fraction. -/
theorem even_square (ps : List Rat) (h : ∀ p ∈ ps, p ≠ 0) (v v' u : Nat → Int)
    (he : ∀ i, v i = v' i + 2 * u i) : ev ps v = ev ps v' * (ev ps u * ev ps u) := by
  have : v = vadd v' (vadd u u) := by funext i; simp [vadd, he i]; constructive_linarith
  rw [this, ev_add ps h, ev_add ps h]

/-- Pulls whose arrows differ by an even arrow pass a turn between them (with 0.4.4.5.1's `transport_pulls`). -/
theorem even_transports (ps : List Rat) (h : ∀ p ∈ ps, p ≠ 0) (w w' : Rat) (hw : 0 < w) (v v' u : Nat → Int)
    (h1 : w = ev ps v) (h2 : w' = ev ps v') (he : ∀ i, v i = v' i + 2 * u i) :
    ∃ r : Rat × Rat, umul 0 (-w') r r = (-w, 0) :=
  (PullByPosition.transport_pulls w w' hw).2 ⟨ev ps u, by rw [h1, h2, even_square ps h v v' u he]⟩

/-- An odd step on the axis of 2 blocks the turn: pulls w and 2·w·y² never connect. -/
theorem odd_two_blocks (w y : Moves.Fraction) (hw : 0 < w) (hy : y ≠ 0) :
    ¬ ∃ r : Moves.Fraction × Moves.Fraction, umul 0 (-w) r r = (-(2 * w * (y * y)), 0) := by
  intro hr
  have hpos : 0 < 2 * w * (y * y) := by
    have : 0 < y * y := by
      have h0 := Moves.Missing.sq_nonneg y
      have h1 : y * y ≠ 0 := fun h0 => hy ((OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h0).elim id id)
      exact OrderedFieldFacts.lt_of_le_imp_false fun h2 => h1 (Std.le_antisymm h2 h0)
    exact OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (by decide : (0 : Moves.Fraction) < 2) hw) this
  obtain ⟨x, hx⟩ := (PullByPosition.transport_pulls (2 * w * (y * y)) w hpos).1 hr
  have hw0 : w ≠ 0 := OrderedFieldFacts.ne_of_gt hw
  -- w·x² = 2w·y², so (x/y)² = 2
  have hxy : x * x = 2 * (y * y) := by
    have e : w * (x * x - 2 * (y * y)) = 0 := by
      rw [show w * (x * x - 2 * (y * y)) = w * (x * x) - 2 * w * (y * y) by constructive_ring, hx]; constructive_ring
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero e with h | h
    · exact absurd h hw0
    · constructive_linarith
  apply FractionCore.no_fraction_root2 (x / y)
  have hi := OrderedFieldFacts.mul_inv_cancel y hy
  calc x / y * (x / y) = (x * x) * (y⁻¹ * y⁻¹) := by simp only [OrderedFieldFacts.div_def]; constructive_ring
    _ = 2 * ((y * y⁻¹) * (y * y⁻¹)) := by rw [hxy]; constructive_ring
    _ = 2 := by rw [hi]; constructive_ring

/-! ## E. Boosts: every fraction boost is its Doppler factor, and boosts add arrows -/

/-- The boost with Doppler factor r: (g, h) = ((r + 1/r)/2, (r − 1/r)/2). -/
def boostOf (r : Rat) : Rat × Rat := ((r + 1 / r) / 2, (r - 1 / r) / 2)

theorem boostOf_is_boost (r : Rat) (hr : r ≠ 0) : (boostOf r).1 * (boostOf r).1 - (boostOf r).2 * (boostOf r).2 = 1 := by
  simp only [boostOf]; grind

/-- Boosts compose by multiplying Doppler factors. -/
theorem boostOf_mul (r s : Rat) (hr : r ≠ 0) (hs : s ≠ 0) : bmul (boostOf r) (boostOf s) = boostOf (r * s) := by
  simp only [bmul, boostOf, Prod.mk.injEq]; constructor <;> grind

/-- Every fraction boost is the boost of its Doppler factor g + h, which is never 0. -/
theorem boost_is_boostOf (x : Rat × Rat) (hx : x.1 * x.1 - x.2 * x.2 = 1) :
    x.1 + x.2 ≠ 0 ∧ boostOf (x.1 + x.2) = x := by
  obtain ⟨g, h⟩ := x
  simp only at hx
  have hr : g + h ≠ 0 := by intro h0; have : (g + h) * (g - h) = 1 := by constructive_linarith
                            rw [h0] at this; simp at this
  have hinv : 1 / (g + h) = g - h := by grind
  refine ⟨hr, ?_⟩
  simp only [boostOf, hinv, Prod.mk.injEq]; constructor <;> constructive_linarith

/-- So the rapidity of a fraction boost is an arrow: composing boosts adds Doppler arrows. -/
theorem boosts_add (ps : List Rat) (h : ∀ p ∈ ps, p ≠ 0) (v w : Nat → Int) :
    bmul (boostOf (ev ps v)) (boostOf (ev ps w)) = boostOf (ev ps (vadd v w)) := by
  rw [boostOf_mul _ _ (ev_ne ps h v) (ev_ne ps h w), ev_add ps h]

/-! ## F. Turns: every fraction turn is z/z̄ for a Gaussian fraction z -/

/-- The turn z/z̄ for z = a + b·i. -/
def turnOf (a b : Rat) : Rat × Rat := ((a * a - b * b) / (a * a + b * b), (2 * a * b) / (a * a + b * b))

theorem turnOf_turn (a b : Rat) (h : a * a + b * b ≠ 0) :
    (turnOf a b).1 * (turnOf a b).1 + (turnOf a b).2 * (turnOf a b).2 = 1 := by
  simp only [turnOf]
  have : (a * a - b * b) * (a * a - b * b) + (2 * a * b) * (2 * a * b) = (a * a + b * b) * (a * a + b * b) := by constructive_ring
  grind

/-- Turns compose by multiplying the Gaussian fractions z. -/
theorem turnOf_mul (a b c d : Rat) (h1 : a * a + b * b ≠ 0) (h2 : c * c + d * d ≠ 0) :
    tmul (turnOf a b) (turnOf c d) = turnOf (a * c - b * d) (a * d + b * c) := by
  have hn : (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
      (a * a + b * b) * (c * c + d * d) := by constructive_ring
  have h3 : (a * a + b * b) * (c * c + d * d) ≠ 0 := by
    intro h0; rcases Rat.mul_eq_zero.1 h0 with h0 | h0
    · exact h1 h0
    · exact h2 h0
  simp only [tmul, turnOf, Prod.mk.injEq]
  rw [hn]; constructor <;> grind

/-- Every fraction turn is z/z̄: (c, s) = turnOf (1 + c) s, and the half turn is turnOf 0 1. -/
theorem turn_is_turnOf (c s : Rat) (h : c * c + s * s = 1) : ∃ a b : Rat, a * a + b * b ≠ 0 ∧ turnOf a b = (c, s) := by
  by_cases hc : c = -1
  · have hs : s = 0 := by
      have : s * s = 0 := by grind
      exact (Rat.mul_eq_zero.1 this).elim id id
    refine ⟨0, 1, by constructive_linarith, ?_⟩
    simp only [turnOf, hc, hs, Prod.mk.injEq]; constructor <;> grind
  · have h1 : 1 + c ≠ 0 := by intro h0; exact hc (by constructive_linarith)
    have hn : (1 + c) * (1 + c) + s * s = 2 * (1 + c) := by constructive_linarith
    refine ⟨1 + c, s, by rw [hn]; grind, ?_⟩
    simp only [turnOf, Prod.mk.injEq]
    rw [hn]; constructor <;> grind

/-- A real z gives no turn: real factors drop out. -/
theorem turnOf_real (a : Rat) (h : a ≠ 0) : turnOf a 0 = (1, 0) := by
  simp only [turnOf, Prod.mk.injEq]; constructor <;> grind

/-- Scaling z by a real number leaves the turn alone. -/
theorem turnOf_scale (t a b : Rat) (ht : t ≠ 0) (h : a * a + b * b ≠ 0) : turnOf (t * a) (t * b) = turnOf a b := by
  have htt : t * t ≠ 0 := by intro h0; exact ht ((Rat.mul_eq_zero.1 h0).elim id id)
  have e1 : t * a * (t * a) + t * b * (t * b) = (t * t) * (a * a + b * b) := by constructive_ring
  simp only [turnOf, Prod.mk.injEq]
  rw [e1]; constructor <;> grind

/-- z̄ gives the reverse turn. -/
theorem turnOf_conj (a b : Rat) (h : a * a + b * b ≠ 0) : tmul (turnOf a b) (turnOf a (-b)) = (1, 0) := by
  rw [turnOf_mul a b a (-b) h (by grind)]
  have : a * (-b) + b * a = 0 := by constructive_ring
  rw [this]; exact turnOf_real _ (by grind)

/-- 1 + i gives the quarter turn: the prime 2 makes the four quarter turns. -/
theorem turnOf_quarter : turnOf 1 1 = (0, 1) := by
  simp only [turnOf, Prod.mk.injEq]; constructor <;> grind

/-- The first two free axes: 2 + i and 3 + 2i, primes over 5 and 13. -/
theorem turnOf_five : turnOf 2 1 = (3 / 5, 4 / 5) := by
  simp only [turnOf, Prod.mk.injEq]; constructor <;> grind

theorem turnOf_thirteen : turnOf 3 2 = (5 / 13, 12 / 13) := by
  simp only [turnOf, Prod.mk.injEq]; constructor <;> grind

/-! ## G. Drift: in the dual plane the size multiplies and the ghost ratio adds -/

/-- For dual values (a, b), (c, d) with a, c ≠ 0: the product's size is a·c and its ghost ratio is b/a + d/c. -/
theorem dual_ratio (a b c d : Rat) (ha : a ≠ 0) (hc : c ≠ 0) :
    (umul 0 0 (a, b) (c, d)).1 = a * c ∧
      (umul 0 0 (a, b) (c, d)).2 / (umul 0 0 (a, b) (c, d)).1 = b / a + d / c := by
  simp only [umul]
  have hac : a * c ≠ 0 := by intro h0; rcases Rat.mul_eq_zero.1 h0 with h0 | h0
                             · exact ha h0
                             · exact hc h0
  constructor <;> grind

end PrimeExponents
