-- Name note (Dec 8, 2026 review): No primes or unique factorisation appear: the theorems work for any list of
--  nonzero fractions, and op_adds and opn_arrow take the slopes' exponent form as hypotheses. That the exponent map
--  is one to one is not proved here.
import FusedAlgebra.Topics.Lean_0_4_4_5_1__PullByPosition
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts
import FusedAlgebra.Foundations.Lean_9_2_5_3_13__GolfYoung
import FusedAlgebra.Foundations.Lean_9_2_5_4_29__GammaTFormToInfinity
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

/-
  0.9.1 Prime exponents: the fraction core with one axis per prime
  ================================================================

  Companion: topics/0__trunk/0_9__fractions-underneath/0_9_1__prime-exponents/README.md and checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no use of the axiom of choice. The values live in any ordered
  field (sections A, B and D to G); the facts about particular fractions are stated on the fractions of page 9.2.5.7.

  The question this page asks: are the operations simpler, and easier to see, when a fraction is written by its prime
  exponents rather than by its digits, and what does that cost in length?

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

section OrderedField
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE
open OrderedFieldFacts (pow_zero pow_succ pow_add mul_pow one_pow div_def mul_inv_cancel mul_ne_zero
  eq_zero_or_eq_zero_of_mul_eq_zero div_eq_of_eq_mul div_mul_cancel inv_one)

private theorem one_ne : (1 : α) ≠ 0 := fun h => Field.zero_ne_one h.symm
private theorem two_ne : (2 : α) ≠ 0 := OrderedFieldFacts.ofNat_ne_zero 1
private theorem nat_eq_of_int {m n : Nat} (h : (m : Int) = n) : m = n := Int.ofNat.inj h

/-- The inverse of a product of nonzero numbers is the product of the inverses. -/
private theorem inv_mul' {r s : α} (hr : r ≠ 0) (hs : s ≠ 0) : (r * s)⁻¹ = r⁻¹ * s⁻¹ :=
  OrderedFieldFacts.eq_of_mul_eq_one (OrderedFieldFacts.inv_mul_cancel _ (mul_ne_zero hr hs))
    (by calc r⁻¹ * s⁻¹ * (r * s) = (r⁻¹ * r) * (s⁻¹ * s) := by constructive_ring
          _ = 1 := by rw [OrderedFieldFacts.inv_mul_cancel r hr, OrderedFieldFacts.inv_mul_cancel s hs]; constructive_ring)

/-! ## A. Arrows: whole-number powers and their sums -/

/-- A power of a nonzero number is nonzero. -/
theorem pow_ne (p : α) (hp : p ≠ 0) : ∀ a : Nat, p ^ a ≠ 0
  | 0 => by rw [pow_zero]; exact one_ne
  | n + 1 => by rw [pow_succ]; exact mul_ne_zero (pow_ne p hp n) hp

/-- p to a whole-number power, negative allowed: p^(e⁺) / p^(e⁻). -/
def zp (p : α) (e : Int) : α := p ^ e.toNat / p ^ (-e).toNat

/-- Two quotients are equal when crossing the denominators gives equal products. -/
private theorem div_eq_div_of_cross {x y z w : α} (hy : y ≠ 0) (hw : w ≠ 0) (h : x * w = z * y) : x / y = z / w := by
  apply div_eq_of_eq_mul hy
  calc x = x * (w * w⁻¹) := by rw [mul_inv_cancel w hw]; constructive_ring
    _ = (x * w) * w⁻¹ := by constructive_ring
    _ = (z * y) * w⁻¹ := by rw [h]
    _ = z / w * y := by rw [div_def]; constructive_ring

theorem ratio_eq (p : α) (hp : p ≠ 0) (a b c d : Nat) (h : a + d = c + b) : p ^ a / p ^ b = p ^ c / p ^ d :=
  div_eq_div_of_cross (pow_ne p hp b) (pow_ne p hp d) (by rw [← pow_add, ← pow_add, h])

/-- Any pair of whole numbers whose difference is e names the same power. -/
theorem zp_rep (p : α) (hp : p ≠ 0) (e : Int) (a b : Nat) (h : (a : Int) - b = e) : zp p e = p ^ a / p ^ b :=
  ratio_eq p hp _ _ _ _ (nat_eq_of_int (by
    rw [Int.natCast_add, Int.natCast_add]; have := Int.toNat_sub_toNat_neg e; constructive_linarith))

theorem zp_add (p : α) (hp : p ≠ 0) (e f : Int) : zp p (e + f) = zp p e * zp p f := by
  rw [zp_rep p hp (e + f) (e.toNat + f.toNat) ((-e).toNat + (-f).toNat) (by
    rw [Int.natCast_add, Int.natCast_add]
    have := Int.toNat_sub_toNat_neg e; have := Int.toNat_sub_toNat_neg f; constructive_linarith)]
  have h1 := pow_ne p hp (-e).toNat; have h2 := pow_ne p hp (-f).toNat
  unfold zp; rw [pow_add, pow_add]
  generalize p ^ e.toNat = A at *; generalize p ^ f.toNat = B at *
  generalize p ^ (-e).toNat = C at *; generalize p ^ (-f).toNat = D at *
  apply div_eq_of_eq_mul (mul_ne_zero h1 h2)
  simp only [div_def]
  calc A * B = A * B * (C * C⁻¹) * (D * D⁻¹) := by rw [mul_inv_cancel C h1, mul_inv_cancel D h2]; constructive_ring
    _ = A * C⁻¹ * (B * D⁻¹) * (C * D) := by constructive_ring

theorem zp_zero (p : α) : zp p 0 = 1 := by
  show p ^ 0 / p ^ 0 = 1
  rw [pow_zero, div_def, inv_one]; constructive_ring

theorem zp_ne (p : α) (hp : p ≠ 0) (e : Int) : zp p e ≠ 0 := by
  unfold zp; rw [div_def]
  exact mul_ne_zero (pow_ne p hp _) (OrderedFieldFacts.inv_ne_zero (pow_ne p hp _))

theorem zp_nat (p : α) (n : Nat) : zp p (n : Int) = p ^ n := by
  unfold zp; rw [Int.toNat_natCast, Int.toNat_neg_natCast, pow_zero, div_def, inv_one]; constructive_ring

theorem zp_smul (p : α) (hp : p ≠ 0) (e : Int) : ∀ n : Nat, zp p ((n : Int) * e) = (zp p e) ^ n
  | 0 => by rw [pow_zero, show ((0 : Nat) : Int) * e = 0 from Int.zero_mul e, zp_zero]
  | n + 1 => by
    have : ((n + 1 : Nat) : Int) * e = (n : Int) * e + e := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    rw [this, zp_add p hp, zp_smul p hp e n, pow_succ]

/-- The fraction an arrow names: axis i belongs to the i-th entry of `ps`. -/
def ev : List α → (Nat → Int) → α
  | [], _ => 1
  | p :: ps, v => zp p (v 0) * ev ps (fun i => v (i + 1))


def vadd (v w : Nat → Int) : Nat → Int := fun i => v i + w i
def vneg (v : Nat → Int) : Nat → Int := fun i => - v i
def vsmul (n : Nat) (v : Nat → Int) : Nat → Int := fun i => (n : Int) * v i



/-- Multiplying fractions adds arrows. -/
theorem ev_add : ∀ (ps : List α), (∀ p ∈ ps, p ≠ 0) → ∀ v w, ev ps (vadd v w) = ev ps v * ev ps w
  | [], _, v, w => by show (1 : α) = 1 * 1; constructive_ring
  | p :: ps, h, v, w => by
    have hp : p ≠ 0 := h p (List.mem_cons_self ..)
    have ht : ∀ q ∈ ps, q ≠ 0 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    show zp p (v 0 + w 0) * ev ps (fun i => v (i + 1) + w (i + 1)) = zp p (v 0) * ev ps (fun i => v (i + 1)) * (zp p (w 0) * ev ps (fun i => w (i + 1)))
    rw [zp_add p hp]
    have := ev_add ps ht (fun i => v (i + 1)) (fun i => w (i + 1))
    change ev ps (fun i => v (i + 1) + w (i + 1)) = _ at this
    rw [this]; constructive_ring

theorem ev_zero : ∀ (ps : List α), ev ps (fun _ => 0) = 1
  | [] => rfl
  | p :: ps => by
    show zp p 0 * ev ps (fun _ => 0) = 1
    rw [zp_zero, ev_zero ps]; constructive_ring

/-- No arrow names 0. -/
theorem ev_ne : ∀ (ps : List α), (∀ p ∈ ps, p ≠ 0) → ∀ v, ev ps v ≠ 0
  | [], _, v => one_ne
  | p :: ps, h, v => by
    have hp : p ≠ 0 := h p (List.mem_cons_self ..)
    have ht : ∀ q ∈ ps, q ≠ 0 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact mul_ne_zero (zp_ne p hp _) (ev_ne ps ht _)

/-- The reversed arrow names the reciprocal. -/
theorem ev_neg (ps : List α) (h : ∀ p ∈ ps, p ≠ 0) (v : Nat → Int) : ev ps (vneg v) * ev ps v = 1 := by
  rw [← ev_add ps h]
  have : vadd (vneg v) v = fun _ => 0 := by funext i; show -v i + v i = 0; constructive_linarith
  rw [this, ev_zero]

/-- n times an arrow names the n-th power. -/
theorem ev_smul : ∀ (ps : List α), (∀ p ∈ ps, p ≠ 0) → ∀ (n : Nat) v, ev ps (vsmul n v) = (ev ps v) ^ n
  | [], _, n, v => by show (1 : α) = 1 ^ n; rw [one_pow]
  | p :: ps, h, n, v => by
    have hp : p ≠ 0 := h p (List.mem_cons_self ..)
    have ht : ∀ q ∈ ps, q ≠ 0 := fun q hq => h q (List.mem_cons_of_mem _ hq)
    show zp p ((n : Int) * v 0) * ev ps (fun i => (n : Int) * v (i + 1)) = (zp p (v 0) * ev ps (fun i => v (i + 1))) ^ n
    rw [zp_smul p hp]
    have := ev_smul ps ht n (fun i => v (i + 1))
    change ev ps (fun i => (n : Int) * v (i + 1)) = _ at this
    rw [this, mul_pow]

/-! ## B. The operation is adding arrows (on slopes) -/

/-- If the slopes 1 + k·a and 1 + k·b have arrows v and w, then a ∘ₖ b has the arrow v + w. -/
theorem op_adds (ps : List α) (h : ∀ p ∈ ps, p ≠ 0) (k a b : α) (v w : Nat → Int)
    (ha : 1 + k * a = ev ps v) (hb : 1 + k * b = ev ps w) : 1 + k * opk k a b = ev ps (vadd v w) := by
  rw [ev_add ps h, ← ha, ← hb, ← CircleOp.slope_of_circK_equal_product_of_slopes, CircleOp.circK_eq_add_add_mul]; rfl

/-- The element whose slope has the reversed arrow undoes a. -/
theorem op_undo (ps : List α) (h : ∀ p ∈ ps, p ≠ 0) (k a : α) (hk : k ≠ 0) (v : Nat → Int)
    (ha : 1 + k * a = ev ps v) : opk k a ((ev ps (vneg v) - 1) / k) = 0 := by
  have hb : 1 + k * ((ev ps (vneg v) - 1) / k) = ev ps (vneg v) := by
    rw [div_def]
    calc 1 + k * ((ev ps (vneg v) - 1) * k⁻¹) = 1 + (ev ps (vneg v) - 1) * (k * k⁻¹) := by constructive_ring
      _ = ev ps (vneg v) := by rw [mul_inv_cancel k hk]; constructive_ring
  have e := op_adds ps h k a _ v (vneg v) ha hb
  have : vadd v (vneg v) = fun _ => 0 := by funext i; show v i + -v i = 0; constructive_linarith
  rw [this, ev_zero] at e
  have : k * opk k a ((ev ps (vneg v) - 1) / k) = 0 := by constructive_linarith
  rcases eq_zero_or_eq_zero_of_mul_eq_zero this with h1 | h1
  · exact absurd h1 hk
  · exact h1

/-- a composed with itself n times. -/
def opn (k a : α) : Nat → α
  | 0 => 0
  | n + 1 => opk k (opn k a n) a

theorem opn_slope (k a : α) : ∀ n : Nat, 1 + k * opn k a n = (1 + k * a) ^ n := by
  intro n
  have s := Moves.slope_after_repeated_step (k := k) (h := a) (opn k a) (fun _ => (CircleOp.circK_eq_add_add_mul ..).symm) n
  rw [s]; simp only [opn]; constructive_ring

/-- Composing a with itself n times multiplies its arrow by n. -/
theorem opn_arrow (ps : List α) (h : ∀ p ∈ ps, p ≠ 0) (k a : α) (v : Nat → Int)
    (ha : 1 + k * a = ev ps v) (n : Nat) : 1 + k * opn k a n = ev ps (vsmul n v) := by
  rw [opn_slope, ev_smul ps h, ha]

/-- The wall −1/k has slope 0, and no arrow names 0: the wall is not a point of the lattice. -/
theorem wall_has_no_arrow (ps : List α) (h : ∀ p ∈ ps, p ≠ 0) (k : α) (hk : k ≠ 0) :
    ¬ ∃ v, 1 + k * (-1 / k) = ev ps v := by
  intro ⟨v, hv⟩
  have : 1 + k * (-1 / k) = 0 := by
    rw [div_def]
    calc 1 + k * (-1 * k⁻¹) = 1 + -(k * k⁻¹) := by constructive_ring
      _ = 0 := by rw [mul_inv_cancel k hk]; constructive_ring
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
theorem even_square (ps : List α) (h : ∀ p ∈ ps, p ≠ 0) (v v' u : Nat → Int)
    (he : ∀ i, v i = v' i + 2 * u i) : ev ps v = ev ps v' * (ev ps u * ev ps u) := by
  have : v = vadd v' (vadd u u) := by funext i; show v i = v' i + (u i + u i); rw [he i]; constructive_linarith
  rw [this, ev_add ps h, ev_add ps h]

/-- Pulls whose arrows differ by an even arrow pass a turn between them (with 0.4.4.5.1's `transport_pulls`). -/
theorem even_transports (ps : List α) (h : ∀ p ∈ ps, p ≠ 0) (w w' : α) (hw : 0 < w) (v v' u : Nat → Int)
    (h1 : w = ev ps v) (h2 : w' = ev ps v') (he : ∀ i, v i = v' i + 2 * u i) :
    ∃ r : α × α, umul 0 (-w') r r = (-w, 0) :=
  (PullByPosition.transport_pulls w w' hw).2 ⟨ev ps u, by rw [h1, h2, even_square ps h v v' u he]⟩


/-- An odd step on the axis of 2 blocks the turn: pulls w and 2·w·y² never connect. -/
theorem odd_two_blocks (w y : Moves.Fraction) (hw : 0 < w) (hy : y ≠ 0) :
    ¬ ∃ r : Moves.Fraction × Moves.Fraction, umul 0 (-w) r r = (-(2 * w * (y * y)), 0) := by
  intro hr
  have hpos : 0 < 2 * w * (y * y) := by
    have : 0 < y * y := by
      have h0 := OrderedFieldFacts.mul_self_nonneg y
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
def boostOf (r : α) : α × α := ((r + 1 / r) / 2, (r - 1 / r) / 2)

theorem boostOf_is_boost (r : α) (hr : r ≠ 0) :
    (boostOf r).1 * (boostOf r).1 - (boostOf r).2 * (boostOf r).2 = 1 := by
  have hq := mul_inv_cancel r hr; have ht := mul_inv_cancel (2 : α) two_ne
  simp only [boostOf, div_def]
  generalize r⁻¹ = q at *; generalize (2 : α)⁻¹ = t at *
  calc (r + 1 * q) * t * ((r + 1 * q) * t) - (r - 1 * q) * t * ((r - 1 * q) * t) = 4 * (r * q) * (t * t) := by
        constructive_ring
    _ = (2 * t) * (2 * t) := by rw [hq]; constructive_ring
    _ = 1 := by rw [ht]; constructive_ring

/-- Boosts compose by multiplying Doppler factors. -/
theorem boostOf_mul (r s : α) (hr : r ≠ 0) (hs : s ≠ 0) : bmul (boostOf r) (boostOf s) = boostOf (r * s) := by
  have ht := mul_inv_cancel (2 : α) two_ne
  simp only [bmul, boostOf, div_def]
  rw [inv_mul' hr hs]
  generalize r⁻¹ = q; generalize s⁻¹ = u; generalize (2 : α)⁻¹ = t at *
  refine Prod.ext ?_ ?_
  · show (r + 1 * q) * t * ((s + 1 * u) * t) + (r - 1 * q) * t * ((s - 1 * u) * t) = (r * s + 1 * (q * u)) * t
    calc _ = (2 * t) * (t * (r * s + q * u)) := by constructive_ring
      _ = (r * s + 1 * (q * u)) * t := by rw [ht]; constructive_ring
  · show (r + 1 * q) * t * ((s - 1 * u) * t) + (r - 1 * q) * t * ((s + 1 * u) * t) = (r * s - 1 * (q * u)) * t
    calc _ = (2 * t) * (t * (r * s - q * u)) := by constructive_ring
      _ = (r * s - 1 * (q * u)) * t := by rw [ht]; constructive_ring

/-- Every fraction boost is the boost of its Doppler factor g + h, which is never 0. -/
theorem boost_is_boostOf (x : α × α) (hx : x.1 * x.1 - x.2 * x.2 = 1) :
    x.1 + x.2 ≠ 0 ∧ boostOf (x.1 + x.2) = x := by
  obtain ⟨g, h⟩ := x
  change g * g - h * h = 1 at hx
  have hgh : (g + h) * (g - h) = 1 := by constructive_linarith
  have hr : g + h ≠ 0 := by
    intro h0; rw [h0, OrderedFieldFacts.zero_mul] at hgh; exact one_ne hgh.symm
  have hinv : 1 / (g + h) = g - h := div_eq_of_eq_mul hr (by constructive_linarith)
  refine ⟨hr, ?_⟩
  simp only [boostOf, hinv]
  exact Prod.ext (div_eq_of_eq_mul two_ne (by constructive_ring)) (div_eq_of_eq_mul two_ne (by constructive_ring))

/-- So the rapidity of a fraction boost is an arrow: composing boosts adds Doppler arrows. -/
theorem boosts_add (ps : List α) (h : ∀ p ∈ ps, p ≠ 0) (v w : Nat → Int) :
    bmul (boostOf (ev ps v)) (boostOf (ev ps w)) = boostOf (ev ps (vadd v w)) := by
  rw [boostOf_mul _ _ (ev_ne ps h v) (ev_ne ps h w), ev_add ps h]

/-! ## F. Turns: every fraction turn is z/z̄ for a Gaussian fraction z -/

/-- The turn z/z̄ for z = a + b·i. -/
def turnOf (a b : α) : α × α := ((a * a - b * b) / (a * a + b * b), (2 * a * b) / (a * a + b * b))

theorem turnOf_turn (a b : α) (h : a * a + b * b ≠ 0) :
    (turnOf a b).1 * (turnOf a b).1 + (turnOf a b).2 * (turnOf a b).2 = 1 := by
  have e : (a * a - b * b) * (a * a - b * b) + (2 * a * b) * (2 * a * b) = (a * a + b * b) * (a * a + b * b) := by
    constructive_ring
  have hq := mul_inv_cancel _ h
  simp only [turnOf, div_def]
  generalize (a * a + b * b)⁻¹ = q at hq
  generalize a * a + b * b = D at e hq
  calc (a * a - b * b) * q * ((a * a - b * b) * q) + 2 * a * b * q * (2 * a * b * q)
        = ((a * a - b * b) * (a * a - b * b) + (2 * a * b) * (2 * a * b)) * (q * q) := by constructive_ring
    _ = (D * q) * (D * q) := by rw [e]; constructive_ring
    _ = 1 := by rw [hq]; constructive_ring

/-- Turns compose by multiplying the Gaussian fractions z. -/
theorem turnOf_mul (a b c d : α) (h1 : a * a + b * b ≠ 0) (h2 : c * c + d * d ≠ 0) :
    tmul (turnOf a b) (turnOf c d) = turnOf (a * c - b * d) (a * d + b * c) := by
  have hn : (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) =
      (a * a + b * b) * (c * c + d * d) := by constructive_ring
  simp only [tmul, turnOf, div_def]
  rw [hn, inv_mul' h1 h2]
  generalize (a * a + b * b)⁻¹ = q1; generalize (c * c + d * d)⁻¹ = q2
  exact Prod.ext (by dsimp only; constructive_ring) (by dsimp only; constructive_ring)

/-- Every fraction turn is z/z̄: (c, s) = turnOf (1 + c) s, and the half turn is turnOf 0 1. -/
theorem turn_is_turnOf (c s : α) (h : c * c + s * s = 1) : ∃ a b : α, a * a + b * b ≠ 0 ∧ turnOf a b = (c, s) := by
  cases OrderedFieldFacts.decEqOfDecLE c (-1) with
  | isFalse hc =>
    have h1 : 1 + c ≠ 0 := by intro h0; exact hc (by constructive_linarith)
    have hn : (1 + c) * (1 + c) + s * s = 2 * (1 + c) := by constructive_linarith
    have hD : 2 * (1 + c) ≠ 0 := mul_ne_zero two_ne h1
    refine ⟨1 + c, s, by rw [hn]; exact hD, ?_⟩
    simp only [turnOf]
    rw [hn]
    exact Prod.ext (div_eq_of_eq_mul hD (by (try dsimp only); constructive_linarith)) (div_eq_of_eq_mul hD (by (try dsimp only); constructive_ring))
  | isTrue hc =>
    have hs : s = 0 := by
      have : s * s = 0 := by rw [hc] at h; constructive_linarith
      exact (eq_zero_or_eq_zero_of_mul_eq_zero this).elim id id
    have hD : (0 : α) * 0 + 1 * 1 ≠ 0 := by rw [show (0 : α) * 0 + 1 * 1 = 1 by constructive_ring]; exact one_ne
    refine ⟨0, 1, hD, ?_⟩
    simp only [turnOf]
    rw [hc, hs]
    exact Prod.ext (div_eq_of_eq_mul hD (by (try dsimp only); constructive_ring)) (div_eq_of_eq_mul hD (by (try dsimp only); constructive_ring))

/-- A real z gives no turn: real factors drop out. -/
theorem turnOf_real (a : α) (h : a ≠ 0) : turnOf a 0 = (1, 0) := by
  have hD : a * a + 0 * 0 ≠ 0 := by rw [show a * a + 0 * 0 = a * a by constructive_ring]; exact mul_ne_zero h h
  simp only [turnOf]
  exact Prod.ext (div_eq_of_eq_mul hD (by (try dsimp only); constructive_ring)) (div_eq_of_eq_mul hD (by (try dsimp only); constructive_ring))

/-- Scaling z by a real number leaves the turn alone. -/
theorem turnOf_scale (t a b : α) (ht : t ≠ 0) (h : a * a + b * b ≠ 0) : turnOf (t * a) (t * b) = turnOf a b := by
  have htt : t * t ≠ 0 := mul_ne_zero ht ht
  have e1 : t * a * (t * a) + t * b * (t * b) = (t * t) * (a * a + b * b) := by constructive_ring
  have hq := mul_inv_cancel _ h
  simp only [turnOf]
  rw [e1]
  refine Prod.ext (div_eq_of_eq_mul (mul_ne_zero htt h) ?_) (div_eq_of_eq_mul (mul_ne_zero htt h) ?_) <;>
    (dsimp only; rw [div_def]; generalize (a * a + b * b)⁻¹ = q at hq; generalize a * a + b * b = D at hq)
  · calc t * a * (t * a) - t * b * (t * b) = (t * t) * (a * a - b * b) * (D * q) := by rw [hq]; constructive_ring
      _ = (a * a - b * b) * q * (t * t * D) := by constructive_ring
  · calc 2 * (t * a) * (t * b) = (t * t) * (2 * a * b) * (D * q) := by rw [hq]; constructive_ring
      _ = 2 * a * b * q * (t * t * D) := by constructive_ring

/-- z̄ gives the reverse turn. -/
theorem turnOf_conj (a b : α) (h : a * a + b * b ≠ 0) : tmul (turnOf a b) (turnOf a (-b)) = (1, 0) := by
  rw [turnOf_mul a b a (-b) h (by rw [show a * a + -b * -b = a * a + b * b by constructive_ring]; exact h)]
  have : a * (-b) + b * a = 0 := by constructive_ring
  rw [this]; exact turnOf_real _ (by rw [show a * a - b * -b = a * a + b * b by constructive_ring]; exact h)

/-- 1 + i gives the quarter turn: the prime 2 makes the four quarter turns. -/
theorem turnOf_quarter : turnOf (1 : α) 1 = (0, 1) := by
  have hD : (1 : α) * 1 + 1 * 1 ≠ 0 := by rw [show (1 : α) * 1 + 1 * 1 = 2 by constructive_ring]; exact two_ne
  simp only [turnOf]
  exact Prod.ext (div_eq_of_eq_mul hD (by (try dsimp only); constructive_ring)) (div_eq_of_eq_mul hD (by (try dsimp only); constructive_ring))

/-- The first two free axes: 2 + i and 3 + 2i, primes over 5 and 13. -/
theorem turnOf_five : turnOf (2 : α) 1 = (3 / 5, 4 / 5) := by
  have h5 : (5 : α) ≠ 0 := OrderedFieldFacts.ofNat_ne_zero 4
  have e : (2 : α) * 2 + 1 * 1 = 5 := by constructive_ring
  simp only [turnOf]; rw [e]
  exact Prod.ext (div_eq_of_eq_mul h5 (by rw [div_mul_cancel h5]; constructive_ring))
    (div_eq_of_eq_mul h5 (by rw [div_mul_cancel h5]; constructive_ring))

theorem turnOf_thirteen : turnOf (3 : α) 2 = (5 / 13, 12 / 13) := by
  have h13 : (13 : α) ≠ 0 := OrderedFieldFacts.ofNat_ne_zero 12
  have e : (3 : α) * 3 + 2 * 2 = 13 := by constructive_ring
  simp only [turnOf]; rw [e]
  exact Prod.ext (div_eq_of_eq_mul h13 (by rw [div_mul_cancel h13]; constructive_ring))
    (div_eq_of_eq_mul h13 (by rw [div_mul_cancel h13]; constructive_ring))

/-! ## G. Drift: in the dual plane the size multiplies and the ghost ratio adds -/

/-- For dual values (a, b), (c, d) with a, c ≠ 0: the product's size is a·c and its ghost ratio is b/a + d/c. -/
theorem dual_ratio (a b c d : α) (ha : a ≠ 0) (hc : c ≠ 0) :
    (umul 0 0 (a, b) (c, d)).1 = a * c ∧
      (umul 0 0 (a, b) (c, d)).2 / (umul 0 0 (a, b) (c, d)).1 = b / a + d / c := by
  simp only [umul]
  have e1 : a * c + 0 * (b * d) = a * c := by constructive_ring
  refine ⟨e1, ?_⟩
  rw [e1]
  apply div_eq_of_eq_mul (mul_ne_zero ha hc)
  have hqa := mul_inv_cancel a ha; have hqc := mul_inv_cancel c hc
  simp only [div_def]
  generalize a⁻¹ = qa at *; generalize c⁻¹ = qc at *
  calc a * d + b * c + 0 * (b * d) = b * c * (a * qa) + d * a * (c * qc) := by rw [hqa, hqc]; constructive_ring
    _ = (b * qa + d * qc) * (a * c) := by constructive_ring

end OrderedField

end PrimeExponents
