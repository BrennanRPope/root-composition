/-
  Three classical proofs on the circle-operation cube (called mult-add cube before 1.0)
  ==========================================

  Part of Fused Hyperoperation Algebra. Companion to Lean_7_3_1__HopfInvariantOne.lean and
  the topology page. Pictures: ../fig_cube_proofs.py.

  STATUS: core Lean 4 only (no mathlib), no `sorry`, only Lean's standard
  axioms. Run it with `lean Lean_7_3_1__CubeProofs.lean`. Nothing is taken as given:
  everything is built here from the cube's layer counts.

  `layer n k` is the number of corners of the n-cube with k switches on.
  It is defined by Pascal's rule, which is one circle-operation step: multiplying
  by (1 + x) adds an axis, and every old corner appears twice, once with
  the new switch off and once with it on.

  Proved:
  * binomial:     (1 + x)ⁿ = Σₖ layer n k · xᵏ. The cube's corner pieces
                  add up to the box (the geometric underpinning).
  * prime_dvd_middle: for a prime p, p divides every middle layer of the
                  p-cube.
  * aks_middle:   for n ≥ 2, n divides every middle layer of the n-cube
                  EXACTLY when n is prime. Equivalently (1 + x)ⁿ ≡ 1 + xⁿ
                  mod n, the identity behind the AKS primality test.
  * lucas_step, lucas: C(n,k) mod p is the product of the C's of the
                  base-p digits (Lucas 1878). Split the axes into blocks
                  of p; mod p, only corners whose blocks are all-off or
                  all-on count.
  * frobenius:    (1 + x)ᵖ ≡ 1 + xᵖ mod p: the circle p-th power is the
                  plain p-th power mod p.
  * fermat:       aᵖ ≡ a mod p for every natural number a (Fermat 1640).

  All three theorems are classical. What is new here is only the
  formal check in core Lean and the reading on the cube.

  LIBRARY NOTE: the cube layers (layer, absorb) now come from FusedAlgebra.Lean_0_1_2__Cube.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Lean_0_1_2__Cube
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts
import FusedAlgebra.Foundations.Lean_9_2_5_3__ProofGolf

namespace CircleOp.Cube

/-! ## Primes -/

/-- A prime: at least 2, and its only divisors are 1 and itself. The one definition is the proof golf page's
    (`Moves.ProofGolf.IsPrime`); this is its name on the cube page (Dec 18, 2026, one definition per idea). -/
abbrev IsPrime (p : Nat) : Prop := Moves.ProofGolf.IsPrime p

theorem coprime_of_lt {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) : Nat.Coprime p k := by
  rcases hp.2 _ (WholeNumberFacts.gcd_dvd_left p k) with h | h
  · exact h
  · have : Nat.gcd p k ≤ k := Nat.le_of_dvd hk0 (WholeNumberFacts.gcd_dvd_right p k)
    rw [h] at this; exact absurd this (Nat.not_le_of_lt hkp)

/-- **The middle of the prime cube.** For a prime p, every middle layer
    of the p-cube has a multiple of p corners. -/
theorem prime_dvd_middle {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ layer p k := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp.1)).symm⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk0).symm⟩
  have h := absorb q j
  have hd : q + 1 ∣ (j + 1) * layer (q + 1) (j + 1) := ⟨layer q j, by rw [h]⟩
  exact WholeNumberFacts.Coprime.dvd_of_dvd_mul_left (coprime_of_lt hp hk0 hkp) hd

/-! ## Congruence mod p, on the integers -/

def MEq (p : Nat) (x y : Int) : Prop := (p : Int) ∣ x - y

theorem MEq.refl (p : Nat) (x : Int) : MEq p x x := ⟨0, by constructive_ring⟩
theorem MEq.symm {p x y} (h : MEq p x y) : MEq p y x := by
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, by rw [show y - x = -(x - y) by constructive_ring, hc]; constructive_ring⟩
theorem MEq.trans {p x y z} (h1 : MEq p x y) (h2 : MEq p y z) : MEq p x z := by
  obtain ⟨c, hc⟩ := h1; obtain ⟨d, hd⟩ := h2
  exact ⟨c + d, by rw [show x - z = (x - y) + (y - z) by constructive_ring, hc, hd]; constructive_ring⟩
theorem MEq.add {p x y u v} (h1 : MEq p x y) (h2 : MEq p u v) : MEq p (x + u) (y + v) := by
  obtain ⟨c, hc⟩ := h1; obtain ⟨d, hd⟩ := h2
  exact ⟨c + d, by rw [show x + u - (y + v) = (x - y) + (u - v) by constructive_ring, hc, hd]; constructive_ring⟩
theorem MEq.mul {p x y u v} (h1 : MEq p x y) (h2 : MEq p u v) : MEq p (x * u) (y * v) := by
  obtain ⟨c, hc⟩ := h1; obtain ⟨d, hd⟩ := h2
  exact ⟨c * u + y * d, by rw [show x * u - y * v = (x - y) * u + y * (u - v) by constructive_ring, hc, hd]; constructive_ring⟩
theorem MEq.zero_of_dvd {p : Nat} {x : Int} (h : (p : Int) ∣ x) : MEq p x 0 := by
  obtain ⟨c, hc⟩ := h; exact ⟨c, by rw [show x - 0 = x by constructive_ring]; exact hc⟩

/-- Reading n in base p: n = p·q + r with r < p pins down q and r. -/
theorem divmod_of_eq {p q r : Nat} (hr : r < p) : (p * q + r) / p = q ∧ (p * q + r) % p = r := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left r q hp, Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-! ## Lucas's theorem -/

/-- The block count: split the n axes into blocks of p plus a remainder,
    and count corners whose blocks are each all-off or all-on. -/
def blockCount (p n k : Nat) : Nat := layer (n / p) (k / p) * layer (n % p) (k % p)

theorem blockCount_eq {p a b c d : Nat} (hb : b < p) (hd : d < p) :
    blockCount p (p * a + b) (p * c + d) = layer a c * layer b d := by
  unfold blockCount
  rw [(divmod_of_eq (q := a) hb).1, (divmod_of_eq (q := a) hb).2,
      (divmod_of_eq (q := c) hd).1, (divmod_of_eq (q := c) hd).2]

theorem layer_zero_left (k : Nat) : layer 0 k = if k = 0 then 1 else 0 := by
  cases k <;> rfl

/-- **Lucas, one step.** C(n,k) ≡ C(n div p, k div p) · C(n mod p, k mod p). -/
theorem lucas_step {p : Nat} (hp : IsPrime p) :
    ∀ n k, MEq p (layer n k) (blockCount p n k) := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  intro n
  induction n with
  | zero =>
    intro k
    unfold blockCount
    rw [Nat.zero_div, Nat.zero_mod]
    cases k with
    | zero => rw [Nat.zero_div, Nat.zero_mod]; exact MEq.refl _ _
    | succ k =>
      show MEq p 0 _
      cases hr : (k + 1) % p with
      | succ r => rw [show layer 0 (r + 1) = 0 from rfl, Nat.mul_zero]; exact MEq.refl _ _
      | zero =>
        cases hq : (k + 1) / p with
        | zero =>
          have hk := Nat.div_add_mod (k + 1) p
          rw [hq, hr, Nat.mul_zero] at hk
          exact absurd hk (Nat.succ_ne_zero k).symm
        | succ q => rw [show layer 0 (q + 1) = 0 from rfl, Nat.zero_mul]; exact MEq.refl _ _
  | succ n ih =>
    intro k
    obtain ⟨a, b, hb, hn⟩ : ∃ a b, b < p ∧ n = p * a + b :=
      ⟨n / p, n % p, Nat.mod_lt n hp0, (Nat.div_add_mod n p).symm⟩
    cases k with
    | zero =>
      unfold blockCount
      rw [Nat.zero_div, Nat.zero_mod, layer_zero_right, layer_zero_right, layer_zero_right]
      exact MEq.refl _ _
    | succ k =>
      obtain ⟨c, d, hd, hk⟩ : ∃ c d, d < p ∧ k = p * c + d :=
        ⟨k / p, k % p, Nat.mod_lt k hp0, (Nat.div_add_mod k p).symm⟩
      have IH := MEq.add (ih k) (ih (k + 1))
      rw [layer_succ_succ, Int.natCast_add]
      refine MEq.trans IH ?_
      -- now compare block counts
      rw [hn, hk]
      by_cases hb1 : b + 1 < p <;> by_cases hd1 : d + 1 < p
      · -- no carry anywhere
        rw [Nat.add_assoc (p * a) b 1, Nat.add_assoc (p * c) d 1,
          blockCount_eq hb hd, blockCount_eq hb hd1, blockCount_eq hb1 hd1, layer_succ_succ,
          Nat.mul_add, Int.natCast_add]
        exact MEq.refl _ _
      · -- k carries, n doesn't
        have hdp : d + 1 = p := Nat.le_antisymm hd (Nat.le_of_not_lt hd1)
        have e2 : p * c + d + 1 = p * (c + 1) + 0 := by rw [Nat.mul_succ, Nat.add_assoc, hdp]; rfl
        have hbd : b < d := Nat.lt_of_succ_lt_succ (by show b + 1 < d + 1; rw [hdp]; exact hb1)
        rw [Nat.add_assoc (p * a) b 1, e2, blockCount_eq hb hd, blockCount_eq hb hp0, blockCount_eq hb1 hp0,
          layer_eq_zero b d hbd, layer_zero_right b, layer_zero_right (b + 1), Nat.mul_zero, Int.natCast_zero,
          Int.zero_add]
        exact MEq.refl _ _
      · -- n carries, k doesn't: the prime middle appears
        have hbp : b + 1 = p := Nat.le_antisymm hb (Nat.le_of_not_lt hb1)
        have e1 : p * a + b + 1 = p * (a + 1) + 0 := by rw [Nat.mul_succ, Nat.add_assoc, hbp]; rfl
        rw [e1, Nat.add_assoc (p * c) d 1, blockCount_eq hb hd, blockCount_eq hb hd1, blockCount_eq hp0 hd1,
          show layer 0 (d + 1) = 0 from rfl, Nat.mul_zero, Int.natCast_zero,
          ← Int.natCast_add, ← Nat.mul_add, ← layer_succ_succ, hbp]
        obtain ⟨t, ht⟩ := prime_dvd_middle hp (Nat.zero_lt_succ d) hd1
        rw [ht, Nat.mul_left_comm]
        exact MEq.zero_of_dvd ⟨((layer a c * t : Nat) : Int), Int.natCast_mul p _⟩
      · -- both carry
        have hbp : b + 1 = p := Nat.le_antisymm hb (Nat.le_of_not_lt hb1)
        have hdp : d + 1 = p := Nat.le_antisymm hd (Nat.le_of_not_lt hd1)
        have e1 : p * a + b + 1 = p * (a + 1) + 0 := by rw [Nat.mul_succ, Nat.add_assoc, hbp]; rfl
        have e2 : p * c + d + 1 = p * (c + 1) + 0 := by rw [Nat.mul_succ, Nat.add_assoc, hdp]; rfl
        have hdb : d = b := Nat.succ.inj (hdp.trans hbp.symm)
        rw [e1, e2, blockCount_eq hb hd, blockCount_eq hb hp0, blockCount_eq hp0 hp0, hdb, layer_self,
          layer_zero_right b, show layer 0 0 = 1 from rfl, layer_succ_succ, Nat.mul_one, Nat.mul_one, Nat.mul_one,
          Int.natCast_add]
        exact MEq.refl _ _

/-- Digit by digit in base p: the product of the layers of each digit pair. -/
def digitProd (p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | f + 1, n, k => layer (n % p) (k % p) * digitProd p f (n / p) (k / p)

/-- **Lucas's theorem.** For n, k with at most f base-p digits,
    C(n,k) ≡ product over digits of C(nᵢ, kᵢ)  (mod p). -/
theorem lucas {p : Nat} (hp : IsPrime p) :
    ∀ f n k, n < p ^ f → k < p ^ f → MEq p (layer n k) (digitProd p f n k) := by
  intro f
  induction f with
  | zero =>
    intro n k hn hk
    rw [Nat.pow_zero] at hn hk
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn), Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)]
    exact MEq.refl _ _
  | succ f ih =>
    intro n k hn hk
    rw [Nat.pow_succ, Nat.mul_comm] at hn hk
    have h2 := ih (n / p) (k / p) (WholeNumberFacts.div_lt_of_lt_mul hn) (WholeNumberFacts.div_lt_of_lt_mul hk)
    refine MEq.trans (lucas_step hp n k) ?_
    show MEq p ((layer (n / p) (k / p) * layer (n % p) (k % p) : Nat) : Int)
      ((layer (n % p) (k % p) * digitProd p f (n / p) (k / p) : Nat) : Int)
    rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm ((layer (n / p) (k / p) : Nat) : Int)]
    exact MEq.mul (MEq.refl _ _) h2

/-! ## Primes are exactly where the middle vanishes (the AKS identity) -/

/-- Every n ≥ 2 has a prime factor: the proof in moves, `Moves.ProofGolf.yield_prime_factor` (take the smallest factor
    from 2 up), under the cube page's name (Dec 18, 2026, one proof per fact). -/
theorem exists_prime_factor : ∀ n, 2 ≤ n → ∃ p, IsPrime p ∧ p ∣ n := fun _ hn => Moves.ProofGolf.yield_prime_factor hn

/-- **The AKS identity on the cube.** For n ≥ 2: every middle layer of the
    n-cube has a multiple of n corners exactly when n is prime.
    (Equivalently (1 + x)ⁿ ≡ 1 + xⁿ mod n: the circle n-th power equals
    the plain n-th power, which is the identity behind the AKS test.) -/
theorem aks_middle (n : Nat) (hn : 2 ≤ n) :
    (∀ k, 0 < k → k < n → n ∣ layer n k) ↔ IsPrime n := by
  constructor
  · intro hall
    obtain ⟨p, hp, hpn⟩ := exists_prime_factor n hn
    refine if hpe : p = n then hpe ▸ hp else False.elim ?_
    have hp2 := hp.1
    have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp2
    obtain ⟨m, hm⟩ := hpn
    -- n = p·m with m ≥ 2: m = 0 would make n = 0, and m = 1 would make p = n
    obtain ⟨m', hm'⟩ : ∃ m', n = p * m' + p := by
      cases m with
      | zero => rw [Nat.mul_zero] at hm; rw [hm] at hn; exact absurd hn (by decide)
      | succ m => exact ⟨m, by rw [hm, Nat.mul_succ]⟩
    have hm1 : 1 ≤ m' := by
      cases m' with
      | zero => rw [Nat.mul_zero, Nat.zero_add] at hm'; exact absurd hm'.symm hpe
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hpm : p ≤ p * m' := Nat.le_mul_of_pos_right p hm1
    have hpn' : p < n := by rw [hm']; exact Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le hp0 hpm)
    obtain ⟨t, ht⟩ := hall p hp0 hpn'
    obtain ⟨q, hq⟩ : ∃ q, n = q + 1 := ⟨n - 1, (Nat.sub_add_cancel (Nat.le_trans (by decide) hn)).symm⟩
    obtain ⟨j, hj⟩ : ∃ j, p = j + 1 := ⟨p - 1, (Nat.sub_add_cancel hp0).symm⟩
    have hab := absorb q j
    rw [← hq, ← hj, ht] at hab
    have hcancel : layer q j = p * t := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < n by rw [hq]; exact Nat.zero_lt_succ q)
      rw [← hab, Nat.mul_left_comm]
    have hjp : j < p := by rw [hj]; exact Nat.lt_succ_self j
    have hqform : q = p * m' + j := Nat.succ.inj (by
      show q + 1 = p * m' + j + 1
      rw [← hq, hm', Nat.add_assoc, ← hj])
    have hl := lucas_step hp q j
    have hb : blockCount p q j = 1 := by
      unfold blockCount
      rw [hqform, (divmod_of_eq (q := m') hjp).1, (divmod_of_eq (q := m') hjp).2,
        Nat.div_eq_of_lt hjp, Nat.mod_eq_of_lt hjp, layer_zero_right, layer_self]
    rw [hb, hcancel] at hl
    obtain ⟨c, hc⟩ := hl
    rw [Int.natCast_mul, Int.natCast_one] at hc
    have h1 : (p : Int) ∣ 1 := ⟨(t : Int) - c, by
      rw [show (p : Int) * ((t : Int) - c) = (p : Int) * t - p * c by constructive_ring, ← hc]; constructive_ring⟩
    have hle : (p : Int) ≤ ((1 : Nat) : Int) := Int.le_of_dvd (by decide) h1
    exact Nat.not_le_of_lt hp2 (Int.ofNat_le.mp hle)
  · intro hp k hk0 hkn
    exact prime_dvd_middle hp hk0 hkn

/-! ## The binomial theorem as the cube's corner count -/

def bsum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => bsum f m + f m

/-- `bsum` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem bsum_eq_aggregate (f : Nat → Int) (n : Nat) : bsum f n = (CircleOp.chain 0 ((List.range n).map f)).aggregate :=
  Moves.running_sum_eq_aggregate (bsum f) _ rfl (fun _ => rfl) n

theorem bsum_add (f g : Nat → Int) : ∀ m, bsum (fun k => f k + g k) m = bsum f m + bsum g m
  | 0 => (Int.add_zero 0).symm
  | m + 1 => by
    show bsum (fun k => f k + g k) m + (f m + g m) = (bsum f m + f m) + (bsum g m + g m)
    rw [bsum_add f g m]; constructive_ring

theorem bsum_mul (c : Int) (f : Nat → Int) : ∀ m, bsum (fun k => c * f k) m = c * bsum f m
  | 0 => (Int.mul_zero c).symm
  | m + 1 => by
    show bsum (fun k => c * f k) m + c * f m = c * (bsum f m + f m)
    rw [bsum_mul c f m]; constructive_ring

theorem bsum_shift (f : Nat → Int) : ∀ m, bsum f (m + 1) = f 0 + bsum (fun k => f (k + 1)) m
  | 0 => by show (0 : Int) + f 0 = f 0 + 0; rw [Int.zero_add, Int.add_zero]
  | m + 1 => by
    show bsum f (m + 1) + f (m + 1) = f 0 + (bsum (fun k => f (k + 1)) m + f (m + 1))
    rw [bsum_shift f m]; constructive_ring

theorem bsum_congr (f g : Nat → Int) : ∀ m, (∀ k, k < m → f k = g k) → bsum f m = bsum g m
  | 0, _ => rfl
  | m + 1, h => by
    show bsum f m + f m = bsum g m + g m
    rw [bsum_congr f g m (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem bsum_dvd (d : Int) (f : Nat → Int) : ∀ m, (∀ k, k < m → d ∣ f k) → d ∣ bsum f m
  | 0, _ => ⟨0, (Int.mul_zero d).symm⟩
  | m + 1, h =>
    Int.dvd_add (bsum_dvd d f m (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

/-- A sum of zeros is zero. -/
theorem bsum_zero : ∀ m, bsum (fun _ => (0 : Int)) m = 0
  | 0 => rfl
  | m + 1 => by show bsum (fun _ => (0 : Int)) m + 0 = 0; rw [Int.add_zero, bsum_zero m]

/-- The cube sum: every corner of the n-cube, weighted x per switch that is on. -/
def cubeSum (n : Nat) (x : Int) : Int := bsum (fun k => (layer n k : Int) * x ^ k) (n + 1)

/-- **The cube's corner count.** (1 + x)ⁿ = Σₖ C(n,k) xᵏ: a box of side
    1 + x cut at 1 on every axis falls into the n-cube's corner pieces. -/
theorem binomial : ∀ n x, (1 + x) ^ n = cubeSum n x := by
  intro n x
  induction n with
  | zero =>
    show (1 + x) ^ 0 = 0 + ((layer 0 0 : Nat) : Int) * x ^ 0
    rw [Int.pow_zero, Int.pow_zero]; decide
  | succ n ih =>
    have hc : cubeSum n x = 1 + bsum (fun k => (layer n (k + 1) : Int) * x ^ (k + 1)) n := by
      show bsum (fun k => (layer n k : Int) * x ^ k) (n + 1) = _
      rw [bsum_shift]
      show ((layer n 0 : Nat) : Int) * x ^ 0 + _ = _
      rw [layer_zero_right, Int.natCast_one, Int.pow_zero, Int.one_mul]
    have hT : bsum (fun k => (layer n (k + 1) : Int) * x ^ (k + 1)) (n + 1) = cubeSum n x - 1 := by
      show bsum (fun k => (layer n (k + 1) : Int) * x ^ (k + 1)) n
          + ((layer n (n + 1) : Nat) : Int) * x ^ (n + 1) = _
      rw [hc, layer_eq_zero n (n + 1) (Nat.lt_succ_self n), Int.natCast_zero]; constructive_ring
    have e : (fun k => ((layer (n + 1) (k + 1) : Nat) : Int) * x ^ (k + 1)) =
        (fun k => x * ((layer n k : Int) * x ^ k) + (layer n (k + 1) : Int) * x ^ (k + 1)) := by
      funext k
      show ((layer n k + layer n (k + 1) : Nat) : Int) * x ^ (k + 1) = _
      rw [Int.natCast_add, Int.pow_succ]; constructive_ring
    have step : cubeSum (n + 1) x = x * cubeSum n x + cubeSum n x := by
      show bsum (fun k => ((layer (n + 1) k : Nat) : Int) * x ^ k) (n + 1 + 1) = _
      rw [bsum_shift, e, bsum_add, bsum_mul, hT]
      show ((layer (n + 1) 0 : Nat) : Int) * x ^ 0 + (x * cubeSum n x + (cubeSum n x - 1)) = _
      rw [layer_zero_right, Int.natCast_one, Int.pow_zero]; constructive_ring
    rw [Int.pow_succ, ih, step]; constructive_ring

/-! ## Fermat's little theorem -/

/-- **Circle powers are plain powers mod p.** (1 + x)ᵖ ≡ 1 + xᵖ: in the
    p-cube only the two end corners survive mod p. -/
theorem frobenius {p : Nat} (hp : IsPrime p) (x : Int) : MEq p ((1 + x) ^ p) (1 + x ^ p) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp.1)).symm⟩
  have hmid : ((q + 1 : Nat) : Int) ∣ bsum (fun k => ((layer (q + 1) (k + 1) : Nat) : Int) * x ^ (k + 1)) q := by
    apply bsum_dvd
    intro k hk
    have h := prime_dvd_middle hp (k := k + 1) (Nat.succ_pos k) (by rw [hq]; exact Nat.succ_lt_succ hk)
    rw [hq] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨(c : Int) * x ^ (k + 1), by rw [hc, Int.natCast_mul]; constructive_ring⟩
  obtain ⟨c, hc⟩ := hmid
  refine ⟨c, ?_⟩
  rw [binomial, hq]
  show bsum (fun k => ((layer (q + 1) k : Nat) : Int) * x ^ k) (q + 1)
      + ((layer (q + 1) (q + 1) : Nat) : Int) * x ^ (q + 1) - (1 + x ^ (q + 1)) = ((q + 1 : Nat) : Int) * c
  rw [bsum_shift]
  show ((layer (q + 1) 0 : Nat) : Int) * x ^ 0
      + bsum (fun k => ((layer (q + 1) (k + 1) : Nat) : Int) * x ^ (k + 1)) q
      + ((layer (q + 1) (q + 1) : Nat) : Int) * x ^ (q + 1) - (1 + x ^ (q + 1)) = _
  rw [hc, layer_self, layer_zero_right, Int.natCast_one, Int.pow_zero]
  constructive_ring

-- `fermat` (**Fermat's little theorem.** aᵖ ≡ a (mod p) for every natural number a): same statement as `Moves.ProofGolf.Fermat.prime_power_congruence`, kept there (one proof per fact, Dec 17, 2026).

/-! ## Small checks -/

/-- 9 is not prime, and the 9-cube shows it: layer 3 has 84 corners, not a multiple of 9. -/
example : layer 9 3 = 84 ∧ ¬ (9 ∣ 84) := by decide
/-- Lucas in base 7: C(10,4) = 210, and 10 = 13₇, 4 = 04₇ gives C(1,0)·C(3,4) = 0 ≡ 210. -/
example : layer 10 4 = 210 ∧ digitProd 7 2 10 4 = 0 ∧ 210 % 7 = 0 := by decide

end CircleOp.Cube
