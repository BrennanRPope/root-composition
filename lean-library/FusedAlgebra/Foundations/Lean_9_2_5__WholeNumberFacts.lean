/-
  FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts: divisor facts of whole numbers proved without choice (tree 9.2.5)
  ======================================================================================================================

  Companion: docs/CHOICE-FREE.md. Core Lean 4 only.

  One home for the everyday facts about common divisors of whole numbers: the gcd divides both numbers, every common
  divisor divides the gcd, the gcd is a sum of whole multiples of the two numbers (Bézout), and the coprime facts that
  follow (a coprime factor can be cancelled from a divisibility, coprime divisors multiply, powers and products of
  numbers coprime to k stay coprime to k). Core Lean's `Nat.gcd` and `Nat.Coprime` are themselves free of choice, but
  core's proofs of these facts reach `Classical.choice` (even `Nat.gcd_dvd_left` does, through `Nat.gcd.induction`).
  Each fact here carries the name and arguments of core's, so a page changes `Nat.x` into `WholeNumberFacts.x` and
  nothing else.

  How: one walk down Euclid's steps, gcd m k = gcd (k mod m) m, by recursion on a bound for the first number, in
  place of core's well-founded induction. Nothing here is new as mathematics.

  Sections:
    1. The gcd divides both, and every common divisor divides it.
    2. Bézout: the gcd as a sum of whole multiples.
    3. Coprime facts.
    4. The first n whole numbers have no repeats.
    5. Dividing a bound; parity steps.
    6. Signed whole numbers: the gcd of two integers.
    7. Whole numbers that wrap round n: the ring on Fin n.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace WholeNumberFacts

open Nat (gcd Coprime)

/-! ## 1. The gcd divides both, and every common divisor divides it -/

/-- Euclid's walk with a bound: below the bound n, the gcd divides both numbers. -/
theorem gcd_dvd_of_lt : ∀ (n m k : Nat), m < n → gcd m k ∣ m ∧ gcd m k ∣ k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, k, _ => by rw [Nat.gcd_zero_left]; exact ⟨Nat.dvd_zero k, Nat.dvd_refl k⟩
  | n + 1, m + 1, k, h => by
    have ih := gcd_dvd_of_lt n (k % (m + 1)) (m + 1)
      (Nat.lt_of_lt_of_le (Nat.mod_lt k (Nat.succ_pos m)) (Nat.le_of_lt_succ h))
    rw [Nat.gcd_rec]
    exact ⟨ih.2, (Nat.dvd_mod_iff ih.2).1 ih.1⟩

/-- The gcd divides both numbers. -/
theorem gcd_dvd (m k : Nat) : gcd m k ∣ m ∧ gcd m k ∣ k := gcd_dvd_of_lt (m + 1) m k (Nat.lt_succ_self m)

/-- The gcd divides the first number. -/
theorem gcd_dvd_left (m k : Nat) : gcd m k ∣ m := (gcd_dvd m k).1

/-- The gcd divides the second number. -/
theorem gcd_dvd_right (m k : Nat) : gcd m k ∣ k := (gcd_dvd m k).2

/-- Euclid's walk with a bound: below the bound n, a common divisor divides the gcd. -/
theorem dvd_gcd_of_lt : ∀ (n m k d : Nat), m < n → d ∣ m → d ∣ k → d ∣ gcd m k
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, k, d, _, _, hk => by rw [Nat.gcd_zero_left]; exact hk
  | n + 1, m + 1, k, d, h, hm, hk => by
    rw [Nat.gcd_rec]
    exact dvd_gcd_of_lt n (k % (m + 1)) (m + 1) d
      (Nat.lt_of_lt_of_le (Nat.mod_lt k (Nat.succ_pos m)) (Nat.le_of_lt_succ h)) ((Nat.dvd_mod_iff hm).2 hk) hm

/-- Every common divisor divides the gcd. -/
theorem dvd_gcd {d m k : Nat} (hm : d ∣ m) (hk : d ∣ k) : d ∣ gcd m k :=
  dvd_gcd_of_lt (m + 1) m k d (Nat.lt_succ_self m) hm hk

/-- The gcd does not depend on the order. -/
theorem gcd_comm (m k : Nat) : gcd m k = gcd k m :=
  Nat.dvd_antisymm (dvd_gcd (gcd_dvd_right m k) (gcd_dvd_left m k)) (dvd_gcd (gcd_dvd_right k m) (gcd_dvd_left k m))

/-! ## 2. Bézout: the gcd as a sum of whole multiples -/

/-- Euclid's walk with a bound: below the bound n, the gcd is m·x + k·y for some whole numbers x, y. -/
theorem bezout_of_lt : ∀ (n m k : Nat), m < n → ∃ x y : Int, (gcd m k : Int) = m * x + k * y
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, k, _ => ⟨0, 1, by rw [Nat.gcd_zero_left]; constructive_ring⟩
  | n + 1, m + 1, k, h => by
    obtain ⟨x, y, e⟩ := bezout_of_lt n (k % (m + 1)) (m + 1)
      (Nat.lt_of_lt_of_le (Nat.mod_lt k (Nat.succ_pos m)) (Nat.le_of_lt_succ h))
    have hk : ((k % (m + 1) : Nat) : Int) + ((m + 1 : Nat) : Int) * ((k / (m + 1) : Nat) : Int) = (k : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mod_add_div]
    refine ⟨y - ((k / (m + 1) : Nat) : Int) * x, x, ?_⟩
    rw [Nat.gcd_rec, e, ← hk]
    constructive_ring

/-- **Bézout**: the gcd of m and k is m·x + k·y for some whole numbers x and y. -/
theorem bezout (m k : Nat) : ∃ x y : Int, (gcd m k : Int) = m * x + k * y := bezout_of_lt (m + 1) m k (Nat.lt_succ_self m)

/-! ## 3. Coprime facts -/

/-- Coprime numbers make 1: 1 = m·x + k·y. -/
theorem Coprime.exists_combination {m k : Nat} (h : Coprime m k) : ∃ x y : Int, (1 : Int) = m * x + k * y := by
  obtain ⟨x, y, e⟩ := bezout m k
  exact ⟨x, y, by rw [← e, show gcd m k = 1 from h]; rfl⟩

/-- Numbers that make 1 are coprime. -/
theorem coprime_of_combination {m k : Nat} {x y : Int} (e : (1 : Int) = m * x + k * y) : Coprime m k := by
  have h1 : ((gcd m k : Nat) : Int) ∣ (m : Int) * x := Int.dvd_trans (Int.ofNat_dvd.2 (gcd_dvd_left m k)) (Int.dvd_mul_right _ _)
  have h2 : ((gcd m k : Nat) : Int) ∣ (k : Int) * y := Int.dvd_trans (Int.ofNat_dvd.2 (gcd_dvd_right m k)) (Int.dvd_mul_right _ _)
  have h3 : ((gcd m k : Nat) : Int) ∣ ((1 : Nat) : Int) := by rw [Int.natCast_one, e]; exact Int.dvd_add h1 h2
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.1 h3)

/-- Coprime the other way round. -/
theorem Coprime.symm {n m : Nat} (h : Coprime n m) : Coprime m n := by
  show gcd m n = 1; rw [gcd_comm]; exact h

/-- A factor coprime to k can be cancelled: k ∣ m·n with k, n coprime gives k ∣ m. -/
theorem Coprime.dvd_of_dvd_mul_right {k n m : Nat} (H1 : Coprime k n) (H2 : k ∣ m * n) : k ∣ m := by
  obtain ⟨x, y, e⟩ := Coprime.exists_combination H1
  obtain ⟨c, hc⟩ := H2
  have hm : (m : Int) = k * (m * x + c * y) := by
    have hc' : (m : Int) * n = k * c := by rw [← Int.natCast_mul, ← Int.natCast_mul, hc]
    calc (m : Int) = m * (k * x + n * y) := by rw [← e]; constructive_ring
      _ = k * (m * x) + (m * n) * y := by constructive_ring
      _ = k * (m * x + c * y) := by rw [hc']; constructive_ring
  exact Int.ofNat_dvd.1 ⟨_, hm⟩

/-- A factor coprime to k can be cancelled: k ∣ m·n with k, m coprime gives k ∣ n. -/
theorem Coprime.dvd_of_dvd_mul_left {k m n : Nat} (H1 : Coprime k m) (H2 : k ∣ m * n) : k ∣ n :=
  Coprime.dvd_of_dvd_mul_right H1 (by rw [Nat.mul_comm]; exact H2)

/-- Coprime divisors multiply: m ∣ a and n ∣ a with m, n coprime give m·n ∣ a. -/
theorem Coprime.mul_dvd_of_dvd_of_dvd {m n a : Nat} (hmn : Coprime m n) (hm : m ∣ a) (hn : n ∣ a) : m * n ∣ a := by
  obtain ⟨c, hc⟩ := hm
  have : n ∣ c := Coprime.dvd_of_dvd_mul_left (Coprime.symm hmn) (hc ▸ hn)
  rw [hc]; exact Nat.mul_dvd_mul_left m this

/-- A product of two numbers coprime to k is coprime to k. -/
theorem Coprime.mul {m n k : Nat} (H1 : Coprime m k) (H2 : Coprime n k) : Coprime (m * n) k := by
  obtain ⟨a, b, e1⟩ := Coprime.exists_combination H1
  obtain ⟨c, d, e2⟩ := Coprime.exists_combination H2
  refine coprime_of_combination (x := a * c) (y := m * a * d + b) ?_
  rw [Int.natCast_mul]
  calc (1 : Int) = (m * a + k * b) * 1 := by rw [← e1]; constructive_ring
    _ = (m * a + k * b) * (n * c + k * d) := by rw [← e2]
    _ = (m : Int) * n * (a * c) + k * (m * a * d + b) + (k * b) * (n * c + k * d) - k * b := by constructive_ring
    _ = (m : Int) * n * (a * c) + k * (m * a * d + b) := by rw [← e2]; constructive_ring

/-- A number coprime to two numbers is coprime to their product. -/
theorem Coprime.mul_right {k m n : Nat} (H1 : Coprime k m) (H2 : Coprime k n) : Coprime k (m * n) :=
  Coprime.symm (Coprime.mul (Coprime.symm H1) (Coprime.symm H2))

/-- A power of a number coprime to k is coprime to k. -/
theorem Coprime.pow_left {m k : Nat} (n : Nat) (H1 : Coprime m k) : Coprime (m ^ n) k := by
  induction n with
  | zero => exact coprime_of_combination (x := 1) (y := 0) (by rw [Nat.pow_zero, Int.natCast_one]; constructive_ring)
  | succ n ih => rw [Nat.pow_succ]; exact Coprime.mul ih H1

/-- Coprime to m, then coprime to every power of m. -/
theorem Coprime.pow_right {k m : Nat} (n : Nat) (H : Coprime k m) : Coprime k (m ^ n) :=
  Coprime.symm (Coprime.pow_left n (Coprime.symm H))

/-- Coprime numbers have coprime powers. -/
theorem Coprime.pow {k l : Nat} (m n : Nat) (H : Coprime k l) : Coprime (k ^ m) (l ^ n) :=
  Coprime.pow_right n (Coprime.pow_left m H)

/-- The gcd with a positive number is positive. -/
theorem gcd_pos_of_pos_left {m : Nat} (n : Nat) (h : 0 < m) : 0 < gcd m n :=
  Nat.pos_of_ne_zero fun e => Nat.ne_of_gt h (Nat.eq_zero_of_zero_dvd (e ▸ gcd_dvd_left m n))

/-- A divisor of a number coprime to n is itself coprime to n. -/
theorem Coprime.coprime_dvd_left {m k n : Nat} (H1 : m ∣ k) (H2 : Coprime k n) : Coprime m n := by
  have h : gcd m n ∣ gcd k n := dvd_gcd (Nat.dvd_trans (gcd_dvd_left m n) H1) (gcd_dvd_right m n)
  rw [H2.gcd_eq_one] at h
  exact Nat.eq_one_of_dvd_one h

/-- A number coprime to k is coprime to every divisor of k. -/
theorem Coprime.coprime_dvd_right {m k n : Nat} (H1 : n ∣ m) (H2 : Coprime k m) : Coprime k n :=
  Coprime.symm (Coprime.coprime_dvd_left H1 (Coprime.symm H2))

/-- Every pair of whole numbers is a coprime pair times their gcd. -/
theorem exists_coprime (m n : Nat) : ∃ m' n', Coprime m' n' ∧ m = m' * gcd m n ∧ n = n' * gcd m n := by
  rcases Nat.eq_zero_or_pos (gcd m n) with hg | hg
  · have hm : m = 0 := Nat.eq_zero_of_zero_dvd (hg ▸ gcd_dvd_left m n)
    have hn : n = 0 := Nat.eq_zero_of_zero_dvd (hg ▸ gcd_dvd_right m n)
    exact ⟨1, 1, by decide, by rw [hg, hm], by rw [hg, hn]⟩
  · refine ⟨m / gcd m n, n / gcd m n, ?_, (Nat.div_mul_cancel (gcd_dvd_left m n)).symm,
      (Nat.div_mul_cancel (gcd_dvd_right m n)).symm⟩
    show gcd (m / gcd m n) (n / gcd m n) = 1
    have hm : gcd (m / gcd m n) (n / gcd m n) * gcd m n ∣ m := by
      conv => rhs; rw [← Nat.div_mul_cancel (gcd_dvd_left m n)]
      exact Nat.mul_dvd_mul_right (gcd_dvd_left _ _) _
    have hn : gcd (m / gcd m n) (n / gcd m n) * gcd m n ∣ n := by
      conv => rhs; rw [← Nat.div_mul_cancel (gcd_dvd_right m n)]
      exact Nat.mul_dvd_mul_right (gcd_dvd_right _ _) _
    have h1 : gcd (m / gcd m n) (n / gcd m n) * gcd m n ∣ 1 * gcd m n := by
      rw [Nat.one_mul]; exact dvd_gcd hm hn
    exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_right hg h1)

/-! ## 4. The first n whole numbers have no repeats -/

/-- The list 0, 1, …, n − 1 goes up (core's `List.pairwise_lt_range` reaches choice). -/
theorem pairwise_lt_range : ∀ n, (List.range n).Pairwise (· < ·)
  | 0 => .nil
  | n + 1 => by
    rw [List.range_succ, List.pairwise_append]
    exact ⟨pairwise_lt_range n, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact List.mem_range.mp ha⟩

/-- The list 0, 1, …, n − 1 has no repeats (core's `List.nodup_range` reaches choice). -/
theorem nodup_range (n : Nat) : (List.range n).Nodup := (pairwise_lt_range n).imp Nat.ne_of_lt


/-! ## 5. Dividing a bound -/

/-- If m < n·k then m div n < k (core's `Nat.div_lt_of_lt_mul` reaches choice). -/
theorem div_lt_of_lt_mul {m n k : Nat} (h : m < n * k) : m / n < k :=
  match Nat.lt_or_ge (m / n) k with
  | .inl hl => hl
  | .inr hg =>
    absurd (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.mul_le_mul_left n hg) (Nat.mul_div_le m n))) (Nat.lt_irrefl m)


/-- n div k is at most n (core's `Nat.div_le_self` reaches choice). -/
theorem div_le_self (n k : Nat) : n / k ≤ n :=
  match Nat.eq_zero_or_pos k with
  | .inl hk => by rw [hk, Nat.div_zero]; exact Nat.zero_le n
  | .inr hk => Nat.le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.mul_div_le n k)

/-- For n > 0 and k > 1, n div k is below n (core's `Nat.div_lt_self` reaches choice). -/
theorem div_lt_self {n k : Nat} (hn : 0 < n) (hk : 1 < k) : n / k < n :=
  div_lt_of_lt_mul (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hn)
    (by rw [← Nat.two_mul]; exact Nat.mul_le_mul_right n hk))

/-- Strong induction: a fact that holds at n whenever it holds below n holds everywhere (core's `Nat.strongRecOn`
    reaches choice). -/
theorem strong_induction {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n :=
  have key : ∀ N m, m < N → P m := fun N => Nat.rec (fun m hm => absurd hm (Nat.not_lt_zero m))
    (fun _ ih m hm => h m fun k hk => ih k (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ hm))) N
  key (n + 1) n (Nat.lt_succ_self n)

/-- An odd whole number is never even: 2a + 1 ≠ 2b (compare remainders on division by 2). -/
theorem two_mul_add_one_ne_two_mul (a b : Nat) : 2 * a + 1 ≠ 2 * b := by
  intro h
  have h1 : (1 + 2 * a) % 2 = (2 * b) % 2 := by rw [Nat.add_comm]; exact congrArg (· % 2) h
  rw [Nat.add_mul_mod_self_left, Nat.mul_mod_right] at h1
  exact absurd h1 (by decide)

/-- One step flips the parity: an even n is followed by an odd n + 1. -/
theorem succ_mod_two_of_mod_two_eq_zero {n : Nat} (h : n % 2 = 0) : (n + 1) % 2 = 1 := by
  have hq := Nat.mod_add_div n 2
  rw [h] at hq
  rw [← hq, show 0 + 2 * (n / 2) + 1 = 1 + 2 * (n / 2) by constructive_arith, Nat.add_mul_mod_self_left]

/-- One step flips the parity: an odd n is followed by an even n + 1. -/
theorem succ_mod_two_of_mod_two_eq_one {n : Nat} (h : n % 2 = 1) : (n + 1) % 2 = 0 := by
  have hq := Nat.mod_add_div n 2
  rw [h] at hq
  rw [← hq, show 1 + 2 * (n / 2) + 1 = 0 + 2 * (n / 2 + 1) by constructive_arith, Nat.add_mul_mod_self_left]

/-! ## 6. Signed whole numbers: the gcd of two integers

`Int.gcd a b` is `Nat.gcd a.natAbs b.natAbs`, so each fact below is read off the whole-number ones above through
`Int.ofNat_dvd_left` (n divides z as an integer exactly when n divides |z|). Core's proofs of these reach choice
through `Nat.gcd.induction`. Each keeps core's name and arguments: a page changes `Int.x` into
`WholeNumberFacts.Int.x`. -/

/-- Two pairs with the same common divisors have the same gcd. -/
theorem gcd_eq_of_common {a b c d : Nat} (h : ∀ e, (e ∣ a ∧ e ∣ b) ↔ (e ∣ c ∧ e ∣ d)) : gcd a b = gcd c d :=
  Nat.dvd_antisymm
    (dvd_gcd ((h _).mp (gcd_dvd a b)).1 ((h _).mp (gcd_dvd a b)).2)
    (dvd_gcd ((h _).mpr (gcd_dvd c d)).1 ((h _).mpr (gcd_dvd c d)).2)

/-- A number's gcd with itself is the number. -/
theorem gcd_self (a : Nat) : gcd a a = a :=
  Nat.dvd_antisymm (gcd_dvd_left a a) (dvd_gcd (Nat.dvd_refl a) (Nat.dvd_refl a))

/-- A common factor comes out of the gcd: gcd(m·n, m·k) = m·gcd(n, k). -/
theorem gcd_mul_left (m n k : Nat) : gcd (m * n) (m * k) = m * gcd n k := by
  apply Nat.dvd_antisymm
  · obtain ⟨x, y, hxy⟩ := bezout n k
    have h1 : (gcd (m * n) (m * k) : _root_.Int) ∣ ((m * n : Nat) : _root_.Int) :=
      _root_.Int.ofNat_dvd.mpr (gcd_dvd_left _ _)
    have h2 : (gcd (m * n) (m * k) : _root_.Int) ∣ ((m * k : Nat) : _root_.Int) :=
      _root_.Int.ofNat_dvd.mpr (gcd_dvd_right _ _)
    have e : ((m * gcd n k : Nat) : _root_.Int) = ((m * n : Nat) : _root_.Int) * x + ((m * k : Nat) : _root_.Int) * y := by
      rw [_root_.Int.natCast_mul, hxy, _root_.Int.natCast_mul, _root_.Int.natCast_mul]; constructive_ring
    exact _root_.Int.ofNat_dvd.mp (by
      rw [e]; exact _root_.Int.dvd_add (_root_.Int.dvd_trans h1 (_root_.Int.dvd_mul_right _ x))
        (_root_.Int.dvd_trans h2 (_root_.Int.dvd_mul_right _ y)))
  · exact dvd_gcd (Nat.mul_dvd_mul_left m (gcd_dvd_left n k)) (Nat.mul_dvd_mul_left m (gcd_dvd_right n k))

/-- The gcd of k-th powers is the k-th power of the gcd. -/
theorem pow_gcd_pow (n m k : Nat) : gcd (n ^ k) (m ^ k) = gcd n m ^ k := by
  match Nat.eq_zero_or_pos (gcd n m) with
  | .inl hg =>
    have hn : n = 0 := Nat.eq_zero_of_zero_dvd (hg ▸ gcd_dvd_left n m)
    have hm : m = 0 := Nat.eq_zero_of_zero_dvd (hg ▸ gcd_dvd_right n m)
    subst hn; subst hm; rw [hg]; exact gcd_self _
  | .inr hg =>
    obtain ⟨a, ha⟩ := gcd_dvd_left n m
    obtain ⟨b, hb⟩ := gcd_dvd_right n m
    generalize hgdef : gcd n m = g at ha hb hg ⊢
    have hcop : gcd a b = 1 := by
      have := gcd_mul_left g a b
      rw [← ha, ← hb, hgdef] at this
      exact Nat.eq_of_mul_eq_mul_left hg (this.symm.trans (Nat.mul_one g).symm)
    have hc : Coprime (a ^ k) (b ^ k) := Coprime.symm (Coprime.pow_left k (Coprime.symm (Coprime.pow_left k hcop)))
    rw [ha, hb, Nat.mul_pow, Nat.mul_pow, gcd_mul_left, show gcd (a ^ k) (b ^ k) = 1 from hc, Nat.mul_one]

/-- a ∣ b gives aⁿ ∣ bⁿ. -/
theorem pow_dvd_pow_of_dvd {a b : Nat} (h : a ∣ b) : ∀ n, a ^ n ∣ b ^ n
  | 0 => Nat.dvd_refl 1
  | n + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd h n) h

/-- For n ≠ 0, aⁿ ∣ bⁿ exactly when a ∣ b: divide both by their gcd, and the coprime parts' powers can only divide
    when the first part is 1. -/
theorem pow_dvd_pow_iff {a b n : Nat} (hn : n ≠ 0) : a ^ n ∣ b ^ n ↔ a ∣ b := by
  constructor
  · intro h
    match Nat.eq_zero_or_pos (gcd a b) with
    | .inl hg =>
      have ha : a = 0 := Nat.eq_zero_of_zero_dvd (hg ▸ gcd_dvd_left a b)
      have hb : b = 0 := Nat.eq_zero_of_zero_dvd (hg ▸ gcd_dvd_right a b)
      rw [ha, hb]; exact Nat.dvd_refl 0
    | .inr hg =>
      obtain ⟨a', ha⟩ := gcd_dvd_left a b
      obtain ⟨b', hb⟩ := gcd_dvd_right a b
      generalize hgdef : gcd a b = g at ha hb hg
      have hcop : gcd a' b' = 1 := by
        have := gcd_mul_left g a' b'
        rw [← ha, ← hb, hgdef] at this
        exact Nat.eq_of_mul_eq_mul_left hg (this.symm.trans (Nat.mul_one g).symm)
      have h' : a' ^ n ∣ b' ^ n := by
        rw [ha, hb, Nat.mul_pow, Nat.mul_pow] at h
        exact Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hg) h
      have hc : gcd (a' ^ n) (b' ^ n) = 1 := Coprime.pow n n hcop
      have h1 : a' ^ n ∣ 1 := hc ▸ dvd_gcd (Nat.dvd_refl _) h'
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have ha1 : a' ∣ 1 := Nat.dvd_trans (by rw [hk, Nat.pow_succ]; exact Nat.dvd_mul_left a' _) h1
      rw [ha, hb, Nat.dvd_one.mp ha1, Nat.mul_one]; exact Nat.dvd_mul_right g b'
  · intro h; exact pow_dvd_pow_of_dvd h n

/-- For a > 1, a larger exponent gives a larger power. -/
theorem pow_lt_pow_right {a m n : Nat} (ha : 1 < a) (h : m < n) : a ^ m < a ^ n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ n ih =>
    have hp : 0 < a ^ n := Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one ha)
    have h2 : a ^ n * 2 ≤ a ^ n * a := Nat.mul_le_mul_left (a ^ n) ha
    rw [Nat.pow_succ]
    match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | .inl h' => have := ih h'; constructive_linarith
    | .inr h' => subst h'; constructive_linarith

/-- For a > 1, equal powers have equal exponents. -/
theorem pow_right_inj {a m n : Nat} (ha : 1 < a) : a ^ m = a ^ n ↔ m = n :=
  ⟨fun h => match Nat.lt_trichotomy m n with
    | .inl hl => absurd h (Nat.ne_of_lt (pow_lt_pow_right ha hl))
    | .inr (.inl he) => he
    | .inr (.inr hg) => absurd h (Nat.ne_of_gt (pow_lt_pow_right ha hg)),
   fun h => h ▸ rfl⟩

namespace Int

/-- Two pairs of integers with the same common divisors have the same gcd. -/
theorem gcd_eq_of_common {a b c d : _root_.Int} (h : ∀ e : _root_.Int, (e ∣ a ∧ e ∣ b) ↔ (e ∣ c ∧ e ∣ d)) :
    a.gcd b = c.gcd d := by
  show gcd a.natAbs b.natAbs = gcd c.natAbs d.natAbs
  apply WholeNumberFacts.gcd_eq_of_common
  intro e
  rw [← _root_.Int.ofNat_dvd_left, ← _root_.Int.ofNat_dvd_left, ← _root_.Int.ofNat_dvd_left,
    ← _root_.Int.ofNat_dvd_left]
  exact h e

theorem gcd_dvd_natAbs_left (a b : _root_.Int) : a.gcd b ∣ a.natAbs := WholeNumberFacts.gcd_dvd_left _ _

theorem gcd_dvd_natAbs_right (a b : _root_.Int) : a.gcd b ∣ b.natAbs := WholeNumberFacts.gcd_dvd_right _ _

theorem gcd_dvd_left (a b : _root_.Int) : (a.gcd b : _root_.Int) ∣ a :=
  _root_.Int.ofNat_dvd_left.mpr (gcd_dvd_natAbs_left a b)

theorem gcd_dvd_right (a b : _root_.Int) : (a.gcd b : _root_.Int) ∣ b :=
  _root_.Int.ofNat_dvd_left.mpr (gcd_dvd_natAbs_right a b)

theorem dvd_gcd {a b : _root_.Int} {c : Nat} (ha : (c : _root_.Int) ∣ a) (hb : (c : _root_.Int) ∣ b) : c ∣ a.gcd b :=
  WholeNumberFacts.dvd_gcd (_root_.Int.ofNat_dvd_left.mp ha) (_root_.Int.ofNat_dvd_left.mp hb)

theorem gcd_comm (a b : _root_.Int) : a.gcd b = b.gcd a :=
  gcd_eq_of_common fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

/-- An integer dividing both divides 1 exactly when the gcd is 1. -/
theorem gcd_eq_one_iff {m n : _root_.Int} : m.gcd n = 1 ↔ ∀ c : _root_.Int, c ∣ m → c ∣ n → c ∣ 1 := by
  constructor
  · intro h c hm hn
    have hd := dvd_gcd (_root_.Int.natAbs_dvd.mpr hm) (_root_.Int.natAbs_dvd.mpr hn)
    rw [h] at hd
    exact _root_.Int.natAbs_dvd_natAbs.mp (by rw [_root_.Int.natAbs_one]; exact hd)
  · intro h
    have h1 := h _ (gcd_dvd_left m n) (gcd_dvd_right m n)
    exact Nat.dvd_one.mp (_root_.Int.ofNat_dvd_left.mp h1)

theorem gcd_ne_zero_right {b a : _root_.Int} (hb : b ≠ 0) : a.gcd b ≠ 0 := fun h =>
  hb (_root_.Int.natAbs_eq_zero.mp (Nat.eq_zero_of_zero_dvd (h ▸ gcd_dvd_natAbs_right a b)))

theorem gcd_pos_of_ne_zero_left {a : _root_.Int} (b : _root_.Int) (ha : a ≠ 0) : 0 < a.gcd b :=
  Nat.pos_of_ne_zero fun h => ha (_root_.Int.natAbs_eq_zero.mp (Nat.eq_zero_of_zero_dvd (h ▸ gcd_dvd_natAbs_left a b)))

/-- Adding a multiple of the first number to the second keeps the gcd. -/
theorem gcd_add_mul_left_right (m n k : _root_.Int) : m.gcd (n + m * k) = m.gcd n :=
  gcd_eq_of_common fun e => ⟨fun ⟨h1, h2⟩ => ⟨h1, by
      have := _root_.Int.dvd_sub h2 (_root_.Int.dvd_trans h1 (_root_.Int.dvd_mul_right m k))
      rwa [show n + m * k - m * k = n by constructive_ring] at this⟩,
    fun ⟨h1, h2⟩ => ⟨h1, _root_.Int.dvd_add h2 (_root_.Int.dvd_trans h1 (_root_.Int.dvd_mul_right m k))⟩⟩

theorem gcd_self_add_right (m n : _root_.Int) : m.gcd (m + n) = m.gcd n := by
  rw [show m + n = n + m * 1 by constructive_ring]; exact gcd_add_mul_left_right m n 1

theorem gcd_add_self_right (m n : _root_.Int) : m.gcd (n + m) = m.gcd n := by
  rw [show n + m = n + m * 1 by constructive_ring]; exact gcd_add_mul_left_right m n 1

theorem gcd_sub_self_right (m n : _root_.Int) : m.gcd (n - m) = m.gcd n := by
  rw [show n - m = n + m * (-1) by constructive_ring]; exact gcd_add_mul_left_right m n (-1)

theorem gcd_self_sub_right (m n : _root_.Int) : m.gcd (m - n) = m.gcd n := by
  have e : m.gcd (m - n) = m.gcd (-n) := by
    rw [show m - n = -n + m * 1 by constructive_ring]; exact gcd_add_mul_left_right m (-n) 1
  rw [e]
  exact gcd_eq_of_common fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, _root_.Int.dvd_neg.mp h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, _root_.Int.dvd_neg.mpr h2⟩⟩

theorem gcd_sub_self_left (m n : _root_.Int) : (n - m).gcd m = n.gcd m := by
  rw [gcd_comm, gcd_sub_self_right, gcd_comm]

/-- Coprime to m, an integer that divides m·k divides k. -/
theorem dvd_of_dvd_mul_of_gcd_eq_one {e n m k : _root_.Int} (h : n.gcd m = 1) (hen : e ∣ n) (he : e ∣ m * k) :
    e ∣ k := by
  have hE_N : e.natAbs ∣ n.natAbs := _root_.Int.natAbs_dvd_natAbs.mpr hen
  have hE_MK : e.natAbs ∣ m.natAbs * k.natAbs := by
    rw [← _root_.Int.natAbs_mul]; exact _root_.Int.natAbs_dvd_natAbs.mpr he
  have hcop : Coprime e.natAbs m.natAbs := Nat.dvd_one.mp (by
    have := WholeNumberFacts.dvd_gcd (Nat.dvd_trans (WholeNumberFacts.gcd_dvd_left e.natAbs m.natAbs) hE_N)
      (WholeNumberFacts.gcd_dvd_right e.natAbs m.natAbs)
    exact (show gcd n.natAbs m.natAbs = 1 from h) ▸ this)
  exact _root_.Int.natAbs_dvd_natAbs.mp (Coprime.dvd_of_dvd_mul_left hcop hE_MK)

theorem gcd_mul_right_right_of_gcd_eq_one {n m k : _root_.Int} (h : n.gcd m = 1) : n.gcd (m * k) = n.gcd k :=
  gcd_eq_of_common fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, dvd_of_dvd_mul_of_gcd_eq_one h h1 h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, _root_.Int.dvd_trans h2 (_root_.Int.dvd_mul_left m k)⟩⟩

theorem gcd_mul_left_right_of_gcd_eq_one {n m k : _root_.Int} (h : n.gcd m = 1) : n.gcd (k * m) = n.gcd k := by
  rw [_root_.Int.mul_comm]; exact gcd_mul_right_right_of_gcd_eq_one h

theorem gcd_one_right (n : _root_.Int) : n.gcd 1 = 1 :=
  Nat.dvd_one.mp (by have := gcd_dvd_natAbs_right n 1; rwa [_root_.Int.natAbs_one] at this)

theorem gcd_pow_right_of_gcd_eq_one {n m : _root_.Int} {k : Nat} (h : n.gcd m = 1) : n.gcd (m ^ k) = 1 := by
  induction k with
  | zero => rw [_root_.Int.pow_zero]; exact gcd_one_right n
  | succ k ih => rw [_root_.Int.pow_succ, gcd_mul_left_right_of_gcd_eq_one h]; exact ih

theorem gcd_pow_left_of_gcd_eq_one {n m : _root_.Int} {k : Nat} (h : n.gcd m = 1) : (n ^ k).gcd m = 1 := by
  rw [gcd_comm]; exact gcd_pow_right_of_gcd_eq_one (by rw [gcd_comm]; exact h)

theorem pow_gcd_pow_of_gcd_eq_one {n m : _root_.Int} {k l : Nat} (h : n.gcd m = 1) : (n ^ k).gcd (m ^ l) = 1 :=
  gcd_pow_right_of_gcd_eq_one (gcd_pow_left_of_gcd_eq_one h)

/-- k divides n·gcd(k, m) exactly when it divides n·m (Bézout one way, the gcd dividing m the other). -/
theorem dvd_mul_gcd_iff_dvd_mul {k n m : _root_.Int} : k ∣ n * (k.gcd m : _root_.Int) ↔ k ∣ n * m := by
  constructor
  · intro h; exact _root_.Int.dvd_trans h (_root_.Int.mul_dvd_mul_left n (gcd_dvd_right k m))
  · intro h
    obtain ⟨x, y, hxy⟩ := bezout k.natAbs m.natAbs
    have hk : k ∣ (k.natAbs : _root_.Int) := _root_.Int.dvd_natAbs.mpr (_root_.Int.dvd_refl k)
    have hm : n * m ∣ n * (m.natAbs : _root_.Int) :=
      _root_.Int.mul_dvd_mul_left n (_root_.Int.dvd_natAbs.mpr (_root_.Int.dvd_refl m))
    have e : n * (k.gcd m : _root_.Int) = (n * (k.natAbs : _root_.Int)) * x + (n * (m.natAbs : _root_.Int)) * y := by
      rw [show (k.gcd m : _root_.Int) = (gcd k.natAbs m.natAbs : _root_.Int) from rfl, hxy]; constructive_ring
    rw [e]
    exact _root_.Int.dvd_add (_root_.Int.dvd_trans (_root_.Int.dvd_trans hk (_root_.Int.dvd_mul_left n _))
        (_root_.Int.dvd_mul_right _ x))
      (_root_.Int.dvd_trans (_root_.Int.dvd_trans h hm) (_root_.Int.dvd_mul_right _ y))

theorem gcd_mul_left (m n k : _root_.Int) : (m * n).gcd (m * k) = m.natAbs * n.gcd k := by
  show gcd (m * n).natAbs (m * k).natAbs = m.natAbs * gcd n.natAbs k.natAbs
  rw [_root_.Int.natAbs_mul, _root_.Int.natAbs_mul]; exact WholeNumberFacts.gcd_mul_left _ _ _

theorem pow_gcd_pow {n m : _root_.Int} {k : Nat} : (n ^ k).gcd (m ^ k) = n.gcd m ^ k := by
  show gcd (n ^ k).natAbs (m ^ k).natAbs = gcd n.natAbs m.natAbs ^ k
  rw [_root_.Int.natAbs_pow, _root_.Int.natAbs_pow]; exact WholeNumberFacts.pow_gcd_pow _ _ _

/-- Dividing both by their gcd leaves a coprime pair. -/
theorem gcd_ediv_gcd_ediv_gcd {i j : _root_.Int} (h : 0 < i.gcd j) :
    (i / (i.gcd j : _root_.Int)).gcd (j / (i.gcd j : _root_.Int)) = 1 := by
  apply gcd_eq_one_iff.mpr
  intro c hi hj
  have ei : i = (i / (i.gcd j : _root_.Int)) * (i.gcd j : _root_.Int) := (_root_.Int.ediv_mul_cancel (gcd_dvd_left i j)).symm
  have ej : j = (j / (i.gcd j : _root_.Int)) * (i.gcd j : _root_.Int) := (_root_.Int.ediv_mul_cancel (gcd_dvd_right i j)).symm
  have hci : c * (i.gcd j : _root_.Int) ∣ i := by
    have := _root_.Int.mul_dvd_mul_right (i.gcd j : _root_.Int) hi; rwa [← ei] at this
  have hcj : c * (i.gcd j : _root_.Int) ∣ j := by
    have := _root_.Int.mul_dvd_mul_right (i.gcd j : _root_.Int) hj; rwa [← ej] at this
  have hd := dvd_gcd (_root_.Int.natAbs_dvd.mpr hci) (_root_.Int.natAbs_dvd.mpr hcj)
  rw [_root_.Int.natAbs_mul, _root_.Int.natAbs_natCast] at hd
  have h1 : c.natAbs ∣ 1 := Nat.dvd_of_mul_dvd_mul_right h (by rw [Nat.one_mul]; exact hd)
  exact _root_.Int.natAbs_dvd_natAbs.mp (by rw [_root_.Int.natAbs_one]; exact h1)

/-- An integer leaves remainder 0 or 1 on division by 2. -/
theorem emod_two_eq (x : _root_.Int) : x % 2 = 0 ∨ x % 2 = 1 := by
  have h0 := _root_.Int.emod_nonneg x (show (2 : _root_.Int) ≠ 0 by decide)
  have h1 := _root_.Int.emod_lt_of_pos x (show (0 : _root_.Int) < 2 by decide)
  constructive_arith

/-- An odd integer is never even: 2a + 1 ≠ 2b (compare remainders on division by 2). -/
theorem two_mul_add_one_ne_two_mul (a b : _root_.Int) : 2 * a + 1 ≠ 2 * b := by
  intro h
  have h1 : (1 + 2 * a) % 2 = (2 * b) % 2 := by rw [_root_.Int.add_comm]; exact congrArg (· % 2) h
  rw [_root_.Int.add_mul_emod_self_left, _root_.Int.mul_emod_right] at h1
  exact absurd h1 (by decide)

/-- Reading a remainder from a written form: if a = r + m·k then a and r leave the same remainder on division by m. -/
theorem emod_eq_of_eq_add_mul {a r m k : _root_.Int} (h : a = r + m * k) : a % m = r % m := by
  rw [h, _root_.Int.add_mul_emod_self_left]

/-- An integer leaves remainder 0, 1, 2 or 3 on division by 4 (the four values read from a table). -/
theorem emod_four_cases (a : _root_.Int) : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by
  have h0 := _root_.Int.emod_nonneg a (show (4 : _root_.Int) ≠ 0 by decide)
  have h1 := _root_.Int.emod_lt_of_pos a (show (0 : _root_.Int) < 4 by decide)
  have key : ∀ m : Nat, m < 4 →
      ((m : _root_.Int) = 0 ∨ (m : _root_.Int) = 1 ∨ (m : _root_.Int) = 2 ∨ (m : _root_.Int) = 3) := by decide
  have hn : (((a % 4).toNat : Nat) : _root_.Int) = a % 4 := _root_.Int.toNat_of_nonneg h0
  have := key _ (_root_.Int.ofNat_lt.mp (by rw [hn]; exact h1))
  rwa [hn] at this

/-- An odd integer leaves remainder 1 or 3 on division by 4. -/
theorem emod_four_of_odd {a : _root_.Int} (h : a % 2 = 1) : a % 4 = 3 ∨ a % 4 = 1 := by
  have hq := _root_.Int.emod_add_mul_ediv a 4
  rcases emod_four_cases a with r | r | r | r
  · rw [emod_eq_of_eq_add_mul (show a = 0 + 2 * (2 * (a / 4)) by rw [r] at hq; constructive_linarith)] at h
    exact absurd h (by decide)
  · exact Or.inr r
  · rw [emod_eq_of_eq_add_mul (show a = 0 + 2 * (1 + 2 * (a / 4)) by rw [r] at hq; constructive_linarith)] at h
    exact absurd h (by decide)
  · exact Or.inl r

/-- If a leaves 1 on division by 4, then −a leaves 3. -/
theorem neg_emod_four_of_emod_four_eq_one {a : _root_.Int} (h : a % 4 = 1) : (-a) % 4 = 3 := by
  have hq := _root_.Int.emod_add_mul_ediv a 4
  rw [emod_eq_of_eq_add_mul (show -a = 3 + 4 * (-(a / 4) - 1) by rw [h] at hq; constructive_linarith)]; rfl

/-- If a is even, so is −a. -/
theorem neg_emod_two_of_emod_two_eq_zero {a : _root_.Int} (h : a % 2 = 0) : (-a) % 2 = 0 := by
  have hq := _root_.Int.emod_add_mul_ediv a 2
  rw [emod_eq_of_eq_add_mul (show -a = 0 + 2 * (-(a / 2)) by rw [h] at hq; constructive_linarith)]; rfl

theorem pow_dvd_pow_iff {a b : _root_.Int} {n : Nat} (hn : n ≠ 0) : a ^ n ∣ b ^ n ↔ a ∣ b := by
  rw [← _root_.Int.natAbs_dvd_natAbs, ← _root_.Int.natAbs_dvd_natAbs, _root_.Int.natAbs_pow, _root_.Int.natAbs_pow]
  exact WholeNumberFacts.pow_dvd_pow_iff hn

end Int

/-! ## 7. Whole numbers that wrap round n: the ring on Fin n

The numbers 0, 1, …, n − 1 with adding and multiplying that wrap round n form a commutative ring. Core Lean gives
`Fin n` this ring, but two of its proofs (a negative times a number, and the cast of a negative integer) go through
`omega` and so reach choice. The ring below has the same adding, multiplying and casts, with those two facts proved
from the ring rules themselves; it is given a higher priority, so a page that imports this file uses it. Standard
terms: the integers modulo n, ℤ/nℤ. -/

namespace FinRing
variable {n : Nat} [NeZero n]

/-- The negative of zero is zero, wrapping round n. -/
theorem neg_zero : -(0 : Fin n) = 0 := by
  have h := Lean.Grind.Fin.neg_add_cancel (0 : Fin n)
  rwa [Lean.Grind.Fin.add_zero] at h

/-- Negating twice gives the number back, wrapping round n. -/
theorem neg_neg (a : Fin n) : - -a = a := by
  calc - -a = - -a + (-a + a) := by rw [Lean.Grind.Fin.neg_add_cancel, Lean.Grind.Fin.add_zero]
    _ = (- -a + -a) + a := (Lean.Grind.Fin.add_assoc _ _ _).symm
    _ = a := by rw [Lean.Grind.Fin.neg_add_cancel, Lean.Grind.Fin.add_comm, Lean.Grind.Fin.add_zero]

/-- A negative times a number is the negative of the product: (−a)·b + a·b = (−a + a)·b = 0. -/
theorem neg_mul (a b : Fin n) : (-a) * b = -(a * b) := by
  have hs : (-a) * b + a * b = 0 := by
    rw [Lean.Grind.Fin.mul_comm (-a), Lean.Grind.Fin.mul_comm a, ← Lean.Grind.Fin.left_distrib,
      Lean.Grind.Fin.neg_add_cancel, Lean.Grind.Fin.mul_comm, Lean.Grind.Fin.zero_mul]
  calc (-a) * b = (-a) * b + (a * b + -(a * b)) := by
        rw [Lean.Grind.Fin.add_comm (a * b), Lean.Grind.Fin.neg_add_cancel, Lean.Grind.Fin.add_zero]
    _ = ((-a) * b + a * b) + -(a * b) := (Lean.Grind.Fin.add_assoc _ _ _).symm
    _ = -(a * b) := by rw [hs, Lean.Grind.Fin.add_comm, Lean.Grind.Fin.add_zero]

open Fin.IntCast in
/-- The cast of −i is the negative of the cast of i, case by case on the signs of i and −i. -/
theorem intCast_neg (i : Int) : Int.cast (R := Fin n) (-i) = - Int.cast (R := Fin n) i := by
  show Fin.intCast (-i) = - Fin.intCast i
  unfold Fin.intCast
  rw [_root_.Int.natAbs_neg]
  by_cases h1 : 0 ≤ i <;> by_cases h2 : 0 ≤ -i
  · have h0 : i.natAbs = 0 := _root_.Int.natAbs_eq_zero.mpr (by constructive_linarith)
    simp only [h1, h2, ↓reduceIte]; rw [h0]; exact neg_zero.symm
  · simp only [h1, h2, ↓reduceIte]
  · simp only [h1, h2, ↓reduceIte]; exact (neg_neg _).symm
  · exact absurd (by constructive_linarith : (0 : _root_.Int) ≤ i) h1

/-- Powers wrapping round n, by plain repeated multiplication: (aᵏ mod n). Core's power on `Fin n` takes the fast
    square-and-multiply route, whose recursion reaches choice. -/
def powWrap (a : Fin n) (k : Nat) : Fin n := ⟨a.val ^ k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem powWrap_zero (a : Fin n) : powWrap a 0 = 1 := Fin.ext (by show a.val ^ 0 % n = 1 % n; rw [Nat.pow_zero])

theorem powWrap_succ (a : Fin n) (k : Nat) : powWrap a (k + 1) = powWrap a k * a :=
  Fin.ext (by show a.val ^ (k + 1) % n = (a.val ^ k % n * a.val) % n; rw [Nat.pow_succ, Nat.mod_mul_mod])

open Fin.NatCast Fin.IntCast in
/-- **Whole numbers that wrap round n form a commutative ring**, with no step reaching choice. Same adding,
    multiplying and casts as core's ring on `Fin n`, powers by repeated multiplication; it takes precedence where this
    file is imported. -/
instance (priority := high) commRing (n : Nat) [NeZero n] : Lean.Grind.CommRing (Fin n) where
  nsmul := ⟨fun k i => (k : Fin n) * i⟩
  zsmul := ⟨fun k i => (k : Fin n) * i⟩
  natCast := Fin.NatCast.instNatCast n
  intCast := Fin.IntCast.instIntCast n
  npow := ⟨powWrap⟩
  add_assoc := Lean.Grind.Fin.add_assoc
  add_comm := Lean.Grind.Fin.add_comm
  add_zero := Lean.Grind.Fin.add_zero
  neg_add_cancel := Lean.Grind.Fin.neg_add_cancel
  mul_assoc := Lean.Grind.Fin.mul_assoc
  mul_comm := Lean.Grind.Fin.mul_comm
  mul_one := Lean.Grind.Fin.mul_one
  left_distrib := Lean.Grind.Fin.left_distrib
  zero_mul := Lean.Grind.Fin.zero_mul
  one_mul a := by rw [Lean.Grind.Fin.mul_comm]; exact Lean.Grind.Fin.mul_one a
  mul_zero a := by rw [Lean.Grind.Fin.mul_comm]; exact Lean.Grind.Fin.zero_mul a
  right_distrib a b c := by
    rw [Lean.Grind.Fin.mul_comm (a + b) c, Lean.Grind.Fin.left_distrib, Lean.Grind.Fin.mul_comm c a,
      Lean.Grind.Fin.mul_comm c b]
  pow_zero := powWrap_zero
  pow_succ := powWrap_succ
  ofNat_succ := Lean.Grind.Fin.ofNat_succ
  sub_eq_add_neg := Lean.Grind.Fin.sub_eq_add_neg
  intCast_neg := intCast_neg
  neg_zsmul i a := by
    change (((-i) : _root_.Int) : Fin n) * a = -((i : Fin n) * a)
    rw [intCast_neg, neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl

end FinRing

end WholeNumberFacts
