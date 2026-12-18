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

/-! ## 4. The first n whole numbers have no repeats -/

/-- The list 0, 1, …, n − 1 has no repeats (core's `List.nodup_range` reaches choice). -/
theorem nodup_range : ∀ n, (List.range n).Nodup
  | 0 => by rw [List.range_zero]; exact List.nodup_nil
  | n + 1 => by
    rw [List.range_succ]
    exact List.nodup_append.2 ⟨nodup_range n, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact Nat.ne_of_lt (List.mem_range.1 ha)⟩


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

end WholeNumberFacts
