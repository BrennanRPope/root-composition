/-
  Kummer and Wilson on the circle-operation cube (called mult-add cube before 1.0)
  ======================================

  Part of Fused Hyperoperation Algebra. Builds on Lean_7_3_1__CubeProofs.lean (the cube's
  layer counts, primes, Fermat). Pictures: ../fig_kummer_wilson.py.

  STATUS: core Lean 4 only (no mathlib), no `sorry`, only Lean's standard
  axioms. Nothing is taken as given. To run it:
      lean -o CubeProofs.olean Lean_7_3_1__CubeProofs.lean
      LEAN_PATH=.:$(lean --print-prefix)/lib/lean lean Lean_7_3_1__KummerWilson.lean

  Proved:
  * carries_dsum: adding digit by digit in base p, every carry turns p
                  units of digit sum into 1:
                  (p−1)·carries + s(a+b) = s(a) + s(b).
  * dsum_succ:    adding 1 trades each trailing digit p−1 for a carry.
  * layer_val_dsum: (p−1)·v_p(C(j+k,k)) = s(j) + s(k) − s(j+k), from the
                  absorption rule of the cube's layers.
  * kummer:       the exact power of p dividing C(j+k,k), the number of
                  corners of the (j+k)-cube with k switches on, is the
                  number of carries when you add j and k in base p
                  (Kummer 1852).
  * S_pow:        inclusion–exclusion over the cube's corners:
                  Σₖ (−1)ᵏ C(n,k)(c−k)ᵐ is n! for m = n and 0 for m < n.
  * wilson, wilson_iff: (p−1)! ≡ −1 (mod p) for every prime p (Lagrange
                  1771), and its converse; since Dec 18, 2026 they follow from
                  the proof-golf Wilson (9.2.5.3.2, wilson_in_moves) and sit
                  there under the same names (one proof per fact).

  Both theorems are classical. What is new here is only the formal check
  in core Lean and the reading on the cube and the circle-operation circle.

  LIBRARY NOTE: imports the topology CubeProofs module; fact now comes from FusedAlgebra.Lean_0_1_2__Cube.
-/
import FusedAlgebra.Topics.Topology.Lean_7_3_1__CubeProofs
import FusedAlgebra.Foundations.Lean_9_2_5_3_1__GolfFermat

namespace CircleOp.Cube

/-! ## Kummer: carries -/

/-- Each step of the digit recursions shrinks the input: a div p + b div p < a + b when p ≥ 2 and a + b > 0. -/
theorem div_add_div_lt {p a b : Nat} (hp : 2 ≤ p) (hab : 0 < a + b) : a / p + b / p < a + b :=
  match Nat.eq_zero_or_pos a with
  | .inl ha => Nat.add_lt_add_of_le_of_lt (WholeNumberFacts.div_le_self a p)
      (WholeNumberFacts.div_lt_self (by rw [ha, Nat.zero_add] at hab; exact hab) hp)
  | .inr ha => Nat.add_lt_add_of_lt_of_le (WholeNumberFacts.div_lt_self ha hp) (WholeNumberFacts.div_le_self b p)

/-- `val p x`: how many times p divides x (0 when x = 0). -/

def val (p x : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < x ∧ x % p = 0 then 1 + val p (x / p) else 0
termination_by x
decreasing_by exact WholeNumberFacts.div_lt_self h.2.1 h.1

set_option linter.unusedVariables false in
/-- `dsum p x`: the sum of x's digits in base p. -/
def dsum (p x : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < x then x % p + dsum p (x / p) else 0
termination_by x
decreasing_by exact WholeNumberFacts.div_lt_self h.2 h.1

set_option linter.unusedVariables false in
/-- `carries p a b c`: how many carries happen when you add a and b in
    base p, starting with carry c. -/
def carries (p a b c : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < a + b then
    (a % p + b % p + c) / p + carries p (a / p) (b / p) ((a % p + b % p + c) / p)
  else 0
termination_by a + b
decreasing_by exact div_add_div_lt h.1 h.2

theorem dsum_zero (p : Nat) : dsum p 0 = 0 := by rw [dsum, dite_eq_right (fun h => Nat.lt_irrefl 0 h.2)]

theorem dsum_eq {p : Nat} (hp : 2 ≤ p) (x : Nat) : dsum p x = x % p + dsum p (x / p) := by
  rcases Nat.eq_zero_or_pos x with h0 | hx
  · rw [h0, dsum_zero, Nat.zero_mod, Nat.zero_div, dsum_zero]
  · rw [dsum, dite_eq_left ⟨hp, hx⟩]

theorem val_of_mod_ne {p x : Nat} (h : x % p ≠ 0) : val p x = 0 := by
  rw [val, dite_eq_right (fun h' => h h'.2.2)]

theorem val_of_mod_eq {p x : Nat} (hp : 2 ≤ p) (hx : 0 < x) (h : x % p = 0) :
    val p x = 1 + val p (x / p) := by
  rw [val, dite_eq_left ⟨hp, hx, h⟩]

theorem carries_eq {p : Nat} (hp : 2 ≤ p) (a b c : Nat) (hab : 0 < a + b) :
    carries p a b c = (a % p + b % p + c) / p +
      carries p (a / p) (b / p) ((a % p + b % p + c) / p) := by
  rw [carries, dite_eq_left ⟨hp, hab⟩]

theorem carries_zero {p : Nat} (c : Nat) : carries p 0 0 c = 0 := by
  rw [carries, dite_eq_right (fun h => Nat.lt_irrefl 0 h.2)]

/-- Adding digit by digit: each carry turns p units of digit sum into 1. -/
theorem carries_dsum {p : Nat} (hp : 2 ≤ p) : ∀ s a b c, a + b = s → c ≤ 1 →
    (p - 1) * carries p a b c + dsum p (a + b + c) = dsum p a + dsum p b + c := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
  intro s
  induction s using WholeNumberFacts.strong_induction with
  | h s ih =>
  intro a b c hs hc
  rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
  · obtain ⟨ha, hb⟩ := Nat.eq_zero_of_add_eq_zero h0
    subst ha; subst hb
    simp only [Nat.zero_add]
    rw [carries_zero, dsum_eq hp c, dsum_zero]
    have hc' : c % p = c := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc hp)
    have hc'' : c / p = 0 := Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hc hp)
    rw [hc', hc'', dsum_zero]; constructive_linarith
  · rw [carries_eq hp a b c hpos]
    have ra := Nat.mod_add_div a p
    have rb := Nat.mod_add_div b p
    have ma := Nat.mod_lt a hp0
    have mb := Nat.mod_lt b hp0
    generalize hr : a % p + b % p + c = r
    have rr := Nat.mod_add_div r p
    have mr := Nat.mod_lt r hp0
    have hc1 : r / p ≤ 1 := by
      have : r < p * 2 := by constructive_linarith
      exact Nat.le_of_lt_succ (WholeNumberFacts.div_lt_of_lt_mul this)
    have hsum : a + b + c = p * (a / p + b / p + r / p) + r % p := by
      rw [Nat.mul_add, Nat.mul_add]; constructive_linarith
    have dm := divmod_of_eq (q := a / p + b / p + r / p) mr
    rw [← hsum] at dm
    have hlt : a / p + b / p < s := hs ▸ div_add_div_lt hp hpos
    have IH := ih _ hlt (a / p) (b / p) (r / p) rfl hc1
    rw [dsum_eq hp (a + b + c), dm.1, dm.2, dsum_eq hp a, dsum_eq hp b]
    have e1 : (p - 1) * (r / p + carries p (a / p) (b / p) (r / p)) =
        (p - 1) * (r / p) + (p - 1) * carries p (a / p) (b / p) (r / p) := Nat.mul_add _ _ _
    have e2 : (p - 1) * (r / p) + r / p = p * (r / p) := by
      rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp0)]
    rw [e1]
    clear ra rb ma mb mr hc1 hsum dm hlt ih hpos hs e1
    constructive_linarith

/-- Adding 1: the digit sum goes up by 1, minus p−1 for each trailing digit p−1. -/
theorem dsum_succ {p : Nat} (hp : 2 ≤ p) : ∀ x, dsum p (x + 1) + (p - 1) * val p (x + 1) = dsum p x + 1 := by
  have hp0 : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp0
  intro x
  induction x using WholeNumberFacts.strong_induction with
  | h x ih =>
  have rx := Nat.mod_add_div x p
  have mx := Nat.mod_lt x hp0
  rcases Nat.lt_or_ge (x % p + 1) p with h | h
  · have e : x + 1 = p * (x / p) + (x % p + 1) := by constructive_linarith
    have dm := divmod_of_eq (q := x / p) h
    rw [← e] at dm
    rw [val_of_mod_ne (by rw [dm.2]; exact Nat.succ_ne_zero _), dsum_eq hp (x + 1), dm.1, dm.2, dsum_eq hp x]
    constructive_linarith
  · have hxp : x % p + 1 = p := Nat.le_antisymm mx h
    have e : x + 1 = p * (x / p + 1) + 0 := by rw [Nat.mul_add]; constructive_linarith
    have dm := divmod_of_eq (q := x / p + 1) hp0
    rw [← e] at dm
    have hx : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · rw [h0, Nat.zero_mod] at hxp; rw [← hxp] at hp; exact absurd hp (by decide)
      · exact h0
    have IH := ih (x / p) (WholeNumberFacts.div_lt_self hx hp)
    rw [val_of_mod_eq hp (Nat.zero_lt_succ x) dm.2, dm.1, dsum_eq hp (x + 1), dm.1, dm.2, dsum_eq hp x]
    have e1 : (p - 1) * (1 + val p (x / p + 1)) = (p - 1) + (p - 1) * val p (x / p + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    constructive_linarith

/-! ### Exact powers of p -/

/-- `Val p x e`: p^e divides x, and p^(e+1) does not. -/
def Val (p x e : Nat) : Prop := p ^ e ∣ x ∧ ¬ p ^ (e + 1) ∣ x

theorem val_spec {p : Nat} (hp : 2 ≤ p) : ∀ x, 0 < x → Val p x (val p x) := by
  have pp : 0 < p := Nat.lt_of_lt_of_le (by decide) hp
  intro x
  induction x using WholeNumberFacts.strong_induction with
  | h x ih =>
  intro hx
  by_cases h : x % p = 0
  · rw [val_of_mod_eq hp hx h]
    have rx := Nat.mod_add_div x p
    rw [h, Nat.zero_add] at rx
    have hq : 0 < x / p := by
      rcases Nat.eq_zero_or_pos (x / p) with h0 | h0
      · rw [h0, Nat.mul_zero] at rx; rw [← rx] at hx; exact absurd hx (Nat.lt_irrefl 0)
      · exact h0
    have IH := ih (x / p) (WholeNumberFacts.div_lt_self hx hp) hq
    have ex : x = p * (x / p) := rx.symm
    generalize x / p = q at IH ex ⊢
    subst ex
    constructor
    · rw [ Nat.add_comm, Nat.pow_succ, Nat.mul_comm (p ^ _) p]
      exact Nat.mul_dvd_mul_left p IH.1
    · rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm (p ^ _) p, Nat.mul_dvd_mul_iff_left pp]
      exact IH.2
  · rw [val_of_mod_ne h]
    refine ⟨by rw [Nat.pow_zero]; exact Nat.one_dvd x, ?_⟩
    rw [Nat.zero_add, Nat.pow_one]
    intro hd; exact h (Nat.mod_eq_zero_of_dvd hd)

theorem Val.unique {p x e f : Nat} (he : Val p x e) (hf : Val p x f) : e = f := by
  rcases Nat.lt_trichotomy e f with h | h | h
  · exact absurd (Nat.dvd_trans (Nat.pow_dvd_pow p h) hf.1) he.2
  · exact h
  · exact absurd (Nat.dvd_trans (Nat.pow_dvd_pow p h) he.1) hf.2

theorem euclid {p a b : Nat} (hp : IsPrime p) (ha : ¬ p ∣ a) (h : p ∣ a * b) : p ∣ b := by
  have hc : Nat.Coprime p a := by
    rcases hp.2 _ (WholeNumberFacts.gcd_dvd_left p a) with g | g
    · exact g
    · exact absurd (g ▸ WholeNumberFacts.gcd_dvd_right p a) ha
  exact WholeNumberFacts.Coprime.dvd_of_dvd_mul_left hc h

theorem Val.mul {p a b e f : Nat} (hp : IsPrime p) (ha : Val p a e) (hb : Val p b f) :
    Val p (a * b) (e + f) := by
  have pp : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1
  obtain ⟨a', rfl⟩ := ha.1
  obtain ⟨b', rfl⟩ := hb.1
  have na : ¬ p ∣ a' := by
    intro hd; apply ha.2; rw [Nat.pow_succ]; exact Nat.mul_dvd_mul_left _ hd
  have nb : ¬ p ∣ b' := by
    intro hd; apply hb.2; rw [Nat.pow_succ]; exact Nat.mul_dvd_mul_left _ hd
  have e1 : p ^ e * a' * (p ^ f * b') = p ^ (e + f) * (a' * b') := by
    rw [Nat.pow_add, Nat.mul_mul_mul_comm]
  rw [e1]
  refine ⟨Nat.dvd_mul_right _ _, ?_⟩
  rw [Nat.pow_succ, Nat.mul_dvd_mul_iff_left (Nat.pow_pos pp)]
  intro hd
  exact nb (euclid hp na hd)

theorem layer_pos : ∀ n k, k ≤ n → 0 < layer n k
  | n, 0, _ => by rw [layer_zero_right]; exact Nat.zero_lt_one
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, k + 1, h => by
    rw [layer_succ_succ]
    exact Nat.lt_of_lt_of_le (layer_pos n k (Nat.le_of_succ_le_succ h)) (Nat.le_add_right _ _)

/-- The cube count and the digit sums: (p−1)·v_p(C(j+k,k)) = s(j) + s(k) − s(j+k). -/
theorem layer_val_dsum {p : Nat} (hp : IsPrime p) : ∀ k j,
    (p - 1) * val p (layer (j + k) k) + dsum p (j + k) = dsum p j + dsum p k := by
  have p2 := hp.1
  intro k
  induction k with
  | zero =>
    intro j
    rw [Nat.add_zero, layer_zero_right, val_of_mod_ne (by rw [Nat.mod_eq_of_lt p2]; decide),
      dsum_zero, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  | succ k ih =>
    intro j
    have IH := ih j
    have ab := absorb (j + k) k
    have L := val_spec p2 (layer (j + k + 1) (k + 1)) (layer_pos _ _ (Nat.succ_le_succ (Nat.le_add_left k j)))
    have R := val_spec p2 (layer (j + k) k) (layer_pos _ _ (Nat.le_add_left k j))
    have v1 := val_spec p2 (j + k + 1) (Nat.zero_lt_succ _)
    have v2 := val_spec p2 (k + 1) (Nat.zero_lt_succ _)
    have hL := Val.mul hp v2 L
    have hR := Val.mul hp v1 R
    rw [ab] at hL
    have hu := Val.unique hL hR
    have hu' := congrArg (fun t => (p - 1) * t) hu
    simp only [Nat.mul_add] at hu'
    have s1 := dsum_succ p2 (j + k)
    have s2 := dsum_succ p2 k
    show (p - 1) * val p (layer (j + k + 1) (k + 1)) + dsum p (j + k + 1) = dsum p j + dsum p (k + 1)
    constructive_linarith

/-- **Kummer's theorem (1852).** The exact power of p that divides
    C(j+k, k), the number of corners of the (j+k)-cube with k switches on,
    is the number of carries when you add j and k in base p. -/
theorem kummer {p : Nat} (hp : IsPrime p) (j k : Nat) :
    p ^ carries p j k 0 ∣ layer (j + k) k ∧ ¬ p ^ (carries p j k 0 + 1) ∣ layer (j + k) k := by
  have p2 := hp.1
  have h1 := layer_val_dsum hp k j
  have h2 := carries_dsum p2 (j + k) j k 0 rfl (Nat.zero_le 1)
  rw [Nat.add_zero] at h2
  have e : (p - 1) * val p (layer (j + k) k) = (p - 1) * carries p j k 0 := by constructive_linarith
  have e' := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt p2) e
  have := val_spec p2 (layer (j + k) k) (layer_pos _ _ (Nat.le_add_left k j))
  rw [e'] at this
  exact this


/-! ## Wilson: inclusion–exclusion on the cube -/

/-- Signed corner sum over the n-cube: a corner with k switches on counts
    with sign (−1)ᵏ and weight f k. -/
def S (n : Nat) (f : Nat → Int) : Int :=
  bsum (fun k => (-1 : Int) ^ k * (layer n k : Int) * f k) (n + 1)

theorem S_add (n : Nat) (f g : Nat → Int) : S n (fun k => f k + g k) = S n f + S n g := by
  unfold S; rw [← bsum_add]
  exact bsum_congr _ _ _ (fun k _ => by dsimp only; constructive_ring)

theorem S_mul (n : Nat) (c : Int) (f : Nat → Int) : S n (fun k => c * f k) = c * S n f := by
  unfold S; rw [← bsum_mul]
  exact bsum_congr _ _ _ (fun k _ => by dsimp only; constructive_ring)

theorem S_zero (n : Nat) : S n (fun _ => 0) = 0 := by
  unfold S; rw [bsum_congr _ (fun _ => 0) _ (fun k _ => Int.mul_zero _), bsum_zero]

theorem S_sub (n : Nat) (f g : Nat → Int) : S n (fun k => f k - g k) = S n f - S n g := by
  have h1 := S_add n f (fun k => (-1) * g k)
  rw [S_mul] at h1
  have e : (fun k => f k - g k) = (fun k => f k + (-1) * g k) := by funext k; constructive_ring
  rw [e, h1]; constructive_ring

theorem S_bsum (n : Nat) (g : Nat → Nat → Int) : ∀ m,
    S n (fun k => bsum (fun i => g i k) m) = bsum (fun i => S n (g i)) m := fun m =>
  (Moves.running_sum_eq_aggregate (fun m => S n (fun k => bsum (fun i => g i k) m)) (fun i => S n (g i)) (S_zero n)
    (fun m => S_add n _ _) m).trans (bsum_eq_aggregate _ m).symm

/-- Pascal's rule for the signed sum: adding an axis takes a difference. -/
theorem S_succ (n : Nat) (f : Nat → Int) : S (n + 1) f = S n f - S n (fun k => f (k + 1)) := by
  unfold S
  rw [bsum_shift]
  have e : (fun k => (-1 : Int) ^ (k + 1) * ((layer (n + 1) (k + 1) : Nat) : Int) * f (k + 1)) =
      (fun k => (-1 : Int) ^ (k + 1) * (layer n (k + 1) : Int) * f (k + 1) +
        (-1) * ((-1 : Int) ^ k * (layer n k : Int) * f (k + 1))) := by
    funext k; rw [layer_succ_succ, Int.natCast_add, Int.pow_succ]; constructive_ring
  rw [e, bsum_add, bsum_mul]
  have h2 : bsum (fun k => (-1 : Int) ^ k * (layer n k : Int) * f k) (n + 1) =
      (-1 : Int) ^ 0 * (layer n 0 : Int) * f 0 +
        bsum (fun k => (-1 : Int) ^ (k + 1) * (layer n (k + 1) : Int) * f (k + 1)) (n + 1) := by
    show _ = _ + (bsum (fun k => (-1 : Int) ^ (k + 1) * (layer n (k + 1) : Int) * f (k + 1)) n
      + (-1 : Int) ^ (n + 1) * ((layer n (n + 1) : Nat) : Int) * f (n + 1))
    rw [bsum_shift, layer_eq_zero n (n + 1) (Nat.lt_succ_self n), Int.natCast_zero]; constructive_ring
  rw [h2, layer_zero_right, layer_zero_right]; constructive_ring

theorem layer_succ_self (n : Nat) : layer (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [layer_succ_succ, ih, layer_self]

/-- **Inclusion–exclusion on the cube.** Σₖ (−1)ᵏ C(n,k) (c − k)ᵐ is n!
    when m = n and 0 when m < n. With c = n it counts the orderings of n
    things: corner K of the n-cube is the set of values a map is made to
    miss, and the signed count of maps that miss them leaves exactly the
    maps that miss nothing. -/
theorem S_pow : ∀ n m, m ≤ n → ∀ c : Int,
    S n (fun k => (c - k) ^ m) = if m = n then (fact n : Int) else 0 := by
  intro n
  induction n with
  | zero =>
    intro m hm c
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    subst this
    show 0 + (-1 : Int) ^ 0 * ((layer 0 0 : Nat) : Int) * (c - ((0 : Nat) : Int)) ^ 0 = if 0 = 0 then _ else _
    rw [ite_eq_left rfl, Int.pow_zero, Int.pow_zero]; decide
  | succ n ih =>
    intro m hm c
    rw [S_succ]
    have hd : ∀ k : Nat, (c - (k : Int)) ^ m - (c - ((k + 1 : Nat) : Int)) ^ m =
        bsum (fun i => (layer m i : Int) * ((c - 1) - k) ^ i) m := by
      intro k
      have hb := binomial m ((c - 1) - k)
      unfold cubeSum at hb
      rw [bsum, layer_self] at hb
      have e1 : 1 + ((c - 1) - k) = c - (k : Int) := by constructive_ring
      have e2 : c - ((k + 1 : Nat) : Int) = (c - 1) - k := by
        rw [Int.natCast_add, Int.natCast_one]; constructive_ring
      rw [e1] at hb; rw [e2, hb, Int.natCast_one]; constructive_ring
    have e3 : S n (fun k => (c - k) ^ m) - S n (fun k => (c - ((k + 1 : Nat) : Int)) ^ m) =
        S n (fun k => bsum (fun i => (layer m i : Int) * ((c - 1) - k) ^ i) m) := by
      rw [← S_sub]; exact congrArg (S n) (funext hd)
    rw [e3]
    have e4 := S_bsum n (fun i (k : Nat) => (layer m i : Int) * ((c - 1) - (k : Int)) ^ i) m
    rw [e4]
    have e5 : ∀ i, i < m → S n (fun k => (layer m i : Int) * ((c - 1) - (k : Int)) ^ i) =
        (layer m i : Int) * (if i = n then (fact n : Int) else 0) := by
      intro i hi
      rw [S_mul, ih i (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hi hm)) (c - 1)]
    rw [bsum_congr _ _ m e5]
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have : ∀ i, i < m → (layer m i : Int) * (if i = n then (fact n : Int) else 0) = 0 := by
        intro i hi
        rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ hlt))), Int.mul_zero]
      rw [bsum_congr _ (fun _ => 0) m this, bsum_zero, ite_eq_right (Nat.ne_of_lt hlt)]
    · have hm' : m = n + 1 := Nat.le_antisymm hm hge
      subst hm'
      rw [bsum]
      have : ∀ i, i < n → (layer (n + 1) i : Int) * (if i = n then (fact n : Int) else 0) = 0 := by
        intro i hi; rw [ite_eq_right (Nat.ne_of_lt hi), Int.mul_zero]
      rw [bsum_congr _ (fun _ => 0) n this, bsum_zero, layer_succ_self, ite_eq_left rfl, ite_eq_left rfl]
      show _ = (((n + 1) * fact n : Nat) : Int)
      rw [Int.natCast_mul]; constructive_ring


/-! ### Wilson -/

theorem bsum_meq {p : Nat} (f g : Nat → Int) : ∀ m, (∀ k, k < m → MEq p (f k) (g k)) →
    MEq p (bsum f m) (bsum g m) := fun m h => by
  have c := Moves.yield_aggregate_relation_by_stepwise_relation (⟨fun a b => MEq p a b, MEq.refl _ _, fun h h' => by
      rw [CircleOp.circK_weight_zero, CircleOp.circK_weight_zero]; exact MEq.add h h'⟩ :
    Moves.CompositionCompatibleRelation (CircleOp.circK (0 : Int)) 0 (CircleOp.circK (0 : Int)) 0) f g (List.range m)
      fun k hk => h k (List.mem_range.mp hk)
  rw [bsum_eq_aggregate, bsum_eq_aggregate]; exact c

theorem bsum_one : ∀ m, bsum (fun _ => (1 : Int)) m = m := fun m =>
  (bsum_eq_aggregate _ m).trans (Moves.running_sum_eq_aggregate (fun m : Nat => (m : Int)) (fun _ => 1) rfl
    (fun n => Int.natCast_succ n) m).symm

-- `alt_layer` (the layers of the (p−1)-cube alternate ±1 mod p) and `wilson`, `wilson_iff` now sit on the proof-golf
-- Wilson page (9.2.5.3.2, `Lean_9_2_5_3_2__GolfWilson.lean`) under the same names, following from `alt_layer_by_turn`
-- and `wilson_in_moves` (one proof per fact, Dec 18, 2026).

/-- Fermat for a unit: if p does not divide a, then a^(p−1) ≡ 1. -/
theorem fermat_unit {p : Nat} (hp : IsPrime p) (a : Nat) (ha : ¬ p ∣ a) :
    MEq p ((a : Int) ^ (p - 1)) 1 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp.1)).symm⟩
  have h := Moves.ProofGolf.Fermat.prime_power_congruence hp a
  unfold MEq at h ⊢
  have e : (a : Int) ^ p - a = (a : Int) * ((a : Int) ^ (p - 1) - 1) := by
    rw [hq, Nat.add_sub_cancel, Int.pow_succ]; constructive_ring
  rw [e, Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast] at h
  exact Int.ofNat_dvd_left.mpr (euclid hp ha h)

/-- n! divides into every number from 1 to n. -/
theorem dvd_fact : ∀ n d, 1 ≤ d → d ≤ n → d ∣ fact n
  | 0, d, h1, h2 => absurd (Nat.le_trans h1 h2) (by decide)
  | n + 1, d, h1, h2 => by
    rcases Nat.lt_or_ge d (n + 1) with h | h
    · exact Nat.dvd_trans (dvd_fact n d h1 (Nat.le_of_lt_succ h)) ⟨n + 1, Nat.mul_comm _ _⟩
    · have : d = n + 1 := Nat.le_antisymm h2 h
      subst this; exact ⟨fact n, rfl⟩

example : fact 6 = 720 ∧ 720 % 7 = 6 := by decide
example : carries 3 5 4 0 = 2 ∧ layer 9 4 = 126 ∧ val 3 126 = 2 := by decide +kernel

end CircleOp.Cube
