/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__RoucheZeros: Rouché's theorem counting zeros, in moves (tree 9.2.5.2)
  ===========================================================================================================

  Brennan, Dec 11, 2026: "Let's work on the rouche proof now". Rounds 4 and 5 proved Rouché as equal turn counts;
  the theorem itself is about equal zero counts. The missing link is the argument principle, built here for a
  polynomial given by its roots.

  The picture. Stand at a root r and watch a point walk round a loop: the arrow from r to the point turns once if r is
  inside, not at all if it is outside. A polynomial is the product of those arrows, one per root, and directions add
  when you multiply (`oct_mul`, read in eighths exactly over the fractions by turning both arrows to the first eighth
  with `rot`). So the polynomial's arrow turns once for every root inside (`yield_winding_number_of_product_equal_sum_of_winding_numbers`, new candidate, then
  `argument_principle`). Rouché's leash says two polynomials turn alike (`rouche`, round 4), so they have the same
  number of roots inside (`yield_zero_count_by_pointwise_closeness_within_quarter_turn`). Read the other way: no turns at the edge, no root inside (`no_root_inside`).

  One argument for every polynomial and every loop; the hypotheses are sampling ones (each arrow and each partial
  product steps at most one eighth between samples) and "the loop goes round each root once or not at all" (a simple
  loop, turning the positive way). Known math: the argument principle (Cauchy) and Rouché (1862). Core Lean 4 only
  (no mathlib, no `sorry`).
-/

import FusedAlgebra.Foundations.Lean_9_2_5_2__Rouche
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
namespace Moves.RoucheZeros
open Lean.Grind Moves.Shortcuts Moves.Roots Moves.Animate Moves.Rouche

def NZ (z : Rat × Rat) : Prop := ¬(z.1 = 0 ∧ z.2 = 0)

theorem cmul_rot (a b : Rat × Rat) : cmul (rot a) b = rot (cmul a b) := by
  unfold cmul rot; ext <;> dsimp only <;> constructive_ring

theorem cmul_rotN (b : Rat × Rat) : ∀ m (a : Rat × Rat), cmul (rotN m a) b = rotN m (cmul a b)
  | 0, _ => rfl
  | m + 1, a => by simp only [rotN]; rw [cmul_rot, cmul_rotN b m a]

theorem cmul_comm' (a b : Rat × Rat) : cmul a b = cmul b a := by
  unfold cmul; ext <;> dsimp only <;> constructive_ring

theorem nz_cmul {a b : Rat × Rat} (ha : NZ a) (hb : NZ b) : NZ (cmul a b) := by
  intro h
  have h0 : size2 (cmul a b) = 0 := by unfold size2; rw [h.1, h.2]; constructive_ring
  rw [size2_cmul] at h0
  rcases Classical.em (size2 a = 0) with e | e
  · exact ha (by have := size2_eq_zero e; rw [this]; exact ⟨rfl, rfl⟩)
  · have : size2 b = 0 := by
      rcases Classical.em (size2 b = 0) with e2 | e2
      · exact e2
      · exfalso
        have p1 : 0 < size2 a := by have := size2_nonneg a; grind
        have p2 : 0 < size2 b := by have := size2_nonneg b; grind
        have := yield_product_keeps_sign_above_zero .strict p1 p2; grind
    exact hb (by have := size2_eq_zero this; rw [this]; exact ⟨rfl, rfl⟩)

/-- Two directions in the first eighth multiply to a direction in the first quarter. -/
theorem oct_mul_zero {A B : Rat × Rat} (hA : oct A = 0) (hB : oct B = 0) : oct (cmul A B) = 0 ∨ oct (cmul A B) = 1 := by
  have a0 : 0 < A.1 ∧ 0 ≤ A.2 ∧ A.2 < A.1 := by
    unfold oct at hA; split at hA
    · assumption
    · repeat' (first | (split at hA) | constructive_linarith)
  have b0 : 0 < B.1 ∧ 0 ≤ B.2 ∧ B.2 < B.1 := by
    unfold oct at hB; split at hB
    · assumption
    · repeat' (first | (split at hB) | constructive_linarith)
  have m1 : A.2 * B.2 < A.1 * B.1 := by
    have := yield_product_monotone_in_one_input .weak .first (yield_weak_bound_from_strict_bound b0.2.2) a0.2.1
    have := yield_product_monotone_in_one_input .strict .second a0.2.2 b0.1
    grind
  have m2 : 0 ≤ A.1 * B.2 + A.2 * B.1 := by
    have := yield_product_keeps_sign_above_zero .weak (yield_weak_bound_from_strict_bound a0.1) b0.2.1
    have := yield_product_keeps_sign_above_zero .weak a0.2.1 (yield_weak_bound_from_strict_bound b0.1)
    grind
  unfold oct cmul; dsimp only
  rcases Classical.em (A.1 * B.2 + A.2 * B.1 < A.1 * B.1 - A.2 * B.2) with h | h
  · left; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by constructive_linarith, m2, h⟩)]
  · right; rw [ite_eq_right_of_eq_false _ _ (eq_false (by grind)), ite_eq_left_of_eq_true _ _ (eq_true ⟨by constructive_linarith, by constructive_linarith⟩)]

/-- **Directions add when you multiply**, read in eighths: the product's eighth is the sum of the two eighths,
    or one more. -/
theorem oct_mul {a b : Rat × Rat} (ha : NZ a) (hb : NZ b) :
    (oct (cmul a b) - oct a - oct b) % 8 = 0 ∨ (oct (cmul a b) - oct a - oct b) % 8 = 1 := by
  have ra := oct_range a; have rb := oct_range b; have rc := oct_range (cmul a b)
  have hA := oct_rotN ha (8 - oct a).toNat
  have hB := oct_rotN hb (8 - oct b).toNat
  have hAB := oct_rotN (nz_cmul ha hb) (8 - oct b).toNat
  have hAB2 := oct_rotN (rotN_ne (nz_cmul ha hb) (8 - oct b).toNat) (8 - oct a).toNat
  have e : cmul (rotN (8 - oct a).toNat a) (rotN (8 - oct b).toNat b)
      = rotN (8 - oct a).toNat (rotN (8 - oct b).toNat (cmul a b)) := by
    rw [cmul_rotN, cmul_comm' a, cmul_rotN, cmul_comm' b]
  have k := oct_mul_zero (A := rotN (8 - oct a).toNat a) (B := rotN (8 - oct b).toNat b) (by rw [hA]; omega) (by rw [hB]; omega)
  rw [e, hAB2, hAB] at k
  omega

/-- **yield winding number of product equal sum of winding numbers** (turns add when you multiply; new candidate `yield_winding_number_of_product_equal_sum_of_winding_numbers`): walking round a closed loop, the product of
    two moving arrows turns as many times as the two arrows together. Each arrow's eighths must step at most one
    eighth at a time; the product needs no fineness of its own.
    Plain words: Multiply two moving arrows round a loop, and the product turns as many times as the two arrows together.
    Formal: for nonzero arrows a, b whose eighth-readings are fine (step at most one eighth), turnSum 8 n (reading (a·b)) = turnSum 8 n (reading a) + turnSum 8 n (reading b).
    Was: yield turns add (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Standard terms: argument principle, winding number turns products into sums (complex analysis); phases add in series (control engineering, Bode plots); topological charges add (physics).
    Was: yield turn count of product equal sum of turn counts (naming pass, Dec 14, 2026: "All of them").
-/
theorem yield_winding_number_of_product_equal_sum_of_winding_numbers {n : Nat} {a b : Nat → Rat × Rat} (ha : ∀ i < n, NZ (a i)) (hb : ∀ i < n, NZ (b i))
    (fa : Fine 8 n (reading a)) (fb : Fine 8 n (reading b)) :
    turnSum 8 n (reading (fun i => cmul (a i) (b i))) = turnSum 8 n (reading a) + turnSum 8 n (reading b) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; rfl
  let E : Nat → Int := fun i => (oct (cmul (a i) (b i)) - oct (a i) - oct (b i)) % 8
  have step : ∀ i < n, shortStep 8 (reading (fun i => cmul (a i) (b i)) ((i + 1) % n) - reading (fun i => cmul (a i) (b i)) (i % n))
      = shortStep 8 (reading a ((i + 1) % n) - reading a (i % n)) + shortStep 8 (reading b ((i + 1) % n) - reading b (i % n))
        + (E ((i + 1) % n) - E (i % n)) := by
    intro i hi
    have hj : (i + 1) % n < n := Nat.mod_lt _ hn
    have hk : i % n < n := Nat.mod_lt _ hn
    have ej := oct_mul (ha _ hj) (hb _ hj)
    have ek := oct_mul (ha _ hk) (hb _ hk)
    have sa := fa i hi; have sb := fb i hi
    unfold Small at sa sb
    unfold reading at *; simp only [shortStep_eq] at *
    dsimp only [E]
    omega
  unfold turnSum
  rw [stepSum_congr n step, stepSum_add, stepSum_add, stepSum_telescope (fun i => E (i % n))]
  simp only [Nat.mod_self, Nat.zero_mod]; constructive_linarith

/-! ## The argument principle for a polynomial given by its roots -/

/-- How many times the loop z goes round the point r, in eighths: the turns of the arrow from r to the loop. -/
def winding (n : Nat) (z : Nat → Rat × Rat) (r : Rat × Rat) : Int := turnSum 8 n (reading (fun i => csub (z i) r))

/-- The sampling is fine for every tail of the product (each partial product's eighths step at most one at a time). -/
def TailsFine (n : Nat) (z : Nat → Rat × Rat) : List (Rat × Rat) → Prop
  | [] => True
  | _ :: l => Fine 8 n (reading (fun i => P l (z i))) ∧ TailsFine n z l

theorem nz_P {w : Rat × Rat} : ∀ l : List (Rat × Rat), (∀ r ∈ l, NZ (csub w r)) → NZ (P l w)
  | [], _ => by unfold NZ P; grind
  | r :: l, h => by
    unfold P
    exact nz_cmul (h r List.mem_cons_self) (nz_P l (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- **The argument principle**, for a polynomial given by its roots: round a closed loop that misses every root, the
    polynomial turns as many times as all the roots' windings together. Proved by turns-add, one root at a time. -/
theorem argument_principle {n : Nat} (z : Nat → Rat × Rat) : ∀ l : List (Rat × Rat),
    (∀ r ∈ l, ∀ i < n, NZ (csub (z i) r)) → (∀ r ∈ l, Fine 8 n (reading (fun i => csub (z i) r))) → TailsFine n z l →
    turnSum 8 n (reading (fun i => P l (z i))) = (l.map (winding n z)).sum
  | [], _, _, _ => by
    have e : reading (fun i => P [] (z i)) = fun _ => oct (1, 0) := rfl
    rw [e, yield_winding_number_of_constant_loop_equal_zero (by decide)]; rfl
  | r :: l, hz, hf, ht => by
    have hz' : ∀ q ∈ l, ∀ i < n, NZ (csub (z i) q) := fun q hq => hz q (List.mem_cons_of_mem _ hq)
    have ih := argument_principle z l hz' (fun q hq => hf q (List.mem_cons_of_mem _ hq)) ht.2
    have e : reading (fun i => P (r :: l) (z i)) = reading (fun i => cmul (csub (z i) r) (P l (z i))) := rfl
    rw [e, yield_winding_number_of_product_equal_sum_of_winding_numbers (hz r List.mem_cons_self) (fun i hi => nz_P l (fun q hq => hz' q hq i hi))
      (hf r List.mem_cons_self) ht.1, ih]
    simp only [List.map, List.sum_cons, winding]

/-- On a loop that goes round each root once or not at all (a simple loop, turning the positive way), the
    polynomial's turns are one full turn (8 eighths) for each root inside. -/
theorem turns_count_roots {n : Nat} (z : Nat → Rat × Rat) : ∀ l : List (Rat × Rat),
    (∀ r ∈ l, winding n z r = 0 ∨ winding n z r = 8) →
    (l.map (winding n z)).sum = 8 * (l.countP (fun r => winding n z r = 8))
  | [], _ => rfl
  | r :: l, h => by
    have ih := turns_count_roots z l (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map, List.sum_cons, List.countP_cons, ih]
    rcases h r List.mem_cons_self with e | e <;> simp [e] <;> constructive_linarith

/-- **Rouché, counting zeros** (candidate move `yield zero count by leash`; Brennan, Dec 11: "Yes." to recording
    "compare with a simpler polynomial and borrow its zero count" as a move). Two monic polynomials given by their roots, a simple loop that misses all roots and
    is sampled finely enough, and the leash 2·|f − g|² < |g|² at every sample: f and g have the same number of roots
    inside the loop.
    Plain words: If a simpler polynomial stays close to yours all the way round a loop, the two have the same number of roots inside it.
    Formal: for monic f, g given by their roots, a loop z sampled finely enough that misses every root, and 2·|f − g|² < |g|² at every sample: f and g wind round the same number of times, so they have the same number of roots inside (Rouché).
    Was: yield zero count by leash (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_zero_count_by_pointwise_closeness_within_quarter_turn {n : Nat} {z : Nat → Rat × Rat} {lf lg : List (Rat × Rat)}
    (hFf : FineCurve n (fun i => P lf (z i))) (hFg : FineCurve n (fun i => P lg (z i)))
    (hL : ∀ i < n, 2 * size2 (csub (P lf (z i)) (P lg (z i))) < size2 (P lg (z i)))
    (zf : ∀ r ∈ lf, ∀ i < n, NZ (csub (z i) r)) (zg : ∀ r ∈ lg, ∀ i < n, NZ (csub (z i) r))
    (ff : ∀ r ∈ lf, Fine 8 n (reading (fun i => csub (z i) r))) (fg : ∀ r ∈ lg, Fine 8 n (reading (fun i => csub (z i) r)))
    (tf : TailsFine n z lf) (tg : TailsFine n z lg)
    (sf : ∀ r ∈ lf, winding n z r = 0 ∨ winding n z r = 8) (sg : ∀ r ∈ lg, winding n z r = 0 ∨ winding n z r = 8) :
    lf.countP (fun r => winding n z r = 8) = lg.countP (fun r => winding n z r = 8) := by
  have k := rouche hFf hFg hL
  rw [argument_principle z lf zf ff tf, argument_principle z lg zg fg tg,
    turns_count_roots z lf sf, turns_count_roots z lg sg] at k
  constructive_linarith

/-- **No turns at the edge, no zero inside**: on a simple loop, a polynomial that turns zero times has no root the
    loop goes round. -/
theorem no_root_inside {n : Nat} {z : Nat → Rat × Rat} {l : List (Rat × Rat)}
    (hz : ∀ r ∈ l, ∀ i < n, NZ (csub (z i) r)) (hf : ∀ r ∈ l, Fine 8 n (reading (fun i => csub (z i) r)))
    (ht : TailsFine n z l) (hs : ∀ r ∈ l, winding n z r = 0 ∨ winding n z r = 8)
    (h0 : turnSum 8 n (reading (fun i => P l (z i))) = 0) : ∀ r ∈ l, winding n z r = 0 := by
  rw [argument_principle z l hz hf ht, turns_count_roots z l hs] at h0
  have c : l.countP (fun r => winding n z r = 8) = 0 := by constructive_linarith
  intro r hr
  rcases hs r hr with e | e
  · exact e
  · exfalso; rw [List.countP_eq_zero] at c; exact c r hr (by simp [e])

/-! ## Worked check: a square loop, three roots, two inside -/

/-- g has roots at 1/2 and −1/2 + i/2 (inside the square of side 4 round 0) and at 5 (outside). -/
def lg : List (Rat × Rat) := [(1/2, 0), (-1/2, 1/2), (5, 0)]
/-- f has each root nudged by at most a fifth. -/
def lf : List (Rat × Rat) := [(3/5, 0), (-1/2, 2/5), (5, 1/5)]

example : winding 64 sq64 (1/2, 0) = 8 ∧ winding 64 sq64 (5, 0) = 0 := by decide +kernel

/-! Cached values (docs/CACHED-VALUES.md): each computed once here, by the kernel, and cited by name after
(here and in the moves' usage examples). -/
/-- Cached: the 64-point square passes through none of g's roots. -/
theorem cached_sq64_misses_roots_of_lg : ∀ r ∈ lg, ∀ i < 64, NZ (csub (sq64 i) r) := by unfold NZ; decide +kernel
/-- Cached: the 64-point square passes through none of f's roots. -/
theorem cached_sq64_misses_roots_of_lf : ∀ r ∈ lf, ∀ i < 64, NZ (csub (sq64 i) r) := by unfold NZ; decide +kernel
/-- Cached: seen from each of g's roots, the square is sampled finely enough (eighths step one at a time). -/
theorem cached_sq64_sampled_finely_round_roots_of_lg : ∀ r ∈ lg, Fine 8 64 (reading (fun i => csub (sq64 i) r)) := by
  decide +kernel
/-- Cached: seen from each of f's roots, the square is sampled finely enough. -/
theorem cached_sq64_sampled_finely_round_roots_of_lf : ∀ r ∈ lf, Fine 8 64 (reading (fun i => csub (sq64 i) r)) := by
  decide +kernel
/-- Cached: every partial product of g, read round the square, is sampled finely enough. -/
theorem cached_sq64_sampled_finely_for_partial_products_of_lg : TailsFine 64 sq64 lg :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
/-- Cached: every partial product of f, read round the square, is sampled finely enough. -/
theorem cached_sq64_sampled_finely_for_partial_products_of_lf : TailsFine 64 sq64 lf :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
/-- Cached: the square goes round each of g's roots once or not at all. -/
theorem cached_sq64_winds_round_each_root_of_lg_once_or_not : ∀ r ∈ lg, winding 64 sq64 r = 0 ∨ winding 64 sq64 r = 8 := by
  decide +kernel
/-- Cached: the square goes round each of f's roots once or not at all. -/
theorem cached_sq64_winds_round_each_root_of_lf_once_or_not : ∀ r ∈ lf, winding 64 sq64 r = 0 ∨ winding 64 sq64 r = 8 := by
  decide +kernel
/-- Cached: f read round the square is sampled finely enough. -/
theorem cached_sq64_sampled_finely_for_P_lf : FineCurve 64 (fun i => P lf (sq64 i)) := by decide +kernel
/-- Cached: g read round the square is sampled finely enough. -/
theorem cached_sq64_sampled_finely_for_P_lg : FineCurve 64 (fun i => P lg (sq64 i)) := by decide +kernel
/-- Cached: on the square, f stays on g's leash: 2·|f − g|² < |g|² at every sample. -/
theorem cached_sq64_P_lf_on_leash_of_P_lg :
    ∀ i < 64, 2 * size2 (csub (P lf (sq64 i)) (P lg (sq64 i))) < size2 (P lg (sq64 i)) := by decide +kernel
/-- Cached: the square goes round two of g's three roots. -/
theorem cached_sq64_winds_round_two_roots_of_lg : lg.countP (fun r => winding 64 sq64 r = 8) = 2 := by decide +kernel

example : turnSum 8 64 (reading (fun i => P lg (sq64 i))) = 16 := by
  rw [argument_principle sq64 lg cached_sq64_misses_roots_of_lg cached_sq64_sampled_finely_round_roots_of_lg
    cached_sq64_sampled_finely_for_partial_products_of_lg]
  decide +kernel

/-- Rouché counts f's roots inside the square from g's, without finding them: two. -/
example : lf.countP (fun r => winding 64 sq64 r = 8) = 2 := by
  rw [yield_zero_count_by_pointwise_closeness_within_quarter_turn (n := 64) (z := sq64) (lf := lf) (lg := lg) cached_sq64_sampled_finely_for_P_lf
    cached_sq64_sampled_finely_for_P_lg cached_sq64_P_lf_on_leash_of_P_lg
    cached_sq64_misses_roots_of_lf cached_sq64_misses_roots_of_lg
    cached_sq64_sampled_finely_round_roots_of_lf cached_sq64_sampled_finely_round_roots_of_lg
    cached_sq64_sampled_finely_for_partial_products_of_lf cached_sq64_sampled_finely_for_partial_products_of_lg
    cached_sq64_winds_round_each_root_of_lf_once_or_not cached_sq64_winds_round_each_root_of_lg_once_or_not]
  exact cached_sq64_winds_round_two_roots_of_lg

end Moves.RoucheZeros
