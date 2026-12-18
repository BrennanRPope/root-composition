/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__Roots: Gauss–Lucas in moves, and the fundamental theorem's size leash

  Core Lean 4 only (no mathlib). Page 9.2.5.2 (showcase), round 3.
  Brennan, Dec 10, 2026: "Do those two" (Gauss–Lucas, built with hull and our moves; finish the fundamental theorem
  of algebra by winding, so that the push/morph leash is no longer a hypothesis).

  Points of the plane are pairs of fractions (a, b), multiplied by `cmul` as complex numbers (the **split** shortcut's
  pairs). A monic polynomial is given by its list of roots: P(w) = ∏ (w − r). Its derivative D is built by the
  product rule, and `deriv_check` proves D is the derivative in the only sense a polynomial needs:
  P(w + h) = P(w) + h·D(w) + h²·E.

  1. **Gauss–Lucas** (`gauss_lucas`): every critical point of a polynomial lies in the convex hull of its roots,
     stated with half-planes: if every root r has u·r ≤ M, every critical point w has u·w ≤ M. (A convex hull is the
     meeting of the half-planes that hold it.) The chain:
       split   D·conj(P) = conj(N·w − V), with N a sum of sizes and V the roots weighted by sizes (`log_deriv`);
       zero    D(w) = 0 turns that into N·w = V;
       hull    the weights are sizes, so never below zero, and each root sits in the half-plane, so the weighted
               sum V does: u·V ≤ M·N (`yield_bound_by_hull_step`, used once per root);
       read    N > 0: divide by N. N = 0: w is itself a root (a repeated one), so it is in the half-plane anyway.
     The one case split, N > 0 or N = 0, is a nameable change in shape: w sitting on a root or not.

  2. **The fundamental theorem's size leash** (section 2): far out, the top term wins. For a monic polynomial of
     degree n whose lower coefficients have sizes at most S, on a circle of size² R² with R ≥ 1 and R² > 2S²·…,
     the gap p(z) − zⁿ is less than zⁿ in size (`top_term_wins`), and a gap smaller than the reference keeps every
     reading on the reference's side of any half-plane through 0 that holds it with room (`quarter_keep`). These are
     the two facts the showcase's `fta_huge` took as its leash hypothesis; what is still not done is stated on the
     page.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5_1__Curves
import FusedAlgebra.Foundations.Lean_9_2_5_2__Showcase
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Roots

open Lean.Grind Moves.Shortcuts Moves.Missing Moves.Curves

/-! ## Pairs: add, subtract, scale, dot -/

def cadd (z w : Rat × Rat) : Rat × Rat := (z.1 + w.1, z.2 + w.2)
def csub (z w : Rat × Rat) : Rat × Rat := (z.1 - w.1, z.2 - w.2)
def smul (a : Rat) (z : Rat × Rat) : Rat × Rat := (a * z.1, a * z.2)
/-- The reading of z along the direction u (the half-plane test u·z ≤ M). -/
def dot (u z : Rat × Rat) : Rat := u.1 * z.1 + u.2 * z.2

theorem size2_nonneg (z : Rat × Rat) : 0 ≤ size2 z := by
  unfold size2; have := sq_nonneg z.1; have := sq_nonneg z.2; constructive_linarith

theorem size2_eq_zero {z : Rat × Rat} (h : size2 z = 0) : z = (0, 0) := by
  unfold size2 at h
  have h1 := sq_nonneg z.1; have h2 := sq_nonneg z.2
  have a : z.1 * z.1 = 0 := by constructive_linarith
  have b : z.2 * z.2 = 0 := by constructive_linarith
  have a' : z.1 = 0 := by rcases Rat.mul_eq_zero.mp a with h | h <;> exact h
  have b' : z.2 = 0 := by rcases Rat.mul_eq_zero.mp b with h | h <;> exact h
  cases z; simp only at a' b'; rw [a', b']

/-! ## 1. Gauss–Lucas -/

/-- The monic polynomial with roots l, at w: ∏ (w − r). -/
def P : List (Rat × Rat) → Rat × Rat → Rat × Rat
  | [], _ => (1, 0)
  | r :: l, w => cmul (csub w r) (P l w)

/-- Its derivative, by the product rule: (w − r)·P_l has derivative P_l + (w − r)·D_l. -/
def D : List (Rat × Rat) → Rat × Rat → Rat × Rat
  | [], _ => (0, 0)
  | r :: l, w => cadd (P l w) (cmul (csub w r) (D l w))

/-- The remainder after the first two terms. -/
def E : List (Rat × Rat) → Rat × Rat → Rat × Rat → Rat × Rat
  | [], _, _ => (0, 0)
  | r :: l, w, h => cadd (cadd (cmul (csub w r) (E l w h)) (D l w)) (cmul h (E l w h))

/-- D is the derivative: P(w + h) = P(w) + h·D(w) + h²·E.
    Not an RCL move: the move differentiate was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `Polynomial.derivative`, `Polynomial.taylor`. -/
theorem deriv_check (l : List (Rat × Rat)) (w h : Rat × Rat) :
    P l (cadd w h) = cadd (cadd (P l w) (cmul h (D l w))) (cmul (cmul h h) (E l w h)) := by
  induction l with
  | nil => simp only [P, D, E, cadd, cmul]; apply Prod.ext <;> simp only <;> constructive_ring
  | cons r l ih =>
    simp only [P, D, E]; rw [ih]
    unfold cadd cmul csub; apply Prod.ext <;> simp only <;> constructive_ring

/-- The weights: N sums sizes, V weights the roots by the same sizes. -/
def N : List (Rat × Rat) → Rat × Rat → Rat
  | [], _ => 0
  | r :: l, w => size2 (P l w) + size2 (csub w r) * N l w

def V : List (Rat × Rat) → Rat × Rat → Rat × Rat
  | [], _ => (0, 0)
  | r :: l, w => cadd (smul (size2 (P l w)) r) (smul (size2 (csub w r)) (V l w))

/-- **split** on P'/P: D·conj(P) = conj(N·w − V). In words: the derivative over the polynomial is a sum of
    1/(w − r), and clearing the sizes turns it into the roots weighted by sizes, with no division. -/
theorem log_deriv (l : List (Rat × Rat)) (w : Rat × Rat) :
    cmul (D l w) (conj (P l w)) = conj (csub (smul (N l w) w) (V l w)) := by
  induction l with
  | nil => simp only [D, P, N, V, cmul, conj, csub, smul]; apply Prod.ext <;> simp only <;> constructive_ring
  | cons r l ih =>
    simp only [D, P, N, V]
    unfold cmul conj csub smul cadd size2 at *
    simp only [Prod.mk.injEq] at ih
    obtain ⟨i1, i2⟩ := ih
    apply Prod.ext <;> simp only <;> grind

/-- **hull**, one step: two weights at least zero, a value under M and a weighted part under M·(its weight)
    give a weighted sum under M·(total weight). -/
theorem yield_bound_by_hull_step {a b v X Y M : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : v ≤ M) (hX : X ≤ M * Y) :
    a * v + b * X ≤ M * (a + b * Y) := by
  have h1 := yield_product_monotone_in_one_input .weak .second hv ha
  have h2 := yield_product_monotone_in_one_input .weak .second hX hb
  grind

theorem N_nonneg (w : Rat × Rat) : ∀ l, 0 ≤ N l w
  | [] => Rat.le_refl
  | r :: l => by
    simp only [N]; have := yield_product_keeps_sign_above_zero .weak (size2_nonneg (csub w r)) (N_nonneg w l)
    have := size2_nonneg (P l w); grind

/-- **hull** over all the roots: if every root is in the half-plane u·z ≤ M, so is the weighted sum V. -/
theorem hull_V (u : Rat × Rat) (M : Rat) (w : Rat × Rat) :
    ∀ l, (∀ r ∈ l, dot u r ≤ M) → dot u (V l w) ≤ M * N l w
  | [], _ => by simp only [V, N, dot]; constructive_linarith
  | r :: l, hl => by
    have h := yield_bound_by_hull_step (size2_nonneg (P l w)) (size2_nonneg (csub w r))
      (hl r (List.mem_cons_self ..)) (hull_V u M w l (fun q hq => hl q (List.mem_cons_of_mem r hq)))
    simp only [V, N]; unfold dot cadd smul at *; simp only; constructive_linarith

/-- A polynomial is zero only at one of its roots.
    Not an RCL move: the move yield root of zero was dropped Dec 12, 2026 as a copy (Brennan: "Drop those that you choose"). Mathlib: `List.prod_eq_zero_iff`. -/
theorem root_of_P_eq_zero : ∀ (l : List (Rat × Rat)) (w : Rat × Rat), P l w = (0, 0) → ∃ r ∈ l, w = r
  | [], _, h => by simp only [P, Prod.mk.injEq] at h; grind
  | r :: l, w, h => by
    simp only [P] at h
    have hs : size2 (csub w r) * size2 (P l w) = 0 := by rw [← size2_cmul, h]; unfold size2; grind
    rcases Rat.mul_eq_zero.mp hs with h0 | h0
    · refine ⟨r, List.mem_cons_self .., ?_⟩
      have := size2_eq_zero h0; unfold csub at this; simp only [Prod.mk.injEq] at this
      apply Prod.ext <;> constructive_linarith
    · obtain ⟨q, hq, e⟩ := root_of_P_eq_zero l w (size2_eq_zero h0)
      exact ⟨q, List.mem_cons_of_mem r hq, e⟩

/-- **Gauss–Lucas** in moves (half-plane form): if every root of P has u·r ≤ M, every critical point w
    (D(w) = 0) has u·w ≤ M. Chain: split (`log_deriv`), zero, hull (`hull_V`), read: divide by N, or N = 0 and w is a
    root. -/
theorem gauss_lucas {l : List (Rat × Rat)} {w u : Rat × Rat} {M : Rat} (hl : l ≠ []) (hD : D l w = (0, 0))
    (hM : ∀ r ∈ l, dot u r ≤ M) : dot u w ≤ M := by
  have h := log_deriv l w
  rw [hD] at h; unfold cmul conj csub smul at h; simp only [Prod.mk.injEq] at h
  have hb := hull_V u M w l hM
  have e : dot u (V l w) = N l w * dot u w := by unfold dot; grind
  rw [e] at hb
  rcases Rat.le_iff_lt_or_eq.mp (N_nonneg w l) with hN | hN
  · -- N > 0: divide by N
    by_cases hc : dot u w ≤ M
    · exact hc
    · have := yield_product_monotone_in_one_input .strict .second (show M < dot u w by constructive_linarith) hN; grind
  · -- N = 0: w is itself a root, so it is in the half-plane
    match l, hl with
    | r :: l', _ =>
      simp only [N] at hN
      have a := size2_nonneg (P l' w)
      have b := yield_product_keeps_sign_above_zero .weak (size2_nonneg (csub w r)) (N_nonneg w l')
      obtain ⟨q, hq, e⟩ := root_of_P_eq_zero l' w (size2_eq_zero (by grind))
      rw [e]; exact hM q (List.mem_cons_of_mem r hq)

/-! ## 2. The fundamental theorem's size leash: far out, the top term wins -/

/-- Two order facts about squares. -/
theorem sq_lt {x y : Rat} (hx : 0 ≤ x) (h : x < y) : x * x < y * y := by
  have h1 := yield_product_monotone_in_one_input .weak .second (yield_weak_bound_from_strict_bound h) hx
  have h2 := yield_product_monotone_in_one_input .strict .first h (by constructive_linarith : (0 : Rat) < y)
  grind

theorem le_of_sq_le {x y : Rat} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hc : x ≤ y
  · exact hc
  · have := sq_lt hy (show y < x by constructive_linarith); constructive_linarith

/-- Sizes add at most (the triangle inequality, with squared sizes and no square root): by Cauchy–Schwarz
    (**split**, **sq_le_of_add_sq_eq**), the reading of a along b is at most |a|·|b|.
    Plain words: Going along two pieces in a row never takes you further than the two lengths added together.
    Formal: for 0 ≤ A, 0 ≤ B, |a|² ≤ A² and |b|² ≤ B²: |a + b|² ≤ (A + B)², the triangle inequality in squared form over fractions.
Mathlib: `norm_add_le`, `real_inner_le_norm` (the squared form over fractions).
    Was: yield bound by triangle (renamed in Brennan's move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Standard terms: triangle inequality for norms, squared (analysis; Mathlib `norm_sum_le`); worst-case amplitude bound (physics); worst-case error budget (engineering).
    Was: yield squared size of sum at most square of summed size bounds (naming pass, Dec 14, 2026: "All of them").
-/
theorem yield_squared_norm_of_sum_at_most_square_of_summed_norm_bounds {a b : Rat × Rat} {A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : size2 a ≤ A * A)
    (hb : size2 b ≤ B * B) : size2 (cadd a b) ≤ (A + B) * (A + B) := by
  have cs := Moves.Showcase.cauchy_schwarz a.1 a.2 b.1 b.2
  have hab := mul_le_mul' (size2_nonneg a) (size2_nonneg b) ha hb
  unfold size2 at hab ha hb
  have hd : a.1 * b.1 + a.2 * b.2 ≤ A * B :=
    le_of_sq_le (yield_product_keeps_sign_above_zero .weak hA hB) (by constructive_linarith)
  unfold size2 cadd; simp only; constructive_linarith

/-- Powers of a fraction and of a pair. -/
def rp (R : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => R * rp R n

def cpow (z : Rat × Rat) : Nat → Rat × Rat
  | 0 => (1, 0)
  | n + 1 => cmul z (cpow z n)

theorem size2_cpow (z : Rat × Rat) : ∀ n, size2 (cpow z n) = rp (size2 z) n
  | 0 => by simp only [cpow, rp, size2]; constructive_ring
  | n + 1 => by simp only [cpow, rp]; rw [size2_cmul, size2_cpow z n]

theorem rp_sq (R : Rat) : ∀ n, rp (R * R) n = rp R n * rp R n
  | 0 => by simp only [rp]; constructive_ring
  | n + 1 => by simp only [rp]; rw [rp_sq R n]; constructive_ring

theorem rp_ge_one {R : Rat} (h : 1 ≤ R) : ∀ n, 1 ≤ rp R n
  | 0 => by simp only [rp]; exact Rat.le_refl
  | n + 1 => by
    simp only [rp]; have h1 := rp_ge_one h n
    have := yield_product_monotone_in_one_input .weak .second h1 (by constructive_linarith : (0 : Rat) ≤ R); grind

/-- The lower terms of a monic polynomial, by Horner: c₀ + z(c₁ + z(c₂ + …)). -/
def hz : List (Rat × Rat) → Rat × Rat → Rat × Rat
  | [], _ => (0, 0)
  | c :: cs, z => cadd c (cmul z (hz cs z))

/-- The monic polynomial zⁿ + c_{n−1}zⁿ⁻¹ + … + c₀, with n the number of lower coefficients. -/
def mono (cs : List (Rat × Rat)) (z : Rat × Rat) : Rat × Rat := cadd (cpow z cs.length) (hz cs z)

/-- The size bound Horner gives: S + R(S + R(S + …)), n times. -/
def gb (S R : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => S + R * gb S R n

theorem gb_nonneg {S R : Rat} (hS : 0 ≤ S) (hR : 0 ≤ R) : ∀ n, 0 ≤ gb S R n
  | 0 => Rat.le_refl
  | n + 1 => by simp only [gb]; have := yield_product_keeps_sign_above_zero .weak hR (gb_nonneg hS hR n); grind

theorem gap_bound {S R : Rat} (hS : 0 ≤ S) (hR : 0 ≤ R) (z : Rat × Rat) (hz2 : size2 z = R * R) :
    ∀ cs : List (Rat × Rat), (∀ c ∈ cs, size2 c ≤ S * S) →
      size2 (hz cs z) ≤ gb S R cs.length * gb S R cs.length
  | [], _ => by simp only [hz, size2, List.length_nil, gb]; constructive_linarith
  | c :: cs, hc => by
    have ih := gap_bound hS hR z hz2 cs (fun q hq => hc q (List.mem_cons_of_mem c hq))
    have hB := gb_nonneg hS hR cs.length
    have hm : size2 (cmul z (hz cs z)) ≤ (R * gb S R cs.length) * (R * gb S R cs.length) := by
      rw [size2_cmul, hz2]
      have := yield_product_monotone_in_one_input .weak .second ih (yield_product_keeps_sign_above_zero .weak hR hR); grind
    have := yield_squared_norm_of_sum_at_most_square_of_summed_norm_bounds hS (yield_product_keeps_sign_above_zero .weak hR hB) (hc c (List.mem_cons_self ..)) hm
    simp only [hz, List.length_cons, gb]; exact this

theorem gb_le {S R : Rat} (hS : 0 ≤ S) (hR : 1 ≤ R) :
    ∀ n : Nat, R * gb S R n ≤ (n : Rat) * S * rp R n
  | 0 => by simp only [gb, rp]; grind
  | n + 1 => by
    have ih := gb_le hS hR n
    have h1 := rp_ge_one hR n
    have h2 := yield_product_monotone_in_one_input .weak .second ih (by constructive_linarith : (0 : Rat) ≤ R)
    have h3 := yield_product_monotone_in_one_input .weak .second h1 (yield_product_keeps_sign_above_zero .weak (by constructive_linarith : (0 : Rat) ≤ R) hS)
    simp only [gb, rp]; grind

/-- **The top term wins**: for a monic polynomial of degree n with lower coefficients of size at most S, on a
    circle of radius R ≥ 1 with 2(nS)² < R², twice the gap's size² is below the top term's: 2|p(z) − zⁿ|² < |zⁿ|².
    One estimate for the whole circle, no cases. -/
theorem top_term_wins {S R : Rat} {cs : List (Rat × Rat)} {z : Rat × Rat} (hS : 0 ≤ S) (hR : 1 ≤ R)
    (hc : ∀ c ∈ cs, size2 c ≤ S * S) (hz2 : size2 z = R * R)
    (hbig : 2 * (((cs.length : Rat) * S) * ((cs.length : Rat) * S)) < R * R) :
    2 * size2 (hz cs z) < size2 (cpow z cs.length) := by
  have hR0 : (0 : Rat) ≤ R := by constructive_linarith
  have hg := gap_bound hS hR0 z hz2 cs hc
  have hl := gb_le hS hR cs.length
  have hB := gb_nonneg hS hR0 cs.length
  have hRn := rp_ge_one hR cs.length
  rw [size2_cpow, hz2, rp_sq]
  -- R²·|gap|² ≤ (R·B)² ≤ (nS)²·Rⁿ², and 2(nS)²·Rⁿ² < R²·Rⁿ²
  have e1 := yield_product_monotone_in_one_input .weak .second hg (yield_product_keeps_sign_above_zero .weak hR0 hR0)
  have e2 := mul_le_mul' (yield_product_keeps_sign_above_zero .weak hR0 hB) (yield_product_keeps_sign_above_zero .weak hR0 hB) hl hl
  have hRn2 : (0 : Rat) < rp R cs.length * rp R cs.length := yield_product_keeps_sign_above_zero .strict (by constructive_linarith) (by constructive_linarith)
  have e3 := yield_product_monotone_in_one_input .strict .first hbig hRn2
  have hR2 : (0 : Rat) < R * R := yield_product_keeps_sign_above_zero .strict (by constructive_linarith) (by constructive_linarith)
  by_cases hc' : 2 * size2 (hz cs z) < rp R cs.length * rp R cs.length
  · exact hc'
  · have e4 := yield_product_monotone_in_one_input .weak .second (show rp R cs.length * rp R cs.length ≤ 2 * size2 (hz cs z) by constructive_linarith)
      (yield_weak_bound_from_strict_bound hR2)
    grind

/-- The 45° leash, worked out: a gap whose size² is under half the reference's keeps the value within 45° of the
    reference: the reading of Q along P is positive and cos²(angle) > 1/2. By Cauchy–Schwarz on the gap.
    A plain lemma (was the move yield within 45); the move is its eighth-turn setting,
    `yield_closeness_within_turn_fraction_by_squared_gap_bound` (page 9.2.5.2, Rouché), which hands this back in the
    `CloseWithinEighthTurn` form. Formal: for |P|² > 0 and 2·|Q − P|² < |P|²: 0 < P·Q and |P|²·|Q|² < 2·(P·Q)². -/
theorem within_eighth_turn_of_squared_gap {P Q : Rat × Rat} (hP : 0 < size2 P) (h : 2 * size2 (csub Q P) < size2 P) :
    0 < dot P Q ∧ size2 P * size2 Q < 2 * (dot P Q * dot P Q) := by
  have cs : dot P (csub Q P) * dot P (csub Q P) ≤ size2 P * size2 (csub Q P) := by
    have := Moves.Showcase.cauchy_schwarz P.1 P.2 (Q.1 - P.1) (Q.2 - P.2)
    unfold dot csub size2; simp only; constructive_linarith
  have ea : dot P Q = size2 P + dot P (csub Q P) := by unfold dot csub size2; simp only; constructive_ring
  have eq : size2 Q = size2 P + 2 * dot P (csub Q P) + size2 (csub Q P) := by
    unfold dot csub size2; simp only; constructive_ring
  rw [ea, eq]
  generalize size2 P = a at *
  generalize dot P (csub Q P) = b at *
  generalize size2 (csub Q P) = c at *
  have h2 := yield_product_monotone_in_one_input .strict .second h hP
  have aa := yield_product_keeps_sign_above_zero .strict hP hP
  have sq := sq_nonneg (a + 2 * b)
  have hb : 0 < a + b := by
    by_cases hc : 0 < a + b
    · exact hc
    · have hneg : a ≤ -b := by constructive_linarith
      have := mul_le_mul' (yield_weak_bound_from_strict_bound hP) (yield_weak_bound_from_strict_bound hP) hneg hneg
      grind
  exact ⟨hb, by grind⟩

/-- **The fundamental theorem's leash, discharged from the polynomial**: on a circle where the top term wins, the
    monic polynomial's value stays within 45° of zⁿ, and so is never 0 there. This is the size form of the leash that
    `fta_huge` took as a hypothesis. -/
theorem fta_leash {S R : Rat} {cs : List (Rat × Rat)} {z : Rat × Rat} (hS : 0 ≤ S) (hR : 1 ≤ R)
    (hc : ∀ c ∈ cs, size2 c ≤ S * S) (hz2 : size2 z = R * R)
    (hbig : 2 * (((cs.length : Rat) * S) * ((cs.length : Rat) * S)) < R * R) :
    0 < dot (cpow z cs.length) (mono cs z) ∧
      size2 (cpow z cs.length) * size2 (mono cs z) < 2 * (dot (cpow z cs.length) (mono cs z) * dot (cpow z cs.length) (mono cs z)) := by
  have ht := top_term_wins hS hR hc hz2 hbig
  have e : csub (mono cs z) (cpow z cs.length) = hz cs z := by
    unfold mono cadd csub; apply Prod.ext <;> simp only <;> constructive_ring
  have hP : 0 < size2 (cpow z cs.length) := by have := size2_nonneg (hz cs z); constructive_linarith
  exact within_eighth_turn_of_squared_gap hP (by rw [e]; exact ht)

end Moves.Roots
