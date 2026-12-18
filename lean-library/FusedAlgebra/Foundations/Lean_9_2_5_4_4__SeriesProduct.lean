/-
  FusedAlgebra.Foundations.Lean_9_2_5_4_4__SeriesProduct: the series product, exp (a + b) = exp a · exp b (tree 9.2.5.4.4)

  Brennan, Dec 12, 2026: "Yes, after caching" (to exp (a + b) = exp a · exp b and exp x · exp (−x) = 1).

  Multiply the first M terms of exp a by the first M terms of exp b: that fills an M × M square of products
  aⁱ/i! · bʲ/j!. The diagonal i + j = s adds up to (a + b)ˢ/s! (the binomial theorem over s!), so the triangle
  i + j < M is exactly the first M terms of exp (a + b). What is left is the corner i + j ≥ M. Its terms are at most
  those of |a| and |b|, so the corner is at most the terms of exp (|a| + |b|) from M to 2M, which is at most twice the
  M-th term, and that halves away.

  * `diag_exp`: the diagonals of exp a ⊗ exp b are the terms of exp (a + b).
  * `expSum_mul_expSum`: partial sums multiply to exp (a + b)'s partial sum plus the corner.
  * `product_gap_le`: the gap is at most 2 · (|a| + |b|)ᴹ/M! once M is past the start.
  * `expSum_holds_in_exp`: far enough along, a partial sum sits inside every cut of exp x (either sign of x).
  * **yield equal by close points at every step** (candidate move, query level): two numbers are equal when at every
    step each has a point in its cut and the points come as close as you like. The shared-point move of 9.2.5.4.3
    is the case ε = 0.
  * `exp_add_equal_mul`, `exp_mul_exp_neg_equal_one`.

  Known math: the Cauchy product of series and Mertens' theorem (1875); exp (a + b) = exp a · exp b is classical.
  Mathlib: `Real.exp_add`, `Complex.exp_add` (via `tsum_mul_tsum_eq_tsum_sum_antidiagonal`). Ours: the same on
  brackets of fractions in core Lean, with an explicit bound on the corner. Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_3__Equality
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__BracketComputableReals
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Limits.SeriesProduct

open Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketComputableReals CircleOp.E

/-! ## Finite sums: swap, match, single point -/

theorem rsum_congr {f g : Nat → Rat} : ∀ m, (∀ k, k < m → f k = g k) → rsum f m = rsum g m
  | 0, _ => rfl
  | m + 1, h => by simp only [rsum]; rw [rsum_congr m (fun k hk => h k (by constructive_linarith)), h m (by constructive_linarith)]

theorem rsum_zero (m : Nat) : rsum (fun _ => (0 : Rat)) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rsum, ih]; decide +kernel

/-- Sums of sums can be taken in either order. -/
theorem rsum_swap (F : Nat → Nat → Rat) (N : Nat) :
    ∀ M, rsum (fun i => rsum (fun j => F i j) N) M = rsum (fun j => rsum (fun i => F i j) M) N
  | 0 => by simp only [rsum]; rw [rsum_zero]
  | M + 1 => by
    simp only [rsum]; rw [rsum_swap F N M, ← rsum_add]

theorem rsum_mul_right (c : Rat) (f : Nat → Rat) (m : Nat) : rsum (fun k => f k * c) m = rsum f m * c := by
  have := rsum_mul c f m
  rw [show (fun k => f k * c) = (fun k => c * f k) by funext k; grind, this]; grind

theorem rsum_sub (f g : Nat → Rat) : ∀ m, rsum (fun k => f k - g k) m = rsum f m - rsum g m
  | 0 => by simp only [rsum]; decide +kernel
  | m + 1 => by simp only [rsum]; rw [rsum_sub f g m]; grind

/-- A sum with one live term: Σ_{s<M} [k = s]·c is c when k < M, else 0. -/
theorem rsum_single (k : Nat) (c : Rat) : ∀ M, rsum (fun s => if k = s then c else 0) M = if k < M then c else 0
  | 0 => by simp only [rsum]; simp
  | M + 1 => by
    simp only [rsum]; rw [rsum_single k c M]
    by_cases h : k = M
    · subst h; simp <;> grind
    · by_cases h' : k < M
      · simp [h, h', show k < M + 1 by constructive_linarith] <;> grind
      · simp [h, h', show ¬ k < M + 1 by omega] <;> grind

/-- Terms past L are zero, so summing further changes nothing. -/
theorem rsum_stable (f : Nat → Rat) (L : Nat) (hz : ∀ k, L ≤ k → f k = 0) : ∀ M, L ≤ M → rsum f M = rsum f L
  | 0, h => by have : L = 0 := by constructive_linarith
               subst this; rfl
  | M + 1, h => by
    rcases Nat.lt_or_ge M L with h' | h'
    · have : L = M + 1 := by constructive_linarith
      subst this; rfl
    · simp only [rsum]; rw [rsum_stable f L hz M h', hz M h']; grind

-- `rsum_ge_sum_le`: same statement as `CircleOp.E.rsum_le`, kept there (one proof per fact, Dec 17, 2026).

/-! ## Diagonals of a product of two series -/

/-- The s-th diagonal of u ⊗ v, over ranges Ri × Rj: Σ u i · v j over i + j = s. -/
def diagIn (u v : Nat → Rat) (s Ri Rj : Nat) : Rat :=
  rsum (fun i => rsum (fun j => if i + j = s then u i * v j else 0) Rj) Ri

/-- The s-th diagonal over the smallest square that holds it. -/
def diag (u v : Nat → Rat) (s : Nat) : Rat := diagIn u v s (s + 1) (s + 1)

/-- Any range that holds the diagonal gives the same sum. -/
theorem diagIn_eq_diag (u v : Nat → Rat) (s : Nat) {Ri Rj : Nat} (hi : s + 1 ≤ Ri) (hj : s + 1 ≤ Rj) :
    diagIn u v s Ri Rj = diag u v s := by
  have inner : ∀ i R, s + 1 ≤ R → rsum (fun j => if i + j = s then u i * v j else 0) R =
      rsum (fun j => if i + j = s then u i * v j else 0) (s + 1) := fun i R hR =>
    rsum_stable _ (s + 1) (fun k hk => by simp [show i + k ≠ s by constructive_linarith]) R hR
  unfold diag diagIn
  rw [rsum_congr Ri (fun i _ => inner i Rj hj)]
  apply rsum_stable _ (s + 1) _ Ri hi
  intro i hi'
  rw [rsum_congr (s + 1) (g := fun _ => 0) (fun j _ => by simp [show i + j ≠ s by constructive_linarith]), rsum_zero]

/-- (k + 1) · xᵏ⁺¹/(k + 1)! = x · xᵏ/k!. -/
theorem succ_mul_expTerm (x : Rat) (k : Nat) : ((k : Rat) + 1) * expTerm x (k + 1) = x * expTerm x k := by
  have hk : ((k : Rat) + 1) ≠ 0 := by have := Rat.natCast_nonneg (a := k); grind
  have h := yield_equal_one_from_product_with_inverse .second _ hk
  show ((k : Rat) + 1) * (expTerm x k * (x * ((k : Rat) + 1)⁻¹)) = x * expTerm x k
  calc ((k : Rat) + 1) * (expTerm x k * (x * ((k : Rat) + 1)⁻¹))
      = (((k : Rat) + 1) * ((k : Rat) + 1)⁻¹) * (x * expTerm x k) := by grind
    _ = x * expTerm x k := by rw [h]; grind

/-- One diagonal step: (s + 1) · diag (s + 1) = (a + b) · diag s. -/
theorem diag_step (a b : Rat) (s : Nat) :
    ((s : Rat) + 1) * diag (expTerm a) (expTerm b) (s + 1) = (a + b) * diag (expTerm a) (expTerm b) s := by
  -- split s + 1 = i + j on the diagonal
  have split : ((s : Rat) + 1) * diag (expTerm a) (expTerm b) (s + 1) =
      rsum (fun i => rsum (fun j => if i + j = s + 1 then ((i : Rat) * expTerm a i) * expTerm b j else 0) (s + 2)) (s + 2)
      + rsum (fun i => rsum (fun j => if i + j = s + 1 then expTerm a i * ((j : Rat) * expTerm b j) else 0) (s + 2)) (s + 2) := by
    unfold diag diagIn
    rw [← rsum_add, ← rsum_mul]
    apply rsum_congr; intro i _
    rw [← rsum_add, ← rsum_mul]
    apply rsum_congr; intro j _
    by_cases h : i + j = s + 1
    · have hc : ((s : Rat) + 1) = (i : Rat) + (j : Rat) := by
        have : ((i + j : Nat) : Rat) = ((s + 1 : Nat) : Rat) := by rw [h]
        push_cast at this; grind
      simp only [h, ↓reduceIte]; rw [hc]; grind
    · simp only [h, ↓reduceIte]; grind
  -- the i-part: shift i, use (i + 1)·T(i + 1) = a·T(i)
  have partA : rsum (fun i => rsum (fun j => if i + j = s + 1 then ((i : Rat) * expTerm a i) * expTerm b j else 0) (s + 2)) (s + 2)
      = a * diag (expTerm a) (expTerm b) s := by
    rw [rsum_shift]
    have z : rsum (fun j => if 0 + j = s + 1 then (((0 : Nat) : Rat) * expTerm a 0) * expTerm b j else 0) (s + 2) = 0 := by
      rw [rsum_congr (s + 2) (g := fun _ => 0) (fun j _ => by split <;> simp)]; exact rsum_zero _
    rw [z, ← diagIn_eq_diag (expTerm a) (expTerm b) s (Ri := s + 1) (Rj := s + 2) (by constructive_linarith) (by constructive_linarith)]
    unfold diagIn; rw [← rsum_mul]
    apply Eq.trans (Rat.zero_add _)
    apply rsum_congr; intro i _; rw [← rsum_mul]; apply rsum_congr; intro j _
    by_cases h : i + j = s
    · simp only [show i + 1 + j = s + 1 by constructive_linarith, h, ↓reduceIte]
      have := succ_mul_expTerm a i; push_cast; grind
    · simp only [show i + 1 + j ≠ s + 1 by omega, h, ↓reduceIte]; grind
  -- the j-part: shift j inside
  have partB : rsum (fun i => rsum (fun j => if i + j = s + 1 then expTerm a i * ((j : Rat) * expTerm b j) else 0) (s + 2)) (s + 2)
      = b * diag (expTerm a) (expTerm b) s := by
    rw [← diagIn_eq_diag (expTerm a) (expTerm b) s (Ri := s + 2) (Rj := s + 1) (by constructive_linarith) (by constructive_linarith)]
    unfold diagIn; rw [← rsum_mul]
    apply rsum_congr; intro i _
    rw [rsum_shift, ← rsum_mul]
    have z : (if i + 0 = s + 1 then expTerm a i * (((0 : Nat) : Rat) * expTerm b 0) else 0) = 0 := by split <;> simp
    rw [z]; apply Eq.trans (Rat.zero_add _)
    apply rsum_congr; intro j _
    by_cases h : i + j = s
    · simp only [show i + (j + 1) = s + 1 by constructive_linarith, h, ↓reduceIte]
      have := succ_mul_expTerm b j; push_cast; grind
    · simp only [show i + (j + 1) ≠ s + 1 by omega, h, ↓reduceIte]; grind
  rw [split, partA, partB]; grind

/-- **The diagonals of exp a ⊗ exp b are the terms of exp (a + b)**: Σ_{i+j=s} aⁱ/i! · bʲ/j! = (a + b)ˢ/s!
    (the binomial theorem, divided by s!). -/
theorem diag_exp (a b : Rat) : ∀ s, diag (expTerm a) (expTerm b) s = expTerm (a + b) s
  | 0 => by unfold diag diagIn; simp [rsum, expTerm] <;> grind
  | s + 1 => by
    have hk : ((s : Rat) + 1) ≠ 0 := by have := Rat.natCast_nonneg (a := s); grind
    have st := diag_step a b s
    rw [diag_exp a b s] at st
    have h := yield_equal_one_from_product_with_inverse .second _ hk
    show diag (expTerm a) (expTerm b) (s + 1) = expTerm (a + b) s * ((a + b) * ((s : Rat) + 1)⁻¹)
    calc diag (expTerm a) (expTerm b) (s + 1)
        = (((s : Rat) + 1)⁻¹ * ((s : Rat) + 1)) * diag (expTerm a) (expTerm b) (s + 1) := by
          rw [show ((s : Rat) + 1)⁻¹ * ((s : Rat) + 1) = 1 by grind]; grind
      _ = ((s : Rat) + 1)⁻¹ * ((a + b) * expTerm (a + b) s) := by rw [Rat.mul_assoc, st]
      _ = expTerm (a + b) s * ((a + b) * ((s : Rat) + 1)⁻¹) := by grind

/-! ## The square, the triangle and the corner -/

/-- Sum over the triangle i + j < M of the square M × M. -/
def tri (u v : Nat → Rat) (M : Nat) : Rat :=
  rsum (fun i => rsum (fun j => if i + j < M then u i * v j else 0) M) M

/-- Sum over the corner i + j ≥ M of the square M × M. -/
def corner (u v : Nat → Rat) (M : Nat) : Rat :=
  rsum (fun i => rsum (fun j => if i + j < M then 0 else u i * v j) M) M

/-- The first M diagonals add up to the triangle. -/
theorem rsum_diag_eq_tri (u v : Nat → Rat) (M : Nat) : rsum (diag u v) M = tri u v M := by
  have h1 : rsum (diag u v) M = rsum (fun s => diagIn u v s M M) M :=
    rsum_congr M (fun s hs => (diagIn_eq_diag u v s (by constructive_linarith) (by constructive_linarith)).symm)
  rw [h1]; unfold diagIn tri
  rw [rsum_swap]
  apply rsum_congr; intro i _
  rw [rsum_swap]
  apply rsum_congr; intro j _
  exact rsum_single (i + j) (u i * v j) M

/-- The product of two partial sums is the whole square. -/
theorem rsum_mul_rsum (u v : Nat → Rat) (M : Nat) :
    rsum u M * rsum v M = rsum (fun i => rsum (fun j => u i * v j) M) M := by
  rw [← rsum_mul_right]
  apply rsum_congr; intro i _
  rw [rsum_mul]

/-- Square = triangle + corner. -/
theorem square_eq_tri_add_corner (u v : Nat → Rat) (M : Nat) :
    rsum u M * rsum v M = tri u v M + corner u v M := by
  rw [rsum_mul_rsum]; unfold tri corner
  rw [← rsum_add]; apply rsum_congr; intro i _
  rw [← rsum_add]; apply rsum_congr; intro j _
  split <;> grind

theorem expSum_eq_rsum (x : Rat) : ∀ M, expSum x M = rsum (expTerm x) M
  | 0 => rfl
  | M + 1 => by rw [expSum, rsum, expSum_eq_rsum x M]

/-- **The series product, partial form**: the first M terms of exp a times the first M of exp b are the first M of
    exp (a + b), plus the corner terms (i + j ≥ M). -/
theorem expSum_mul_expSum (a b : Rat) (M : Nat) :
    expSum a M * expSum b M = expSum (a + b) M + corner (expTerm a) (expTerm b) M := by
  rw [expSum_eq_rsum, expSum_eq_rsum, expSum_eq_rsum, square_eq_tri_add_corner, ← rsum_diag_eq_tri]
  rw [rsum_congr M (fun s _ => diag_exp a b s)]

/-! ## The corner is small -/

/-- Size of a fraction. -/
def size (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem size_nonneg (x : Rat) : 0 ≤ size x := by unfold size; split <;> grind

/-- Each term of exp a is ± the term of exp |a|. -/
theorem expTerm_sign (a : Rat) : ∀ k, expTerm a k = expTerm (size a) k ∨ expTerm a k = -expTerm (size a) k
  | 0 => Or.inl rfl
  | k + 1 => by
    show expTerm a k * (a * ((k : Rat) + 1)⁻¹) = expTerm (size a) k * (size a * ((k : Rat) + 1)⁻¹) ∨
      expTerm a k * (a * ((k : Rat) + 1)⁻¹) = -(expTerm (size a) k * (size a * ((k : Rat) + 1)⁻¹))
    have ih := expTerm_sign a k
    unfold size at *
    split at * <;> rcases ih with h | h <;> rw [h] <;> grind

/-- Two-sided bound by sizes: if u = ±U and v = ±V with U, V ≥ 0, then −U·V ≤ u·v ≤ U·V. -/
theorem pm_mul_bound {u U v V : Rat} (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : u = U ∨ u = -U) (hv : v = V ∨ v = -V) :
    -(U * V) ≤ u * v ∧ u * v ≤ U * V := by
  have := yield_product_keeps_sign_above_zero .weak hU hV
  rcases hu with h | h <;> rcases hv with g | g <;> subst h <;> subst g <;> constructor <;> grind

/-- The corner of exp a ⊗ exp b lies within the corner of exp |a| ⊗ exp |b|, either side of 0. -/
theorem corner_bound (a b : Rat) (M : Nat) :
    -corner (expTerm (size a)) (expTerm (size b)) M ≤ corner (expTerm a) (expTerm b) M ∧
      corner (expTerm a) (expTerm b) M ≤ corner (expTerm (size a)) (expTerm (size b)) M := by
  have pt : ∀ i j, -(if i + j < M then 0 else expTerm (size a) i * expTerm (size b) j) ≤
        (if i + j < M then 0 else expTerm a i * expTerm b j) ∧
      (if i + j < M then 0 else expTerm a i * expTerm b j) ≤
        (if i + j < M then 0 else expTerm (size a) i * expTerm (size b) j) := by
    intro i j
    split
    · constructor <;> grind
    · exact pm_mul_bound (expTerm_nonneg (size_nonneg a) i) (expTerm_nonneg (size_nonneg b) j)
        (expTerm_sign a i) (expTerm_sign b j)
  unfold corner
  constructor
  · rw [← Rat.neg_neg (rsum _ M)]
    have hn : ∀ (f : Nat → Rat) m, -rsum f m = rsum (fun k => -f k) m := by
      intro f m; have := rsum_mul (-1) f m; rw [show (fun k => -1 * f k) = (fun k => -f k) by funext k; grind] at this
      rw [this]; grind
    rw [Rat.neg_neg, hn]
    apply rsum_le; intro i _
    rw [hn]; apply rsum_le; intro j _
    exact (pt i j).1
  · apply rsum_le; intro i _; apply rsum_le; intro j _; exact (pt i j).2

/-- With nonnegative terms, the corner of the M-square is at most the terms of the series from M to 2M. -/
theorem corner_le_tail {A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B) (M : Nat) :
    corner (expTerm A) (expTerm B) M ≤ expSum (A + B) (2 * M) - expSum (A + B) M := by
  have e1 := expSum_mul_expSum A B M
  have hsq : expSum A M * expSum B M ≤ expSum (A + B) (2 * M) := by
    rw [expSum_eq_rsum, expSum_eq_rsum, rsum_mul_rsum, expSum_eq_rsum, ← rsum_congr (2 * M) (fun s _ => diag_exp A B s),
      rsum_diag_eq_tri]
    unfold tri
    have nn : ∀ i j, 0 ≤ (if i + j < 2 * M then expTerm A i * expTerm B j else 0) := by
      intro i j; split
      · exact yield_product_keeps_sign_above_zero .weak (expTerm_nonneg hA i) (expTerm_nonneg hB j)
      · exact Rat.le_refl
    calc rsum (fun i => rsum (fun j => expTerm A i * expTerm B j) M) M
        = rsum (fun i => rsum (fun j => if i + j < 2 * M then expTerm A i * expTerm B j else 0) M) M := by
          apply rsum_congr; intro i hi; apply rsum_congr; intro j hj; simp [show i + j < 2 * M by constructive_linarith]
      _ ≤ rsum (fun i => rsum (fun j => if i + j < 2 * M then expTerm A i * expTerm B j else 0) (2 * M)) M := by
          apply rsum_le; intro i _; exact rsum_mono _ (nn i) (by constructive_linarith)
      _ ≤ rsum (fun i => rsum (fun j => if i + j < 2 * M then expTerm A i * expTerm B j else 0) (2 * M)) (2 * M) :=
          rsum_mono _ (fun i => rsum_nonneg _ _ (fun j _ => nn i j)) (by constructive_linarith)
  grind

/-- For nonnegative c, the series from M on adds at most twice its first term, once M is past the start. -/
theorem expSum_tail_le {c : Rat} (hc : 0 ≤ c) {M : Nat} (hM : expStart c ≤ M) (N : Nat) :
    expSum c (M + N) ≤ expSum c M + 2 * expTerm c M := by
  have key := (expOfNonneg c hc).lo_le_hi_any (M + N - expStart c) (M - expStart c)
  simp only [expOfNonneg] at key
  rw [show M + N - expStart c + expStart c = M + N by constructive_linarith,
    show M - expStart c + expStart c = M by constructive_linarith] at key
  exact key

/-- **The corner shrinks**: the gap between the product of partial sums and exp (a + b)'s partial sum is at most
    twice a term of the series of |a| + |b|, either side. -/
theorem product_gap_le (a b : Rat) {M : Nat} (hM : expStart (size a + size b) ≤ M) :
    -(2 * expTerm (size a + size b) M) ≤ expSum a M * expSum b M - expSum (a + b) M ∧
      expSum a M * expSum b M - expSum (a + b) M ≤ 2 * expTerm (size a + size b) M := by
  have hc := corner_le_tail (size_nonneg a) (size_nonneg b) M
  have ht := expSum_tail_le (Rat.add_nonneg (size_nonneg a) (size_nonneg b)) hM M
  rw [show M + M = 2 * M by constructive_linarith] at ht
  have hb := corner_bound a b M
  have he := expSum_mul_expSum a b M
  constructor <;> grind

/-! ## Partial sums sit inside exp -/

theorem expTerm_neg (y : Rat) : ∀ k, expTerm (-y) k = (-1) ^ k * expTerm y k
  | 0 => by simp [expTerm]
  | k + 1 => by
    simp only [expTerm]; rw [expTerm_neg y k, view_as_power_with_one_factor_split_off]; grind

open Moves.ProofGolf.Alternating in
theorem altSum_eq_rsum (a : Nat → Rat) : ∀ N, altSum a N = rsum (fun i => (-1) ^ i * a i) N
  | 0 => rfl
  | N + 1 => by
    rw [altSum_cut N 1, altSum_eq_rsum a N]
    simp [altSum, rsum] <;> grind

open Moves.ProofGolf.Alternating in
theorem expSum_neg_eq_altSum (y : Rat) (N : Nat) : expSum (-y) N = altSum (expTerm y) N := by
  rw [expSum_eq_rsum, altSum_eq_rsum]
  exact rsum_congr N (fun k _ => expTerm_neg y k)

/-- Far enough along, the partial sums of x's series lie inside every cut of exp x. -/
theorem expSum_holds_in_exp (x : Rat) (m : Nat) : ∃ N0, ∀ N, N0 ≤ N → (exp x).Holds m (expSum x N) := by
  by_cases hx : 0 ≤ x
  · refine ⟨m + expStart x, fun N hN => ?_⟩
    simp only [exp, hx, ↓reduceDIte]
    have h1 := (expOfNonneg x hx).lo_mono (show m ≤ N - expStart x by constructive_linarith)
    have h2 := (expOfNonneg x hx).lo_le_hi_any (N - expStart x) m
    simp only [expOfNonneg] at h1 h2
    rw [show N - expStart x + expStart x = N by constructive_linarith] at h1 h2
    exact ⟨h1, h2⟩
  · have hy : 0 ≤ -x := by grind
    refine ⟨2 * expStart (-x) + 2 * m, fun N hN => ?_⟩
    simp only [exp, hx, ↓reduceDIte]
    have hxN : expSum x N = Moves.ProofGolf.Alternating.altSum (expTerm (-x)) N := by
      rw [← expSum_neg_eq_altSum, Rat.neg_neg]
    rw [hxN]
    let B := expOfNonpos (-x) hy
    have lo_eq : ∀ n, B.lo n = Moves.ProofGolf.Alternating.altSum (expTerm (-x)) (2 * expStart (-x) + 2 * n) :=
      fun n => ofAlternatingFrom_lo _ _ _ _ n
    have hi_eq : ∀ n, B.hi n = Moves.ProofGolf.Alternating.altSum (expTerm (-x)) (2 * expStart (-x) + (2 * n + 1)) :=
      fun n => ofAlternatingFrom_hi _ _ _ _ n
    show B.lo m ≤ _ ∧ _ ≤ B.hi m
    obtain ⟨n, hn⟩ : ∃ n, N = 2 * expStart (-x) + 2 * n ∨ N = 2 * expStart (-x) + (2 * n + 1) :=
      ⟨(N - 2 * expStart (-x)) / 2, by omega⟩
    have hmn : m ≤ n := by omega
    rcases hn with h | h
    · rw [h, ← lo_eq]
      exact ⟨B.lo_mono hmn, B.lo_le_hi_any n m⟩
    · rw [h, ← hi_eq]
      exact ⟨B.lo_le_hi_any m n, B.hi_anti hmn⟩

/-! The move *yield equal by close points at every step* lives in the Equality file (Bracket namespace), with
  *yield equal by shared point at every step* as its gap-zero setting (Dec 13, 2026 move review). -/

/-! ## The series product -/

/-- **exp (a + b) = exp a · exp b** (the series product): at every step, exp (a + b)'s partial sum and the product of
    exp a's and exp b's partial sums lie in the cuts, and they differ only by the corner, which shrinks. -/
theorem exp_add_equal_mul (a b : Rat) : (exp (a + b) : BracketComputableReal) = exp a * exp b := by
  apply BracketComputableReal.sound
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hc : 0 ≤ size a + size b := Rat.add_nonneg (size_nonneg a) (size_nonneg b)
  let S := expStart (size a + size b)
  obtain ⟨j, hj⟩ := halving_to_zero (fun j => expTerm (size a + size b) (j + S))
    (fun j => by
      have := expTerm_half hc (show S ≤ j + S by constructive_linarith)
      rw [show j + 1 + S = (j + S) + 1 by constructive_linarith]; exact this)
    (ε / 2) (by grind)
  obtain ⟨N1, h1⟩ := expSum_holds_in_exp (a + b) n
  obtain ⟨N2, h2⟩ := expSum_holds_in_exp a n
  obtain ⟨N3, h3⟩ := expSum_holds_in_exp b n
  -- one step M past every threshold, then the terms keep shrinking from j + S on
  let M := N1 + N2 + N3 + (j + S)
  have hdec : expTerm (size a + size b) M ≤ expTerm (size a + size b) (j + S) := by
    have : ∀ d, expTerm (size a + size b) (j + S + d) ≤ expTerm (size a + size b) (j + S) := by
      intro d; induction d with
      | zero => exact Rat.le_refl
      | succ d ih =>
        have := expTerm_half hc (show S ≤ j + S + d by constructive_linarith)
        have := expTerm_nonneg hc (j + S + d + 1)
        rw [show j + S + (d + 1) = (j + S + d) + 1 by constructive_linarith]; grind
    have := this (N1 + N2 + N3); rw [show j + S + (N1 + N2 + N3) = M by omega] at this; exact this
  have hg := product_gap_le a b (show S ≤ M by omega)
  refine ⟨expSum (a + b) M, expSum a M * expSum b M, h1 M (by omega),
    mul_holds (h2 M (by omega)) (h3 M (by omega)), ?_, ?_⟩ <;> grind

/-- **exp x · exp (−x) = 1**: the series product with b = −a, and exp 0 = 1. -/
theorem exp_mul_exp_neg_equal_one (x : Rat) : (exp x : BracketComputableReal) * exp (-x) = 1 := by
  rw [← exp_add_equal_mul, show x + -x = 0 by grind]
  exact BracketComputableReal.sound exp_zero_equal_one

/-! ## Products of things inside a window

(This section and the next moved here from page 9.2.5.4.10, cos of a number, Dec 13, 2026, so the integral of
e^(−t), page 9.2.5.4.16, can use them too.) -/

/-- If u is within U of 0 and v within V of 0, then u · v is within U · V of 0. -/
theorem mul_within {u U v V : Rat} (hu : -U ≤ u ∧ u ≤ U) (hv : -V ≤ v ∧ v ≤ V) :
    -(U * V) ≤ u * v ∧ u * v ≤ U * V := by
  have hU : 0 ≤ U := by grind
  have hV : 0 ≤ V := by grind
  by_cases h : 0 ≤ u
  · have a := yield_product_monotone_in_one_input .weak .second hv.2 h
    have b := yield_product_monotone_in_one_input .weak .second hv.1 h
    have c := yield_product_monotone_in_one_input .weak .first hu.2 hV
    constructor <;> grind
  · have h' : 0 ≤ -u := by grind
    have a := yield_product_monotone_in_one_input .weak .second hv.2 h'
    have b := yield_product_monotone_in_one_input .weak .second hv.1 h'
    have c := yield_product_monotone_in_one_input .weak .first (show -u ≤ U by grind) hV
    constructor <;> grind

theorem sign_within {c : Rat} (hc : c = 1 ∨ c = 0 ∨ c = -1) {u U : Rat} (hu : -U ≤ u ∧ u ≤ U) :
    -U ≤ c * u ∧ c * u ≤ U := by
  rcases hc with h | h | h <;> subst h <;> constructor <;> grind

/-! ## Terms of the series: bounded, and moving slowly -/

theorem expTerm_le_of_le {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ k, expTerm x k ≤ expTerm y k
  | 0 => Rat.le_refl
  | k + 1 => by
    have ih := expTerm_le_of_le hx hxy k
    have hk : (0 : Rat) < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind
    have hw := inv_nonneg_of_pos hk
    have h1 : 0 ≤ x * ((k : Rat) + 1)⁻¹ := yield_product_keeps_sign_above_zero .weak hx hw
    have h2 : x * ((k : Rat) + 1)⁻¹ ≤ y * ((k : Rat) + 1)⁻¹ := yield_product_monotone_in_one_input .weak .first hxy hw
    have h3 := yield_product_monotone_in_one_input .weak .first ih h1
    have h4 := yield_product_monotone_in_one_input .weak .second h2 (Rat.le_trans (expTerm_nonneg hx k) ih)
    simp only [expTerm]
    exact Rat.le_trans h3 h4

/-- Inside [−M, M], each term sᵏ/k! is within Mᵏ/k! of 0. -/
theorem expTerm_within {s M : Rat} (hs : -M ≤ s ∧ s ≤ M) (k : Nat) :
    -expTerm M k ≤ expTerm s k ∧ expTerm s k ≤ expTerm M k := by
  have hsz : size s ≤ M := by unfold size; split <;> grind
  have hle := expTerm_le_of_le (size_nonneg s) hsz k
  have hn := expTerm_nonneg (size_nonneg s) k
  rcases expTerm_sign s k with h | h <;> rw [h] <;> constructor <;> grind

/-- **Terms move slowly**: for s, t in [−M, M] within d, the (k+1)-th terms are within d · Mᵏ/k!. -/
theorem expTerm_succ_close {s t M d : Rat} (hs : -M ≤ s ∧ s ≤ M) (ht : -M ≤ t ∧ t ≤ M)
    (hd : -d ≤ s - t ∧ s - t ≤ d) :
    ∀ k, -(d * expTerm M k) ≤ expTerm s (k + 1) - expTerm t (k + 1) ∧
      expTerm s (k + 1) - expTerm t (k + 1) ≤ d * expTerm M k
  | 0 => by
    have e : ∀ x : Rat, expTerm x 1 = x := by
      intro x
      have h : (((0:Nat):Rat) + 1)⁻¹ = 1 := by decide +kernel
      show 1 * (x * (((0:Nat):Rat) + 1)⁻¹) = x
      rw [h]; grind
    rw [e, e]; simp only [expTerm]; constructor <;> grind
  | k + 1 => by
    have hM : 0 ≤ M := by grind
    have ih := expTerm_succ_close hs ht hd k
    have a := mul_within ih hs
    have b := mul_within (expTerm_within ht (k + 1)) hd
    have hk : (0 : Rat) < ((k + 1 : Nat) : Rat) + 1 := by have := Rat.natCast_nonneg (a := k + 1); grind
    have hw := inv_nonneg_of_pos hk
    have hwk : (((k + 1 : Nat) : Rat) + 1) * (((k + 1 : Nat) : Rat) + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
    have hk' : (0 : Rat) < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind
    have hwk' : ((k : Rat) + 1) * ((k : Rat) + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by grind)
    -- Mᵏ/k! · M = (k + 1) · Mᵏ⁺¹/(k + 1)!
    have hstep : expTerm M k * M = ((k : Rat) + 1) * expTerm M (k + 1) := by
      simp only [expTerm]
      have : ((k : Rat) + 1) * (expTerm M k * (M * ((k : Rat) + 1)⁻¹)) =
        expTerm M k * M * (((k : Rat) + 1) * ((k : Rat) + 1)⁻¹) := by grind
      rw [this, hwk']; grind
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by norm_cast
    -- the difference of the next terms is (the difference times s plus t's term times s − t) / (k + 2)
    have hid : expTerm s (k + 1 + 1) - expTerm t (k + 1 + 1) =
        ((expTerm s (k + 1) - expTerm t (k + 1)) * s + expTerm t (k + 1) * (s - t)) *
          (((k + 1 : Nat) : Rat) + 1)⁻¹ := by
      simp only [expTerm]; grind
    have hS : -((((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1))) ≤
          (expTerm s (k + 1) - expTerm t (k + 1)) * s + expTerm t (k + 1) * (s - t) ∧
        (expTerm s (k + 1) - expTerm t (k + 1)) * s + expTerm t (k + 1) * (s - t) ≤
          (((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1)) := by
      have e : (((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1)) =
          d * expTerm M k * M + expTerm M (k + 1) * d := by
        rw [hcast]; have := congrArg (fun z => d * z) hstep; grind
      rw [e]; constructor <;> grind
    have m1 := yield_product_monotone_in_one_input .weak .first hS.1 hw
    have m2 := yield_product_monotone_in_one_input .weak .first hS.2 hw
    simp only [Strictness.bound, ProductInput.withFactor] at m1 m2
    have e2 : (((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1)) * (((k + 1 : Nat) : Rat) + 1)⁻¹ =
        d * expTerm M (k + 1) := by
      have : (((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1)) * (((k + 1 : Nat) : Rat) + 1)⁻¹ =
        d * expTerm M (k + 1) * ((((k + 1 : Nat) : Rat) + 1) * (((k + 1 : Nat) : Rat) + 1)⁻¹) := by grind
      rw [this, hwk]; grind
    rw [hid]
    constructor
    · have := m1; rw [show -((((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1))) *
        (((k + 1 : Nat) : Rat) + 1)⁻¹ = -((((k + 1 : Nat) : Rat) + 1) * (d * expTerm M (k + 1)) *
        (((k + 1 : Nat) : Rat) + 1)⁻¹) by grind, e2] at this; exact this
    · rw [← e2]; exact m2

end Moves.Limits.SeriesProduct
