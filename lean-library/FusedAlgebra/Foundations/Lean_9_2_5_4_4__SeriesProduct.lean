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
import FusedAlgebra.Foundations.Lean_9_2_5_4_53__BracketConstructiveReals
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace Moves.Limits.SeriesProduct

open Moves.Limits Moves.Limits.Bracket Moves.Limits.BracketConstructiveReals CircleOp.E

section Sums
open Lean.Grind
variable {α : Type} [CommRing α]

/-! ## Finite sums: swap, match, single point (any commutative ring) -/

theorem rsum_congr {f g : Nat → α} : ∀ m, (∀ k, k < m → f k = g k) → rsum f m = rsum g m
  | 0, _ => rfl
  | m + 1, h => by simp only [rsum]; rw [rsum_congr m (fun k hk => h k (by constructive_linarith)), h m (by constructive_linarith)]

theorem rsum_zero (m : Nat) : rsum (fun _ => (0 : α)) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rsum, ih]; exact OrderedFieldFacts.add_zero _

/-- Sums of sums can be taken in either order. -/
theorem rsum_swap (F : Nat → Nat → α) (N : Nat) :
    ∀ M, rsum (fun i => rsum (fun j => F i j) N) M = rsum (fun j => rsum (fun i => F i j) M) N
  | 0 => by simp only [rsum]; rw [rsum_zero]
  | M + 1 => by
    simp only [rsum]; rw [rsum_swap F N M, ← rsum_add]

theorem rsum_mul_right (c : α) (f : Nat → α) (m : Nat) : rsum (fun k => f k * c) m = rsum f m * c := by
  have := rsum_mul c f m
  rw [show (fun k => f k * c) = (fun k => c * f k) by funext k; (first | constructive_ring | constructive_linarith), this]; (first | constructive_ring | constructive_linarith)

theorem rsum_sub (f g : Nat → α) : ∀ m, rsum (fun k => f k - g k) m = rsum f m - rsum g m
  | 0 => by simp only [rsum]; constructive_ring
  | m + 1 => by simp only [rsum]; rw [rsum_sub f g m]; (first | constructive_ring | constructive_linarith)

/-- A sum with one live term: Σ_{s<M} [k = s]·c is c when k < M, else 0. -/
theorem rsum_single (k : Nat) (c : α) : ∀ M, rsum (fun s => if k = s then c else 0) M = if k < M then c else 0
  | 0 => by simp only [rsum]; rw [ite_eq_right (Nat.not_lt_zero k)]
  | M + 1 => by
    simp only [rsum]; rw [rsum_single k c M]
    by_cases h : k = M
    · subst h; rw [ite_eq_right (Nat.lt_irrefl k), ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self k)]; constructive_ring
    · by_cases h' : k < M
      · rw [ite_eq_left h', ite_eq_right h, ite_eq_left (Nat.lt_succ_of_lt h')]; constructive_ring
      · rw [ite_eq_right h', ite_eq_right h, ite_eq_right (fun e => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ e)).elim h' h)]
        constructive_ring

/-- Terms past L are zero, so summing further changes nothing. -/
theorem rsum_stable (f : Nat → α) (L : Nat) (hz : ∀ k, L ≤ k → f k = 0) : ∀ M, L ≤ M → rsum f M = rsum f L
  | 0, h => by have : L = 0 := by constructive_linarith
               subst this; rfl
  | M + 1, h => by
    rcases Nat.lt_or_ge M L with h' | h'
    · have : L = M + 1 := by constructive_linarith
      subst this; rfl
    · simp only [rsum]; rw [rsum_stable f L hz M h', hz M h']; (first | constructive_ring | constructive_linarith)

-- `rsum_ge_sum_le`: same statement as `CircleOp.E.rsum_le`, kept there (one proof per fact, Dec 17, 2026).

end Sums

section Generic
open Lean.Grind
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## Diagonals of a product of two series -/

/-- The s-th diagonal of u ⊗ v, over ranges Ri × Rj: Σ u i · v j over i + j = s. -/
def diagIn (u v : Nat → α) (s Ri Rj : Nat) : α :=
  rsum (fun i => rsum (fun j => if i + j = s then u i * v j else 0) Rj) Ri

/-- The s-th diagonal over the smallest square that holds it. -/
def diag (u v : Nat → α) (s : Nat) : α := diagIn u v s (s + 1) (s + 1)

/-- Any range that holds the diagonal gives the same sum. -/
theorem diagIn_eq_diag (u v : Nat → α) (s : Nat) {Ri Rj : Nat} (hi : s + 1 ≤ Ri) (hj : s + 1 ≤ Rj) :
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
theorem succ_mul_expTerm (x : α) (k : Nat) : ((k : α) + 1) * expTerm x (k + 1) = x * expTerm x k := by
  have hk : ((k : α) + 1) ≠ 0 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); (first | constructive_ring | constructive_linarith)
  have h := yield_equal_one_from_product_with_inverse .second _ hk
  show ((k : α) + 1) * (expTerm x k * (x * ((k : α) + 1)⁻¹)) = x * expTerm x k
  calc ((k : α) + 1) * (expTerm x k * (x * ((k : α) + 1)⁻¹))
      = (((k : α) + 1) * ((k : α) + 1)⁻¹) * (x * expTerm x k) := by (first | constructive_ring | constructive_linarith)
    _ = x * expTerm x k := by rw [h]; (first | constructive_ring | constructive_linarith)

/-- One diagonal step: (s + 1) · diag (s + 1) = (a + b) · diag s. -/
theorem diag_step (a b : α) (s : Nat) :
    ((s : α) + 1) * diag (expTerm a) (expTerm b) (s + 1) = (a + b) * diag (expTerm a) (expTerm b) s := by
  -- split s + 1 = i + j on the diagonal
  have split : ((s : α) + 1) * diag (expTerm a) (expTerm b) (s + 1) =
      rsum (fun i => rsum (fun j => if i + j = s + 1 then ((i : α) * expTerm a i) * expTerm b j else 0) (s + 2)) (s + 2)
      + rsum (fun i => rsum (fun j => if i + j = s + 1 then expTerm a i * ((j : α) * expTerm b j) else 0) (s + 2)) (s + 2) := by
    unfold diag diagIn
    rw [← rsum_add, ← rsum_mul]
    apply rsum_congr; intro i _
    rw [← rsum_add, ← rsum_mul]
    apply rsum_congr; intro j _
    by_cases h : i + j = s + 1
    · have hc : ((s : α) + 1) = (i : α) + (j : α) := by
        have : ((i + j : Nat) : α) = ((s + 1 : Nat) : α) := by rw [h]
        simp only [OrderedFieldFacts.natCast_add, Semiring.natCast_one, Semiring.natCast_zero] at this; constructive_linarith
      simp only [h, ↓reduceIte]; rw [hc]; (first | constructive_ring | constructive_linarith)
    · simp only [h, ↓reduceIte]; (first | constructive_ring | constructive_linarith)
  -- the i-part: shift i, use (i + 1)·T(i + 1) = a·T(i)
  have partA : rsum (fun i => rsum (fun j => if i + j = s + 1 then ((i : α) * expTerm a i) * expTerm b j else 0) (s + 2)) (s + 2)
      = a * diag (expTerm a) (expTerm b) s := by
    rw [rsum_shift]
    have z : rsum (fun j => if 0 + j = s + 1 then (((0 : Nat) : α) * expTerm a 0) * expTerm b j else 0) (s + 2) = 0 := by
      rw [rsum_congr (s + 2) (g := fun _ => 0) (fun j _ => by
        split
        · rw [Semiring.natCast_zero]; constructive_ring
        · rfl)]; exact rsum_zero _
    rw [z, ← diagIn_eq_diag (expTerm a) (expTerm b) s (Ri := s + 1) (Rj := s + 2) (by constructive_linarith) (by constructive_linarith)]
    unfold diagIn; rw [← rsum_mul]
    apply Eq.trans (OrderedFieldFacts.zero_add _)
    apply rsum_congr; intro i _; rw [← rsum_mul]; apply rsum_congr; intro j _
    by_cases h : i + j = s
    · simp only [show i + 1 + j = s + 1 by constructive_linarith, h, ↓reduceIte]
      have := congrArg (fun z => z * expTerm b j) (succ_mul_expTerm a i)
      simp only [OrderedFieldFacts.natCast_add, Semiring.natCast_one, Semiring.natCast_zero]; constructive_linarith
    · simp only [show i + 1 + j ≠ s + 1 from fun e => h (by constructive_linarith), h, ↓reduceIte]; (first | constructive_ring | constructive_linarith)
  -- the j-part: shift j inside
  have partB : rsum (fun i => rsum (fun j => if i + j = s + 1 then expTerm a i * ((j : α) * expTerm b j) else 0) (s + 2)) (s + 2)
      = b * diag (expTerm a) (expTerm b) s := by
    rw [← diagIn_eq_diag (expTerm a) (expTerm b) s (Ri := s + 2) (Rj := s + 1) (by constructive_linarith) (by constructive_linarith)]
    unfold diagIn; rw [← rsum_mul]
    apply rsum_congr; intro i _
    rw [rsum_shift, ← rsum_mul]
    have z : (if i + 0 = s + 1 then expTerm a i * (((0 : Nat) : α) * expTerm b 0) else 0) = 0 := by
      split
      · rw [Semiring.natCast_zero]; constructive_ring
      · rfl
    rw [z]; apply Eq.trans (OrderedFieldFacts.zero_add _)
    apply rsum_congr; intro j _
    by_cases h : i + j = s
    · simp only [show i + (j + 1) = s + 1 by constructive_linarith, h, ↓reduceIte]
      have := congrArg (fun z => expTerm a i * z) (succ_mul_expTerm b j)
      simp only [OrderedFieldFacts.natCast_add, Semiring.natCast_one, Semiring.natCast_zero]; constructive_linarith
    · simp only [show i + (j + 1) ≠ s + 1 from fun e => h (by constructive_linarith), h, ↓reduceIte]; (first | constructive_ring | constructive_linarith)
  rw [split, partA, partB]; (first | constructive_ring | constructive_linarith)

/-- **The diagonals of exp a ⊗ exp b are the terms of exp (a + b)**: Σ_{i+j=s} aⁱ/i! · bʲ/j! = (a + b)ˢ/s!
    (the binomial theorem, divided by s!). -/
theorem diag_exp (a b : α) : ∀ s, diag (expTerm a) (expTerm b) s = expTerm (a + b) s
  | 0 => by
    unfold diag diagIn; simp only [rsum, expTerm, ite_true]; constructive_ring
  | s + 1 => by
    have hk : ((s : α) + 1) ≠ 0 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := s); (first | constructive_ring | constructive_linarith)
    have st := diag_step a b s
    rw [diag_exp a b s] at st
    have h := yield_equal_one_from_product_with_inverse .second _ hk
    show diag (expTerm a) (expTerm b) (s + 1) = expTerm (a + b) s * ((a + b) * ((s : α) + 1)⁻¹)
    calc diag (expTerm a) (expTerm b) (s + 1)
        = (((s : α) + 1)⁻¹ * ((s : α) + 1)) * diag (expTerm a) (expTerm b) (s + 1) := by
          rw [OrderedFieldFacts.inv_mul_cancel _ hk, OrderedFieldFacts.one_mul]
      _ = ((s : α) + 1)⁻¹ * ((a + b) * expTerm (a + b) s) := by rw [OrderedFieldFacts.mul_assoc, st]
      _ = expTerm (a + b) s * ((a + b) * ((s : α) + 1)⁻¹) := by (first | constructive_ring | constructive_linarith)

/-! ## The square, the triangle and the corner -/

/-- Sum over the triangle i + j < M of the square M × M. -/
def tri (u v : Nat → α) (M : Nat) : α :=
  rsum (fun i => rsum (fun j => if i + j < M then u i * v j else 0) M) M

/-- Sum over the corner i + j ≥ M of the square M × M. -/
def corner (u v : Nat → α) (M : Nat) : α :=
  rsum (fun i => rsum (fun j => if i + j < M then 0 else u i * v j) M) M

/-- The first M diagonals add up to the triangle. -/
theorem rsum_diag_eq_tri (u v : Nat → α) (M : Nat) : rsum (diag u v) M = tri u v M := by
  have h1 : rsum (diag u v) M = rsum (fun s => diagIn u v s M M) M :=
    rsum_congr M (fun s hs => (diagIn_eq_diag u v s (by constructive_linarith) (by constructive_linarith)).symm)
  rw [h1]; unfold diagIn tri
  rw [rsum_swap]
  apply rsum_congr; intro i _
  rw [rsum_swap]
  apply rsum_congr; intro j _
  exact rsum_single (i + j) (u i * v j) M

/-- The product of two partial sums is the whole square. -/
theorem rsum_mul_rsum (u v : Nat → α) (M : Nat) :
    rsum u M * rsum v M = rsum (fun i => rsum (fun j => u i * v j) M) M := by
  rw [← rsum_mul_right]
  apply rsum_congr; intro i _
  rw [rsum_mul]

/-- Square = triangle + corner. -/
theorem square_eq_tri_add_corner (u v : Nat → α) (M : Nat) :
    rsum u M * rsum v M = tri u v M + corner u v M := by
  rw [rsum_mul_rsum]; unfold tri corner
  rw [← rsum_add]; apply rsum_congr; intro i _
  rw [← rsum_add]; apply rsum_congr; intro j _
  split <;> (first | constructive_ring | constructive_linarith)

theorem expSum_eq_rsum (x : α) : ∀ M, expSum x M = rsum (expTerm x) M
  | 0 => rfl
  | M + 1 => by rw [expSum, rsum, expSum_eq_rsum x M]

/-- **The series product, partial form**: the first M terms of exp a times the first M of exp b are the first M of
    exp (a + b), plus the corner terms (i + j ≥ M). -/
theorem expSum_mul_expSum (a b : α) (M : Nat) :
    expSum a M * expSum b M = expSum (a + b) M + corner (expTerm a) (expTerm b) M := by
  rw [expSum_eq_rsum, expSum_eq_rsum, expSum_eq_rsum, square_eq_tri_add_corner, ← rsum_diag_eq_tri]
  rw [rsum_congr M (fun s _ => diag_exp a b s)]

/-! ## The corner is small -/

/-- Size of a fraction. -/
def size (x : α) : α := if 0 ≤ x then x else -x

theorem size_nonneg (x : α) : 0 ≤ size x := by unfold size; split <;> (first | constructive_ring | constructive_linarith)

/-- Each term of exp a is ± the term of exp |a|. -/
theorem expTerm_sign (a : α) : ∀ k, expTerm a k = expTerm (size a) k ∨ expTerm a k = -expTerm (size a) k
  | 0 => Or.inl rfl
  | k + 1 => by
    show expTerm a k * (a * ((k : α) + 1)⁻¹) = expTerm (size a) k * (size a * ((k : α) + 1)⁻¹) ∨
      expTerm a k * (a * ((k : α) + 1)⁻¹) = -(expTerm (size a) k * (size a * ((k : α) + 1)⁻¹))
    have ih := expTerm_sign a k
    by_cases hx : 0 ≤ a
    · have hs : size a = a := by simp only [size, hx, ↓reduceIte]
      rw [hs]; left; rfl
    · have hs : size a = -a := by simp only [size, hx, ↓reduceIte]
      rw [hs] at ih ⊢
      rcases ih with h | h <;> rw [h]
      · right; constructive_ring
      · left; constructive_ring

/-- Two-sided bound by sizes: if u = ±U and v = ±V with U, V ≥ 0, then −U·V ≤ u·v ≤ U·V. -/
theorem pm_mul_bound {u U v V : α} (hU : 0 ≤ U) (hV : 0 ≤ V) (hu : u = U ∨ u = -U) (hv : v = V ∨ v = -V) :
    -(U * V) ≤ u * v ∧ u * v ≤ U * V := by
  have hUV : 0 ≤ U * V := yield_product_keeps_sign_above_zero .weak hU hV
  rcases hu with h | h <;> rcases hv with g | g <;> subst h <;> subst g <;> constructor <;> (first | constructive_ring | constructive_linarith)

/-- The corner of exp a ⊗ exp b lies within the corner of exp |a| ⊗ exp |b|, either side of 0. -/
theorem corner_bound (a b : α) (M : Nat) :
    -corner (expTerm (size a)) (expTerm (size b)) M ≤ corner (expTerm a) (expTerm b) M ∧
      corner (expTerm a) (expTerm b) M ≤ corner (expTerm (size a)) (expTerm (size b)) M := by
  have pt : ∀ i j, -(if i + j < M then 0 else expTerm (size a) i * expTerm (size b) j) ≤
        (if i + j < M then 0 else expTerm a i * expTerm b j) ∧
      (if i + j < M then 0 else expTerm a i * expTerm b j) ≤
        (if i + j < M then 0 else expTerm (size a) i * expTerm (size b) j) := by
    intro i j
    split
    · constructor <;> (first | constructive_ring | constructive_linarith)
    · exact pm_mul_bound (expTerm_nonneg (size_nonneg a) i) (expTerm_nonneg (size_nonneg b) j)
        (expTerm_sign a i) (expTerm_sign b j)
  unfold corner
  constructor
  · rw [← OrderedFieldFacts.neg_neg (rsum _ M)]
    have hn : ∀ (f : Nat → α) m, -rsum f m = rsum (fun k => -f k) m := by
      intro f m; have := rsum_mul (-1) f m; rw [show (fun k => -1 * f k) = (fun k => -f k) by funext k; (first | constructive_ring | constructive_linarith)] at this
      rw [this]; (first | constructive_ring | constructive_linarith)
    rw [OrderedFieldFacts.neg_neg, hn]
    apply rsum_le; intro i _
    rw [hn]; apply rsum_le; intro j _
    exact (pt i j).1
  · apply rsum_le; intro i _; apply rsum_le; intro j _; exact (pt i j).2

/-- With nonnegative terms, the corner of the M-square is at most the terms of the series from M to 2M. -/
theorem corner_le_tail {A B : α} (hA : 0 ≤ A) (hB : 0 ≤ B) (M : Nat) :
    corner (expTerm A) (expTerm B) M ≤ expSum (A + B) (2 * M) - expSum (A + B) M := by
  have e1 := expSum_mul_expSum A B M
  have hsq : expSum A M * expSum B M ≤ expSum (A + B) (2 * M) := by
    rw [expSum_eq_rsum, expSum_eq_rsum, rsum_mul_rsum, expSum_eq_rsum, ← rsum_congr (2 * M) (fun s _ => diag_exp A B s),
      rsum_diag_eq_tri]
    unfold tri
    have nn : ∀ i j, 0 ≤ (if i + j < 2 * M then expTerm A i * expTerm B j else 0) := by
      intro i j; split
      · exact yield_product_keeps_sign_above_zero .weak (expTerm_nonneg hA i) (expTerm_nonneg hB j)
      · exact OrderedFieldFacts.le_refl
    calc rsum (fun i => rsum (fun j => expTerm A i * expTerm B j) M) M
        = rsum (fun i => rsum (fun j => if i + j < 2 * M then expTerm A i * expTerm B j else 0) M) M := by
          apply rsum_congr; intro i hi; apply rsum_congr; intro j hj; simp [show i + j < 2 * M by constructive_linarith]
      _ ≤ rsum (fun i => rsum (fun j => if i + j < 2 * M then expTerm A i * expTerm B j else 0) (2 * M)) M := by
          apply rsum_le; intro i _; exact rsum_mono _ (nn i) (by constructive_linarith)
      _ ≤ rsum (fun i => rsum (fun j => if i + j < 2 * M then expTerm A i * expTerm B j else 0) (2 * M)) (2 * M) :=
          rsum_mono _ (fun i => rsum_nonneg _ _ (fun j _ => nn i j)) (by constructive_linarith)
  (first | constructive_ring | constructive_linarith)

/-- For nonnegative c, the series from M on adds at most twice its first term, once M is past the start. -/
theorem expSum_tail_le {c : α} (hc : 0 ≤ c) {M : Nat} (hM : expStart c ≤ M) (N : Nat) :
    expSum c (M + N) ≤ expSum c M + 2 * expTerm c M := by
  have key := (expOfNonneg c hc).lo_le_hi_any (M + N - expStart c) (M - expStart c)
  simp only [expOfNonneg] at key
  rw [show M + N - expStart c + expStart c = M + N by constructive_linarith,
    show M - expStart c + expStart c = M by constructive_linarith] at key
  exact key

/-- **The corner shrinks**: the gap between the product of partial sums and exp (a + b)'s partial sum is at most
    twice a term of the series of |a| + |b|, either side. -/
theorem product_gap_le (a b : α) {M : Nat} (hM : expStart (size a + size b) ≤ M) :
    -(2 * expTerm (size a + size b) M) ≤ expSum a M * expSum b M - expSum (a + b) M ∧
      expSum a M * expSum b M - expSum (a + b) M ≤ 2 * expTerm (size a + size b) M := by
  have hc := corner_le_tail (size_nonneg a) (size_nonneg b) M
  have ht := expSum_tail_le (OrderedFieldFacts.add_nonneg (size_nonneg a) (size_nonneg b)) hM M
  rw [show M + M = 2 * M by constructive_linarith] at ht
  have hb := corner_bound a b M
  have he := expSum_mul_expSum a b M
  constructor <;> (first | constructive_ring | constructive_linarith)

/-! ## Partial sums sit inside exp -/

theorem expTerm_neg (y : α) : ∀ k, expTerm (-y) k = (-1) ^ k * expTerm y k
  | 0 => by show (1 : α) = (-1) ^ 0 * 1; rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.mul_one]
  | k + 1 => by
    simp only [expTerm]; rw [expTerm_neg y k, view_as_power_with_one_factor_split_off]; (first | constructive_ring | constructive_linarith)

open Moves.ProofGolf.Alternating in
theorem altSum_eq_rsum (a : Nat → α) : ∀ N, altSum a N = rsum (fun i => (-1) ^ i * a i) N
  | 0 => rfl
  | N + 1 => by
    rw [altSum_cut N 1, altSum_eq_rsum a N]
    simp [altSum, rsum] <;> (first | constructive_ring | constructive_linarith)

open Moves.ProofGolf.Alternating in
theorem expSum_neg_eq_altSum (y : α) (N : Nat) : expSum (-y) N = altSum (expTerm y) N := by
  rw [expSum_eq_rsum, altSum_eq_rsum]
  exact rsum_congr N (fun k _ => expTerm_neg y k)

/-- Every whole number is even or odd: N = 2q or N = 2q + 1. -/
theorem nat_even_or_odd (N : Nat) : ∃ q, N = 2 * q ∨ N = 2 * q + 1 := by
  have hd := Nat.div_add_mod N 2
  refine ⟨N / 2, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one N with h0 | h1
  · left; rw [h0] at hd; constructive_linarith
  · right; rw [h1] at hd; constructive_linarith

/-- Far enough along, every alternating sum lies inside the alternating bracket at step m. (Moved here from page
    9.2.5.4.5, sin, Dec 18, 2026, so exp's partial sums use it too.) -/
theorem altSum_holds (a : Nat → α) (K : Nat) hpos hhalf (m k : Nat) (hk : 2 * K + 2 * m ≤ k) :
    (ofAlternatingFrom a K hpos hhalf).Holds m (Moves.ProofGolf.Alternating.altSum a k) := by
  let B := ofAlternatingFrom a K hpos hhalf
  obtain ⟨n, hn⟩ : ∃ n, k = 2 * K + 2 * n ∨ k = 2 * K + (2 * n + 1) := by
    obtain ⟨q, hq⟩ := nat_even_or_odd (k - 2 * K)
    have hc : k - 2 * K + 2 * K = k := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hk)
    rcases hq with h | h
    · exact ⟨q, Or.inl (by constructive_linarith)⟩
    · exact ⟨q, Or.inr (by constructive_linarith)⟩
  have hmn : m ≤ n := by
    by_cases hle : m ≤ n
    · exact hle
    · have : n + 1 ≤ m := Nat.lt_of_not_le hle
      rcases hn with h | h <;> constructive_linarith
  rcases hn with h | h
  · rw [h, ← ofAlternatingFrom_lo a K hpos hhalf n]
    exact ⟨B.lo_mono hmn, B.lo_le_hi_any n m⟩
  · rw [h, ← ofAlternatingFrom_hi a K hpos hhalf n]
    exact ⟨B.lo_le_hi_any m n, B.hi_anti hmn⟩

/-- Far enough along, the partial sums of x's series lie inside every cut of exp x. -/
theorem expSum_holds_in_exp (x : α) (m : Nat) : ∃ N0, ∀ N, N0 ≤ N → (exp x).Holds m (expSum x N) := by
  by_cases hx : 0 ≤ x
  · refine ⟨m + expStart x, fun N hN => ?_⟩
    simp only [exp, hx, ↓reduceDIte]
    have h1 := (expOfNonneg x hx).lo_mono (show m ≤ N - expStart x by constructive_linarith)
    have h2 := (expOfNonneg x hx).lo_le_hi_any (N - expStart x) m
    simp only [expOfNonneg] at h1 h2
    rw [show N - expStart x + expStart x = N by constructive_linarith] at h1 h2
    exact ⟨h1, h2⟩
  · have hy : 0 ≤ -x := by (first | constructive_ring | constructive_linarith)
    refine ⟨2 * expStart (-x) + 2 * m, fun N hN => ?_⟩
    simp only [exp, hx, ↓reduceDIte]
    have hxN : expSum x N = Moves.ProofGolf.Alternating.altSum (expTerm (-x)) N := by
      rw [← expSum_neg_eq_altSum, OrderedFieldFacts.neg_neg]
    rw [hxN]
    exact altSum_holds (expTerm (-x)) (expStart (-x)) _ _ m N hN

/-! The move *yield equal by close points at every step* lives in the Equality file (Bracket namespace), with
  *yield equal by shared point at every step* as its gap-zero setting (Dec 13, 2026 move review). -/

/-! ## The series product -/

/-- **exp (a + b) = exp a · exp b** (the series product): at every step, exp (a + b)'s partial sum and the product of
    exp a's and exp b's partial sums lie in the cuts, and they differ only by the corner, which shrinks. In any
    ordered field with whole numbers unbounded (our fractions of page 9.2.5.7 included). -/
theorem exp_add_equal_mul (a b : α) : (exp (a + b) : BracketConstructiveReal α) = exp a * exp b := by
  apply BracketConstructiveReal.sound
  apply yield_equal_by_close_points_at_every_step
  intro n ε hε
  have hc : 0 ≤ size a + size b := OrderedFieldFacts.add_nonneg (size_nonneg a) (size_nonneg b)
  obtain ⟨S, hS⟩ : ∃ S, S = expStart (size a + size b) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := halving_to_zero (fun j => expTerm (size a + size b) (j + S))
    (fun j => by
      have := expTerm_half hc (show expStart (size a + size b) ≤ j + S by rw [← hS]; exact Nat.le_add_left S j)
      rw [show j + 1 + S = (j + S) + 1 by constructive_linarith]; exact this)
    (ε / 2) (by constructive_linarith)
  obtain ⟨N1, h1⟩ := expSum_holds_in_exp (a + b) n
  obtain ⟨N2, h2⟩ := expSum_holds_in_exp a n
  obtain ⟨N3, h3⟩ := expSum_holds_in_exp b n
  -- one step M past every threshold, then the terms keep shrinking from j + S on
  obtain ⟨M, hM⟩ : ∃ M, M = N1 + N2 + N3 + (j + S) := ⟨_, rfl⟩
  have hdec : expTerm (size a + size b) M ≤ expTerm (size a + size b) (j + S) := by
    have : ∀ d, expTerm (size a + size b) (j + S + d) ≤ expTerm (size a + size b) (j + S) := by
      intro d; induction d with
      | zero => exact OrderedFieldFacts.le_refl
      | succ d ih =>
        have := expTerm_half hc (show expStart (size a + size b) ≤ j + S + d by
          rw [← hS]; exact Nat.le_trans (Nat.le_add_left S j) (Nat.le_add_right _ d))
        have := expTerm_nonneg hc (j + S + d + 1)
        rw [show j + S + (d + 1) = (j + S + d) + 1 by constructive_linarith]; constructive_linarith
    have := this (N1 + N2 + N3); rw [show j + S + (N1 + N2 + N3) = M by rw [hM]; constructive_linarith] at this; exact this
  have hg := product_gap_le a b (show expStart (size a + size b) ≤ M by rw [← hS, hM]; constructive_linarith)
  refine ⟨expSum (a + b) M, expSum a M * expSum b M, h1 M (by rw [hM]; constructive_linarith),
    mul_holds (h2 M (by rw [hM]; constructive_linarith)) (h3 M (by rw [hM]; constructive_linarith)), ?_, ?_⟩ <;>
    constructive_linarith

/-- **exp x · exp (−x) = 1**: the series product with b = −a, and exp 0 = 1. -/
theorem exp_mul_exp_neg_equal_one (x : α) : (exp x : BracketConstructiveReal α) * exp (-x) = 1 := by
  rw [← exp_add_equal_mul, show x + -x = 0 by constructive_ring]
  exact BracketConstructiveReal.sound exp_zero_equal_one

/-! ## Products of things inside a window

(This section and the next moved here from page 9.2.5.4.10, cos of a number, Dec 13, 2026, so the integral of
e^(−t), page 9.2.5.4.16, can use them too.) -/

/-- If u is within U of 0 and v within V of 0, then u · v is within U · V of 0. -/
theorem mul_within {u U v V : α} (hu : -U ≤ u ∧ u ≤ U) (hv : -V ≤ v ∧ v ≤ V) :
    -(U * V) ≤ u * v ∧ u * v ≤ U * V := by
  have hU : 0 ≤ U := by (first | constructive_ring | constructive_linarith)
  have hV : 0 ≤ V := by (first | constructive_ring | constructive_linarith)
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  by_cases h : 0 ≤ u
  · have a : u * v ≤ u * V := yield_product_monotone_in_one_input .weak .second hv2 h
    have b : u * -V ≤ u * v := yield_product_monotone_in_one_input .weak .second hv1 h
    have c : u * V ≤ U * V := yield_product_monotone_in_one_input .weak .first hu2 hV
    constructor <;> constructive_linarith
  · have h' : 0 ≤ -u := by constructive_linarith
    have a : -u * v ≤ -u * V := yield_product_monotone_in_one_input .weak .second hv2 h'
    have b : -u * -V ≤ -u * v := yield_product_monotone_in_one_input .weak .second hv1 h'
    have c : -u * V ≤ U * V :=
      yield_product_monotone_in_one_input .weak .first (show -u ≤ U by constructive_linarith) hV
    constructor <;> constructive_linarith

theorem sign_within {c : α} (hc : c = 1 ∨ c = 0 ∨ c = -1) {u U : α} (hu : -U ≤ u ∧ u ≤ U) :
    -U ≤ c * u ∧ c * u ≤ U := by
  rcases hc with h | h | h <;> subst h <;> constructor <;> (first | constructive_ring | constructive_linarith)

/-! ## Terms of the series: bounded, and moving slowly -/

theorem expTerm_le_of_le {x y : α} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ k, expTerm x k ≤ expTerm y k
  | 0 => OrderedFieldFacts.le_refl
  | k + 1 => by
    have ih := expTerm_le_of_le hx hxy k
    have hk : (0 : α) < (k : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); (first | constructive_ring | constructive_linarith)
    have hw := inv_nonneg_of_pos hk
    have h1 : 0 ≤ x * ((k : α) + 1)⁻¹ := yield_product_keeps_sign_above_zero .weak hx hw
    have h2 : x * ((k : α) + 1)⁻¹ ≤ y * ((k : α) + 1)⁻¹ := yield_product_monotone_in_one_input .weak .first hxy hw
    have h3 := yield_product_monotone_in_one_input .weak .first ih h1
    have h4 := yield_product_monotone_in_one_input .weak .second h2 (OrderedFieldFacts.le_trans (expTerm_nonneg hx k) ih)
    simp only [expTerm]
    exact OrderedFieldFacts.le_trans h3 h4

/-- Inside [−M, M], each term sᵏ/k! is within Mᵏ/k! of 0. -/
theorem expTerm_within {s M : α} (hs : -M ≤ s ∧ s ≤ M) (k : Nat) :
    -expTerm M k ≤ expTerm s k ∧ expTerm s k ≤ expTerm M k := by
  have hsz : size s ≤ M := by
    obtain ⟨h1, h2⟩ := hs
    by_cases hx : 0 ≤ s
    · simp only [size, hx, ↓reduceIte]; exact h2
    · simp only [size, hx, ↓reduceIte]; constructive_linarith
  have hle := expTerm_le_of_le (size_nonneg s) hsz k
  have hn := expTerm_nonneg (size_nonneg s) k
  rcases expTerm_sign s k with h | h <;> rw [h] <;> constructor <;> (first | constructive_ring | constructive_linarith)

/-- **Terms move slowly**: for s, t in [−M, M] within d, the (k+1)-th terms are within d · Mᵏ/k!. -/
theorem expTerm_succ_close {s t M d : α} (hs : -M ≤ s ∧ s ≤ M) (ht : -M ≤ t ∧ t ≤ M)
    (hd : -d ≤ s - t ∧ s - t ≤ d) :
    ∀ k, -(d * expTerm M k) ≤ expTerm s (k + 1) - expTerm t (k + 1) ∧
      expTerm s (k + 1) - expTerm t (k + 1) ≤ d * expTerm M k
  | 0 => by
    have e : ∀ x : α, expTerm x 1 = x := by
      intro x
      have h : (((0:Nat):α) + 1)⁻¹ = 1 := by
        rw [Semiring.natCast_zero, OrderedFieldFacts.zero_add, OrderedFieldFacts.inv_one]
      show 1 * (x * (((0:Nat):α) + 1)⁻¹) = x
      rw [h]; (first | constructive_ring | constructive_linarith)
    rw [e, e]; simp only [expTerm]; constructor <;> (first | constructive_ring | constructive_linarith)
  | k + 1 => by
    have hM : 0 ≤ M := by (first | constructive_ring | constructive_linarith)
    have ih := expTerm_succ_close hs ht hd k
    have a := mul_within ih hs
    have b := mul_within (expTerm_within ht (k + 1)) hd
    have hk : (0 : α) < ((k + 1 : Nat) : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k + 1); (first | constructive_ring | constructive_linarith)
    have hw := inv_nonneg_of_pos hk
    have hwk : (((k + 1 : Nat) : α) + 1) * (((k + 1 : Nat) : α) + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by (first | constructive_ring | constructive_linarith))
    have hk' : (0 : α) < (k : α) + 1 := by have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); (first | constructive_ring | constructive_linarith)
    have hwk' : ((k : α) + 1) * ((k : α) + 1)⁻¹ = 1 := yield_equal_one_from_product_with_inverse .second _ (by (first | constructive_ring | constructive_linarith))
    -- Mᵏ/k! · M = (k + 1) · Mᵏ⁺¹/(k + 1)!
    have hstep : expTerm M k * M = ((k : α) + 1) * expTerm M (k + 1) := by
      simp only [expTerm]
      have : ((k : α) + 1) * (expTerm M k * (M * ((k : α) + 1)⁻¹)) =
        expTerm M k * M * (((k : α) + 1) * ((k : α) + 1)⁻¹) := by (first | constructive_ring | constructive_linarith)
      rw [this, hwk']; (first | constructive_ring | constructive_linarith)
    have hcast : ((k + 1 : Nat) : α) = (k : α) + 1 := by rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    -- the difference of the next terms is (the difference times s plus t's term times s − t) / (k + 2)
    have hid : expTerm s (k + 1 + 1) - expTerm t (k + 1 + 1) =
        ((expTerm s (k + 1) - expTerm t (k + 1)) * s + expTerm t (k + 1) * (s - t)) *
          (((k + 1 : Nat) : α) + 1)⁻¹ := by
      simp only [expTerm]; (first | constructive_ring | constructive_linarith)
    have hS : -((((k + 1 : Nat) : α) + 1) * (d * expTerm M (k + 1))) ≤
          (expTerm s (k + 1) - expTerm t (k + 1)) * s + expTerm t (k + 1) * (s - t) ∧
        (expTerm s (k + 1) - expTerm t (k + 1)) * s + expTerm t (k + 1) * (s - t) ≤
          (((k + 1 : Nat) : α) + 1) * (d * expTerm M (k + 1)) := by
      have e : (((k + 1 : Nat) : α) + 1) * (d * expTerm M (k + 1)) =
          d * expTerm M k * M + expTerm M (k + 1) * d := by
        rw [hcast]; have := congrArg (fun z => d * z) hstep; (first | constructive_ring | constructive_linarith)
      rw [e]; constructor <;> (first | constructive_ring | constructive_linarith)
    have m1 := yield_product_monotone_in_one_input .weak .first hS.1 hw
    have m2 := yield_product_monotone_in_one_input .weak .first hS.2 hw
    simp only [Strictness.bound, ProductInput.withFactor] at m1 m2
    have e2 : (((k + 1 : Nat) : α) + 1) * (d * expTerm M (k + 1)) * (((k + 1 : Nat) : α) + 1)⁻¹ =
        d * expTerm M (k + 1) := by
      have : (((k + 1 : Nat) : α) + 1) * (d * expTerm M (k + 1)) * (((k + 1 : Nat) : α) + 1)⁻¹ =
        d * expTerm M (k + 1) * ((((k + 1 : Nat) : α) + 1) * (((k + 1 : Nat) : α) + 1)⁻¹) := by (first | constructive_ring | constructive_linarith)
      rw [this, hwk]; (first | constructive_ring | constructive_linarith)
    rw [hid]
    constructor
    · have := m1; rw [show -((((k + 1 : Nat) : α) + 1) * (d * expTerm M (k + 1))) *
        (((k + 1 : Nat) : α) + 1)⁻¹ = -((((k + 1 : Nat) : α) + 1) * (d * expTerm M (k + 1)) *
        (((k + 1 : Nat) : α) + 1)⁻¹) by (first | constructive_ring | constructive_linarith), e2] at this; exact this
    · rw [← e2]; exact m2

end Generic

end Moves.Limits.SeriesProduct
