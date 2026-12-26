/-
  4.4.20 The grown helix: what the operation says about an arrow of time, proved
  ========================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_20__grown-helix/README.md and its
  checks.py, which checked these on numbers first. Core Lean 4.37.0-rc1 only (no mathlib),
  no `sorry`. Imports Base only.

  The operation is a ∘ₖ b = a + b + k·ab (CircleOp.circK). "Undo" of a means any a' with
  a ∘ₖ a' = 0; it exists away from the wall and is unique (2 below).

  What is proved here (the page's H labels in brackets):

    1. Undoing respects the operation: the undo of a ∘ b is (undo a) ∘ (undo b), on any
       commutative ring and any dial [H1, one dial].
    2. The undo, when it exists, is unique.
    3. Reverse a log and undo every entry, and you get a log that folds to the undo of
       the original, in any semiring, so for the lifts of matrices too, where order
       matters [H1, matrices]. Textbook ("shoes and socks"); kept because the arrow
       question rests on it.
    4. Turning carries no arrow: for turns by rational fractions of a full turn
       (Fin n under addition), any set of turns that is closed under composition
       contains an undo of each of its turns [H3].
    5. The self-writing log of try 9, in its undo-free form
         L_i(t+1) ∘ L_i(t−1) = L_{i−1}(t) ∘ L_{i+1}(t),
       is its own mirror: the same equation holds with t+1 and t−1 swapped, and from
       two consecutive rows the row before is fixed exactly [H10, reversible].
    6. Light cone: any write rule that builds a cell from its two neighbours and its own
       entry one row back spreads a change at most one cell per row [H10, the bound].
       This holds for every such rule, the operation's or not.
    7. Every L_i(t) = f(i − t) ∘ g(i + t) is a solution: one signal moving left and one
       moving right, each at exactly one cell per row [H11, the "if" half].

  What is not proved here, and why:
    - That those are all the solutions (the discrete d'Alembert converse): it splits the
      grid into two parity classes and needs more bookkeeping; checked on numbers.
    - That a change reaches the cone's edge (the cone is exact, not only a bound): the
      bound in 6 is the only half proved.
    - The climb's arrow [H4] needs real logarithms (climb = ln|m|); the order fact it
      reduces to, "c ≥ 0 and −c ≥ 0 force c = 0", is one line and not restated.
    - Nothing here says which way is the future. That is the point: the extra bit
      of the page's try 4 is not in the axioms.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts

namespace GrownHelix

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

section Law
variable {R : Type} [CommSemiring R]

-- `zero_circK` (composing 0 with a gives a, on any dial): same statement as `Moves.Borrowed.zero_compose`,
-- kept there (one proof per fact, Dec 26, 2026).

/-- 1. Undoing respects the operation: if a' undoes a and b' undoes b, then a' ∘ b' undoes a ∘ b. -/
theorem undo_comp (k a a' b b' : R) (ha : circK k a a' = 0) (hb : circK k b b' = 0) :
    circK k (circK k a b) (circK k a' b') = 0 := by
  rw [circK_assoc, ← circK_assoc k b a' b', circK_comm k b a', circK_assoc k a' b b', hb,
    circK_zero, ha]

/-- 2. The undo is unique: two undos of the same element are equal. -/
theorem undo_unique (k a a' a'' : R) (h1 : circK k a a' = 0) (h2 : circK k a a'' = 0) :
    a' = a'' := by
  have : circK k (circK k a' a) a'' = a' := by
    rw [circK_assoc, h2, circK_zero]
  rw [← this, circK_comm k a' a, h1, Moves.Borrowed.zero_compose]

/-- 5a. The self-writing rule in undo-free form, at one cell:
    `next ∘ prev = left ∘ right`. -/
def writes (k next prev left right : R) : Prop := circK k next prev = circK k left right

/-- 5. The rule is its own mirror: swapping the row after and the row before gives the same
    rule. So a log of this rule read backward is a log of the same rule. -/
theorem writes_mirror (k next prev left right : R) :
    writes k next prev left right ↔ writes k prev next left right := by
  unfold writes; rw [circK_comm k next prev]

/-- 5b. From two consecutive rows the row before is fixed: if the next entry has an undo,
    two candidates for the previous entry that both obey the rule are equal. -/
theorem writes_prev_unique (k next next' p q left right : R) (hn : circK k next next' = 0)
    (hp : writes k next p left right) (hq : writes k next q left right) : p = q := by
  unfold writes at hp hq
  have e : ∀ x, circK k next' (circK k next x) = x := fun x => by
    rw [← circK_assoc, circK_comm k next' next, hn, Moves.Borrowed.zero_compose]
  rw [← e p, ← e q, hp, hq]

/-- 7. Every `f(i − t) ∘ g(i + t)` solves the self-writing rule: one signal running each way
    at exactly one cell per row. -/
theorem waves_solve (k : R) (f g : Int → R) (i t : Int) :
    writes k (circK k (f (i - (t + 1))) (g (i + (t + 1))))
             (circK k (f (i - (t - 1))) (g (i + (t - 1))))
             (circK k (f ((i - 1) - t)) (g ((i - 1) + t)))
             (circK k (f ((i + 1) - t)) (g ((i + 1) + t))) := by
  unfold writes
  have e1 : (i - 1) - t = i - (t + 1) := by constructive_linarith
  have e2 : (i - 1) + t = i + (t - 1) := by constructive_linarith
  have e3 : (i + 1) - t = i - (t - 1) := by constructive_linarith
  have e4 : (i + 1) + t = i + (t + 1) := by constructive_linarith
  rw [e1, e2, e3, e4]
  -- both sides are the law of the same four entries, in different orders
  generalize f (i - (t + 1)) = A; generalize g (i + (t + 1)) = B
  generalize f (i - (t - 1)) = C; generalize g (i + (t - 1)) = D
  rw [circK_assoc, circK_assoc, ← circK_assoc k B C D, circK_comm k B C, circK_assoc k C B D,
    circK_comm k B D, ← circK_assoc k C D B, circK_comm k C D, circK_assoc]

end Law

/-! ## 3. A reversed log of undos folds to the undo (any semiring, so matrices too) -/

section Reverse
variable {M : Type} [Semiring M]

/-- Fold a log of steps by multiplication (for the operation, these are the lifts 1 + k·a). -/
def fold : List M → M
  | [] => 1
  | x :: xs => x * fold xs

/-- The fold is the aggregate of its links under multiplying, in an order that counts (page 9.2.5.9). -/
theorem fold_eq_aggregate (l : List M) : fold l = (Chain.mk (· * ·) 1 l).aggregate :=
  (Moves.list_fold_eq_aggregate_of_any_operation (op := fun a b : M => a * b) (e := 1) fold (fun x => x) rfl (fun _ _ => rfl) l).trans (by rw [List.map_id'])

theorem fold_append (l r : List M) : fold (l ++ r) = fold l * fold r := by
  simp only [fold_eq_aggregate]; exact foldr_append_of_assoc (· * ·) 1 Semiring.mul_assoc Semiring.one_mul l r

/-- 3. Reverse a log and undo every entry: the result undoes the original fold, from both
    sides. Each step is a pair (step, its two-sided undo). -/
theorem fold_reverse_undo (l : List (M × M)) (h : ∀ p ∈ l, p.1 * p.2 = 1 ∧ p.2 * p.1 = 1) :
    fold (l.map Prod.fst) * fold ((l.reverse).map Prod.snd) = 1 ∧
    fold ((l.reverse).map Prod.snd) * fold (l.map Prod.fst) = 1 := by
  induction l with
  | nil => simp [fold, Semiring.one_mul]
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self ..)
    have ih := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.map_nil, fold_append, fold]
    rw [Semiring.mul_one]
    constructor
    · rw [Semiring.mul_assoc, ← Semiring.mul_assoc (fold (List.map Prod.fst ps)), ih.1,
        Semiring.one_mul, hp.1]
    · rw [Semiring.mul_assoc, ← Semiring.mul_assoc p.2, hp.2, Semiring.one_mul, ih.2]

end Reverse

/-! ## 4. Turning carries no arrow -/

/-- `m + 1` copies of a turn x, composed. -/
def copies {n : Nat} (x : Fin n) : Nat → Fin n
  | 0 => x
  | m + 1 => x + copies x m

/-- `copies` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem copies_eq_aggregate {n : Nat} [NeZero n] (x : Fin n) (m : Nat) :
    copies x m = (CircleOp.chain 0 ((List.range (m + 1)).map fun _ => x)).aggregate :=
  Moves.running_sum_eq_aggregate (fun | 0 => 0 | i + 1 => copies x i) _ rfl
    (fun | 0 => (Fin.zero_add x).symm | _ + 1 => Lean.Grind.Semiring.add_comm _ _) (m + 1)

theorem copies_val {n : Nat} (x : Fin n) (m : Nat) : (copies x m).val = ((m + 1) * x.val) % n := by
  induction m with
  | zero => simp [copies, Nat.mod_eq_of_lt x.isLt]
  | succ m ih =>
    simp only [copies, Fin.val_add, ih]
    rw [Nat.add_mod_mod]
    congr 1
    rw [Nat.add_mul (m + 1) 1, Nat.add_mul m 1]
    constructive_linarith

theorem copies_mem {n : Nat} (S : Fin n → Prop) (hS : ∀ a b, S a → S b → S (a + b)) (x : Fin n)
    (hx : S x) (m : Nat) : S (copies x m) := by
  induction m with
  | zero => exact hx
  | succ m ih => exact hS _ _ hx ih

/-- 4. On turns by fractions of a full turn (Fin n), a set of turns closed under composition
    contains an undo of each of its turns. So no rule on the turning alone can say "forward
    only": whatever it allows, it allows backward too. -/
theorem turn_rule_contains_undo {n : Nat} (S : Fin n → Prop) (hS : ∀ a b, S a → S b → S (a + b))
    (x : Fin n) (hx : S x) : ∃ y, S y ∧ (x + y).val = 0 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  refine ⟨copies x (n - 1 - 1), ?_, ?_⟩
  · cases h : n - 1 with
    | zero =>
      -- n = 1: there is only one turn, x itself
      have : n = 1 := by constructive_linarith
      subst this
      have : copies x (1 - 1 - 1) = x := by simp [copies]
      rw [this]; exact hx
    | succ m => exact copies_mem S hS x hx _
  · rw [Fin.val_add, copies_val]
    by_cases h1 : n = 1
    · subst h1; simp
    · have e : n - 1 - 1 + 1 = n - 1 := by constructive_linarith_cases
      rw [e, Nat.add_mod_mod]
      have : x.val + (n - 1) * x.val = n * x.val := by
        cases n with
        | zero => constructive_linarith
        | succ n' => simp [Nat.succ_mul, Nat.add_comm]
      rw [this, Nat.mul_mod_right]

/-! ## 6. The light cone of a local write rule -/

/-- A log on an infinite row of cells, written by a rule `F` from the two neighbours'
    latest entries and the cell's own entry one row back. Rows 0 and 1 are given. -/
def run {α : Type} (F : α → α → α → α) (r0 r1 : Int → α) : Nat → Int → α
  | 0 => r0
  | 1 => r1
  | n + 2 => fun i => F (run F r0 r1 (n + 1) (i - 1)) (run F r0 r1 (n + 1) (i + 1)) (run F r0 r1 n i)

/-- 6. Light cone: two logs whose first two rows differ at most at cell j agree, at row n,
    on every cell more than n cells from j. A change spreads at most one cell per row, for
    any rule of this local shape. -/
theorem light_cone {α : Type} (F : α → α → α → α) (r0 r1 s0 s1 : Int → α) (j : Int)
    (h0 : ∀ i, i ≠ j → r0 i = s0 i) (h1 : ∀ i, i ≠ j → r1 i = s1 i) :
    ∀ n : Nat, ∀ i : Int, (i - j > n ∨ j - i > n) → run F r0 r1 n i = run F s0 s1 n i := by
  intro n
  induction n using WholeNumberFacts.strong_induction with
  | _ n ih =>
    match n, ih with
    | 0, _ => intro i hi; exact h0 i (by constructive_linarith_cases)
    | 1, _ => intro i hi; exact h1 i (by constructive_linarith_cases)
    | m + 2, ih =>
      intro i hi
      simp only [run]
      rw [ih (m + 1) (by constructive_linarith) (i - 1) (by constructive_linarith_cases), ih (m + 1) (by constructive_linarith) (i + 1) (by constructive_linarith_cases),
        ih m (by constructive_linarith) i (by constructive_linarith_cases)]

end GrownHelix
