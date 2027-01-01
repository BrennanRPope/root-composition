/-
  Sets from the operation (page 7.1.5.1, Dec 4, 2026)
  ================================

  Core Lean 4.37 only (no mathlib), no `sorry`. Builds on 7.1.5 (`These`, `TheseK`, `Iso`,
  `allThese`). Unions and the two misses are in the companion file Lean_7_1_5_1__UnionsOnDials.lean; infinite sizes
  counted and the tensor product's size stay in lean-library-mathlib/FusedAlgebra/Topics/SetsFromOperation.lean.

    1. Tagged picks: every value of A ◯ₖ B listed from lists of K, A and B, with length a ◯[k] b,
       complete, and with no repeats when the inputs have none: the count of a finite set.
    2. The Cartesian product is the operation's cross term: dial 1 minus dial 0.
    3. Units: K × (A ◯ₖ B) ≅ (K×A) ◯₁ (K×B), so dial k on sets is dial 1 on sets copied k times.
    4. Power sets: subsets of A + B are pairs of subsets, and nonempty-subset counts 2ⁿ − 1 combine by ◯.
       n single items compose to 2ⁿ − 1, the nonempty corners of the n-cube.
    5. Division: a ◯ x = c has a whole-number answer exactly when 1 + a divides 1 + c, and then one
       answer; on sets it is grouping the pointed pairs by a shared property, each group a copy of 1 + A.
-/
import FusedAlgebra.Topics.Lean_7_1_5__CategoryTheory
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

namespace SetsFromOperation
open CircleOp CategoryTheory

open scoped CircleOp

set_option linter.unusedSectionVars false

variable {κ α β : Type}

/-! ## 1. Tagged picks and their count -/

/-- The pairs `(a, b)` of two lists, each with every tag. -/
def bothKL (lk : List κ) : List α → List β → List (TheseK κ α β)
  | [], _ => []
  | a :: as, bs => (lk.flatMap fun c => bs.map (TheseK.both c a)) ++ bothKL lk as bs

/-- Every value of A ◯ₖ B, listed from lists of the tags, of A and of B. -/
def allTheseK (lk : List κ) (la : List α) (lb : List β) : List (TheseK κ α β) :=
  la.map TheseK.this ++ lb.map TheseK.that ++ bothKL lk la lb

theorem flatMap_map_length (lk : List κ) (lb : List β) (f : κ → β → TheseK κ α β) :
    (lk.flatMap fun c => lb.map (f c)).length = lk.length * lb.length := by
  induction lk with
  | nil => simp
  | cons c cs ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; constructive_linarith

theorem bothKL_length (lk : List κ) (la : List α) (lb : List β) :
    (bothKL lk la lb).length = lk.length * la.length * lb.length := by
  induction la with
  | nil => simp [bothKL]
  | cons a as ih =>
    simp only [bothKL, List.length_append, ih, flatMap_map_length, List.length_cons]
    rw [Nat.mul_succ, Nat.add_mul]; constructive_linarith

/-- **The count with k tags:** |A ◯ₖ B| = a ◯[k] b. -/
theorem allTheseK_length (lk : List κ) (la : List α) (lb : List β) :
    (allTheseK lk la lb).length = la.length ◯[lk.length] lb.length := by
  simp [allTheseK, bothKL_length, circK_eq_add_add_mul]; constructive_linarith

/-- **Complete:** every value whose parts are listed is listed. -/
theorem allTheseK_complete (lk : List κ) (la : List α) (lb : List β) (t : TheseK κ α β)
    (hk : ∀ c, c ∈ lk) (ha : ∀ a, a ∈ la) (hb : ∀ b, b ∈ lb) : t ∈ allTheseK lk la lb := by
  rcases t with a | b | ⟨c, a, b⟩
  · simp [allTheseK, ha a]
  · simp [allTheseK, hb b]
  · simp only [allTheseK, List.mem_append]
    right
    have hmem : ∀ (l : List α), a ∈ l → TheseK.both c a b ∈ bothKL lk l lb := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons x xs ih =>
        simp only [bothKL, List.mem_append, List.mem_flatMap, List.mem_map]
        rcases List.mem_cons.mp hl with rfl | h
        · exact Or.inl ⟨c, hk c, b, hb b, rfl⟩
        · exact Or.inr (ih h)
    exact hmem la (ha a)

theorem mem_bothKL {lk : List κ} {la : List α} {lb : List β} {t : TheseK κ α β}
    (h : t ∈ bothKL lk la lb) : ∃ c a b, t = TheseK.both c a b ∧ c ∈ lk ∧ a ∈ la ∧ b ∈ lb := by
  induction la with
  | nil => simp [bothKL] at h
  | cons x xs ih =>
    simp only [bothKL, List.mem_append, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨c, hc, b, hb, rfl⟩ | h
    · exact ⟨c, x, b, rfl, hc, List.mem_cons_self .., hb⟩
    · obtain ⟨c, a, b, rfl, hc, ha, hb⟩ := ih h
      exact ⟨c, a, b, rfl, hc, List.mem_cons_of_mem _ ha, hb⟩

theorem nodup_map_of_inj {γ δ : Type} {f : γ → δ} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List γ}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hf h.2⟩
    intro hm
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
    exact h.1 (hf _ _ hxy ▸ hy)

/-- The pairs of one `a` with every tag and every `b`, without repeats. -/
theorem nodup_row (a : α) (lb : List β) (hb : lb.Nodup) :
    ∀ {lk : List κ}, lk.Nodup → (lk.flatMap fun c => lb.map (TheseK.both c a)).Nodup
  | [], _ => by simp
  | c :: cs, hk => by
    rw [List.nodup_cons] at hk
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun x y h => by cases h; rfl) hb, nodup_row a lb hb hk.2, ?_⟩
    intro t ht t' ht' heq
    subst heq
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ht
    obtain ⟨c', hc', b', -, h⟩ := by simpa only [List.mem_flatMap, List.mem_map] using ht'
    cases h
    exact hk.1 hc'

theorem nodup_bothKL {lk : List κ} {la : List α} {lb : List β}
    (hk : lk.Nodup) (ha : la.Nodup) (hb : lb.Nodup) : (bothKL lk la lb).Nodup := by
  induction la with
  | nil => simp [bothKL]
  | cons x xs ih =>
    rw [List.nodup_cons] at ha
    simp only [bothKL]
    rw [List.nodup_append]
    refine ⟨nodup_row x lb hb hk, ih ha.2, ?_⟩
    intro t ht t' ht' heq
    subst heq
    obtain ⟨c, a, b, rfl, -, ha', -⟩ := mem_bothKL ht'
    obtain ⟨_, _, _, _, h⟩ := by simpa only [List.mem_flatMap, List.mem_map] using ht
    cases h
    exact ha.1 ha'

/-- **No repeats:** listed from lists with no repeats, every value appears once, so the length is
the size of the finite set A ◯ₖ B. -/
theorem allTheseK_nodup {lk : List κ} {la : List α} {lb : List β}
    (hk : lk.Nodup) (ha : la.Nodup) (hb : lb.Nodup) : (allTheseK lk la lb).Nodup := by
  unfold allTheseK
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_map_of_inj (fun a a' h => by cases h; rfl) ha,
    nodup_map_of_inj (fun b b' h => by cases h; rfl) hb, ?_⟩, nodup_bothKL hk ha hb, ?_⟩
  · intro x hx y hy hxy; subst hxy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, h⟩ := List.mem_map.mp hy
    cases h
  · intro x hx y hy hxy; subst hxy
    obtain ⟨c, a, b, rfl, -⟩ := mem_bothKL hy
    rcases List.mem_append.mp hx with hx | hx <;> obtain ⟨_, _, h⟩ := List.mem_map.mp hx <;> cases h

/-! ## 2. The Cartesian product is the cross term -/

/-- **Dial 1 minus dial 0 is the product:** the `both` part of A ◯ B has length |A|·|B|, and that is
a ◯ b − (a + b). -/
theorem product_is_dial_gap (la : List α) (lb : List β) :
    (bothL la lb).length = (la.length ◯[1] lb.length) - (la.length ◯[0] lb.length) := by
  rw [bothL_length]; simp only [circK_eq_add_add_mul, Nat.one_mul, Nat.zero_mul, Nat.add_zero]; constructive_linarith

/-! ## 3. Units: dial k is dial 1 on copied sets -/

def unitsTo : κ × TheseK κ α β → These (κ × α) (κ × β)
  | (c, .this a) => .this (c, a)
  | (c, .that b) => .that (c, b)
  | (c, .both c' a b) => .both (c, a) (c', b)

def unitsInv : These (κ × α) (κ × β) → κ × TheseK κ α β
  | .this (c, a) => (c, .this a)
  | .that (c, b) => (c, .that b)
  | .both (c, a) (c', b) => (c, .both c' a b)

/-- **Units on sets:** K × (A ◯ₖ B) ≅ (K×A) ◯ (K×B). The count is `circK_scale`. -/
def unitsIso : Iso (κ × TheseK κ α β) (These (κ × α) (κ × β)) where
  to := unitsTo
  inv := unitsInv
  left := by intro x; rcases x with ⟨c, a | b | ⟨c', a, b⟩⟩ <;> rfl
  right := by intro y; rcases y with ⟨c, a⟩ | ⟨c, b⟩ | ⟨⟨c, a⟩, ⟨c', b⟩⟩ <;> rfl

/-! ## 4. Power sets: the lift from dial 0 to dial 1 -/

def powTo (s : Sum α β → Bool) : (α → Bool) × (β → Bool) := (fun a => s (.inl a), fun b => s (.inr b))

def powInv (p : (α → Bool) × (β → Bool)) : Sum α β → Bool
  | .inl a => p.1 a
  | .inr b => p.2 b

/-- **Subsets of A + B are pairs of subsets** (subsets as yes/no functions). -/
def powIso : Iso (Sum α β → Bool) ((α → Bool) × (β → Bool)) where
  to := powTo
  inv := powInv
  left := by intro s; funext x; cases x <;> rfl
  right := by intro p; rfl

/-- **Nonempty subsets combine by ◯:** (2^(a+b) − 1) = (2^a − 1) ◯ (2^b − 1). -/
theorem nonempty_subsets (a b : Nat) : 2 ^ (a + b) - 1 = (2 ^ a - 1) ◯ (2 ^ b - 1) := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hl := circ_add_one (2 ^ a - 1) (2 ^ b - 1)
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, ← Nat.pow_add] at hl
  constructive_linarith

/-- **n single items compose to 2ⁿ − 1**, the nonempty corners of the n-cube. -/
theorem ones_compose (n : Nat) : (List.replicate n (1 : Nat)).foldr circ 0 = 2 ^ n - 1 := by
  have e : (List.replicate n (1 : Nat)).foldr circ 0 = mpow 1 n := by
    rw [← wpow_one, ← aggregate_replicate_eq_wpow, show circ = circK (1 : Nat) from funext fun a => funext fun b => (circK_one a b).symm]; rfl
  have s : 1 + mpow 1 n = 2 ^ n := slope_of_circ_power_equal_power_of_slope 1 n
  rw [e, ← s, Nat.add_sub_cancel_left]

/-! ## 5. Division: undoing the operation is grouping by a shared property -/

/-- **The undo at dial 1:** a ◯ x = c exactly when (1 + a)(1 + x) = 1 + c. -/
theorem undo_iff (a x c : Nat) : a ◯ x = c ↔ (a + 1) * (x + 1) = c + 1 := by
  rw [← circ_add_one]; exact Nat.add_right_cancel_iff.symm

/-- **The undo exists exactly when the groups come out even:** some x has a ◯ x = c iff 1 + a divides
1 + c. -/
theorem undo_exists_iff (a c : Nat) : (∃ x, a ◯ x = c) ↔ (a + 1) ∣ (c + 1) := by
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x + 1, ((undo_iff a x c).mp hx).symm⟩
  · rintro ⟨m, hm⟩
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    refine ⟨m - 1, (undo_iff a (m - 1) c).mpr ?_⟩
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]; exact hm.symm

/-- The undo is unique: one definite answer, no choice. -/
theorem undo_unique (a x y : Nat) (h : a ◯ x = a ◯ y) : x = y := by
  have h1 := (undo_iff a x _).mp rfl
  rw [h] at h1
  have h2 := (undo_iff a y _).mp rfl
  have : (a + 1) * (x + 1) = (a + 1) * (y + 1) := h1.trans h2.symm
  have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a) this
  constructive_linarith

/-- **A miss, kept:** 1 ◯ x = 2 has no whole-number answer (2 does not divide 3): grouping three
pointed picks into pairs leaves one over. -/
theorem undo_miss : ¬ ∃ x : Nat, (1 : Nat) ◯ x = 2 := by
  rw [undo_exists_iff]; decide

/-- The undo with dial k: 1 + k·c = (1 + k·a)(1 + k·x) when c = a ◯[k] x. -/
theorem undoK (k a x : Nat) : 1 + k * (a ◯[k] x) = (1 + k * a) * (1 + k * x) := slope_of_circK_equal_product_of_slopes k a x

/-- **Division on sets.** In (1 + A) × (1 + X), the shared property "same second part" groups the
pairs; each group is a copy of 1 + A (`fibre`), and the groups are labelled by 1 + X (`label`). So
the pointed picks of A ◯ X, grouped by what was picked from X, divide by 1 + A with quotient 1 + X. -/
def label (p : Option α × Option β) : Option β := p.2

/-- The group with label `y` is a copy of 1 + A. -/
def fibre (y : Option β) : Iso (Option α) { p : Option α × Option β // label p = y } where
  to := fun a => ⟨(a, y), rfl⟩
  inv := fun p => p.1.1
  left := by intro a; rfl
  right := by rintro ⟨⟨a, y'⟩, h⟩; cases h; rfl

/-- Through 7.1.5's lift, every pointed pick of A ◯ X has a label in 1 + X: the property it carries. -/
def pickLabel (t : Option (These α β)) : Option β := label (toPair t)

theorem pickLabel_both (a : α) (b : β) : pickLabel (some (These.both a b)) = some b := rfl
theorem pickLabel_this (a : α) : pickLabel (some (These.this a) : Option (These α β)) = none := rfl

/-! ## 6. From counts to signed numbers and fractions (axiom 1 on counts, Dec 14, 2026)

  Axiom 1 is stated on counts: finite collections (1a), combined by picking from one or the other (1b) or from
  both, in one of k kinds (1c); `allTheseK_length` gives the count a ◯[k] b. These show the same rule carries over to
  differences of counts and to fractions with nothing new assumed: casting counts to integers, and integers to
  fractions, keeps the operation, and a fractional dial p/q is a count with a unit of q. Known math (casts are ring
  maps); the reading as axiom 1's bridge is ours. -/

/-- **Counts to integers keep the operation:** the count a ◯[k] b, read as an integer, is the operation on integers. -/
theorem circK_natCast_int (k a b : Nat) :
    ((circK k a b : Nat) : Int) = circK (k : Int) (a : Int) (b : Int) := by
  simp only [circK, Int.natCast_add, Int.natCast_mul]

/-- **Integers to fractions keep the operation.** -/
theorem circK_intCast_rat (k a b : Int) :
    ((circK k a b : Int) : Moves.Fraction) = circK (k : Moves.Fraction) (a : Moves.Fraction) (b : Moves.Fraction) := by
  simp only [circK, OrderedFieldFacts.intCast_add, OrderedFieldFacts.intCast_mul]

/-- **A fractional dial is a count with a unit:** q·(a ◯[p/q] b) = q·a + q·b + p·a·b, the picks of A and of B each
    counted q times and the one-of-each picks in p kinds. -/
theorem fraction_dial_is_count (p q a b : Nat) (hq : q ≠ 0) :
    (q : Moves.Fraction) * circK ((p : Moves.Fraction) / q) a b = ((q * a + q * b + p * a * b : Nat) : Moves.Fraction) := by
  have hq' : (q : Moves.Fraction) ≠ 0 := OrderedFieldFacts.natCast_ne_zero hq
  simp only [circK, OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_mul]
  constructive_arith

end SetsFromOperation
