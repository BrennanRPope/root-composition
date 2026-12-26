/-
  Properties first, and Russell's paradox in an append-only log (page 7.1.5.1.1, Dec 4, 2026)
  ===========================================================================================

  Core Lean 4.37 only (no mathlib), no `sorry`.

  A log is a list of entries, written one after another and never changed. Entry `j` is a
  property (a yes or no test). The one rule: a property may only be tested on entries already
  written, so `i` is a member of entry `j` exactly when `i < j` and entry `j`'s test says yes.

    1. No entry is a member of itself, and membership runs down the log, so it is well founded.
    2. Russell's paradox does not arise: Russell's property "not a member of itself", written as
       entry `n`, collects every earlier entry and is not a member of itself, with no contradiction.
       Without the rule (a test may look at any entry, itself included), Russell's entry cannot
       exist: the diagonal argument.
    3. There is no entry of everything.
    4. An entry's members are fixed once it is written: appending more entries changes nothing.
    5. Two entries with the same members (extensionally equal) can sit at different places in the
       log (intensionally different). Extensional equality is an equivalence, so sets are the
       entries divided by it; and a later copy of a set never contains the original.
    6. Relational division: dividing the product A × B by B returns A when B is not empty.

  Known: this is the iterative (cumulative) picture of sets, well-foundedness, and type-theory
  stratification (Russell 1908; Zermelo 1930; Boolos 1971); Codd's relational division (1972).
  Ours: reading the stages as the append-only log.
-/

namespace PropertiesLog

set_option linter.unusedSectionVars false

/-- A log: entry `j` is a yes-or-no test on entries. -/
abbrev Log := Nat → Nat → Bool

/-- Membership under the append-only rule: `i ∈ j` when `i` was written before `j` and `j`'s test
says yes. -/
def mem (P : Log) (i j : Nat) : Prop := i < j ∧ P j i = true

instance (P : Log) (i j : Nat) : Decidable (mem P i j) := by
  unfold mem; exact inferInstance

/-! ## 1. Nothing contains itself; membership is well founded -/

theorem mem_lt {P : Log} {i j : Nat} (h : mem P i j) : i < j := h.1

/-- No entry of a log is a member of itself: members come strictly earlier. -/
theorem not_mem_self (P : Log) (j : Nat) : ¬ mem P j j := fun h => Nat.lt_irrefl j h.1

theorem no_two_cycle (P : Log) (i j : Nat) : ¬ (mem P i j ∧ mem P j i) :=
  fun ⟨h1, h2⟩ => Nat.lt_asymm h1.1 h2.1

/-- **Membership is well founded:** every chain `… ∈ x₂ ∈ x₁ ∈ x₀` stops. -/
theorem mem_wf (P : Log) : WellFounded (mem P) :=
  Subrelation.wf (fun h => mem_lt h) (measure id).wf

/-! ## 2. Russell's property in the log -/

/-- Entry `n` of `P` is Russell's property: it says yes to `i` when `i` is not a member of
itself. -/
def IsRussell (P : Log) (n : Nat) : Prop := ∀ i, P n i = decide (¬ mem P i i)

/-- **Russell's entry collects everything written before it.** -/
theorem russell_members (P : Log) (n : Nat) (h : IsRussell P n) (i : Nat) :
    mem P i n ↔ i < n := by
  constructor
  · exact mem_lt
  · intro hi
    refine ⟨hi, ?_⟩
    rw [h i]; simp [not_mem_self]

-- `russell_not_self` (**…and is not a member of itself, with no contradiction.**): same statement as `PropertiesLog.not_mem_self`, kept there (one proof per fact, Dec 17, 2026).

/-- A log with Russell's property at every entry exists (every test says yes), so the rule is
consistent with it. -/
def russellLog : Log := fun _ _ => true

theorem russellLog_is_russell (n : Nat) : IsRussell russellLog n := by
  intro i; simp [russellLog, not_mem_self]

/-- **Without the rule, Russell's entry cannot exist** (the diagonal argument): no test `r` says
yes to exactly the entries whose own test says no to themselves. -/
theorem naive_russell (P : Log) : ¬ ∃ r, ∀ i, P r i = !(P i i) := by
  intro ⟨r, hr⟩
  have := hr r
  cases h : P r r <;> simp [h] at this

/-! ## 3. No entry of everything -/

theorem no_universal (P : Log) : ¬ ∃ u, ∀ i, mem P i u :=
  fun ⟨u, hu⟩ => not_mem_self P u (hu u)

/-! ## 4. Members are fixed once written -/

/-- `P'` appends to `P`: the first `m` entries are unchanged. -/
def Extends (P P' : Log) (m : Nat) : Prop := ∀ j, j < m → P' j = P j

/-- **Appending changes no written entry's members.** -/
theorem members_fixed {P P' : Log} {m : Nat} (h : Extends P P' m) {j : Nat} (hj : j < m)
    (i : Nat) : mem P' i j ↔ mem P i j := by
  unfold mem; rw [h j hj]

/-! ## 5. Extensional and intensional equality -/

/-- Two entries are extensionally equal when they have the same members. -/
def Ext (P : Log) (j j' : Nat) : Prop := ∀ i, mem P i j ↔ mem P i j'

theorem ext_refl (P : Log) (j : Nat) : Ext P j j := fun _ => Iff.rfl

theorem ext_symm {P : Log} {j j' : Nat} (h : Ext P j j') : Ext P j' j := fun i => (h i).symm

theorem ext_trans {P : Log} {a b c : Nat} (h1 : Ext P a b) (h2 : Ext P b c) : Ext P a c :=
  fun i => (h1 i).trans (h2 i)

/-- **Sets are entries divided by extensional equality:** it is an equivalence relation. -/
theorem ext_equivalence (P : Log) : Equivalence (Ext P) :=
  ⟨ext_refl P, ext_symm, ext_trans⟩

/-- **Same members, different places:** in the log whose every test says no, entries 1 and 2 are
both empty, so extensionally equal, yet they are different entries. -/
theorem ext_not_place : ∃ (P : Log) (j j' : Nat), j ≠ j' ∧ Ext P j j' :=
  ⟨fun _ _ => false, 1, 2, by decide, fun i => by simp [mem]⟩

/-- **A later copy never contains the original.** -/
theorem copy_not_contains {P : Log} {j j' : Nat} (h : Ext P j j') : ¬ mem P j j' :=
  fun hm => not_mem_self P j ((h j).mpr hm)

/-! ## 6. Relational division -/

section Division

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- The product of two lists, as a relation. -/
def prodL (A : List α) (B : List β) : List (α × β) := A.flatMap (fun a => B.map (fun b => (a, b)))

omit [DecidableEq α] [DecidableEq β] in
theorem mem_prodL (A : List α) (B : List β) (a : α) (b : β) :
    (a, b) ∈ prodL A B ↔ a ∈ A ∧ b ∈ B := by
  simp [prodL]

/-- Codd's division `R ÷ S`: the first parts `a` that are paired in `R` with every `b` in `S`. -/
def divide (R : List (α × β)) (S : List β) : List α :=
  (R.map Prod.fst).filter (fun a => S.all (fun b => decide ((a, b) ∈ R)))

/-- **Dividing a product by a nonempty factor returns the other factor.** -/
theorem divide_prod (A : List α) (B : List β) (hB : B ≠ []) (a : α) :
    a ∈ divide (prodL A B) B ↔ a ∈ A := by
  constructor
  · intro h
    simp only [divide, List.mem_filter, List.mem_map] at h
    obtain ⟨⟨⟨a', b'⟩, hp, rfl⟩, _⟩ := h
    exact ((mem_prodL A B a' b').mp hp).1
  · intro ha
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B hB
    simp only [divide, List.mem_filter, List.mem_map, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨(a, b), (mem_prodL A B a b).mpr ⟨ha, hb⟩, rfl⟩, ?_⟩
    intro b' hb'
    exact (mem_prodL A B a b').mpr ⟨ha, hb'⟩

end Division

end PropertiesLog
