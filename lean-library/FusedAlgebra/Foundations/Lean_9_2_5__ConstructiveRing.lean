/-
  FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing: a ring prover that never uses choice (tree 9.2.5)
  ======================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md, section "Moves as programs", and docs/CHOICE-FREE.md.
  Core Lean 4 only.

  The project requires every proof to be constructive, without the axiom of choice (docs/CHOICE-FREE.md). Most of
  the library's ring arithmetic is done by `grind`, and every `grind` proof
  reaches `Classical.choice` twice over: it argues by contradiction, and its ring normaliser sorts monomials with a
  well-founded recursion (`Lean.Grind.CommRing.Mon.revlexWF`), and core Lean's `WellFounded.fix` reaches choice.
  This file is a ring prover that does neither. It reads both sides of an equation into trees (`RExpr`), turns each
  tree into a list of monomials with whole-number coefficients by plain structural recursion, and checks by evaluation that the difference
  cancels to nothing. Every step is proved sound from the fields of `Lean.Grind.CommRing` alone, so a proof by
  `constructive_ring` uses only `propext`.

  The picture: write both sides out as sums of products of letters, each product with a whole-number coefficient.
  Put every product of the left side in a bag, and every product of the right side in with its sign turned over.
  A product meeting the same product in the bag adds its coefficient to it, and leaves when the coefficients
  cancel. The equation holds when the bag ends up empty.

  Credit: reflection is the standard technique behind Lean's `ring`, `grind` and `omega`, and behind the one-dial
  `circ_ac` that `constructive_ac` (section 5) replaced on Dec 18, 2026; nothing here is new as mathematics. The difference from `grind`'s normaliser is only that nothing is
  sorted and no proof argues by contradiction. Each monomial carries a whole-number coefficient, so large constants
  cost no more than small ones (until Dec 21, 2026 a numeral was kept as that many copies of 1, which made the linear
  prover run out of room on constants in the hundreds).

  Sections:
    1. Trees and what they mean.
    2. Monomials with coefficients and lists of them, each operation proved sound.
    3. The normaliser and the check, proved sound.
    4. The tactic `constructive_ring`.
    5. Grouping, order and a unit: `constructive_ac`.
    6. Linear comparisons of integers and whole numbers: `constructive_linarith`.
    7. Linear comparisons in an ordered field (the fractions, or any type with core Lean's ordered-field classes):
       the same tactic, with number denominators cleared by a step proved sound once.
-/

import Lean
import FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts

namespace Moves.ConstructiveRing

open Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 0. Ring facts

The ring and order facts the prover's proofs use, each proved without choice, live in one place,
`OrderedFieldFacts` (page 9.2.5, file `Lean_9_2_5__OrderedFieldFacts`). Kept here: the one step the field
mode of `constructive_ring` needs. -/


section Facts
universe u
variable {α : Type u} [CommRing α]

/-- An equation that holds up to a multiple of another one: if p = q and l − r = c·(p − q), then l = r. The cofactor
c is given by hand and the identity l − r = c·(p − q) is checked by `constructive_ring`. This is how a field step uses
the inverse's own law k·k⁻¹ = 1 without splitting into cases (no choice). -/
theorem eq_of_sub_eq_mul_sub {l r p q : α} (c : α) (h : p = q) (hc : l + -r = c * (p + -q)) : l = r := by
  apply OrderedFieldFacts.eq_of_sub_eq_zero
  rw [hc, h, OrderedFieldFacts.add_neg_cancel, Semiring.mul_zero]

end Facts

section RingFacts
universe u
variable {α : Type u} [Ring α]

/-- In any ring (products need not commute): if p = q and l − r = p − q, then l = r. -/
theorem eq_of_sub_eq_sub_ring {l r p q : α} (h : p = q) (hc : l + -r = p + -q) : l = r := by
  apply OrderedFieldFacts.eq_of_sub_eq_zero
  rw [hc, h, OrderedFieldFacts.add_neg_cancel]

end RingFacts

/-- The scaled closing step for whole numbers: if p = q and s·(l − r) = p − q with s ≠ 0, then l = r. -/
theorem eq_of_scaled_sub_eq_int {l r p q : Int} (s : Int) (hs : s ≠ 0) (h : p = q) (hc : s * (l + -r) = p + -q) :
    l = r := by
  have h0 : s * (l + -r) = s * 0 := by rw [hc, h, Int.add_right_neg, Int.mul_zero]
  have e := Int.eq_of_mul_eq_mul_left hs h0
  rw [← Int.sub_eq_add_neg] at e
  exact Int.eq_of_sub_eq_zero e

section FieldFacts
universe u
variable {α : Type u} [Field α]

/-- The same with a nonzero whole-number scale s on the left: if p = q and s·(l − r) = p − q with s ≠ 0, then l = r.
    The Gröbner step's certificates come scaled this way (it never divides a coefficient). -/
theorem eq_of_scaled_sub_eq {l r p q : α} (s : α) (hs : s ≠ 0) (h : p = q) (hc : s * (l + -r) = p + -q) : l = r := by
  apply eq_of_sub_eq_mul_sub s⁻¹ h
  rw [← hc, ← OrderedFieldFacts.mul_assoc, OrderedFieldFacts.inv_mul_cancel s hs, OrderedFieldFacts.one_mul]

end FieldFacts

/-! ## 1. Trees and what they mean -/

/-- An expression in a commutative ring: numbered atoms, numerals, +, ×, −, minus and powers by a numeral. -/
inductive RExpr where
  | atom : Nat → RExpr
  | num : Nat → RExpr
  | add : RExpr → RExpr → RExpr
  | mul : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | sub : RExpr → RExpr → RExpr
  | pow : RExpr → Nat → RExpr
  deriving Repr, Inhabited

section Denote
universe u
variable {α : Type u} [CommRing α]

/-- What a tree means, with atom i read as `ρ i`. -/
def RExpr.denote (ρ : Nat → α) : RExpr → α
  | .atom i => ρ i
  | .num n => OfNat.ofNat n
  | .add a b => a.denote ρ + b.denote ρ
  | .mul a b => a.denote ρ * b.denote ρ
  | .neg a => -a.denote ρ
  | .sub a b => a.denote ρ - b.denote ρ
  | .pow a n => a.denote ρ ^ n

end Denote

/-! ## 2. Monomials with whole-number coefficients, and lists of them -/

/-- A monomial: the exponent of atom 0, of atom 1, and so on (no trailing zeros arise). -/
abbrev Mon := List Nat

/-- A monomial with a whole-number coefficient (never zero in a normalised list). -/
abbrev Term := Int × Mon

/-- A sum of monomials with coefficients, each monomial at most once. -/
abbrev Poly := List Term

/-- Multiply two monomials: add the exponents place by place. -/
def Mon.mul : Mon → Mon → Mon
  | [], n => n
  | a :: m, [] => a :: m
  | a :: m, b :: n => (a + b) :: Mon.mul m n

/-- The monomial of atom i alone: i zeros, then a 1. -/
def Mon.atom : Nat → Mon
  | 0 => [1]
  | i + 1 => 0 :: Mon.atom i

/-- Multiply two monomials with coefficients: multiply the coefficients and the monomials. -/
def Term.mul : Term → Term → Term
  | (c, m), (d, n) => (c * d, Mon.mul m n)

/-- Turn the sign of the coefficient over. -/
def Term.flip : Term → Term
  | (c, m) => (-c, m)

/-- Put a monomial with its coefficient into the list: it adds to the coefficient of the same monomial if that is
    there (both leave when they cancel), else it joins the list; a zero coefficient is dropped. -/
def Poly.insert (t : Term) : Poly → Poly
  | [] => if t.1 = 0 then [] else [t]
  | h :: p => if h.2 = t.2 then (if h.1 + t.1 = 0 then p else (h.1 + t.1, h.2) :: p) else h :: Poly.insert t p

/-- Add two lists: put every term of the first into the second. -/
def Poly.add : Poly → Poly → Poly
  | [], q => q
  | t :: p, q => Poly.insert t (Poly.add p q)

/-- Turn every sign over. -/
def Poly.neg (p : Poly) : Poly := p.map Term.flip

/-- Multiply two lists term by term. -/
def Poly.mul : Poly → Poly → Poly
  | [], _ => []
  | t :: p, q => Poly.add (q.map (Term.mul t)) (Poly.mul p q)

/-- The list for the numeral n: the empty monomial with coefficient n (no terms for 0). -/
def Poly.ofNat : Nat → Poly
  | 0 => []
  | n + 1 => [(((n + 1 : Nat) : Int), [])]

/-- The bag for p to the n. -/
def Poly.pow (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | n + 1 => Poly.mul (Poly.pow p n) p

/-- Compare two monomials exponent by exponent (lexicographic order; a list ends where its exponents are all 0). The
    order only makes the normaliser fast: soundness never uses it. -/
def Mon.cmp : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: m, b :: n => if a < b then .lt else if b < a then .gt else Mon.cmp m n

/-- Merge one term `t`, followed by the rest `p` of its list, into the list `q`, both in order; `rest` merges `p` into
    what is left of `q`. Structural on `q`, so no well-founded recursion (which would bring in choice). -/
def Poly.mergeInto (t : Term) (p : Poly) (rest : Poly → Poly) : Poly → Poly
  | [] => t :: p
  | u :: q =>
    match Mon.cmp t.2 u.2 with
    | .lt => t :: rest (u :: q)
    | .gt => u :: Poly.mergeInto t p rest q
    | .eq => if t.1 + u.1 = 0 then rest q else (t.1 + u.1, t.2) :: rest q

/-- Add two ordered lists by merging them in one pass (equal monomials add their coefficients, and leave when these
    cancel). On ordered lists this is linear in their lengths, where `Poly.add` puts each term in one at a time. -/
def Poly.merge : Poly → Poly → Poly
  | [], q => q
  | t :: p, q => Poly.mergeInto t p (Poly.merge p) q

/-- Multiply two ordered lists: each term of the first times the second (still in order, since the order respects
    products), merged into the rest. -/
def Poly.mulM : Poly → Poly → Poly
  | [], _ => []
  | t :: p, q => Poly.merge (q.map (Term.mul t)) (Poly.mulM p q)

/-- p to the n, by merging products. -/
def Poly.powM (p : Poly) : Nat → Poly
  | 0 => [(1, [])]
  | n + 1 => Poly.mulM (Poly.powM p n) p

section MonSound
universe u
variable {α : Type u} [CommSemiring α]

/-- What a monomial means, its first exponent belonging to atom i. -/
def Mon.denote (ρ : Nat → α) : Nat → Mon → α
  | _, [] => 1
  | i, a :: m => ρ i ^ a * Mon.denote ρ (i + 1) m

theorem Mon.denote_mul (ρ : Nat → α) (i : Nat) (m n : Mon) :
    Mon.denote ρ i (Mon.mul m n) = Mon.denote ρ i m * Mon.denote ρ i n := by
  induction m generalizing i n with
  | nil => simp only [Mon.mul, Mon.denote, Semiring.one_mul]
  | cons a m ih =>
    cases n with
    | nil => simp only [Mon.mul, Mon.denote, Semiring.mul_one]
    | cons b n =>
      simp only [Mon.mul, Mon.denote, ih, OrderedFieldFacts.pow_add]
      rw [Semiring.mul_assoc, Semiring.mul_assoc, OrderedFieldFacts.mul_left_comm (ρ i ^ b) (Mon.denote ρ (i + 1) m)]

theorem Mon.denote_atom (ρ : Nat → α) (i j : Nat) : Mon.denote ρ j (Mon.atom i) = ρ (j + i) := by
  induction i generalizing j with
  | zero =>
    simp only [Mon.atom, Mon.denote, Nat.add_zero, Semiring.mul_one]
    rw [← Nat.zero_add 1, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
  | succ i ih =>
    simp only [Mon.atom, Mon.denote, Semiring.pow_zero, Semiring.one_mul, ih]
    rw [Nat.add_assoc, Nat.add_comm 1 i]

end MonSound

section Sound
universe u
variable {α : Type u} [CommRing α]
attribute [local instance] Ring.intCast

def Term.denote (ρ : Nat → α) : Term → α
  | (c, m) => (c : α) * Mon.denote ρ 0 m

def Poly.denote (ρ : Nat → α) : Poly → α
  | [] => 0
  | t :: p => Term.denote ρ t + Poly.denote ρ p

theorem Term.denote_flip (ρ : Nat → α) (t : Term) : Term.denote ρ t.flip = -Term.denote ρ t := by
  obtain ⟨c, m⟩ := t
  simp only [Term.flip, Term.denote]
  rw [Ring.intCast_neg, OrderedFieldFacts.neg_mul]

theorem Term.denote_mul (ρ : Nat → α) (t u : Term) :
    Term.denote ρ (Term.mul t u) = Term.denote ρ t * Term.denote ρ u := by
  obtain ⟨c, m⟩ := t
  obtain ⟨d, n⟩ := u
  simp only [Term.mul, Term.denote, Mon.denote_mul]
  rw [OrderedFieldFacts.intCast_mul, Semiring.mul_assoc, Semiring.mul_assoc,
    OrderedFieldFacts.mul_left_comm (d : α) (Mon.denote ρ 0 m)]

/-- A monomial with coefficient zero means zero. -/
theorem Term.denote_zero (ρ : Nat → α) (m : Mon) : Term.denote ρ (0, m) = 0 := by
  simp only [Term.denote]; rw [Ring.intCast_zero, Semiring.zero_mul]

theorem Poly.denote_insert (ρ : Nat → α) (t : Term) (p : Poly) :
    Poly.denote ρ (Poly.insert t p) = Term.denote ρ t + Poly.denote ρ p := by
  induction p with
  | nil =>
    obtain ⟨c, m⟩ := t
    unfold Poly.insert
    split
    · rename_i hc
      simp only at hc; subst hc
      simp only [Poly.denote]; rw [Term.denote_zero, Semiring.add_zero]
    · rfl
  | cons h p ih =>
    obtain ⟨c, m⟩ := t
    obtain ⟨d, n⟩ := h
    unfold Poly.insert
    split
    · rename_i hm
      simp only at hm; subst hm
      have hsum : Term.denote ρ (d, n) + Term.denote ρ (c, n) = ((d + c : Int) : α) * Mon.denote ρ 0 n := by
        simp only [Term.denote]; rw [OrderedFieldFacts.intCast_add, Semiring.right_distrib]
      split
      · rename_i hz
        simp only at hz
        rw [hz, Ring.intCast_zero, Semiring.zero_mul] at hsum
        simp only [Poly.denote]
        rw [← Semiring.add_assoc, Semiring.add_comm (Term.denote ρ (c, n)), hsum, OrderedFieldFacts.zero_add]
      · simp only [Poly.denote]
        rw [← Semiring.add_assoc, Semiring.add_comm (Term.denote ρ (c, n)), hsum]
        rfl
    · simp only [Poly.denote, ih]
      exact OrderedFieldFacts.add_left_comm _ _ _

theorem Poly.denote_add (ρ : Nat → α) (p q : Poly) :
    Poly.denote ρ (Poly.add p q) = Poly.denote ρ p + Poly.denote ρ q := by
  induction p with
  | nil => simp only [Poly.add, Poly.denote, OrderedFieldFacts.zero_add]
  | cons t p ih => simp only [Poly.add, Poly.denote_insert, ih, Poly.denote, Semiring.add_assoc]

theorem Poly.denote_neg (ρ : Nat → α) (p : Poly) : Poly.denote ρ (Poly.neg p) = -Poly.denote ρ p := by
  induction p with
  | nil =>
    simp only [Poly.neg, List.map, Poly.denote]
    exact (OrderedFieldFacts.eq_neg_of_add_eq_zero (Semiring.add_zero 0))
  | cons t p ih =>
    simp only [Poly.neg, List.map, Poly.denote] at ih ⊢
    rw [Term.denote_flip, ih, OrderedFieldFacts.neg_add]

theorem Poly.denote_map_mul (ρ : Nat → α) (t : Term) (q : Poly) :
    Poly.denote ρ (q.map (Term.mul t)) = Term.denote ρ t * Poly.denote ρ q := by
  induction q with
  | nil => simp only [List.map, Poly.denote, Semiring.mul_zero]
  | cons u q ih => simp only [List.map, Poly.denote, Term.denote_mul, ih, Semiring.left_distrib]

theorem Poly.denote_mul (ρ : Nat → α) (p q : Poly) :
    Poly.denote ρ (Poly.mul p q) = Poly.denote ρ p * Poly.denote ρ q := by
  induction p with
  | nil => simp only [Poly.mul, Poly.denote, Semiring.zero_mul]
  | cons t p ih =>
    simp only [Poly.mul, Poly.denote_add, Poly.denote_map_mul, ih, Poly.denote, Semiring.right_distrib]

theorem Poly.denote_one (ρ : Nat → α) : Poly.denote ρ [(1, [])] = 1 := by
  simp only [Poly.denote, Term.denote, Mon.denote, Semiring.add_zero, Semiring.mul_one]
  exact Ring.intCast_one

theorem Poly.denote_ofNat (ρ : Nat → α) (n : Nat) : Poly.denote ρ (Poly.ofNat n) = OfNat.ofNat n := by
  cases n with
  | zero => exact (Semiring.ofNat_eq_natCast 0).trans Semiring.natCast_zero |>.symm
  | succ n =>
    simp only [Poly.ofNat, Poly.denote, Term.denote, Mon.denote, Semiring.add_zero, Semiring.mul_one]
    rw [OrderedFieldFacts.intCast_natCast]
    exact (Semiring.ofNat_eq_natCast (n + 1)).symm

theorem Poly.denote_pow (ρ : Nat → α) (p : Poly) (n : Nat) :
    Poly.denote ρ (Poly.pow p n) = Poly.denote ρ p ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact Poly.denote_one ρ
  | succ n ih => simp only [Poly.pow, Poly.denote_mul, ih, Semiring.pow_succ]

/-- Monomials that compare equal are equal. -/
theorem Mon.eq_of_cmp_eq : ∀ {m n : Mon}, Mon.cmp m n = .eq → m = n
  | [], [], _ => rfl
  | [], _ :: _, h => Ordering.noConfusion h
  | _ :: _, [], h => Ordering.noConfusion h
  | a :: m, b :: n, h => by
    unfold Mon.cmp at h
    by_cases hab : a < b
    · rw [if_pos hab] at h; exact Ordering.noConfusion h
    · rw [if_neg hab] at h
      by_cases hba : b < a
      · rw [if_pos hba] at h; exact Ordering.noConfusion h
      · rw [if_neg hba] at h
        rw [Nat.le_antisymm (Nat.le_of_not_lt hba) (Nat.le_of_not_lt hab), Mon.eq_of_cmp_eq h]

theorem Poly.denote_mergeInto (ρ : Nat → α) (t : Term) (p : Poly) (rest : Poly → Poly)
    (hrest : ∀ q, Poly.denote ρ (rest q) = Poly.denote ρ p + Poly.denote ρ q) (q : Poly) :
    Poly.denote ρ (Poly.mergeInto t p rest q) = Term.denote ρ t + (Poly.denote ρ p + Poly.denote ρ q) := by
  obtain ⟨c, m⟩ := t
  induction q with
  | nil => simp only [Poly.mergeInto, Poly.denote, Semiring.add_zero]
  | cons u q ih =>
    obtain ⟨d, n⟩ := u
    cases hc : Mon.cmp m n with
    | lt => simp only [Poly.mergeInto, hc, Poly.denote, hrest]
    | gt =>
      simp only [Poly.mergeInto, hc, Poly.denote, ih]
      rw [OrderedFieldFacts.add_left_comm (Term.denote ρ (d, n)),
        OrderedFieldFacts.add_left_comm (Term.denote ρ (d, n))]
    | eq =>
      have hmn := Mon.eq_of_cmp_eq hc
      subst hmn
      have hsum : Term.denote ρ (c, m) + Term.denote ρ (d, m) = ((c + d : Int) : α) * Mon.denote ρ 0 m := by
        simp only [Term.denote]; rw [OrderedFieldFacts.intCast_add, Semiring.right_distrib]
      have hre : Term.denote ρ (c, m) + (Poly.denote ρ p + Poly.denote ρ (((d, m) : Term) :: q))
          = Poly.denote ρ p + (((c + d : Int) : α) * Mon.denote ρ 0 m + Poly.denote ρ q) := by
        simp only [Poly.denote]
        rw [OrderedFieldFacts.add_left_comm (Term.denote ρ (c, m)), ← Semiring.add_assoc (Term.denote ρ (c, m)), hsum]
      rw [hre]
      simp only [Poly.mergeInto, hc]
      split
      · rename_i hz
        rw [hz, Ring.intCast_zero, Semiring.zero_mul, OrderedFieldFacts.zero_add, ← hrest]
      · simp only [Poly.denote, Term.denote, hrest]
        exact OrderedFieldFacts.add_left_comm _ _ _

theorem Poly.denote_merge (ρ : Nat → α) (p q : Poly) :
    Poly.denote ρ (Poly.merge p q) = Poly.denote ρ p + Poly.denote ρ q := by
  induction p generalizing q with
  | nil => simp only [Poly.merge, Poly.denote, OrderedFieldFacts.zero_add]
  | cons t p ih =>
    simp only [Poly.merge]
    rw [Poly.denote_mergeInto ρ t p (Poly.merge p) ih q]
    simp only [Poly.denote, Semiring.add_assoc]

theorem Poly.denote_mulM (ρ : Nat → α) (p q : Poly) :
    Poly.denote ρ (Poly.mulM p q) = Poly.denote ρ p * Poly.denote ρ q := by
  induction p with
  | nil => simp only [Poly.mulM, Poly.denote, Semiring.zero_mul]
  | cons t p ih =>
    simp only [Poly.mulM, Poly.denote_merge, Poly.denote_map_mul, ih, Poly.denote, Semiring.right_distrib]

theorem Poly.denote_powM (ρ : Nat → α) (p : Poly) (n : Nat) :
    Poly.denote ρ (Poly.powM p n) = Poly.denote ρ p ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact Poly.denote_one ρ
  | succ n ih => simp only [Poly.powM, Poly.denote_mulM, ih, Semiring.pow_succ]

end Sound

/-! ## 3. The normaliser and the check -/

/-- The normaliser: a tree to a bag of monomials with coefficients. -/
def RExpr.toPoly : RExpr → Poly
  | .atom i => [(1, Mon.atom i)]
  | .num n => Poly.ofNat n
  | .add a b => Poly.merge a.toPoly b.toPoly
  | .mul a b => Poly.mulM a.toPoly b.toPoly
  | .neg a => Poly.neg a.toPoly
  | .sub a b => Poly.merge a.toPoly (Poly.neg b.toPoly)
  | .pow a n => Poly.powM a.toPoly n

/-- The check: the left bag with the right bag's signs turned over cancels to nothing. -/
def RExpr.check (a b : RExpr) : Bool := (Poly.merge a.toPoly (Poly.neg b.toPoly)).isEmpty

section Check
universe u
variable {α : Type u} [CommRing α]

theorem RExpr.denote_toPoly (ρ : Nat → α) (e : RExpr) : Poly.denote ρ e.toPoly = e.denote ρ := by
  induction e with
  | atom i =>
    simp only [RExpr.toPoly, RExpr.denote, Poly.denote, Term.denote, Mon.denote_atom,
      Nat.zero_add, Semiring.add_zero]
    rw [Ring.intCast_one, Semiring.one_mul]
  | num n => exact Poly.denote_ofNat ρ n
  | add a b iha ihb => simp only [RExpr.toPoly, RExpr.denote, Poly.denote_merge, iha, ihb]
  | mul a b iha ihb => simp only [RExpr.toPoly, RExpr.denote, Poly.denote_mulM, iha, ihb]
  | neg a iha => simp only [RExpr.toPoly, RExpr.denote, Poly.denote_neg, iha]
  | sub a b iha ihb =>
    simp only [RExpr.toPoly, RExpr.denote, Poly.denote_merge, Poly.denote_neg, iha, ihb, Ring.sub_eq_add_neg]
  | pow a n iha => simp only [RExpr.toPoly, RExpr.denote, Poly.denote_powM, iha]

/-- **Soundness**: when the check passes, the two trees mean the same thing in every commutative ring. -/
theorem RExpr.eq_of_check (ρ : Nat → α) (a b : RExpr) (h : RExpr.check a b = true) :
    a.denote ρ = b.denote ρ := by
  have hnil : Poly.merge a.toPoly (Poly.neg b.toPoly) = [] := by
    unfold RExpr.check at h
    revert h
    cases Poly.merge a.toPoly (Poly.neg b.toPoly) with
    | nil => intro _; rfl
    | cons _ _ => intro h; exact Bool.noConfusion h
  have e := congrArg (Poly.denote ρ) hnil
  rw [Poly.denote_merge, Poly.denote_neg, RExpr.denote_toPoly, RExpr.denote_toPoly] at e
  exact OrderedFieldFacts.eq_of_sub_eq_zero e

end Check


/-! ## 3b. The same for commutative semirings (no minus): compare the two bags directly -/

/-- An expression in a commutative semiring: atoms, numerals, +, × and powers by a numeral. -/
inductive SExpr where
  | atom : Nat → SExpr
  | num : Nat → SExpr
  | add : SExpr → SExpr → SExpr
  | mul : SExpr → SExpr → SExpr
  | pow : SExpr → Nat → SExpr
  deriving Repr, Inhabited

/-- A sum of monomials, all with plus signs. -/
abbrev SPoly := List Mon

def SPoly.mul : SPoly → SPoly → SPoly
  | [], _ => []
  | m :: p, q => q.map (Mon.mul m) ++ SPoly.mul p q

def SPoly.ofNat : Nat → SPoly
  | 0 => []
  | n + 1 => [] :: SPoly.ofNat n

def SPoly.pow (p : SPoly) : Nat → SPoly
  | 0 => [[]]
  | n + 1 => SPoly.mul (SPoly.pow p n) p

def SExpr.toPoly : SExpr → SPoly
  | .atom i => [Mon.atom i]
  | .num n => SPoly.ofNat n
  | .add a b => a.toPoly ++ b.toPoly
  | .mul a b => SPoly.mul a.toPoly b.toPoly
  | .pow a n => SPoly.pow a.toPoly n

/-- Take one copy of a monomial out of a bag, if it is there. -/
def SPoly.remove (m : Mon) : SPoly → Option SPoly
  | [] => none
  | h :: p => if h = m then some p else
      match SPoly.remove m p with
      | none => none
      | some p' => some (h :: p')

/-- Do two bags hold the same monomials, each as often? -/
def SPoly.sameBag : SPoly → SPoly → Bool
  | [], q => q.isEmpty
  | m :: p, q => match SPoly.remove m q with
    | none => false
    | some q' => SPoly.sameBag p q'

def SExpr.check (a b : SExpr) : Bool := SPoly.sameBag a.toPoly b.toPoly

section SemiringSound
universe u
variable {α : Type u} [CommSemiring α]

def SExpr.denote (ρ : Nat → α) : SExpr → α
  | .atom i => ρ i
  | .num n => OfNat.ofNat n
  | .add a b => a.denote ρ + b.denote ρ
  | .mul a b => a.denote ρ * b.denote ρ
  | .pow a n => a.denote ρ ^ n

def SPoly.denote (ρ : Nat → α) : SPoly → α
  | [] => 0
  | m :: p => Mon.denote ρ 0 m + SPoly.denote ρ p

theorem SPoly.denote_append (ρ : Nat → α) (p q : SPoly) :
    SPoly.denote ρ (p ++ q) = SPoly.denote ρ p + SPoly.denote ρ q := by
  induction p with
  | nil => simp only [List.nil_append, SPoly.denote, OrderedFieldFacts.zero_add]
  | cons m p ih => simp only [List.cons_append, SPoly.denote, ih, Semiring.add_assoc]

theorem SPoly.denote_map_mul (ρ : Nat → α) (m : Mon) (q : SPoly) :
    SPoly.denote ρ (q.map (Mon.mul m)) = Mon.denote ρ 0 m * SPoly.denote ρ q := by
  induction q with
  | nil => simp only [List.map, SPoly.denote, Semiring.mul_zero]
  | cons n q ih => simp only [List.map, SPoly.denote, Mon.denote_mul, ih, Semiring.left_distrib]

theorem SPoly.denote_mul (ρ : Nat → α) (p q : SPoly) :
    SPoly.denote ρ (SPoly.mul p q) = SPoly.denote ρ p * SPoly.denote ρ q := by
  induction p with
  | nil => simp only [SPoly.mul, SPoly.denote, Semiring.zero_mul]
  | cons m p ih =>
    simp only [SPoly.mul, SPoly.denote_append, SPoly.denote_map_mul, ih, SPoly.denote, Semiring.right_distrib]

theorem SPoly.denote_ofNat (ρ : Nat → α) (n : Nat) : SPoly.denote ρ (SPoly.ofNat n) = OfNat.ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [SPoly.ofNat, SPoly.denote, ih, Mon.denote]
    rw [Semiring.ofNat_succ n, Semiring.add_comm]

theorem SPoly.denote_pow (ρ : Nat → α) (p : SPoly) (n : Nat) :
    SPoly.denote ρ (SPoly.pow p n) = SPoly.denote ρ p ^ n := by
  induction n with
  | zero => simp only [SPoly.pow, SPoly.denote, Mon.denote, Semiring.add_zero, Semiring.pow_zero]
  | succ n ih => simp only [SPoly.pow, SPoly.denote_mul, ih, Semiring.pow_succ]

theorem SExpr.denote_toPoly (ρ : Nat → α) (e : SExpr) : SPoly.denote ρ e.toPoly = e.denote ρ := by
  induction e with
  | atom i => simp only [SExpr.toPoly, SExpr.denote, SPoly.denote, Mon.denote_atom, Nat.zero_add, Semiring.add_zero]
  | num n => exact SPoly.denote_ofNat ρ n
  | add a b iha ihb => simp only [SExpr.toPoly, SExpr.denote, SPoly.denote_append, iha, ihb]
  | mul a b iha ihb => simp only [SExpr.toPoly, SExpr.denote, SPoly.denote_mul, iha, ihb]
  | pow a n iha => simp only [SExpr.toPoly, SExpr.denote, SPoly.denote_pow, iha]

theorem SPoly.denote_remove (ρ : Nat → α) (m : Mon) (q : SPoly) :
    ∀ q', SPoly.remove m q = some q' → SPoly.denote ρ q = Mon.denote ρ 0 m + SPoly.denote ρ q' := by
  induction q with
  | nil => intro q' h; cases h
  | cons h p ih =>
    intro q' hr
    unfold SPoly.remove at hr
    split at hr
    · rename_i he
      cases hr; subst he; rfl
    · split at hr
      · cases hr
      · rename_i p' hp
        cases hr
        simp only [SPoly.denote, ih p' hp]
        exact OrderedFieldFacts.add_left_comm _ _ _

theorem SPoly.denote_of_sameBag (ρ : Nat → α) (p : SPoly) :
    ∀ q, SPoly.sameBag p q = true → SPoly.denote ρ p = SPoly.denote ρ q := by
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons _ _ => exact Bool.noConfusion h
  | cons m p ih =>
    intro q h
    unfold SPoly.sameBag at h
    split at h
    · exact Bool.noConfusion h
    · rename_i q' hq
      rw [SPoly.denote, SPoly.denote_remove ρ m q q' hq, ih q' h]

/-- **Soundness** for semirings: when the bags match, the two trees mean the same thing. -/
theorem SExpr.eq_of_check (ρ : Nat → α) (a b : SExpr) (h : SExpr.check a b = true) :
    a.denote ρ = b.denote ρ := by
  rw [← SExpr.denote_toPoly, ← SExpr.denote_toPoly]
  exact SPoly.denote_of_sameBag ρ _ _ h

end SemiringSound

/-! ## 4. The tactic -/

universe u in
/-! ## 3c. Rings whose products need not commute: words in place of monomials

  The same reading for any ring (quaternions, matrices, operators): a product is kept as a word, its atoms in the order
  they are multiplied, and only whole-number coefficients move past atoms (they commute with everything). Two sides
  are equal in every ring when their bags of words with coefficients cancel. Familiar name: `noncomm_ring`. -/

/-- A word: atoms in the order they are multiplied. -/
abbrev Word := List Nat

/-- A word with a whole-number coefficient. -/
abbrev NTerm := Int × Word

/-- A sum of words with coefficients, each word at most once. -/
abbrev NPoly := List NTerm

/-- Multiply two words with coefficients: multiply the coefficients, put the words one after the other. -/
def NTerm.mul : NTerm → NTerm → NTerm
  | (c, w), (d, v) => (c * d, w ++ v)

/-- Turn the sign of the coefficient over. -/
def NTerm.flip : NTerm → NTerm
  | (c, w) => (-c, w)

/-- Put a word with its coefficient into the list, adding to the same word if it is there. -/
def NPoly.insert (t : NTerm) : NPoly → NPoly
  | [] => if t.1 = 0 then [] else [t]
  | h :: p => if h.2 = t.2 then (if h.1 + t.1 = 0 then p else (h.1 + t.1, h.2) :: p) else h :: NPoly.insert t p

/-- Add two lists. -/
def NPoly.add : NPoly → NPoly → NPoly
  | [], q => q
  | t :: p, q => NPoly.insert t (NPoly.add p q)

/-- Turn every sign over. -/
def NPoly.neg (p : NPoly) : NPoly := p.map NTerm.flip

/-- Multiply two lists, keeping the order of the factors. -/
def NPoly.mul : NPoly → NPoly → NPoly
  | [], _ => []
  | t :: p, q => NPoly.add (q.map (NTerm.mul t)) (NPoly.mul p q)

/-- The list for the numeral n. -/
def NPoly.ofNat : Nat → NPoly
  | 0 => []
  | n + 1 => [(((n + 1 : Nat) : Int), [])]

/-- p to the n. -/
def NPoly.pow (p : NPoly) : Nat → NPoly
  | 0 => [(1, [])]
  | n + 1 => NPoly.mul (NPoly.pow p n) p

/-- An expression in a ring whose products need not commute. -/
inductive NExpr where
  | atom : Nat → NExpr
  | num : Nat → NExpr
  | add : NExpr → NExpr → NExpr
  | mul : NExpr → NExpr → NExpr
  | neg : NExpr → NExpr
  | sub : NExpr → NExpr → NExpr
  | pow : NExpr → Nat → NExpr
  deriving Inhabited

/-- The normaliser: a tree to a list of words with coefficients. -/
def NExpr.toPoly : NExpr → NPoly
  | .atom i => [(1, [i])]
  | .num n => NPoly.ofNat n
  | .add a b => NPoly.add a.toPoly b.toPoly
  | .mul a b => NPoly.mul a.toPoly b.toPoly
  | .neg a => NPoly.neg a.toPoly
  | .sub a b => NPoly.add a.toPoly (NPoly.neg b.toPoly)
  | .pow a n => NPoly.pow a.toPoly n

/-- The check: the left list with the right list's signs turned over cancels to nothing. -/
def NExpr.check (a b : NExpr) : Bool := (NPoly.add a.toPoly (NPoly.neg b.toPoly)).isEmpty

section NSound
universe u
variable {α : Type u} [Ring α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- What a tree means, with atom i read as `ρ i`. -/
def NExpr.denote (ρ : Nat → α) : NExpr → α
  | .atom i => ρ i
  | .num n => OfNat.ofNat n
  | .add a b => a.denote ρ + b.denote ρ
  | .mul a b => a.denote ρ * b.denote ρ
  | .neg a => -a.denote ρ
  | .sub a b => a.denote ρ - b.denote ρ
  | .pow a n => a.denote ρ ^ n

/-- What a word means: its atoms multiplied in order. -/
def Word.denote (ρ : Nat → α) : Word → α
  | [] => 1
  | i :: w => ρ i * Word.denote ρ w

theorem Word.denote_append (ρ : Nat → α) (w v : Word) :
    Word.denote ρ (w ++ v) = Word.denote ρ w * Word.denote ρ v := by
  induction w with
  | nil => simp only [List.nil_append, Word.denote, Semiring.one_mul]
  | cons i w ih => simp only [List.cons_append, Word.denote, ih, Semiring.mul_assoc]

/-- Whole numbers commute with everything in a ring. -/
theorem natCast_central (n : Nat) (x : α) : (n : α) * x = x * (n : α) := by
  induction n with
  | zero => rw [Semiring.natCast_zero, Semiring.zero_mul, Semiring.mul_zero]
  | succ n ih =>
    rw [Semiring.natCast_succ, Semiring.right_distrib, Semiring.left_distrib, ih, Semiring.one_mul, Semiring.mul_one]

theorem intCast_central (c : Int) (x : α) : (c : α) * x = x * (c : α) := by
  cases c with
  | ofNat n =>
    show (Int.cast ((n : Nat) : Int) : α) * x = x * Int.cast ((n : Nat) : Int)
    rw [OrderedFieldFacts.intCast_natCast]; exact natCast_central (α := α) n x
  | negSucc n =>
    show (Int.cast (-(((n + 1 : Nat) : Int))) : α) * x = x * Int.cast (-(((n + 1 : Nat) : Int)))
    rw [Ring.intCast_neg, OrderedFieldFacts.intCast_natCast, OrderedFieldFacts.neg_mul, OrderedFieldFacts.mul_neg,
      natCast_central (α := α)]

def NTerm.denote (ρ : Nat → α) : NTerm → α
  | (c, w) => (c : α) * Word.denote ρ w

def NPoly.denote (ρ : Nat → α) : NPoly → α
  | [] => 0
  | t :: p => NTerm.denote ρ t + NPoly.denote ρ p

theorem NTerm.denote_flip (ρ : Nat → α) (t : NTerm) : NTerm.denote ρ t.flip = -NTerm.denote ρ t := by
  obtain ⟨c, w⟩ := t
  simp only [NTerm.flip, NTerm.denote]
  rw [Ring.intCast_neg, OrderedFieldFacts.neg_mul]

theorem NTerm.denote_mul (ρ : Nat → α) (t u : NTerm) :
    NTerm.denote ρ (NTerm.mul t u) = NTerm.denote ρ t * NTerm.denote ρ u := by
  obtain ⟨c, w⟩ := t
  obtain ⟨d, v⟩ := u
  simp only [NTerm.mul, NTerm.denote]
  rw [OrderedFieldFacts.intCast_mul, Word.denote_append, Semiring.mul_assoc, Semiring.mul_assoc]
  congr 1
  rw [← Semiring.mul_assoc, ← Semiring.mul_assoc, intCast_central]

theorem NTerm.denote_zero (ρ : Nat → α) (w : Word) : NTerm.denote ρ (0, w) = 0 := by
  simp only [NTerm.denote]; rw [Ring.intCast_zero, Semiring.zero_mul]

theorem NPoly.denote_insert (ρ : Nat → α) (t : NTerm) (p : NPoly) :
    NPoly.denote ρ (NPoly.insert t p) = NTerm.denote ρ t + NPoly.denote ρ p := by
  induction p with
  | nil =>
    obtain ⟨c, w⟩ := t
    unfold NPoly.insert
    split
    · rename_i hc
      simp only at hc; subst hc
      simp only [NPoly.denote]; rw [NTerm.denote_zero, Semiring.add_zero]
    · rfl
  | cons h p ih =>
    obtain ⟨c, w⟩ := t
    obtain ⟨d, v⟩ := h
    unfold NPoly.insert
    split
    · rename_i hw
      simp only at hw; subst hw
      have hsum : NTerm.denote ρ (d, v) + NTerm.denote ρ (c, v) = ((d + c : Int) : α) * Word.denote ρ v := by
        simp only [NTerm.denote]; rw [OrderedFieldFacts.intCast_add, Semiring.right_distrib]
      split
      · rename_i hz
        simp only at hz
        rw [hz, Ring.intCast_zero, Semiring.zero_mul] at hsum
        simp only [NPoly.denote]
        rw [← Semiring.add_assoc, Semiring.add_comm (NTerm.denote ρ (c, v)), hsum, OrderedFieldFacts.zero_add]
      · simp only [NPoly.denote]
        rw [← Semiring.add_assoc, Semiring.add_comm (NTerm.denote ρ (c, v)), hsum]
        rfl
    · simp only [NPoly.denote, ih]
      exact OrderedFieldFacts.add_left_comm _ _ _

theorem NPoly.denote_add (ρ : Nat → α) (p q : NPoly) :
    NPoly.denote ρ (NPoly.add p q) = NPoly.denote ρ p + NPoly.denote ρ q := by
  induction p with
  | nil => simp only [NPoly.add, NPoly.denote, OrderedFieldFacts.zero_add]
  | cons t p ih => simp only [NPoly.add, NPoly.denote_insert, ih, NPoly.denote, Semiring.add_assoc]

theorem NPoly.denote_neg (ρ : Nat → α) (p : NPoly) : NPoly.denote ρ (NPoly.neg p) = -NPoly.denote ρ p := by
  induction p with
  | nil =>
    simp only [NPoly.neg, List.map, NPoly.denote]
    exact (OrderedFieldFacts.eq_neg_of_add_eq_zero (Semiring.add_zero 0))
  | cons t p ih =>
    simp only [NPoly.neg, List.map, NPoly.denote] at ih ⊢
    rw [NTerm.denote_flip, ih, OrderedFieldFacts.neg_add]

theorem NPoly.denote_map_mul (ρ : Nat → α) (t : NTerm) (q : NPoly) :
    NPoly.denote ρ (q.map (NTerm.mul t)) = NTerm.denote ρ t * NPoly.denote ρ q := by
  induction q with
  | nil => simp only [List.map, NPoly.denote, Semiring.mul_zero]
  | cons u q ih => simp only [List.map, NPoly.denote, NTerm.denote_mul, ih, Semiring.left_distrib]

theorem NPoly.denote_mul (ρ : Nat → α) (p q : NPoly) :
    NPoly.denote ρ (NPoly.mul p q) = NPoly.denote ρ p * NPoly.denote ρ q := by
  induction p with
  | nil => simp only [NPoly.mul, NPoly.denote, Semiring.zero_mul]
  | cons t p ih =>
    simp only [NPoly.mul, NPoly.denote_add, NPoly.denote_map_mul, ih, NPoly.denote, Semiring.right_distrib]

theorem NPoly.denote_one (ρ : Nat → α) : NPoly.denote ρ [(1, [])] = 1 := by
  simp only [NPoly.denote, NTerm.denote, Word.denote, Semiring.add_zero, Semiring.mul_one]
  exact Ring.intCast_one

theorem NPoly.denote_ofNat (ρ : Nat → α) (n : Nat) : NPoly.denote ρ (NPoly.ofNat n) = OfNat.ofNat n := by
  cases n with
  | zero => exact (Semiring.ofNat_eq_natCast 0).trans Semiring.natCast_zero |>.symm
  | succ n =>
    simp only [NPoly.ofNat, NPoly.denote, NTerm.denote, Word.denote, Semiring.add_zero, Semiring.mul_one]
    rw [OrderedFieldFacts.intCast_natCast]
    exact (Semiring.ofNat_eq_natCast (n + 1)).symm

theorem NPoly.denote_pow (ρ : Nat → α) (p : NPoly) (n : Nat) :
    NPoly.denote ρ (NPoly.pow p n) = NPoly.denote ρ p ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact NPoly.denote_one ρ
  | succ n ih => simp only [NPoly.pow, NPoly.denote_mul, ih, Semiring.pow_succ]

theorem NExpr.denote_toPoly (ρ : Nat → α) (e : NExpr) : NPoly.denote ρ e.toPoly = e.denote ρ := by
  induction e with
  | atom i =>
    simp only [NExpr.toPoly, NExpr.denote, NPoly.denote, NTerm.denote, Word.denote, Semiring.add_zero,
      Semiring.mul_one]
    rw [Ring.intCast_one, Semiring.one_mul]
  | num n => exact NPoly.denote_ofNat ρ n
  | add a b iha ihb => simp only [NExpr.toPoly, NExpr.denote, NPoly.denote_add, iha, ihb]
  | mul a b iha ihb => simp only [NExpr.toPoly, NExpr.denote, NPoly.denote_mul, iha, ihb]
  | neg a iha => simp only [NExpr.toPoly, NExpr.denote, NPoly.denote_neg, iha]
  | sub a b iha ihb =>
    simp only [NExpr.toPoly, NExpr.denote, NPoly.denote_add, NPoly.denote_neg, iha, ihb, Ring.sub_eq_add_neg]
  | pow a n iha => simp only [NExpr.toPoly, NExpr.denote, NPoly.denote_pow, iha]

/-- **Soundness**: when the check passes, the two trees mean the same thing in every ring. -/
theorem NExpr.eq_of_check (ρ : Nat → α) (a b : NExpr) (h : NExpr.check a b = true) :
    a.denote ρ = b.denote ρ := by
  have hnil : NPoly.add a.toPoly (NPoly.neg b.toPoly) = [] := by
    unfold NExpr.check at h
    revert h
    cases NPoly.add a.toPoly (NPoly.neg b.toPoly) with
    | nil => intro _; rfl
    | cons _ _ => intro h; exact Bool.noConfusion h
  have e := congrArg (NPoly.denote ρ) hnil
  rw [NPoly.denote_add, NPoly.denote_neg, NExpr.denote_toPoly, NExpr.denote_toPoly] at e
  exact OrderedFieldFacts.eq_of_sub_eq_zero e

end NSound

/-- Atom i of a list, or `d` past its end. (Core's `List.getD` reaches choice through `Nat.land`.) -/
def atomAt {α : Type u} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n + 1 => atomAt d l n

open Lean Meta Elab Tactic

/-- Read an expression of type `α` into a tree (as data and as a term), collecting atoms. -/
partial def reify (α : Expr) (e : Expr) : StateT (Array Expr) MetaM (RExpr × Expr) := do
  let bin (c : Name) (k : RExpr → RExpr → RExpr) (a b : Expr) : StateT (Array Expr) MetaM (RExpr × Expr) := do
    let (ra, ea) ← reify α a
    let (rb, eb) ← reify α b
    return (k ra rb, mkApp2 (mkConst c) ea eb)
  if e.isAppOfArity ``HAdd.hAdd 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``RExpr.add .add (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``HMul.hMul 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``RExpr.mul .mul (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``HSub.hSub 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``RExpr.sub .sub (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``Neg.neg 3 && e.getArg! 0 == α then
    let (ra, ea) ← reify α (e.getArg! 2)
    return (.neg ra, mkApp (mkConst ``RExpr.neg) ea)
  if e.isAppOfArity ``HPow.hPow 6 && e.getArg! 0 == α then
    if let some n ← Meta.evalNat (← instantiateMVars (e.getArg! 5)) |>.run then
      let (ra, ea) ← reify α (e.getArg! 4)
      return (.pow ra n, mkApp2 (mkConst ``RExpr.pow) ea (mkNatLit n))
  if e.isAppOfArity ``OfNat.ofNat 3 && e.getArg! 0 == α then
    if let some n := (e.getArg! 1).rawNatLit? then
      return (.num n, mkApp (mkConst ``RExpr.num) (mkNatLit n))
  let atoms ← get
  match ← atoms.findIdxM? (fun a => isDefEq a e) with
  | some i => return (.atom i, mkApp (mkConst ``RExpr.atom) (mkNatLit i))
  | none =>
    set (atoms.push e)
    return (.atom atoms.size, mkApp (mkConst ``RExpr.atom) (mkNatLit atoms.size))

/-- Read an expression of type `α` into a semiring tree; minus and subtraction are atoms here. -/
partial def reifyS (α : Expr) (e : Expr) : StateT (Array Expr) MetaM (SExpr × Expr) := do
  let bin (c : Name) (k : SExpr → SExpr → SExpr) (a b : Expr) : StateT (Array Expr) MetaM (SExpr × Expr) := do
    let (ra, ea) ← reifyS α a
    let (rb, eb) ← reifyS α b
    return (k ra rb, mkApp2 (mkConst c) ea eb)
  if e.isAppOfArity ``HAdd.hAdd 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``SExpr.add .add (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``HMul.hMul 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``SExpr.mul .mul (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``HPow.hPow 6 && e.getArg! 0 == α then
    if let some n ← Meta.evalNat (← instantiateMVars (e.getArg! 5)) |>.run then
      let (ra, ea) ← reifyS α (e.getArg! 4)
      return (.pow ra n, mkApp2 (mkConst ``SExpr.pow) ea (mkNatLit n))
  if e.isAppOfArity ``OfNat.ofNat 3 && e.getArg! 0 == α then
    if let some n := (e.getArg! 1).rawNatLit? then
      return (.num n, mkApp (mkConst ``SExpr.num) (mkNatLit n))
  let atoms ← get
  match ← atoms.findIdxM? (fun a => isDefEq a e) with
  | some i => return (.atom i, mkApp (mkConst ``SExpr.atom) (mkNatLit i))
  | none =>
    set (atoms.push e)
    return (.atom atoms.size, mkApp (mkConst ``SExpr.atom) (mkNatLit atoms.size))

/-- **constructive_ring**: close a goal `lhs = rhs` that holds in every commutative ring (or, when the numbers have
    no minus, in every commutative semiring), with a proof that uses no choice. Atoms are whatever is not +, ×, −,
    minus, a numeral or a power by a numeral. Hypotheses are not used: rewrite with them first. -/
elab "constructive_ring" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  let some (α, lhs, rhs) := ty.eq? | throwError "constructive_ring: the goal is not an equation: {ty}"
  let u ← getDecLevel α
  let ringInst? ← synthInstance? (mkApp (mkConst ``Lean.Grind.CommRing [u]) α)
  let mkρ (atoms : Array Expr) : MetaM Expr := do
    let atomList ← mkListLit α atoms.toList
    withLocalDeclD `i (mkConst ``Nat) fun i => do
      mkLambdaFVars #[i] (mkAppN (mkConst ``atomAt [u]) #[α, lhs, atomList, i])
  let hchk ← mkEqRefl (mkConst ``Bool.true)
  let (pf, stmt) ← match ringInst? with
    | some inst =>
      let (((ra, ea), (rb, eb)), atoms) ← (do return (← reify α lhs, ← reify α rhs)).run #[]
      unless RExpr.check ra rb do
        throwError "constructive_ring: the two sides differ as polynomials in the atoms {atoms}"
      let ρ ← mkρ atoms
      pure (mkAppN (mkConst ``RExpr.eq_of_check [u]) #[α, inst, ρ, ea, eb, hchk],
        mkAppN (mkConst ``Eq [u.succ]) #[α, mkAppN (mkConst ``RExpr.denote [u]) #[α, inst, ρ, ea],
          mkAppN (mkConst ``RExpr.denote [u]) #[α, inst, ρ, eb]])
    | none =>
      let inst ← synthInstance (mkApp (mkConst ``Lean.Grind.CommSemiring [u]) α)
      let (((ra, ea), (rb, eb)), atoms) ← (do return (← reifyS α lhs, ← reifyS α rhs)).run #[]
      unless SExpr.check ra rb do
        throwError "constructive_ring: the two sides differ as polynomials in the atoms {atoms}"
      let ρ ← mkρ atoms
      pure (mkAppN (mkConst ``SExpr.eq_of_check [u]) #[α, inst, ρ, ea, eb, hchk],
        mkAppN (mkConst ``Eq [u.succ]) #[α, mkAppN (mkConst ``SExpr.denote [u]) #[α, inst, ρ, ea],
          mkAppN (mkConst ``SExpr.denote [u]) #[α, inst, ρ, eb]])
  unless ← isDefEq stmt ty do
    throwError "constructive_ring: could not match the goal with the trees read from it"
  goal.assign pf

/-- Read an expression of type `α` into a tree for a ring whose products need not commute. -/
partial def reifyN (α : Expr) (e : Expr) : StateT (Array Expr) MetaM (NExpr × Expr) := do
  let bin (c : Name) (k : NExpr → NExpr → NExpr) (a b : Expr) : StateT (Array Expr) MetaM (NExpr × Expr) := do
    let (ra, ea) ← reifyN α a
    let (rb, eb) ← reifyN α b
    return (k ra rb, mkApp2 (mkConst c) ea eb)
  if e.isAppOfArity ``HAdd.hAdd 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``NExpr.add .add (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``HMul.hMul 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``NExpr.mul .mul (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``HSub.hSub 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``NExpr.sub .sub (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``Neg.neg 3 && e.getArg! 0 == α then
    let (ra, ea) ← reifyN α (e.getArg! 2)
    return (.neg ra, mkApp (mkConst ``NExpr.neg) ea)
  if e.isAppOfArity ``HPow.hPow 6 && e.getArg! 0 == α then
    if let some n ← Meta.evalNat (← instantiateMVars (e.getArg! 5)) |>.run then
      let (ra, ea) ← reifyN α (e.getArg! 4)
      return (.pow ra n, mkApp2 (mkConst ``NExpr.pow) ea (mkNatLit n))
  if e.isAppOfArity ``OfNat.ofNat 3 && e.getArg! 0 == α then
    if let some n := (e.getArg! 1).rawNatLit? then
      return (.num n, mkApp (mkConst ``NExpr.num) (mkNatLit n))
  let atoms ← get
  match ← atoms.findIdxM? (fun a => isDefEq a e) with
  | some i => return (.atom i, mkApp (mkConst ``NExpr.atom) (mkNatLit i))
  | none =>
    set (atoms.push e)
    return (.atom atoms.size, mkApp (mkConst ``NExpr.atom) (mkNatLit atoms.size))

/-- **constructive_noncomm_ring**: close `lhs = rhs` that holds in every ring, products not assumed to commute
    (quaternions, matrices, operators), with a proof that uses no choice. Hypotheses are not used. Familiar name:
    `noncomm_ring`. -/
elab "constructive_noncomm_ring" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  let some (α, lhs, rhs) := ty.eq? | throwError "constructive_noncomm_ring: the goal is not an equation: {ty}"
  let u ← getDecLevel α
  let inst ← synthInstance (mkApp (mkConst ``Lean.Grind.Ring [u]) α)
  let (((ra, ea), (rb, eb)), atoms) ← (do return (← reifyN α lhs, ← reifyN α rhs)).run #[]
  unless NExpr.check ra rb do
    throwError "constructive_noncomm_ring: the two sides differ as sums of words in the atoms {atoms}"
  let atomList ← mkListLit α atoms.toList
  let ρ ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    mkLambdaFVars #[i] (mkAppN (mkConst ``atomAt [u]) #[α, lhs, atomList, i])
  let hchk ← mkEqRefl (mkConst ``Bool.true)
  let pf := mkAppN (mkConst ``NExpr.eq_of_check [u]) #[α, inst, ρ, ea, eb, hchk]
  let stmt := mkAppN (mkConst ``Eq [u.succ]) #[α, mkAppN (mkConst ``NExpr.denote [u]) #[α, inst, ρ, ea],
    mkAppN (mkConst ``NExpr.denote [u]) #[α, inst, ρ, eb]]
  unless ← isDefEq stmt ty do
    throwError "constructive_noncomm_ring: could not match the goal with the trees read from it"
  goal.assign pf

/-! ## 5. Grouping, order and a unit: `constructive_ac`

  The same idea for one associative, commutative operation (what core Lean's `ac_rfl` does): read both sides into
  trees of the operation, list their leaves, and check that the two lists hold the same atoms the same number of
  times. Core's `ac_rfl` reaches choice through the bit operations its sorting uses; this check only removes one
  atom at a time. A leaf list is folded with "nothing" as a unit, so removing the last atom needs no case split.
  When the operation has a unit (a `Std.LawfulIdentity` instance), copies of the unit are dropped as leaves, so
  `x ∘ 0 ∘ y = y ∘ x` closes too; that is the parameter that took over `circ_ac` (Dec 18, 2026: one tactic for grouping,
  order and dropping a unit, on any operation, in place of one written for `circK` only). -/

/-- A tree of one operation over numbered atoms, with the operation's unit as a leaf of its own. -/
inductive ACExpr where
  | atom (i : Nat)
  | op (a b : ACExpr)
  | unit

section AC
universe v
variable {α : Type v} (f : α → α → α) (u : α)

/-- What a tree means for the operation `f` with unit `u`. -/
def ACExpr.denote (ρ : Nat → α) : ACExpr → α
  | .atom i => ρ i
  | .op a b => f (a.denote ρ) (b.denote ρ)
  | .unit => u

/-- The leaves of a tree, left to right, with the unit left out. -/
def ACExpr.leaves : ACExpr → List Nat
  | .atom i => [i]
  | .op a b => a.leaves ++ b.leaves
  | .unit => []

/-- Whether a tree has no unit leaf (needed when the operation has no unit). -/
def ACExpr.noUnit : ACExpr → Bool
  | .atom _ => true
  | .op a b => a.noUnit && b.noUnit
  | .unit => false

/-- The operation on "maybe a value", with nothing as its unit. -/
def acJoin : Option α → Option α → Option α
  | some a, some b => some (f a b)
  | none, y => y
  | some a, none => some a

/-- A list of atoms folded with the operation (nothing for the empty list). -/
def acList (ρ : Nat → α) : List Nat → Option α
  | [] => none
  | i :: l => acJoin f (some (ρ i)) (acList ρ l)

/-- Take one copy of `x` out of a list, if there is one. -/
def acRemove (x : Nat) : List Nat → Option (List Nat)
  | [] => none
  | y :: l => match Nat.decEq x y with
    | isTrue _ => some l
    | isFalse _ => (acRemove x l).map (y :: ·)

/-- Do the two lists hold the same atoms, each the same number of times? -/
def acSameBag : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | x :: l, m => match acRemove x m with
    | some m' => acSameBag l m'
    | none => false

variable {f} {u}

theorem acJoin_assoc (hA : ∀ a b c, f (f a b) c = f a (f b c)) :
    ∀ x y z : Option α, acJoin f (acJoin f x y) z = acJoin f x (acJoin f y z)
  | none, y, z => by cases y <;> cases z <;> rfl
  | some a, none, z => by cases z <;> rfl
  | some a, some b, none => rfl
  | some a, some b, some c => congrArg some (hA a b c)

theorem acJoin_comm (hC : ∀ a b, f a b = f b a) : ∀ x y : Option α, acJoin f x y = acJoin f y x
  | none, y => by cases y <;> rfl
  | some a, none => rfl
  | some a, some b => congrArg some (hC a b)

theorem acJoin_getD (hL : ∀ a, f u a = a) (hR : ∀ a, f a u = a) :
    ∀ x y : Option α, (acJoin f x y).getD u = f (x.getD u) (y.getD u)
  | none, none => (hL u).symm
  | none, some b => (hL b).symm
  | some a, none => (hR a).symm
  | some _, some _ => rfl

theorem acList_append (hA : ∀ a b c, f (f a b) c = f a (f b c)) (ρ : Nat → α) :
    ∀ l m : List Nat, acList f ρ (l ++ m) = acJoin f (acList f ρ l) (acList f ρ m)
  | [], m => by
    show acList f ρ m = acJoin f none (acList f ρ m)
    cases acList f ρ m <;> rfl
  | i :: l, m => by
    show acJoin f (some (ρ i)) (acList f ρ (l ++ m)) = acJoin f (acJoin f (some (ρ i)) (acList f ρ l)) (acList f ρ m)
    rw [acList_append hA ρ l m, acJoin_assoc hA]

theorem ACExpr.acList_leaves (hA : ∀ a b c, f (f a b) c = f a (f b c)) (ρ : Nat → α) :
    ∀ e : ACExpr, e.noUnit = true → acList f ρ e.leaves = some (e.denote f u ρ)
  | .atom _, _ => rfl
  | .op a b, h => by
    have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    show acList f ρ (a.leaves ++ b.leaves) = _
    rw [acList_append hA, ACExpr.acList_leaves hA ρ a ha, ACExpr.acList_leaves hA ρ b hb]; rfl
  | .unit, h => nomatch h

theorem ACExpr.acList_leaves_unit (hA : ∀ a b c, f (f a b) c = f a (f b c)) (hL : ∀ a, f u a = a)
    (hR : ∀ a, f a u = a) (ρ : Nat → α) : ∀ e : ACExpr, (acList f ρ e.leaves).getD u = e.denote f u ρ
  | .atom _ => rfl
  | .op a b => by
    show (acList f ρ (a.leaves ++ b.leaves)).getD u = _
    rw [acList_append hA, acJoin_getD hL hR, ACExpr.acList_leaves_unit hA hL hR ρ a,
      ACExpr.acList_leaves_unit hA hL hR ρ b]; rfl
  | .unit => rfl

theorem acRemove_sound (hA : ∀ a b c, f (f a b) c = f a (f b c)) (hC : ∀ a b, f a b = f b a) (ρ : Nat → α)
    (x : Nat) : ∀ l l' : List Nat, acRemove x l = some l' →
      acList f ρ l = acJoin f (some (ρ x)) (acList f ρ l')
  | [], _, h => by cases h
  | y :: l, l', h => by
    unfold acRemove at h
    cases hd : Nat.decEq x y with
    | isTrue hxy =>
      simp only [hd] at h; cases h; subst hxy; rfl
    | isFalse _ =>
      simp only [hd] at h
      cases hr : acRemove x l with
      | none => rw [hr] at h; cases h
      | some l'' =>
        rw [hr] at h; cases h
        show acJoin f (some (ρ y)) (acList f ρ l) = acJoin f (some (ρ x)) (acJoin f (some (ρ y)) (acList f ρ l''))
        rw [acRemove_sound hA hC ρ x l l'' hr, ← acJoin_assoc hA, ← acJoin_assoc hA,
          acJoin_comm hC (some (ρ y))]

theorem acSameBag_sound (hA : ∀ a b c, f (f a b) c = f a (f b c)) (hC : ∀ a b, f a b = f b a) (ρ : Nat → α) :
    ∀ l m : List Nat, acSameBag l m = true → acList f ρ l = acList f ρ m
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | x :: l, m, h => by
    unfold acSameBag at h
    split at h
    · rename_i m' hr
      rw [acRemove_sound hA hC ρ x m m' hr]
      show acJoin f (some (ρ x)) (acList f ρ l) = _
      rw [acSameBag_sound hA hC ρ l m' h]
    · cases h

/-- **Soundness**: when neither tree has a unit leaf and the leaves match as bags, the two trees mean the same
thing. -/
theorem ACExpr.eq_of_sameBag (hA : ∀ a b c, f (f a b) c = f a (f b c)) (hC : ∀ a b, f a b = f b a)
    (ρ : Nat → α) (a b : ACExpr) (hn : (a.noUnit && b.noUnit) = true)
    (h : acSameBag a.leaves b.leaves = true) : a.denote f u ρ = b.denote f u ρ :=
  have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hn
  Option.some.inj (by
    rw [← ACExpr.acList_leaves hA ρ a ha, ← ACExpr.acList_leaves hA ρ b hb]
    exact acSameBag_sound hA hC ρ _ _ h)

/-- **Soundness with a unit**: when the operation has unit `u`, the unit leaves drop out and matching bags of the
remaining leaves are enough. -/
theorem ACExpr.eq_of_sameBag_unit (hA : ∀ a b c, f (f a b) c = f a (f b c)) (hC : ∀ a b, f a b = f b a)
    (hL : ∀ a, f u a = a) (hR : ∀ a, f a u = a) (ρ : Nat → α) (a b : ACExpr)
    (h : acSameBag a.leaves b.leaves = true) : a.denote f u ρ = b.denote f u ρ := by
  rw [← ACExpr.acList_leaves_unit hA hL hR ρ a, ← ACExpr.acList_leaves_unit hA hL hR ρ b,
    acSameBag_sound hA hC ρ _ _ h]

end AC

/-- Read an expression into a tree of the operation `op`, collecting atoms; subterms equal to the unit (when one is
given) become unit leaves. -/
partial def reifyAC (op : Expr) (unit? : Option Expr) (e : Expr) : StateT (Array Expr) MetaM (ACExpr × Expr) := do
  if e.isApp && e.appFn!.isApp && e.appFn!.appFn! == op then
    let (ra, ea) ← reifyAC op unit? e.appFn!.appArg!
    let (rb, eb) ← reifyAC op unit? e.appArg!
    return (.op ra rb, mkApp2 (mkConst ``ACExpr.op) ea eb)
  if let some u := unit? then
    if ← withReducible (isDefEq e u) then return (.unit, mkConst ``ACExpr.unit)
  let atoms ← get
  match ← atoms.findIdxM? (fun a => withReducible (isDefEq a e)) with
  | some i => return (.atom i, mkApp (mkConst ``ACExpr.atom) (mkNatLit i))
  | none =>
    set (atoms.push e)
    return (.atom atoms.size, mkApp (mkConst ``ACExpr.atom) (mkNatLit atoms.size))

/-- Addition in any `Lean.Grind` semiring groups freely, so `constructive_ac` can regroup and reorder sums there,
including rings whose products need not commute. -/
instance semiringAddAssociative {α : Type} [Lean.Grind.Semiring α] : Std.Associative (α := α) (· + ·) :=
  ⟨Lean.Grind.Semiring.add_assoc⟩

/-- Addition in any `Lean.Grind` semiring commutes, so `constructive_ac` can reorder sums there. -/
instance semiringAddCommutative {α : Type} [Lean.Grind.Semiring α] : Std.Commutative (α := α) (· + ·) :=
  ⟨Lean.Grind.Semiring.add_comm⟩

/-- Addition in any `Lean.Grind` additive commutative monoid (an `IntModule`, a table of values) groups freely, so
`constructive_ac` regroups sums there too. -/
instance addCommMonoidAddAssociative {M : Type} [Lean.Grind.AddCommMonoid M] : Std.Associative (α := M) (· + ·) :=
  ⟨Lean.Grind.AddCommMonoid.add_assoc⟩

/-- Addition in any `Lean.Grind` additive commutative monoid commutes, so `constructive_ac` reorders sums there. -/
instance addCommMonoidAddCommutative {M : Type} [Lean.Grind.AddCommMonoid M] : Std.Commutative (α := M) (· + ·) :=
  ⟨Lean.Grind.AddCommMonoid.add_comm⟩

/-- Multiplication in any `Lean.Grind` semiring groups freely, so a product along a list is an aggregate like any other. -/
instance instAssociativeMultiplication {α : Type} [Lean.Grind.Semiring α] : Std.Associative (α := α) (· * ·) :=
  ⟨Lean.Grind.Semiring.mul_assoc⟩

/-- Multiplication in a commutative `Lean.Grind` semiring ignores order. -/
instance instCommutativeMultiplication {α : Type} [Lean.Grind.CommSemiring α] : Std.Commutative (α := α) (· * ·) :=
  ⟨Lean.Grind.CommSemiring.mul_comm⟩

/-- 1 is the unit of multiplication in any `Lean.Grind` semiring. -/
instance instIdentityMultiplication {α : Type} [Lean.Grind.Semiring α] : Std.LawfulIdentity (α := α) (· * ·) 1 where
  left_id := Lean.Grind.Semiring.one_mul
  right_id := Lean.Grind.Semiring.mul_one

/-- **constructive_ac**: close `lhs = rhs` when the two sides are equal up to grouping and order of one operation
that has `Std.Associative` and `Std.Commutative` instances (the same interface as core's `ac_rfl`), and, when the
operation also has a `Std.LawfulIdentity` instance, up to dropping copies of its unit; without choice.
It takes the first operation with both instances that heads a side, left side first, so a goal with a product on the left
and a sum on the right is read as a product. -/
elab "constructive_ac" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  let some (α, lhs, rhs) := ty.eq? | throwError "constructive_ac: the goal is not an equation: {ty}"
  let u ← getDecLevel α
  let candidates := [lhs, rhs].filterMap fun e => if e.isApp && e.appFn!.isApp then some e.appFn!.appFn! else none
  let mut found : Option (Expr × Expr × Expr) := none
  for op in candidates do
    if found.isNone then
      if let some iA ← synthInstance? (mkAppN (mkConst ``Std.Associative [u.succ]) #[α, op]) then
        if let some iC ← synthInstance? (mkAppN (mkConst ``Std.Commutative [u.succ]) #[α, op]) then
          found := some (op, iA, iC)
  let some (op, iA, iC) := found
    | throwError "constructive_ac: no operation with Std.Associative and Std.Commutative instances heads either side"
  -- the unit, if the operation has one
  let unitMV ← mkFreshExprMVar α
  let iU? ← synthInstance? (mkAppN (mkConst ``Std.LawfulIdentity [u.succ]) #[α, op, unitMV])
  let unit? ← match iU? with
    | some _ => pure (some (← instantiateMVars unitMV))
    | none => pure none
  let (((ra, ea), (rb, eb)), atoms) ← (do return (← reifyAC op unit? lhs, ← reifyAC op unit? rhs)).run #[]
  unless acSameBag ra.leaves rb.leaves do
    throwError "constructive_ac: the two sides differ after regrouping, reordering and dropping the unit"
  let atomList ← mkListLit α atoms.toList
  let ρ ← withLocalDeclD `i (mkConst ``Nat) fun i => do
    mkLambdaFVars #[i] (mkAppN (mkConst ``atomAt [u]) #[α, lhs, atomList, i])
  let hA := mkAppN (mkConst ``Std.Associative.assoc [u.succ]) #[α, op, iA]
  let hC := mkAppN (mkConst ``Std.Commutative.comm [u.succ]) #[α, op, iC]
  let pf ← match unit?, iU? with
    | some uE, some iU =>
      let hL ← mkAppOptM ``Std.LawfulLeftIdentity.left_id #[α, α, op, uE, ← mkAppOptM ``Std.LawfulIdentity.toLawfulLeftIdentity #[α, op, uE, iU]]
      let hR ← mkAppOptM ``Std.LawfulRightIdentity.right_id #[α, α, op, uE, ← mkAppOptM ``Std.LawfulIdentity.toLawfulRightIdentity #[α, op, uE, iU]]
      pure (mkAppN (mkConst ``ACExpr.eq_of_sameBag_unit [u]) #[α, op, uE, hA, hC, hL, hR, ρ, ea, eb,
        ← mkEqRefl (mkConst ``Bool.true)])
    | _, _ =>
      pure (mkAppN (mkConst ``ACExpr.eq_of_sameBag [u]) #[α, op, lhs, hA, hC, ρ, ea, eb,
        ← mkEqRefl (mkConst ``Bool.true), ← mkEqRefl (mkConst ``Bool.true)])
  -- The trees were read from the goal itself, so the proof's type unfolds to the goal; the kernel checks that
  -- (fast), rather than the elaborator's `isDefEq` (slow on long chains: 3 s at 40 elements).
  goal.assign (← mkExpectedTypeHint pf ty)

/-! ## 6. Linear comparisons: `constructive_linarith`

  For the steps core's `omega` and `grind` take on linear comparisons of integers and whole numbers. The goal is
  negated and every comparison in context is read as `0 ≤ linear form`; Fourier–Motzkin elimination (searching, not
  proving) finds whole-number multiples of them whose sum is a negative number, and that sum is then checked by
  `constructive_ring`. The search needs no proof; the only facts used are core's order lemmas on `Int`, which use
  `propext` at most. Unlike `omega` it does not reason about remainders, division or truncated subtraction (those
  stay atoms), and it reads products with a numeral as linear and other products as atoms. -/

/-- The last step of a linear-arithmetic certificate: a sum that is at least zero and equals a negative number. -/
theorem lin_contra {S k : Int} (h : 0 ≤ S) (e : S = k) (hk : decide (0 ≤ k) = false) : False :=
  of_decide_eq_false hk (e ▸ h)

/-- Rounding a whole-number comparison: if 0 ≤ g·T + c with g > 0 and c = g·q + r, 0 ≤ r < g, then 0 ≤ T + q. Over the
    whole numbers a fact whose coefficients share a factor g can drop the remainder of its constant; this is the step
    that lets the search see that 2x + 1 = 2y has no whole-number answer. -/
theorem lin_tighten {e T g c q r : Int} (hg : 0 < g) (he : e = g * T + c) (h : 0 ≤ e) (hc : c = g * q + r)
    (_hr0 : 0 ≤ r) (hr : r < g) : 0 ≤ T + q := by
  match Int.decLe 0 (T + q) with
  | isTrue hp => exact hp
  | isFalse hn =>
    exfalso
    have h1 : T + q + 1 ≤ 0 := Int.add_one_le_of_lt (Int.lt_of_not_ge hn)
    have h2 : g * (T + q + 1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hg) h1
    have h3 : e + g = g * (T + q + 1) + r := by rw [he, hc]; constructive_ring
    have h4 : e + g ≤ r := by
      rw [h3]; have := Int.add_le_add_right h2 r; rwa [Int.zero_add] at this
    have h5 : g ≤ r := Int.le_trans (Int.le_add_of_nonneg_left h) h4
    exact absurd (Int.lt_of_lt_of_le hr h5) (Int.lt_irrefl r)

/-- A linear form over numbered atoms: coefficient per atom, and a constant. -/
structure LinForm where
  coeffs : Array Int
  const : Int
deriving Inhabited

namespace LinForm
def get (f : LinForm) (j : Nat) : Int := f.coeffs.getD j 0
def scale (c : Int) (f : LinForm) : LinForm := ⟨f.coeffs.map (c * ·), c * f.const⟩
def add (f g : LinForm) : LinForm :=
  let n := max f.coeffs.size g.coeffs.size
  ⟨(List.range n).toArray.map (fun j => f.get j + g.get j), f.const + g.const⟩
def atom (j : Nat) : LinForm := ⟨(List.range (j + 1)).toArray.map (fun i => if i = j then 1 else 0), 0⟩
def const' (c : Int) : LinForm := ⟨#[], c⟩
def isConst (f : LinForm) : Bool := f.coeffs.toList.all (fun c => decide (c = 0))
end LinForm

/-- Atoms seen so far, and which of them are casts of whole numbers (known to be at least zero). -/
structure LinState where
  atoms : Array Expr := #[]

/-- `(n : Int)` for a whole number `n`. -/
def mkIntCast (n : Expr) : Expr := mkApp3 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt) n

partial def linAtom (e : Expr) : StateT LinState MetaM LinForm := do
  let s ← get
  match ← s.atoms.findIdxM? (fun a => withReducible (isDefEq a e)) with
  | some i => return LinForm.atom i
  | none => set { s with atoms := s.atoms.push e }; return LinForm.atom s.atoms.size

/-- Read an integer expression as a linear form (products with a numeral are linear; other products are atoms). -/
partial def linearize (e : Expr) : StateT LinState MetaM LinForm := do
  let e ← instantiateMVars e
  if let some n := e.int? then return LinForm.const' n
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← linearize a).add (← linearize b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← linearize a).add ((← linearize b).scale (-1))
  | (``Neg.neg, #[_, _, a]) => return (← linearize a).scale (-1)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if let some c := a.int? then return (← linearize b).scale c
    if let some c := b.int? then return (← linearize a).scale c
    -- a product of two sums: multiply out; each product of two atoms becomes one atom, written with the smaller
    -- index first so the same monomial always reads the same (the ring prover checks the final sum anyway)
    let la ← linearize a
    let lb ← linearize b
    if la.isConst then return lb.scale la.const
    if lb.isConst then return la.scale lb.const
    let mut acc := LinForm.const' (la.const * lb.const)
    acc := acc.add ({ lb with const := 0 }.scale la.const)
    acc := acc.add ({ la with const := 0 }.scale lb.const)
    for i in [0:la.coeffs.size] do
      for j in [0:lb.coeffs.size] do
        let c := la.get i * lb.get j
        if c = 0 then continue
        let atoms := (← get).atoms
        let (x, y) := if i ≤ j then (atoms[i]!, atoms[j]!) else (atoms[j]!, atoms[i]!)
        let m ← linAtom (← mkAppM ``HMul.hMul #[x, y])
        acc := acc.add (m.scale c)
    return acc
  | (``Nat.cast, #[_, _, n]) =>
    if let some c := n.nat? then return LinForm.const' c
    match n.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← linearize (mkIntCast a)).add (← linearize (mkIntCast b))
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      if let some c := a.nat? then return (← linearize (mkIntCast b)).scale c
      if let some c := b.nat? then return (← linearize (mkIntCast a)).scale c
      linAtom e
    | (``Nat.succ, #[a]) => return (← linearize (mkIntCast a)).add (LinForm.const' 1)
    | _ => linAtom e
  | _ => linAtom e

/-- One fact `0 ≤ e` with its proof, and the record of which input facts (with what multiples) made it. -/
structure LinFact where
  form : LinForm
  comb : Array Nat

/-- Fourier–Motzkin: eliminate atoms one at a time, keeping the multiples of the input facts. -/
partial def fourierMotzkin (facts : Array LinFact) (nAtoms : Nat) (fuel : Nat := 4000) : Option (Array Nat) := Id.run do
  let mut cur := facts
  for f in cur do
    if f.form.isConst && f.form.const < 0 then return some f.comb
  for j in List.range nAtoms do
    let pos := cur.filter (fun f => f.form.get j > 0)
    let neg := cur.filter (fun f => f.form.get j < 0)
    let zero := cur.filter (fun f => decide (f.form.get j = 0))
    let mut next := zero
    for p in pos do
      for q in neg do
        let a := (q.form.get j).natAbs
        let b := (p.form.get j).natAbs
        let g := Nat.gcd a b
        let a := a / g
        let b := b / g
        let form := (p.form.scale a).add (q.form.scale b)
        let n := max p.comb.size q.comb.size
        let comb := (List.range n).toArray.map (fun i => a * p.comb.getD i 0 + b * q.comb.getD i 0)
        if form.isConst && form.const < 0 then return some comb
        next := next.push ⟨form, comb⟩
    if next.size > fuel then return none
    cur := next
  return none

/-- Turn a hypothesis into facts `0 ≤ e` (with proofs), if it is a comparison of integers. -/
partial def factsOf (h : Expr) (ty : Expr) : MetaM (Array (Expr × Expr)) := do
  let ty ← instantiateMVars ty
  let isInt (t : Expr) : MetaM Bool := isDefEq t (mkConst ``Int)
  let isNat (t : Expr) : MetaM Bool := isDefEq t (mkConst ``Nat)
  match ty.getAppFnArgs with
  | (``GE.ge, #[t, i, a, b]) => factsOf h (mkApp4 (mkConst ``LE.le [0]) t i b a)
  | (``GT.gt, #[t, i, a, b]) => factsOf h (mkApp4 (mkConst ``LT.lt [0]) t i b a)
  | (``LE.le, #[t, _, a, b]) =>
    if ← isInt t then return #[(← mkAppM ``HSub.hSub #[b, a], ← mkAppM ``Int.sub_nonneg_of_le #[h])]
    else if ← isNat t then
      factsOf (← mkAppM ``Iff.mpr #[mkApp2 (mkConst ``Int.ofNat_le) a b, h]) (← mkAppM ``LE.le #[mkIntCast a, mkIntCast b])
    else return #[]
  | (``LT.lt, #[t, _, a, b]) =>
    if ← isInt t then
      let a1 ← mkAppM ``HAdd.hAdd #[a, mkIntLit 1]
      return #[(← mkAppM ``HSub.hSub #[b, a1], ← mkAppM ``Int.sub_nonneg_of_le #[← mkAppM ``Int.add_one_le_of_lt #[h]])]
    else if ← isNat t then
      factsOf (← mkAppM ``Iff.mpr #[mkApp2 (mkConst ``Int.ofNat_lt) a b, h]) (← mkAppM ``LT.lt #[mkIntCast a, mkIntCast b])
    else return #[]
  | (``Eq, #[t, a, b]) =>
    if ← isInt t then
      return #[(← mkAppM ``HSub.hSub #[b, a], ← mkAppM ``Int.sub_nonneg_of_le #[← mkAppM ``Int.le_of_eq #[h]]),
               (← mkAppM ``HSub.hSub #[a, b], ← mkAppM ``Int.sub_nonneg_of_le #[← mkAppM ``Int.le_of_eq #[← mkEqSymm h]])]
    else if ← isNat t then
      factsOf (← mkAppM ``congrArg #[mkConst ``Int.ofNat, h]) (← mkEq (mkIntCast a) (mkIntCast b))
    else return #[]
  | (``Not, #[p]) =>
    let p := match p.getAppFnArgs with
      | (``GE.ge, #[t, i, a, b]) => mkApp4 (mkConst ``LE.le [0]) t i b a
      | (``GT.gt, #[t, i, a, b]) => mkApp4 (mkConst ``LT.lt [0]) t i b a
      | _ => p
    match p.getAppFnArgs with
    | (``LE.le, #[t, _, a, b]) =>
      if ← isInt t then factsOf (← mkAppM ``Int.lt_of_not_ge #[h]) (← mkAppM ``LT.lt #[b, a])
      else if ← isNat t then factsOf (← mkAppM ``Nat.lt_of_not_le #[h]) (← mkAppM ``LT.lt #[b, a])
      else return #[]
    | (``LT.lt, #[t, _, a, b]) =>
      if ← isInt t then factsOf (← mkAppM ``Int.le_of_not_gt #[h]) (← mkAppM ``LE.le #[b, a])
      else if ← isNat t then factsOf (← mkAppM ``Nat.le_of_not_lt #[h]) (← mkAppM ``LE.le #[b, a])
      else return #[]
    | _ => return #[]
  | _ => return #[]

/-- A fact `0 ≤ e` kept with its linear form and its proof, for the rounding search. -/
structure TFact where
  form : LinForm
  e : Expr
  pf : Expr

/-- The floor of c / g for g > 0, and the remainder. -/
def floorDivMod (c : Int) (g : Nat) : Int × Int :=
  let q : Int := if c ≥ 0 then (c.toNat / g : Nat) else -(((-c).toNat + g - 1) / g : Nat)
  (q, c - g * q)

/-- The integer expression Σ cᵢ·atomᵢ for a list of coefficients over the atoms. -/
def linExpr (atoms : Array Expr) (coeffs : Array Int) : MetaM Expr := do
  let mut acc : Option Expr := none
  for i in [0:coeffs.size] do
    let c := coeffs[i]!
    if c = 0 then continue
    let t ← mkAppM ``HMul.hMul #[toExpr c, atoms[i]!]
    match acc with
    | some a => acc := some (← mkAppM ``HAdd.hAdd #[a, t])
    | none => acc := some t
  return acc.getD (toExpr (0 : Int))

/-- Divide a fact's coefficients by their common factor g > 1 and round its constant down (`lin_tighten`). -/
def tightenFact (atoms : Array Expr) (f : TFact) : TacticM TFact := do
  let g := f.form.coeffs.foldl (fun acc c => Nat.gcd acc c.natAbs) 0
  if g ≤ 1 then return f
  let coeffs := f.form.coeffs.map (fun c => c / (g : Int))
  let T ← linExpr atoms coeffs
  let c := f.form.const
  let (q, r) := floorDivMod c g
  let gE : Expr := toExpr (g : Int)
  let cE : Expr := toExpr c
  let qE : Expr := toExpr q
  let rE : Expr := toExpr r
  let heTy ← mkEq f.e (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[gE, T], cE])
  let he ← mkFreshExprMVar heTy
  let rest ← Tactic.run he.mvarId! (evalTactic (← `(tactic|
    ((try simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.natCast_succ]); constructive_ring))))
  unless rest.isEmpty do throwError "constructive_linarith: rounding step did not check"
  let hg ← mkDecideProof (← mkAppM ``LT.lt #[toExpr (0 : Int), gE])
  let hc ← mkDecideProof (← mkEq cE (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[gE, qE], rE]))
  let hr0 ← mkDecideProof (← mkAppM ``LE.le #[toExpr (0 : Int), rE])
  let hr ← mkDecideProof (← mkAppM ``LT.lt #[rE, gE])
  let pf ← mkAppOptM ``lin_tighten #[f.e, T, gE, cE, qE, rE, hg, ← instantiateMVars he, f.pf, hc, hr0, hr]
  let e ← mkAppM ``HAdd.hAdd #[T, qE]
  return ⟨⟨coeffs, q⟩, e, pf⟩

/-- How a fact of the rounding search was made: an input fact, a sum of two facts with whole multiples, or a fact
divided by the common factor of its coefficients with its constant rounded down. -/
inductive TDeriv where
  | inp (i : Nat)
  | lin (a : Nat) (p : TDeriv) (b : Nat) (q : TDeriv)
  | tight (p : TDeriv)

/-- A fact of the rounding search: its linear form and how it was made (no proof yet). -/
structure SFact where
  form : LinForm
  d : TDeriv

/-- Divide by the common factor of the coefficients and round the constant down (on forms only). -/
def SFact.tighten (f : SFact) : SFact :=
  let g := f.form.coeffs.foldl (fun acc c => Nat.gcd acc c.natAbs) 0
  if g ≤ 1 then f else ⟨⟨f.form.coeffs.map (fun c => c / (g : Int)), (floorDivMod f.form.const g).1⟩, .tight f.d⟩

/-- Fourier–Motzkin over the whole numbers with rounding after every step, on linear forms only; the facts record
how they were made, and only the one that ends in a contradiction gets a proof (`buildTFact`). The next atom to
eliminate has coefficient ±1 in an equality (a pair e ≥ 0, −e ≥ 0) when one does (the equality step of the omega
test); otherwise it is the one making the fewest new facts. -/
partial def tightSearchForms (forms : Array LinForm) (n : Nat) (fuel : Nat := 1500) : Option SFact := Id.run do
  let mut cur : Array SFact := (List.range forms.size).toArray.map (fun i => SFact.tighten ⟨forms[i]!, .inp i⟩)
  for f in cur do
    if f.form.isConst && f.form.const < 0 then return some f
  let mut left : List Nat := List.range n
  for _ in List.range n do
    let isEq (f : SFact) : Bool := cur.any (fun g =>
      decide (g.form.const = -f.form.const) && (List.range n).all (fun i => decide (g.form.get i = -f.form.get i)))
    let unitEq (j : Nat) : Bool := cur.any (fun f => decide ((f.form.get j).natAbs = 1) && isEq f)
    let cost (j : Nat) : Nat :=
      (cur.filter (fun f => f.form.get j > 0)).size * (cur.filter (fun f => f.form.get j < 0)).size
    -- (written with Option's own functions rather than a `match`, which would share a matcher whose proofs use choice)
    let pick (l : List Nat) : Option Nat :=
      l.head?.map (fun j0 => l.tail.foldl (fun b k => if cost k < cost b then k else b) j0)
    let jo : Option Nat := (pick (left.filter unitEq)).orElse (fun _ => pick left)
    if jo.isNone then break
    let j := jo.getD 0
    left := left.filter (fun k => k != j)
    let pos := cur.filter (fun f => f.form.get j > 0)
    let neg := cur.filter (fun f => f.form.get j < 0)
    let mut next := cur.filter (fun f => decide (f.form.get j = 0))
    for p in pos do
      for q in neg do
        let a := (q.form.get j).natAbs
        let b := (p.form.get j).natAbs
        let g := Nat.gcd a b
        let a := a / g
        let b := b / g
        let f := SFact.tighten ⟨(p.form.scale a).add (q.form.scale b), .lin a p.d b q.d⟩
        if f.form.isConst && f.form.const < 0 then return some f
        next := next.push f
    if next.size > fuel then return none
    cur := next
  return none

/-- The proof of a fact of the rounding search, built from the record of how it was made. -/
partial def buildTFact (atoms : Array Expr) (facts : Array TFact) : TDeriv → TacticM TFact
  | .inp i => match facts[i]? with
    | some f => pure f
    | none => throwError "constructive_linarith: rounding search lost an input fact"
  | .tight d => do tightenFact atoms (← buildTFact atoms facts d)
  | .lin a d1 b d2 => do
    let p ← buildTFact atoms facts d1
    let q ← buildTFact atoms facts d2
    let ta ← mkAppM ``HMul.hMul #[toExpr (a : Int), p.e]
    let tb ← mkAppM ``HMul.hMul #[toExpr (b : Int), q.e]
    let pa ← mkExpectedTypeHint (← mkAppM ``Int.mul_nonneg #[← mkAppM ``Int.natCast_nonneg #[toExpr a], p.pf])
      (← mkAppM ``LE.le #[toExpr (0 : Int), ta])
    let pb ← mkExpectedTypeHint (← mkAppM ``Int.mul_nonneg #[← mkAppM ``Int.natCast_nonneg #[toExpr b], q.pf])
      (← mkAppM ``LE.le #[toExpr (0 : Int), tb])
    pure ⟨(p.form.scale a).add (q.form.scale b), ← mkAppM ``HAdd.hAdd #[ta, tb], ← mkAppM ``Int.add_nonneg #[pa, pb]⟩

/-- Fourier–Motzkin over the whole numbers with rounding: search on the forms, then prove the one fact found. -/
def tightSearch (atoms : Array Expr) (facts : Array TFact) : TacticM (Option TFact) := do
  match tightSearchForms (facts.map (·.form)) atoms.size with
  | none => return none
  | some f => return some (← buildTFact atoms facts f.d)

/-- Close the goal `False` from the integer comparisons in context, by a Fourier–Motzkin certificate checked with
`constructive_ring`. -/
def linarithCore (g : MVarId) : TacticM Unit := g.withContext do
  let mut raw : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    raw := raw ++ (← factsOf d.toExpr d.type)
  -- casts of whole numbers are at least zero
  let (forms, st) ← (raw.mapM (fun p => linearize p.1)).run {}
  let mut facts : Array (Expr × Expr) := raw
  let mut lin : Array LinForm := forms
  let mut st := st
  for a in st.atoms do
    if let (``Nat.cast, #[_, _, n]) := a.getAppFnArgs then
      let (f, st') ← (linearize a).run st
      st := st'
      facts := facts.push (a, mkApp (mkConst ``Int.natCast_nonneg) n)
      lin := lin.push f
  let inputs : Array LinFact := (List.range lin.size).toArray.map fun i =>
    ⟨lin[i]!, (List.range lin.size).toArray.map (fun j => if i = j then 1 else 0)⟩
  let some comb := fourierMotzkin inputs st.atoms.size
    | -- no plain combination: try again with rounding over the whole numbers
      let tf : Array TFact := (List.range lin.size).toArray.map fun i => ⟨lin[i]!, facts[i]!.1, facts[i]!.2⟩
      let some f ← tightSearch st.atoms tf
        | throwError "constructive_linarith: no combination of the comparisons in context gives a contradiction"
      let kE : Expr := toExpr f.form.const
      let eqG ← mkFreshExprMVar (← mkEq f.e kE)
      let rest ← Tactic.run eqG.mvarId! (evalTactic (← `(tactic|
        ((try simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.natCast_succ]); constructive_ring))))
      unless rest.isEmpty do throwError "constructive_linarith: the rounded certificate did not check"
      let hk ← mkEqRefl (mkConst ``Bool.false)
      g.assign (← mkAppOptM ``lin_contra #[f.e, kE, f.pf, eqG, hk])
      return
  -- build 0 ≤ S and S = k
  let mut sumE : Option Expr := none
  let mut sumPf : Option Expr := none
  let mut k : Int := 0
  for i in List.range facts.size do
    let c := comb.getD i 0
    if decide (c = 0) then continue
    let (e, pf) := facts[i]!
    let cE : Expr := toExpr (c : Int)
    let term ← mkAppM ``HMul.hMul #[cE, e]
    let tpf ← mkAppM ``Int.mul_nonneg #[← mkAppM ``Int.natCast_nonneg #[toExpr c], pf]
    let tpf ← mkExpectedTypeHint tpf (← mkAppM ``LE.le #[mkIntLit 0, term])
    k := k + c * lin[i]!.const
    match sumE, sumPf with
    | some s, some sp =>
      let s' ← mkAppM ``HAdd.hAdd #[s, term]
      sumE := some s'; sumPf := some (← mkAppM ``Int.add_nonneg #[sp, tpf])
    | _, _ => sumE := some term; sumPf := some tpf
  let some S := sumE | throwError "constructive_linarith: empty certificate"
  let some hS := sumPf | throwError "constructive_linarith: empty certificate"
  let kE : Expr := toExpr k
  let eqG ← mkFreshExprMVar (← mkEq S kE)
  let rest ← Tactic.run eqG.mvarId! (evalTactic (← `(tactic|
    ((try simp only [Int.natCast_add, Int.natCast_mul, Int.cast_ofNat_Int, Int.natCast_succ]); constructive_ring))))
  unless rest.isEmpty do throwError "constructive_linarith: the certificate did not check"
  let hk ← mkEqRefl (mkConst ``Bool.false)
  g.assign (← mkAppOptM ``lin_contra #[S, kE, hS, eqG, hk])



/-- The atoms the comparisons in context are read over. -/
def linAtomsOf (g : MVarId) : MetaM (Array Expr) := g.withContext do
  let mut raw : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    raw := raw ++ (← factsOf d.toExpr d.type)
  let (_, st) ← (raw.mapM (fun p => linearize p.1)).run {}
  return st.atoms

/-- For each whole-number atom `x / m` or `x % m` with a numeral `m > 0`, add `m * (x / m) + x % m = x` and
`x % m < m` (true facts, no case split). -/
def addDivModFacts (g : MVarId) : MetaM MVarId := do
  let mut g := g
  let mut seen : Array (Expr × Nat) := #[]
  for a in ← linAtomsOf g do
    let some (x, m) := (match a.getAppFnArgs with
      | (``Nat.cast, #[_, _, n]) => match n.getAppFnArgs with
        | (``HDiv.hDiv, #[_, _, _, _, x, m]) => some (x, m)
        | (``HMod.hMod, #[_, _, _, _, x, m]) => some (x, m)
        | _ => none
      | _ => none) | continue
    let some mv := m.nat? | continue
    if decide (mv = 0) then continue
    if ← seen.anyM (fun (y, k) => return decide (k = mv) && (← isDefEq y x)) then continue
    seen := seen.push (x, mv)
    g ← g.withContext do
      let e1 := mkApp2 (mkConst ``Nat.div_add_mod) x m
      let e2 := mkApp3 (mkConst ``Nat.mod_lt) x m (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit 0, m]))
      let g ← g.assert `hDivMod (← inferType e1) e1
      let (_, g) ← g.intro1P
      let g ← g.assert `hModLt (← inferType e2) e2
      let (_, g) ← g.intro1P
      pure g
  return g

/-- Split on each truncated difference `a - b` of whole numbers (`b ≤ a` or not), then run the search; at most
`depth` splits. -/
partial def linarithSplit (g : MVarId) (done : Array Expr) (depth : Nat) : TacticM Unit := do
  if depth > 0 then
    for a in ← linAtomsOf g do
      let some (x, y) := (match a.getAppFnArgs with
        | (``Nat.cast, #[_, _, n]) => match n.getAppFnArgs with
          | (``HSub.hSub, #[_, _, _, _, x, y]) => some (x, y)
          | _ => none
        | _ => none) | continue
      if ← done.anyM (fun d => isDefEq d a) then continue
      let gs ← g.apply (← mkAppOptM ``Decidable.byCases #[← mkAppM ``LE.le #[y, x], mkConst ``False, none])
      let [gT, gF] := gs | throwError "constructive_linarith: could not split on {a}"
      let (h, gT) ← gT.intro1P
      let gT ← gT.withContext do
        let e := mkApp3 (mkConst ``Nat.sub_add_cancel) x y (mkFVar h)
        let gT ← gT.assert `hSub (← inferType e) e
        pure (← gT.intro1P).2
      let (h, gF) ← gF.intro1P
      let gF ← gF.withContext do
        let e ← mkAppM ``Nat.sub_eq_zero_of_le #[← mkAppM ``Nat.le_of_lt #[← mkAppM ``Nat.lt_of_not_le #[mkFVar h]]]
        let gF ← gF.assert `hSub (← inferType e) e
        pure (← gF.intro1P).2
      linarithSplit gT (done.push a) (depth - 1)
      linarithSplit gF (done.push a) (depth - 1)
      return
  linarithCore g

/-! ## 7. Linear comparisons in an ordered field -/


/-! ### Clearing number denominators -/

/-- An expression in a field: a ring tree plus inverses and quotients by a numeral or an atom. -/
inductive FExpr where
  | atom : Nat → FExpr
  | num : Nat → FExpr
  | add : FExpr → FExpr → FExpr
  | mul : FExpr → FExpr → FExpr
  | neg : FExpr → FExpr
  | sub : FExpr → FExpr → FExpr
  | pow : FExpr → Nat → FExpr
  | invNum : Nat → FExpr
  | invAtom : Nat → FExpr
  | divNum : FExpr → Nat → FExpr
  | divAtom : FExpr → Nat → FExpr
  deriving Repr, Inhabited

section FDenote
universe u
variable {α : Type u} [Field α]

def FExpr.denote (ρ : Nat → α) : FExpr → α
  | .atom i => ρ i
  | .num n => OfNat.ofNat n
  | .add a b => a.denote ρ + b.denote ρ
  | .mul a b => a.denote ρ * b.denote ρ
  | .neg a => -a.denote ρ
  | .sub a b => a.denote ρ - b.denote ρ
  | .pow a n => a.denote ρ ^ n
  | .invNum n => (OfNat.ofNat n : α)⁻¹
  | .invAtom i => (ρ i)⁻¹
  | .divNum a n => a.denote ρ / OfNat.ofNat n
  | .divAtom a i => a.denote ρ / ρ i

/-- Atoms `2i` are `ρ i`, atoms `2i + 1` are its inverse. -/
def extEnv (ρ : Nat → α) : Nat → α
  | 0 => ρ 0
  | 1 => (ρ 0)⁻¹
  | k + 2 => extEnv (fun j => ρ (j + 1)) k

theorem extEnv_even (ρ : Nat → α) (i : Nat) : extEnv ρ (2 * i) = ρ i := by
  induction i generalizing ρ with
  | zero => rfl
  | succ i ih => exact ih (fun j => ρ (j + 1))

theorem extEnv_odd (ρ : Nat → α) (i : Nat) : extEnv ρ (2 * i + 1) = (ρ i)⁻¹ := by
  induction i generalizing ρ with
  | zero => rfl
  | succ i ih => exact ih (fun j => ρ (j + 1))

end FDenote

/-- The product of a list of numerals, as a ring tree. -/
def numProd : List Nat → RExpr
  | [] => .num 1
  | n :: l => .mul (.num n) (numProd l)

/-- A list repeated `n` times. -/
def repeatList (l : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => repeatList l n ++ l

/-- Clear the number denominators: `(numProd D) · e = body`, with `body` free of inverses of numerals. -/
def FExpr.clear : FExpr → List Nat × RExpr
  | .atom i => ([], .atom (2 * i))
  | .num n => ([], .num n)
  | .add a b => (a.clear.1 ++ b.clear.1,
      .add (.mul (numProd b.clear.1) a.clear.2) (.mul (numProd a.clear.1) b.clear.2))
  | .sub a b => (a.clear.1 ++ b.clear.1,
      .sub (.mul (numProd b.clear.1) a.clear.2) (.mul (numProd a.clear.1) b.clear.2))
  | .mul a b => (a.clear.1 ++ b.clear.1, .mul a.clear.2 b.clear.2)
  | .neg a => (a.clear.1, .neg a.clear.2)
  | .pow a n => (repeatList a.clear.1 n, .pow a.clear.2 n)
  | .invNum 0 => ([], .num 0)
  | .invNum (n + 1) => ([n + 1], .num 1)
  | .invAtom i => ([], .atom (2 * i + 1))
  | .divNum _ 0 => ([], .num 0)
  | .divNum a (n + 1) => (a.clear.1 ++ [n + 1], a.clear.2)
  | .divAtom a i => (a.clear.1, .mul a.clear.2 (.atom (2 * i + 1)))

/-- Every factor of a denominator list is at least one. -/
def allPos : List Nat → Bool
  | [] => true
  | n :: l => (n != 0) && allPos l

section ClearSound
universe u
variable {α : Type u} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

theorem numProd_append (σ : Nat → α) (l m : List Nat) :
    (numProd (l ++ m)).denote σ = (numProd l).denote σ * (numProd m).denote σ := by
  induction l with
  | nil => show (numProd m).denote σ = 1 * (numProd m).denote σ; rw [Semiring.one_mul]
  | cons n l ih =>
    show (OfNat.ofNat n : α) * (numProd (l ++ m)).denote σ = (OfNat.ofNat n * (numProd l).denote σ) * _
    rw [ih, Semiring.mul_assoc]

theorem numProd_repeat (σ : Nat → α) (l : List Nat) (n : Nat) :
    (numProd (repeatList l n)).denote σ = (numProd l).denote σ ^ n := by
  induction n with
  | zero => show (OfNat.ofNat 1 : α) = _ ^ 0; rw [Semiring.pow_zero]
  | succ n ih => show (numProd (repeatList l n ++ l)).denote σ = _; rw [numProd_append, ih, Semiring.pow_succ]

-- `mul_pow'`: the shared `OrderedFieldFacts.mul_pow`, one proof per fact (Dec 19, 2026).

theorem mul_inv_ofNat (n : Nat) : (OfNat.ofNat (n + 1) : α) * (OfNat.ofNat (n + 1) : α)⁻¹ = 1 :=
  Field.mul_inv_cancel (OrderedFieldFacts.ofNat_ne_zero n)

theorem inv_ofNat_zero : (OfNat.ofNat 0 : α)⁻¹ = 0 := Field.inv_zero

/-- Clearing is sound: the product of the denominators times the expression is the cleared body. -/
theorem FExpr.clear_sound (ρ : Nat → α) (e : FExpr) :
    (numProd e.clear.1).denote (extEnv ρ) * e.denote ρ = e.clear.2.denote (extEnv ρ) := by
  induction e with
  | atom i => show 1 * ρ i = extEnv ρ (2 * i); rw [Semiring.one_mul, extEnv_even]
  | num n => show (1 : α) * OfNat.ofNat n = OfNat.ofNat n; rw [Semiring.one_mul]
  | add a b iha ihb =>
    show (numProd (a.clear.1 ++ b.clear.1)).denote (extEnv ρ) * (a.denote ρ + b.denote ρ) =
      (numProd b.clear.1).denote (extEnv ρ) * a.clear.2.denote (extEnv ρ) +
        (numProd a.clear.1).denote (extEnv ρ) * b.clear.2.denote (extEnv ρ)
    rw [numProd_append, ← iha, ← ihb]; constructive_ring
  | sub a b iha ihb =>
    show (numProd (a.clear.1 ++ b.clear.1)).denote (extEnv ρ) * (a.denote ρ - b.denote ρ) =
      (numProd b.clear.1).denote (extEnv ρ) * a.clear.2.denote (extEnv ρ) -
        (numProd a.clear.1).denote (extEnv ρ) * b.clear.2.denote (extEnv ρ)
    rw [numProd_append, ← iha, ← ihb]; constructive_ring
  | mul a b iha ihb =>
    show (numProd (a.clear.1 ++ b.clear.1)).denote (extEnv ρ) * (a.denote ρ * b.denote ρ) =
      a.clear.2.denote (extEnv ρ) * b.clear.2.denote (extEnv ρ)
    rw [numProd_append, ← iha, ← ihb]; constructive_ring
  | neg a iha =>
    show (numProd a.clear.1).denote (extEnv ρ) * -a.denote ρ = -a.clear.2.denote (extEnv ρ)
    rw [← iha]; constructive_ring
  | pow a n iha =>
    show (numProd (repeatList a.clear.1 n)).denote (extEnv ρ) * a.denote ρ ^ n = a.clear.2.denote (extEnv ρ) ^ n
    rw [numProd_repeat, ← iha, OrderedFieldFacts.mul_pow]
  | invNum n =>
    cases n with
    | zero => show (1 : α) * (OfNat.ofNat 0 : α)⁻¹ = OfNat.ofNat 0; rw [inv_ofNat_zero, Semiring.one_mul]
    | succ n =>
      show (OfNat.ofNat (n + 1) * 1 : α) * (OfNat.ofNat (n + 1) : α)⁻¹ = 1
      rw [Semiring.mul_one, mul_inv_ofNat]
  | invAtom i => show (1 : α) * (ρ i)⁻¹ = extEnv ρ (2 * i + 1); rw [Semiring.one_mul, extEnv_odd]
  | divNum a n iha =>
    cases n with
    | zero =>
      show (1 : α) * (a.denote ρ / OfNat.ofNat 0) = OfNat.ofNat 0
      rw [Field.div_eq_mul_inv, inv_ofNat_zero, Semiring.mul_zero, Semiring.mul_zero]
    | succ n =>
      show (numProd (a.clear.1 ++ [n + 1])).denote (extEnv ρ) * (a.denote ρ / OfNat.ofNat (n + 1)) =
        a.clear.2.denote (extEnv ρ)
      rw [numProd_append, ← iha, Field.div_eq_mul_inv]
      show _ * (OfNat.ofNat (n + 1) * 1 : α) * _ = _
      have h := mul_inv_ofNat (α := α) n
      apply eq_of_sub_eq_mul_sub ((numProd a.clear.1).denote (extEnv ρ) * a.denote ρ) h
      constructive_ring
  | divAtom a i iha =>
    show (numProd a.clear.1).denote (extEnv ρ) * (a.denote ρ / ρ i) =
      a.clear.2.denote (extEnv ρ) * extEnv ρ (2 * i + 1)
    rw [extEnv_odd, ← iha, Field.div_eq_mul_inv]; constructive_ring

theorem allPos_append (l m : List Nat) (hl : allPos l = true) (hm : allPos m = true) : allPos (l ++ m) = true := by
  induction l with
  | nil => exact hm
  | cons n l ih =>
    simp only [List.cons_append, allPos, Bool.and_eq_true] at hl ⊢; exact ⟨hl.1, ih hl.2⟩

theorem allPos_repeat (l : List Nat) (hl : allPos l = true) (n : Nat) : allPos (repeatList l n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact allPos_append _ _ ih hl

theorem FExpr.clear_allPos (e : FExpr) : allPos e.clear.1 = true := by
  induction e with
  | atom | num | invAtom => rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb => exact allPos_append _ _ iha ihb
  | neg a iha => exact iha
  | pow a n iha => exact allPos_repeat _ iha n
  | invNum n => cases n <;> rfl
  | divNum a n iha => cases n with
    | zero => rfl
    | succ n => exact allPos_append _ _ iha rfl
  | divAtom a i iha => exact iha

theorem numProd_mul_nonneg (σ : Nat → α) (l : List Nat) {x : α} (hx : 0 ≤ x) : 0 ≤ (numProd l).denote σ * x := by
  induction l with
  | nil => show 0 ≤ (1 : α) * x; rw [Semiring.one_mul]; exact hx
  | cons n l ih =>
    show 0 ≤ (OfNat.ofNat n * (numProd l).denote σ : α) * x
    rw [Semiring.mul_assoc]; exact OrderedFieldFacts.ofNat_mul_nonneg n ih

theorem numProd_mul_pos (σ : Nat → α) (l : List Nat) (hl : allPos l = true) {x : α} (hx : 0 < x) :
    0 < (numProd l).denote σ * x := by
  induction l with
  | nil => show 0 < (1 : α) * x; rw [Semiring.one_mul]; exact hx
  | cons n l ih =>
    simp only [allPos, Bool.and_eq_true] at hl
    show 0 < (OfNat.ofNat n * (numProd l).denote σ : α) * x
    rw [Semiring.mul_assoc]
    cases n with
    | zero => exact absurd hl.1 (by decide)
    | succ n => exact OrderedFieldFacts.ofNat_mul_pos n (ih hl.2)

/-- A hypothesis `a ≤ b`, read as `0 ≤ body` with the number denominators cleared. -/
theorem fact_le (ρ : Nat → α) (a b : FExpr) (h : a.denote ρ ≤ b.denote ρ) :
    0 ≤ (FExpr.sub b a).clear.2.denote (extEnv ρ) := by
  rw [← FExpr.clear_sound]; exact numProd_mul_nonneg _ _ (OrderedFieldFacts.sub_nonneg_of_le h)

/-- A hypothesis `a < b`, read as `0 < body`. -/
theorem fact_lt (ρ : Nat → α) (a b : FExpr) (h : a.denote ρ < b.denote ρ) :
    0 < (FExpr.sub b a).clear.2.denote (extEnv ρ) := by
  rw [← FExpr.clear_sound]; exact numProd_mul_pos _ _ (FExpr.clear_allPos _) (OrderedFieldFacts.sub_pos_of_lt h)

theorem t_smul_nn (σ : Nat → α) (c : Nat) {x : RExpr} (h : 0 ≤ x.denote σ) : 0 ≤ (RExpr.mul (.num c) x).denote σ :=
  OrderedFieldFacts.ofNat_mul_nonneg c h

theorem t_smul_pos (σ : Nat → α) (c : Nat) {x : RExpr} (h : 0 < x.denote σ) :
    0 < (RExpr.mul (.num (c + 1)) x).denote σ := OrderedFieldFacts.ofNat_mul_pos c h

theorem t_add_nn (σ : Nat → α) {x y : RExpr} (h1 : 0 ≤ x.denote σ) (h2 : 0 ≤ y.denote σ) :
    0 ≤ (RExpr.add x y).denote σ := OrderedFieldFacts.add_nonneg h1 h2

theorem t_add_pn (σ : Nat → α) {x y : RExpr} (h1 : 0 < x.denote σ) (h2 : 0 ≤ y.denote σ) :
    0 < (RExpr.add x y).denote σ := OrderedFieldFacts.add_pos_of_pos_of_nonneg h1 h2

theorem t_add_np (σ : Nat → α) {x y : RExpr} (h1 : 0 ≤ x.denote σ) (h2 : 0 < y.denote σ) :
    0 < (RExpr.add x y).denote σ := OrderedFieldFacts.add_pos_of_nonneg_of_pos h1 h2

theorem t_add_pp (σ : Nat → α) {x y : RExpr} (h1 : 0 < x.denote σ) (h2 : 0 < y.denote σ) :
    0 < (RExpr.add x y).denote σ := OrderedFieldFacts.add_pos_of_pos_of_nonneg h1 (OrderedFieldFacts.le_of_lt h2)

/-- The last step: a sum at least zero that equals a negative number. -/
theorem t_contra_nn (σ : Nat → α) (S : RExpr) (k : Nat) (h : 0 ≤ S.denote σ)
    (hc : RExpr.check S (.neg (.num (k + 1))) = true) : False := by
  have e := RExpr.eq_of_check σ _ _ hc
  rw [e] at h
  have := OrderedFieldFacts.add_pos_of_nonneg_of_pos h (OrderedFieldFacts.ofNat_pos (α := α) k)
  have z : -(OfNat.ofNat (k + 1) : α) + OfNat.ofNat (k + 1) = 0 := Ring.neg_add_cancel _
  exact OrderedFieldFacts.lt_irrefl (0 : α) (z ▸ this)

/-- The last step: a sum above zero that equals zero or a negative number. -/
theorem t_contra_pos (σ : Nat → α) (S : RExpr) (k : Nat) (h : 0 < S.denote σ)
    (hc : RExpr.check S (.neg (.num k)) = true) : False := by
  have e := RExpr.eq_of_check σ _ _ hc
  rw [e] at h
  have := OrderedFieldFacts.add_pos_of_pos_of_nonneg h (OrderedFieldFacts.ofNat_nonneg (α := α) k)
  have z : -(OfNat.ofNat k : α) + OfNat.ofNat k = 0 := Ring.neg_add_cancel _
  exact OrderedFieldFacts.lt_irrefl (0 : α) (z ▸ this)

end ClearSound

open Lean Meta Elab Tactic

/-- Read an expression of a field `α` into a field tree (as data and as a term), collecting atoms. -/
partial def reifyF (α : Expr) (e : Expr) : StateT (Array Expr) MetaM (FExpr × Expr) := do
  let atomIdx (x : Expr) : StateT (Array Expr) MetaM Nat := do
    let atoms ← get
    match ← atoms.findIdxM? (fun a => withReducible (isDefEq a x)) with
    | some i => return i
    | none => set (atoms.push x); return atoms.size
  let numeral? (x : Expr) : Option Nat :=
    if x.isAppOfArity ``OfNat.ofNat 3 && x.getArg! 0 == α then (x.getArg! 1).rawNatLit? else none
  let bin (c : Name) (k : FExpr → FExpr → FExpr) (a b : Expr) : StateT (Array Expr) MetaM (FExpr × Expr) := do
    let (ra, ea) ← reifyF α a
    let (rb, eb) ← reifyF α b
    return (k ra rb, mkApp2 (mkConst c) ea eb)
  let e ← instantiateMVars e
  if e.isAppOfArity ``HAdd.hAdd 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``FExpr.add .add (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``HMul.hMul 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``FExpr.mul .mul (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``HSub.hSub 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    return ← bin ``FExpr.sub .sub (e.getArg! 4) (e.getArg! 5)
  if e.isAppOfArity ``Neg.neg 3 && e.getArg! 0 == α then
    let (ra, ea) ← reifyF α (e.getArg! 2)
    return (.neg ra, mkApp (mkConst ``FExpr.neg) ea)
  if e.isAppOfArity ``HPow.hPow 6 && e.getArg! 0 == α then
    if let some n ← Meta.evalNat (← instantiateMVars (e.getArg! 5)) |>.run then
      let (ra, ea) ← reifyF α (e.getArg! 4)
      return (.pow ra n, mkApp2 (mkConst ``FExpr.pow) ea (mkNatLit n))
  if e.isAppOfArity ``HDiv.hDiv 6 && e.getArg! 0 == α && e.getArg! 1 == α then
    let (ra, ea) ← reifyF α (e.getArg! 4)
    let b := e.getArg! 5
    if let some n := numeral? b then return (.divNum ra n, mkApp2 (mkConst ``FExpr.divNum) ea (mkNatLit n))
    let j ← atomIdx b
    return (.divAtom ra j, mkApp2 (mkConst ``FExpr.divAtom) ea (mkNatLit j))
  if e.isAppOfArity ``Inv.inv 3 && e.getArg! 0 == α then
    let b := e.getArg! 2
    if let some n := numeral? b then return (.invNum n, mkApp (mkConst ``FExpr.invNum) (mkNatLit n))
    let j ← atomIdx b
    return (.invAtom j, mkApp (mkConst ``FExpr.invAtom) (mkNatLit j))
  if let some n := numeral? e then return (.num n, mkApp (mkConst ``FExpr.num) (mkNatLit n))
  let i ← atomIdx e
  return (.atom i, mkApp (mkConst ``FExpr.atom) (mkNatLit i))

/-- A polynomial with whole-number coefficients, for the search only: monomial (sorted atom numbers) ↦ coefficient. -/
abbrev MPoly := List (List Nat × Int)

def MPoly.addTerm (p : MPoly) (m : List Nat) (c : Int) : MPoly :=
  if decide (c = 0) then p else
  match p.find? (fun t => decide (t.1 = m)) with
  | some (_, d) => let r := p.filter (fun t => !decide (t.1 = m)); if decide (c + d = 0) then r else (m, c + d) :: r
  | none => (m, c) :: p

def MPoly.add (p q : MPoly) : MPoly := q.foldl (fun acc t => acc.addTerm t.1 t.2) p
def MPoly.scale (c : Int) (p : MPoly) : MPoly := if decide (c = 0) then [] else p.map (fun t => (t.1, c * t.2))
/-- Insertion sort of atom numbers by structural recursion (core's `mergeSort` reaches choice through
well-founded recursion). -/
def sortAtoms : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sortAtoms xs)
where
  insert (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def MPoly.mul (p q : MPoly) : MPoly :=
  p.foldl (fun acc t => q.foldl (fun acc u => acc.addTerm (sortAtoms (t.1 ++ u.1)) (t.2 * u.2)) acc) []

partial def RExpr.mpoly : RExpr → MPoly
  | .atom i => [([i], 1)]
  | .num n => if decide (n = 0) then [] else [([], n)]
  | .add a b => a.mpoly.add b.mpoly
  | .sub a b => a.mpoly.add (b.mpoly.scale (-1))
  | .neg a => a.mpoly.scale (-1)
  | .mul a b => a.mpoly.mul b.mpoly
  | .pow a n => (List.range n).foldl (fun acc _ => acc.mul a.mpoly) [([], 1)]

/-- A fact `0 ≤ form` or `0 < form` over numbered monomials, with the multiples of the input facts that made it. -/
structure FLinFact where
  form : LinForm
  comb : Array Nat
  strict : Bool

/-- Fourier–Motzkin with strict and weak facts. -/
def fourierMotzkinF (facts : Array FLinFact) (nVars : Nat) (fuel : Nat := 4000) : Option FLinFact := Id.run do
  let bad (f : FLinFact) : Bool := f.form.isConst && (f.form.const < 0 || (f.strict && decide (f.form.const = 0)))
  let mut cur := facts
  for f in cur do
    if bad f then return some f
  for j in List.range nVars do
    let pos := cur.filter (fun f => f.form.get j > 0)
    let neg := cur.filter (fun f => f.form.get j < 0)
    let mut next := cur.filter (fun f => decide (f.form.get j = 0))
    for p in pos do
      for q in neg do
        let a := (q.form.get j).natAbs
        let b := (p.form.get j).natAbs
        let g := Nat.gcd a b
        let a := a / g
        let b := b / g
        let form := (p.form.scale a).add (q.form.scale b)
        let n := max p.comb.size q.comb.size
        let comb := (List.range n).toArray.map (fun i => a * p.comb.getD i 0 + b * q.comb.getD i 0)
        let f : FLinFact := ⟨form, comb, p.strict || q.strict⟩
        if bad f then return some f
        next := next.push f
    if next.size > fuel then return none
    cur := next
  return none

/-- The comparisons of `α` in context, as `(a, b, strict, proof of a ≤ b or a < b)`. -/
partial def fieldFactsOf (α : Expr) (h : Expr) (ty : Expr) : MetaM (Array (Expr × Expr × Bool × Expr)) := do
  let ty ← instantiateMVars ty
  let isα (t : Expr) : MetaM Bool := withReducible (isDefEq t α)
  match ty.getAppFnArgs with
  | (``LE.le, #[t, _, a, b]) => if ← isα t then return #[(a, b, false, h)] else return #[]
  | (``LT.lt, #[t, _, a, b]) => if ← isα t then return #[(a, b, true, h)] else return #[]
  | (``GE.ge, #[t, _, a, b]) => if ← isα t then return #[(b, a, false, h)] else return #[]
  | (``GT.gt, #[t, _, a, b]) => if ← isα t then return #[(b, a, true, h)] else return #[]
  | (``Eq, #[t, a, b]) =>
    if ← isα t then
      return #[(a, b, false, ← mkAppM ``OrderedFieldFacts.le_of_eq #[h]), (b, a, false, ← mkAppM ``OrderedFieldFacts.le_of_eq #[← mkEqSymm h])]
    else return #[]
  | (``Not, #[p]) =>
    match p.getAppFnArgs with
    | (``LE.le, #[t, _, a, b]) | (``GE.ge, #[t, _, b, a]) =>
      if ← isα t then return #[(b, a, true, ← mkAppM ``OrderedFieldFacts.lt_of_not_le #[h])] else return #[]
    | (``LT.lt, #[t, _, a, b]) | (``GT.gt, #[t, _, b, a]) =>
      if ← isα t then
        try return #[(b, a, false, ← mkAppM ``OrderedFieldFacts.le_of_not_lt #[h])] catch _ => return #[]
      else return #[]
    | _ => return #[]
  | (``And, #[p, q]) =>
    -- both halves of a conjunction (such as `-U ≤ u ∧ u ≤ U`) are facts too
    return (← fieldFactsOf α (mkApp3 (mkConst ``And.left) p q h) p) ++
      (← fieldFactsOf α (mkApp3 (mkConst ``And.right) p q h) q)
  | _ => return #[]

/-- Close `False` from the comparisons of the ordered field `α` in context. -/
def fieldLinarithCore (α : Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let u ← getDecLevel α
  let mut raw : Array (Expr × Expr × Bool × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    raw := raw ++ (← fieldFactsOf α d.toExpr d.type)
  if raw.isEmpty then throwError "constructive_linarith: no comparisons of {α} in context"
  let reifyAll : StateT (Array Expr) MetaM (Array ((FExpr × Expr) × (FExpr × Expr))) :=
    raw.mapM (fun r => do return (← reifyF α r.1, ← reifyF α r.2.1))
  let (trees, atoms) ← reifyAll.run #[]
  let d := raw[0]!.1
  let atomList ← mkListLit α atoms.toList
  let ρ ← withLocalDeclD `i (mkConst ``Nat) fun i =>
    mkLambdaFVars #[i] (mkAppN (mkConst ``atomAt [u]) #[α, d, atomList, i])
  let σ ← mkAppOptM ``extEnv #[α, none, ρ]
  -- each fact as 0 ≤ body or 0 < body
  let mut proofs : Array Expr := #[]
  let mut bodies : Array RExpr := #[]
  let mut stricts : Array Bool := #[]
  for i in List.range raw.size do
    let (_, _, strict, pf) := raw[i]!
    let ((fa, ea), (fb, eb)) := trees[i]!
    let lem := if strict then ``fact_lt else ``fact_le
    let p ← mkAppOptM lem #[α, none, none, none, none, none, none, ρ, ea, eb, pf]
    proofs := proofs.push p
    bodies := bodies.push (FExpr.sub fb fa).clear.2
    stricts := stricts.push strict
  -- monomials as variables
  let polys := bodies.map RExpr.mpoly
  let mut mons : Array (List Nat) := #[]
  for p in polys do
    for (m, _) in p do
      if !m.isEmpty && !(mons.contains m) then mons := mons.push m
  let forms : Array LinForm := polys.map fun (p : MPoly) =>
    ⟨mons.map (fun m => (p.find? (fun t => t.1 == m)).map (·.2) |>.getD 0),
     ((p.find? (fun t => t.1.isEmpty)).map (·.2)).getD 0⟩
  let inputs : Array FLinFact := (List.range forms.size).toArray.map fun i =>
    ⟨forms[i]!, (List.range forms.size).toArray.map (fun j => if i = j then 1 else 0), stricts[i]!⟩
  let some res := fourierMotzkinF inputs mons.size
    | throwError "constructive_linarith: no combination of the comparisons in context gives a contradiction"
  -- the sum of the multiples, with its proof
  let mut acc : Option (Expr × Expr × Bool × RExpr) := none   -- tree term, proof, strict, tree data
  for i in List.range raw.size do
    let c := res.comb.getD i 0
    if c == 0 then continue
    let bodyE := mkAppN (mkConst ``Prod.snd [0, 0]) #[mkApp (mkConst ``List [0]) (mkConst ``Nat), mkConst ``RExpr,
      mkApp (mkConst ``FExpr.clear) (mkApp2 (mkConst ``FExpr.sub) (trees[i]!.2.2) (trees[i]!.1.2))]
    let (tE, tP, tS) ← if stricts[i]! then
        pure (mkApp2 (mkConst ``RExpr.mul) (mkApp (mkConst ``RExpr.num) (mkNatLit c)) bodyE,
          ← mkAppOptM ``t_smul_pos #[α, none, none, none, none, none, none, σ, mkNatLit (c - 1), bodyE, proofs[i]!], true)
      else
        pure (mkApp2 (mkConst ``RExpr.mul) (mkApp (mkConst ``RExpr.num) (mkNatLit c)) bodyE,
          ← mkAppOptM ``t_smul_nn #[α, none, none, none, none, none, none, σ, mkNatLit c, bodyE, proofs[i]!], false)
    let tD := RExpr.mul (.num c) bodies[i]!
    match acc with
    | none => acc := some (tE, tP, tS, tD)
    | some (sE, sP, sS, sD) =>
      let lem := match sS, tS with
        | false, false => ``t_add_nn | true, false => ``t_add_pn | false, true => ``t_add_np | true, true => ``t_add_pp
      let p ← mkAppOptM lem #[α, none, none, none, none, none, none, σ, sE, tE, sP, tP]
      acc := some (mkApp2 (mkConst ``RExpr.add) sE tE, p, sS || tS, RExpr.add sD tD)
  let some (sE, sP, sS, sD) := acc | throwError "constructive_linarith: empty certificate"
  let K := res.form.const
  let k : Nat := if sS then (-K).toNat else (-K - 1).toNat
  let target : RExpr := .neg (.num (if sS then k else k + 1))
  unless RExpr.check sD target do throwError "constructive_linarith: the certificate did not check"
  let hc ← mkEqRefl (mkConst ``Bool.true)
  let lem := if sS then ``t_contra_pos else ``t_contra_nn
  let pf ← mkAppOptM lem #[α, none, none, none, none, none, none, σ, sE, mkNatLit k, sP, hc]
  g.assign pf

/-- Whether `t` carries the ordered-field instances the field search needs. -/
def isOrderedField (t : Expr) : MetaM Bool := do
  try
    let _ ← mkAppOptM ``OrderedFieldFacts.zero_lt_one #[t, none, none, none, none, none, none]
    return true
  catch _ => return false

/-- The ordered field the comparisons in context are about, if any. -/
def orderedFieldInContext (g : MVarId) : MetaM (Option Expr) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let ty := match ty.getAppFnArgs with | (``Not, #[p]) => p | _ => ty
    let t? := match ty.getAppFnArgs with
      | (``LE.le, #[t, _, _, _]) | (``LT.lt, #[t, _, _, _]) | (``GE.ge, #[t, _, _, _]) | (``GT.gt, #[t, _, _, _])
      | (``Eq, #[t, _, _]) => some t
      | _ => none
    if let some t := t? then
      if ← isOrderedField t then return some t
  return none

/-- Turn a comparison goal over an ordered field into `False`, with the goal's negation in context. -/
partial def fieldGoalsToFalse (g : MVarId) : MetaM (List (MVarId × Option Expr)) := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  match ty.getAppFnArgs with
  | (``Eq, #[t, _, _]) =>
    if ← isOrderedField t then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``Std.IsPartialOrder.le_antisymm)
      return (← gs.mapM fieldGoalsToFalse).flatten
    else return [(g, none)]
  | (``LE.le, #[t, _, _, _]) =>
    if ← isOrderedField t then
      let [g'] ← g.apply (← mkConstWithFreshMVarLevels ``OrderedFieldFacts.le_of_lt_imp_false) | throwError "constructive_linarith: could not negate the goal"
      let (_, g') ← g'.intro1P
      return [(g', some t)]
    else return [(g, none)]
  | (``LT.lt, #[t, _, _, _]) =>
    if ← isOrderedField t then
      let [g'] ← g.apply (← mkConstWithFreshMVarLevels ``OrderedFieldFacts.lt_of_le_imp_false) | throwError "constructive_linarith: could not negate the goal"
      let (_, g') ← g'.intro1P
      return [(g', some t)]
    else return [(g, none)]
  | (``Not, #[_]) => let (_, g') ← g.intro1P; return [(g', none)]
  | _ =>
    if ty.isFalse then return [(g, none)] else
    if ty.isArrow then let (_, g') ← g.intro1P; return ← fieldGoalsToFalse g'
    throwError "constructive_linarith: the goal is not a comparison: {ty}"

/-- The field version: prove a linear comparison in an ordered field (fractions, or any type with core's
ordered-field classes) from the comparisons in context. -/
def fieldLinarith (g : MVarId) : MetaM Unit := do
  for (g, t?) in ← fieldGoalsToFalse g do
    let t ← match t? with
      | some t => pure t
      | none => match ← orderedFieldInContext g with
        | some t => pure t
        | none => throwError "constructive_linarith: no ordered field in context"
    fieldLinarithCore t g

/-- The integer search (section 6) as a tactic step. -/
def intLinarith : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  evalTactic (← `(tactic| first
    | refine Int.le_antisymm ?_ ?_
    | refine Nat.le_antisymm ?_ ?_
    | skip))
  for g in ← getGoals do
    setGoals [g]
    evalTactic (← `(tactic| first
      | refine Int.not_lt.mp (fun _ => ?_)
      | refine Int.not_le.mp (fun _ => ?_)
      | refine Nat.le_of_not_lt (fun _ => ?_)
      | refine Nat.gt_of_not_le (fun _ => ?_)
      | intro _
      | skip))
    let g ← getMainGoal
    let g ← if ← isDefEq (← g.getType) (mkConst ``False) then pure g else g.exfalso
    let g ← addDivModFacts g
    linarithSplit g #[] 4

/-- **constructive_linarith**: prove a linear comparison from the comparisons in context, without choice: of
integers or whole numbers (section 6), or in an ordered field such as the fractions (section 7). The goal is negated,
everything is read as `0 ≤ form` or `0 < form`, a nonnegative combination summing to a negative number (or to zero
from a strict fact) is found by Fourier–Motzkin elimination, and the combination is checked by the ring prover. -/
syntax "constructive_linarith" : tactic

elab_rules : tactic
  | `(tactic| constructive_linarith) => do
    evalTactic (← `(tactic| intros))
    let g ← getMainGoal
    let ty ← whnfR (← instantiateMVars (← g.getType))
    let t? := match ty.getAppFnArgs with
      | (``LE.le, #[t, _, _, _]) | (``LT.lt, #[t, _, _, _]) | (``Eq, #[t, _, _]) => some t
      | _ => none
    if let some t := t? then
      if ← isOrderedField t then
        -- An ordered-field goal goes to the field mode first; when its facts don't close it, the
        -- integer facts in context may still contradict each other, so the integer mode gets a try.
        let s ← saveState
        try fieldLinarith g; return
        catch e =>
          s.restore
          try intLinarith; return
          catch _ => s.restore; throw e
    let s ← saveState
    try intLinarith
    catch e =>
      s.restore
      try fieldLinarith g catch _ => throw e

/-! ## 8. Equations with letters in the denominators: `constructive_field`

The ring prover reads `d⁻¹` as one more atom. In a field that atom is tied to `d` by d·d⁻¹ = 1 whenever d ≠ 0, and
an identity of fractions is an identity of polynomials once those ties are used. `constructive_field` turns every
quotient into a product with an inverse, finds for each inverse whose denominator is known to be nonzero the tie
d·u = 1 (u = d⁻¹), and looks for cofactors K with l − r = Σ K·(d·u − 1). Each cofactor is worked out from the
powers of u (cⱼ = d·cⱼ₋₁ − aⱼ, no division needed), the whole is checked by the ring prover, and the ties close it
with `eq_of_sub_eq_mul_sub`. No case splits, no choice. Picture: clearing denominators, one denominator at a time. -/

namespace Field

/-- The exponent of atom k in a monomial. -/
def Mon.degIn : Mon → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: m, k + 1 => Mon.degIn m k

/-- The monomial with atom k's exponent set to 0 (place by place). -/
def Mon.zeroIn : Mon → Nat → Mon
  | [], _ => []
  | _ :: m, 0 => 0 :: m
  | a :: m, k + 1 => a :: Mon.zeroIn m k

/-- The monomial with atom k taken out, trailing zeros trimmed so it matches the ring prover's own monomials. -/
def Mon.dropIn (m : Mon) (k : Nat) : Mon := ((Mon.zeroIn m k).reverse.dropWhile (· == 0)).reverse

/-- The polynomial's highest power of atom k. -/
def Poly.degIn (p : Poly) (k : Nat) : Nat := p.foldl (fun d t => max d (Mon.degIn t.2 k)) 0

/-- The part of p that multiplies atom k to the j, with atom k taken out. -/
def Poly.coeffIn (p : Poly) (k j : Nat) : Poly :=
  p.foldl (fun acc t => if Mon.degIn t.2 k = j then Poly.add [(t.1, Mon.dropIn t.2 k)] acc else acc) []

/-- Atom k to the j as a polynomial. -/
def Poly.atomPow (k j : Nat) : Poly := Poly.pow [(1, Mon.atom k)] j

/-- Cofactors (one list entry per tie, by tie number) with p = Σ K·(d·u − 1), or `none`. A tie is (k, d): u is
    atom k and d its denominator's polynomial. -/
partial def certify (p : Poly) : List (Nat × (Nat × Poly)) → Option (List (Nat × Poly))
  | [] => if p.isEmpty then some [] else none
  | (i, (k, d)) :: rest =>
    let m := Poly.degIn p k
    if m = 0 then certify p rest else
    -- c₀ = −a₀, cⱼ = d·cⱼ₋₁ − aⱼ for j < m; then p = C·(d·u − 1) + (aₘ − d·cₘ₋₁)·u^m
    let step := fun (cs : List Poly × Poly) (j : Nat) =>
      let c := Poly.add (Poly.mul d cs.2) (Poly.neg (Poly.coeffIn p k j))
      (cs.1 ++ [c], c)
    let (cs, last) := (List.range m).foldl step ([], [])
    let C := (List.range m).zip cs |>.foldl (fun acc (j, c) => Poly.add (Poly.mul c (Poly.atomPow k j)) acc) []
    let R := Poly.add (Poly.coeffIn p k m) (Poly.neg (Poly.mul d last))
    match certify R rest with
    | none => none
    | some ks => some ((i, C) :: ks.map (fun (i', K) => (i', Poly.mul K (Poly.atomPow k m))))

/-- Total degree of a monomial. -/
def Mon.deg (m : Mon) : Nat := m.foldl (· + ·) 0


/-- Graded order: higher total degree first, then the larger exponent at the first place they differ. -/
def Mon.gt (a b : Mon) : Bool :=
  if (Mon.deg a) ≠ (Mon.deg b) then (Mon.deg a) > (Mon.deg b) else
  let n := max a.length b.length
  match (List.range n).find? (fun i => (Mon.degIn a i) ≠ (Mon.degIn b i)) with
  | some i => (Mon.degIn a i) > (Mon.degIn b i)
  | none => false

/-- a divides b, exponent by exponent. -/
def Mon.dvd (a b : Mon) : Bool := (List.range a.length).all (fun i => (Mon.degIn a i) ≤ (Mon.degIn b i))

/-- b over a (when a divides b), trailing zeros trimmed. -/
def Mon.quot (b a : Mon) : Mon :=
  ((List.range b.length).map (fun i => (Mon.degIn b i) - (Mon.degIn a i))).reverse.dropWhile (· == 0) |>.reverse

/-- The leading term of a polynomial in the graded order. -/
def Poly.lead (p : Poly) : Option Term :=
  p.foldl (fun acc t => match acc with | none => some t | some u => if Mon.gt t.2 u.2 then some t else some u) none

/-- Divide p by the hypotheses' polynomials hs (each h with p = Σ Kᵢ·hᵢ wanted): repeatedly cancel the leading term
    with a hypothesis whose leading term divides it. `none` when a leading term cannot be cancelled. -/
def divideBy (hs : Array Poly) (lastFirst : Bool := false) : Nat → Poly → Array Poly → Option (Array Poly)
  | 0, _, _ => none
  | fuel + 1, p, ks =>
    match Poly.lead p with
    | none => some ks
    | some (c, m) =>
      let order := if lastFirst then (List.range hs.size).reverse else List.range hs.size
      let pick := order.find? (fun i => match Poly.lead hs[i]! with
        | some (lc, lm) => Mon.dvd lm m && decide (lc ≠ 0) && decide (c % lc = 0)
        | none => false)
      match pick with
      | none => none
      | some i =>
        match Poly.lead hs[i]! with
        | none => none
        | some (lc, lm) =>
          let q : Poly := [(c / lc, Mon.quot m lm)]
          divideBy hs lastFirst fuel (Poly.add p (Poly.neg (Poly.mul q hs[i]!))) (ks.set! i (Poly.add ks[i]! q))

/-- Divide, and when that fails clear one inverse first: with u = d⁻¹ of degree m in t, t = u^m·(t·d^m) − t·S·(d·u − 1)
    where S = 1 + d·u + … + (d·u)^(m−1), and t·d^m has no lone u left to block the division. `ties` lists, for each
    tie, its place among the facts, its atom and its denominator. -/
partial def clearAndDivide (polys : Array Poly) (ties : List (Nat × Nat × Poly)) : Nat → Poly → Option (Array Poly)
  | depth, t =>
    let zero : Array Poly := polys.map (fun _ => [])
    -- all facts at once; failing that, each fact alone (a greedy pick of the wrong fact can block the division)
    let alone := (List.range polys.size).findSome? fun i =>
      divideBy ((List.range polys.size).toArray.map fun j => if j = i then polys[j]! else []) false 400 t zero
    match ((divideBy polys false 400 t zero).orElse (fun _ => divideBy polys true 400 t zero)).orElse
        (fun _ => alone) with
    | some ks => some ks
    | none =>
      if depth = 0 then none else
      ties.findSome? fun (j, k, d) =>
        let m := Poly.degIn t k
        if m = 0 then none else
        let dm := Poly.pow d m
        match clearAndDivide polys ties (depth - 1) (Poly.mul t dm) with
        | none => none
        | some ks' =>
          let um := Poly.atomPow k m
          let x := Poly.mul d [(1, Mon.atom k)]
          let S := (List.range m).foldl (fun acc i => Poly.add acc (Poly.pow x i)) []
          let ks := ks'.map (Poly.mul um)
          some (ks.set! j (Poly.add ks[j]! (Poly.neg (Poly.mul t S))))

/-! ### Gröbner completion with cofactors

When dividing by the facts one leading term at a time gets stuck, the facts may still imply the goal through a
combination no single division finds (x⁻¹ = y⁻¹ gives x = y only through x·y·(y⁻¹ − x⁻¹) and the two ties). Buchberger's
completion finds it: add the reduced S-polynomial of every pair of facts until every pair reduces to zero, keeping, for
every new polynomial, how it is made from the facts. Whole-number coefficients throughout (no fractions are divided):
a reduction step scales the polynomial by the divisor's leading coefficient, so the result reads s·P = Σ Kᵢ·fᵢ with s a
nonzero whole number. Familiar names: Gröbner basis, Buchberger's algorithm, ideal membership. -/

/-- The least common multiple of two monomials: the larger exponent place by place. -/
def Mon.lcmM : Mon → Mon → Mon
  | [], n => n
  | m, [] => m
  | a :: m, b :: n => max a b :: Mon.lcmM m n

/-- Scale a polynomial by a whole number and a monomial. -/
def Poly.scaleBy (c : Int) (m : Mon) (p : Poly) : Poly := Poly.mul [(c, m)] p

/-- A polynomial with how it is made from the facts: g = Σ cofⱼ·fⱼ. -/
abbrev Tracked := Poly × Array Poly

/-- c·m·(a combination). -/
def Tracked.scale (c : Int) (m : Mon) (t : Tracked) : Tracked :=
  (Poly.scaleBy c m t.1, t.2.map (Poly.scaleBy c m))

/-- The difference of two combinations. -/
def Tracked.sub (a b : Tracked) : Tracked :=
  (Poly.add a.1 (Poly.neg b.1), (List.range (max a.2.size b.2.size)).toArray.map fun j =>
    Poly.add (match a.2[j]? with | some x => x | none => [])
      (Poly.neg (match b.2[j]? with | some x => x | none => [])))

/-- Reduce by the basis, top term first, keeping the record: returns (s, r) with s·(input) = r + (basis multiples),
    the multiples folded into r's record. Stops when the leading term has no divisor in the basis. -/
partial def topReduce (basis : Array Tracked) (fuel : Nat) (s : Int) (r : Tracked) : Int × Tracked :=
  if fuel = 0 then (s, r) else
  match Poly.lead r.1 with
  | none => (s, r)
  | some (c, m) =>
    match basis.find? (fun g => match Poly.lead g.1 with
        | some (_, lm) => Mon.dvd lm m
        | none => false) with
    | none => (s, r)
    | some g =>
      match Poly.lead g.1 with
      | none => (s, r)
      | some (lc, lm) =>
        let q := Mon.quot m lm
        topReduce basis (fuel - 1) (s * lc) (Tracked.sub (Tracked.scale lc [] r) (Tracked.scale c q g))

/-- Buchberger's completion of the facts (each with its own record), with limits on size so the search ends. -/
partial def complete (basis : Array Tracked) (pairs : List (Nat × Nat)) (fuel : Nat) : Array Tracked :=
  if fuel = 0 || basis.size > 40 then basis else
  match pairs with
  | [] => basis
  | (i, j) :: rest =>
    match Poly.lead (basis[i]!).1, Poly.lead (basis[j]!).1 with
    | some (ci, mi), some (cj, mj) =>
      let l := Mon.lcmM mi mj
      -- coprime leading monomials: the pair reduces to zero (Buchberger's first criterion)
      if l == Mon.mul mi mj then complete basis rest (fuel - 1) else
      let sp := Tracked.sub (Tracked.scale cj (Mon.quot l mi) basis[i]!) (Tracked.scale ci (Mon.quot l mj) basis[j]!)
      let (_, r) := topReduce basis 200 1 sp
      if r.1.isEmpty || r.1.length > 60 then complete basis rest (fuel - 1) else
        let k := basis.size
        complete (basis.push r) (rest ++ (List.range k).map (fun i => (i, k))) (fuel - 1)
    | _, _ => complete basis rest (fuel - 1)

/-- Express s·p as a combination of the facts, s a nonzero whole number, through their Gröbner completion. -/
def groebnerCofactors (facts : Array Poly) (p : Poly) : Option (Int × Array Poly) :=
  let n := facts.size
  let unit (i : Nat) : Array Poly := (List.range n).toArray.map fun j => if j = i then [(1, [])] else []
  let basis0 : Array Tracked := (List.range n).toArray.filterMap fun i =>
    if (facts[i]!).isEmpty then none else some (facts[i]!, unit i)
  let pairs := (List.range basis0.size).flatMap fun j => (List.range j).map fun i => (i, j)
  let basis := complete basis0 pairs 300
  let (s, r) := topReduce basis 400 1 (p, (List.range n).toArray.map fun _ => [])
  if r.1.isEmpty && s ≠ 0 then
    -- s·p − Σ Kⱼ·fⱼ = r = 0 means s·p = −(record of r); the record holds −Kⱼ
    let ks := r.2.map Poly.neg
    -- divide out the common factor of the scale and every coefficient
    let g := ks.foldl (fun g K => K.foldl (fun g (c, _) => Nat.gcd g c.natAbs) g) s.natAbs
    if g ≤ 1 then some (s, ks) else
      some (s / (g : Int), ks.map (fun K => K.map (fun (c, m) => (c / (g : Int), m))))
  else none

end Field

/-- Read a polynomial back as an expression of type `α`, atoms from the list. -/
def polyToExpr (α : Expr) (atoms : Array Expr) (p : Poly) : MetaM Expr := do
  let zero ← mkNumeral α 0
  let mut acc := zero
  let mut first := true
  for (c, m) in p do
    let mut t ← mkNumeral α c.natAbs
    for (e, i) in m.zipIdx do
      for _ in [0:e] do
        t ← mkAppM ``HMul.hMul #[t, atoms[i]!]
    if c < 0 then t ← mkAppM ``Neg.neg #[t]
    acc ← if first then pure t else mkAppM ``HAdd.hAdd #[acc, t]
    first := false
  return acc

/-- The field prover's name, declared here so that the nonzero test below can call it on smaller goals. -/
syntax (name := constructiveField) "constructive_field" : tactic

/-- Try to show `d ≠ 0` from the context: a hypothesis, a nonzero numeral, a product or inverse of nonzero
    factors, a strict sign the linear prover finds, or field reasoning showing that d = 0 would make 1 = 0 or
    contradict a hypothesis e ≠ 0. -/
partial def proveNonzero (d : Expr) : TacticM (Option Expr) := do
  let αT ← inferType d
  let ty ← mkAppM ``Ne #[d, ← mkNumeral αT 0]
  -- outside a field only the order routes apply (the others' lemmas need a field and would only log errors)
  let inField ← try pure (← synthInstance? (mkApp (mkConst ``Lean.Grind.Field [← getDecLevel αT]) αT)).isSome
    catch _ => pure false
  let orderTries : List (TacticM Unit) := [
    do evalTactic (← `(tactic| assumption)),
    do evalTactic (← `(tactic| exact OrderedFieldFacts.ne_of_gt (by constructive_linarith))),
    do evalTactic (← `(tactic| exact (OrderedFieldFacts.ne_of_gt (by constructive_linarith)).symm))]
  let tries : List (TacticM Unit) := [
    do evalTactic (← `(tactic| assumption)),
    do evalTactic (← `(tactic| exact OrderedFieldFacts.ofNat_ne_zero _)),
    do evalTactic (← `(tactic| exact OrderedFieldFacts.charZero_ofNat_ne_zero _)),
    do evalTactic (← `(tactic| exact OrderedFieldFacts.mul_ne_zero (by assumption) (by assumption))),
    do evalTactic (← `(tactic| exact OrderedFieldFacts.inv_ne_zero (by assumption))),
    do evalTactic (← `(tactic| exact OrderedFieldFacts.mul_ne_zero (by assumption) (OrderedFieldFacts.inv_ne_zero (by assumption)))),
    do evalTactic (← `(tactic| exact OrderedFieldFacts.mul_ne_zero (OrderedFieldFacts.inv_ne_zero (by assumption)) (by assumption))),
    do evalTactic (← `(tactic| exact OrderedFieldFacts.ne_of_gt (by constructive_linarith))),
    do evalTactic (← `(tactic| exact (OrderedFieldFacts.ne_of_gt (by constructive_linarith)).symm)),
    -- a hypothesis e ≠ 0 with e = 0 following linearly from d = 0
    do
      let g ← getMainGoal
      let hyps ← g.withContext do
        let lctx ← getLCtx
        return lctx.foldl (fun acc ld => if ld.isImplementationDetail then acc else acc.push ld.toExpr) #[]
      let mut done := false
      for h in hyps do
        unless done do
          let s ← saveState
          try
            let hT ← g.withContext (inferType h)
            unless hT.isAppOfArity ``Ne 3 do throwError "no"
            let hs ← g.withContext (Lean.PrettyPrinter.delab h)
            evalTactic (← `(tactic| exact fun h0 => $(⟨hs⟩) (by constructive_linarith)))
            if (← getGoals).isEmpty then done := true else s.restore
          catch _ => s.restore
      unless done do throwError "no hypothesis fits",
    -- d equals a product of two factors each known nonzero (a hypothesis or a numeral)
    do
      let g ← getMainGoal
      let hyps ← g.withContext do
        let lctx ← getLCtx
        let mut acc := #[]
        for ld in lctx do
          unless ld.isImplementationDetail do
            if (← instantiateMVars ld.type).isAppOfArity ``Ne 3 then acc := acc.push ld.toExpr
        return acc
      let ds ← g.withContext (Lean.PrettyPrinter.delab d)
      let αs ← g.withContext do Lean.PrettyPrinter.delab (← inferType d)
      let mut done := false
      for h1 in hyps do
        for h2 in hyps do
          unless done do
            let s ← saveState
            try
              let a1 ← g.withContext do return (← inferType h1).appFn!.appArg!
              let a2 ← g.withContext do return (← inferType h2).appFn!.appArg!
              let s1 ← g.withContext (Lean.PrettyPrinter.delab h1)
              let s2 ← g.withContext (Lean.PrettyPrinter.delab h2)
              let e1 ← g.withContext (Lean.PrettyPrinter.delab a1)
              let e2 ← g.withContext (Lean.PrettyPrinter.delab a2)
              evalTactic (← `(tactic| exact fun h0 => OrderedFieldFacts.mul_ne_zero $(⟨s1⟩) $(⟨s2⟩)
                (Eq.trans (by constructive_ring : ($(⟨e1⟩) : $αs) * $(⟨e2⟩) = $(⟨ds⟩)) h0)))
              if (← getGoals).isEmpty then done := true else s.restore
            catch _ => s.restore
      unless done do throwError "no product fits",
    -- clear d's inverses: d·D = N with D the product of their arguments (to the power they appear) and N free of
    -- them; then N ≠ 0 gives d ≠ 0
    do
      let α ← inferType d
      let ((rd, _), atoms0) ← (reify α d).run #[]
      let mut p := rd.toPoly
      let mut atoms := atoms0
      let mut dens : Array (Expr × Nat) := #[]
      let mut fuel := 6
      let mut changed := true
      while changed && fuel > 0 do
        changed := false
        fuel := fuel - 1
        for k in [0:atoms.size] do
          let a := atoms[k]!
          if a.isAppOfArity ``Inv.inv 3 then
            let m := Field.Poly.degIn p k
            if m > 0 then
              let x := a.appArg!
              let ((rx, _), atoms') ← (reify α x).run atoms
              atoms := atoms'
              let dx := rx.toPoly
              p := (List.range (m + 1)).foldl
                (fun acc j => Poly.add acc (Poly.mul (Field.Poly.coeffIn p k j) (Poly.pow dx (m - j)))) []
              dens := dens.push (x, m)
              changed := true
      if dens.isEmpty then throwError "no inverse to clear"
      if p.isEmpty then throwError "cleared value is zero"
      let N ← polyToExpr α atoms p
      let mut D ← mkNumeral α 1
      for (x, m) in dens do
        for _ in [0:m] do D ← mkAppM ``HMul.hMul #[D, x]
      let some hN ← proveNonzero N | throwError "cleared value not shown nonzero"
      let eqTy ← mkEq (← mkAppM ``HMul.hMul #[d, D]) N
      let mv ← mkFreshExprMVar eqTy
      let gs ← Term.withoutErrToSorry (Tactic.run mv.mvarId! (evalTactic (← `(tactic| constructive_field))))
      unless gs.isEmpty do throwError "clearing equation not proved"
      let r ← mkAppM ``OrderedFieldFacts.ne_zero_of_mul_eq #[← instantiateMVars mv, hN]
      (← getMainGoal).assign r
      replaceMainGoal [],
    -- d = 0 would force 1 = 0, or a hypothesis e ≠ 0 to fail, by field reasoning (equations, not order)
    do
      -- one level only: inside such a step, a second one would chase the same inverses forever
      if (← getLCtx).any (fun ld => ld.userName == `nonzero_guard) then throwError "already inside"
      let αT ← inferType d
      if (← synthInstance? (mkApp (mkConst ``Lean.Grind.Field [← getDecLevel αT]) αT)).isNone then
        throwError "not a field"
      let αs ← Lean.PrettyPrinter.delab αT
      let g := mkIdent `nonzero_guard
      evalTactic (← `(tactic| exact fun $g => Lean.Grind.Field.zero_ne_one (show ((0 : $αs) = 1) by constructive_field))),
    do
      if (← getLCtx).any (fun ld => ld.userName == `nonzero_guard) then throwError "already inside"
      let g ← getMainGoal
      let hyps ← g.withContext do
        let lctx ← getLCtx
        let mut acc := #[]
        for ld in lctx do
          unless ld.isImplementationDetail do
            if (← instantiateMVars ld.type).isAppOfArity ``Ne 3 then acc := acc.push ld.toExpr
        return acc
      let gd := mkIdent `nonzero_guard
      let mut done := false
      for h in hyps do
        unless done do
          let s ← saveState
          try
            let hs ← g.withContext (Lean.PrettyPrinter.delab h)
            evalTactic (← `(tactic| exact fun $gd => $(⟨hs⟩) (by constructive_field)))
            if (← getGoals).isEmpty then done := true else s.restore
          catch _ => s.restore
      unless done do throwError "no hypothesis fits by field reasoning"]
  for t in (if inField then tries else orderTries) do
    let mv ← mkFreshExprMVar ty
    let s ← saveState
    try
      let gs ← Term.withoutErrToSorry (Tactic.run mv.mvarId! t)
      let r ← instantiateMVars mv
      if gs.isEmpty && !r.hasSorry && !r.hasExprMVar then return some r
      s.restore
    catch _ => s.restore
  return none

/-- Close `lhs = rhs` from cofactors: given facts `pᵢ = qᵢ` (proofs `hᵢ`) and polynomials Kᵢ with
    lhs − rhs = Σ Kᵢ·(pᵢ − qᵢ) as polynomials, build Σ Kᵢ·pᵢ = Σ Kᵢ·qᵢ from the facts and let the ring prover check the
    rest, then close with `eq_of_sub_eq_mul_sub`. -/
def closeWithCofactors (goal : MVarId) (α lhs rhs : Expr) (atoms : Array Expr)
    (facts : Array (Expr × Expr × Expr)) (ks : Array Poly) (scale : Nat := 1) : TacticM Unit := goal.withContext do
  let one ← mkNumeral α 1
  let addF ← mkAppOptM ``HAdd.hAdd #[some α, some α, some α, none]
  let mut acc : Option (Expr × Expr × Expr) := none
  for i in [0:facts.size] do
    let K := ks[i]!
    if K.isEmpty then continue
    let (pE, qE, h) := facts[i]!
    let Ke ← polyToExpr α atoms K
    let mulK ← mkAppOptM ``HMul.hMul #[some α, some α, some α, none, some Ke]
    let l ← mkAppM ``HMul.hMul #[Ke, pE]
    let r ← mkAppM ``HMul.hMul #[Ke, qE]
    let hT ← mkCongrArg mulK h
    acc ← match acc with
      | none => pure (some (l, r, hT))
      | some (p, q, hp) => do
        pure (some (← mkAppM ``HAdd.hAdd #[p, l], ← mkAppM ``HAdd.hAdd #[q, r], ← mkCongr (← mkCongrArg addF hp) hT))
  let some (p, q, hpq) := acc | do
    let gs ← Tactic.run goal (evalTactic (← `(tactic| constructive_ring)))
    unless gs.isEmpty do throwError "constructive_field: the ring check did not close"
    return
  if scale != 1 && (← isDefEq α (mkConst ``Int)) then
    let sE ← mkNumeral α scale
    let hs ← mkDecideProof (← mkAppM ``Ne #[sE, ← mkNumeral α 0])
    let hcTy ← mkEq (← mkAppM ``HMul.hMul #[sE, ← mkAppM ``HAdd.hAdd #[lhs, ← mkAppM ``Neg.neg #[rhs]]])
      (← mkAppM ``HAdd.hAdd #[p, ← mkAppM ``Neg.neg #[q]])
    let hc ← mkFreshExprMVar hcTy
    let gs ← Tactic.run hc.mvarId! (evalTactic (← `(tactic| constructive_ring)))
    unless gs.isEmpty do throwError "constructive_field: the scaled cofactor check did not close"
    goal.assign (← mkAppM ``eq_of_scaled_sub_eq_int #[sE, hs, hpq, hc])
    return
  if scale != 1 then
    -- s·(lhs − rhs) = Σ Kᵢ·(pᵢ − qᵢ) with s ≠ 0
    let sE ← mkNumeral α scale
    let some hs ← proveNonzero sE | throwError "constructive_field: the scale {scale} is not known to be nonzero"
    let hcTy ← mkEq (← mkAppM ``HMul.hMul #[sE, ← mkAppM ``HAdd.hAdd #[lhs, ← mkAppM ``Neg.neg #[rhs]]])
      (← mkAppM ``HAdd.hAdd #[p, ← mkAppM ``Neg.neg #[q]])
    let hc ← mkFreshExprMVar hcTy
    let gs ← Tactic.run hc.mvarId! (evalTactic (← `(tactic| constructive_ring)))
    unless gs.isEmpty do throwError "constructive_field: the scaled cofactor check did not close"
    goal.assign (← mkAppM ``eq_of_scaled_sub_eq #[sE, hs, hpq, hc])
    return
  let hcTy ← mkEq (← mkAppM ``HAdd.hAdd #[lhs, ← mkAppM ``Neg.neg #[rhs]])
    (← mkAppM ``HMul.hMul #[one, ← mkAppM ``HAdd.hAdd #[p, ← mkAppM ``Neg.neg #[q]]])
  let hc ← mkFreshExprMVar hcTy
  let gs ← Tactic.run hc.mvarId! (evalTactic (← `(tactic| constructive_ring)))
  unless gs.isEmpty do throwError "constructive_field: the cofactor check did not close"
  goal.assign (← mkAppM ``eq_of_sub_eq_mul_sub #[one, hpq, hc])

/-- **constructive_field**: close an equation in a commutative ring or field from the equations in context and, in a
    field, from each inverse's tie d·d⁻¹ = 1 whenever its denominator d is known to be nonzero (a hypothesis `d ≠ 0`,
    a nonzero numeral, or a strict sign from the comparisons in context). Quotients become products with inverses;
    cofactors for the ties are worked out power by power (cⱼ = d·cⱼ₋₁ − aⱼ), cofactors for the equations in context by
    dividing by their leading terms; the ring prover checks the result. No case splits, no choice. Familiar names:
    `field_simp` then `ring`, and `linear_combination` with the cofactors found for you. -/
elab_rules : tactic | `(tactic| constructive_field) => withMainContext do
  let ty0 := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
  let some (α0, _, _) := ty0.eq? | throwError "constructive_field: the goal is not an equation: {ty0}"
  let isField ← try pure (← synthInstance? (mkApp (mkConst ``Lean.Grind.Field [← getDecLevel α0]) α0)).isSome
    catch _ => pure false
  if isField then
    evalTactic (← `(tactic| try simp only [Lean.Grind.Field.div_eq_mul_inv, OrderedFieldFacts.inv_mul_rev,
      OrderedFieldFacts.inv_inv, OrderedFieldFacts.inv_one, OrderedFieldFacts.zero_mul, OrderedFieldFacts.mul_zero,
      OrderedFieldFacts.add_zero, OrderedFieldFacts.zero_add, OrderedFieldFacts.mul_one, OrderedFieldFacts.one_mul] at *))
  if (← getGoals).isEmpty then return
  withMainContext do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  let some (α, lhs, rhs) := ty.eq? | throwError "constructive_field: the goal is not an equation: {ty}"
  let (((ra, _), (rb, _)), atoms0) ← (do return (← reify α lhs, ← reify α rhs)).run #[]
  let mut atoms := atoms0
  -- equations in context, over the same numbers
  let mut facts : Array (Expr × Expr × Expr) := #[]
  let mut polys : Array Poly := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some (β, p, q) := t.cleanupAnnotations.eq? then
      if ← isDefEq β α then
        let (((rp, _), (rq, _)), atoms') ← (do return (← reify α p, ← reify α q)).run atoms
        atoms := atoms'
        facts := facts.push (p, q, d.toExpr)
        polys := polys.push (Poly.add rp.toPoly (Poly.neg rq.toPoly))
  -- the inverse atoms and their ties d·u = 1 (also for inverses met in the equations above)
  let mut ties : Array (Nat × Poly) := #[]   -- (tie's place in facts, atom k)
  let mut tieInfo : Array (Nat × Poly) := #[]
  if isField then
    -- every hypothesis d ≠ 0 brings d's inverse in as a new letter with its tie (Rabinowitsch's trick)
    for ld in ← getLCtx do
      if ld.isImplementationDetail then continue
      let t ← instantiateMVars ld.type
      let t := t.cleanupAnnotations
      let some (β, d, z) := (if t.isAppOfArity ``Ne 3 then some (t.getArg! 0, t.getArg! 1, t.getArg! 2)
          else if t.isAppOfArity ``Not 1 then (t.getArg! 0).cleanupAnnotations.eq? else none) | continue
      unless ← isDefEq β α do continue
      unless ← (try isDefEq z (← mkNumeral α 0) catch _ => pure false) do continue
      let inv ← try mkAppM ``Inv.inv #[d] catch _ => continue
      let ((_, _), atoms') ← (reify α inv).run atoms
      atoms := atoms'
    let mut i := 0
    while i < atoms.size do
      let a := atoms[i]!
      if a.isAppOfArity ``Inv.inv 3 then
        let d := a.getArg! 2
        if let some hne ← proveNonzero d then
          let ((rd, _), atoms') ← (reify α d).run atoms
          atoms := atoms'
          let h ← mkAppM ``Lean.Grind.Field.mul_inv_cancel #[hne]
          let du ← mkAppM ``HMul.hMul #[d, a]
          facts := facts.push (du, ← mkNumeral α 1, h)
          polys := polys.push (Poly.add (Poly.mul rd.toPoly [(1, Mon.atom i)]) (Poly.neg [(1, [])]))
          ties := ties.push (facts.size - 1, [])
          tieInfo := tieInfo.push (i, rd.toPoly)
      i := i + 1
  let P := Poly.add ra.toPoly (Poly.neg rb.toPoly)
  -- 1. ties alone, power by power
  let tieList := (List.range ties.size).zip tieInfo.toList
  let viaTies := match Field.certify P tieList with
    | some c => some c
    | none => Field.certify P tieList.reverse
  -- equations in context that carry inverses, cleared: (p − q)·D with D the product of the inverses' arguments,
  -- written without them (only when the ties alone do not settle the goal)
  if viaTies.isNone && !ties.isEmpty then
    let nOrig := facts.size - ties.size
    let lctx ← getLCtx
    let mut bare := lctx
    for d in lctx do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).cleanupAnnotations.isEq then bare := bare.erase d.fvarId
    for fi in [0:nOrig] do
      let mut p := polys[fi]!
      let mut dens : Array (Expr × Nat) := #[]
      for (k, dk) in tieInfo do
        let m := Field.Poly.degIn p k
        if m > 0 then
          p := (List.range (m + 1)).foldl
            (fun acc j => Poly.add acc (Poly.mul (Field.Poly.coeffIn p k j) (Poly.pow dk (m - j)))) []
          dens := dens.push ((atoms[k]!).getArg! 2, m)
      if dens.isEmpty then continue
      if (tieInfo.any fun (k, _) => Field.Poly.degIn p k > 0) then continue
      let s ← saveState
      try
        let (fp, fq, fh) := facts[fi]!
        let F ← polyToExpr α atoms p
        let mut D ← mkNumeral α 1
        for (x, m) in dens do
          for _ in [0:m] do D ← mkAppM ``HMul.hMul #[D, x]
        let eqTy ← mkEq F (← mkAppM ``HMul.hMul #[← mkAppM ``HSub.hSub #[fp, fq], D])
        let mv ← mkFreshExprMVarAt bare (← getLocalInstances) eqTy
        let gs ← Term.withoutErrToSorry (Tactic.run mv.mvarId! (evalTactic (← `(tactic| constructive_field))))
        unless gs.isEmpty do throwError "clearing not proved"
        let hF ← mkAppM ``OrderedFieldFacts.eq_zero_of_eq_sub_mul #[← instantiateMVars mv, fh]
        let ((rF, _), atoms') ← (reify α F).run atoms
        atoms := atoms'
        facts := facts.push (F, ← mkNumeral α 0, hF)
        polys := polys.push rF.toPoly
      catch _ => s.restore
  let zeroKs : Array Poly := facts.map (fun _ => [])
  let ks? : Option (Array Poly) := match viaTies with
    | some c => some (c.foldl (fun ks (j, K) => ks.set! (ties[j]!).1 K) zeroKs)
    | none =>
      -- 2. divide by everything (equations in context and ties), clearing inverses first where that blocks it
      Field.clearAndDivide polys ((List.range ties.size).map fun i => ((ties[i]!).1, (tieInfo[i]!).1, (tieInfo[i]!).2)) 3 P
  match ks? with
  | some ks => closeWithCofactors goal α lhs rhs atoms facts ks
  | none =>
    -- 3. the facts' Gröbner completion: s·(lhs − rhs) = Σ Kᵢ·(pᵢ − qᵢ)
    let some (sc, ks) := Field.groebnerCofactors polys P
      | throwError "constructive_field: no cofactors found from {facts.size} facts"
    let ks := if sc < 0 then ks.map Poly.neg else ks
    if sc.natAbs != 1 && !isField && !(← isDefEq α (mkConst ``Int)) then
      throwError "constructive_field: the certificate needs a scale {sc.natAbs} outside a field"
    closeWithCofactors goal α lhs rhs atoms facts ks sc.natAbs

/-- **constructive_nonzero**: close `a ≠ b`, `¬ a = b` or `False` from a hypothesis `e ≠ f` whose equation follows
    linearly from `a = b` (or from the context), or from strict comparisons. No choice. -/
elab "constructive_nonzero" : tactic => withMainContext do
  let g ← getMainGoal
  -- `d ≠ 0`: the field prover's nonzero test first
  let t0 := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if t0.isAppOfArity ``Ne 3 then
    let rhs := t0.getArg! 2
    let isZero ← try isDefEq rhs (← mkNumeral (← inferType rhs) 0) catch _ => pure false
    if isZero then
      if let some pf ← proveNonzero (t0.getArg! 1) then
        g.assign pf
        replaceMainGoal []
        return
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isFalse do evalTactic (← `(tactic| intro h0))
  withMainContext do
  let hyps := (← getLCtx).foldl (fun acc ld => if ld.isImplementationDetail then acc else acc.push ld) #[]
  for ld in hyps do
    let hT ← whnfR (← instantiateMVars ld.type)
    if hT.isAppOfArity ``Not 1 || ld.type.isAppOfArity ``Ne 3 then
      let s ← saveState
      let g ← getMainGoal
      try
        let gs ← Term.withoutErrToSorry (Tactic.run g (do
          evalTactic (← `(tactic| apply $(mkIdent ld.userName)))
          evalTactic (← `(tactic| first | constructive_linarith | constructive_field))))
        if gs.isEmpty && !(← instantiateMVars (mkMVar g)).hasSorry then
          replaceMainGoal []; return
        s.restore
      catch _ => s.restore
  evalTactic (← `(tactic| constructive_linarith))

/-- **constructive_linarith_cases**: the linear prover, after splitting a hypothesis `a ≠ b` into `a < b` or `b < a`
    (the order decides it, so no choice) or a hypothesis `P ∨ Q` into its two cases; up to three such splits, one
    after the other. -/
partial def linarithCases (depth : Nat) : TacticM Unit := withMainContext do
  -- hypotheses `P ∧ Q` taken apart first
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    if (← instantiateMVars ld.type).cleanupAnnotations.isAppOfArity ``And 2 then
      let s ← saveState
      try
        -- by the hypothesis itself, not its name: a shadowed name (`this✝`) would pick another hypothesis
        let hS ← Term.exprToSyntax (mkFVar ld.fvarId)
        evalTactic (← `(tactic| rcases $hS:term with ⟨h_and, h_and⟩))
        let g ← getMainGoal
        setGoals [← g.tryClear ld.fvarId]
      catch _ => s.restore
  withMainContext do
  let goalTy := (← instantiateMVars (← (← getMainGoal).getType)).cleanupAnnotations
  -- a conjunction: each half on its own
  if goalTy.isAppOfArity ``And 2 then
    evalTactic (← `(tactic| constructor))
    for g in ← getGoals do
      setGoals [g]; linarithCases depth
    return
  -- a disjunction of decidable comparisons: decide the first, else go on with the rest
  if goalTy.isAppOfArity ``Or 2 then
    let s ← saveState
    try
      evalTactic (← `(tactic| first | (apply Or.inl; constructive_linarith) | (apply Or.inr; constructive_linarith)))
      return
    catch _ => s.restore
    let s ← saveState
    try
      let pStx ← Term.exprToSyntax (goalTy.getArg! 0)
      evalTactic (← `(tactic| by_cases h_dec : $pStx))
      let gs ← getGoals
      match gs with
      | [g1, g2] =>
        setGoals [g1]; evalTactic (← `(tactic| exact Or.inl h_dec))
        setGoals [g2]; evalTactic (← `(tactic| apply Or.inr)); linarithCases depth
        return
      | _ => throwError "constructive_linarith_cases: unexpected cases"
    catch _ => s.restore
  let s ← saveState
  try evalTactic (← `(tactic| constructive_linarith)); return
  catch e =>
    s.restore
    -- casts of whole numbers pushed inward first
    let s ← saveState
    try evalTactic (← `(tactic| (push_cast at *; constructive_linarith))); return
    catch _ => s.restore
    if depth = 0 then throw e
    let hyps := (← getLCtx).foldl (fun acc ld => if ld.isImplementationDetail then acc else acc.push ld) #[]
    for ld in hyps do
      let t := (← instantiateMVars ld.type).cleanupAnnotations
      let isNe := t.isAppOfArity ``Ne 3 ||
        (t.isAppOfArity ``Not 1 && (t.getArg! 0).cleanupAnnotations.isAppOfArity ``Eq 3)
      let isOr := t.isAppOfArity ``Or 2
      if isNe || isOr then
        let s ← saveState
        try
          -- by the hypothesis itself, not its name: a shadowed name (`this✝`) would pick another hypothesis
          let h ← Term.exprToSyntax (mkFVar ld.fvarId)
          if isOr then evalTactic (← `(tactic| rcases $h:term with h_or | h_or))
          else evalTactic (← `(tactic| first
            | (rcases Nat.lt_or_gt_of_ne $h with h_lt | h_lt)
            | (rcases Int.lt_or_gt_of_ne $h with h_lt | h_lt)
            | (rcases OrderedFieldFacts.lt_or_gt_of_ne $h with h_lt | h_lt)))
          let gs ← getGoals
          for g in gs do
            -- forget the split hypothesis so it is not split again
            setGoals [← g.tryClear ld.fvarId]
            linarithCases (depth - 1)
          return
        catch _ => s.restore
    throw e

/-- A positive whole-number literal `c` (as `OfNat.ofNat c` or a raw literal), if `e` is one. -/
def numeralValue? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then (e.getArg! 1).rawNatLit? else e.rawNatLit?

/-- Remainders and quotients by a numeral: for each `t % c` or `t / c` in the goal or the context, with `c` a positive
    numeral and `t` a whole or signed whole number, add `t % c + c * (t / c) = t`, `0 ≤ t % c` and `t % c < c`, then read the
    remainder and the quotient as two more letters for the linear prover. (The step `omega` takes for them.) -/
def addRemainderFacts : TacticM Unit := withMainContext do
  let found ← IO.mkRef (#[] : Array (Expr × Expr × Bool))
  let visit (e : Expr) : TacticM Unit := do
    if e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HDiv.hDiv 6 then
      let α := e.getArg! 0
      let t := e.getArg! 4
      let c := e.getArg! 5
      if let some n := numeralValue? c then
        if n > 0 then
          let isInt := α.isConstOf ``Int
          if isInt || α.isConstOf ``Nat then
            let arr ← found.get
            unless arr.any (fun (t', c', _) => t' == t && c' == c) do found.set (arr.push (t, c, isInt))
  let tys := (← getMainTarget) :: ((← getLCtx).decls.toList.filterMap id
    |>.filter (fun d => !d.isImplementationDetail) |>.map (·.type))
  for ty in tys do
    Meta.forEachExpr (← instantiateMVars ty) visit
  for (t, c, isInt) in ← found.get do
    let tS ← Term.exprToSyntax t
    let cS ← Term.exprToSyntax c
    if isInt then
      evalTactic (← `(tactic| have := _root_.Int.emod_add_mul_ediv $tS $cS))
      evalTactic (← `(tactic| have := _root_.Int.emod_nonneg $tS (show ($cS : Int) ≠ 0 by decide)))
      evalTactic (← `(tactic| have := _root_.Int.emod_lt_of_pos $tS (show (0 : Int) < $cS by decide)))
    else
      evalTactic (← `(tactic| have := _root_.Nat.mod_add_div $tS $cS))
      evalTactic (← `(tactic| have := _root_.Nat.mod_lt $tS (show $cS > 0 by decide)))
  -- then read each quotient and remainder as a letter of its own
  for (t, c, _) in ← found.get do
    let tS ← Term.exprToSyntax t
    let cS ← Term.exprToSyntax c
    try evalTactic (← `(tactic| generalize $tS / $cS = q at *)) catch _ => pure ()
    try evalTactic (← `(tactic| generalize $tS % $cS = r at *)) catch _ => pure ()

/-- **constructive_remainders**: the remainder facts of `addRemainderFacts`, as a step of its own. -/
elab "constructive_remainders" : tactic => addRemainderFacts

elab "constructive_linarith_cases" : tactic => do
  let s ← saveState
  try linarithCases 3
  catch e =>
    s.restore
    let s' ← saveState
    try
      addRemainderFacts
      linarithCases 3
    catch _ => s'.restore; throw e

/-- **decide_closed**: `decide +kernel`, only on a goal with no letters in it (a closed fact about numbers); on a goal
    with letters it fails at once instead of making the kernel unfold it. -/
elab "decide_closed" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  if t.hasFVar || t.hasMVar then throwError "decide_closed: the goal has letters in it"
  evalTactic (← `(tactic| decide +kernel))

/-- **constructive_noncomm**: close `lhs = rhs` in any ring from the equations in context, by a sum of whole-number
    multiples of them (each word read as one letter); the identity is checked by `constructive_noncomm_ring`. No
    choice. Familiar name: `linear_combination` (with constant coefficients), in a ring whose products need not
    commute. -/
elab "constructive_noncomm" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty := (← instantiateMVars (← goal.getType)).cleanupAnnotations
  let some (α, lhs, rhs) := ty.eq? | throwError "constructive_noncomm: the goal is not an equation: {ty}"
  let u ← getDecLevel α
  discard <| synthInstance (mkApp (mkConst ``Lean.Grind.Ring [u]) α)
  -- the goal and the equations in context as sums of words
  let (((ra, _), (rb, _)), atoms0) ← (do return (← reifyN α lhs, ← reifyN α rhs)).run #[]
  let mut atoms := atoms0
  let mut facts : Array (Expr × Expr × Expr) := #[]
  let mut nps : Array NPoly := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some (β, p, q) := t.cleanupAnnotations.eq? then
      if ← isDefEq β α then
        let (((rp, _), (rq, _)), atoms') ← (do return (← reifyN α p, ← reifyN α q)).run atoms
        atoms := atoms'
        facts := facts.push (p, q, d.toExpr)
        nps := nps.push (NPoly.add rp.toPoly (NPoly.neg rq.toPoly))
  let goalN := NPoly.add ra.toPoly (NPoly.neg rb.toPoly)
  -- each nonempty word becomes one letter of a linear polynomial; the empty word stays the constant
  let mut words : Array Word := #[]
  let mut lin : Array Poly := #[]
  for np in nps.push goalN do
    let mut q : Poly := []
    for (c, w) in np do
      if w.isEmpty then q := Poly.add q [(c, [])]
      else
        let k := match words.findIdx? (· == w) with | some k => k | none => words.size
        if k == words.size then words := words.push w
        q := Poly.add q [(c, Mon.atom k)]
    lin := lin.push q
  let P := lin.back!
  let some (sc, ks) := Field.groebnerCofactors (lin.pop) P
    | throwError "constructive_noncomm: no whole-number combination of the equations in context gives the goal"
  unless sc.natAbs == 1 do throwError "constructive_noncomm: the combination needs a scale {sc}"
  let ks := if sc < 0 then ks.map Poly.neg else ks
  unless ks.all (fun K => K.all (fun (_, m) => m.isEmpty)) do
    throwError "constructive_noncomm: the combination is not by whole numbers alone"
  -- Σ cᵢ·pᵢ = Σ cᵢ·qᵢ from the facts, then the ring identity
  let addF ← mkAppOptM ``HAdd.hAdd #[some α, some α, some α, none]
  let mut acc : Option (Expr × Expr × Expr) := none
  for i in [0:facts.size] do
    let K := ks[i]!
    if K.isEmpty then continue
    let (pE, qE, h) := facts[i]!
    let Ke ← polyToExpr α atoms K
    let mulK ← mkAppOptM ``HMul.hMul #[some α, some α, some α, none, some Ke]
    let l ← mkAppM ``HMul.hMul #[Ke, pE]
    let r ← mkAppM ``HMul.hMul #[Ke, qE]
    let hT ← mkCongrArg mulK h
    acc ← match acc with
      | none => pure (some (l, r, hT))
      | some (p, q, hp) => do
        pure (some (← mkAppM ``HAdd.hAdd #[p, l], ← mkAppM ``HAdd.hAdd #[q, r], ← mkCongr (← mkCongrArg addF hp) hT))
  let some (p, q, hpq) := acc | do
    let gs ← Tactic.run goal (evalTactic (← `(tactic| constructive_noncomm_ring)))
    unless gs.isEmpty do throwError "constructive_noncomm: the ring check did not close"
  let hcTy ← mkEq (← mkAppM ``HAdd.hAdd #[lhs, ← mkAppM ``Neg.neg #[rhs]])
    (← mkAppM ``HAdd.hAdd #[p, ← mkAppM ``Neg.neg #[q]])
  let hc ← mkFreshExprMVar hcTy
  let gs ← Tactic.run hc.mvarId! (evalTactic (← `(tactic| constructive_noncomm_ring)))
  unless gs.isEmpty do throwError "constructive_noncomm: the combination check did not close"
  goal.assign (← mkAppM ``eq_of_sub_eq_sub_ring #[hpq, hc])

/-- **constructive_split_parts**: take apart every hypothesis `P ∧ Q` into its two parts, and every equation of pairs
    `(a, b) = (c, d)` into `a = c` and `b = d`; fails when there is nothing to take apart. -/
elab "constructive_split_parts" : tactic => do
  let mut progress := false
  for _ in [0:20] do
    let found ← withMainContext do
      for ld in ← getLCtx do
        if ld.isImplementationDetail then continue
        let t ← whnfR (← instantiateMVars ld.type)
        if t.isAppOfArity ``And 2 then return some (ld.fvarId, true)
        if let some (_, l, r) := t.eq? then
          if l.isAppOfArity ``Prod.mk 4 && r.isAppOfArity ``Prod.mk 4 then return some (ld.fvarId, false)
      return none
    match found with
    | none => break
    | some (fv, isAnd) =>
      progress := true
      let g ← getMainGoal
      if isAnd then
        let subgoals ← g.cases fv
        replaceMainGoal (subgoals.map (·.mvarId)).toList
      else
        let g' ← g.withContext do
          let pf ← mkAppM ``Prod.mk.inj #[mkFVar fv]
          let g2 ← g.assert `hpair (← inferType pf) pf
          let (_, g3) ← g2.intro1P
          g3.tryClear fv
        replaceMainGoal [g']
  unless progress do throwError "constructive_split_parts: nothing to take apart"

/-- **constructive_arith**: the choice-free provers tried in turn on one goal: ring identity, linear comparison,
    field identity (with the equations in context), a nonzero fact, the linear prover with case splits, a decision on
    numbers, and for `↔` both directions; last, two sides that are the same operation are compared part by part,
    powers with a symbolic exponent n + 1 are opened into aⁿ·a and casts of 0 and 1 read as numbers, and products and
    quotients by zero are cleared, each followed by the provers again. The stand-in for `grind` and `omega` on
    arithmetic goals, without choice. -/
macro "constructive_arith" : tactic => `(tactic| first
  | constructive_ring
  | constructive_linarith
  | constructive_field
  | (dsimp only; constructive_field)
  | constructive_noncomm_ring
  | constructive_noncomm
  | constructive_nonzero
  | decide_closed
  | (constructor <;> intro _ <;> constructive_linarith_cases)
  | ((try constructive_split_parts) <;> (repeat' (first | exact True.intro | refine ⟨?_, ?_⟩)) <;> first
      | rfl | constructive_ring | constructive_field | constructive_linarith_cases)
  | (refine Prod.ext ?_ ?_ <;> dsimp only <;> (try constructive_split_parts) <;> first
      | constructive_ring | constructive_field | constructive_linarith_cases)
  | (constructive_split_parts; first | constructive_field | constructive_linarith_cases)
  | constructive_linarith_cases
  | (congr 1 <;> constructive_ring)
  | ((simp only [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_zero, Lean.Grind.Semiring.natCast_zero,
        Lean.Grind.Semiring.natCast_one] at *) <;> first
      | constructive_ring | constructive_field | constructive_linarith | constructive_linarith_cases)
  | ((simp only [OrderedFieldFacts.mul_zero, OrderedFieldFacts.zero_mul, OrderedFieldFacts.div_zero]) <;> first
      | constructive_ring | constructive_field))

/-- **constructive_ifs**: close a goal with `if … then … else …` in it: settle each condition the context decides
    (a hypothesis, or a fact the provers find, such as x⁻¹ ≠ 0 from x ≠ 0), then compare the two sides part by part
    (`Sum.inl (a, b) = Sum.inl (c, d)` becomes a = c and b = d); a condition nothing decides is split into its two
    cases, and a case whose facts contradict each other is closed. The stand-in for `split` followed by `simp_all` and
    `grind` on such goals, without choice. -/
syntax "constructive_ifs" : tactic
macro_rules
  | `(tactic| constructive_ifs) => `(tactic| first
    | rfl
    | (exfalso; constructive_arith)
    | (simp (disch := first | assumption | constructive_arith) only [if_pos, if_neg]
       first | rfl | (congr 1 <;> (try congr 1) <;> constructive_arith))
    | (congr 1 <;> (try congr 1) <;> constructive_arith)
    | (split <;> constructive_ifs))

/-! ## The tactic at work -/

section Examples

example (a b c : Int) : (a + b) * c = c * b + a * c := by constructive_ring

example (k a b : Int) : 1 + k * (a + b + k * a * b) = (1 + k * a) * (1 + k * b) := by constructive_ring

example (a b : Int) : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by constructive_ring

example (a : Int) : (a + 1) ^ 3 = a ^ 3 + 3 * a ^ 2 + 3 * a + 1 := by constructive_ring

example {R : Type} [CommRing R] (x y : R) : -(x - y) = y - x := by constructive_ring

example (a b : Nat) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by constructive_ring

example {R : Type} [CommSemiring R] (k a b : R) : a + b + k * a * b = b + a + k * b * a := by constructive_ring

example (a b c : Nat) : a + (b + c) = c + b + a := by constructive_ac
example (a b : Nat) : a + 0 + (0 + b) = b + a := by constructive_ac
example (a b c : Int) (h1 : a ≤ b) (h2 : b < c) : a < c := by constructive_linarith
example (u U : Rat) (h : -U ≤ u ∧ u ≤ U) : 0 ≤ U := by constructive_linarith
example (n m : Nat) (h : 2 * n + 3 ≤ m) : n < m := by constructive_linarith
example (n : Nat) (h : 2 ≤ n) : n = n - 2 + 2 := by constructive_linarith
example (n : Nat) : n % 3 < 3 ∧ True := ⟨by constructive_linarith, trivial⟩
example (n : Nat) (h : n % 2 = 1) : n ≠ 2 * (n / 2) := by constructive_linarith

end Examples

end Moves.ConstructiveRing
