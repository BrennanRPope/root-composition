/-
  FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing: a ring prover that never uses choice (tree 9.2.5)
  ======================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/README.md, section "Moves as programs", and docs/CHOICE-FREE.md.
  Core Lean 4 only.

  Brennan, Dec 17, 2026: "I want everything in root composition to be constructive, and not reliant on choice.
  That needs to be the new bar." Most of the library's ring arithmetic is done by `grind`, and every `grind` proof
  reaches `Classical.choice` twice over: it argues by contradiction, and its ring normaliser sorts monomials with a
  well-founded recursion (`Lean.Grind.CommRing.Mon.revlexWF`), and core Lean's `WellFounded.fix` reaches choice.
  This file is a ring prover that does neither. It reads both sides of an equation into trees (`RExpr`), turns each
  tree into a list of signed monomials by plain structural recursion, and checks by evaluation that the difference
  cancels to nothing. Every step is proved sound from the fields of `Lean.Grind.CommRing` alone, so a proof by
  `constructive_ring` uses only `propext`.

  The picture: write both sides out as sums of products of letters, each product with a plus or minus sign. Put
  every product of the left side in a bag, and every product of the right side in with its sign turned over. A
  product meeting its own opposite in the bag cancels with it. The equation holds when the bag ends up empty.

  Credit: reflection is the standard technique behind Lean's `ring`, `grind` and `omega`, and behind the one-dial
  `circ_ac` that `constructive_ac` (section 5) replaced on Dec 18, 2026; nothing here is new as mathematics. The difference from `grind`'s normaliser is only that nothing is
  sorted and no proof argues by contradiction. Numerals are kept as that many copies of 1, so the prover is meant for
  identities with small constants (the library's ring laws); a large constant makes a long list.

  Sections:
    1. Trees and what they mean.
    2. Signed monomials and lists of them, each operation proved sound.
    3. The normaliser and the check, proved sound.
    4. The tactic `constructive_ring`.
    5. Grouping, order and a unit: `constructive_ac`.
    6. Linear comparisons of integers and whole numbers: `constructive_linarith`.
    7. Linear comparisons in an ordered field (the fractions, or any type with core Lean's ordered-field classes):
       the same tactic, with number denominators cleared by a step proved sound once.
-/

import Lean

namespace Moves.ConstructiveRing

open Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 0. Ring facts from the fields of `Lean.Grind.CommRing`, each proved without choice

Core Lean proves several of these too (`Lean.Grind.Ring.neg_mul` and others), but its proofs reach choice. -/

section SemiringFacts
universe u
variable {α : Type u} [CommSemiring α]

theorem zero_add' (a : α) : 0 + a = a := by rw [Semiring.add_comm, Semiring.add_zero]

theorem add_left_comm' (a b c : α) : a + (b + c) = b + (a + c) := by
  rw [← Semiring.add_assoc, Semiring.add_comm a b, Semiring.add_assoc]

theorem mul_left_comm' (a b c : α) : a * (b * c) = b * (a * c) := by
  rw [← Semiring.mul_assoc, CommSemiring.mul_comm a b, Semiring.mul_assoc]

theorem pow_add' (a : α) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Semiring.pow_zero, Semiring.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Semiring.pow_succ, Semiring.pow_succ, ih, Semiring.mul_assoc]

end SemiringFacts

section Facts
universe u
variable {α : Type u} [CommRing α]

theorem add_neg_cancel' (a : α) : a + -a = 0 := by rw [Semiring.add_comm, Ring.neg_add_cancel]

/-- If a + b = 0 then a = −b. -/
theorem eq_neg_of_add_eq_zero' {a b : α} (h : a + b = 0) : a = -b := by
  rw [← Semiring.add_zero a, ← add_neg_cancel' b, ← Semiring.add_assoc, h, zero_add']

theorem neg_mul' (a b : α) : -a * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero'
  rw [← Semiring.right_distrib, Ring.neg_add_cancel, Semiring.zero_mul]

theorem mul_neg' (a b : α) : a * -b = -(a * b) := by
  rw [CommSemiring.mul_comm, neg_mul', CommSemiring.mul_comm]

theorem neg_neg' (a : α) : -(-a) = a := by
  apply Eq.symm; apply eq_neg_of_add_eq_zero'; exact add_neg_cancel' a

theorem neg_add' (a b : α) : -(a + b) = -a + -b := by
  apply Eq.symm; apply eq_neg_of_add_eq_zero'
  rw [Semiring.add_assoc, add_left_comm' (-b), Ring.neg_add_cancel, Semiring.add_zero, Ring.neg_add_cancel]

/-- a − b = 0 gives a = b. -/
theorem eq_of_sub_eq_zero' {a b : α} (h : a + -b = 0) : a = b := by
  rw [eq_neg_of_add_eq_zero' h, neg_neg']

/-- An equation that holds up to a multiple of another one: if p = q and l − r = c·(p − q), then l = r. The cofactor
c is given by hand and the identity l − r = c·(p − q) is checked by `constructive_ring`. This is how a field step uses
the inverse's own law k·k⁻¹ = 1 without splitting into cases (no choice). -/
theorem eq_of_sub_eq_mul_sub {l r p q : α} (c : α) (h : p = q) (hc : l + -r = c * (p + -q)) : l = r := by
  apply eq_of_sub_eq_zero'
  rw [hc, h, add_neg_cancel', Semiring.mul_zero]

end Facts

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

/-! ## 2. Signed monomials and lists of them -/

/-- A monomial: the exponent of atom 0, of atom 1, and so on (no trailing zeros arise). -/
abbrev Mon := List Nat

/-- A signed monomial: `true` for plus, `false` for minus. -/
abbrev Term := Bool × Mon

/-- A sum of signed monomials. -/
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

/-- The sign of a product: plus when the signs agree. -/
def sameSign : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

/-- Multiply two signed monomials. -/
def Term.mul : Term → Term → Term
  | (s, m), (r, n) => (sameSign s r, Mon.mul m n)

/-- Turn a sign over. -/
def Term.flip : Term → Term
  | (true, m) => (false, m)
  | (false, m) => (true, m)

/-- Put a signed monomial into the bag: it cancels with its opposite if that is there, else it joins the bag. -/
def Poly.insert (t : Term) : Poly → Poly
  | [] => [t]
  | h :: p => if h.2 = t.2 ∧ h.1 = !t.1 then p else h :: Poly.insert t p

/-- Add two bags: put every term of the first into the second. -/
def Poly.add : Poly → Poly → Poly
  | [], q => q
  | t :: p, q => Poly.insert t (Poly.add p q)

/-- Turn every sign over. -/
def Poly.neg (p : Poly) : Poly := p.map Term.flip

/-- Multiply two bags term by term. -/
def Poly.mul : Poly → Poly → Poly
  | [], _ => []
  | t :: p, q => Poly.add (q.map (Term.mul t)) (Poly.mul p q)

/-- The bag for the numeral n: n copies of +1. -/
def Poly.ofNat : Nat → Poly
  | 0 => []
  | n + 1 => Poly.insert (true, []) (Poly.ofNat n)

/-- The bag for p to the n. -/
def Poly.pow (p : Poly) : Nat → Poly
  | 0 => [(true, [])]
  | n + 1 => Poly.mul (Poly.pow p n) p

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
      simp only [Mon.mul, Mon.denote, ih, pow_add']
      rw [Semiring.mul_assoc, Semiring.mul_assoc, mul_left_comm' (ρ i ^ b) (Mon.denote ρ (i + 1) m)]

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

def Term.denote (ρ : Nat → α) : Term → α
  | (true, m) => Mon.denote ρ 0 m
  | (false, m) => -Mon.denote ρ 0 m

def Poly.denote (ρ : Nat → α) : Poly → α
  | [] => 0
  | t :: p => Term.denote ρ t + Poly.denote ρ p

theorem Term.denote_flip (ρ : Nat → α) (t : Term) : Term.denote ρ t.flip = -Term.denote ρ t := by
  obtain ⟨s, m⟩ := t
  cases s <;> simp only [Term.flip, Term.denote, neg_neg']

theorem Term.denote_mul (ρ : Nat → α) (t u : Term) :
    Term.denote ρ (Term.mul t u) = Term.denote ρ t * Term.denote ρ u := by
  obtain ⟨s, m⟩ := t
  obtain ⟨r, n⟩ := u
  cases s <;> cases r <;>
    simp only [Term.mul, sameSign, Term.denote, Mon.denote_mul, neg_mul', mul_neg', neg_neg']

theorem Poly.denote_insert (ρ : Nat → α) (t : Term) (p : Poly) :
    Poly.denote ρ (Poly.insert t p) = Term.denote ρ t + Poly.denote ρ p := by
  induction p with
  | nil => simp only [Poly.insert, Poly.denote]
  | cons h p ih =>
    unfold Poly.insert
    split
    · rename_i hc
      obtain ⟨hm, hs⟩ := hc
      have : Term.denote ρ h = -Term.denote ρ t := by
        obtain ⟨s, m⟩ := h; obtain ⟨r, n⟩ := t
        simp only at hm hs; subst hm; subst hs
        cases r <;> simp only [Term.denote, Bool.not_false, Bool.not_true, neg_neg']
      simp only [Poly.denote]
      rw [this, ← Semiring.add_assoc, add_neg_cancel', zero_add']
    · simp only [Poly.denote, ih]
      exact add_left_comm' _ _ _

theorem Poly.denote_add (ρ : Nat → α) (p q : Poly) :
    Poly.denote ρ (Poly.add p q) = Poly.denote ρ p + Poly.denote ρ q := by
  induction p with
  | nil => simp only [Poly.add, Poly.denote, zero_add']
  | cons t p ih => simp only [Poly.add, Poly.denote_insert, ih, Poly.denote, Semiring.add_assoc]

theorem Poly.denote_neg (ρ : Nat → α) (p : Poly) : Poly.denote ρ (Poly.neg p) = -Poly.denote ρ p := by
  induction p with
  | nil =>
    simp only [Poly.neg, List.map, Poly.denote]
    exact (eq_neg_of_add_eq_zero' (Semiring.add_zero 0))
  | cons t p ih =>
    simp only [Poly.neg, List.map, Poly.denote] at ih ⊢
    rw [Term.denote_flip, ih, neg_add']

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

theorem Poly.denote_one (ρ : Nat → α) : Poly.denote ρ [(true, [])] = 1 := by
  simp only [Poly.denote, Term.denote, Mon.denote, Semiring.add_zero]

theorem Poly.denote_ofNat (ρ : Nat → α) (n : Nat) : Poly.denote ρ (Poly.ofNat n) = OfNat.ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Poly.ofNat, Poly.denote_insert, ih]
    rw [Semiring.ofNat_succ, Semiring.add_comm]
    simp only [Term.denote, Mon.denote]

theorem Poly.denote_pow (ρ : Nat → α) (p : Poly) (n : Nat) :
    Poly.denote ρ (Poly.pow p n) = Poly.denote ρ p ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact Poly.denote_one ρ
  | succ n ih => simp only [Poly.pow, Poly.denote_mul, ih, Semiring.pow_succ]

end Sound

/-! ## 3. The normaliser and the check -/

/-- The normaliser: a tree to a bag of signed monomials. -/
def RExpr.toPoly : RExpr → Poly
  | .atom i => [(true, Mon.atom i)]
  | .num n => Poly.ofNat n
  | .add a b => Poly.add a.toPoly b.toPoly
  | .mul a b => Poly.mul a.toPoly b.toPoly
  | .neg a => Poly.neg a.toPoly
  | .sub a b => Poly.add a.toPoly (Poly.neg b.toPoly)
  | .pow a n => Poly.pow a.toPoly n

/-- The check: the left bag with the right bag's signs turned over cancels to nothing. -/
def RExpr.check (a b : RExpr) : Bool := (Poly.add a.toPoly (Poly.neg b.toPoly)).isEmpty

section Check
universe u
variable {α : Type u} [CommRing α]

theorem RExpr.denote_toPoly (ρ : Nat → α) (e : RExpr) : Poly.denote ρ e.toPoly = e.denote ρ := by
  induction e with
  | atom i =>
    simp only [RExpr.toPoly, RExpr.denote, Poly.denote, Term.denote, Mon.denote_atom,
      Nat.zero_add, Semiring.add_zero]
  | num n => exact Poly.denote_ofNat ρ n
  | add a b iha ihb => simp only [RExpr.toPoly, RExpr.denote, Poly.denote_add, iha, ihb]
  | mul a b iha ihb => simp only [RExpr.toPoly, RExpr.denote, Poly.denote_mul, iha, ihb]
  | neg a iha => simp only [RExpr.toPoly, RExpr.denote, Poly.denote_neg, iha]
  | sub a b iha ihb =>
    simp only [RExpr.toPoly, RExpr.denote, Poly.denote_add, Poly.denote_neg, iha, ihb, Ring.sub_eq_add_neg]
  | pow a n iha => simp only [RExpr.toPoly, RExpr.denote, Poly.denote_pow, iha]

/-- **Soundness**: when the check passes, the two trees mean the same thing in every commutative ring. -/
theorem RExpr.eq_of_check (ρ : Nat → α) (a b : RExpr) (h : RExpr.check a b = true) :
    a.denote ρ = b.denote ρ := by
  have hnil : Poly.add a.toPoly (Poly.neg b.toPoly) = [] := by
    unfold RExpr.check at h
    revert h
    cases Poly.add a.toPoly (Poly.neg b.toPoly) with
    | nil => intro _; rfl
    | cons _ _ => intro h; exact Bool.noConfusion h
  have e := congrArg (Poly.denote ρ) hnil
  rw [Poly.denote_add, Poly.denote_neg, RExpr.denote_toPoly, RExpr.denote_toPoly] at e
  exact eq_of_sub_eq_zero' e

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
  | nil => simp only [List.nil_append, SPoly.denote, zero_add']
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
        exact add_left_comm' _ _ _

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
    if let some n := (← instantiateMVars (e.getArg! 5)).nat? then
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
    if let some n := (← instantiateMVars (e.getArg! 5)).nat? then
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

/-! ## 5. Grouping, order and a unit: `constructive_ac`

  The same idea for one associative, commutative operation (what core Lean's `ac_rfl` does): read both sides into
  trees of the operation, list their leaves, and check that the two lists hold the same atoms the same number of
  times. Core's `ac_rfl` reaches choice through the bit operations its sorting uses; this check only removes one
  atom at a time. A leaf list is folded with "nothing" as a unit, so removing the last atom needs no case split.
  When the operation has a unit (a `Std.LawfulIdentity` instance), copies of the unit are dropped as leaves, so
  `x ∘ 0 ∘ y = y ∘ x` closes too; that is the parameter that took over `circ_ac` (Dec 18, 2026, Brennan's yes:
  one tactic for grouping, order and dropping a unit, on any operation, in place of one written for `circK` only). -/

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

/-- **constructive_ac**: close `lhs = rhs` when the two sides are equal up to grouping and order of one operation
that has `Std.Associative` and `Std.Commutative` instances (the same interface as core's `ac_rfl`), and, when the
operation also has a `Std.LawfulIdentity` instance, up to dropping copies of its unit; without choice. -/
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
    linAtom e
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
    | throwError "constructive_linarith: no combination of the comparisons in context gives a contradiction"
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

section OrderFacts
universe u
variable {α : Type u} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

theorem lt_irrefl' (a : α) : ¬ a < a := fun h => ((Std.LawfulOrderLT.lt_iff a a).mp h).2 (Std.IsPreorder.le_refl a)

theorem le_of_lt' {a b : α} (h : a < b) : a ≤ b := ((Std.LawfulOrderLT.lt_iff a b).mp h).1

theorem lt_of_le_of_lt' {a b c : α} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have ⟨h2a, h2b⟩ := (Std.LawfulOrderLT.lt_iff b c).mp h2
  exact (Std.LawfulOrderLT.lt_iff a c).mpr ⟨Std.IsPreorder.le_trans _ _ _ h1 h2a,
    fun h => h2b (Std.IsPreorder.le_trans _ _ _ h h1)⟩

theorem lt_of_lt_of_le' {a b c : α} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have ⟨h1a, h1b⟩ := (Std.LawfulOrderLT.lt_iff a b).mp h1
  exact (Std.LawfulOrderLT.lt_iff a c).mpr ⟨Std.IsPreorder.le_trans _ _ _ h1a h2,
    fun h => h1b (Std.IsPreorder.le_trans _ _ _ h2 h)⟩

theorem add_le_add_right' {a b : α} (h : a ≤ b) (c : α) : a + c ≤ b + c := (OrderedAdd.add_le_left_iff c).mp h

theorem add_lt_add_right' {a b : α} (h : a < b) (c : α) : a + c < b + c := by
  have ⟨h1, h2⟩ := (Std.LawfulOrderLT.lt_iff a b).mp h
  exact (Std.LawfulOrderLT.lt_iff _ _).mpr ⟨add_le_add_right' h1 c, fun h' => h2 ((OrderedAdd.add_le_left_iff c).mpr h')⟩

theorem sub_nonneg_of_le' {a b : α} (h : a ≤ b) : 0 ≤ b - a := by
  have := add_le_add_right' h (-a)
  rwa [add_neg_cancel', ← Ring.sub_eq_add_neg] at this

theorem sub_pos_of_lt' {a b : α} (h : a < b) : 0 < b - a := by
  have := add_lt_add_right' h (-a)
  rwa [add_neg_cancel', ← Ring.sub_eq_add_neg] at this

theorem le_of_eq' {a b : α} (h : a = b) : a ≤ b := h ▸ Std.IsPreorder.le_refl a

theorem lt_of_not_le' {a b : α} (h : ¬ a ≤ b) : b < a :=
  (Std.LawfulOrderLT.lt_iff b a).mpr ⟨(Std.IsLinearPreorder.le_total a b).resolve_left h, h⟩

theorem le_of_not_lt' {a b : α} [Decidable (b ≤ a)] (h : ¬ a < b) : b ≤ a :=
  Decidable.byContradiction fun hn =>
    h ((Std.LawfulOrderLT.lt_iff a b).mpr ⟨(Std.IsLinearPreorder.le_total a b).resolve_right hn, hn⟩)

/-- A goal `a ≤ b`, by refuting `b < a` (needs only that `≤` can be decided). -/
theorem le_of_lt_imp_false {a b : α} [Decidable (a ≤ b)] (h : b < a → False) : a ≤ b :=
  Decidable.byContradiction fun hn => h (lt_of_not_le' hn)

/-- A goal `a < b`, by refuting `b ≤ a` (no decision needed: the order is total). -/
theorem lt_of_le_imp_false {a b : α} (h : b ≤ a → False) : a < b :=
  (Std.LawfulOrderLT.lt_iff a b).mpr ⟨(Std.IsLinearPreorder.le_total a b).resolve_right h, h⟩

theorem add_nonneg' {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add_right' ha b
  rw [zero_add'] at this
  exact Std.IsPreorder.le_trans _ _ _ hb this

theorem add_pos_of_pos_of_nonneg' {a b : α} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have := add_lt_add_right' ha b
  rw [zero_add'] at this
  exact lt_of_le_of_lt' hb this

theorem add_pos_of_nonneg_of_pos' {a b : α} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [Semiring.add_comm]; exact add_pos_of_pos_of_nonneg' hb ha

theorem zero_lt_one' : (0 : α) < 1 := OrderedRing.zero_lt_one

theorem ofNat_nonneg' (n : Nat) : 0 ≤ (OfNat.ofNat n : α) := by
  induction n with
  | zero => exact Std.IsPreorder.le_refl _
  | succ n ih => rw [Semiring.ofNat_succ]; exact add_nonneg' ih (le_of_lt' zero_lt_one')

theorem ofNat_pos' (n : Nat) : 0 < (OfNat.ofNat (n + 1) : α) := by
  rw [Semiring.ofNat_succ]; exact add_pos_of_nonneg_of_pos' (ofNat_nonneg' n) zero_lt_one'

/-- `n · a ≥ 0` for `a ≥ 0`, by adding `a` to itself (no multiplication rule needed). -/
theorem ofNat_mul_nonneg (n : Nat) {a : α} (ha : 0 ≤ a) : 0 ≤ (OfNat.ofNat n : α) * a := by
  induction n with
  | zero => rw [Semiring.zero_mul]; exact Std.IsPreorder.le_refl _
  | succ n ih => rw [Semiring.ofNat_succ, Semiring.right_distrib, Semiring.one_mul]; exact add_nonneg' ih ha

theorem ofNat_mul_pos (n : Nat) {a : α} (ha : 0 < a) : 0 < (OfNat.ofNat (n + 1) : α) * a := by
  rw [Semiring.ofNat_succ, Semiring.right_distrib, Semiring.one_mul]
  exact add_pos_of_nonneg_of_pos' (ofNat_mul_nonneg n (le_of_lt' ha)) ha

theorem ofNat_ne_zero' (n : Nat) : (OfNat.ofNat (n + 1) : α) ≠ 0 := by
  intro h; have := ofNat_pos' (α := α) n; rw [h] at this; exact lt_irrefl' _ this

end OrderFacts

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

theorem mul_pow' (a b : α) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero, Semiring.mul_one]
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, ih]; constructive_ring

theorem mul_inv_ofNat (n : Nat) : (OfNat.ofNat (n + 1) : α) * (OfNat.ofNat (n + 1) : α)⁻¹ = 1 :=
  Field.mul_inv_cancel (ofNat_ne_zero' n)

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
    rw [numProd_repeat, ← iha, mul_pow']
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
    rw [Semiring.mul_assoc]; exact ofNat_mul_nonneg n ih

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
    | succ n => exact ofNat_mul_pos n (ih hl.2)

/-- A hypothesis `a ≤ b`, read as `0 ≤ body` with the number denominators cleared. -/
theorem fact_le (ρ : Nat → α) (a b : FExpr) (h : a.denote ρ ≤ b.denote ρ) :
    0 ≤ (FExpr.sub b a).clear.2.denote (extEnv ρ) := by
  rw [← FExpr.clear_sound]; exact numProd_mul_nonneg _ _ (sub_nonneg_of_le' h)

/-- A hypothesis `a < b`, read as `0 < body`. -/
theorem fact_lt (ρ : Nat → α) (a b : FExpr) (h : a.denote ρ < b.denote ρ) :
    0 < (FExpr.sub b a).clear.2.denote (extEnv ρ) := by
  rw [← FExpr.clear_sound]; exact numProd_mul_pos _ _ (FExpr.clear_allPos _) (sub_pos_of_lt' h)

theorem t_smul_nn (σ : Nat → α) (c : Nat) {x : RExpr} (h : 0 ≤ x.denote σ) : 0 ≤ (RExpr.mul (.num c) x).denote σ :=
  ofNat_mul_nonneg c h

theorem t_smul_pos (σ : Nat → α) (c : Nat) {x : RExpr} (h : 0 < x.denote σ) :
    0 < (RExpr.mul (.num (c + 1)) x).denote σ := ofNat_mul_pos c h

theorem t_add_nn (σ : Nat → α) {x y : RExpr} (h1 : 0 ≤ x.denote σ) (h2 : 0 ≤ y.denote σ) :
    0 ≤ (RExpr.add x y).denote σ := add_nonneg' h1 h2

theorem t_add_pn (σ : Nat → α) {x y : RExpr} (h1 : 0 < x.denote σ) (h2 : 0 ≤ y.denote σ) :
    0 < (RExpr.add x y).denote σ := add_pos_of_pos_of_nonneg' h1 h2

theorem t_add_np (σ : Nat → α) {x y : RExpr} (h1 : 0 ≤ x.denote σ) (h2 : 0 < y.denote σ) :
    0 < (RExpr.add x y).denote σ := add_pos_of_nonneg_of_pos' h1 h2

theorem t_add_pp (σ : Nat → α) {x y : RExpr} (h1 : 0 < x.denote σ) (h2 : 0 < y.denote σ) :
    0 < (RExpr.add x y).denote σ := add_pos_of_pos_of_nonneg' h1 (le_of_lt' h2)

/-- The last step: a sum at least zero that equals a negative number. -/
theorem t_contra_nn (σ : Nat → α) (S : RExpr) (k : Nat) (h : 0 ≤ S.denote σ)
    (hc : RExpr.check S (.neg (.num (k + 1))) = true) : False := by
  have e := RExpr.eq_of_check σ _ _ hc
  rw [e] at h
  have := add_pos_of_nonneg_of_pos' h (ofNat_pos' (α := α) k)
  have z : -(OfNat.ofNat (k + 1) : α) + OfNat.ofNat (k + 1) = 0 := Ring.neg_add_cancel _
  exact lt_irrefl' (0 : α) (z ▸ this)

/-- The last step: a sum above zero that equals zero or a negative number. -/
theorem t_contra_pos (σ : Nat → α) (S : RExpr) (k : Nat) (h : 0 < S.denote σ)
    (hc : RExpr.check S (.neg (.num k)) = true) : False := by
  have e := RExpr.eq_of_check σ _ _ hc
  rw [e] at h
  have := add_pos_of_pos_of_nonneg' h (ofNat_nonneg' (α := α) k)
  have z : -(OfNat.ofNat k : α) + OfNat.ofNat k = 0 := Ring.neg_add_cancel _
  exact lt_irrefl' (0 : α) (z ▸ this)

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
    if let some n := (← instantiateMVars (e.getArg! 5)).nat? then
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
def fieldFactsOf (α : Expr) (h : Expr) (ty : Expr) : MetaM (Array (Expr × Expr × Bool × Expr)) := do
  let ty ← instantiateMVars ty
  let isα (t : Expr) : MetaM Bool := withReducible (isDefEq t α)
  match ty.getAppFnArgs with
  | (``LE.le, #[t, _, a, b]) => if ← isα t then return #[(a, b, false, h)] else return #[]
  | (``LT.lt, #[t, _, a, b]) => if ← isα t then return #[(a, b, true, h)] else return #[]
  | (``GE.ge, #[t, _, a, b]) => if ← isα t then return #[(b, a, false, h)] else return #[]
  | (``GT.gt, #[t, _, a, b]) => if ← isα t then return #[(b, a, true, h)] else return #[]
  | (``Eq, #[t, a, b]) =>
    if ← isα t then
      return #[(a, b, false, ← mkAppM ``le_of_eq' #[h]), (b, a, false, ← mkAppM ``le_of_eq' #[← mkEqSymm h])]
    else return #[]
  | (``Not, #[p]) =>
    match p.getAppFnArgs with
    | (``LE.le, #[t, _, a, b]) | (``GE.ge, #[t, _, b, a]) =>
      if ← isα t then return #[(b, a, true, ← mkAppM ``lt_of_not_le' #[h])] else return #[]
    | (``LT.lt, #[t, _, a, b]) | (``GT.gt, #[t, _, b, a]) =>
      if ← isα t then
        try return #[(b, a, false, ← mkAppM ``le_of_not_lt' #[h])] catch _ => return #[]
      else return #[]
    | _ => return #[]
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
    let _ ← mkAppOptM ``zero_lt_one' #[t, none, none, none, none, none, none]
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
      let [g'] ← g.apply (← mkConstWithFreshMVarLevels ``le_of_lt_imp_false) | throwError "constructive_linarith: could not negate the goal"
      let (_, g') ← g'.intro1P
      return [(g', some t)]
    else return [(g, none)]
  | (``LT.lt, #[t, _, _, _]) =>
    if ← isOrderedField t then
      let [g'] ← g.apply (← mkConstWithFreshMVarLevels ``lt_of_le_imp_false) | throwError "constructive_linarith: could not negate the goal"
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
example (n m : Nat) (h : 2 * n + 3 ≤ m) : n < m := by constructive_linarith
example (n : Nat) (h : 2 ≤ n) : n = n - 2 + 2 := by constructive_linarith
example (n : Nat) : n % 3 < 3 ∧ True := ⟨by constructive_linarith, trivial⟩
example (n : Nat) (h : n % 2 = 1) : n ≠ 2 * (n / 2) := by constructive_linarith

end Examples

end Moves.ConstructiveRing
