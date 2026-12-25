/-
  4.5.6 Shared records: does the amount two logs share act like a distance?
  =========================================================================

  Companion: topics/4__gravity/4_5_6__shared-records/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  The picture. A finite list of entries, and places whose logs each hold some of them. Two places are far apart when
  many entries sit in one log and not in the other.

  A. One entry. Write 1 for "this log holds it" and 0 for "it doesn't". Whether two logs disagree about the entry is
     the operation at dial −2, a ∘₋₂ b = a + b − 2ab (`disagree_is_dial_minus_two`), and whether either holds it is
     dial −1 (`either_holds_is_dial_minus_one`). At dial −2 a log undoes itself, so the steps A to B and B to C compose
     to the step A to C (`steps_compose`), and the pair term −2pq can only shorten it.
  B. All entries. `apart_add_detour`: apart(A, C) + 2·detour = apart(A, B) + apart(B, C), where the detour counts the
     entries on which B alone differs from both. So the triangle rule always holds (`apart_triangle`), with equality
     exactly when B lies between the other two (`apart_straight_iff`). `apart_from_shared`: the distance is the two
     logs' sizes less twice the shared count.
  C. What sharing by copies can't do. `shared_with_two`: shared(A, B or C) = shared(A, B) + shared(A, C) − (held by all
     three). A geometry's entropies need the opposite sign, so copies meet the test only when no entry is held three
     times (`no_triple_iff_shares_add`).
  D. Where the "one partner" limit comes from. A record of three two-valued cells that is fully tied between A and B and
     also between A and C is 0 (`no_two_full_partners`); and the two ties share a fixed budget
     (`tie_budget`). Both are about the tensor record of core result 2.10, not about counting.

  Known: the size of a symmetric difference is a metric (Fréchet, Nikodym); a two-valued cell has one full partner
  (monogamy: Coffman, Kundu and Wootters 2000). See the page's Known vs new.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SharedRecords

open CircleOp Lean.Grind

/-! ## A. One entry: disagreeing is the operation at dial −2 -/

/-- 1 if the log holds the entry, 0 if it doesn't. -/
def held (b : Bool) : Int := if b then 1 else 0

/-- **Disagreeing about one entry is the operation at dial −2.**
Plain words: two logs disagree about an entry when exactly one holds it: add the two, take away twice "both".
Formal: held (a xor b) = held a ∘₋₂ held b. -/
theorem disagree_is_dial_minus_two (a b : Bool) : held (a ^^ b) = circK (-2) (held a) (held b) := by
  cases a <;> cases b <;> decide

/-- **At least one log holding the entry is the operation at dial −1.** -/
theorem either_holds_is_dial_minus_one (a b : Bool) : held (a || b) = circK (-1) (held a) (held b) := by
  cases a <;> cases b <;> decide

/-- **The steps compose.** At dial −2 a 0-or-1 value is its own undo, so going from a to b and from b to c is going
from a to c. Shape: walking to b and back leaves you where you were. -/
theorem steps_compose {R : Type} [CommRing R] (a b c : R) (hb : b * b = b) :
    circK (-2) (circK (-2) a b) (circK (-2) b c) = circK (-2) a c := by
  have undo : circK (-2) b b = 0 := by
    have e : circK (-2) b b = 2 * b - 2 * (b * b) := by unfold circK; constructive_ring
    rw [e, hb]; constructive_ring
  rw [circK_assoc, ← circK_assoc (-2) b b c, undo]
  unfold circK; constructive_ring

/-! ## B. All entries: a distance -/

variable {ι : Type}

/-- How many entries of E pass a yes-or-no test. -/
def count (E : List ι) (test : ι → Bool) : Nat := E.countP test

/-- **Apart**: how many entries one of the two logs holds and the other doesn't. -/
def apart (E : List ι) (A B : ι → Bool) : Nat := count E fun e => A e ^^ B e

/-- **Shared**: how many entries both logs hold. -/
def shared (E : List ι) (A B : ι → Bool) : Nat := count E fun e => A e && B e

/-- **Detour**: how many entries B alone differs on, held by neither A nor C or by both. -/
def detour (E : List ι) (A B C : ι → Bool) : Nat := count E fun e => (A e ^^ B e) && (B e ^^ C e)

/-- Entry by entry facts add up over the list. -/
theorem count_cons (e : ι) (E : List ι) (test : ι → Bool) :
    (count (e :: E) test : Int) = count E test + held (test e) := by
  unfold count held
  rw [List.countP_cons]
  cases test e <;> simp

/-- **The distance, with its slack.**
Plain words: going from A to C by way of B costs the direct distance, plus twice the entries on which B alone differs.
Formal: apart(A, C) + 2·detour(A, B, C) = apart(A, B) + apart(B, C), on any finite list of entries. -/
theorem apart_add_detour (E : List ι) (A B C : ι → Bool) :
    apart E A C + 2 * detour E A B C = apart E A B + apart E B C := by
  have h : (apart E A C : Int) + 2 * detour E A B C = apart E A B + apart E B C := by
    unfold apart detour
    induction E with
    | nil => rfl
    | cons e E ih =>
      simp only [count_cons]
      have one : ∀ a b c : Bool, held (a ^^ c) + 2 * held ((a ^^ b) && (b ^^ c)) = held (a ^^ b) + held (b ^^ c) := by
        decide
      have := one (A e) (B e) (C e)
      constructive_linarith_cases
  exact Int.ofNat.inj h

/-- **The triangle rule.** No way round is shorter than the direct distance. -/
theorem apart_triangle (E : List ι) (A B C : ι → Bool) : apart E A C ≤ apart E A B + apart E B C := by
  rw [← apart_add_detour E A B C]
  exact Nat.le_add_right _ _

/-- **On the way**: the two steps add up to the direct distance exactly when B has no entry on which it stands alone. -/
theorem apart_straight_iff (E : List ι) (A B C : ι → Bool) :
    apart E A C = apart E A B + apart E B C ↔ detour E A B C = 0 := by
  rw [← apart_add_detour E A B C]
  constructor
  · intro h
    have h2 : 0 = 2 * detour E A B C := Nat.add_left_cancel (n := apart E A C) (by rw [Nat.add_zero]; exact h)
    match hd : detour E A B C with
    | 0 => rfl
    | n + 1 => rw [hd] at h2; exact absurd h2 (Nat.ne_of_lt (Nat.mul_pos (by decide) (Nat.succ_pos n)))
  · intro h; rw [h, Nat.mul_zero, Nat.add_zero]

/-- The distance reads the same both ways, and a log is at distance 0 from itself. -/
theorem apart_comm (E : List ι) (A B : ι → Bool) : apart E A B = apart E B A := by
  unfold apart; congr 1; funext e; exact Bool.xor_comm _ _

theorem apart_self (E : List ι) (A : ι → Bool) : apart E A A = 0 := by
  have h : (apart E A A : Int) = 0 := by
    unfold apart
    induction E with
    | nil => rfl
    | cons e E ih => rw [count_cons, ih, Bool.xor_self]; rfl
  exact Int.ofNat.inj h

/-- **More shared, closer.** The distance is the two logs' sizes less twice what they share. -/
theorem apart_from_shared (E : List ι) (A B : ι → Bool) :
    apart E A B + 2 * shared E A B = count E A + count E B := by
  have h : (apart E A B : Int) + 2 * shared E A B = count E A + count E B := by
    unfold apart shared
    induction E with
    | nil => rfl
    | cons e E ih =>
      simp only [count_cons]
      have one : ∀ a b : Bool, held (a ^^ b) + 2 * held (a && b) = held a + held b := by decide
      have := one (A e) (B e)
      constructive_linarith_cases
  exact Int.ofNat.inj h

/-! ## C. Copies pass the geometry test only when no entry is held three times -/

/-- **Sharing with two places at once.** What A shares with B or C is what it shares with each, less the entries all
three hold: the operation at dial −1, counted. -/
theorem shared_with_two (E : List ι) (A B C : ι → Bool) :
    shared E A (fun e => B e || C e) + (count E fun e => A e && (B e && C e)) = shared E A B + shared E A C := by
  have h : (shared E A (fun e => B e || C e) : Int) + (count E fun e => A e && (B e && C e)) =
      shared E A B + shared E A C := by
    unfold shared
    induction E with
    | nil => rfl
    | cons e E ih =>
      simp only [count_cons]
      have one : ∀ a b c : Bool, held (a && (b || c)) + held (a && (b && c)) = held (a && b) + held (a && c) := by
        decide
      have := one (A e) (B e) (C e)
      constructive_linarith_cases
  exact Int.ofNat.inj h

/-- **The geometry test for copies.** A geometry asks that A share at least as much with B and C together as with each
in turn. Copies never do better than equal, and are equal exactly when no entry is held by all three. -/
theorem no_triple_iff_shares_add (E : List ι) (A B C : ι → Bool) :
    shared E A B + shared E A C ≤ shared E A (fun e => B e || C e) ↔
      (count E fun e => A e && (B e && C e)) = 0 := by
  rw [← shared_with_two E A B C]
  constructor
  · intro h; exact Nat.le_zero.mp (Nat.le_of_add_le_add_left (by rw [Nat.add_zero]; exact h))
  · intro h; rw [h]; exact Nat.le_refl _

/-! ## D. One full partner: from the tensor record, not from counting -/

section Record
variable {R : Type} [CommRing R]

/-- Fully tied between the first two cells: the record flips sign when their values are swapped. For two-valued cells this
is the singlet, 3.3.3's one cell in two places. -/
def TiedAB (T : Bool → Bool → Bool → R) : Prop := ∀ a b c, T a b c = -T b a c

/-- Fully tied between the first cell and the third. -/
def TiedAC (T : Bool → Bool → Bool → R) : Prop := ∀ a b c, T a b c = -T c b a

/-- **No two full partners.**
Plain words: three places, two values, so two of the places always show the same value. Swapping equal values changes
nothing, yet a full tie says it flips the sign. A record equal to its own opposite is 0.
Formal: if T : 2 × 2 × 2 → R flips sign under both swaps, and 2x = 0 only for x = 0, then T = 0. -/
theorem no_two_full_partners (half : ∀ x : R, x = -x → x = 0) (T : Bool → Bool → Bool → R) (hB : TiedAB T)
    (hC : TiedAC T) : ∀ a b c, T a b c = 0 := by
  have sameAB : ∀ a c, T a a c = 0 := fun a c => half _ (hB a a c)
  have sameAC : ∀ a b, T a b a = 0 := fun a b => half _ (hC a b a)
  have sameBC : ∀ a b, T a b b = 0 := fun a b => by rw [hB a b b, sameAC b a]; constructive_ring
  intro a b c
  cases a <;> cases b <;> cases c <;>
    first | exact sameAB _ _ | exact sameAC _ _ | exact sameBC _ _

/-- The budget's identity: three times the whole record, less the tie with B and the tie with C (each measured as twice
the singlet's share), is a sum of squares. So the two shares add up to at most 3/2 of the whole, where copies could
reach 2. The eight letters are the record's entries, tabc = T a b c. -/
theorem tie_budget (t000 t001 t010 t011 t100 t101 t110 t111 : R) :
    3 * (t000*t000 + t001*t001 + t010*t010 + t011*t011 + t100*t100 + t101*t101 + t110*t110 + t111*t111)
      - ((t010 - t100)*(t010 - t100) + (t011 - t101)*(t011 - t101))
      - ((t001 - t100)*(t001 - t100) + (t011 - t110)*(t011 - t110))
    = 3 * (t000*t000 + t111*t111)
      + ((t001 + t010 + t100)*(t001 + t010 + t100) + (t001 - t010)*(t001 - t010))
      + ((t110 + t101 + t011)*(t110 + t101 + t011) + (t110 - t101)*(t110 - t101)) := by
  constructive_ring

end Record

end SharedRecords
