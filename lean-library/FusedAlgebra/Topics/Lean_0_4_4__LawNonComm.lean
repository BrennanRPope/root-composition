import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
/-
  0.4.4 The operation at more levels: the core facts where order matters (quaternions, matrices)
  ========================================================================================

  Companion: topics/0__trunk/0_4_4__operation-at-levels/README.md. Core Lean only (no mathlib), no `sorry`.

  Base has the operation where order may matter, with the dial between the two elements: a ∘ₖ b = a + b + a·k·b
  (`CircleOp.circK`). Its identity, its grouping and its slopes hold there for every dial. This page writes the dial in front,
  a + b + k·a·b (`circN`), as one does when the dial is an ordinary number. That is the same operation as soon as the dial
  slides past the first element (`circN_eq_circK_of_comm`), and it is no second operation: what holds for it is read off
  Base. Here the values live in any ring R where order may matter (quaternions, n×n matrices); `hk` says that the dial k commutes
  with every value.
    1. the lift: 1 + k·(a ∘ b) = (1 + k·a)(1 + k·b)  (`lift`);
    2. grouping (associativity) and the identity 0  (`assoc`, `zero_circ`, `circ_zero`). With the dial in front, grouping
       holds exactly when k·(k·a) = k·(a·k) for every a  (`circN_assoc_iff`);
    3. the order gap: a ∘ b − b ∘ a = k·(ab − ba)  (`order_gap`);
    4. the half turn, in general: if a's slope u = 1 + k·a squares to −1, then a ∘ a sits at slope −1 (value −2/k,
       the identity's mirror across the wall) and four copies come home to slope 1 (value 0)  (`half_turn`,
       `full_turn_home`);
    5. the half turn on actual quaternions (integer entries, k = 1): with a = i − 1, a ∘ a = −2 and
       (a ∘ a) ∘ (a ∘ a) = 0  (`quat_half_turn`, `quat_full_turn`).
-/
namespace CircleOp.LawNonComm
open Lean.Grind

section General
variable {R : Type} [Ring R]

/-- **The operation with its dial written in front**, a + b + k·a·b, for values that need not commute.
    Plain words: the way one writes it when the dial is an ordinary number. It is a way of writing `CircleOp.circK`, where
    the dial sits between the two elements: the two agree wherever the dial slides past the first one. -/
def circN (k : R) : R → R → R := composeWithCrossTerm fun a b => k * a * b

/-- The same, written out. -/
theorem circN_eq_add_add_mul (k a b : R) : circN k a b = a + b + k * a * b := rfl

/-- Where the dial slides past the first element, the form with the dial in front is the operation. -/
theorem circN_eq_circK_of_comm (k a b : R) (dial_slides : k * a = a * k) : circN k a b = circK k a b :=
  congrArg (a + b + · * b) dial_slides

/-- Slopes multiply in order, also where a and b don't commute, as long as the dial k commutes with everything: 1 + k·(a ∘ b) = (1 + k·a)(1 + k·b). -/
theorem lift (k a b : R) (hk : ∀ x : R, k * x = x * k) :
    1 + k * circN k a b = (1 + k * a) * (1 + k * b) := by
  rw [circN_eq_circK_of_comm k a b (hk a), slope_of_circK_equal_product_of_slopes]

theorem zero_circ (k a : R) : circN k 0 a = a :=
  zero_composeWithCrossTerm (cross := fun a b => k * a * b) (by rw [Semiring.mul_zero, Semiring.zero_mul])

theorem circ_zero (k a : R) : circN k a 0 = a := composeWithCrossTerm_zero (Semiring.mul_zero (k * a))

theorem order_gap (k a b : R) : circN k a b - circN k b a = k * (a * b - b * a) := by
  simp only [circN_eq_add_add_mul]
  rw [Ring.sub_eq_add_neg (a * b), Ring.sub_eq_add_neg, Semiring.left_distrib, OrderedFieldFacts.mul_neg,
    Semiring.mul_assoc k a b, Semiring.mul_assoc k b a, OrderedFieldFacts.neg_add, OrderedFieldFacts.neg_add]
  have e : a + b + k * (a * b) + (-b + -a + -(k * (b * a))) =
      (a + -a) + (b + -b) + (k * (a * b) + -(k * (b * a))) := by constructive_ac
  rw [e, OrderedFieldFacts.add_neg_cancel, OrderedFieldFacts.add_neg_cancel, OrderedFieldFacts.zero_add,
    OrderedFieldFacts.zero_add]

/-- **With the dial in front, grouping asks the dial to slide past the elements**: a + b + k·a·b groups for every three
    elements exactly when k·(k·a) = k·(a·k) for every a. With the dial in between it always groups (`CircleOp.circK_assoc`),
    and for an ordinary number the two are one. -/
theorem circN_assoc_iff (k : R) :
    (∀ a b c : R, circN k (circN k a b) c = circN k a (circN k b c)) ↔ ∀ a : R, k * (k * a) = k * (a * k) := by
  constructor
  · intro groups a; have with_ones := groups a 1 1; simp only [circN_eq_add_add_mul] at with_ones; constructive_noncomm
  · intro slides a b c
    have slid := congrArg (· * b * c) (slides a); simp only [Semiring.mul_assoc] at slid
    have gap : circN k (circN k a b) c - circN k a (circN k b c) = k * (k * (a * (b * c))) - k * (a * (k * (b * c))) := by
      simp only [circN_eq_add_add_mul]; constructive_noncomm_ring
    rw [slid] at gap
    exact OrderedFieldFacts.eq_of_sub_eq_zero (by rw [← Ring.sub_eq_add_neg, gap, Ring.sub_eq_add_neg, OrderedFieldFacts.add_neg_cancel])

theorem assoc (k a b c : R) (hk : ∀ x : R, k * x = x * k) :
    circN k (circN k a b) c = circN k a (circN k b c) :=
  (circN_assoc_iff k).mpr (fun x => congrArg (k * ·) (hk x)) a b c

/-- The half turn: a slope that squares to −1 puts a ∘ a at slope −1, the identity's mirror. -/
theorem half_turn (k a u : R) (hk : ∀ x : R, k * x = x * k) (hu : 1 + k * a = u) (huu : u * u = -1) :
    1 + k * circN k a a = -1 := by
  rw [lift k a a hk, hu, huu]

/-- Two half turns (a full 4π) come home to slope 1. -/
theorem full_turn_home (k a u : R) (hk : ∀ x : R, k * x = x * k) (hu : 1 + k * a = u) (huu : u * u = -1) :
    1 + k * circN k (circN k a a) (circN k a a) = 1 := by
  rw [lift k _ _ hk, half_turn k a u hk hu huu, OrderedFieldFacts.neg_mul, Semiring.one_mul,
    OrderedFieldFacts.neg_neg]

end General

/-! ## Actual quaternions (integer entries) -/

/-- A quaternion w + x·i + y·j + z·k with integer entries. -/
structure Quat where
  w : Int
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

def Quat.add (p q : Quat) : Quat := ⟨p.w + q.w, p.x + q.x, p.y + q.y, p.z + q.z⟩
def Quat.mul (p q : Quat) : Quat :=
  ⟨p.w*q.w - p.x*q.x - p.y*q.y - p.z*q.z, p.w*q.x + p.x*q.w + p.y*q.z - p.z*q.y,
   p.w*q.y - p.x*q.z + p.y*q.w + p.z*q.x, p.w*q.z + p.x*q.y - p.y*q.x + p.z*q.w⟩
/-- The operation at k = 1 on quaternions. -/
def Quat.circ : Quat → Quat → Quat := @CircleOp.composeWithCrossTerm Quat ⟨Quat.add⟩ Quat.mul

def qi : Quat := ⟨0, 1, 0, 0⟩
def qj : Quat := ⟨0, 0, 1, 0⟩

/-- Order matters on quaternions: i·j = k but j·i = −k. -/
theorem quat_order_matters : Quat.mul qi qj ≠ Quat.mul qj qi := by decide

/-- a = i − 1 has slope 1 + a = i; a ∘ a = −2: a full 2π turn lands on the identity's mirror. -/
theorem quat_half_turn : Quat.circ ⟨-1, 1, 0, 0⟩ ⟨-1, 1, 0, 0⟩ = ⟨-2, 0, 0, 0⟩ := by decide

/-- ... and 4π comes home: (a ∘ a) ∘ (a ∘ a) = 0. -/
theorem quat_full_turn :
    Quat.circ (Quat.circ ⟨-1, 1, 0, 0⟩ ⟨-1, 1, 0, 0⟩) (Quat.circ ⟨-1, 1, 0, 0⟩ ⟨-1, 1, 0, 0⟩) = ⟨0, 0, 0, 0⟩ := by
  decide

end CircleOp.LawNonComm
