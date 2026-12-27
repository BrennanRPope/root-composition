/-
  FusedAlgebra.Foundations.Lean_9_2_5__OrderedFieldFacts: ring and ordered-field facts proved without choice (tree 9.2.5)
  =====================================================================================================================

  Companion: docs/CHOICE-FREE.md and topics/9__reviews/9_2_5__proof-moves/9_2_5_7__fractions/README.md.
  Core Lean 4 only.

  One home for the everyday facts of a commutative ring and of an ordered field (a + 0 = a, a ≤ a, a product of two
  nonnegative numbers is nonnegative, 0 < a⁻¹ exactly when 0 < a, and so on), stated over core Lean's own classes
  (`Lean.Grind.CommRing`, `Lean.Grind.Field`, `Std.IsLinearOrder`, `Std.LawfulOrderLT`, `Lean.Grind.OrderedRing`)
  and proved without `Classical.choice`. Core Lean proves many of these too, but several of its proofs reach choice
  (`Lean.Grind.OrderedRing.mul_nonneg`, `Lean.Grind.Field.IsOrdered.inv_pos_iff`, `Lean.Grind.Ring.neg_mul`); where
  core's proof is choice-free it is used as it is.

  Why: the number pages (9.2.5.4.*) lean on about fifty facts about core Lean's `Rat` (`Rat.le_refl`, `Rat.le_trans`,
  `Rat.mul_nonneg`, ...), and core's `Rat` lemmas reach choice. Each fact here carries the same name and the same
  arguments as the `Rat` one, so moving a page onto the choice-free fractions of page 9.2.5.7 changes `Rat.x` into
  `OrderedFieldFacts.x` and nothing else. The prover `constructive_linarith` (page 9.2.5, `ConstructiveRing`) uses the
  order facts for its proofs.

  Where a weak comparison has to be split into "smaller" or "equal" (`mul_nonneg`, `not_lt`), the order is asked to be
  decidable (`DecidableLE`); the fractions and the whole numbers are. Nothing here is new as mathematics.

  Sections:
    0. Choice-free order instances for core's whole numbers.
    1. Ring facts (from `Lean.Grind.Semiring` and `Lean.Grind.Ring`, so they hold when products need not commute;
       `mul_comm` and `mul_left_comm` from `Lean.Grind.CommSemiring`).
    2. Order facts in an ordered ring.
    3. Products, powers and whole-number casts in an ordered ring.
    4. Inverses and division in an ordered field.
-/

/-! ## 0. Choice-free order instances for core's whole numbers

Core Lean's order instances for `Nat` and `Int` (`Std.IsPreorder`, `Std.LawfulOrderLT`, `Lean.Grind.OrderedAdd`,
`Lean.Grind.OrderedRing`) and its `BEq Int` are proved with `omega` or built from a linear-order package, and both
reach choice. These give the same classes from core's choice-free order lemmas, at a higher priority, so a page that
imports this one compares, sorts and tests whole numbers without choice. Same classes, same meaning. -/

instance (priority := high) natIsPreorderChoiceFree : Std.IsPreorder Nat where
  le_refl := Nat.le_refl
  le_trans _ _ _ := Nat.le_trans

instance (priority := high) natIsLinearOrderChoiceFree : Std.IsLinearOrder Nat where
  le_refl := Nat.le_refl
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ := Nat.le_antisymm
  le_total := Nat.le_total

instance (priority := high) natLawfulOrderLTChoiceFree : Std.LawfulOrderLT Nat where
  lt_iff _ _ := Nat.lt_iff_le_and_not_ge

instance (priority := high) natOrderedAddChoiceFree : Lean.Grind.OrderedAdd Nat where
  add_le_left_iff c := ⟨fun h => Nat.add_le_add_right h c, Nat.le_of_add_le_add_right⟩

instance (priority := high) natOrderedRingChoiceFree : Lean.Grind.OrderedRing Nat where
  zero_lt_one := Nat.zero_lt_one
  mul_lt_mul_of_pos_left h₁ h₂ := Nat.mul_lt_mul_of_pos_left h₁ h₂
  mul_lt_mul_of_pos_right h₁ h₂ := Nat.mul_lt_mul_of_pos_right h₁ h₂

instance (priority := high) intIsPreorderChoiceFree : Std.IsPreorder Int where
  le_refl := Int.le_refl
  le_trans _ _ _ := Int.le_trans

instance (priority := high) intIsLinearOrderChoiceFree : Std.IsLinearOrder Int where
  le_refl := Int.le_refl
  le_trans _ _ _ := Int.le_trans
  le_antisymm _ _ := Int.le_antisymm
  le_total := Int.le_total

instance (priority := high) intLawfulOrderLTChoiceFree : Std.LawfulOrderLT Int where
  lt_iff _ _ := Int.lt_iff_le_and_not_ge

instance (priority := high) intOrderedAddChoiceFree : Lean.Grind.OrderedAdd Int where
  add_le_left_iff c := ⟨fun h => Int.add_le_add_right h c, Int.le_of_add_le_add_right⟩

instance (priority := high) intOrderedRingChoiceFree : Lean.Grind.OrderedRing Int where
  zero_lt_one := Int.zero_lt_one
  mul_lt_mul_of_pos_left h₁ h₂ := Int.mul_lt_mul_of_pos_left h₁ h₂
  mul_lt_mul_of_pos_right h₁ h₂ := Int.mul_lt_mul_of_pos_right h₁ h₂

instance (priority := high) intBEqChoiceFree : BEq Int := instBEqOfDecidableEq

namespace OrderedFieldFacts

open Lean.Grind

set_option linter.unusedSectionVars false

attribute [local instance] Semiring.natCast Ring.intCast

universe u

/-! ## 1. Ring facts -/

section SemiringFacts
variable {α : Type u} [Semiring α]

theorem add_zero (a : α) : a + 0 = a := Semiring.add_zero a
theorem zero_add (a : α) : 0 + a = a := by rw [Semiring.add_comm, Semiring.add_zero]
theorem add_comm (a b : α) : a + b = b + a := Semiring.add_comm a b
theorem mul_one (a : α) : a * 1 = a := Semiring.mul_one a
theorem one_mul (a : α) : 1 * a = a := Semiring.one_mul a
theorem mul_zero (a : α) : a * 0 = 0 := Semiring.mul_zero a
theorem zero_mul (a : α) : 0 * a = 0 := Semiring.zero_mul a
theorem mul_assoc (a b c : α) : a * b * c = a * (b * c) := Semiring.mul_assoc a b c
theorem mul_add (a b c : α) : a * (b + c) = a * b + a * c := Semiring.left_distrib a b c
theorem add_mul (a b c : α) : (a + b) * c = a * c + b * c := Semiring.right_distrib a b c
theorem pow_zero (a : α) : a ^ 0 = 1 := Semiring.pow_zero a
theorem pow_succ (a : α) (n : Nat) : a ^ (n + 1) = a ^ n * a := Semiring.pow_succ a n
theorem pow_one (a : α) : a ^ 1 = a := by rw [pow_succ, pow_zero, one_mul]

/-- **A power of one is one**: 1ⁿ = 1, in any semiring. -/
theorem one_pow : ∀ n : Nat, (1 : α) ^ n = 1
  | 0 => pow_zero 1
  | n + 1 => by rw [pow_succ, one_pow n, one_mul]

theorem add_left_comm (a b c : α) : a + (b + c) = b + (a + c) := by
  rw [← Semiring.add_assoc, Semiring.add_comm a b, Semiring.add_assoc]

/-- Powers add in the exponent: aᵐ⁺ⁿ = aᵐ·aⁿ. -/
theorem pow_add (a : α) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Semiring.pow_zero, Semiring.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Semiring.pow_succ, Semiring.pow_succ, ih, Semiring.mul_assoc]

theorem natCast_add (a b : Nat) : (Nat.cast (a + b) : α) = Nat.cast a + Nat.cast b := Semiring.natCast_add a b

theorem natCast_mul (a b : Nat) : (Nat.cast (a * b) : α) = Nat.cast a * Nat.cast b := by
  induction b with
  | zero => rw [Nat.mul_zero, Semiring.natCast_zero, mul_zero]
  | succ b ih => rw [Nat.mul_succ, natCast_add, ih, Semiring.natCast_add, Semiring.natCast_one, mul_add, mul_one]

theorem natCast_pow (a b : Nat) : (Nat.cast (a ^ b) : α) = (Nat.cast a : α) ^ b := by
  induction b with
  | zero => rw [Nat.pow_zero, Semiring.natCast_one, pow_zero]
  | succ b ih => rw [Nat.pow_succ, natCast_mul, ih, pow_succ]

/-- In a semiring of characteristic zero a positive numeral is not zero (plain: counting up never comes back to
    nothing). Formal: `IsCharP α 0` gives `ofNat x = 0 ↔ x % 0 = 0`, and `x % 0 = x`. Standard terms: characteristic
    zero, `Nat.cast_ne_zero`. -/
theorem charZero_ofNat_ne_zero [IsCharP α 0] (n : Nat) : (OfNat.ofNat (n + 1) : α) ≠ 0 := by
  intro h
  have := (IsCharP.ofNat_eq_zero_iff (α := α) 0 (n + 1)).mp h
  rw [Nat.mod_zero] at this
  exact Nat.succ_ne_zero n this

end SemiringFacts

section CommSemiringFacts
variable {α : Type u} [CommSemiring α]

theorem mul_comm (a b : α) : a * b = b * a := CommSemiring.mul_comm a b

theorem mul_left_comm (a b c : α) : a * (b * c) = b * (a * c) := by
  rw [← Semiring.mul_assoc, CommSemiring.mul_comm a b, Semiring.mul_assoc]

/-- **A power of a product is the product of the powers**: (a·b)ⁿ = aⁿ·bⁿ, in any commutative semiring. -/
theorem mul_pow (a b : α) : ∀ n : Nat, (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero, Semiring.mul_one]
  | n + 1 => by
    rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, mul_pow a b n, Semiring.mul_assoc,
      mul_left_comm (b ^ n) a b, ← Semiring.mul_assoc]

end CommSemiringFacts

section AddGroupFacts
variable {M : Type u} [AddCommGroup M]

/-- Adding the same value on the left can be undone (in any additive group, such as an `IntModule`). -/
theorem add_left_cancel_group {a x y : M} (h : a + x = a + y) : x = y := by
  rw [← AddCommMonoid.zero_add x, ← AddCommGroup.neg_add_cancel a, AddCommMonoid.add_assoc, h,
    ← AddCommMonoid.add_assoc, AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add]

/-- A sum that is zero makes the first value minus the second (in any additive group). -/
theorem eq_neg_of_add_eq_zero_group {x y : M} (h : x + y = 0) : x = -y := by
  rw [← AddCommMonoid.add_zero x, ← AddCommGroup.add_neg_cancel y, ← AddCommMonoid.add_assoc, h,
    AddCommMonoid.zero_add]

theorem neg_zero_group : -(0 : M) = 0 := (eq_neg_of_add_eq_zero_group (AddCommMonoid.add_zero (0 : M))).symm

theorem neg_neg_group (a : M) : - -a = a := (eq_neg_of_add_eq_zero_group (AddCommGroup.add_neg_cancel a)).symm

theorem neg_add_group (a b : M) : -(a + b) = -a + -b := by
  apply Eq.symm; apply eq_neg_of_add_eq_zero_group
  calc -a + -b + (a + b) = -a + (-b + (a + b)) := AddCommMonoid.add_assoc _ _ _
    _ = -a + (-b + (b + a)) := by rw [AddCommMonoid.add_comm a b]
    _ = -a + (-b + b + a) := by rw [← AddCommMonoid.add_assoc (-b) b a]
    _ = -a + a := by rw [AddCommGroup.neg_add_cancel, AddCommMonoid.zero_add]
    _ = 0 := AddCommGroup.neg_add_cancel a

end AddGroupFacts

section RingFacts
variable {α : Type u} [Ring α]

theorem add_neg_cancel (a : α) : a + -a = 0 := by rw [Semiring.add_comm, Ring.neg_add_cancel]

/-- If a + b = 0 then a = −b. -/
theorem eq_neg_of_add_eq_zero {a b : α} (h : a + b = 0) : a = -b := by
  rw [← Semiring.add_zero a, ← add_neg_cancel b, ← Semiring.add_assoc, h, zero_add]

theorem neg_mul (a b : α) : -a * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero
  rw [← Semiring.right_distrib, Ring.neg_add_cancel, Semiring.zero_mul]

theorem mul_neg (a b : α) : a * -b = -(a * b) := by
  apply eq_neg_of_add_eq_zero
  rw [← Semiring.left_distrib, Ring.neg_add_cancel, Semiring.mul_zero]

theorem neg_neg (a : α) : -(-a) = a := by
  apply Eq.symm; apply eq_neg_of_add_eq_zero; exact add_neg_cancel a

theorem neg_add (a b : α) : -(a + b) = -a + -b := by
  apply Eq.symm; apply eq_neg_of_add_eq_zero
  rw [Semiring.add_assoc, add_left_comm (-b), Ring.neg_add_cancel, Semiring.add_zero, Ring.neg_add_cancel]

/-- a − b = 0 gives a = b. -/
theorem eq_of_sub_eq_zero {a b : α} (h : a + -b = 0) : a = b := by
  rw [eq_neg_of_add_eq_zero h, neg_neg]

theorem intCast_natCast (n : Nat) : (Int.cast (n : Int) : α) = Nat.cast n := Ring.intCast_natCast n

/-- **A whole number plus one, cast**: ((m + 1 : Int) : α) = (m : α) + 1, case by case on the sign of m (core's
    `Lean.Grind.Ring.intCast_add` reaches the axiom of choice; this does not). -/
theorem intCast_add_one (m : Int) : (Int.cast (m + 1) : α) = Int.cast m + 1 := by
  cases m with
  | ofNat k =>
    show (Int.cast ((k + 1 : Nat) : Int) : α) = Int.cast ((k : Nat) : Int) + 1
    rw [intCast_natCast, intCast_natCast, Semiring.natCast_add, Semiring.natCast_one]
  | negSucc k =>
    cases k with
    | zero =>
      show (Int.cast (0 : Int) : α) = Int.cast (-(((0 : Nat) : Int) + 1)) + 1
      rw [Ring.intCast_negSucc, Ring.intCast_zero, Semiring.natCast_zero, zero_add, Ring.neg_add_cancel]
    | succ j =>
      show (Int.cast (-((j : Int) + 1)) : α) = Int.cast (-(((j + 1 : Nat) : Int) + 1)) + 1
      rw [Ring.intCast_negSucc, Ring.intCast_negSucc, Semiring.natCast_add, Semiring.natCast_one, neg_add (_ + 1) 1,
        Semiring.add_assoc, Ring.neg_add_cancel, Semiring.add_zero]

/-- A whole number plus a natural number, cast. -/
theorem intCast_add_natCast (m : Int) : ∀ k : Nat, (Int.cast (m + (k : Int)) : α) = Int.cast m + Nat.cast k
  | 0 => by
    show (Int.cast (m + 0) : α) = _
    rw [Int.add_zero, Semiring.natCast_zero, Semiring.add_zero]
  | k + 1 => by
    have e : m + ((k + 1 : Nat) : Int) = (m + (k : Int)) + 1 := by rw [Int.natCast_add, Int.add_assoc]; rfl
    rw [e, intCast_add_one, intCast_add_natCast m k, Semiring.natCast_add, Semiring.natCast_one, Semiring.add_assoc]

/-- **Casting whole numbers keeps sums**: ((m + n : Int) : α) = (m : α) + (n : α), in any ring, without choice. -/
theorem intCast_add (m n : Int) : (Int.cast (m + n) : α) = Int.cast m + Int.cast n := by
  cases n with
  | ofNat k =>
    show (Int.cast (m + ((k : Nat) : Int)) : α) = _ + Int.cast ((k : Nat) : Int)
    rw [intCast_add_natCast, intCast_natCast]
  | negSucc k =>
    have e : m = (m + Int.negSucc k) + ((k + 1 : Nat) : Int) := by
      rw [Int.add_assoc, Int.negSucc_eq, Int.natCast_add]
      exact (Int.add_zero m).symm.trans (congrArg (m + ·) (Int.add_left_neg _).symm)
    have h1 := intCast_add_natCast (α := α) (m + Int.negSucc k) (k + 1)
    rw [← e, Semiring.natCast_add, Semiring.natCast_one] at h1
    show (Int.cast (m + Int.negSucc k) : α) = Int.cast m + Int.cast (-((k : Int) + 1))
    rw [Ring.intCast_negSucc, h1, Semiring.add_assoc, add_neg_cancel, Semiring.add_zero]

/-- **A whole number times a natural number, cast**: ((m · k : Int) : α) = (m : α) · k, without choice. -/
theorem intCast_mul_natCast (m : Int) : ∀ k : Nat, (Int.cast (m * (k : Int)) : α) = Int.cast m * Nat.cast k
  | 0 => by
    show (Int.cast (m * 0) : α) = _
    rw [Int.mul_zero, Ring.intCast_zero, Semiring.natCast_zero, Semiring.mul_zero]
  | k + 1 => by
    have e : m * ((k + 1 : Nat) : Int) = m * (k : Int) + m := by
      rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
    rw [e, intCast_add, intCast_mul_natCast m k, Semiring.natCast_add, Semiring.natCast_one, Semiring.left_distrib,
      Semiring.mul_one]

/-- **Casting whole numbers keeps products**: ((m · n : Int) : α) = (m : α) · (n : α), in any ring, without choice
    (core's `Lean.Grind.Ring.intCast_mul` reaches the axiom of choice). -/
theorem intCast_mul (m n : Int) : (Int.cast (m * n) : α) = Int.cast m * Int.cast n := by
  cases n with
  | ofNat k =>
    show (Int.cast (m * ((k : Nat) : Int)) : α) = _ * Int.cast ((k : Nat) : Int)
    rw [intCast_mul_natCast, intCast_natCast]
  | negSucc k =>
    show (Int.cast (m * -(((k + 1 : Nat) : Int))) : α) = _ * Int.cast (-(((k + 1 : Nat) : Int)))
    rw [Int.mul_neg, Ring.intCast_neg, Ring.intCast_neg, intCast_mul_natCast, intCast_natCast, mul_neg]

end RingFacts

/-! ## 2. Order facts in a linear order (no arithmetic needed), then in an ordered ring -/

section LinearOrderFacts
variable {α : Type u} [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]

theorem le_refl {a : α} : a ≤ a := Std.IsPreorder.le_refl a

theorem le_trans {a b c : α} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Std.IsPreorder.le_trans _ _ _ h1 h2

theorem le_total {a b : α} : a ≤ b ∨ b ≤ a := Std.IsLinearPreorder.le_total a b

theorem lt_irrefl (a : α) : ¬ a < a := fun h => ((Std.LawfulOrderLT.lt_iff a a).mp h).2 le_refl

theorem le_of_lt {a b : α} (h : a < b) : a ≤ b := ((Std.LawfulOrderLT.lt_iff a b).mp h).1

theorem lt_of_le_of_lt {a b c : α} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have ⟨h2a, h2b⟩ := (Std.LawfulOrderLT.lt_iff b c).mp h2
  exact (Std.LawfulOrderLT.lt_iff a c).mpr ⟨le_trans h1 h2a, fun h => h2b (le_trans h h1)⟩

/-- Below, then at most, is below: a < b and b ≤ c give a < c. -/
theorem lt_of_lt_of_le {a b c : α} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have ⟨h1a, h1b⟩ := (Std.LawfulOrderLT.lt_iff a b).mp h1
  exact (Std.LawfulOrderLT.lt_iff a c).mpr ⟨le_trans h1a h2, fun h => h1b (le_trans h2 h)⟩

theorem le_of_eq {a b : α} (h : a = b) : a ≤ b := h ▸ le_refl

theorem lt_of_not_le {a b : α} (h : ¬ a ≤ b) : b < a :=
  (Std.LawfulOrderLT.lt_iff b a).mpr ⟨le_total.resolve_left h, h⟩

theorem le_of_not_lt {a b : α} [Decidable (b ≤ a)] (h : ¬ a < b) : b ≤ a :=
  Decidable.byContradiction fun hn =>
    h ((Std.LawfulOrderLT.lt_iff a b).mpr ⟨le_total.resolve_right hn, hn⟩)

/-- "Not smaller" is "at least", when `≤` can be decided. -/
theorem not_lt {a b : α} [Decidable (b ≤ a)] : ¬ a < b ↔ b ≤ a :=
  ⟨le_of_not_lt, fun h h' => ((Std.LawfulOrderLT.lt_iff a b).mp h').2 h⟩

/-- A goal `a ≤ b`, by refuting `b < a` (needs only that `≤` can be decided). -/
theorem le_of_lt_imp_false {a b : α} [Decidable (a ≤ b)] (h : b < a → False) : a ≤ b :=
  Decidable.byContradiction fun hn => h (lt_of_not_le hn)

/-- A goal `a < b`, by refuting `b ≤ a` (no decision needed: the order is total). -/
theorem lt_of_le_imp_false {a b : α} (h : b ≤ a → False) : a < b :=
  (Std.LawfulOrderLT.lt_iff a b).mpr ⟨le_total.resolve_right h, h⟩

/-- A weak comparison is a strict one or an equation, when `≤` can be decided. -/
theorem lt_or_eq_of_le {a b : α} [Decidable (b ≤ a)] (h : a ≤ b) : a < b ∨ a = b :=
  if hb : b ≤ a then .inr (Std.IsPartialOrder.le_antisymm a b h hb)
  else .inl ((Std.LawfulOrderLT.lt_iff a b).mpr ⟨h, hb⟩)

/-- Two different values: one is below the other, when `≤` can be decided. -/
theorem lt_or_gt_of_ne {a b : α} [Decidable (a ≤ b)] (h : a ≠ b) : a < b ∨ b < a :=
  if hab : a ≤ b then .inl ((Std.LawfulOrderLT.lt_iff a b).mpr
    ⟨hab, fun hba => h (Std.IsPartialOrder.le_antisymm a b hab hba)⟩)
  else .inr (lt_of_not_le hab)

end LinearOrderFacts

section OrderFacts
variable {α : Type u} [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

theorem add_le_add_right {a b : α} (h : a ≤ b) (c : α) : a + c ≤ b + c := (OrderedAdd.add_le_left_iff c).mp h

theorem add_lt_add_right {a b : α} (h : a < b) (c : α) : a + c < b + c := by
  have ⟨h1, h2⟩ := (Std.LawfulOrderLT.lt_iff a b).mp h
  exact (Std.LawfulOrderLT.lt_iff _ _).mpr ⟨add_le_add_right h1 c, fun h' => h2 ((OrderedAdd.add_le_left_iff c).mpr h')⟩

theorem sub_nonneg_of_le {a b : α} (h : a ≤ b) : 0 ≤ b - a := by
  have := add_le_add_right h (-a)
  rwa [add_neg_cancel, ← Ring.sub_eq_add_neg] at this

theorem sub_pos_of_lt {a b : α} (h : a < b) : 0 < b - a := by
  have := add_lt_add_right h (-a)
  rwa [add_neg_cancel, ← Ring.sub_eq_add_neg] at this

theorem add_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add_right ha b
  rw [zero_add] at this
  exact le_trans hb this

theorem add_pos_of_pos_of_nonneg {a b : α} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have := add_lt_add_right ha b
  rw [zero_add] at this
  exact lt_of_le_of_lt hb this

theorem add_pos_of_nonneg_of_pos {a b : α} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [Semiring.add_comm]; exact add_pos_of_pos_of_nonneg hb ha

theorem zero_lt_one : (0 : α) < 1 := OrderedRing.zero_lt_one

theorem ofNat_nonneg (n : Nat) : 0 ≤ (OfNat.ofNat n : α) := by
  induction n with
  | zero => exact le_refl
  | succ n ih => rw [Semiring.ofNat_succ]; exact add_nonneg ih (le_of_lt zero_lt_one)

theorem ofNat_pos (n : Nat) : 0 < (OfNat.ofNat (n + 1) : α) := by
  rw [Semiring.ofNat_succ]; exact add_pos_of_nonneg_of_pos (ofNat_nonneg n) zero_lt_one

/-- `n · a ≥ 0` for `a ≥ 0`, by adding `a` to itself (no multiplication rule needed). -/
theorem ofNat_mul_nonneg (n : Nat) {a : α} (ha : 0 ≤ a) : 0 ≤ (OfNat.ofNat n : α) * a := by
  induction n with
  | zero => rw [Semiring.zero_mul]; exact le_refl
  | succ n ih => rw [Semiring.ofNat_succ, Semiring.right_distrib, Semiring.one_mul]; exact add_nonneg ih ha

theorem ofNat_mul_pos (n : Nat) {a : α} (ha : 0 < a) : 0 < (OfNat.ofNat (n + 1) : α) * a := by
  rw [Semiring.ofNat_succ, Semiring.right_distrib, Semiring.one_mul]
  exact add_pos_of_nonneg_of_pos (ofNat_mul_nonneg n (le_of_lt ha)) ha

theorem ofNat_ne_zero (n : Nat) : (OfNat.ofNat (n + 1) : α) ≠ 0 := by
  intro h; have := ofNat_pos (α := α) n; rw [h] at this; exact lt_irrefl _ this

end OrderFacts

/-! ## 3. Products, powers and whole-number casts in an ordered ring -/

section ProductFacts
variable {α : Type u} [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

theorem mul_lt_mul_of_pos_left {a b c : α} (h : a < b) (hc : 0 < c) : c * a < c * b :=
  OrderedRing.mul_lt_mul_of_pos_left h hc

theorem mul_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have := mul_lt_mul_of_pos_left hb ha; rwa [mul_zero] at this

theorem natCast_nonneg {a : Nat} : 0 ≤ (Nat.cast a : α) := by
  induction a with
  | zero => rw [Semiring.natCast_zero]; exact le_refl
  | succ n ih => rw [Semiring.natCast_add, Semiring.natCast_one]; exact add_nonneg ih (le_of_lt zero_lt_one)

theorem natCast_le_natCast_of_le {a b : Nat} (h : a ≤ b) : (Nat.cast a : α) ≤ Nat.cast b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := add_le_add_right (natCast_nonneg (α := α) (a := k)) (Nat.cast a : α)
  rwa [zero_add, Semiring.add_comm, ← natCast_add] at this

theorem natCast_lt_natCast_of_lt {a b : Nat} (h : a < b) : (Nat.cast a : α) < Nat.cast b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  have := add_lt_add_right (add_pos_of_nonneg_of_pos (natCast_nonneg (α := α) (a := k)) zero_lt_one) (a : α)
  rwa [zero_add, Semiring.add_comm, ← Semiring.natCast_one, ← natCast_add, ← natCast_add] at this

theorem natCast_le_natCast {a b : Nat} : (Nat.cast a : α) ≤ Nat.cast b ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_not_lt fun hn => lt_irrefl _ (lt_of_le_of_lt h (natCast_lt_natCast_of_lt hn)),
   natCast_le_natCast_of_le⟩

theorem natCast_lt_natCast {a b : Nat} : (Nat.cast a : α) < Nat.cast b ↔ a < b :=
  ⟨fun h => Nat.lt_of_not_le fun hn => lt_irrefl _ (lt_of_lt_of_le h (natCast_le_natCast_of_le hn)),
   natCast_lt_natCast_of_lt⟩

/-- **Casting whole numbers is one to one**: (a : α) = (b : α) exactly when a = b. -/
theorem natCast_inj {a b : Nat} : (Nat.cast a : α) = Nat.cast b ↔ a = b :=
  ⟨fun h => Nat.le_antisymm (natCast_le_natCast.mp (by rw [h]; exact le_refl))
     (natCast_le_natCast.mp (by rw [h]; exact le_refl)), fun h => by rw [h]⟩

theorem natCast_pos {a : Nat} : 0 < (Nat.cast a : α) ↔ 0 < a := by
  rw [← Semiring.natCast_zero]; exact natCast_lt_natCast

/-- A whole number plus one is above 0. -/
theorem natCast_add_one_pos (n : Nat) : (0 : α) < (n : α) + 1 := by
  rw [← Semiring.natCast_succ]; exact natCast_pos.mpr (Nat.succ_pos n)

/-- **Casting whole numbers keeps order**: m ≤ n gives (m : α) ≤ (n : α). -/
theorem intCast_le_intCast_of_le {m n : Int} (h : m ≤ n) : (Int.cast m : α) ≤ Int.cast n := by
  obtain ⟨k, hk⟩ := Int.le.dest h
  rw [← hk, intCast_add_natCast]
  have := add_le_add_right (natCast_nonneg (α := α) (a := k)) (Int.cast m)
  rw [zero_add, Semiring.add_comm] at this; exact this

/-- **Casting whole numbers keeps strict order**: m < n gives (m : α) < (n : α). -/
theorem intCast_lt_intCast_of_lt {m n : Int} (h : m < n) : (Int.cast m : α) < Int.cast n := by
  have h1 := intCast_le_intCast_of_le (α := α) (Int.lt_iff_add_one_le.mp h)
  rw [intCast_add_one] at h1
  have h2 := add_lt_add_right (zero_lt_one (α := α)) (Int.cast m)
  rw [zero_add, Semiring.add_comm] at h2
  exact lt_of_lt_of_le h2 h1

variable [DecidableLE α]

theorem mul_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases lt_or_eq_of_le ha with ha | ha
  · rcases lt_or_eq_of_le hb with hb | hb
    · exact le_of_lt (mul_pos ha hb)
    · rw [← hb, mul_zero]; exact le_refl
  · rw [← ha, zero_mul]; exact le_refl

/-- A number times itself is never negative: 0 ≤ a·a. In any commutative ring with an order that can be decided. -/
theorem mul_self_nonneg (a : α) : 0 ≤ a * a := by
  rcases (le_total : 0 ≤ a ∨ a ≤ 0) with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -a := by
      have := sub_nonneg_of_le h
      rwa [Ring.sub_eq_add_neg, zero_add] at this
    have := mul_nonneg hn hn
    rwa [neg_mul, mul_neg, neg_neg] at this

/-- A number times itself is above zero exactly when the number isn't zero: 0 < a·a ↔ a ≠ 0. -/
theorem mul_self_pos {a : α} : 0 < a * a ↔ a ≠ 0 := by
  constructor
  · intro h h0
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  · intro h
    rcases lt_or_gt_of_ne h with h | h
    · have hn : 0 < -a := by
        have := sub_pos_of_lt h
        rwa [Ring.sub_eq_add_neg, zero_add] at this
      have := mul_pos hn hn
      rwa [neg_mul, mul_neg, neg_neg] at this
    · exact mul_pos h h

theorem mul_le_mul_of_nonneg_left {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rcases lt_or_eq_of_le hc with hc | hc
  · rcases lt_or_eq_of_le h with h | h
    · exact le_of_lt (mul_lt_mul_of_pos_left h hc)
    · rw [h]; exact le_refl
  · rw [← hc, zero_mul, zero_mul]; exact le_refl

theorem mul_le_mul_of_nonneg_right {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a, mul_comm b]; exact mul_le_mul_of_nonneg_left h hc

/-- A positive factor cancels from both sides of ≤: a·c ≤ b·c with c > 0 gives a ≤ b. -/
theorem le_of_mul_le_mul_right {a b c : α} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b :=
  le_of_lt_imp_false fun hba => by
    have := mul_lt_mul_of_pos_left hba hc
    rw [mul_comm c, mul_comm c] at this
    exact lt_irrefl _ (lt_of_le_of_lt h this)

theorem mul_lt_mul_of_pos_right {a b c : α} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a, mul_comm b]; exact mul_lt_mul_of_pos_left h hc

theorem pow_pos {a : α} {n : Nat} (ha : 0 < a) : 0 < a ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact zero_lt_one
  | succ n ih => rw [pow_succ]; exact mul_pos ih ha

/-- A power of a number that isn't negative isn't negative: 0 ≤ a gives 0 ≤ aⁿ. -/
theorem pow_nonneg {a : α} {n : Nat} (ha : 0 ≤ a) : 0 ≤ a ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact le_of_lt zero_lt_one
  | succ n ih => rw [pow_succ]; exact mul_nonneg ih ha

end ProductFacts

/-! ## 4. Inverses and division in an ordered field -/

section FieldFacts
variable {α : Type u} [Field α]

theorem mul_inv_cancel (a : α) (h : a ≠ 0) : a * a⁻¹ = 1 := Field.mul_inv_cancel h

theorem inv_mul_cancel (a : α) (h : a ≠ 0) : a⁻¹ * a = 1 := by rw [mul_comm]; exact Field.mul_inv_cancel h

theorem div_def (a b : α) : a / b = a * b⁻¹ := Field.div_eq_mul_inv a b

/-- Dividing by zero gives zero (the field's convention 0⁻¹ = 0). -/
theorem div_zero (a : α) : a / 0 = 0 := by rw [div_def, Field.inv_zero, mul_zero]

/-- Dividing by a nonzero number and multiplying back gives the number again: a / b · b = a. -/
theorem div_mul_cancel {a b : α} (h : b ≠ 0) : a / b * b = a := by
  rw [div_def, mul_assoc, inv_mul_cancel b h, mul_one]

/-- **Cancelling a nonzero factor**: a·x = a·y with a ≠ 0 gives x = y. -/
theorem mul_left_cancel_of_ne_zero {a x y : α} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  rw [← one_mul x, ← one_mul y, ← inv_mul_cancel a ha, mul_assoc, mul_assoc, h]

/-- A factor of a nonzero product is nonzero: if a·b = c and c ≠ 0 then a ≠ 0. -/
theorem ne_zero_of_mul_eq {a b c : α} (h : a * b = c) (hc : c ≠ 0) : a ≠ 0 := fun h0 =>
  hc (by rw [← h, h0, Semiring.zero_mul])

/-- A cleared equation: if F = (a − b)·D and a = b, then F = 0. -/
theorem eq_zero_of_eq_sub_mul {a b D F : α} (hF : F = (a - b) * D) (h : a = b) : F = 0 := by
  rw [hF, h, Lean.Grind.Ring.sub_eq_add_neg, Semiring.add_comm, Lean.Grind.Ring.neg_add_cancel, Semiring.zero_mul]

/-- A nonzero number has a nonzero inverse. -/
theorem inv_ne_zero {a : α} (h : a ≠ 0) : a⁻¹ ≠ 0 := fun e =>
  Field.zero_ne_one (by rw [← mul_inv_cancel a h, e, mul_zero])

/-- A product of nonzero numbers is nonzero. -/
theorem mul_ne_zero {a b : α} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun e => ha (by
  rw [← mul_one a, ← mul_inv_cancel b hb, ← mul_assoc, e, zero_mul])

/-- Two numbers with the same nonzero product against `a` are equal: `x·a = 1 = y·a` gives `x = y`. -/
theorem eq_of_mul_eq_one {x y a : α} (hx : x * a = 1) (hy : y * a = 1) : x = y := by
  rw [← mul_one x, ← hy, mul_left_comm, hx, mul_one]

/-- The inverse of one is one. -/
theorem inv_one : (1 : α)⁻¹ = 1 := by
  rw [← mul_one ((1 : α)⁻¹)]; exact inv_mul_cancel 1 (fun e => Field.zero_ne_one e.symm)

/-- Clearing a denominator: if a·c = b with c ≠ 0, then a = b / c. -/
theorem eq_div_of_mul_eq {a b c : α} (hc : c ≠ 0) (h : a * c = b) : a = b / c := by
  rw [div_def, ← h, mul_assoc, mul_inv_cancel c hc, mul_one]

/-- Clearing a denominator: if a = c·b with b ≠ 0, then a / b = c. -/
theorem div_eq_of_eq_mul {a b c : α} (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  rw [h, div_def, mul_assoc, mul_inv_cancel b hb, mul_one]

/-- The inverse of a product of nonzero numbers is the product of the inverses, (a·b)⁻¹ = a⁻¹·b⁻¹. With both factors
    known nonzero no case split is needed, so this holds in every field, without deciding equality. -/
theorem mul_inv_of_ne_zero {a b : α} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ :=
  eq_of_mul_eq_one (a := a * b) (inv_mul_cancel _ (mul_ne_zero ha hb))
    (by rw [mul_comm a b, ← mul_assoc, mul_assoc a⁻¹, inv_mul_cancel b hb, mul_one, inv_mul_cancel a ha])

/-- A nonzero number times its reciprocal is one: a·(1/a) = 1. -/
theorem mul_one_div_cancel {a : α} (h : a ≠ 0) : a * (1 / a) = 1 := by
  rw [div_def, one_mul, mul_inv_cancel a h]

/-- Dividing is multiplying by the reciprocal: a / b = a·(1/b). -/
theorem div_eq_mul_one_div (a b : α) : a / b = a * (1 / b) := by
  rw [div_def, div_def 1, one_mul]

variable [DecidableEq α]

/-- Undoing an inverse gives the number back: (a⁻¹)⁻¹ = a. -/
theorem inv_inv (a : α) : a⁻¹⁻¹ = a :=
  if h : a = 0 then by rw [h, Field.inv_zero, Field.inv_zero]
  else eq_of_mul_eq_one (a := a⁻¹) (inv_mul_cancel _ (inv_ne_zero h)) (mul_inv_cancel a h)

theorem inv_mul_rev (a b : α) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  if ha : a = 0 then by rw [ha, zero_mul, Field.inv_zero, mul_zero]
  else if hb : b = 0 then by rw [hb, mul_zero, Field.inv_zero, zero_mul]
  else eq_of_mul_eq_one (a := a * b) (inv_mul_cancel _ (mul_ne_zero ha hb)) (by
    rw [mul_assoc, ← mul_assoc a⁻¹, inv_mul_cancel a ha, one_mul, inv_mul_cancel b hb])

/-- Zero product property: in a field, a product is zero only when a factor is (the second factor is
    a⁻¹·(a·b) once a ≠ 0). -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero {a b : α} (h : a * b = 0) : a = 0 ∨ b = 0 :=
  if ha : a = 0 then Or.inl ha
  else Or.inr (by rw [← one_mul b, ← inv_mul_cancel a ha, mul_assoc, h, mul_zero])

end FieldFacts

section OrderedFieldFacts
variable {α : Type u} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α]

/-- Equality can be decided once `≤` can: a = b exactly when a ≤ b and b ≤ a. -/
@[instance_reducible] def decEqOfDecLE : DecidableEq α := fun a b =>
  if h : a ≤ b ∧ b ≤ a then isTrue (Std.IsPartialOrder.le_antisymm a b h.1 h.2)
  else isFalse fun e => h ⟨e ▸ le_refl, e ▸ le_refl⟩

attribute [local instance] decEqOfDecLE

omit [DecidableLE α] in
/-- `<` can be decided once `≤` can: a < b exactly when b ≤ a fails. -/
@[instance_reducible] def decLtOfDecLE [DecidableLE α] : DecidableLT α := fun a b =>
  if h : b ≤ a then isFalse fun hab => ((Std.LawfulOrderLT.lt_iff a b).mp hab).2 h
  else isTrue (lt_of_not_le h)

theorem inv_pos_of_pos {a : α} (h : 0 < a) : 0 < a⁻¹ :=
  lt_of_le_imp_false fun hn => by
    have h0 : a ≠ 0 := fun e => lt_irrefl (0 : α) (e ▸ h)
    have := mul_le_mul_of_nonneg_left hn (le_of_lt h)
    rw [mul_inv_cancel a h0, mul_zero] at this
    exact lt_irrefl _ (lt_of_le_of_lt this zero_lt_one)

theorem inv_pos {a : α} : 0 < a⁻¹ ↔ 0 < a :=
  ⟨fun h => inv_inv a ▸ inv_pos_of_pos h, inv_pos_of_pos⟩

theorem inv_nonneg_of_nonneg {a : α} (h : 0 ≤ a) : 0 ≤ a⁻¹ :=
  match lt_or_eq_of_le h with
  | .inl h => le_of_lt (inv_pos_of_pos h)
  | .inr h => by rw [← h, Field.inv_zero]; exact le_refl

theorem ne_of_gt {a b : α} (h : b < a) : a ≠ b := fun e => lt_irrefl a (e ▸ h)

theorem natCast_ne_zero {a : Nat} (h : a ≠ 0) : (Nat.cast a : α) ≠ 0 :=
  ne_of_gt (natCast_pos.mpr (Nat.pos_of_ne_zero h))

/-- Dividing keeps a bound: if a·c ≤ b with c > 0, then a ≤ b / c. -/
theorem le_div_of_mul_le {a b c : α} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos_of_pos hc))
  rwa [mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one, ← div_def] at this

/-- Multiplying back: if a ≤ b / c with c > 0, then a·c ≤ b. -/
theorem mul_le_of_le_div {a b c : α} (hc : 0 < c) (h : a ≤ b / c) : a * c ≤ b := by
  have := mul_le_mul_of_nonneg_right h (le_of_lt hc)
  rwa [div_mul_cancel (ne_of_gt hc)] at this

/-- Dividing keeps a bound from above: if a ≤ b·c with c > 0, then a / c ≤ b. -/
theorem div_le_of_le_mul {a b c : α} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos_of_pos hc))
  rwa [mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one, ← div_def] at this

/-- Dividing keeps a strict bound from above: if a < b·c with c > 0, then a / c < b. -/
theorem div_lt_of_lt_mul {a b c : α} (hc : 0 < c) (h : a < b * c) : a / c < b := by
  have := mul_lt_mul_of_pos_right h (inv_pos_of_pos hc)
  rwa [mul_assoc, mul_inv_cancel c (ne_of_gt hc), mul_one, ← div_def] at this

theorem one_div_nonneg {a : α} (ha : 0 ≤ a) : 0 ≤ 1 / a := by
  rw [div_def, one_mul]; exact inv_nonneg_of_nonneg ha

/-- One over a positive number is positive. -/
theorem one_div_pos {a : α} (ha : 0 < a) : 0 < 1 / a := by
  rw [div_def, one_mul]; exact inv_pos_of_pos ha

theorem one_div_le_one_div {a b : α} (hb : 0 < b) (h : b ≤ a) : 1 / a ≤ 1 / b := by
  have ha : 0 < a := lt_of_lt_of_le hb h
  apply le_div_of_mul_le hb
  have h1 := mul_le_mul_of_nonneg_left h (one_div_nonneg (le_of_lt ha))
  rwa [div_mul_cancel (ne_of_gt ha)] at h1

/-- A bigger positive element has a smaller inverse: 0 < p ≤ q gives q⁻¹ ≤ p⁻¹ (`one_div_le_one_div` read with
    inverses). Moved here from page 9.2.5.4.17 (`ToInfinity.inv_le_inv_of_le`, Dec 20, 2026), so every page that
    flips a bracket's ends, the reciprocal of a number among them (page 9.2.5.4.54), shares one proof. -/
theorem inv_le_inv_of_le {p q : α} (hp : 0 < p) (h : p ≤ q) : q⁻¹ ≤ p⁻¹ := by
  have := one_div_le_one_div hp h
  rw [div_def, div_def, one_mul, one_mul] at this
  exact this

end OrderedFieldFacts

/-- **Whole numbers unbounded**: every element has a whole number at or above it, and the field says which one.
    Plain words: No element of the field is bigger than every counting number, so steps of size 1 reach past anything;
    here the field also hands back such a whole number (`wholeAbove`), so a bracket can start from it.
    Formal: a function wholeAbove : α → ℕ with x ≤ wholeAbove x for every x. This is the form the brackets need
    (page 9.2.5.4: e's bracket narrows because 1/ε is passed by some N; exp's and cos's series start halving from a
    whole number above the argument, page 9.2.5.4.1). Carrying the whole number as data, rather than only saying one
    exists, is the constructive reading (Bishop): a step that needs the number computes it instead of choosing it.
    Given per type: `Rat` through `Rat.ceil` (page 9.2.5.4), the fractions of page 9.2.5.7 through their ceiling `ceilNat`.
    Standard terms: the Archimedean property of an ordered field (Mathlib `Archimedean`, stated there as
    0 < y → ∃ n, x ≤ n • y, and its lemma `exists_nat_ge`); with the witness as a function it is close to Mathlib's
    `FloorSemiring` (its `ceil`); in order theory, the whole numbers are cofinal (unbounded above) in α.
    Named for what it says, not for a person. Was: `Archimedean` (Dec 18, 2026). -/
class WholeNumbersUnbounded (α : Type u) [Semiring α] [LE α] where
  /-- A whole number at or above x. -/
  wholeAbove : α → Nat
  /-- x is at most its whole number. -/
  le_wholeAbove : ∀ x : α, x ≤ (Nat.cast (wholeAbove x) : α)

/-- Every element has a whole number at or above it (whole numbers unbounded, the Archimedean property, as an existence). -/
theorem WholeNumbersUnbounded.exists_nat_ge {α : Type u} [Semiring α] [LE α] [WholeNumbersUnbounded α] (x : α) :
    ∃ n : Nat, x ≤ (Nat.cast n : α) :=
  ⟨WholeNumbersUnbounded.wholeAbove x, WholeNumbersUnbounded.le_wholeAbove x⟩

/-- **A whole-number ceiling**: the whole number `wholeAbove x` is the least at or above x, so x ≤ n gives
    `wholeAbove x ≤ n`. The fractions have one, read off the pair by whole-number division (page 9.2.5.7); the
    constructive reals have none, since a ceiling jumps. Standard terms: ceiling, `Nat.ceil` in Mathlib (a Galois
    connection with the cast from the natural numbers). -/
class WholeCeiling (α : Type u) [Semiring α] [LE α] [WholeNumbersUnbounded α] : Prop where
  /-- x ≤ n gives that the whole number above x is at most n. -/
  wholeAbove_le : ∀ (x : α) (n : Nat), x ≤ (Nat.cast n : α) → WholeNumbersUnbounded.wholeAbove x ≤ n

end OrderedFieldFacts
