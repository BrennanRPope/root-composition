/-
  0.4.4.3 The number recipe: how a number system is built, and where the operation stops it
  ===========================================================================================

  Companion: topics/0__trunk/0_4_4__operation-at-levels/0_4_4_3__number-recipe/README.md, checks.py and
  figures.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Numbers are whole numbers and fractions
  (`Int`, `Rat`); no real number is used (axioms 6 and 7 read over fractions since Dec 8, C123).

  Brennan, Dec 8, 2026 (math channel): "I'm interested in understanding how to form a number system
  generically", then "Build the recipe", "I'm wondering if we can see the full landscape of possible
  numbering systems", and the hunch "It feels like we should be able to build all of them."

  A number system here is a starting set (the fractions), a multiplication table on some new units, and
  optionally a completion by a distance. What is proved:

    A. Any table. On any additive group with any table T that distributes, the operation
       a ∘ b = a + b + T(a, b) (the dial folded into T) groups exactly when T groups (`circ_assoc_iff`),
       is order-free exactly when T is (`circ_comm_iff`), always has 0 as its do-nothing value with no unit
       needed in the table (`circ_zero`), and gives the table back (`table_from_circ`). With a dial k ≠ 0,
       T = k·product groups exactly when the product does (`dial_groups_iff`). The lift
       1 + (a ∘ b) = (1 + a)(1 + b) holds in the table with a unit put in (`lift`). So the operation and the
       table are the same information: the operation can't produce a table, it accepts exactly the tables
       that group, and order and grouping come from the table, not from the operation.

    B. One unit, over fractions. Add a unit u with u² = p·u + q (C115's move). Two nonzero values
       multiply to zero exactly when Δ = p² + 4q is the square of a fraction (`wall_iff`). So over fractions
       there is a fourth case besides complex, dual and split: Δ > 0 but not a square, a field. The move
       u² = 2 is the example: Δ = 8 > 0, yet no two nonzero values multiply to zero (`root2_no_wall`); its
       light cone is reached only as a limit, by values whose slope squared misses 2 by 1/y² (`pell_gap`)
       for ever larger y (`pell_step`).

    C. Many units. Put in a new unit e with e² = s that anticommutes with the odd part of what is there
       (the grade flip), (x + y·e)(x' + y'·e) = (x x' + s·y·flip(y')) + (x y' + y·flip(x'))·e. This step
       keeps every law it needs, grouping included (`double_laws`), so repeating it from the fractions with
       any list of squares gives a grouped system at every size (`cl`, `cl_groups`): the Clifford algebras,
       every signature, zeros allowed. The new unit squares to s (`double_unit_sq`), anticommutes with the old
       odd units (`double_anticomm`) and commutes with the even ones (`double_comm_even`); `cl [-1, -1]` is
       Hamilton's quaternions (`quaternions`). The operation groups on every one, at every dial
       (`cl_circ_groups`).

    D. Completion. With the ordinary distance the wall −1/k is itself a fraction: it absorbs every value
       (`ordinary_wall`). With the p-adic distance and dial k = p, every whole number a has an undo up to
       any power of p: b = −a·(1 − pa + (pa)² − …) leaves a ∘ b = (−pa)^m·a (`padic_inverse`), divisible by
       p^m (`padic_inverse_dvd`). So in the p-adic completion the wall leaves the whole numbers.

  What is not proved here, and is cited: Frobenius (1878) and Hurwitz (1898) on division and composition
  algebras over the reals; Ostrowski (1916): the only completions of the fractions are the reals and the
  p-adics; Bott periodicity of Clifford algebras (Atiyah, Bott and Shapiro 1964); Wedderburn's structure
  theorem. Octonions, and every table that fails to group, fail the operation's grouping (C116 for the
  octonions, `NumberJobs.no_grouped_home`; `circ_assoc_iff` in general).
-/
import FusedAlgebra.Topics.Lean_0_4_4_1__NumberJobs
import FusedAlgebra.Topics.Lean_0_9__FractionCore
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace NumberRecipe

open Lean.Grind
open NumberJobs (Pl pmul psize psize_mul)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## A. Any table: the operation accepts exactly the tables that group -/

section Table
variable {V : Type} [IntModule V]
/-- The operation on any table: a ∘ b = a + b + T(a, b); the dial is folded into T (T = k·product). -/
def circ (T : V → V → V) (a b : V) : V := a + b + T a b
/-- The table distributes over adding, on each side. -/
structure Biadd (T : V → V → V) : Prop where
  add_left : ∀ a b c, T (a + b) c = T a c + T b c
  add_right : ∀ a b c, T a (b + c) = T a b + T a c

/-- **The operation groups exactly when the table groups.** -/
theorem circ_assoc_iff (T : V → V → V) (h : Biadd T) :
    (∀ a b c, circ T (circ T a b) c = circ T a (circ T b c)) ↔ ∀ a b c, T (T a b) c = T a (T b c) := by
  constructor
  · intro H a b c
    have := H a b c
    simp only [circ, h.add_left, h.add_right] at this
    grind
  · intro H a b c
    simp only [circ, h.add_left, h.add_right, H]
    grind

/-- The operation is order-free exactly when the table is. -/
theorem circ_comm_iff (T : V → V → V) :
    (∀ a b, circ T a b = circ T b a) ↔ ∀ a b, T a b = T b a := by
  constructor
  · intro H a b; have := H a b; simp only [circ] at this; grind
  · intro H a b; simp only [circ, H b a]; grind

/-- A distributing table sends 0 to 0. -/
theorem T_zero_left (T : V → V → V) (h : Biadd T) (a : V) : T 0 a = 0 := by
  have := h.add_left 0 0 a
  have e : (0:V) + 0 = 0 := by grind
  rw [e] at this; grind

/-- 0 is the operation's do-nothing value on every table: no unit is needed in the table. -/
theorem circ_zero (T : V → V → V) (h : Biadd T) (a : V) : circ T 0 a = a ∧ circ T a 0 = a := by
  have h1 := T_zero_left T h a
  have h2 := h.add_right a 0 0
  have e : (0:V) + 0 = 0 := by grind
  rw [e] at h2
  simp only [circ, h1]; constructor <;> grind

/-- The table is read back from the operation: the two carry the same information. -/
theorem table_from_circ (T : V → V → V) (a b : V) : T a b = circ T a b - a - b := by
  simp only [circ]; grind

omit [IntModule V] in
/-- With a dial s = k·(·), k undoable (s' undoes s): k·product groups exactly when the product does. -/
theorem dial_groups_iff (mul : V → V → V) (s s' : V → V) (hs : ∀ x, s' (s x) = x)
    (hl : ∀ a b, mul (s a) b = s (mul a b)) (hr : ∀ a b, mul a (s b) = s (mul a b)) :
    (∀ a b c, s (mul (s (mul a b)) c) = s (mul a (s (mul b c))))
      ↔ ∀ a b c, mul (mul a b) c = mul a (mul b c) := by
  constructor
  · intro H a b c
    have := congrArg (fun z => s' (s' z)) (H a b c)
    simp only [hl, hr, hs] at this; exact this
  · intro H a b c; rw [hl, hr, H]

/-- The table with a unit put in: values r + v with r a whole number. -/
structure Unitized (V : Type) where
  r : Int
  v : V

/-- Multiplying with the unit put in. -/
def umul (T : V → V → V) (a b : Unitized V) : Unitized V := ⟨a.r * b.r, a.r • b.v + b.r • a.v + T a.v b.v⟩

/-- The lift on any table: 1 + (a ∘ b) = (1 + a)(1 + b). -/
theorem lift (T : V → V → V) (a b : V) : (⟨1, circ T a b⟩ : Unitized V) = umul T ⟨1, a⟩ ⟨1, b⟩ := by
  simp only [umul, circ, IntModule.one_zsmul]
  congr 1; grind
end Table


/-! ## B. One unit over fractions: a fourth case -/

/-- A nonzero value of size zero makes Δ the square of a fraction. -/
theorem size_zero_root (p q : Rat) (c : Pl Rat) (hc : c ≠ ⟨0, 0⟩) (h : psize p q c = 0) :
    ∃ t : Rat, t * t = p * p + 4 * q := by
  by_cases hy : c.y = 0
  · exfalso; apply hc
    have hx : c.x * c.x = 0 := by simp only [psize, hy] at h; constructive_linarith
    have : c.x = 0 := by
      rcases Rat.mul_eq_zero.mp hx with h1 | h1 <;> exact h1
    ext <;> simp [this, hy]
  · refine ⟨(2 * c.x + p * c.y) / c.y, ?_⟩
    simp only [psize] at h
    grind

/-- **The wall is more than one point exactly when Δ = p² + 4q is the square of a fraction.** -/
theorem wall_iff (p q : Rat) :
    (∃ a b : Pl Rat, a ≠ ⟨0, 0⟩ ∧ b ≠ ⟨0, 0⟩ ∧ pmul p q a b = ⟨0, 0⟩)
      ↔ ∃ t : Rat, t * t = p * p + 4 * q := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    have hs := psize_mul p q a b
    rw [h] at hs
    have h0 : psize p q a * psize p q b = 0 := by simp only [psize] at hs ⊢; constructive_linarith
    rcases Rat.mul_eq_zero.mp h0 with h1 | h1
    · exact size_zero_root p q a ha h1
    · exact size_zero_root p q b hb h1
  · rintro ⟨t, ht⟩
    refine ⟨⟨t + p, -2⟩, ⟨t - p, 2⟩, ?_, ?_, ?_⟩
    · intro h; have := congrArg Pl.y h; simp at this <;> constructive_linarith
    · intro h; have := congrArg Pl.y h; simp at this
    · simp only [pmul]; ext <;> simp <;> grind

/-- u² = 2: Δ = 8 > 0, which the sign rule calls split, yet over fractions no two nonzero values multiply to zero. -/
theorem root2_no_wall (a b : Pl Rat) (h : pmul 0 2 a b = ⟨0, 0⟩) : a = ⟨0, 0⟩ ∨ b = ⟨0, 0⟩ := by
  apply Classical.byContradiction
  intro hn
  have ha : a ≠ ⟨0, 0⟩ := fun e => hn (Or.inl e)
  have hb : b ≠ ⟨0, 0⟩ := fun e => hn (Or.inr e)
  obtain ⟨t, ht⟩ := (wall_iff 0 2).mp ⟨a, b, ha, hb, h⟩
  apply FractionCore.no_rat_root2 (t / 2)
  constructive_linarith

/-- The Pell step (x, y) ↦ (3x + 4y, 2x + 3y) keeps x² − 2y² = 1: multiplying by the unit 3 + 2u. -/
def pell (x y : Int) : Int × Int := (3 * x + 4 * y, 2 * x + 3 * y)
theorem pell_step (x y : Int) (h : x * x - 2 * (y * y) = 1) :
    (pell x y).1 * (pell x y).1 - 2 * ((pell x y).2 * (pell x y).2) = 1 := by
  simp only [pell]; grind
/-- On size 1 the slope's square misses 2 by exactly 1/y²: the light cone x = ±√2·y only as a limit. -/
theorem pell_gap (x y : Rat) (hy : y ≠ 0) (h : x * x - 2 * (y * y) = 1) :
    (x / y) * (x / y) - 2 = 1 / (y * y) := by grind

/-! ## C. Many units: the grade-flip step groups at every size -/

/-- A value x + y·e of the system with one more unit e. -/
@[ext] structure Pair (A : Type) where
  x : A
  y : A

section
variable {A : Type} [IntModule A]
instance : Zero (Pair A) := ⟨⟨0, 0⟩⟩
instance : Add (Pair A) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
instance : Neg (Pair A) := ⟨fun a => ⟨-a.x, -a.y⟩⟩
instance : Sub (Pair A) := ⟨fun a b => ⟨a.x - b.x, a.y - b.y⟩⟩
instance : SMul Nat (Pair A) := ⟨fun n a => ⟨n • a.x, n • a.y⟩⟩
instance : SMul Int (Pair A) := ⟨fun n a => ⟨n • a.x, n • a.y⟩⟩
@[simp] theorem Pair.zero_x : (0 : Pair A).x = 0 := rfl
@[simp] theorem Pair.zero_y : (0 : Pair A).y = 0 := rfl
@[simp] theorem Pair.add_x (a b : Pair A) : (a + b).x = a.x + b.x := rfl
@[simp] theorem Pair.add_y (a b : Pair A) : (a + b).y = a.y + b.y := rfl
@[simp] theorem Pair.neg_x (a : Pair A) : (-a).x = -a.x := rfl
@[simp] theorem Pair.neg_y (a : Pair A) : (-a).y = -a.y := rfl
@[simp] theorem Pair.sub_x (a b : Pair A) : (a - b).x = a.x - b.x := rfl
@[simp] theorem Pair.sub_y (a b : Pair A) : (a - b).y = a.y - b.y := rfl
@[simp] theorem Pair.zs_x (n : Int) (a : Pair A) : (n • a).x = n • a.x := rfl
@[simp] theorem Pair.zs_y (n : Int) (a : Pair A) : (n • a).y = n • a.y := rfl
@[simp] theorem Pair.ns_x (n : Nat) (a : Pair A) : (n • a).x = n • a.x := rfl
@[simp] theorem Pair.ns_y (n : Nat) (a : Pair A) : (n • a).y = n • a.y := rfl

instance : AddCommMonoid (Pair A) where
  add_zero a := by ext <;> simp <;> grind
  add_comm a b := by ext <;> simp <;> grind
  add_assoc a b c := by ext <;> simp <;> grind
instance : AddCommGroup (Pair A) where
  neg_add_cancel a := by ext <;> simp <;> grind
  sub_eq_add_neg a b := by ext <;> simp <;> grind
instance : IntModule (Pair A) where
  zero_zsmul a := by ext <;> simp <;> exact IntModule.zero_zsmul _
  one_zsmul a := by ext <;> simp <;> exact IntModule.one_zsmul _
  add_zsmul n m a := by ext <;> simp <;> exact IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul n a := by ext <;> simp <;> exact IntModule.zsmul_natCast_eq_nsmul _ _
end

/-- The laws a system with a grade flip keeps. -/
structure Laws (A : Type) [IntModule A] (mul : A → A → A) (one : A) (sm : Rat → A → A) (fl : A → A) : Prop where
  mul_add : ∀ a b c, mul a (b + c) = mul a b + mul a c
  add_mul : ∀ a b c, mul (a + b) c = mul a c + mul b c
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  sm_add : ∀ r a b, sm r (a + b) = sm r a + sm r b
  sm_mul_l : ∀ r a b, mul (sm r a) b = sm r (mul a b)
  sm_mul_r : ∀ r a b, mul a (sm r b) = sm r (mul a b)
  sm_sm : ∀ r t a, sm r (sm t a) = sm t (sm r a)
  fl_add : ∀ a b, fl (a + b) = fl a + fl b
  fl_mul : ∀ a b, fl (mul a b) = mul (fl a) (fl b)
  fl_fl : ∀ a, fl (fl a) = a
  fl_sm : ∀ r a, fl (sm r a) = sm r (fl a)
  fl_one : fl one = one

section
variable {A : Type} [IntModule A] {mul : A → A → A} {one : A} {sm : Rat → A → A} {fl : A → A}

theorem add_zero_zero : (0 : A) + 0 = 0 := by grind

theorem additive_zero (f : A → A) (h : ∀ a b, f (a + b) = f a + f b) : f 0 = 0 := by
  have := h 0 0; rw [add_zero_zero] at this; grind
theorem additive_neg (f : A → A) (h : ∀ a b, f (a + b) = f a + f b) (a : A) : f (-a) = -f a := by
  have h0 := additive_zero f h
  have := h (-a) a
  have e : -a + a = 0 := by grind
  rw [e, h0] at this; grind

variable (L : Laws A mul one sm fl)
include L
theorem Laws.mul_neg (a b : A) : mul a (-b) = -mul a b := additive_neg (mul a) (L.mul_add a) b
theorem Laws.neg_mul (a b : A) : mul (-a) b = -mul a b := additive_neg (fun x => mul x b) (fun x y => L.add_mul x y b) a
theorem Laws.mul_zero (a : A) : mul a 0 = 0 := additive_zero (mul a) (L.mul_add a)
theorem Laws.zero_mul (a : A) : mul 0 a = 0 := additive_zero (fun x => mul x a) (fun x y => L.add_mul x y a)
theorem Laws.sm_neg (r : Rat) (a : A) : sm r (-a) = -sm r a := additive_neg (sm r) (L.sm_add r) a
theorem Laws.sm_zero (r : Rat) : sm r 0 = 0 := additive_zero (sm r) (L.sm_add r)
theorem Laws.fl_neg (a : A) : fl (-a) = -fl a := additive_neg fl L.fl_add a
theorem Laws.fl_zero : fl 0 = 0 := additive_zero fl L.fl_add
end

/-- Adding a unit e with e² = s that anticommutes with the odd part: (x + y·e)(x' + y'·e). -/
def dmul {A : Type} [IntModule A] (mul : A → A → A) (sm : Rat → A → A) (fl : A → A) (s : Rat)
    (P Q : Pair A) : Pair A :=
  ⟨mul P.x Q.x + sm s (mul P.y (fl Q.y)), mul P.x Q.y + mul P.y (fl Q.x)⟩
def dsm {A : Type} (sm : Rat → A → A) (r : Rat) (P : Pair A) : Pair A := ⟨sm r P.x, sm r P.y⟩
def dfl {A : Type} [IntModule A] (fl : A → A) (P : Pair A) : Pair A := ⟨fl P.x, -fl P.y⟩

/-- **The step keeps every law, grouping included.** -/
theorem double_laws {A : Type} [IntModule A] {mul : A → A → A} {one : A} {sm : Rat → A → A} {fl : A → A}
    (L : Laws A mul one sm fl) (s : Rat) :
    Laws (Pair A) (dmul mul sm fl s) ⟨one, 0⟩ (dsm sm) (dfl fl) := by
  have rw1 := L.mul_neg; have rw2 := L.neg_mul; have rw3 := L.sm_neg; have rw4 := L.fl_neg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; ext <;> simp only [dmul, Pair.add_x, Pair.add_y, L.mul_add, L.fl_add, L.sm_add] <;> grind
  · intro a b c; ext <;> simp only [dmul, Pair.add_x, Pair.add_y, L.add_mul, L.fl_add, L.sm_add] <;> grind
  · intro a b c
    ext <;> simp only [dmul, L.mul_add, L.add_mul, L.fl_add, L.sm_add, L.fl_mul, L.fl_fl, L.fl_sm,
      L.sm_mul_l, L.sm_mul_r, L.mul_assoc] <;> grind
  · intro a; ext <;> simp only [dmul, L.one_mul, L.zero_mul, L.sm_zero, L.mul_zero] <;> grind
  · intro a; ext <;> simp only [dmul, L.mul_one, L.zero_mul, L.fl_zero, L.fl_one, L.mul_zero, L.sm_zero] <;> grind
  · intro r a b; ext <;> simp only [dsm, Pair.add_x, Pair.add_y, L.sm_add]
  · intro r a b; ext <;> simp only [dmul, dsm, L.sm_add, L.sm_mul_l, L.sm_mul_r, L.fl_sm, L.sm_sm r s]
  · intro r a b; ext <;> simp only [dmul, dsm, L.sm_add, L.sm_mul_l, L.sm_mul_r, L.fl_sm, L.sm_sm r s]
  · intro r t a; ext <;> simp only [dsm, L.sm_sm r t]
  · intro a b; ext <;> simp only [dfl, Pair.add_x, Pair.add_y, L.fl_add] <;> grind
  · intro a b
    ext <;> simp only [dfl, dmul, L.fl_add, L.fl_mul, L.fl_fl, L.fl_sm, L.mul_neg, L.neg_mul, L.sm_neg, L.fl_neg] <;> grind
  · intro a; ext <;> simp only [dfl, L.fl_fl, L.fl_neg] <;> grind
  · intro r a; ext <;> simp only [dfl, dsm, L.fl_sm, L.sm_neg]
  · ext <;> simp only [dfl, L.fl_one, L.fl_zero] <;> grind

/-- A system with a grade flip, bundled. -/
structure Sys where
  A : Type
  inst : IntModule A
  mul : A → A → A
  one : A
  sm : Rat → A → A
  fl : A → A
  laws : @Laws A inst mul one sm fl
attribute [instance] Sys.inst

/-- Put in one more unit with square s. -/
def Sys.double (s : Rat) (S : Sys) : Sys :=
  ⟨Pair S.A, inferInstance, dmul S.mul S.sm S.fl s, ⟨S.one, 0⟩, dsm S.sm, dfl S.fl, double_laws S.laws s⟩

/-- The start: the fractions, with the flip doing nothing. -/
def fractions : Sys where
  A := Rat
  inst := inferInstance
  mul := (· * ·)
  one := 1
  sm := (· * ·)
  fl := id
  laws := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> (try simp only [id]) <;> constructive_ring

/-- The system with units of squares ss (the Clifford algebra of that signature, over fractions). -/
def cl : List Rat → Sys
  | [] => fractions
  | s :: ss => (cl ss).double s

/-- **Every list of squares gives a grouped system.** -/
theorem cl_groups (ss : List Rat) (a b c : (cl ss).A) :
    (cl ss).mul ((cl ss).mul a b) c = (cl ss).mul a ((cl ss).mul b c) := (cl ss).laws.mul_assoc a b c

/-- The new unit squares to s. -/
theorem double_unit_sq (S : Sys) (s : Rat) :
    (S.double s).mul ⟨0, S.one⟩ ⟨0, S.one⟩ = ⟨S.sm s S.one, 0⟩ := by
  have L := S.laws
  show dmul S.mul S.sm S.fl s _ _ = _
  ext <;> simp only [dmul, L.zero_mul, L.fl_one, L.mul_one, L.fl_zero, L.mul_zero] <;> grind

/-- The new unit anticommutes with the old odd values. -/
theorem double_anticomm (S : Sys) (s : Rat) (v : S.A) (hv : S.fl v = -v) :
    (S.double s).mul ⟨0, S.one⟩ ⟨v, 0⟩ = -((S.double s).mul ⟨v, 0⟩ ⟨0, S.one⟩) := by
  have L := S.laws
  show dmul S.mul S.sm S.fl s _ _ = -(dmul S.mul S.sm S.fl s _ _)
  ext <;> simp only [dmul, Pair.neg_x, Pair.neg_y, L.zero_mul, L.mul_zero, L.fl_zero, L.fl_one, L.one_mul,
    L.mul_one, L.sm_zero, hv] <;> grind

/-- The new unit commutes with the old even values. -/
theorem double_comm_even (S : Sys) (s : Rat) (v : S.A) (hv : S.fl v = v) :
    (S.double s).mul ⟨0, S.one⟩ ⟨v, 0⟩ = (S.double s).mul ⟨v, 0⟩ ⟨0, S.one⟩ := by
  have L := S.laws
  show dmul S.mul S.sm S.fl s _ _ = dmul S.mul S.sm S.fl s _ _
  ext <;> simp only [dmul, L.zero_mul, L.mul_zero, L.fl_zero, L.fl_one, L.one_mul, L.mul_one, L.sm_zero, hv] <;> grind

/-- The new unit is odd. -/
theorem new_unit_odd (S : Sys) (s : Rat) : (S.double s).fl ⟨0, S.one⟩ = -(⟨0, S.one⟩ : Pair S.A) := by
  have L := S.laws
  show dfl S.fl _ = _
  ext <;> simp only [dfl, L.fl_zero, L.fl_one, Pair.neg_x, Pair.neg_y] <;> grind

/-- The old values keep their flip. -/
theorem old_unit_stays (S : Sys) (s : Rat) (v : S.A) : (S.double s).fl ⟨v, 0⟩ = ⟨S.fl v, 0⟩ := by
  have L := S.laws
  show dfl S.fl _ = _
  ext <;> simp only [dfl, L.fl_zero] <;> grind

/-- The old system sits inside the new one. -/
theorem old_mul (S : Sys) (s : Rat) (a b : S.A) :
    (S.double s).mul ⟨a, 0⟩ ⟨b, 0⟩ = ⟨S.mul a b, 0⟩ := by
  have L := S.laws
  show dmul S.mul S.sm S.fl s _ _ = _
  ext <;> simp only [dmul, L.zero_mul, L.mul_zero, L.fl_zero, L.sm_zero] <;> grind

/-- The product of `cl [-1, -1]`, written out. -/
def qmul : Pair (Pair Rat) → Pair (Pair Rat) → Pair (Pair Rat) :=
  dmul (dmul (· * ·) (· * ·) id (-1)) (dsm (· * ·)) (dfl id) (-1)
theorem qmul_is_cl : (cl [-1, -1]).mul = qmul := rfl

/-- Two units that square to −1 and anticommute: Hamilton's quaternions, as `cl [-1, -1]`. -/
theorem quaternions :
    qmul ⟨⟨0, 1⟩, 0⟩ ⟨⟨0, 1⟩, 0⟩ = ⟨⟨-1, 0⟩, 0⟩ ∧ qmul ⟨0, ⟨1, 0⟩⟩ ⟨0, ⟨1, 0⟩⟩ = ⟨⟨-1, 0⟩, 0⟩ ∧
    qmul ⟨0, ⟨1, 0⟩⟩ ⟨⟨0, 1⟩, 0⟩ = -(qmul ⟨⟨0, 1⟩, 0⟩ ⟨0, ⟨1, 0⟩⟩) := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [qmul]; ext <;> simp [dmul, dfl, dsm] <;> constructive_ring)

/-- **The operation groups on every Clifford system, at every dial k.** -/
theorem cl_circ_groups (ss : List Rat) (k : Rat) (a b c : (cl ss).A) :
    circ (fun x y => (cl ss).sm k ((cl ss).mul x y)) (circ (fun x y => (cl ss).sm k ((cl ss).mul x y)) a b) c
      = circ (fun x y => (cl ss).sm k ((cl ss).mul x y)) a (circ (fun x y => (cl ss).sm k ((cl ss).mul x y)) b c) := by
  have L := (cl ss).laws
  have hb : Biadd (fun x y => (cl ss).sm k ((cl ss).mul x y)) :=
    ⟨fun a b c => by simp only [L.add_mul, L.sm_add], fun a b c => by simp only [L.mul_add, L.sm_add]⟩
  refine (circ_assoc_iff _ hb).mpr ?_ a b c
  intro a b c
  simp only [L.sm_mul_l, L.sm_mul_r, L.mul_assoc]

/-! ## D. Completion: ordinary distance keeps the wall, p-adic distance at k = p removes it -/

/-- The truncated undo 1 − x + x² − … (n terms). -/
def geo (x : Int) : Nat → Int
  | 0 => 0
  | n + 1 => 1 - x * geo x n

/-- (1 + x)(1 − x + … ± x^(n−1)) = 1 − (−x)^n. -/
theorem geo_mul (x : Int) (n : Nat) : (1 + x) * geo x n = 1 - (-x) ^ n := by
  induction n with
  | zero => simp [geo]
  | succ n ih => simp only [geo, Int.pow_succ]; grind

/-- At dial p the truncated undo leaves a ∘ b = (−pa)^m·a. -/
theorem padic_inverse (p a : Int) (m : Nat) :
    a + (-a * geo (p * a) m) + p * a * (-a * geo (p * a) m) = (-(p * a)) ^ m * a := by
  have h := geo_mul (p * a) m
  grind

/-- **Every whole number has an undo at dial p up to any power of p.** -/
theorem padic_inverse_dvd (p a : Int) (m : Nat) :
    ∃ b c : Int, a + b + p * a * b = p ^ m * c := by
  refine ⟨-a * geo (p * a) m, (-a) ^ m * a, ?_⟩
  rw [padic_inverse, show -(p * a) = p * (-a) by constructive_ring, Int.mul_pow]; constructive_ring

/-- With ordinary distance the wall −1/k is a fraction, and it absorbs every value. -/
theorem ordinary_wall (k b : Rat) (hk : k ≠ 0) : (-1 / k) + b + k * (-1 / k) * b = -1 / k := by
  have : k * (-1 / k) = -1 := by grind
  grind

end NumberRecipe
