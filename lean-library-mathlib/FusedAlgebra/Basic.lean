module

public import Mathlib

/-!
# The circle operation `a ✳ b = a + b + a * b`

The circle operation is the operation `a ✳ b = a + b + a * b`. Ring theorists call it the *circle
operation* (or quasi-multiplication); mathlib packages it as the monoid structure on
`PreQuasiregular R`. The geometric picture is a box with sides `1 + a` and `1 + b`, with the unit
square removed: `1 + (a ✳ b) = (1 + a) * (1 + b)`.

This file is the mathlib form of `FusedAlgebra.Base` from the core-Lean library. Everything is
built on mathlib's `PreQuasiregular`:

* `CircleOp.circ`, written `a ✳ b` (scoped notation): the operation on the ring itself.
* `PreQuasiregular.instCommMonoid`: `(R, ✳, 0)` is a commutative monoid when `R` is commutative.
* `CircleOp.oneAddHom`: the lift `x ↦ 1 + x` as a monoid homomorphism `(R, ✳) →* (R, *)`.
* `CircleOp.oneAddEquiv`: in a ring the lift is an isomorphism of monoids.
* `CircleOp.unitsEquiv`: the group of `✳`-invertible elements is the unit group `Rˣ`.
* `CircleOp.mpow`: the circle power, `1 + mpow a n = (1 + a) ^ n`.
* `CircleOp.circK`, `CircleOp.wpow`: the weighted family `a + b + k * a * b`.
* `CircleOp.foldCirc`: the circle operation of a list, with the lift and the corner expansion.
* `CircleOp.circInv`, `CircleOp.msub`: the way back, in a field, away from the wall `a = -1`.

## Notation

* `a ✳ b` for `CircleOp.circ a b`, in the scope `CircleOp`. Mathlib uses `⊞` for biproducts, so
  the circle operation symbol is `✳`.
-/

@[expose] public section

namespace CircleOp

variable {R : Type*}

/-! ### The operation -/

section Defs

variable [Add R] [Mul R]

/-- The circle operation: `a ✳ b = a + b + a * b`. This is the circle operation of ring theory. -/
def circ (a b : R) : R := a + b + a * b

@[inherit_doc] scoped infixl:65 " ✳ " => circ

theorem circ_def (a b : R) : a ✳ b = a + b + a * b := rfl

end Defs

section NonUnitalNonAssocSemiring

variable [NonUnitalNonAssocSemiring R]

/-- `0` is the identity of the circle operation, because `1` is the identity of multiplication. -/
@[simp]
theorem circ_zero (a : R) : a ✳ 0 = a := by simp [circ]

@[simp]
theorem zero_circ (a : R) : 0 ✳ a = a := by simp [circ]

instance : Std.LawfulIdentity (circ (R := R)) 0 where
  left_id := zero_circ
  right_id := circ_zero

end NonUnitalNonAssocSemiring

/-! ### The circle operation is the monoid structure of `PreQuasiregular` -/

section NonUnitalSemiring

variable [NonUnitalSemiring R]

open PreQuasiregular

/-- Multiplication in mathlib's `PreQuasiregular R` is the circle operation. -/
theorem val_mul_eq_circ (x y : PreQuasiregular R) : (x * y).val = x.val ✳ y.val := by
  rw [val_mul, circ, add_comm y.val]

/-- The circle operation on `R` is multiplication in `PreQuasiregular R`. -/
theorem equiv_circ (a b : R) : equiv (a ✳ b) = equiv a * equiv b :=
  equiv.symm.injective (val_mul_eq_circ (equiv a) (equiv b)).symm

theorem circ_assoc (a b c : R) : a ✳ b ✳ c = a ✳ (b ✳ c) :=
  equiv.injective <| by simp only [equiv_circ, mul_assoc]

instance : Std.Associative (circ (R := R)) := ⟨circ_assoc⟩

/-- The circle power `mpow a n`: `n` copies of `a`, composed. It is the `n`-th power of `a` in
the monoid `PreQuasiregular R`. -/
def mpow (a : R) (n : ℕ) : R := (equiv a ^ n).val

@[simp]
theorem mpow_zero (a : R) : mpow a 0 = 0 := rfl

theorem mpow_succ (a : R) (n : ℕ) : mpow a (n + 1) = mpow a n ✳ a := by
  rw [mpow, pow_succ, val_mul_eq_circ]; rfl

@[simp]
theorem mpow_one (a : R) : mpow a 1 = a := by simp [mpow]

/-- Powers add: `mpow a (m + n) = mpow a m ✳ mpow a n`. -/
theorem mpow_add (a : R) (m n : ℕ) : mpow a (m + n) = mpow a m ✳ mpow a n := by
  rw [mpow, pow_add, val_mul_eq_circ]; rfl

/-- Powers of powers: `mpow a (m * n) = mpow (mpow a m) n`. -/
theorem mpow_mul (a : R) (m n : ℕ) : mpow a (m * n) = mpow (mpow a m) n := by
  rw [mpow, pow_mul]; rfl

/-- The circle operation of a list, `x₁ ✳ x₂ ✳ ⋯ ✳ xₙ`: the product of the list in
`PreQuasiregular R`. -/
def foldCirc (l : List R) : R := (l.map equiv).prod.val

@[simp]
theorem foldCirc_nil : foldCirc ([] : List R) = 0 := rfl

@[simp]
theorem foldCirc_cons (a : R) (l : List R) : foldCirc (a :: l) = a ✳ foldCirc l := by
  rw [foldCirc, List.map_cons, List.prod_cons, val_mul_eq_circ]; rfl

/-- The whole is the first part composed with the second part. -/
theorem foldCirc_append (l₁ l₂ : List R) :
    foldCirc (l₁ ++ l₂) = foldCirc l₁ ✳ foldCirc l₂ := by
  rw [foldCirc, List.map_append, List.prod_append, val_mul_eq_circ]; rfl

theorem foldCirc_replicate (a : R) (n : ℕ) : foldCirc (List.replicate n a) = mpow a n := by
  rw [foldCirc, List.map_replicate, List.prod_replicate]; rfl

end NonUnitalSemiring

section NonUnitalCommSemiring

variable [NonUnitalCommSemiring R]

open PreQuasiregular

theorem circ_comm (a b : R) : a ✳ b = b ✳ a := by
  simp only [circ, add_comm a b, mul_comm a b]

instance : Std.Commutative (circ (R := R)) := ⟨circ_comm⟩

/-- In a commutative (non-unital) semiring, `(R, ✳, 0)` is a commutative monoid. -/
instance _root_.PreQuasiregular.instCommMonoid : CommMonoid (PreQuasiregular R) where
  mul_comm x y := equiv.symm.injective <| by
    simpa only [equiv_symm_apply, val_mul_eq_circ] using circ_comm x.val y.val

theorem circ_left_comm (a b c : R) : a ✳ (b ✳ c) = b ✳ (a ✳ c) := by
  rw [← circ_assoc, circ_comm a b, circ_assoc]

theorem circ_right_comm (a b c : R) : a ✳ b ✳ c = a ✳ c ✳ b := by
  rw [circ_assoc, circ_comm b c, ← circ_assoc]

/-- Order never matters: any reshuffle of a list gives the same circle operation. -/
theorem foldCirc_perm {l₁ l₂ : List R} (h : l₁.Perm l₂) : foldCirc l₁ = foldCirc l₂ :=
  congrArg PreQuasiregular.val (h.map equiv).prod_eq

end NonUnitalCommSemiring

/-! ### The lift `x ↦ 1 + x` carries the circle operation to multiplication -/

section Semiring

variable [Semiring R]

open PreQuasiregular

/-- The geometric heart: the circle operation is a box with sides `1 + a` and `1 + b`, minus the
unit square. -/
theorem slope_of_circ_equal_product_of_slopes (a b : R) : 1 + (a ✳ b) = (1 + a) * (1 + b) := by
  simp only [circ, mul_add, add_mul, one_mul, mul_one]; abel

/-- The lift with the `1` on the right (handy on `ℕ`). -/
theorem circ_add_one (a b : R) : a ✳ b + 1 = (a + 1) * (b + 1) := by
  rw [add_comm, slope_of_circ_equal_product_of_slopes, add_comm 1 a, add_comm 1 b]

/-- The lift `x ↦ 1 + x` as a monoid homomorphism from `(R, ✳)` to `(R, *)`. -/
@[simps]
def oneAddHom : PreQuasiregular R →* R where
  toFun x := 1 + x.val
  map_one' := by simp
  map_mul' x y := by rw [val_mul_eq_circ, slope_of_circ_equal_product_of_slopes]

/-- `1 + mpow a n = (1 + a) ^ n`. -/
theorem slope_of_circ_power_equal_power_of_slope (a : R) (n : ℕ) : 1 + mpow a n = (1 + a) ^ n :=
  map_pow oneAddHom (equiv a) n

/-- The list lift: `1 + (x₁ ✳ ⋯ ✳ xₙ) = (1 + x₁) * ⋯ * (1 + xₙ)`. -/
theorem slope_of_circ_aggregate_equal_product_of_slopes (l : List R) : 1 + foldCirc l = (l.map (1 + ·)).prod := by
  have h := map_list_prod oneAddHom (l.map equiv)
  rwa [List.map_map] at h

/-- The corner expansion: `1 + (x₁ ✳ ⋯ ✳ xₙ)` is the sum over every corner of the cube (every
sublist) of the product of its entries. -/
theorem one_add_foldCirc_eq_sum_sublists (l : List R) :
    1 + foldCirc l = (l.sublists'.map List.prod).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [foldCirc_cons, slope_of_circ_equal_product_of_slopes, ih, List.sublists'_cons, List.map_append,
      List.sum_append, List.map_map, add_mul, one_mul, ← List.sum_map_mul_left]
    simp [Function.comp_def]

end Semiring

/-! ### The weighted family `a + b + k * a * b` -/

section CommSemiring

variable [CommSemiring R]

/-- The weighted circle operation: the corner carries a coupling weight `k`. -/
def circK (k a b : R) : R := a + b + k * a * b

theorem circK_def (k a b : R) : circK k a b = a + b + k * a * b := rfl

/-- The weighted lift: `1 + k * circK k a b = (1 + k * a) * (1 + k * b)`. -/
theorem slope_of_circK_equal_product_of_slopes (k a b : R) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := by
  unfold circK; ring

/-- The weighted circle operation is the plain circle operation seen through `x ↦ k * x`. -/
theorem mul_circK (k a b : R) : k * circK k a b = (k * a) ✳ (k * b) := by
  unfold circK circ; ring

theorem circK_comm (k a b : R) : circK k a b = circK k b a := by
  unfold circK; ring

theorem circK_assoc (k a b c : R) : circK k (circK k a b) c = circK k a (circK k b c) := by
  unfold circK; ring

@[simp]
theorem circK_zero (k a : R) : circK k a 0 = a := by simp [circK]

@[simp]
theorem zero_circK (k a : R) : circK k 0 a = a := by simp [circK]

/-- Weight `0`: no corner, plain addition. -/
@[simp]
theorem circK_weight_zero (a b : R) : circK 0 a b = a + b := by simp [circK]

/-- Weight `1`: the plain circle operation. -/
@[simp]
theorem circK_one (a b : R) : circK 1 a b = a ✳ b := by simp [circK, circ]

/-- The weighted power: `n` copies of `a` under `circK k`. -/
def wpow (k a : R) : ℕ → R
  | 0 => 0
  | n + 1 => circK k (wpow k a n) a

@[simp]
theorem wpow_zero (k a : R) : wpow k a 0 = 0 := rfl

theorem wpow_succ (k a : R) (n : ℕ) : wpow k a (n + 1) = circK k (wpow k a n) a := rfl

/-- `1 + k * wpow k a n = (1 + k * a) ^ n`. -/
theorem slope_of_circK_power_equal_power_of_slope (k a : R) (n : ℕ) : 1 + k * wpow k a n = (1 + k * a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [wpow_succ, slope_of_circK_equal_product_of_slopes, ih, pow_succ]

theorem wpow_one (a : R) (n : ℕ) : wpow 1 a n = mpow a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wpow_succ, mpow_succ, ih, circK_one]

end CommSemiring

/-! ### Laws that need subtraction -/

section Ring

variable [Ring R]

open PreQuasiregular

/-- In a ring the lift `x ↦ 1 + x` is an isomorphism of monoids from `(R, ✳)` to `(R, *)`. -/
@[simps! apply]
def oneAddEquiv : PreQuasiregular R ≃* R where
  __ := oneAddHom
  invFun y := equiv (y - 1)
  left_inv x := congrArg PreQuasiregular.mk (add_sub_cancel_left 1 x.val)
  right_inv y := by simp

@[simp]
theorem oneAddEquiv_symm_apply (y : R) : oneAddEquiv.symm y = equiv (y - 1) := rfl

/-- The `✳`-invertible elements form a group, and the lift identifies it with the units of `R`. -/
def unitsEquiv : (PreQuasiregular R)ˣ ≃* Rˣ := Units.mapEquiv oneAddEquiv

@[simp]
theorem val_unitsEquiv (u : (PreQuasiregular R)ˣ) : (unitsEquiv u : R) = 1 + u.val.val := rfl

/-- The wall: `-1` absorbs everything composed with it. -/
@[simp]
theorem neg_one_circ (b : R) : -1 ✳ b = -1 := by simp [circ]

@[simp]
theorem circ_neg_one (a : R) : a ✳ -1 = -1 := by simp [circ]

/-- The power in closed form: `mpow a n = (1 + a) ^ n - 1`. -/
theorem mpow_eq (a : R) (n : ℕ) : mpow a n = (1 + a) ^ n - 1 :=
  eq_sub_of_add_eq' (slope_of_circ_power_equal_power_of_slope a n)

/-- The circle operation is the box minus the unit square. -/
theorem circ_eq_mul_sub_one (a b : R) : a ✳ b = (1 + a) * (1 + b) - 1 :=
  eq_sub_of_add_eq' (slope_of_circ_equal_product_of_slopes a b)

end Ring

section CommRing

variable [CommRing R]

/-- Weight `-1` is "at least one of two independent events". -/
theorem circK_neg_one (a b : R) : circK (-1) a b = 1 - (1 - a) * (1 - b) := by
  unfold circK; ring

/-- Weight `-1` is the circle operation mirrored: `circK (-1) a b = -((-a) ✳ (-b))`. -/
theorem circK_neg_one_eq_neg_circ (a b : R) : circK (-1) a b = -(-a ✳ -b) := by
  unfold circK circ; ring

/-- Flipping both signs flips the weight. -/
theorem circK_neg_neg (k a b : R) : circK k (-a) (-b) = -circK (-k) a b := by
  unfold circK; ring

/-- The weighted power at `k = -1`: `n` independent chances, `1 - (1 - a) ^ n`. -/
theorem wpow_neg_one (a : R) (n : ℕ) : wpow (-1) a n = 1 - (1 - a) ^ n := by
  have h := slope_of_circK_power_equal_power_of_slope (-1) a n
  have e : 1 + -1 * a = 1 - a := by ring
  rw [e] at h
  rw [← h]; ring

end CommRing

/-! ### The way back needs division -/

section Field

variable {K : Type*} [Field K]

/-- The circle inverse: `-u / (1 + u)`. -/
def circInv (u : K) : K := -u / (1 + u)

/-- Everywhere but the wall there is an exact way back. -/
theorem circ_circInv (u : K) (h : 1 + u ≠ 0) : u ✳ circInv u = 0 := by
  unfold circ circInv; field_simp; ring

theorem circInv_circ (u : K) (h : 1 + u ≠ 0) : circInv u ✳ u = 0 := by
  rw [circ_comm]; exact circ_circInv u h

/-- Under the lift the circle inverse is the ordinary reciprocal. -/
theorem inv_one_add (u : K) (h : 1 + u ≠ 0) : (1 + u)⁻¹ = 1 + circInv u := by
  unfold circInv; field_simp; ring

/-- In a field, an element has a way back exactly when it is off the wall. This is mathlib's
`IsQuasiregular`. -/
theorem isQuasiregular_iff_one_add_ne_zero {u : K} : IsQuasiregular u ↔ 1 + u ≠ 0 := by
  rw [isQuasiregular_iff_isUnit, isUnit_iff_ne_zero]

/-- At the wall there is no way back: nothing composes with `-1` to give `0`. -/
theorem neg_one_circ_ne_zero (v : K) : -1 ✳ v ≠ 0 := by simp

/-- The circle subtraction: `msub a b = (a - b) / (1 + b)`. -/
def msub (a b : K) : K := (a - b) / (1 + b)

/-- Subtraction undoes the circle operation (Fisher's rule for real rates). -/
theorem msub_circ (a b : K) (h : 1 + b ≠ 0) : msub a b ✳ b = a := by
  unfold circ msub; field_simp; ring

/-- The circle subtraction is composing the inverse. -/
theorem msub_eq_circ_circInv (a b : K) (h : 1 + b ≠ 0) : msub a b = a ✳ circInv b := by
  unfold circ msub circInv; field_simp; ring

/-- The weighted wall: `-1 / k` absorbs everything under `circK k`. -/
theorem circK_wall (k a : K) (hk : k ≠ 0) : circK k a (-1 / k) = -1 / k := by
  unfold circK; field_simp; ring

end Field

end CircleOp
