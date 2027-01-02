/-
  4.4.29.32.1.2 No shared zero: does axiom 2 give axiom 6?
  ========================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/
  4_4_29_32_1_2__no-shared-zero/README.md and its checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`.

  Axiom 6 says a cell's value turns only by multiplication by values. Axiom 2 says each point keeps its own zero, with
  no shared one. Read that as: a turn's rule can't depend on where a cell's zero sits, so moving the zero by any value c
  (composing with c) and then turning gives the same as turning and then moving the zero.

  A. `rezero_is_mult`, `rezero_iff`: any map T with T (c ∘ v) = c ∘ T v for every c and v is composition with one fixed
     value, T v = v ∘ T e. No grouping, smoothness or "built by the operation" is used for this direction: it holds on
     any set with a right identity, grainy or finite included. With grouping the converse holds too.
  B. `rezero_undone`: such a turn is undone by composing with the undo of its value, so undoing comes for free.
  C. `dial_rezero_slope`: on dial k over the integers, such a turn multiplies the slope by a fixed slope,
     1 + k·T(v) = (1 + k·v)(1 + k·t): axiom 6's form.
  D. Misses kept. `cube_moves_zero`, `square_moves_zero`: the cube and square, built by the operation, depend on where the
     zero sits. If the zero may move only by some values, other maps get through: `conj_real_rezero`, `conj_not_mult`
     (on Gaussian integers, conjugation commutes with moving the zero by real values and multiplies by no value);
     `normscale_phase_rezero`, `normscale_not_mult` (v ↦ |v|²·v commutes with moving the zero by a quarter turn and
     multiplies by no value: a turn that depends on a value's size, the Kerr-type map).
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace NoSharedZero

/-! ## A–B. Turns that don't care where the zero sits -/
section General
variable {R : Type} (op : R → R → R) (e : R)

/-- A turn that commutes with moving the zero is composition with one fixed value, `T e`. -/
theorem rezero_is_mult (op_e : ∀ v, op v e = v) (T : R → R)
    (h : ∀ c v, T (op c v) = op c (T v)) : ∀ v, T v = op v (T e) := by
  intro v
  have hv := h v e
  rw [op_e] at hv
  exact hv

/-- Composition with a fixed value commutes with moving the zero (grouping). -/
theorem mult_rezero (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (t : R) :
    ∀ c v, op (op c v) t = op c (op v t) := fun c v => assoc c v t

theorem rezero_iff (op_e : ∀ v, op v e = v) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (T : R → R) : (∀ c v, T (op c v) = op c (T v)) ↔ ∃ t, ∀ v, T v = op v t := by
  constructor
  · intro h; exact ⟨T e, rezero_is_mult op e op_e T h⟩
  · intro ⟨t, ht⟩ c v
    rw [ht, ht]; exact assoc c v t

/-- Undoing for free: a turn that doesn't care where the zero sits is undone by composing with the undo of its value. -/
theorem rezero_undone (op_e : ∀ v, op v e = v) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (undo : R → R) (op_undo : ∀ a, op a (undo a) = e) (T : R → R)
    (h : ∀ c v, T (op c v) = op c (T v)) : ∀ v, op (T v) (undo (T e)) = v := by
  intro v
  rw [rezero_is_mult op e op_e T h v, assoc, op_undo, op_e]
end General

/-! ## C. On dial k: the turn multiplies the slope -/
def circK (k a b : Int) : Int := CircleOp.circK k a b

theorem circK_zero (k v : Int) : circK k v 0 = v := CircleOp.circK_zero k v

theorem dial_rezero_slope (k : Int) (T : Int → Int) (h : ∀ c v, T (circK k c v) = circK k c (T v))
    (v : Int) : 1 + k * T v = (1 + k * v) * (1 + k * T 0) := by
  -- In moves (9.2.5): the map is composition with its value at 0 (A above); slopes of a composition multiply.
  rw [rezero_is_mult (circK k) 0 (circK_zero k) T h v]                         -- right composition
  exact CircleOp.slope_of_circK_equal_product_of_slopes k v (T 0)   -- stretch

/-! ## D. Misses kept -/
def circ : Int → Int → Int := CircleOp.circ
def cube (v : Int) : Int := circ v (circ v v)
def square (v : Int) : Int := circ v v

/-- The cube, built by the operation, depends on where the zero sits. -/
theorem cube_moves_zero : cube (circ 1 0) ≠ circ 1 (cube 0) := by decide
theorem square_moves_zero : square (circ 1 0) ≠ circ 1 (square 0) := by decide

/-- Gaussian integers: pairs (a, b) for a + b·i, multiplied as complex numbers (slopes). -/
def gm (x y : Int × Int) : Int × Int := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def conj (x : Int × Int) : Int × Int := (x.1, -x.2)

/-- Conjugation commutes with moving the zero by any real value r. -/
theorem conj_real_rezero (r : Int) (v : Int × Int) : conj (gm (r, 0) v) = gm (r, 0) (conj v) := by
  simp only [conj, gm, Prod.mk.injEq]
  constructor <;> constructive_ring

/-- …yet conjugation multiplies by no fixed value. -/
theorem conj_not_mult : ¬ ∃ t : Int × Int, ∀ v, conj v = gm v t := by
  intro ⟨t, ht⟩
  have h1 := ht (1, 0)
  have h2 := ht (0, 1)
  simp only [conj, gm, Prod.mk.injEq] at h1 h2
  constructive_linarith_cases

/-- v ↦ |v|²·v, a turn whose size depends on the value's size. -/
def normscale (v : Int × Int) : Int × Int :=
  ((v.1 * v.1 + v.2 * v.2) * v.1, (v.1 * v.1 + v.2 * v.2) * v.2)

/-- It commutes with moving the zero by a quarter turn i (and so by every phase among 1, i, −1, −i). -/
theorem normscale_phase_rezero (v : Int × Int) : normscale (gm (0, 1) v) = gm (0, 1) (normscale v) := by
  simp only [normscale, gm, Prod.mk.injEq]
  constructor <;> constructive_ring

/-- …yet it multiplies by no fixed value. -/
theorem normscale_not_mult : ¬ ∃ t : Int × Int, ∀ v, normscale v = gm v t := by
  intro ⟨t, ht⟩
  have h1 := ht (1, 0)
  have h2 := ht (1, 1)
  simp only [normscale, gm, Prod.mk.injEq] at h1 h2
  constructive_linarith_cases

/-- …and it does depend on where the zero sits once the zero may move by a size (here by 2). -/
theorem normscale_moves_zero : normscale (gm (2, 0) (1, 0)) ≠ gm (2, 0) (normscale (1, 0)) := by decide

end NoSharedZero
