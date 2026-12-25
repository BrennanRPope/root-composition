/-
  4.4.29.32.1.1 Turns built by the operation: does axiom 7's reading also give axiom 6?
  =====================================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/
  4_4_29_32_1_1__turns-built/README.md and its checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`; it imports only the shared square lemma (one proof per fact, Dec 17, 2026).

  Axiom 6 says a cell's value turns only by multiplication by values. Axiom 7 now rests on one reading (3.3.3.3.1): the
  joint is built from entries and numbers by the operation itself. This file asks whether that reading, applied to a
  cell's own value, also gives axiom 6.

  A. `once_is_mult`: a change built from the value v by the operation on one dial, v used once and any values on either
     side, multiplies v's slope by values on the left and right: 1 + T(v) = L·(1 + v)·R. That is axiom 6's form, also
     where order matters (any ring).
  B. `place_by_place`, `swap_not_built`: on the split rung (pairs multiplied place by place) whatever the operation
     builds from the value, numbers and dials acts place by place, so the quarter turn (x, y) ↦ (−y, x), which showed
     that the bare laws can't make turns into steps (`split_turn_not_step`, 4.4.29.32.1), is not built by the operation.
  C. `cube_keeps_op`, `cube_not_mult`: using the value three times, v ∘ (v ∘ v), is built by the operation and carries
     the operation to itself, yet multiplies the slope by no fixed value. So "built by the operation" alone does not
     give axiom 6; it does once a turn uses the value once.
  D. (namespace TurnsBuilt.Clock) `one_dial_form`, `home_forces_degree_one`, `home_turn_is_mult`: on one dial, whatever the
     operation builds from the value multiplies a fixed value by a power of the slope, C·(1 + v)^d; if some number of
     ticks brings every value home, as a clock's must, then d = 1, so the turn uses the value once and is a
     multiplication 1 + t(v) = c·(1 + v). Integers (values that never wrap round); mod p the map m ↦ m^p comes home
     too, so wrapping values escape.
     Round 3: `undone_turn_is_mult`: it is enough that some built change undoes the turn (finite order is one case).
     Round 4: `square_loses`, `cube_keeps`, `cube_not_undone`: keeping information is not enough on whole numbers; the
     cube keeps it, yet no built turn undoes it.
  E. (namespace TurnsBuilt.Smooth) `steep_at_wall`, `no_smooth_undo`, `one_power_undo`: asking instead that a turn
     and its undo both be smooth at every value, the wall s = 0 included, also forces d = 1, on rationals: C·s^d with
     d ≥ 2 is flat at the wall, so its undo's slope there is unbounded. Away from the wall the cube's undo is smooth.
-/
import FusedAlgebra.Topics.Lean_0_1_7__JetFields
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
open Lean.Grind
namespace TurnsBuilt

/-! ## A. A change built from the value by the operation, value used once, multiplies its slope -/
section Once
inductive Step (R : Type) where
  | here : Step R
  | left : R → Step R → Step R
  | right : Step R → R → Step R

variable {R : Type} [Ring R]
def circ (a b : R) : R := a + b + a * b

theorem slope_circ (a b : R) : 1 + circ a b = (1 + a) * (1 + b) := by
  simp only [circ, Semiring.left_distrib, Semiring.right_distrib, Semiring.one_mul, Semiring.mul_one]
  simp only [Semiring.add_assoc]

def Step.eval (v : R) : Step R → R
  | .here => v
  | .left c t => circ c (t.eval v)
  | .right t c => circ (t.eval v) c
def Step.lslope : Step R → R
  | .here => 1
  | .left c t => (1 + c) * t.lslope
  | .right t _ => t.lslope
def Step.rslope : Step R → R
  | .here => 1
  | .left _ t => t.rslope
  | .right t c => t.rslope * (1 + c)

theorem once_is_mult (v : R) : ∀ t : Step R, 1 + t.eval v = t.lslope * (1 + v) * t.rslope
  | .here => by simp only [Step.eval, Step.lslope, Step.rslope, Semiring.one_mul, Semiring.mul_one]
  | .left c t => by
      simp only [Step.eval, Step.lslope, Step.rslope, slope_circ, once_is_mult v t, Semiring.mul_assoc]
  | .right t c => by
      simp only [Step.eval, Step.lslope, Step.rslope, slope_circ, once_is_mult v t, Semiring.mul_assoc]
end Once

/-! ## B. On the split rung, what the operation builds from the value acts place by place -/
section Split
variable {R : Type} [CommRing R]
inductive Term (R : Type) where
  | var : Term R
  | num : R → Term R
  | op : R → Term R → Term R → Term R

/-- The operation on any dial k, on any commutative rung. -/
def circK (k a b : R) : R := a + b + k * a * b
def Term.eval (v : R) : Term R → R
  | .var => v
  | .num c => c
  | .op k s t => circK k (s.eval v) (t.eval v)

/-- Split pairs, multiplied place by place; a number or dial c sits as (c, c). -/
def sCirc (k : R) (a b : R × R) : R × R := (circK k a.1 b.1, circK k a.2 b.2)
def Term.evalS (v : R × R) : Term R → R × R
  | .var => v
  | .num c => (c, c)
  | .op k s t => sCirc k (s.evalS v) (t.evalS v)

theorem place_by_place (x y : R) : ∀ t : Term R, t.evalS (x, y) = (t.eval x, t.eval y)
  | .var => rfl
  | .num _ => rfl
  | .op k s t => by
      simp only [Term.evalS, Term.eval, place_by_place x y s, place_by_place x y t, sCirc]

/-- The quarter turn (x, y) ↦ (−y, x), which broke the bare readings, is not built by the operation. -/
theorem swap_not_built (h : (0 : R) ≠ -1) :
    ¬ ∃ t : Term R, ∀ x y : R, t.evalS (x, y) = (-y, x) := by
  intro ⟨t, ht⟩
  have a := ht 1 0
  have b := ht 1 1
  rw [place_by_place] at a b
  have a1 := congrArg Prod.fst a
  have b1 := congrArg Prod.fst b
  simp only at a1 b1
  have z : (-0 : R) = 0 := by constructive_ring
  apply h; rw [← z, ← a1]; exact b1
end Split

/-! ## C. Using the value more than once: a power keeps the operation but is no step -/
section Power
def cube (v : Int) : Int := circ v (circ v v)

theorem cube_slope (v : Int) : 1 + cube v = (1 + v) * (1 + v) * (1 + v) := by
  unfold cube; rw [slope_circ, slope_circ]; constructive_ring

/-- The cube carries the operation to itself (a symmetry of it on a commutative rung). -/
theorem cube_keeps_op (a b : Int) : cube (circ a b) = circ (cube a) (cube b) := by
  unfold cube circ; constructive_ring

/-- But it multiplies the slope by no fixed value, on either side. -/
theorem cube_not_mult : ¬ ∃ p q : Int, ∀ v : Int, 1 + cube v = p * (1 + v) * q := by
  intro ⟨p, q, h⟩
  have h0 := h 0
  have h1 := h 1
  have e0 : p * (1 + 0) * q = p * q := by constructive_ring
  have e1 : p * (1 + 1) * q = 2 * (p * q) := by constructive_ring
  rw [e0] at h0; rw [e1, ← h0] at h1
  simp only [cube, circ] at h1
  constructive_linarith
end Power
end TurnsBuilt

/-! ## D. A clock that comes home uses the value once (round 2) -/
namespace TurnsBuilt.Clock
/-- A change built on one dial (dial 1) from the value and any fixed values, the value used any number of times. -/
inductive T1 where
  | var : T1
  | val : Int → T1
  | op : T1 → T1 → T1

def circ (a b : Int) : Int := a + b + a * b
def T1.eval (v : Int) : T1 → Int
  | .var => v
  | .val c => c
  | .op s t => circ (s.eval v) (t.eval v)
def T1.deg : T1 → Nat
  | .var => 1
  | .val _ => 0
  | .op s t => s.deg + t.deg
def T1.coef : T1 → Int
  | .var => 1
  | .val c => 1 + c
  | .op s t => s.coef * t.coef

def pw (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => pw x n * x

/-- The running power is the power. -/
theorem pw_eq_pow (x : Int) (n : Nat) : pw x n = x ^ n := by
  rw [Moves.running_product_eq_prodL (pw x) _ rfl (fun _ => rfl) n, List.map_const', List.length_range, Moves.prodL_replicate]

theorem pw_add (x : Int) (a : Nat) : ∀ b, pw x (a + b) = pw x a * pw x b := fun b => by
  rw [pw_eq_pow, pw_eq_pow, pw_eq_pow]; exact Lean.Grind.Semiring.pow_add x a b

/-- On one dial, whatever the operation builds from the value v multiplies a fixed value by a power of v's slope. -/
theorem one_dial_form (v : Int) : ∀ t : T1, 1 + t.eval v = t.coef * pw (1 + v) t.deg
  | .var => by simp only [T1.eval, T1.coef, T1.deg, pw]; constructive_ring
  | .val c => by simp only [T1.eval, T1.coef, T1.deg, pw]; constructive_ring
  | .op s t => by
      have hs := one_dial_form v s
      have ht := one_dial_form v t
      simp only [T1.eval, T1.coef, T1.deg, circ, pw_add]
      have : 1 + (s.eval v + t.eval v + s.eval v * t.eval v) = (1 + s.eval v) * (1 + t.eval v) := by constructive_ring
      rw [this, hs, ht]; constructive_ring

theorem pw_two_ge (d : Nat) (hd : 2 ≤ d) : 4 ≤ pw 2 d := by
  induction d with
  | zero => constructive_linarith
  | succ n ih =>
    simp only [pw]
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by constructive_linarith
      subst this; simp only [pw]; constructive_linarith
    · have := ih h; constructive_linarith

/-- A map of slopes m ↦ C·m^d that comes back to every slope (as a clock that comes home must, after its ticks)
has d = 1 and C = 1. -/
theorem home_forces_degree_one (C : Int) (d : Nat) (h : ∀ m : Int, C * pw m d = m) : d = 1 ∧ C = 1 := by
  have h1 := h 1
  have p1 : ∀ n, pw 1 n = 1 := by intro n; induction n with
    | zero => rfl
    | succ n ih => simp only [pw, ih]; constructive_ring
  rw [p1] at h1
  have hC : C = 1 := by constructive_linarith
  subst hC
  have h2 := h 2
  have h0 := h 0
  refine ⟨?_, rfl⟩
  rcases d with _ | _ | d
  · simp only [pw] at h2; constructive_linarith
  · rfl
  · have e : pw 2 (d + 2) = 2 := by constructive_linarith
    have := pw_two_ge (d + 2) (by constructive_linarith); constructive_linarith

/-- The ticks of a clock: n repeats of one built change. -/
def T1.subst (s : T1) : T1 → T1
  | .var => s
  | .val c => .val c
  | .op a b => .op (s.subst a) (s.subst b)

theorem subst_eval (s : T1) (v : Int) : ∀ t : T1, (s.subst t).eval v = t.eval (s.eval v)
  | .var => rfl
  | .val _ => rfl
  | .op a b => by simp only [T1.subst, T1.eval, subst_eval s v a, subst_eval s v b]

def T1.ticks (t : T1) : Nat → T1
  | 0 => .var
  | n + 1 => t.subst (t.ticks n)

theorem subst_deg (s : T1) : ∀ t : T1, (s.subst t).deg = t.deg * s.deg
  | .var => by simp only [T1.subst, T1.deg]; constructive_linarith
  | .val _ => by simp only [T1.subst, T1.deg]; constructive_linarith
  | .op a b => by simp only [T1.subst, T1.deg, subst_deg s a, subst_deg s b, Nat.add_mul]

theorem ticks_deg (t : T1) : ∀ n, (t.ticks n).deg = t.deg ^ n
  | 0 => rfl
  | n + 1 => by simp only [T1.ticks, subst_deg, ticks_deg t n, Nat.pow_succ]

theorem pow_eq_one' (a n : Nat) (hn : 1 ≤ n) (h : a ^ n = 1) : a = 1 := by
  rcases Nat.lt_or_ge a 2 with ha | ha
  · rcases (by constructive_linarith_cases : a = 0 ∨ a = 1) with h0 | h1
    · subst h0; rw [Nat.zero_pow (by constructive_linarith)] at h; constructive_linarith
    · exact h1
  · have : 2 ^ n ≤ a ^ n := Nat.pow_le_pow_left ha n
    have : 2 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by constructive_linarith : 1 ≤ 2) hn; simpa using this
    constructive_linarith

/-- **A turn built on one dial that comes home after some ticks uses the value once**, so it multiplies the slope by
a fixed value: 1 + t(v) = c·(1 + v). (The operation on one dial, values that never wrap round.) -/
theorem home_turn_is_mult (t : T1) (n : Nat) (hn : 1 ≤ n)
    (home : ∀ v, (t.ticks n).eval v = v) : t.deg = 1 ∧ ∀ v, 1 + t.eval v = t.coef * (1 + v) := by
  have h := home_forces_degree_one (t.ticks n).coef (t.ticks n).deg (fun m => by
    have := one_dial_form (m - 1) (t.ticks n)
    rw [home] at this
    have e : 1 + (m - 1) = m := by constructive_ring
    rw [e] at this; exact this.symm)
  rw [ticks_deg] at h
  have hd := pow_eq_one' _ _ hn h.1
  refine ⟨hd, fun v => ?_⟩
  rw [one_dial_form v t, hd]; simp only [pw]; constructive_ring
/-- **Round 3: a turn the operation can undo is a multiplication.** If t is built on one dial and some built s undoes
it (t after s brings every value back), then t uses the value once. Finite order is one case (s = n − 1 more ticks);
no time direction (C35) gives an undoing in general. -/
theorem undone_turn_is_mult (t s : T1) (undo : ∀ v, (s.subst t).eval v = v) :
    t.deg = 1 ∧ ∀ v, 1 + t.eval v = t.coef * (1 + v) := by
  have h := home_forces_degree_one (s.subst t).coef (s.subst t).deg (fun m => by
    have := one_dial_form (m - 1) (s.subst t)
    rw [undo] at this
    have e : 1 + (m - 1) = m := by constructive_ring
    rw [e] at this; exact this.symm)
  rw [subst_deg] at h
  have hd : t.deg = 1 := Nat.eq_one_of_mul_eq_one_right h.1
  refine ⟨hd, fun v => ?_⟩
  rw [one_dial_form v t, hd]; simp only [pw]; constructive_ring

/-- Squaring loses information: v and −2 − v give the same square. -/
theorem square_loses (v : Int) : circ v v = circ (-2 - v) (-2 - v) := by
  simp only [circ]; constructive_ring

-- `sq_nonneg'`: same statement as `CircleOp.JetFields.sq_nonneg_int`, kept there (one proof per fact, Dec 17, 2026).

theorem sq_add_pos (x y : Int) (h : x * x + x * y + y * y = 0) : x = 0 ∧ y = 0 := by
  have h1 : 0 ≤ (2 * x + y) * (2 * x + y) := CircleOp.JetFields.sq_nonneg_int _
  have h2 : 0 ≤ y * y := CircleOp.JetFields.sq_nonneg_int _
  have e : (2 * x + y) * (2 * x + y) + 3 * (y * y) = 4 * (x * x + x * y + y * y) := by constructive_ring
  have hy : y * y = 0 := by constructive_linarith
  have hy0 : y = 0 := by
    rcases Int.mul_eq_zero.mp hy with h | h <;> exact h
  subst hy0
  have hx : x * x = 0 := by constructive_linarith
  exact ⟨by rcases Int.mul_eq_zero.mp hx with h | h <;> exact h, rfl⟩

/-- Cubing keeps information on whole numbers: equal cubes come from equal values. -/
theorem cube_keeps (x y : Int) (h : x * x * x = y * y * y) : x = y := by
  have e : (x - y) * (x * x + x * y + y * y) = 0 := by constructive_arith
  rcases Int.mul_eq_zero.mp e with h1 | h1
  · constructive_linarith
  · have := sq_add_pos x y h1; constructive_linarith_cases

/-- The cube turn v ∘ (v ∘ v). -/
def cubeT : T1 := .op .var (.op .var .var)

/-- The cube keeps information, but no turn built by the operation undoes it. -/
theorem cube_not_undone (s : T1) : ¬ ∀ v, (s.subst cubeT).eval v = v := by
  intro h
  have := (undone_turn_is_mult cubeT s h).1
  simp [cubeT, T1.deg] at this

end TurnsBuilt.Clock

/-! ## E. (round 5) Smooth both ways, the wall included: on rationals, a power turn C·s^d with d ≥ 2 has no undo with
    a bounded slope at the wall s = 0 (v = −1); with d = 1 the undo y ↦ y / C has slope 1 / C. -/
namespace TurnsBuilt.Smooth
def pwQ (x : Moves.Fraction) : Nat → Moves.Fraction
  | 0 => 1
  | n + 1 => pwQ x n * x

/-- The running power is the power. -/
theorem pwQ_eq_pow (s : Moves.Fraction) (d : Nat) : pwQ s d = s ^ d := by
  rw [Moves.running_product_eq_prodL (pwQ s) _ rfl (fun _ => rfl) d, List.map_const', List.length_range, Moves.prodL_replicate]

theorem pwQ_nonneg (s : Moves.Fraction) (h0 : 0 ≤ s) : ∀ d, 0 ≤ pwQ s d := fun d => by
  rw [pwQ_eq_pow]; exact OrderedFieldFacts.pow_nonneg h0

theorem pwQ_le_sq (s : Moves.Fraction) (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∀ d, 2 ≤ d → pwQ s d ≤ s * s
  | 0, h => by constructive_linarith
  | 1, h => by constructive_linarith
  | 2, _ => by show 1 * s * s ≤ s * s; constructive_linarith
  | d + 3, _ => by
      have ih := pwQ_le_sq s h0 h1 (d + 2) (by constructive_linarith)
      have m := OrderedFieldFacts.mul_le_mul_of_nonneg_left h1 (pwQ_nonneg s h0 (d + 2))
      show pwQ s (d + 2) * s ≤ s * s
      constructive_linarith

/-- Near the wall (slope 0) a power turn C·s^d with d ≥ 2 climbs so slowly that its undo is steeper than any bound N:
    some s > 0 has N · (C·s^d) < s. -/
theorem steep_at_wall (C N : Moves.Fraction) (hC : 0 < C) (hN : 0 ≤ N) (d : Nat) (hd : 2 ≤ d) :
    ∃ s : Moves.Fraction, 0 < s ∧ N * (C * pwQ s d) < s := by
  have hu : 0 ≤ N * C := OrderedFieldFacts.mul_nonneg hN (by constructive_linarith)
  have hpos : 0 < N * C + 1 := by constructive_linarith
  refine ⟨(N * C + 1)⁻¹, OrderedFieldFacts.inv_pos.mpr hpos, ?_⟩
  generalize hs : (N * C + 1)⁻¹ = s
  have hs0 : 0 < s := hs ▸ OrderedFieldFacts.inv_pos.mpr hpos
  have hsu : s * (N * C + 1) = 1 := by rw [← hs]; exact OrderedFieldFacts.inv_mul_cancel _ (by constructive_linarith)
  have hsnc : 0 ≤ s * (N * C) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) hu
  have hs1 : s ≤ 1 := by constructive_linarith
  have hq := pwQ_le_sq s (by constructive_linarith) hs1 d hd
  have m := OrderedFieldFacts.mul_le_mul_of_nonneg_left hq hu
  have sq : 0 < s * s := OrderedFieldFacts.mul_pos hs0 hs0
  have e : N * (C * pwQ s d) = (N * C) * pwQ s d := by constructive_ring
  have e2 : (N * C) * (s * s) = s - s * s := by constructive_arith
  constructive_linarith

/-- With d = 1 the undo y ↦ y / C has the fixed slope 1 / C everywhere, the wall included. -/
theorem one_power_undo (C : Moves.Fraction) (hC : C ≠ 0) (s : Moves.Fraction) : (C * s) * C⁻¹ = s := by
  rw [OrderedFieldFacts.mul_comm C s, OrderedFieldFacts.mul_assoc, OrderedFieldFacts.mul_inv_cancel C hC, OrderedFieldFacts.mul_one]

theorem pwQ_pos (s : Moves.Fraction) (h0 : 0 < s) : ∀ d, 0 < pwQ s d := fun d => by
  rw [pwQ_eq_pow]; exact OrderedFieldFacts.pow_pos h0

/-- So no undo of C·s^d (d ≥ 2) has a bounded slope at the wall: whatever bound N and however near the wall (δ),
    some small s breaks it. A smooth undo would have one (its slope there), so the turn has no smooth undo. -/
theorem no_smooth_undo (C N δ : Moves.Fraction) (hC : 0 < C) (hN : 0 ≤ N) (hδ : 0 < δ) (d : Nat) (hd : 2 ≤ d)
    (g : Moves.Fraction → Moves.Fraction) (undo : ∀ s, 0 < s → g (C * pwQ s d) = s)
    (slope : ∀ y, 0 < y → y ≤ δ → g y ≤ N * y) : False := by
  have hu : 0 ≤ N * C := OrderedFieldFacts.mul_nonneg hN (by constructive_linarith)
  have hcd : 0 < C * δ⁻¹ := OrderedFieldFacts.mul_pos hC (OrderedFieldFacts.inv_pos.mpr hδ)
  have hpos : 0 < N * C + C * δ⁻¹ + 1 := by constructive_linarith
  generalize hs : (N * C + C * δ⁻¹ + 1)⁻¹ = s
  have hs0 : 0 < s := hs ▸ OrderedFieldFacts.inv_pos.mpr hpos
  have hsu : s * (N * C + C * δ⁻¹ + 1) = 1 := by rw [← hs]; exact OrderedFieldFacts.inv_mul_cancel _ (by constructive_linarith)
  have hsnc : 0 ≤ s * (N * C) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) hu
  have hscd : 0 ≤ s * (C * δ⁻¹) := OrderedFieldFacts.mul_nonneg (by constructive_linarith) (by constructive_linarith)
  have hs1 : s ≤ 1 := by constructive_linarith
  have hq := pwQ_le_sq s (by constructive_linarith) hs1 d hd
  have hss : s * s ≤ s * 1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hs1 (by constructive_linarith)
  have hcq : C * pwQ s d ≤ C * s := OrderedFieldFacts.mul_le_mul_of_nonneg_left (by constructive_linarith) (by constructive_linarith)
  have hcs1 : s * (C * δ⁻¹) ≤ 1 := by constructive_linarith
  have hcsδ : s * (C * δ⁻¹) * δ ≤ 1 * δ := OrderedFieldFacts.mul_le_mul_of_nonneg_right hcs1 (by constructive_linarith)
  have ed : s * (C * δ⁻¹) * δ = C * s := by
    rw [OrderedFieldFacts.mul_assoc, OrderedFieldFacts.mul_assoc, OrderedFieldFacts.inv_mul_cancel δ (by constructive_linarith)]; constructive_ring
  have hy0 : 0 < C * pwQ s d := OrderedFieldFacts.mul_pos hC (pwQ_pos s hs0 d)
  have b := slope (C * pwQ s d) hy0 (by constructive_linarith)
  rw [undo s hs0] at b
  have m := OrderedFieldFacts.mul_le_mul_of_nonneg_left hq hu
  have sq : 0 < s * s := OrderedFieldFacts.mul_pos hs0 hs0
  have e : N * (C * pwQ s d) = (N * C) * pwQ s d := by constructive_ring
  have e2 : (N * C) * (s * s) = s * (N * C) * s := by constructive_ring
  have hsl : s * (N * C) ≤ 1 - s := by constructive_linarith
  have m2 : s * (N * C) * s ≤ (1 - s) * s := OrderedFieldFacts.mul_le_mul_of_nonneg_right hsl (by constructive_linarith)
  constructive_linarith
end TurnsBuilt.Smooth
