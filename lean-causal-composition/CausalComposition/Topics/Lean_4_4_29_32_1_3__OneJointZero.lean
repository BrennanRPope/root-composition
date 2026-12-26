/-
  4.4.29.32.1.3 One joint zero: does axiom 2 give axiom 7?
  ========================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/
  4_4_29_32_1_3__one-joint-zero/README.md and its checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`.

  Axiom 7 says two cells combine as a product. Its floor (3.3.3.3.1) is that the joint is built from a cell's entries
  and numbers by the operation itself. Round 6 (4.4.29.32.1.2) drew axiom 6 from axiom 2's own zero. Here the same
  move is tried on the joint: the pair has one zero, and moving either cell's zero by a value moves the joint's zero by
  that value's placement in the joint.

  A. `joint_from_zero`: then the joint is the two placements acting on one joint zero, J a b = ρA a (ρB b (J e e)).
     It holds on any sets with right identities.
  B. `numbers_joint`, `numbers_joint_adds`: for cells whose values are numbers, the joint is (a·b) times one fixed
     record, so it adds in each cell, with nothing assumed about how it is built.
  C. Miss kept: `pair_not_one_zero`, `pair_two_zeros`: the side-by-side pair keeps two zeros, one for each cell, and
     fails the one-zero reading; `product_one_zero`: the product passes it.
  D. Miss kept, for complex cells: `triple_keeps_reals`, `triple_mult`, `triple_witness`: the placement z ↦ z³/|z|²
     (written N(z)·ρ(z) = z³ to stay on Gaussian integers) multiplies, keeps every real number and size, triples each
     turn, and doesn't add. So for cells of two entries the one-zero reading leaves exactly one piece: the placement of a
     cell's turns must add, which is the old floor on a smaller stage.
  E. Round 2: `place_zero`, `meet_zero`, `grouping_idem`, `grouping_keeps_is_op`: when the record is a value of the
     same kind as a cell's and the same placement serves both slots, grouping (meeting a with b, then c, equals meeting
     a with b-then-c) makes the placement idempotent, and keeping information then makes it the value itself, so the
     joint is the operation. `triple_not_idem`, `conj_not_idem`: the tripling placement and conjugation both fail
     grouping.
  F. Round 3: `bilinear_factors`: every reading of two two-entry cells that adds and scales in each cell is a fixed mix
     of the four products, so the four-product record keeps all such readings can tell. `shared_is_mix`,
     `conj_is_mix`, `shared_loses`, `conj_loses`, `four_keeps_witnesses`: the one-turn products a·b and a·b̄ are mixes
     that lose information, and the four don't lose any pair those two lose. Correction (Dec 5): `four_flip`,
     `adding_flip`: the four can't tell both cells from both flipped, and no reading that scales in each cell can, so
     a meeting's record can't keep the pair; it keeps everything any such reading can tell.
  G. Round 5 (Dec 8): `rules_split`, `split_groups_iff`, `split_both_iff`: the rules make the joint ρ(a)·ρ(b); grouping
     is ρ∘ρ = ρ and losing nothing is ρ one-to-one. `fifth_passes_but_not_grouping`, `absr_passes_and_groups_but_loses`:
     each is independent of the rest and of the other. `zero_meets_iff`: together they are one line, the zero record is
     a zero for meetings.
  H. Round 13 (Dec 18): records are values, read from axiom 1. If a meeting of two cells is axiom 1's combined pick of
     their collections (sides by 1b, tagged pairs by 1c), its record is again a collection (`combine_groups`,
     `combine_empty_left`, `combine_empty_right`), its count is a value on the same dial with one zero
     (`combine_zero_unique`), and moving a cell's zero moves the record's, so section E's rules hold with the placement
     the value itself (`combine_meets_record_rules`); the brackets part of axiom 7b comes free. Miss kept:
     `pairs_only_empty_absorbs`, `pairs_only_no_zero`: a record of pairs alone (1c without 1b) has no zero, since the
     empty cell wipes it out. Side picks alone are the combined pick on dial 0 (`sides_only_is_dial_zero`). Choice-free.
  I. Round 13, cells with parts (Dec 18): a cell whose items each carry a part (two parts for a complex value) meets
     another by the same combined pick. The record's parts are the corners: each cell's parts alone and every pair of
     parts in k kinds, the pairs counting x_p·y_q (`partedRecord`). Read through the lift 1 + k·x, the record is exactly
     the tensor product of the two lifted cells (`lifted_record_is_tensor`); the empty cell leaves the other's parts
     alone (`partedRecord_zero_left`); records of three cells group (`partedRecord_groups`). Any commutative semiring,
     so signed and fraction entries too. Choice-free.
  J. Round 14 (Dec 18): a record turns the way its cells do (`record_turns_with_cell`) and keeps each cell
     (`partedRecord_keeps_left`, `partedRecord_keeps_right`), for the combined pick; miss kept: a conjugating placement
     turns the wrong way (`conj_placement_turns_backwards`). Choice-free.
  K. Round 15 (Dec 18): meetings lose nothing, read from the pick. The record of two cells keeps both together
     (`record_keeps_both`), because its side corners hold the cells as they are; the flip that the pair corner alone
     can't see (section F's `four_flip`) the side corners do see (`record_tells_flip`). In section G's terms the pick's
     placement is the value itself, so the operation's own zero gives both grouping and losing nothing
     (`combine_loses_nothing`, from `zero_meets_iff`). Bound kept: the record's count, one number, can lose a cell, at
     the value that absorbs everything on its dial, k·b = −1 (`count_absorbs_at_minus_inverse`,
     `count_loses_at_absorbing`). Choice-free.
-/
import FusedAlgebra.Topics.Lean_7_1_5__CategoryTheory
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves

namespace OneJointZero

/-! ## A. One joint zero -/
section General
variable {A B V : Type} (opA : A → A → A) (opB : B → B → B) (eA : A) (eB : B)

/-- If moving either cell's zero moves the joint's one zero by that value's placement, the joint is the two
placements acting on the joint zero `J eA eB`. -/
theorem joint_from_zero (opA_e : ∀ a, opA a eA = a) (opB_e : ∀ b, opB b eB = b)
    (ρA : A → V → V) (ρB : B → V → V) (J : A → B → V)
    (hA : ∀ c a b, J (opA c a) b = ρA c (J a b))
    (hB : ∀ d a b, J a (opB d b) = ρB d (J a b)) :
    ∀ a b, J a b = ρA a (ρB b (J eA eB)) := by
  intro a b
  have h1 := hA a eA b
  rw [opA_e] at h1
  have h2 := hB b eA eB
  rw [opB_e] at h2
  rw [h1, h2]
end General

/-! ## B. Cells of numbers -/
/-- A number scaling a two-entry joint record. -/
def sm (c : Int) (v : Int × Int) : Int × Int := (c * v.1, c * v.2)
def va (v w : Int × Int) : Int × Int := (v.1 + w.1, v.2 + w.2)

theorem numbers_joint (J : Int → Int → Int × Int)
    (hA : ∀ c a b, J (c * a) b = sm c (J a b)) (hB : ∀ d a b, J a (d * b) = sm d (J a b)) :
    ∀ a b, J a b = sm (a * b) (J 1 1) := by
  intro a b
  rw [joint_from_zero (· * ·) (· * ·) 1 1 Int.mul_one Int.mul_one sm sm J hA hB a b]
  simp only [sm, Prod.mk.injEq]
  constructor <;> constructive_arith

/-- So the joint of two number cells adds in each cell, with nothing assumed about how it is built. -/
theorem numbers_joint_adds (J : Int → Int → Int × Int)
    (hA : ∀ c a b, J (c * a) b = sm c (J a b)) (hB : ∀ d a b, J a (d * b) = sm d (J a b)) (a a' b b' : Int) :
    J (a + a') b = va (J a b) (J a' b) ∧ J a (b + b') = va (J a b) (J a b') := by
  rw [numbers_joint J hA hB (a + a'), numbers_joint J hA hB a, numbers_joint J hA hB a',
    numbers_joint J hA hB a (b + b'), numbers_joint J hA hB a b']
  simp only [sm, va, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> constructive_arith

/-! ## C. The side-by-side pair keeps two zeros -/
def pairJ (a b : Int) : Int × Int := (a, b)
def prodJ (a b : Int) : Int × Int := (a * b, 0)

theorem pair_not_one_zero : ¬ ∀ c a b, pairJ (c * a) b = sm c (pairJ a b) := by
  intro h
  have := h 2 1 1
  simp only [pairJ, sm, Prod.mk.injEq] at this
  constructive_linarith_cases

/-- The pair passes when each cell keeps its own zero in the joint: A's move scales A's entry only. -/
theorem pair_two_zeros (c d a b : Int) :
    pairJ (c * a) (d * b) = (c * (pairJ a b).1, d * (pairJ a b).2) := rfl

theorem product_one_zero (c d a b : Int) :
    prodJ (c * a) b = sm c (prodJ a b) ∧ prodJ a (d * b) = sm d (prodJ a b) := by
  simp only [prodJ, sm, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> constructive_arith

/-! ## D. Complex cells: a placement that triples each turn -/
def gm (x y : Int × Int) : Int × Int := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def nrm (z : Int × Int) : Int := z.1 * z.1 + z.2 * z.2
def cube (z : Int × Int) : Int × Int := gm z (gm z z)

theorem cube_mul (z w : Int × Int) : cube (gm z w) = gm (cube z) (cube w) := by
  simp only [cube, gm, Prod.mk.injEq]
  constructor <;> constructive_arith

theorem nrm_mul (z w : Int × Int) : nrm (gm z w) = nrm z * nrm w := by
  simp only [nrm, gm]
  constructive_arith

/-- ρ(t) = t for every real t: N(t)·t = t³. -/
theorem triple_keeps_reals (t : Int) : cube (t, 0) = sm (nrm (t, 0)) (t, 0) := by
  simp only [cube, gm, nrm, sm, Prod.mk.injEq]
  constructor <;> constructive_arith

/-- ρ multiplies: if N(z)·ρ(z) = z³ and N(w)·ρ(w) = w³ then N(zw)·(ρ(z)ρ(w)) = (zw)³. -/
theorem triple_mult (z w rz rw : Int × Int) (hz : cube z = sm (nrm z) rz) (hw : cube w = sm (nrm w) rw) :
    cube (gm z w) = sm (nrm (gm z w)) (gm rz rw) := by
  rw [cube_mul, hz, hw, nrm_mul]
  simp only [sm, gm, Prod.mk.injEq]
  constructor <;> constructive_arith

/-- ρ(1) = 1, ρ(i) = −i, ρ(1+i) = −1+i, and −1+i ≠ 1 + (−i): the placement doesn't add. -/
theorem triple_witness :
    cube (1, 0) = sm (nrm (1, 0)) (1, 0) ∧ cube (0, 1) = sm (nrm (0, 1)) (0, -1) ∧
    cube (1, 1) = sm (nrm (1, 1)) (-1, 1) ∧ ((-1, 1) : Int × Int) ≠ va (1, 0) (0, -1) := by decide

/-! ## E. Round 2: meetings group and keep information

The tick idea ("the pair's tick is its cells' ticks") is circular: the pair's clock can only be read through the
placement. What closes the gap instead is grouping. Here the record of a meeting is a value of the same kind as a
cell's, so it can meet a third cell, and the same placement ρ serves both slots. -/
section Grouping
variable {X : Type} (op : X → X → X) (e : X)

/-- Placing the zero gives the zero. -/
theorem place_zero (op_e : ∀ a, op a e = a) (ρ : X → X) (J : X → X → X) (hJe : J e e = e)
    (hA : ∀ c a b, J (op c a) b = op (ρ c) (J a b)) : ρ e = e := by
  have h := hA e e e
  rw [op_e, hJe, op_e] at h
  exact h.symm

/-- Meeting an untouched cell records the placement. -/
theorem meet_zero (op_e : ∀ a, op a e = a) (ρ : X → X) (J : X → X → X) (hJe : J e e = e)
    (hA : ∀ c a b, J (op c a) b = op (ρ c) (J a b)) (a : X) : J a e = ρ a := by
  have h := hA a e e
  rw [op_e, hJe, op_e] at h
  exact h

/-- **Grouping makes the placement idempotent.** If meeting (a with b) then c equals meeting a with (b then c),
placing twice is placing once. -/
theorem grouping_idem (op_e : ∀ a, op a e = a) (ρ : X → X) (J : X → X → X) (hJe : J e e = e)
    (hA : ∀ c a b, J (op c a) b = op (ρ c) (J a b))
    (assoc : ∀ a b c, J (J a b) c = J a (J b c)) (a : X) : ρ (ρ a) = ρ a := by
  have h := assoc a e e
  rw [hJe, meet_zero op e op_e ρ J hJe hA a, meet_zero op e op_e ρ J hJe hA (ρ a)] at h
  exact h

/-- **Grouping and keeping information make the placement the value itself**, and the joint the operation. -/
theorem grouping_keeps_is_op (op_e : ∀ a, op a e = a) (ρ : X → X) (J : X → X → X) (hJe : J e e = e)
    (hA : ∀ c a b, J (op c a) b = op (ρ c) (J a b)) (hB : ∀ d a b, J a (op d b) = op (ρ d) (J a b))
    (assoc : ∀ a b c, J (J a b) c = J a (J b c)) (keeps : ∀ a b, ρ a = ρ b → a = b) :
    (∀ a, ρ a = a) ∧ ∀ a b, J a b = op a (op b e) := by
  have hρ : ∀ a, ρ a = a := fun a => keeps _ _ (grouping_idem op e op_e ρ J hJe hA assoc a)
  refine ⟨hρ, fun a b => ?_⟩
  rw [joint_from_zero op op e e op_e op_e (fun c v => op (ρ c) v) (fun d v => op (ρ d) v) J hA hB a b, hJe, hρ, hρ]

/-- The tripling placement isn't idempotent: ρ(1+i) = −1+i but ρ(−1+i) = 1+i. -/
theorem triple_not_idem :
    cube (1, 1) = sm (nrm (1, 1)) (-1, 1) ∧ cube (-1, 1) = sm (nrm (-1, 1)) (1, 1) ∧
    ((1, 1) : Int × Int) ≠ (-1, 1) := by decide

def conj (z : Int × Int) : Int × Int := (z.1, -z.2)
/-- Nor is conjugation: placing twice gives i back, placing once gives −i. -/
theorem conj_not_idem : conj (conj (0, 1)) ≠ conj (0, 1) := by decide
end Grouping

/-! ## F. Round 3: records with more parts

Put every record in one set, with the cells' values as one-cell records; rounds 1 and 2 then make the joining the set's
own operation, which adds in each cell. Which set? For two complex cells, `four` is the record of the four real
products. Every reading of a pair that adds and scales in each cell is a fixed mix of the four (`bilinear_factors`),
so the four keep all such a reading can tell. The shared-turn product a·b and the conjugate product a·b̄ are such mixes
(`shared_is_mix`, `conj_is_mix`), and both lose information (`shared_loses`, `conj_loses`) where the four don't
(`four_keeps_witnesses`). -/
section Records
def four (a b : Int × Int) : Int × Int × Int × Int := (a.1 * b.1, a.1 * b.2, a.2 * b.1, a.2 * b.2)

/-- Any reading of a pair of two-entry cells that adds and scales in each cell is a fixed mix of the four products. -/
theorem bilinear_factors (J : Int × Int → Int × Int → Int)
    (addL : ∀ a a' b, J (a.1 + a'.1, a.2 + a'.2) b = J a b + J a' b)
    (addR : ∀ a b b', J a (b.1 + b'.1, b.2 + b'.2) = J a b + J a b')
    (sclL : ∀ t a b, J (t * a.1, t * a.2) b = t * J a b)
    (sclR : ∀ t a b, J a (t * b.1, t * b.2) = t * J a b) (a b : Int × Int) :
    J a b = (four a b).1 * J (1, 0) (1, 0) + (four a b).2.1 * J (1, 0) (0, 1)
      + (four a b).2.2.1 * J (0, 1) (1, 0) + (four a b).2.2.2 * J (0, 1) (0, 1) := by
  have ha : a = (a.1 * 1 + a.2 * 0, a.1 * 0 + a.2 * 1) := by
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  have hb : b = (b.1 * 1 + b.2 * 0, b.1 * 0 + b.2 * 1) := by
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  have splitL : ∀ y, J a y = a.1 * J (1, 0) y + a.2 * J (0, 1) y := by
    intro y
    rw [ha, addL (a.1 * 1, a.1 * 0) (a.2 * 0, a.2 * 1) y, sclL a.1 (1, 0) y, sclL a.2 (0, 1) y]
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  have splitR : ∀ x, J x b = b.1 * J x (1, 0) + b.2 * J x (0, 1) := by
    intro x
    rw [hb, addR x (b.1 * 1, b.1 * 0) (b.2 * 0, b.2 * 1), sclR b.1 x (1, 0), sclR b.2 x (0, 1)]
    simp only [Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add]
  rw [splitL, splitR, splitR]
  simp only [four]
  constructive_arith

/-- The shared-turn product (both cells using one quarter turn) is a mix of the four. -/
theorem shared_is_mix (a b : Int × Int) :
    gm a b = ((four a b).1 - (four a b).2.2.2, (four a b).2.1 + (four a b).2.2.1) := by
  simp only [gm, four]

/-- So is the conjugate product a·b̄. -/
theorem conj_is_mix (a b : Int × Int) :
    gm a (conj b) = ((four a b).1 + (four a b).2.2.2, (four a b).2.2.1 - (four a b).2.1) := by
  simp only [gm, conj, four, Prod.mk.injEq]
  constructor <;> constructive_arith

/-- The shared-turn product can't tell (i, −i) from (1, 1). -/
theorem shared_loses : gm (0, 1) (0, -1) = gm (1, 0) (1, 0) := by decide
/-- The conjugate product can't tell (i, i) from (1, 1). -/
theorem conj_loses : gm (0, 1) (conj (0, 1)) = gm (1, 0) (conj (1, 0)) := by decide
/-- The four products tell all three pairs apart. -/
theorem four_keeps_witnesses :
    four (0, 1) (0, -1) ≠ four (1, 0) (1, 0) ∧ four (0, 1) (0, 1) ≠ four (1, 0) (1, 0) := by decide

/-- Correction (Dec 5): the four products don't keep the pair. Flipping both cells' signs gives the same record. -/
theorem four_flip (a b : Int × Int) : four (-a.1, -a.2) (-b.1, -b.2) = four a b := by
  simp only [four, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_arith

/-- And no reading that scales in each cell can do better: every one gives both flipped cells the same value. -/
theorem adding_flip (J : Int × Int → Int × Int → Int)
    (sclL : ∀ t a b, J (t * a.1, t * a.2) b = t * J a b)
    (sclR : ∀ t a b, J a (t * b.1, t * b.2) = t * J a b) (a b : Int × Int) :
    J (-a.1, -a.2) (-b.1, -b.2) = J a b := by
  have h1 := sclL (-1) a (-b.1, -b.2)
  have h2 := sclR (-1) a b
  simp only [Int.neg_one_mul] at h1 h2
  rw [h1, h2]; constructive_arith
end Records
/-! ## G. Round 5: are the two readings forced?

Both rules were tested on Dec 8, 2026. With values multiplying and one zero per record, the rules split the joint into the
two placements multiplied (`rules_split`, `split_rules`). Grouping then says only that placing twice is placing once
(`split_groups_iff`), and losing nothing that the placement is one-to-one; together they say the placement is the value
itself (`split_both_iff`). Neither follows from the other rules, nor from each other: the fifth-power placement keeps
information, reals, sizes and i, and fails grouping (`fifth_passes_but_not_grouping`); the size map groups and loses the
sign (`absr_passes_and_groups_but_loses`). What they do follow from, together, is one line: the zero record is a zero
for meetings, J a e = a (`zero_meets_iff`). -/
section Split
variable {X : Type} (mul : X → X → X) (one : X)

/-- **The rules split the joint.** With values multiplying and one zero per record, the joint is the two placements
multiplied, J a b = ρ(a)·ρ(b), and the placement multiplies. -/
theorem rules_split (mul_one : ∀ a, mul a one = a) (mul_comm : ∀ a b, mul a b = mul b a)
    (ρ : X → X) (J : X → X → X) (hJe : J one one = one)
    (hA : ∀ c a b, J (mul c a) b = mul (ρ c) (J a b)) (hB : ∀ d a b, J a (mul d b) = mul (ρ d) (J a b)) :
    (∀ a b, J a b = mul (ρ a) (ρ b)) ∧ (∀ c d, ρ (mul c d) = mul (ρ c) (ρ d)) ∧ ρ one = one := by
  have mz : ∀ a, J a one = ρ a := by
    intro a; have h := hA a one one; rw [mul_one, hJe, mul_one] at h; exact h
  refine ⟨fun a b => ?_, fun c d => ?_, ?_⟩
  · have h := hB b a one; rw [mul_one, mz] at h; rw [h, mul_comm]
  · have h := hA c d one; rw [mz, mz] at h; exact h
  · have h := mz one; rw [hJe] at h; exact h.symm

/-- Conversely, any placement that multiplies and keeps 1 passes the one-zero rules with J a b = ρ(a)·ρ(b). -/
theorem split_rules (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (mul_comm : ∀ a b, mul a b = mul b a)
    (mul_one : ∀ a, mul a one = a)
    (ρ : X → X) (hm : ∀ c d, ρ (mul c d) = mul (ρ c) (ρ d)) (h1 : ρ one = one) :
    mul (ρ one) (ρ one) = one ∧ (∀ c a b, mul (ρ (mul c a)) (ρ b) = mul (ρ c) (mul (ρ a) (ρ b)))
      ∧ (∀ d a b, mul (ρ a) (ρ (mul d b)) = mul (ρ d) (mul (ρ a) (ρ b))) := by
  refine ⟨by rw [h1, mul_one], fun c a b => by rw [hm, mul_assoc], fun d a b => ?_⟩
  rw [hm, ← mul_assoc, mul_comm (ρ a), mul_assoc]

/-- **Grouping is exactly: placing twice is placing once.** -/
theorem split_groups_iff (mul_one : ∀ a, mul a one = a) (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (ρ : X → X) (hm : ∀ c d, ρ (mul c d) = mul (ρ c) (ρ d)) (h1 : ρ one = one) :
    (∀ a b c, mul (ρ (mul (ρ a) (ρ b))) (ρ c) = mul (ρ a) (ρ (mul (ρ b) (ρ c)))) ↔ ∀ a, ρ (ρ a) = ρ a := by
  constructor
  · intro h a; have h' := h a one one; simp only [h1, mul_one] at h'; exact h'
  · intro hi a b c; rw [hm, hm, hi, hi, hi, mul_assoc]

/-- Placing twice is placing once, and losing nothing, hold together exactly when the placement is the value itself. -/
theorem split_both_iff (ρ : X → X) :
    ((∀ a, ρ (ρ a) = ρ a) ∧ (∀ a b, ρ a = ρ b → a = b)) ↔ ∀ a, ρ a = a := by
  constructor
  · intro ⟨hi, hk⟩ a; exact hk _ _ (hi a)
  · intro h; exact ⟨fun a => by rw [h, h], fun a b hab => by rw [h, h] at hab; exact hab⟩
end Split

section Zero
variable {X : Type} (op : X → X → X) (e : X)
/-- **Grouping and losing nothing together say exactly one thing: the zero record is a zero for meetings.** Meeting a
value with the untouched cell leaves it as it is, J a e = a, as a ∘ 0 = a for the operation. -/
theorem zero_meets_iff (op_e : ∀ a, op a e = a) (op_assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (ρ : X → X) (J : X → X → X) (hJe : J e e = e)
    (hA : ∀ c a b, J (op c a) b = op (ρ c) (J a b)) (hB : ∀ d a b, J a (op d b) = op (ρ d) (J a b)) :
    (∀ a, J a e = a) ↔ ((∀ a b c, J (J a b) c = J a (J b c)) ∧ ∀ a b, ρ a = ρ b → a = b) := by
  have mz : ∀ a, J a e = ρ a := by
    intro a; have h := hA a e e; rw [op_e, hJe, op_e] at h; exact h
  have jf : ∀ a b, J a b = op (ρ a) (op (ρ b) e) := by
    intro a b
    have h1 := hA a e b; rw [op_e] at h1
    have h2 := hB b e e; rw [op_e] at h2
    rw [h1, h2, hJe]
  constructor
  · intro hz
    have hρ : ∀ a, ρ a = a := fun a => (mz a).symm.trans (hz a)
    refine ⟨fun a b c => ?_, fun a b h => by rw [hρ, hρ] at h; exact h⟩
    rw [jf, jf, jf, jf]; simp only [hρ, op_e, op_assoc]
  · intro ⟨assoc, keeps⟩ a
    have hi : ρ (ρ a) = ρ a := by
      have h := assoc a e e; rw [hJe, mz, mz] at h; exact h
    rw [mz]; exact keeps _ _ hi
end Zero

/-- Conjugation multiplies, keeps information, keeps every real and every size: it passes every rule but grouping
(`conj_not_idem`), and it sends i to −i. -/
theorem conj_mult (z w : Int × Int) : conj (gm z w) = gm (conj z) (conj w) := by
  simp only [conj, gm, Prod.mk.injEq]; constructor <;> constructive_arith
theorem conj_keeps (z w : Int × Int) (h : conj z = conj w) : z = w := by
  simp only [conj, Prod.mk.injEq] at h; ext <;> constructive_arith
theorem conj_reals_sizes (t : Int) (z : Int × Int) : conj (t, 0) = (t, 0) ∧ nrm (conj z) = nrm z := by
  simp only [conj, nrm, Prod.mk.injEq]; constructive_arith

/-- Gaussian fractions: pairs of fractions, multiplied as complex numbers. -/
def qm (z w : Moves.Fraction × Moves.Fraction) : Moves.Fraction × Moves.Fraction := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def qn (z : Moves.Fraction × Moves.Fraction) : Moves.Fraction := z.1 * z.1 + z.2 * z.2
def qs (t : Moves.Fraction) (z : Moves.Fraction × Moves.Fraction) : Moves.Fraction × Moves.Fraction := (t * z.1, t * z.2)
def p5 (z : Moves.Fraction × Moves.Fraction) : Moves.Fraction × Moves.Fraction := qm z (qm (qm z z) (qm z z))
/-- z ↦ z⁵/|z|⁴, written with fraction division (1/0 = 0 in Lean, so ρ(0) = 0). -/
def fifth (z : Moves.Fraction × Moves.Fraction) : Moves.Fraction × Moves.Fraction := qs (1 / (qn z * qn z)) (p5 z)

theorem qn_mul (z w : Moves.Fraction × Moves.Fraction) : qn (qm z w) = qn z * qn w := by simp only [qn, qm]; constructive_arith
theorem p5_mul (z w : Moves.Fraction × Moves.Fraction) : p5 (qm z w) = qm (p5 z) (p5 w) := by
  simp only [p5, qm, Prod.mk.injEq]; constructor <;> constructive_arith
/-- **The fifth-power placement z ↦ z⁵/|z|⁴ multiplies.** -/
theorem fifth_mult (z w : Moves.Fraction × Moves.Fraction) : fifth (qm z w) = qm (fifth z) (fifth w) := by
  simp only [fifth, qn_mul, p5_mul]
  generalize qn z = a; generalize qn w = b; generalize p5 z = u; generalize p5 w = v
  simp only [qs, qm, Prod.mk.injEq]
  have hd : 1 / (a * b * (a * b)) = 1 / (a * a) * (1 / (b * b)) := by
    simp only [OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul]; rw [show a * b * (a * b) = (a * a) * (b * b) by constructive_arith, OrderedFieldFacts.inv_mul_rev, OrderedFieldFacts.mul_comm]
  rw [hd]; constructor <;> constructive_arith

theorem cancel2 (n x : Moves.Fraction) (h : n ≠ 0) : 1 / (n * n) * (n * n * x) = x := by
  have hnn : n * n ≠ 0 := by intro h0; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h0 with h1 | h1 <;> exact h h1
  rw [← OrderedFieldFacts.mul_assoc, OrderedFieldFacts.div_def, OrderedFieldFacts.one_mul, OrderedFieldFacts.inv_mul_cancel _ hnn, OrderedFieldFacts.one_mul]

/-- It keeps every real fraction, every size, and i itself (i⁵ = i), so sync can't rule it out. -/
theorem fifth_keeps_reals (t : Moves.Fraction) : fifth (t, 0) = (t, 0) := by
  simp only [fifth, qs, p5, qm, qn, Prod.mk.injEq]
  by_cases ht : t = 0
  · subst ht; constructor <;> constructive_arith
  · have htt : t * t ≠ 0 := by intro h0; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h0 with h1 | h1 <;> exact ht h1
    have := cancel2 (t * t) t htt
    constructor <;> constructive_arith

theorem fifth_keeps_sizes (z : Moves.Fraction × Moves.Fraction) : qn (fifth z) = qn z := by
  have hq : qn (fifth z) = 1 / (qn z * qn z) * (1 / (qn z * qn z)) * qn (p5 z) := by
    simp only [fifth, qs, qn]; constructive_arith
  have hp : qn (p5 z) = qn z * qn z * (qn z * qn z) * qn z := by
    simp only [p5, qn_mul]; constructive_arith
  rw [hq, hp]
  generalize qn z = n
  by_cases hn : n = 0
  · subst hn; constructive_arith
  · have hnn : n * n ≠ 0 := by intro h0; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h0 with h1 | h1 <;> exact hn h1
    rw [show n * n * (n * n) * n = n * n * (n * n * n) by constructive_arith, OrderedFieldFacts.mul_assoc, cancel2 n _ hn, cancel2 n n hn]

theorem fifth_fixes_i : fifth (0, 1) = (0, 1) := by
  simp only [fifth, qs, p5, qm, qn, Prod.mk.injEq]; constructor <;> constructive_arith

/-- **And it fails grouping:** ρ(1+i) = −1−i but ρ(−1−i) = 1+i. -/
theorem fifth_not_idem : fifth (1, 1) = (-1, -1) ∧ fifth (-1, -1) = (1, 1) := by
  simp only [fifth, qs, p5, qm, qn, Prod.mk.injEq]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> constructive_arith

/-- **Grouping without keeping information:** the size map t ↦ |t| on numbers multiplies, places twice as once, keeps
every size, and forgets the sign. -/
def absr (t : Int) : Int := (t.natAbs : Int)
theorem absr_mult (a b : Int) : absr (a * b) = absr a * absr b := by
  simp only [absr, Int.natAbs_mul, Int.natCast_mul]
theorem absr_idem (a : Int) : absr (absr a) = absr a := by simp only [absr, Int.natAbs_natCast]
theorem absr_loses : absr 1 = 1 ∧ absr (-1) = absr 1 ∧ (-1 : Int) ≠ 1 := by decide

/-- On Gaussian fractions, the all-or-nothing map (zero to zero, everything else to 1) multiplies and places twice as
once, and loses everything but whether a value is zero. -/
def crush (z : Moves.Fraction × Moves.Fraction) : Moves.Fraction × Moves.Fraction := if qn z = 0 then (0, 0) else (1, 0)
theorem crush_mult (z w : Moves.Fraction × Moves.Fraction) : crush (qm z w) = qm (crush z) (crush w) := by
  simp only [crush, qn_mul]
  by_cases hz : qn z = 0
  · have h0 : qn z * qn w = 0 := by rw [hz]; constructive_ring
    simp only [h0, ↓reduceIte]; simp only [hz, ↓reduceIte, qm, Prod.mk.injEq]; constructor <;> constructive_ring
  · by_cases hw : qn w = 0
    · have h0 : qn z * qn w = 0 := by rw [hw]; constructive_ring
      simp only [h0, ↓reduceIte]; simp only [hz, hw, ↓reduceIte, qm, Prod.mk.injEq]; constructor <;> constructive_ring
    · have h0 : ¬ qn z * qn w = 0 := OrderedFieldFacts.mul_ne_zero hz hw
      simp only [h0, ↓reduceIte]; simp only [hz, hw, ↓reduceIte, qm, Prod.mk.injEq]; constructor <;> constructive_ring
/-- The size of 0 is 0 and the size of 1 is not 0: the two values `crush` takes. -/
theorem qn_zero : qn ((0 : Moves.Fraction), (0 : Moves.Fraction)) = 0 := by simp only [qn]; constructive_ring
theorem qn_one_ne : ¬ qn ((1 : Moves.Fraction), (0 : Moves.Fraction)) = 0 := by
  simp only [qn]; rw [show (1 : Moves.Fraction) * 1 + 0 * 0 = 1 by constructive_ring]
  exact fun h => Lean.Grind.Field.zero_ne_one h.symm
theorem crush_idem (z : Moves.Fraction × Moves.Fraction) : crush (crush z) = crush z := by
  by_cases hz : qn z = 0
  · have : crush z = (0, 0) := by simp only [crush, hz, ↓reduceIte]
    rw [this]; simp only [crush, qn_zero, ↓reduceIte]
  · have : crush z = (1, 0) := by simp only [crush, hz, ↓reduceIte]
    rw [this]; simp only [crush, qn_one_ne, ↓reduceIte]
theorem crush_loses : crush (0, 1) = crush (1, 0) ∧ crush (1, 0) = (1, 0) ∧ ((0, 1) : Moves.Fraction × Moves.Fraction) ≠ (1, 0) := by
  have h01 : ¬ qn ((0 : Moves.Fraction), (1 : Moves.Fraction)) = 0 := by
    simp only [qn]; rw [show (0 : Moves.Fraction) * 0 + 1 * 1 = 1 by constructive_ring]
    exact fun h => Lean.Grind.Field.zero_ne_one h.symm
  refine ⟨?_, ?_, fun h => Lean.Grind.Field.zero_ne_one (congrArg Prod.fst h)⟩
  · simp only [crush, h01, qn_one_ne, ↓reduceIte]
  · simp only [crush, qn_one_ne, ↓reduceIte]

theorem qm_assoc (a b c : Moves.Fraction × Moves.Fraction) : qm (qm a b) c = qm a (qm b c) := by
  simp only [qm, Prod.mk.injEq]; constructor <;> constructive_arith
theorem qm_comm (a b : Moves.Fraction × Moves.Fraction) : qm a b = qm b a := by
  simp only [qm, Prod.mk.injEq]; constructor <;> constructive_arith
theorem qm_one (a : Moves.Fraction × Moves.Fraction) : qm a (1, 0) = a := by
  simp only [qm]; ext <;> constructive_arith

/-- **Meetings group doesn't follow.** The joint J a b = ρ(a)·ρ(b) with the fifth-power placement passes the one-zero
rules on Gaussian fractions, keeps reals, sizes and i, and fails grouping at (1+i, 1, 1). -/
theorem fifth_passes_but_not_grouping :
    (qm (fifth (1, 0)) (fifth (1, 0)) = (1, 0) ∧
      (∀ c a b, qm (fifth (qm c a)) (fifth b) = qm (fifth c) (qm (fifth a) (fifth b))) ∧
      (∀ d a b, qm (fifth a) (fifth (qm d b)) = qm (fifth d) (qm (fifth a) (fifth b)))) ∧
    ¬ (∀ a, fifth (fifth a) = fifth a) := by
  have h1 : fifth (1, 0) = (1, 0) := fifth_keeps_reals 1
  refine ⟨split_rules qm (1, 0) qm_assoc qm_comm qm_one fifth fifth_mult h1, fun h => ?_⟩
  have := h (1, 1)
  rw [fifth_not_idem.1, fifth_not_idem.2] at this
  simp only [Prod.mk.injEq] at this; constructive_arith

/-- **Meetings lose nothing doesn't follow.** The joint J a b = |a|·|b| passes the one-zero rules and groups, and loses
the sign. -/
theorem absr_passes_and_groups_but_loses :
    (absr 1 * absr 1 = 1 ∧ (∀ c a b, absr (c * a) * absr b = absr c * (absr a * absr b)) ∧
      (∀ d a b, absr a * absr (d * b) = absr d * (absr a * absr b))) ∧
    (∀ a b c, absr (absr a * absr b) * absr c = absr a * absr (absr b * absr c)) ∧
    ¬ (∀ a b, absr a = absr b → a = b) := by
  have h1 : absr 1 = 1 := by decide
  refine ⟨split_rules (· * ·) 1 Int.mul_assoc Int.mul_comm Int.mul_one absr absr_mult h1,
    (split_groups_iff (· * ·) 1 Int.mul_one Int.mul_assoc absr absr_mult h1).mpr absr_idem, fun h => ?_⟩
  have := h (-1) 1 (by decide)
  exact absr_loses.2.2 this

/-! ## H. Round 13: records are values, read from axiom 1

Read a meeting of two cells as axiom 1's combined pick of their collections: one from the first alone, one from the
second alone, or one of each with one of k kinds (`CategoryTheory.TheseK`). Then the record is a collection again,
its count is a value on the same dial, the empty collection is its one zero, and the record groups. What is left
assumed is that reading itself. -/
section RecordsFromCombine
open CategoryTheory CircleOp

variable {κ α β γ : Type}

/-- Regroup a pick from three collections: ((A with B) with C) to (A with (B with C)). A triple carries two kinds,
which swap places. -/
def combineGroupTo : TheseK κ (TheseK κ α β) γ → TheseK κ α (TheseK κ β γ)
  | .this (.this a) => .this a
  | .this (.that b) => .that (.this b)
  | .this (.both i a b) => .both i a (.this b)
  | .that c => .that (.that c)
  | .both j (.this a) c => .both j a (.that c)
  | .both j (.that b) c => .that (.both j b c)
  | .both j (.both i a b) c => .both i a (.both j b c)

/-- Regroup back: (A with (B with C)) to ((A with B) with C). -/
def combineGroupInv : TheseK κ α (TheseK κ β γ) → TheseK κ (TheseK κ α β) γ
  | .this a => .this (.this a)
  | .that (.this b) => .this (.that b)
  | .that (.that c) => .that c
  | .that (.both j b c) => .both j (.that b) c
  | .both i a (.this b) => .this (.both i a b)
  | .both j a (.that c) => .both j (.this a) c
  | .both i a (.both j b c) => .both j (.both i a b) c

/-- **Combined picks group, on every dial.** The record of (A with B) then C is the record of A with (B with C), up
to a one-to-one regrouping of picks: seven corners each side, a triple tagged by two kinds. -/
theorem combine_groups : Nonempty (Iso (TheseK κ (TheseK κ α β) γ) (TheseK κ α (TheseK κ β γ))) :=
  ⟨{ to := combineGroupTo
     inv := combineGroupInv
     left := by
       intro t; rcases t with (a | b | ⟨i, a, b⟩) | c | ⟨j, (a | b | ⟨i, a, b⟩), c⟩ <;> rfl
     right := by
       intro t; rcases t with a | (b | c | ⟨j, b, c⟩) | ⟨i, a, (b | c | ⟨j, b, c⟩)⟩ <;> rfl }⟩

/-- **The empty collection is a zero on the left**: combining nothing with B gives B back, one to one. -/
theorem combine_empty_left : Nonempty (Iso (TheseK κ Empty β) β) :=
  ⟨{ to := fun t => match t with
       | .this e => nomatch e
       | .that b => b
       | .both _ e _ => nomatch e
     inv := .that
     left := by intro t; rcases t with e | b | ⟨_, e, _⟩ <;> first | exact nomatch e | rfl
     right := fun _ => rfl }⟩

/-- **The empty collection is a zero on the right.** -/
theorem combine_empty_right : Nonempty (Iso (TheseK κ α Empty) α) :=
  ⟨{ to := fun t => match t with
       | .this a => a
       | .that e => nomatch e
       | .both _ _ e => nomatch e
     inv := .this
     left := by intro t; rcases t with a | e | ⟨_, _, e⟩ <;> first | exact nomatch e | rfl
     right := fun _ => rfl }⟩

/-- **One zero.** On counts, the combined pick's zero is unique: any z with z ◯[k] b = b for every b is 0, because
z = z ◯[k] 0. -/
theorem combine_zero_unique {R : Type} [Lean.Grind.CommSemiring R] (k z : R) (h : ∀ b, circK k z b = b) : z = 0 :=
  (circK_zero k z).symm.trans (h 0)

/-- **The record rules of section E hold for the combined pick**, with the placement the value itself: the zero
record is the zero, and moving either cell's zero by c moves the record's by c. -/
theorem combine_meets_record_rules {R : Type} [Lean.Grind.CommSemiring R] (k : R) :
    circK k 0 0 = 0 ∧ (∀ c a b, circK k (circK k c a) b = circK k c (circK k a b)) ∧
      ∀ d a b, circK k a (circK k d b) = circK k d (circK k a b) :=
  ⟨circK_zero k 0, circK_assoc k, fun d a b => by
    rw [← circK_assoc, circK_comm k a d, circK_assoc]⟩

/-- **Miss kept: pairs alone lose the zero.** A record of tagged pairs only (1c without 1b's side picks) is empty as
soon as one cell is: the empty cell wipes the record out instead of leaving it alone. -/
theorem pairs_only_empty_absorbs : Nonempty (Iso (κ × Empty × β) Empty) :=
  ⟨{ to := fun p => nomatch p.2.1
     inv := fun e => nomatch e
     left := fun p => nomatch p.2.1
     right := fun e => nomatch e }⟩

/-- **Miss kept, on counts**: with pairs alone, k·0·b, the empty cell is not a zero. -/
theorem pairs_only_no_zero (k : Int) : ¬ ∀ b : Int, k * 0 * b = b := fun h => by
  have h1 := h 1
  rw [Int.mul_zero, Int.zero_mul] at h1
  exact absurd h1 (by decide)

/-- **Sides alone are the combined pick with no kinds** (Dec 18, 2026). Axiom 1's other build, side picks alone
    (1b without 1c), is not a third reading of a meeting: it is the combined pick with no pair kinds, dial 0, so the
    three builds from axiom 1 come down to two, the combined pick (one zero) and the pairs alone or the kept pair
    (no zero, or two). Plain words: picking one item of either cell and never a pair is the combined pick when pairs
    come in no kinds. Formally: `TheseK Empty α β ≅ α ⊕ β`. Geometric reading: on dial 0 the slope 1 + 0·a is 1, so
    every value is a shift and meeting two shifts adds them. -/
theorem sides_only_is_dial_zero : Nonempty (Iso (TheseK Empty α β) (Sum α β)) :=
  ⟨{ to := fun t => match t with
       | .this a => .inl a
       | .that b => .inr b
       | .both e _ _ => nomatch e
     inv := fun s => match s with
       | .inl a => .this a
       | .inr b => .that b
     left := by intro t; rcases t with a | b | ⟨e, _, _⟩ <;> first | exact nomatch e | rfl
     right := by intro s; rcases s with a | b <;> rfl }⟩


/-! ## I. Round 13, cells with parts: the complex case

A complex value is a cell of two parts. Give every item of a cell a part, and let the counts be x : PA → R. The
combined pick's record has an item for each corner, so its parts are corners too: A's parts alone, B's parts alone,
and each pair of parts in one of k kinds. -/

variable {PA PB PC : Type} {R : Type} [Lean.Grind.CommSemiring R]

/-- The record of two cells with parts, read off the combined pick: a part of either cell alone keeps its count, and
a pair of parts (in any kind) counts x_p·y_q. -/
def partedRecord (x : PA → R) (y : PB → R) : TheseK κ PA PB → R
  | .this p => x p
  | .that q => y q
  | .both _ p q => x p * y q

/-- A cell seen through the lift 1 + k·x: one extra entry 1 for "nothing picked", and the cell's counts in each of
k kinds. -/
def liftParts (x : PA → R) : Option (κ × PA) → R
  | none => 1
  | some (_, p) => x p

/-- **The lifted record is the tensor product of the lifted cells**, entry by entry, along the split of the
categorified dial (`CategoryTheory.toPairK`, one to one): 1 + k·(the record) = (1 + k·x) ⊗ (1 + k·y). The four
products x_p·y_q are the record's pair corner. -/
theorem lifted_record_is_tensor (x : PA → R) (y : PB → R) (u : Option (κ × TheseK κ PA PB)) :
    liftParts (partedRecord x y) u = liftParts x (toPairK u).1 * liftParts y (toPairK u).2 := by
  rcases u with _ | ⟨i, p | q | ⟨j, p, q⟩⟩ <;> simp only [liftParts, partedRecord, toPairK] <;> constructive_ring

/-- **The empty cell leaves the other cell's parts alone**: meeting the zero cell, the record is B's parts and
nothing else. -/
theorem partedRecord_zero_left (y : PB → R) :
    (∀ q, partedRecord (κ := κ) (fun _ : PA => (0 : R)) y (.that q) = y q) ∧
      (∀ p, partedRecord (κ := κ) (fun _ : PA => (0 : R)) y (.this p) = 0) ∧
      ∀ i p q, partedRecord (κ := κ) (fun _ : PA => (0 : R)) y (.both i p q) = 0 := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ _ q => ?_⟩
  show 0 * y q = 0
  constructive_ring

/-- **Records of cells with parts group**: the record of (A with B) then C is the record of A with (B with C), part
by part, along the regrouping of picks. -/
theorem partedRecord_groups (x : PA → R) (y : PB → R) (z : PC → R) (t : TheseK κ (TheseK κ PA PB) PC) :
    partedRecord (partedRecord x y) z t = partedRecord x (partedRecord y z) (combineGroupTo t) := by
  rcases t with (p | q | ⟨i, p, q⟩) | r | ⟨j, (p | q | ⟨i, p, q⟩), r⟩ <;>
    simp only [partedRecord, combineGroupTo] <;> constructive_ring

end RecordsFromCombine

/-! ## J. Round 14, a record turns the way its cells do (Dec 18)

Axiom 7b's grouping is given by `combine_groups` and `partedRecord_groups`; the review's item 3 says its other job is
that a record turns the same way its cells do, the thing conjugation breaks (section E's `conj_not_idem`). With a
meeting defined as the combined pick (core result 2.13), the pick keeps each item as it is, so a turn of a cell turns
the record's corners that hold that cell's parts, the same turn. A complex cell has two parts, `false` the real one and
`true` the other; the turn by a + b·i sends (x₁, x₂) to (a·x₁ − b·x₂, b·x₁ + a·x₂). -/
section TurnsWithCells
open CategoryTheory
variable {κ PB : Type} {R : Type} [Lean.Grind.CommRing R]

/-- The turn of a two-part cell by a + b·i. Plain words: the cell's arrow is turned (and stretched) by the arrow
    (a, b). Formally: complex multiplication on the two parts. -/
def turnParts (a b : R) (x : Bool → R) : Bool → R
  | false => a * x false - b * x true
  | true => b * x false + a * x true

/-- The same turn applied to the first cell's index of a record: the corners holding the first cell's parts turn,
    the second cell's corners stay. -/
def turnFirst (a b : R) (r : TheseK κ Bool PB → R) : TheseK κ Bool PB → R
  | .this p => turnParts a b (fun p => r (.this p)) p
  | .that q => r (.that q)
  | .both i p q => turnParts a b (fun p => r (.both i p q)) p

/-- **A record turns the way its cells do** (round 14): turning the first cell by a + b·i and then meeting gives the
    record of the unturned cells turned the same way on the first cell's corners. The second cell is the same by
    symmetry of the pick. Geometric reading: rotate A's arrow and every square of the record that holds an A part
    rotates with it, by the same angle. -/
theorem record_turns_with_cell (a b : R) (x : Bool → R) (y : PB → R) (t : TheseK κ Bool PB) :
    partedRecord (turnParts a b x) y t = turnFirst a b (partedRecord x y) t := by
  rcases t with p | q | ⟨i, p, q⟩
  · cases p <;> rfl
  · rfl
  · cases p <;> simp only [partedRecord, turnFirst, turnParts] <;> constructive_ring

/-- **A record keeps each cell** (round 14): different cells leave different records, on either side, since the side
    corners hold the cells themselves. This is axiom 7c's "different values leave different marks" for the combined
    pick. -/
theorem partedRecord_keeps_left {PA : Type} (x x' : PA → R) (y : PB → R)
    (h : ∀ t : TheseK κ PA PB, partedRecord x y t = partedRecord x' y t) : x = x' :=
  funext fun p => h (.this p)

theorem partedRecord_keeps_right {PA : Type} (x : PA → R) (y y' : PB → R)
    (h : ∀ t : TheseK κ PA PB, partedRecord x y t = partedRecord x y' t) : y = y' :=
  funext fun q => h (.that q)

/-- The conjugate of a two-part cell: (x₁, x₂) ↦ (x₁, −x₂), the mirror across the real line. -/
def conjParts (x : Bool → R) : Bool → R
  | false => x false
  | true => -x true

/-- **Miss kept: a placement that conjugates turns the wrong way.** If a meeting placed the second cell as its
    conjugate (the record a·b̄), turning that cell by i would turn the record by −i: at the corner (real part of A,
    other part of B) the honest record reads 1 and the conjugating one reads −1, for A = B = 1. Picking items never
    changes them, so conjugation is not one of axiom 1's builds. -/
theorem conj_placement_turns_backwards :
    partedRecord (κ := Unit) (R := Int) (fun p => if p then 0 else 1) (turnParts 0 1 (fun p => if p then 0 else 1))
        (.both () false true) = 1 ∧
      partedRecord (κ := Unit) (R := Int) (fun p => if p then 0 else 1)
        (conjParts (turnParts 0 1 (fun p => if p then 0 else 1))) (.both () false true) = -1 := by
  constructor <;> rfl

end TurnsWithCells

/-! ## K. Round 15, meetings lose nothing (Dec 18)

Axiom 7c says different values leave different marks in a meeting's record. With a meeting defined as the combined
pick (core result 2.13), the record has a corner for each cell's parts alone, and the pick keeps each item as it is, so
the record holds both cells. Section F's correction (`four_flip`) found that the pair corner alone, the bare tensor
product, can't tell both cells from both flipped; the side corners can. -/
section LosesNothing
open CategoryTheory CircleOp
variable {κ PA PB : Type} {R : Type} [Lean.Grind.CommSemiring R]

/-- **A record keeps both cells** (round 15): two meetings with the same record had the same two cells. Plain words:
    the record's side corners are the cells themselves, so nothing about either cell is lost. Formally: the map
    (x, y) ↦ `partedRecord x y` is one to one. -/
theorem record_keeps_both (x x' : PA → R) (y y' : PB → R)
    (h : partedRecord (κ := κ) x y = partedRecord x' y') : x = x' ∧ y = y' :=
  ⟨funext fun p => congrFun h (.this p), funext fun q => congrFun h (.that q)⟩

/-- **The side corners see the flip** (round 15): for one-part cells x = y = 1 and their flips −1, −1, the pair corner
    reads 1 both times (section F's `four_flip`), but the side corner reads 1 and −1. Plain words: the bare product of
    two cells can't tell them from both flipped; the record of the pick can. -/
theorem record_tells_flip :
    partedRecord (κ := Unit) (R := Int) (fun _ : Unit => 1) (fun _ : Unit => 1) (.both () () ()) =
        partedRecord (κ := Unit) (R := Int) (fun _ : Unit => -1) (fun _ : Unit => -1) (.both () () ()) ∧
      partedRecord (κ := Unit) (R := Int) (fun _ : Unit => 1) (fun _ : Unit => 1) (.this ()) ≠
        partedRecord (κ := Unit) (R := Int) (fun _ : Unit => -1) (fun _ : Unit => -1) (.this ()) := by
  constructor
  · rfl
  · decide

/-- **The operation's own zero gives losing nothing** (round 15): in section G's rules the combined pick's placement is
    the value itself (`combine_meets_record_rules`), and meeting the zero leaves a value alone, a ∘ₖ 0 = a
    (`circK_zero`); by `zero_meets_iff` that one line is grouping together with a placement that loses nothing. Plain
    words: because nothing met with nothing changes nothing, meetings both group and keep every value. -/
theorem combine_loses_nothing (k : R) :
    (∀ a b c, circK k (circK k a b) c = circK k a (circK k b c)) ∧ ∀ a b : R, id a = id b → a = b :=
  (zero_meets_iff (circK k) 0 (circK_zero k) (circK_assoc k) id (circK k) (circK_zero k 0)
    (combine_meets_record_rules k).2.1 (combine_meets_record_rules k).2.2).1 (circK_zero k)

end LosesNothing

section CountLoses
open CircleOp
variable {R : Type} [Lean.Grind.CommRing R]

/-- **Bound: the value that absorbs everything.** On dial k, a value b with k·b = −1 swallows any value it meets:
    a ∘ₖ b = b. Plain words: the lift 1 + k·b is 0 there, and anything times 0 is 0. Formally: b is the absorbing
    element of the monoid (R, ∘ₖ). -/
theorem count_absorbs_at_minus_inverse (k a b : R) (h : k * b = -1) : circK k a b = b :=
  (Moves.yield_composition_with_absorbing_element_equal_absorbing_element
    (k := k) (w := b) (show 1 + k * b = 0 by rw [h]; constructive_ring) a).2

end CountLoses

/-- **Bound kept: the count can lose a cell.** On dial 1, meeting −1 leaves −1 whether the other cell was 0 or 1:
    the record's count, one number, lost the cell, while the record itself keeps it (`record_keeps_both`). Axiom 7c is
    about the record, not about its count. -/
theorem count_loses_at_absorbing : CircleOp.circK (1 : Int) 0 (-1) = CircleOp.circK (1 : Int) 1 (-1) ∧ (0 : Int) ≠ 1 := by
  constructor
  · rfl
  · decide

end OneJointZero
