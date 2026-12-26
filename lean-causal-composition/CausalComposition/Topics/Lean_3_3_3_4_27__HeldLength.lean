/-
  3.3.3.4.27 What holds an arrow's length?
  =========================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_27__held-length/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A clock drawn as an arrow is a hand on a face: its length never changes. Here a hand is a whole-number arrow of length five, and there are twelve of them, a face with twelve marks.

  1. `length_held_if_and_only_if_columns_at_right_angles`: a step writes a rest and fixed shares of any finite number of hands. The total of its squares is the same whatever the hands show exactly when all that it writes stands at right angles: the rest to every column, every two columns to each other, and the two columns of one hand equally long.
  2. `one_hand_at_most_is_read_when_order_hidden_and_length_held`: a step that writes one arrow, hides its order from a far step that adds weighted pages, and holds the arrow's length reads one hand at most. A plane has no room for a second.
  3. Relativity's job, `length_of_pulled_hand_not_held`: clocks that go on as they went and pull on each other, by any pull with a zero of its own and a hidden order, can't be hands.
  4. Quantum theory's job, `tick_of_strand_holds_total_and_length_of_no_cell`: a strand's tick holds the total of the squares over all cells, and the length in none of them.
  5. The way round, `pull_on_dial_is_rest_and_whole_marks_for_each_mark`: a hand kept as a mark on a dial has its length for free. Then a pull that hides its order from a far clock that coasts goes in whole marks for each mark of the gap.
-/
import CausalComposition.Topics.Lean_3_3_3_4_23__SinePullOnArrows
import CausalComposition.Topics.Lean_3_3_3_4_24__FarStepAndRest
import CausalComposition.Topics.Lean_3_3_3_4_26__TotalOfClocks

namespace HeldLength

open SinePullOnArrows (Reading)
open HiddenOrderForcesAdding AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts WhyOnlyTheRecord TheTickMixesArrows HandsOnALine FarStepAndRest TotalOfClocks

variable {ι κ C : Type}

/-! ## 1. Hands on a face, and the total of a step's squares -/

/-- **Hands on a face.** Every arrow of the page has length five. Twelve whole-number arrows do: a face with twelve marks. -/
def OnFace (w : ι × Bool → Int) : Prop := ∀ i, w (i, false) * w (i, false) + w (i, true) * w (i, true) = 25

section Totals
variable [Entries κ]

/-- Two lists of entries, multiplied place by place and added up. -/
def crossTotal (u v : κ → Int) : Int := total fun k => u k * v k

theorem crossTotal_comm (u v : κ → Int) : crossTotal u v = crossTotal v u := total_congr fun _ => Int.mul_comm ..

theorem crossTotal_add (u v w : κ → Int) : crossTotal (fun k => u k + v k) w = crossTotal u w + crossTotal v w :=
  (total_congr fun _ => Int.add_mul ..).trans (total_add _ _)

theorem crossTotal_mul_left (c : Int) (u w : κ → Int) : crossTotal (fun k => c * u k) w = c * crossTotal u w :=
  (total_congr fun _ => Int.mul_assoc ..).trans (total_times _ _)

theorem crossTotal_add_add (u v : κ → Int) : crossTotal (fun k => u k + v k) (fun k => u k + v k) = crossTotal u u + 2 * crossTotal u v + crossTotal v v := by
  rw [crossTotal_add, crossTotal_comm u, crossTotal_comm v, crossTotal_add, crossTotal_add, crossTotal_comm v u]; constructive_ring

/-- The total of a step's squares is the same whatever the hands show. -/
def LengthHeld (f : (ι × Bool → Int) → κ → Int) : Prop := ∀ w w', OnFace w → OnFace w' → crossTotal (f w) (f w) = crossTotal (f w') (f w')

end Totals

/-- The page w with another hand at i. -/
def withHand [DecidableEq ι] (w : ι × Bool → Int) (i : ι) (z : Bool → Int) : ι × Bool → Int := fun x => if x.1 = i then z x.2 else w x

/-- What the hand z at i adds to each entry. -/
def handShare (share : κ → ι × Bool → Int) (i : ι) (z : Bool → Int) : κ → Int := fun k => share k (i, false) * z false + share k (i, true) * z true

section Step
variable [Entries ι] [DecidableEq ι]

/-- A step that writes a rest plus fixed shares of what it reads. -/
def restAndShares (rest : κ → Int) (share : κ → ι × Bool → Int) (w : ι × Bool → Int) : κ → Int := fun k => rest k + total fun x => share k x * w x

theorem restAndShares_withHand (rest : κ → Int) (share : κ → ι × Bool → Int) (w : ι × Bool → Int) (i : ι) (z : Bool → Int) :
    restAndShares rest share (withHand w i z) = fun k => restAndShares rest share (withHand w i fun _ => 0) k + handShare share i z k := funext fun k => by
  have split : ∀ x, share k x * withHand w i z x = share k x * withHand w i (fun _ => 0) x + (z false * (share k x * unit (i, false) x) + z true * (share k x * unit (i, true) x)) := fun (j, part) => by
    unfold withHand
    by_cases e : j = i
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl]
      cases part
      · rw [show unit (j, false) (j, false) = 1 from ite_eq_left rfl, show unit (j, true) (j, false) = 0 from ite_eq_right fun h => Bool.noConfusion (congrArg Prod.snd h)]; show share k (j, false) * z false = share k (j, false) * 0 + _; constructive_ring
      · rw [show unit (j, true) (j, true) = 1 from ite_eq_left rfl, show unit (j, false) (j, true) = 0 from ite_eq_right fun h => Bool.noConfusion (congrArg Prod.snd h)]; show share k (j, true) * z true = share k (j, true) * 0 + _; constructive_ring
    · rw [ite_eq_right e, ite_eq_right e, show unit (i, false) (j, part) = 0 from ite_eq_right fun h => e (congrArg Prod.fst h), show unit (i, true) (j, part) = 0 from ite_eq_right fun h => e (congrArg Prod.fst h)]; constructive_ring
  show rest k + total _ = rest k + total _ + _
  rw [total_congr split, total_add, total_add, total_times, total_times, total_unit, total_unit]
  unfold handShare; constructive_ring

omit [Entries ι] in
theorem onFace_withHand {w : ι × Bool → Int} (face : OnFace w) (i : ι) {z : Bool → Int} (on_face : z false * z false + z true * z true = 25) : OnFace (withHand w i z) := fun j => by
  unfold withHand
  by_cases e : j = i
  · simp only [ite_eq_left e]; exact on_face
  · simp only [ite_eq_right e]; exact face j

variable [Entries κ]

/-- Half of what holding a length says about one hand: it stands at right angles to everything else that is written. -/
theorem crossTotal_restAndShares_withHand_eq_zero {rest : κ → Int} {share : κ → ι × Bool → Int} (held : LengthHeld (restAndShares rest share)) {w : ι × Bool → Int} (face : OnFace w) (i : ι) {z : Bool → Int} (on_face : z false * z false + z true * z true = 25) :
    crossTotal (restAndShares rest share (withHand w i fun _ => 0)) (handShare share i z) = 0 := by
  have turned : handShare share i (fun b => -1 * z b) = fun k => -1 * handShare share i z k := funext fun k => by show share k (i, false) * (-1 * z false) + share k (i, true) * (-1 * z true) = -1 * (share k (i, false) * z false + share k (i, true) * z true); constructive_ring
  have same := held _ _ (onFace_withHand face i on_face) (onFace_withHand face i (z := fun b => -1 * z b) (by rw [← on_face]; constructive_ring))
  rw [restAndShares_withHand, restAndShares_withHand _ _ _ _ fun b => -1 * z b, turned, crossTotal_add_add, crossTotal_add_add, crossTotal_mul_left, crossTotal_comm _ fun k => -1 * _, crossTotal_comm (handShare share i z) fun k => -1 * _, crossTotal_mul_left, crossTotal_mul_left, crossTotal_comm (handShare share i z) (restAndShares _ _ _)] at same
  constructive_linarith

omit [DecidableEq ι] [Entries κ] in
/-- Turn every hand round, and all but the rest turns with them. -/
theorem restAndShares_neg_mul (rest : κ → Int) (share : κ → ι × Bool → Int) (w : ι × Bool → Int) : restAndShares rest share (fun x => -1 * w x) = fun k => 2 * rest k + -1 * restAndShares rest share w k := funext fun k => by
  show rest k + total _ = 2 * rest k + -1 * (rest k + total _)
  rw [show (fun x => share k x * (-1 * w x)) = fun x => -1 * (share k x * w x) from funext fun x => by constructive_ring, total_times]; constructive_ring

/-- What two different hands add to the entries stands at right angles. -/
theorem crossTotal_handShare_handShare_eq_zero {rest : κ → Int} {share : κ → ι × Bool → Int} (held : LengthHeld (restAndShares rest share)) {w : ι × Bool → Int} (face : OnFace w) {i j : ι} (apart : i ≠ j) {z y : Bool → Int} (on_face : z false * z false + z true * z true = 25) (other_on_face : y false * y false + y true * y true = 25) :
    crossTotal (handShare share j y) (handShare share i z) = 0 := by
  have swapped : ∀ v, withHand (withHand w j v) i (fun _ => 0) = withHand (withHand w i fun _ => 0) j v := fun v => funext fun (l, part) => by
    unfold withHand
    by_cases e : l = i
    · rw [ite_eq_left e, ite_eq_right fun h => apart (e.symm.trans h), ite_eq_left e]
    · rw [ite_eq_right e]
      by_cases h : l = j
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right e]
  have at_angle : ∀ v : Bool → Int, v false * v false + v true * v true = 25 → crossTotal (restAndShares rest share (withHand (withHand w i fun _ => 0) j fun _ => 0)) (handShare share i z) + crossTotal (handShare share j v) (handShare share i z) = 0 := fun v on => by
    rw [← crossTotal_add, ← restAndShares_withHand, ← swapped]; exact crossTotal_restAndShares_withHand_eq_zero held (onFace_withHand face j on) i on_face
  have turned : handShare share j (fun b => -1 * y b) = fun k => -1 * handShare share j y k := funext fun k => by show share k (j, false) * (-1 * y false) + share k (j, true) * (-1 * y true) = -1 * (share k (j, false) * y false + share k (j, true) * y true); constructive_ring
  have one := at_angle y other_on_face
  have two := at_angle (fun b => -1 * y b) (by rw [← other_on_face]; constructive_ring)
  rw [turned, crossTotal_mul_left] at two
  constructive_linarith

/-- The rest stands at right angles to what any hand adds. -/
theorem crossTotal_handShare_eq_zero {rest : κ → Int} {share : κ → ι × Bool → Int} (held : LengthHeld (restAndShares rest share)) {w : ι × Bool → Int} (face : OnFace w) (i : ι) {z : Bool → Int} (on_face : z false * z false + z true * z true = 25) : crossTotal rest (handShare share i z) = 0 := by
  have one := crossTotal_restAndShares_withHand_eq_zero held face i on_face
  have two := crossTotal_restAndShares_withHand_eq_zero held (w := fun x => -1 * w x) (fun j => by rw [← face j]; show -1 * w (j, false) * (-1 * w (j, false)) + -1 * w (j, true) * (-1 * w (j, true)) = _; constructive_ring) i on_face
  have turned : withHand (fun x => -1 * w x) i (fun _ => 0) = fun x => -1 * withHand w i (fun _ => 0) x := funext fun x => by
    unfold withHand; by_cases e : x.1 = i
    · rw [ite_eq_left e, ite_eq_left e]; rfl
    · rw [ite_eq_right e, ite_eq_right e]
  rw [turned, restAndShares_neg_mul, crossTotal_add, crossTotal_mul_left, crossTotal_mul_left] at two
  constructive_linarith

/-- What a hand adds has one length, whatever the hand shows. -/
theorem crossTotal_handShare_eq {rest : κ → Int} {share : κ → ι × Bool → Int} (held : LengthHeld (restAndShares rest share)) {w : ι × Bool → Int} (face : OnFace w) (i : ι) {z y : Bool → Int} (on_face : z false * z false + z true * z true = 25) (other_on_face : y false * y false + y true * y true = 25) :
    crossTotal (handShare share i z) (handShare share i z) = crossTotal (handShare share i y) (handShare share i y) := by
  have same := held _ _ (onFace_withHand face i on_face) (onFace_withHand face i other_on_face)
  rw [restAndShares_withHand, restAndShares_withHand _ _ _ _ y, crossTotal_add_add, crossTotal_add_add, crossTotal_restAndShares_withHand_eq_zero held face i on_face, crossTotal_restAndShares_withHand_eq_zero held face i other_on_face] at same
  constructive_linarith

/-- The hand of length five along one of the two parts. -/
def handAlong (part : Bool) : Bool → Int := fun b => if b = part then 5 else 0

theorem handAlong_mul_add_mul_eq : ∀ part, handAlong part false * handAlong part false + handAlong part true * handAlong part true = 25 := by decide

omit [Entries ι] [DecidableEq ι] [Entries κ] in
theorem handShare_handAlong (share : κ → ι × Bool → Int) (i : ι) (part : Bool) : handShare share i (handAlong part) = fun k => 5 * share k (i, part) := funext fun k => by
  cases part
  · show share k (i, false) * 5 + share k (i, true) * 0 = _; constructive_ring
  · show share k (i, false) * 0 + share k (i, true) * 5 = _; constructive_ring

omit [DecidableEq ι] in
theorem crossTotal_total_mul (share : κ → ι × Bool → Int) (w : ι × Bool → Int) (v : κ → Int) : crossTotal (fun k => total fun x => share k x * w x) v = total fun x => w x * crossTotal (fun k => share k x) v := by
  show (total fun k => (total fun x => share k x * w x) * v k) = _
  rw [show (fun k => (total fun x => share k x * w x) * v k) = fun k => total fun x => w x * (share k x * v k) from funext fun k => (Int.mul_comm _ _).trans ((total_times _ _).symm.trans (total_congr fun x => by constructive_ring)), total_swap]
  exact total_congr fun x => total_times _ _

/-- **When the total of the squares is held.** Plain words: a step writes a rest and fixed shares of what it reads. The total of its squares is the same whatever the hands show exactly when nothing it writes leans on anything else: the rest is at right angles to every column of the table, every two columns are at right angles, and the two columns that belong to one hand are equally long.

*Shape:* the squares of a sum are the squares of its parts only when the parts stand at right angles. Turning one hand right round changes nothing in the total, so whatever that hand adds is at right angles to all the rest. -/
theorem length_held_if_and_only_if_columns_at_right_angles (rest : κ → Int) (share : κ → ι × Bool → Int) :
    LengthHeld (restAndShares rest share) ↔ (∀ x, crossTotal rest (fun k => share k x) = 0) ∧ (∀ x y, x ≠ y → crossTotal (fun k => share k x) (fun k => share k y) = 0) ∧ ∀ i, crossTotal (fun k => share k (i, false)) (fun k => share k (i, false)) = crossTotal (fun k => share k (i, true)) fun k => share k (i, true) := by
  constructor
  · intro held
    let w : ι × Bool → Int := fun x => handAlong false x.2
    have face : OnFace w := fun _ => rfl
    have even : ∀ i, crossTotal (fun k => share k (i, false)) (fun k => share k (i, false)) = crossTotal (fun k => share k (i, true)) fun k => share k (i, true) := fun i => by
      have h := crossTotal_handShare_eq held face i (handAlong_mul_add_mul_eq false) (handAlong_mul_add_mul_eq true)
      rw [handShare_handAlong, handShare_handAlong, crossTotal_mul_left, crossTotal_comm, crossTotal_mul_left, crossTotal_mul_left, crossTotal_comm (fun k => share k (i, true)) fun k => 5 * _, crossTotal_mul_left] at h
      constructive_linarith
    refine ⟨fun (i, part) => ?_, fun (i, part) (j, other) apart => ?_, even⟩
    · have h := crossTotal_handShare_eq_zero held face i (handAlong_mul_add_mul_eq part)
      rw [handShare_handAlong, crossTotal_comm, crossTotal_mul_left, crossTotal_comm] at h
      constructive_linarith
    · by_cases e : i = j
      · subst e
        have h := crossTotal_handShare_eq held face i (z := fun b => if b then 4 else 3) (by decide) (handAlong_mul_add_mul_eq false)
        rw [handShare_handAlong, show handShare share i (fun b => if b then 4 else 3) = fun k => 3 * share k (i, false) + 4 * share k (i, true) from funext fun k => by show share k (i, false) * 3 + share k (i, true) * 4 = _; constructive_ring, crossTotal_add_add, crossTotal_mul_left, crossTotal_mul_left, crossTotal_mul_left, crossTotal_mul_left, crossTotal_comm (fun k => share k (i, false)) fun k => 3 * _, crossTotal_comm (fun k => share k (i, false)) fun k => 4 * _, crossTotal_comm (fun k => share k (i, true)) fun k => 4 * _, crossTotal_comm (fun k => share k (i, false)) fun k => 5 * _, crossTotal_mul_left, crossTotal_mul_left, crossTotal_mul_left, crossTotal_mul_left, ← even i, crossTotal_comm (fun k => share k (i, true)) fun k => share k (i, false)] at h
        have zero : crossTotal (fun k => share k (i, false)) (fun k => share k (i, true)) = 0 := by constructive_linarith
        cases part <;> cases other
        · exact absurd rfl apart
        · exact zero
        · rw [crossTotal_comm]; exact zero
        · exact absurd rfl apart
      · have h := crossTotal_handShare_handShare_eq_zero held face (fun h => e h.symm) (handAlong_mul_add_mul_eq other) (handAlong_mul_add_mul_eq part)
        rw [handShare_handAlong, handShare_handAlong, crossTotal_mul_left, crossTotal_comm, crossTotal_mul_left, crossTotal_comm] at h
        constructive_linarith
  · intro ⟨from_rest, at_angles, even⟩ w w' face face'
    have squares : ∀ w, OnFace w → crossTotal (restAndShares rest share w) (restAndShares rest share w) = crossTotal rest rest + total fun i => 25 * crossTotal (fun k => share k (i, false)) fun k => share k (i, false) := fun w face => by
      have none : (total fun x => w x * crossTotal (fun k => share k x) rest) = 0 := (total_congr fun x => by rw [crossTotal_comm, from_rest, Int.mul_zero]).trans total_zero
      have own : ∀ x, crossTotal (fun k => share k x) (fun k => total fun y => share k y * w y) = crossTotal (fun k => share k x) (fun k => share k x) * w x := fun x => by
        rw [crossTotal_comm, crossTotal_total_mul, ← total_unit (fun y => crossTotal (fun k => share k y) (fun k => share k y) * w y) x]
        refine total_congr fun y => ?_
        by_cases e : y = x
        · rw [e, show unit x x = 1 from ite_eq_left rfl]; constructive_ring
        · rw [at_angles y x e, show unit x y = 0 from ite_eq_right e, Int.mul_zero, Int.mul_zero]
      show crossTotal (fun k => rest k + total fun x => share k x * w x) (fun k => rest k + total fun x => share k x * w x) = _
      rw [crossTotal_add_add, crossTotal_comm rest fun k => total _, crossTotal_total_mul, crossTotal_total_mul, none, Int.mul_zero, Int.add_zero]
      refine congrArg _ ((total_congr fun x => by rw [own]).trans ((total_pair _).trans (total_congr fun i => ?_)))
      rw [total_two, ← even i, ← face i]; constructive_ring
    rw [squares w face, squares w' face']

/-! ## 2. One arrow: one hand is read -/

omit [Entries ι] [DecidableEq ι] in
/-- Two arrows at right angles and equally long leave no room for a third: what stands at right angles to both is nought. -/
theorem eq_zero_of_crossTotal_eq_zero {v p q : Bool → Int} (first : crossTotal v p = 0) (second : crossTotal v q = 0) (square : crossTotal p q = 0) (even : crossTotal p p = crossTotal q q) {b : Bool} (live : p b ≠ 0) (part : Bool) : v part = 0 := by
  unfold crossTotal at first second square even
  rw [total_two] at first second square
  rw [total_two, total_two] at even
  -- the area the two arrows span, squared, is their length to the fourth power
  let area := p false * q true - p true * q false
  have spans : area * area = (p false * p false + p true * p true) * (p false * p false + p true * p true) := by
    have h : area * area = (p false * p false + p true * p true) * (q false * q false + q true * q true) - (p false * q false + p true * q true) * (p false * q false + p true * q true) := by show (p false * q true - p true * q false) * (p false * q true - p true * q false) = _; constructive_ring
    rw [h, square, ← even]; constructive_ring
  have long : p false * p false + p true * p true ≠ 0 := fun none => by
    have a := CircleOp.JetFields.sq_nonneg_int (p false)
    have c := CircleOp.JetFields.sq_nonneg_int (p true)
    cases b
    · exact live ((Int.mul_eq_zero.1 (show p false * p false = 0 from Int.le_antisymm (by constructive_linarith) a)).elim id id)
    · exact live ((Int.mul_eq_zero.1 (show p true * p true = 0 from Int.le_antisymm (by constructive_linarith) c)).elim id id)
  have area_nonzero : area ≠ 0 := fun none => by
    rw [none] at spans; exact Int.mul_ne_zero long long (spans.symm.trans (Int.zero_mul 0))
  cases part
  · refine (Int.mul_eq_zero.1 (show v false * area = 0 from ?_)).resolve_right area_nonzero
    calc v false * area = q true * (v false * p false + v true * p true) - p true * (v false * q false + v true * q true) := by show v false * (p false * q true - p true * q false) = _; constructive_ring
      _ = 0 := by rw [first, second]; constructive_ring
  · refine (Int.mul_eq_zero.1 (show v true * area = 0 from ?_)).resolve_right area_nonzero
    calc v true * area = p false * (v false * q false + v true * q true) - q false * (v false * p false + v true * p true) := by show v true * (p false * q true - p true * q false) = _; constructive_ring
      _ = 0 := by rw [first, second]; constructive_ring

omit [Entries κ] in
/-- If one hand is read, nothing else is written. -/
theorem eq_zero_and_share_eq_zero_of_lengthHeld {rest : Bool → Int} {share : Bool → ι × Bool → Int} (held : LengthHeld (restAndShares rest share)) {i : ι} {b c : Bool} (read : share b (i, c) ≠ 0) :
    (∀ part, rest part = 0) ∧ ∀ x : ι × Bool, x.1 ≠ i → ∀ part, share part x = 0 := by
  have ⟨from_rest, at_angles, even⟩ := (length_held_if_and_only_if_columns_at_right_angles rest share).1 held
  have square : crossTotal (fun k => share k (i, false)) (fun k => share k (i, true)) = 0 := at_angles _ _ fun h => Bool.noConfusion (congrArg Prod.snd h)
  cases c
  · exact ⟨fun part => eq_zero_of_crossTotal_eq_zero (from_rest _) (from_rest _) square (even i) read part,
      fun x other part => eq_zero_of_crossTotal_eq_zero (v := fun k => share k x) (at_angles _ _ fun h => other (congrArg Prod.fst h)) (at_angles _ _ fun h => other (congrArg Prod.fst h)) square (even i) read part⟩
  · rw [crossTotal_comm] at square
    exact ⟨fun part => eq_zero_of_crossTotal_eq_zero (from_rest _) (from_rest _) square (even i).symm read part,
      fun x other part => eq_zero_of_crossTotal_eq_zero (v := fun k => share k x) (at_angles _ _ fun h => other (congrArg Prod.fst h)) (at_angles _ _ fun h => other (congrArg Prod.fst h)) square (even i).symm read part⟩

/-- The step doesn't read the hand at i: another hand there writes the same. -/
def DoesNotRead (f : (ι × Bool → Int) → κ → Int) (i : ι) : Prop := ∀ w w', (∀ x : ι × Bool, x.1 ≠ i → w x = w' x) → f w = f w'

/-- The step reads the hand at i and nothing else: whatever the others show, it writes the same. -/
def ReadsOnly (f : (ι × Bool → Int) → κ → Int) (i : ι) : Prop := ∀ w w', (∀ part, w (i, part) = w' (i, part)) → f w = f w'

omit [Entries κ] in
/-- A step that hides its order writes a rest and shares. -/
theorem eq_restAndShares_of_tradesWithFarRow {α : Type} [Entries α] [DecidableEq α] {weight : α → Int} {a b : α} (apart : a ≠ b) (first_counts : weight a ≠ 0) (second_counts : weight b ≠ 0) {f : (ι × Bool → Int) → κ → Int} (hidden : ∀ k, TradesWithFarRow weight fun w => f w k) :
    f = restAndShares (f fun _ => 0) fun k x => f (unit x) k - f (fun _ => 0) k :=
  funext fun w => funext fun k => ((trades_with_far_row_if_and_only_if_rest_and_shares apart first_counts second_counts _).1 (hidden k)).2 w

omit [Entries κ] in
/-- **An arrow whose length is held reads one hand at most.** Plain words: write one new arrow from any number of hands, by a step that nobody can put before or after a step far away. If the new arrow has one length whatever the hands show, then for each hand the step either takes no notice of it, or takes notice of nothing else. A step that feels a neighbour as well as itself lets the length go.

*Shape:* what two hands add to the new arrow would have to stand at right angles whatever the hands show. One hand, turned all the way round, already points everywhere in the plane, so there is no direction left for a second. -/
theorem one_hand_at_most_is_read_when_order_hidden_and_length_held {α : Type} [Entries α] [DecidableEq α] {weight : α → Int} {a b : α} (apart : a ≠ b) (first_counts : weight a ≠ 0) (second_counts : weight b ≠ 0) {f : (ι × Bool → Int) → Bool → Int} (hidden : ∀ part, TradesWithFarRow weight fun w => f w part) (held : LengthHeld f)
    (i : ι) : DoesNotRead f i ∨ ReadsOnly f i := by
  have line := eq_restAndShares_of_tradesWithFarRow apart first_counts second_counts hidden
  let share : Bool → ι × Bool → Int := fun k x => f (unit x) k - f (fun _ => 0) k
  -- a hand with no share isn't read
  have same_shares : ∀ w w', (∀ x, (∀ part, share part x = 0) ∨ w x = w' x) → f w = f w' := fun w w' same => by
    rw [line]; refine funext fun k => congrArg (f (fun _ => 0) k + ·) (total_congr fun x => ?_)
    show share k x * w x = share k x * w' x
    rcases same x with none | e
    · rw [none, Int.zero_mul, Int.zero_mul]
    · rw [e]
  by_cases none : ∀ part c, share part (i, c) = 0
  · exact .inl fun w w' same => same_shares w w' fun (j, c) => by
      by_cases e : j = i
      · exact .inl fun part => by rw [e]; exact none part c
      · exact .inr (same (j, c) e)
  · have found : ∃ b c, share b (i, c) ≠ 0 := by
      by_cases p : share false (i, false) = 0
      · by_cases q : share false (i, true) = 0
        · by_cases r : share true (i, false) = 0
          · by_cases s : share true (i, true) = 0
            · exact absurd (fun part c => by cases part <;> cases c <;> assumption) none
            · exact ⟨_, _, s⟩
          · exact ⟨_, _, r⟩
        · exact ⟨_, _, q⟩
      · exact ⟨_, _, p⟩
    have ⟨_, _, read⟩ := found
    refine .inr fun w w' same => same_shares w w' fun (j, c) => ?_
    by_cases e : j = i
    · exact .inr (by rw [e]; exact same c)
    · exact .inl ((eq_zero_and_share_eq_zero_of_lengthHeld (line ▸ held) read).2 (j, c) e)

end Step

/-! ## 3. Clocks that pull -/

section Clocks
variable [Entries ι] [DecidableEq ι]

deriving instance DecidableEq for Reading

omit [DecidableEq ι] in
instance : Entries (Reading ι) where
  list := .before :: .now :: Entries.list.map .beside
  once := by
    refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_, List.pairwise_map.2 (Entries.once.imp fun h e => h (Reading.beside.inj e))⟩⟩
    · cases List.mem_cons.1 h with
      | inl e => cases e
      | inr h => obtain ⟨_, _, e⟩ := List.mem_map.1 h; cases e
    · obtain ⟨_, _, e⟩ := List.mem_map.1 h; cases e
  all
    | .before => List.mem_cons_self ..
    | .now => List.mem_cons_of_mem _ (List.mem_cons_self ..)
    | .beside i => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (Entries.all i)))

/-- A clock drawn as an arrow, one tick on: it goes on as it went, and the pull is added. Everything is grown by q, so that strengths may be fractions. It reads what it showed before, what it shows now, and its neighbours. -/
def pulledHand (q : Int) (pull : (Reading ι × Bool → Int) → Bool → Int) (w : Reading ι × Bool → Int) : Bool → Int := fun part => q * (2 * w (.now, part) - w (.before, part)) + pull w part

/-- **Clocks that pull on each other can't be hands.** Plain words: a clock drawn as an arrow goes on as it went, and the pull is added. The pull may be any rule at all, as long as it hides its order, has a zero of its own (move all the arrows alike and nothing changes) and doesn't ask what the clock showed before. Then the arrow's length isn't held, at any strength, with any number of neighbours, and with no pull at all.

*Shape:* going on means reading two arrows, now and before. The step reads *before*, so it could read nothing else, and then it would stand still when all the others move alike. But it goes on. -/
theorem length_of_pulled_hand_not_held {q : Int} (grows : q ≠ 0) {pull : (Reading ι × Bool → Int) → Bool → Int} {α : Type} [Entries α] [DecidableEq α] {weight : α → Int} {a b : α} (apart : a ≠ b) (first_counts : weight a ≠ 0) (second_counts : weight b ≠ 0)
    (hidden : ∀ part, TradesWithFarRow weight fun w => pull w part) (own_zero : ∀ (shift : Bool → Int) w, pull (fun x => shift x.2 + w x) = pull w) (not_before : DoesNotRead pull .before) : ¬ LengthHeld (pulledHand q pull) := fun held => by
  have all_hidden : ∀ part, TradesWithFarRow weight fun w => pulledHand q pull w part := fun part T => by
    show q * (2 * (total fun c => weight c * T c (.now, part)) - total fun c => weight c * T c (.before, part)) + pull _ part = total fun c => weight c * (q * (2 * T c (.now, part) - T c (.before, part)) + pull (T c) part)
    rw [show pull (fun i => total fun c => weight c * T c i) part = _ from hidden part T, show (fun c => weight c * (q * (2 * T c (.now, part) - T c (.before, part)) + pull (T c) part)) = fun c => (q * 2) * (weight c * T c (.now, part)) + ((-q) * (weight c * T c (.before, part)) + weight c * pull (T c) part) from funext fun c => by constructive_ring, total_add, total_add, total_times, total_times]
    constructive_ring
  rcases one_hand_at_most_is_read_when_order_hidden_and_length_held apart first_counts second_counts all_hidden held .before with unread | only
  · -- what it showed before is read
    have same := congrFun (unread (unit (Reading.before, false)) (fun _ => 0) fun x other => ite_eq_right fun h => other (congrArg Prod.fst h)) false
    have pulled := congrFun (not_before (unit (Reading.before, false)) (fun _ => 0) fun x other => ite_eq_right fun h => other (congrArg Prod.fst h)) false
    have shown : q * (2 * 0 - 1) + pull (unit (Reading.before, false)) false = q * (2 * 0 - 0) + pull (fun _ => 0) false := same
    rw [pulled] at shown
    exact grows (by constructive_linarith)
  · -- and with all the others moved alike, the clock goes on
    let page : Reading ι × Bool → Int := fun x => if x.1 = .before then 0 else 1
    have moved : pull page = pull fun _ => 0 := (not_before page (fun _ => 1 + 0) fun x other => ite_eq_right other).trans (own_zero (fun _ => 1) fun _ => 0)
    have shown : q * (2 * 1 - 0) + pull page false = q * (2 * 0 - 0) + pull (fun _ => 0) false := congrFun (only page (fun _ => 0) fun _ => rfl) false
    rw [moved] at shown
    exact grows (by constructive_linarith)

end Clocks

/-! ## 4. The tick of a strand -/

section Strand
variable [Entries C] [DecidableEq C]

/-- **A strand's tick holds the total, and no cell's length.** Plain words: the tick of 3.3.3.4.19 lets each cell read itself and the next one. It keeps the total of the squares over all the cells, whatever the cells show. It keeps the length of no single cell's arrow, wherever the next cell is another one.

*Shape:* over the whole record the columns of the tick stand at right angles, and there are as many directions as columns, so all of them fit. In one cell there are only two directions, and one hand fills them. -/
theorem tick_of_strand_holds_total_and_length_of_no_cell (o : Row C) {k m : Int} (stays : k ≠ 0) (goes : m ≠ 0) (some : 0 < m * m + k * k) :
    LengthHeld (onArrows (lineTable o k m)) ∧ ∀ j, o.next j ≠ j → ¬ LengthHeld fun w part => onArrows (lineTable o k m) w (j, part) := by
  constructor
  · have turned := line_turns o some
    have columns : ∀ x y, crossTotal (fun z => lineTable o k m z x) (fun z => lineTable o k m z y) = ((m * m + k * k) * (m * m + k * k)) * still x y := fun x y => congrFun (congrFun turned.columns x) y
    have none : (total fun _ : C × Bool => (0 : Int)) = 0 := total_zero
    have as_shares : onArrows (lineTable o k m) = restAndShares (fun _ => 0) (lineTable o k m) := funext fun w => funext fun x => (Int.zero_add _).symm
    rw [as_shares]
    refine (length_held_if_and_only_if_columns_at_right_angles _ _).2 ⟨fun x => (total_congr fun z => Int.zero_mul _).trans none, fun x y other => ?_, fun i => ?_⟩
    · rw [columns, show (still x y : Int) = 0 from ite_eq_right other, Int.mul_zero]
    · rw [columns, columns, show (still (i, false) (i, false) : Int) = 1 from ite_eq_left rfl, show (still (i, true) (i, true) : Int) = 1 from ite_eq_left rfl]
  · intro j moves held
    have hidden : ∀ part, TradesWithFarRow coastingWeights fun w => onArrows (lineTable o k m) w (j, part) := fun part =>
      (trades_with_far_row_if_and_only_if_rest_and_shares (a := false) (b := true) (by decide) (by decide) (by decide) _).2 ⟨by
        rw [show onArrows (lineTable o k m) (fun _ => 0) (j, part) = 0 from (total_congr fun _ => Int.mul_zero _).trans total_zero, Int.mul_zero], fun w => by
        rw [show onArrows (lineTable o k m) (fun _ => 0) (j, part) = 0 from (total_congr fun _ => Int.mul_zero _).trans total_zero, Int.zero_add]
        exact total_congr fun x => by rw [show onArrows (lineTable o k m) (unit x) (j, part) = lineTable o k m (j, part) x from total_unit (A := (OnRing C).Ways) (fun z => lineTable o k m (j, part) z) x, Int.sub_zero]⟩
    have entry : ∀ x y, lineTable o k m x y = onArrows (lineTable o k m) (unit y) x := fun x y => (total_unit (A := (OnRing C).Ways) (fun z => lineTable o k m x z) y).symm
    have at_part : ∀ i l : C, unit (i, false) (l, false) = unit i l := fun i l => by rw [← unit_pair i false (l, false)]; exact Int.mul_one _
    have at_other : ∀ i l : C, unit (i, false) (l, true) = 0 := fun i l => by rw [← unit_pair i false (l, true)]; exact Int.mul_zero _
    have here : lineTable o k m (j, false) (j, false) = k * k := by
      rw [entry, (line_table_is_the_tick o k m _ j).1, at_part, at_part, at_other, at_other, show unit j j = 1 from ite_eq_left rfl, show unit j (o.next j) = 0 from ite_eq_right moves]; constructive_ring
    have beside : lineTable o k m (j, false) (o.next j, false) = m * m := by
      rw [entry, (line_table_is_the_tick o k m _ j).1, at_part, at_part, at_other, at_other, show unit (o.next j) (o.next j) = 1 from ite_eq_left rfl, show unit (o.next j) j = 0 from ite_eq_right moves.symm]; constructive_ring
    have blank : onArrows (lineTable o k m) (fun _ => 0) (j, false) = 0 := (total_congr fun _ => Int.mul_zero _).trans total_zero
    rcases one_hand_at_most_is_read_when_order_hidden_and_length_held (a := false) (b := true) (by decide) (by decide) (by decide) hidden held j with unread | only
    · have gone : onArrows (lineTable o k m) (unit (j, false)) (j, false) = onArrows (lineTable o k m) (fun _ => 0) (j, false) := congrFun (unread (unit (j, false)) (fun _ => 0) fun x other => ite_eq_right fun h => other (congrArg Prod.fst h)) false
      rw [← entry, here, blank] at gone
      exact Int.mul_ne_zero stays stays gone
    · have gone : onArrows (lineTable o k m) (unit (o.next j, false)) (j, false) = onArrows (lineTable o k m) (fun _ => 0) (j, false) := congrFun (only (unit (o.next j, false)) (fun _ => 0) fun part => ite_eq_right fun h => moves (congrArg Prod.fst h).symm) false
      rw [← entry, beside, blank] at gone
      exact Int.mul_ne_zero goes goes gone

end Strand

/-! ## 5. The way round: a hand as a turn -/

/-- **On a dial, a pull whose order is hidden is a rest and whole marks for each mark of the gap.** Plain words: put the hand on a dial with so many marks, so that its length can't change. Let its pull trade places with a far clock that coasts, up to whole rounds of the dial. Then the pull is what it is at no gap, plus the same whole number of marks for each mark of the gap, up to whole rounds.

*Shape:* the pull as a graph on a rolled-up strip of paper is a straight line that closes up, and only whole slopes close up. -/
theorem pull_on_dial_is_rest_and_whole_marks_for_each_mark {marks : Int} {pull : Int → Int} (trades : ∀ u z, ∃ rounds, pull (2 * z - u) - (2 * pull z - pull u) = marks * rounds) (gap : Int) :
    ∃ rounds, pull gap - (pull 0 + (pull 1 - pull 0) * gap) = marks * rounds := by
  have up : ∀ n : Nat, (∃ r, pull n - (pull 0 + (pull 1 - pull 0) * n) = marks * r) ∧ ∃ r, pull ((n : Int) + 1) - (pull 0 + (pull 1 - pull 0) * (n + 1)) = marks * r := fun n => by
    induction n with
    | zero => exact ⟨⟨0, by show pull 0 - (pull 0 + (pull 1 - pull 0) * 0) = _; constructive_ring⟩, 0, by show pull 1 - (pull 0 + (pull 1 - pull 0) * (0 + 1)) = _; constructive_ring⟩
    | succ n ih =>
      have ⟨⟨r, one⟩, s, two⟩ := ih
      have ⟨t, step⟩ := trades n (n + 1)
      refine ⟨⟨s, by rw [Int.natCast_succ]; exact two⟩, t + (2 * s - r), ?_⟩
      rw [show (2 * ((n : Int) + 1) - n) = (n : Int) + 1 + 1 by constructive_ring] at step
      rw [Int.natCast_succ, show marks * (t + (2 * s - r)) = marks * t + (2 * (marks * s) - marks * r) by constructive_ring, ← step, ← one, ← two]; constructive_ring
  cases gap with
  | ofNat n => exact (up n).1
  | negSucc n =>
    have ⟨s, two⟩ := (up n).2
    have ⟨t, step⟩ := trades (n + 1) 0
    refine ⟨t - s, ?_⟩
    rw [show (2 * 0 - ((n : Int) + 1)) = Int.negSucc n by rw [Int.negSucc_eq]; constructive_ring] at step
    rw [show marks * (t - s) = marks * t - marks * s by constructive_ring, ← step, ← two, Int.negSucc_eq]; constructive_ring

end HeldLength
