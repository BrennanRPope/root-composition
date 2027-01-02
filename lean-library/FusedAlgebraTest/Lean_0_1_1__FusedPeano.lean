/-
  Tests of Lean_0_1_1__FusedPeano: adding, multiplying, powers and the whole ladder of rungs, built from counting and the
  operation. Tried on tally marks, where a number is a row of steps from zero. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_0_1_1__FusedPeano

open CircFound FusedPeano

/-! ## Tally marks -/

private inductive Tally where
  | zero
  | succ (rest : Tally)
deriving DecidableEq

private def Tally.shiftedAdd (a : Tally) : Tally → Tally
  | zero => succ a
  | succ b => succ (shiftedAdd a b)

private def Tally.circ (a : Tally) : Tally → Tally
  | zero => a
  | succ b => shiftedAdd (circ a b) a

private def Tally.count : Tally → Nat
  | zero => 0
  | succ b => count b + 1

private instance : FusedPeano Tally where
  zero := .zero
  succ := .succ
  sadd := Tally.shiftedAdd
  circ := Tally.circ
  succ_ne_zero _ e := by cases e
  succ_inj _ _ e := by cases e; rfl
  sadd_zero _ := rfl
  sadd_succ _ _ := rfl
  circ_zero _ := rfl
  circ_succ _ _ := rfl
  ind _ start step n := by induction n with
    | zero => exact start
    | succ n known => exact step n known
  fromN := Tally.count
  fromN_zero := rfl
  fromN_succ _ := rfl

/-- The tally with n marks. -/
private def tally (n : Nat) : Tally := toN n

#guard (toN 0 : Tally) = .zero
#guard (toN 3 : Tally) = .succ (.succ (.succ .zero))

/-! ## Adding, multiplying and powers -/

#guard add (tally 3) (tally 4) = tally 7
#guard add (tally 0) (tally 4) = tally 4
#guard mul (tally 3) (tally 4) = tally 12
#guard mul (tally 5) (tally 0) = tally 0
#guard mul (tally 5) (tally 1) = tally 5
-- 2·2·2 = 8 and 3·3 = 9. No factors at all give 1.
#guard npow' (tally 2) 3 = tally 8
#guard npow' (tally 3) 2 = tally 9
#guard npow' (tally 3) 0 = tally 1
-- 3 + 4 + 12 = 19, and 0 changes nothing.
#guard ma 3 4 = 19
#guard ma 5 0 = 5

/-! ## A function given by its start and its step -/

-- Start at 1; at step k double what there is and add k, for k = 0, 1, 2: 2, then 5, then 12.
#guard recN 1 (fun k sofar => 2 * sofar + Tally.count k) (tally 3) = 12
#guard recN 1 (fun k sofar => 2 * sofar + Tally.count k) (tally 0) = 1

/-! ## The ladder of rungs -/

-- The ordinary ladder: the next number, adding, multiplying, powers (in both orders) and towers, 2 to the (2 to the 2) = 16.
#guard hyp 0 2 5 = 6
#guard hyp 1 3 4 = 7
#guard hyp 2 3 4 = 12
#guard hyp 3 2 3 = 8
#guard hyp 3 3 2 = 9
#guard hyp 4 2 3 = 16
#guard hyp 4 3 2 = 27
-- Where each rung starts: 5 + 0 = 5, 5·0 = 0, and 1 from powers up.
#guard (List.range 4).map (hypBase · 5) = [5, 0, 1, 1]
#guard (List.range 5).map (hyp · 5 0) = [1, 5, 0, 1, 1]

-- The fused ladder: each rung is the ordinary one on a + 1 and b + 1, less 1. So 3 + 5 = 8 gives 7, 3·4 = 12 gives 11, 2 to
-- the 3 gives 7, 3 to the 2 gives 8, a tower of three 2s gives 15 and a tower of two 3s gives 26.
#guard lad 0 2 5 = 6
#guard lad 1 2 4 = 7
#guard lad 2 2 3 = 11
#guard lad 3 1 2 = 7
#guard lad 3 2 1 = 8
#guard lad 4 1 2 = 15
#guard lad 4 2 1 = 26
-- Where each rung starts: 5 + 1 = 6 on the first, and 5 from there up.
#guard (List.range 3).map (ladBase · 5) = [6, 5, 5]
#guard (List.range 5).map (lad · 5 0) = [1, 6, 5, 5, 5]

-- The same ladder climbed on tally marks.
#guard ladN 0 (tally 2) (tally 5) = tally 6
#guard ladN 1 (tally 2) (tally 4) = tally 7
#guard ladN 2 (tally 2) (tally 3) = tally 11
#guard ladN 3 (tally 1) (tally 2) = tally 7
#guard ladN 3 (tally 2) (tally 1) = tally 8
#guard ladN 4 (tally 1) (tally 2) = tally 15
#guard (List.range 5).map (ladN · (tally 5) (tally 0)) = [1, 6, 5, 5, 5].map tally

-- The operation on whole numbers: 2 + 3 + 2·3.
#guard ma 2 3 = 11
