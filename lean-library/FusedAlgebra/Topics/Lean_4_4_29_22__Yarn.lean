/-
  4.4.29.22 Twist and writhe: the exact pieces
  =============================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_22__yarn/README.md and its checks.py.
  Core Lean only (no mathlib), no `sorry`.

  A rope with a frame along it (axiom 2: each point carries a frame) drawn flat is a ribbon diagram: a list of events,
  each a curl of the centre line (a self-crossing, sign ±1) or a full twist of the ribbon about it (sign ±1). Both
  make the ribbon's two edges cross each other twice with that sign. Proved:
    1. twice the linking count of the two edges is twice the twist plus the writhe: Lk = Tw + Wr, Călugăreanu's
       theorem in its flat, counted form (`lk_split`);
    2. a curl can be swapped for a full twist of the same sign without changing the linking count, which is the move a
       whirl or a supercoil makes (`curl_to_twist`), and the swap moves one turn from writhe to twist (`swap_moves_turn`);
    3. the linking count adds when two ribbons are spliced end to end (`lk_append`): it composes like the operation at
       k = 0, and no sync of the frames along the rope can change it.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Yarn

/-- An event along a flat-drawn ribbon: a curl of its centre line, or a full twist of the ribbon about it. -/
inductive Ev where
  | curl (s : Int)
  | twist (s : Int)

/-- Signed crossings of the ribbon's two edges made by one event: two for a curl, two for a full twist. -/
def edgeX : Ev → Int
  | .curl s => 2 * s
  | .twist s => 2 * s

/-- Writhe of a flat drawing: the curls' signs added up. -/
def wr : List Ev → Int
  | [] => 0
  | .curl s :: l => s + wr l
  | .twist _ :: l => wr l

/-- Twist: the full twists' signs added up. -/
def tw : List Ev → Int
  | [] => 0
  | .twist s :: l => s + tw l
  | .curl _ :: l => tw l

/-- Twice the linking count of the two edges: all their signed crossings. -/
def lk2 : List Ev → Int
  | [] => 0
  | e :: l => edgeX e + lk2 l

/-- `lk2` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem lk2_eq_aggregate (l : List Ev) : lk2 l = (CircleOp.chain 0 (l.map edgeX)).aggregate :=
  Moves.list_sum_eq_aggregate lk2 _ rfl (fun _ _ => rfl) l

/-- 1. Lk = Tw + Wr (twice over, so it stays in whole numbers). -/
theorem lk_split (l : List Ev) : lk2 l = 2 * (tw l + wr l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | curl s =>
      show 2 * s + lk2 l = 2 * (tw l + (s + wr l))
      constructive_linarith_cases
    | twist s =>
      show 2 * s + lk2 l = 2 * ((s + tw l) + wr l)
      constructive_linarith_cases

/-- 2. Swapping a curl for a full twist of the same sign leaves the linking count as it was. -/
theorem curl_to_twist (s : Int) (l : List Ev) : lk2 (.curl s :: l) = lk2 (.twist s :: l) := rfl

/-- 2. The swap moves one turn of sign s from writhe to twist. -/
theorem swap_moves_turn (s : Int) (l : List Ev) :
    tw (.twist s :: l) = tw (.curl s :: l) + s ∧ wr (.twist s :: l) + s = wr (.curl s :: l) := by
  constructor
  · show s + tw l = tw l + s
    constructive_linarith_cases
  · show wr l + s = s + wr l
    constructive_linarith_cases

/-- 3. The linking count adds when ribbons are spliced end to end. -/
theorem lk_append (l l' : List Ev) : lk2 (l ++ l') = lk2 l + lk2 l' := by
  induction l with
  | nil =>
    show lk2 l' = 0 + lk2 l'
    constructive_linarith_cases
  | cons e l ih =>
    show edgeX e + lk2 (l ++ l') = (edgeX e + lk2 l) + lk2 l'
    constructive_linarith_cases

end Yarn
