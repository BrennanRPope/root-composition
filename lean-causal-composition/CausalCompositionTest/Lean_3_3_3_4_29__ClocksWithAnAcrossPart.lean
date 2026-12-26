/-
  Tests of Lean_3_3_3_4_29__ClocksWithAnAcrossPart: hands laid into bigger arrows, sideways pulls on a ring of three, and a page with no gap.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import CausalComposition.Topics.Lean_3_3_3_4_29__ClocksWithAnAcrossPart

open ClocksWithAnAcrossPart EvenHere HeldLength SineFromWholeSteps TwoMirrors HandsOnALine FarStepAndRest HiddenOrderForcesAdding TotalOfClocks TheTickMixesArrows
open SinePullOnArrows (Reading)

-- A hand (3, 4) laid into the first and the last of four parts.
#guard [(false, false), (false, true), (true, false), (true, true)].map (fun part => layInto (fun _ : Unit => fun b => (b, b)) (fun x => if x.2 then 4 else 3) ((), part)) = [3, 0, 0, 4]

/-- A ring of three cells. -/
def loopOfThree : Row (Fin 3) := ⟨fun j => j + 1, fun j => j - 1, by decide, by decide⟩

-- Hands (1, 0), (0, 1), (2, 3) in a ring, strength 2 · 2 = 4. At the first cell the sideways parts are 1·3 − 0·2 = 3 back and 1·1 − 0·0 = 1 on: 4 · 4 = 16.
#guard sines (fun _ => (2 : Int)) (fun _ => loopOfThree) 1 (fun j => [1, 0, 2][j.val]!) (fun j => [0, 1, 3][j.val]!) 0 = 16
-- No direction, no pull.
#guard sines (fun _ => (2 : Int)) (fun _ => loopOfThree) 0 (fun j => [1, 0, 2][j.val]!) (fun j => [0, 1, 3][j.val]!) 0 = 0

-- All cells alike, 5 along and 7 across, weights 3 and 1: a tick grows both by 3 · 3 + 1 · 1 = 10 and changes nothing else.
#guard [false, true].map (fun b => tick (3 : Int) (fun _ => 1) (fun _ => loopOfThree) 1 (fun p _ => if p.1 then 7 else 5) (b, ()) 0) = [50, 70]
-- With a gap it does: 5 in the first cell and nothing else. Inside the cell that is 15 along and 5 across. 3 · 15 = 45 stays along, and nothing comes in from the cell before; across it is −3 · 5 = −15, and nothing comes in from the next.
#guard [false, true].map (fun b => tick (3 : Int) (fun _ => 1) (fun _ => loopOfThree) 1 (fun p j => if p.1 then 0 else if j = 0 then 5 else 0) (b, ()) 0) = [45, -15]

-- A page with no gap: one hand before, another now, and the neighbour shows what the clock shows now.
#guard [Reading.before, .now, .beside ()].map (fun i => (noGap (handAlong false) (handAlong true) (i, false), noGap (handAlong false) (handAlong true) (i, true))) = [(5, 0), (0, 5), (0, 5)]

-- The length result's conditions can be met: three cells with four parts each, and a step that copies the first cell's arrow. So it reads that cell and no other.
example : ∀ i, CellNotRead (fun (w : Fin 3 × (Bool × Bool) → Int) part => w (0, part)) i ∨ OnlyCellRead (fun (w : Fin 3 × (Bool × Bool) → Int) part => w (0, part)) i :=
  one_cell_at_most_is_read_when_order_hidden_and_length_held (weight := coastingWeights) (a := false) (b := true) (p := (false, false)) (r := (true, true)) (by decide) (by decide) (by decide) (by decide)
    (fun part T => rfl) fun w w' held held' => (held 0).trans (held' 0).symm

-- So can the turning result's: the step that goes on straight hides its order, and doesn't go on turning.
example : ¬ ∀ rate ∈ [handAlong false, handAlong true, undone (handAlong true), fun part => -1 * handAlong false part],
    (fun (w : Reading (Fin 1) × Bool → Int) part => 2 * w (.now, part) - w (.before, part)) (noGap (fun part => 25 * handAlong false part) fun part => 5 * turned (handAlong false) rate part) = turned (turned (handAlong false) rate) rate :=
  no_step_goes_on_turning_when_order_hidden_from_adding (f := fun (w : Reading (Fin 1) × Bool → Int) part => 2 * w (.now, part) - w (.before, part)) (weight := coastingWeights) (a := false) (b := true) (by decide) (by decide) (by decide)
    fun part T => by show 2 * total _ - total _ = total _; rw [total_two, total_two, total_two]; show 2 * (2 * _ + -1 * _) - (2 * _ + -1 * _) = 2 * (2 * _ - _) + -1 * (2 * _ - _); constructive_ring

-- It does go on from rest: twice (125, 0) less (125, 0).
#guard [false, true].map (fun part => 2 * (5 * turned (handAlong false) (handAlong false) part) - 25 * handAlong false part) = [125, 0]
-- After a quarter turn it goes to (-125, 250), and a clock to (-125, 0).
#guard [false, true].map (fun part => 2 * (5 * turned (handAlong false) (handAlong true) part) - 25 * handAlong false part) = [-125, 250]
#guard [false, true].map (turned (turned (handAlong false) (handAlong true)) (handAlong true)) = [-125, 0]
