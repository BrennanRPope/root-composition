/-
  Tests of Lean_9_2_5__Shortcuts: bounds on a size, slopes that change sign once, and a turn kept as an arrow. How tests work
  here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open Moves Moves.Shortcuts

/-! ## Finding the dial in an expression -/

/-- A composition as Lean's tactics see it: its dial and its two inputs, with the type and its arithmetic left as blanks. -/
private def compositionOnDial (k a b : Lean.Expr) : Lean.Expr :=
  Lean.mkAppN (.const ``CircleOp.circK []) #[.bvar 0, .bvar 0, k, a, b]

private def letter (name : Lean.Name) : Lean.Expr := .const name []

#guard dialOf? (compositionOnDial (letter `k) (letter `a) (letter `b)) == some (letter `k)
-- The outermost composition gives the dial. Further in, it is found under a function or in its input, the function first.
#guard dialOf? (compositionOnDial (letter `k) (compositionOnDial (letter `d) (letter `a) (letter `b)) (letter `c))
  == some (letter `k)
#guard dialOf? (.app (letter `f) (compositionOnDial (letter `d) (letter `a) (letter `b))) == some (letter `d)
#guard dialOf? (.app (.app (letter `f) (compositionOnDial (letter `d) (letter `a) (letter `b)))
    (compositionOnDial (letter `k) (letter `a) (letter `b))) == some (letter `d)
-- A repeated composition, a turn or a climb, has a dial too. A name alone has none.
#guard dialOf? (Lean.mkAppN (.const ``CircleOp.wpow []) #[.bvar 0, .bvar 0, letter `k, letter `a, letter `n]) == some (letter `k)
#guard dialOf? (letter `a) == none
#guard dialOf? (.app (letter `f) (letter `a)) == none

/-! ## Bounds on a size -/

/-- The size of a whole number: how far it is from 0, as a fraction. -/
private def absoluteValueSize : Size Int Fraction where
  n x := (x.natAbs : Fraction)
  nonneg x := OrderedFieldFacts.natCast_nonneg
  mul x y := by rw [Int.natAbs_mul, Lean.Grind.Semiring.natCast_mul]
  add_le x y := by
    rw [← Lean.Grind.Semiring.natCast_add]; exact OrderedFieldFacts.natCast_le_natCast_of_le (Int.natAbs_add_le x y)
  neg x := by rw [Int.natAbs_neg]
  zero := by decide
  one := by decide

private instance (x : Int) (e : Fraction) : Decidable ((upperBoundOnSize absoluteValueSize).rel x e) := by
  dsimp only [upperBoundOnSize, absoluteValueSize]; infer_instance
private instance (x : Int) (e : Fraction) : Decidable ((lowerBoundOnSizeOfSlope absoluteValueSize).rel x e) := by
  dsimp only [lowerBoundOnSizeOfSlope, absoluteValueSize]; infer_instance

-- −3 is 3 away from 0, so 3 and 4 are bounds and 5/2 isn't.
#guard (upperBoundOnSize absoluteValueSize).rel (-3) 3
#guard (upperBoundOnSize absoluteValueSize).rel (-3) 4
#guard ¬ (upperBoundOnSize absoluteValueSize).rel (-3) (5 / 2)
#guard ¬ (upperBoundOnSize absoluteValueSize).rel 3 (5 / 2)

-- The slope of −1 on dial 1 is 0, so its size is at least 1 − e only when e is 1. The slope of −3 is −2, of size 2.
#guard (lowerBoundOnSizeOfSlope absoluteValueSize).rel (-1) 1
#guard ¬ (lowerBoundOnSizeOfSlope absoluteValueSize).rel (-1) (1 / 2)
#guard (lowerBoundOnSizeOfSlope absoluteValueSize).rel (-3) (-1)
#guard ¬ (lowerBoundOnSizeOfSlope absoluteValueSize).rel (-3) (-3 / 2)
-- A bound below 0 says nothing, so it isn't allowed: 1 − e is −1 at e = 2.
#guard ¬ (lowerBoundOnSizeOfSlope absoluteValueSize).rel (-1) 2

/-! ## Slopes that change sign once -/

private instance (h : Hump) (x : Fraction) : Decidable (h.early x) :=
  match h with
  | .peak => by dsimp only [Hump.early]; infer_instance
  | .valley => by dsimp only [Hump.early]; infer_instance

-- Before a peak the slope is above 0, before a valley it is below 0. A slope of 0 is neither.
#guard Hump.peak.early (1 : Fraction)
#guard ¬ Hump.peak.early (0 : Fraction)
#guard ¬ Hump.peak.early (-1 : Fraction)
#guard Hump.valley.early (-1 : Fraction)
#guard ¬ Hump.valley.early (0 : Fraction)
#guard ¬ Hump.valley.early (1 : Fraction)

/-- Slopes read off a list, and 0 after its end. -/
private def slopes (l : List Fraction) (i : Nat) : Fraction := l.getD i 0

/-- "At every place from a up to j" is decided by looking at the places before j. -/
private instance (a j : Nat) (P : Nat → Prop) [DecidablePred P] : Decidable (∀ k, a ≤ k → k < j → P k) :=
  decidable_of_iff (∀ k, k < j → a ≤ k → P k) ⟨fun h k first last => h k last first, fun h k last first => h k first last⟩

private instance (h : Hump) (d : Nat → Fraction) (a b j : Nat) : Decidable (h.top d a b j) :=
  match h with
  | .peak => by dsimp only [Hump.top]; infer_instance
  | .valley => by dsimp only [Hump.top]; infer_instance

-- Slopes 2, 1, −1, −3 between 0 and 3: the peak is at 2, the first place whose slope isn't above 0.
#guard Hump.peak.top (slopes [2, 1, -1, -3]) 0 3 2
#guard ¬ Hump.peak.top (slopes [2, 1, -1, -3]) 0 3 1
#guard ¬ Hump.peak.top (slopes [2, 1, -1, -3]) 0 3 3
-- Every step on the way there must climb, the first too.
#guard ¬ Hump.peak.top (slopes [-1, 1, -1, -3]) 0 3 2
-- A slope of 0 is where the climb stops: at 1, not at 2.
#guard Hump.peak.top (slopes [2, 0, -1]) 0 2 1
#guard ¬ Hump.peak.top (slopes [2, 0, -1]) 0 2 2
-- Looking only from 2 on, the peak is where the look starts, and what comes before doesn't count.
#guard Hump.peak.top (slopes [-1, 1, -1, -3]) 2 3 2
#guard ¬ Hump.peak.top (slopes [2, 1, -1, -3]) 3 4 2
-- Still climbing at the end: the largest value is at the end, and never past it.
#guard Hump.peak.top (slopes [2, 1, 1]) 0 1 1
#guard Hump.peak.top (slopes [2, 1, 1]) 0 2 2
#guard ¬ Hump.peak.top (slopes [2, 1, 1]) 0 2 1
-- A gentle climb is still a climb.
#guard Hump.peak.top (slopes [1 / 2, 1 / 2, -1]) 0 2 2
#guard ¬ Hump.peak.top (slopes [2, 1, -1]) 0 1 2
-- In a valley the largest value is at either end, and nowhere between.
#guard Hump.valley.top (slopes [-1, -1, 2, 2]) 0 3 0
#guard Hump.valley.top (slopes [-1, -1, 2, 2]) 0 3 3
#guard ¬ Hump.valley.top (slopes [-1, -1, 2, 2]) 0 3 2
#guard Hump.valley.top (slopes [-1, -1, 2, 2]) 1 3 1
#guard ¬ Hump.valley.top (slopes [-1, -1, 2, 2]) 1 3 0
#guard ¬ Hump.valley.top (slopes [-1, -1, 2, 2]) 0 3 4

-- The tests look at every pair of places, so a proof says that they pass. Falling all the way has one hump. Falling and
-- then climbing isn't a peak, and climbing and then falling isn't a valley.
example : IsUnimodalWith .peak (fun _ => (-1 : Fraction)) := fun _ _ _ falls => falls
example : IsUnimodalWith .valley (fun _ => (1 : Fraction)) := fun _ _ _ climbs => climbs
example : ¬ IsUnimodalWith .peak (slopes [-1, 1]) := fun h => absurd (h 0 1 (by decide) (by decide)) (by decide)
example : ¬ IsUnimodalWith .valley (slopes [1, -1]) := fun h => absurd (h 0 1 (by decide) (by decide)) (by decide)
-- A flat stretch counts as the turn: after a slope of 0 a peak has no more climbing, and a valley no more falling.
example : ¬ IsUnimodalWith .peak (slopes [0, 1]) := fun h => absurd (h 0 1 (by decide) (by decide)) (by decide)
example : ¬ IsUnimodalWith .valley (slopes [0, -1]) := fun h => absurd (h 0 1 (by decide) (by decide)) (by decide)
-- The order of the places matters: 1 and then −1 is a peak.
example : IsUnimodalWith .peak (fun i => if i = 0 then (1 : Fraction) else -1) := fun i j h low => by
  cases j with
  | zero => cases Nat.le_zero.mp h; exact low
  | succ j => show (-1 : Fraction) ≤ 0; decide

/-! ## A turn kept as an arrow -/

-- The arrow (3/5, 4/5): 9/25 − 16/25 = −7/25. No turn at all gives 1, and a quarter turn, doubled, faces back: −1.
#guard cos2 (3 / 5 : Fraction) (4 / 5) = -7 / 25
#guard cos2 (1 : Fraction) 0 = 1
#guard cos2 (0 : Fraction) 1 = -1
-- An arrow whose length isn't 1: 2·2 − 1·1 = 3.
#guard cos2 (2 : Fraction) 1 = 3

-- (2 + 3i)(5 + 7i) = 10 − 21 + (14 + 15)i, and i·i = −1.
#guard cmul ((2 : Int), 3) (5, 7) = (-11, 29)
#guard cmul ((0 : Int), 1) (0, 1) = (-1, 0)

-- 9 + 16 = 25, whichever way the point is turned.
#guard size2 ((3 : Int), 4) = 25
#guard size2 ((-3 : Int), 4) = 25
#guard conj ((3 : Int), 4) = (3, -4)
#guard conj ((3 : Int), -4) = (3, 4)
