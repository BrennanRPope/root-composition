/-
  Tests of Lean_9_2_5_4_33__GammaOfNumber: areas that grow by shells toward 0 and outward, and Γ at a number given by shrinking
  brackets. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallBrackets
import FusedAlgebra.Foundations.Lean_9_2_5_4_33__GammaOfNumber

open Moves Moves.Limits Moves.Limits.Bracket Moves.Limits.BoxAreas Moves.Limits.PowerOfNumber Moves.Limits.GammaOfNumber SmallBrackets

/-! ## The heights -/

-- Half of e^(−2), whose first 12 and 13 terms add up to 21101/155925 and 63307/467775.
#guard ((fallingPart (2 : Fraction)).lo 0, (fallingPart (2 : Fraction)).hi 0) = (21101 / 311850, 63307 / 935550)

/-- t^(1/2)·e^(−t)/t from 3 to 5. -/
private def rootShape : RisingFalling (3 : Fraction) 5 :=
  gammaShape (ofRat (1 / 2)) (fun _ => (by decide : (0 : Fraction) ≤ 1 / 2)) (by decide) (by decide)

-- At 4: 2, and a quarter of e^(−4), which is between 457/100000 and 458/100000.
#guard 19 / 10 < (rootShape.rising 4 (by decide)).lo 6 ∧ (rootShape.rising 4 (by decide)).hi 6 < 21 / 10
#guard 457 / 100000 < (rootShape.falling 4 (by decide)).lo 1 ∧ (rootShape.falling 4 (by decide)).hi 1 < 458 / 100000

/-- The area under e^(−t)/t from 3 to 5, which is what is left at the power 0. -/
private def powerZero : Bracket Fraction :=
  gammaPiece (ofRat 0) (fun _ => OrderedFieldFacts.le_refl) (a := 3) (b := 5) (by decide) (by decide)

-- One box 2 wide: at least e^(−5)/5 high and at most e^(−3)/3, each read at its first step.
#guard (powerZero.lo 0, powerZero.hi 0) = (2 / 5 * (exp (-5)).lo 0, 2 / 3 * (exp (-3)).hi 0)

/-! ## The ends and the bounds -/

#guard [0, 1, 2, 3].map (innerEnd (𝕜 := Fraction)) = [1 / 2, 1 / 4, 1 / 8, 1 / 16]
#guard [0, 1, 2, 3].map (overNext (𝕜 := Fraction)) = [1, 1 / 2, 1 / 3, 1 / 4]
#guard [0, 1, 2, 3].map (outerEnd (𝕜 := Fraction)) = [1, 2, 3, 4]
-- 32/9, and 32 times 4.
#guard [3, 1 / 2].map (nearConst (𝕜 := Fraction)) = [32 / 9, 128]
-- 2·2!, 4·3!, 8·4! and 16·5!.
#guard [0, 1, 2, 3].map (farConst (𝕜 := Fraction)) = [4, 24, 192, 1920]

/-! ## Shells -/

/-- The height 1, cut from 1/(j + 1) to 3 − 2/(j + 1), so that the whole is 3. -/
private def flatShells : ShellBounds Fraction where
  piece x y _ _ := ofRat (y - x)
  piece_nonneg x y _ inOrder := fun _ => (by constructive_linarith : 0 ≤ y - x)
  piece_join {x y z} _ _ _ := ⟨fun _ => (by constructive_linarith : z - x ≤ y - x + (z - y)),
    fun _ => (by constructive_linarith : y - x + (z - y) ≤ z - x)⟩
  piece_zero x _ := fun _ => (by constructive_linarith : x - x ≤ 0)
  inner := overNext
  outer j := 3 - 2 * overNext j
  inner_pos := overNext_pos
  inner_succ_le j := overNext_anti (Nat.le_succ j)
  inner_le_outer j := by
    have := overNext_anti (𝕜 := Fraction) (Nat.zero_le j)
    have : (overNext 0 : Fraction) = 1 := by decide
    constructive_linarith
  outer_le_succ j := by have := overNext_anti (𝕜 := Fraction) (Nat.le_succ j); constructive_linarith
  nearC := 1
  farC := 2
  nearC_nonneg := by decide
  farC_nonneg := by decide
  near_shell k := fun _ => by
    show (overNext k - overNext (k + 1) : Fraction) ≤ 1 * (overNext k - overNext (k + 1)); constructive_linarith
  far_shell k := fun _ => by
    show 3 - 2 * overNext (k + 1) - (3 - 2 * overNext k) ≤ (2 * (overNext k - overNext (k + 1)) : Fraction); constructive_linarith

-- 1 to 1, then 1/2 to 2, then 1/3 to 7/3. What is missing is 3 over 1, 2 and 3.
#guard [0, 1, 2].map (fun j => ((flatShells.step j).lo 0, (flatShells.step j).hi 0)) = [(0, 0), (3 / 2, 3 / 2), (2, 2)]
#guard [0, 1, 2].map (fun j => (flatShells.outward.area j).hi 0) = [0, 3 / 2, 2]
#guard [0, 1, 2].map flatShells.outward.tail = [3, 3 / 2, 1]

/-! ## Γ -/

/-- What is left at the power 0, from 1/2^(j + 1) to j + 1. -/
private def powerZeroStep (j : Nat) : Bracket Fraction := gammaStep (ofRat 0) (fun _ => OrderedFieldFacts.le_refl) j

-- One box: 1/2 wide and 2·e^(−1/2) high at most, then 7/4 wide and 4·e^(−1/4) high, then 23/8 wide and 8·e^(−1/8) high.
#guard [0, 1, 2].map (fun j => (powerZeroStep j).hi 0) = [(exp (-1 / 2)).hi 0, 7 * (exp (-1 / 4)).hi 0, 23 * (exp (-1 / 8)).hi 0]

/-- The areas that close in on Γ(2), with 2 given by a bracket that is at least 1/2 and at most 4. -/
private def areasForTwo : ToInfinity.OutwardAreas Fraction :=
  gammaOutward two
    (fun | 0 => (by decide : (0 : Fraction) ≤ 4) | 1 => (by decide : (0 : Fraction) ≤ 3) | _ + 2 => (by decide : (0 : Fraction) ≤ 2))
    (σ := 1 / 2) (K := 2) (by decide)
    (fun | 0 => (by decide : (1 / 2 : Fraction) ≤ 4) | 1 => (by decide : (1 / 2 : Fraction) ≤ 3)
         | _ + 2 => (by decide : (1 / 2 : Fraction) ≤ 2))
    (fun | 0 => (by decide : (1 : Fraction) ≤ 2) | 1 => (by decide : (3 / 2 : Fraction) ≤ 2) | _ + 2 => (by decide : (2 : Fraction) ≤ 2))

-- 128 and 192 over 1, 2 and 3.
#guard [0, 1, 2].map areasForTwo.tail = [320, 160, 320 / 3]
-- From 1/2 to 1 the power is at most 1 at the right end, as at the power 0.
#guard (areasForTwo.area 0).hi 0 = (exp (-1 / 2)).hi 0

#guard [7 / 2, 3, 1 / 3, 0, -5 / 2].map (wholeAbove (𝕜 := Fraction)) = [4, 3, 1, 0, 0]

/-- Γ(2), with 1 as the number below 2. -/
private def gammaOfTwo : Bracket Fraction := gammaOfNumber (ofRat 2) (σ := 1) (by decide) (fun _ => (by decide : (1 : Fraction) ≤ 2))

-- What is missing at first is 32 and 192, on both sides of the first area.
#guard (gammaOfTwo.lo 0, gammaOfTwo.hi 0) = (0 - 224, (exp (-1 / 2)).hi 0 + 224)
#guard gammaOfTwo.lo 1 = -112

/-- Γ(2) again, from the bracket for 2 that starts from 1 to 4. -/
private def gammaOfBracket : Bracket Fraction := gammaOfNumber two (σ := 1) (by decide)
  (fun | 0 => (by decide : (1 : Fraction) ≤ 4) | 1 => (by decide : (1 : Fraction) ≤ 3) | _ + 2 => (by decide : (1 : Fraction) ≤ 2))

-- The whole number above it is 4 now, so 32 and 32·6! are missing.
#guard (gammaOfBracket.lo 0, gammaOfBracket.hi 0) = (0 - 23072, (exp (-1 / 2)).hi 0 + 23072)
