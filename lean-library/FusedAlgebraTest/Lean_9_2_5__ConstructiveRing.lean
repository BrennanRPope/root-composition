/-
  Tests of Lean_9_2_5__ConstructiveRing: the arithmetic behind the ring provers. Each prover reads both sides of an
  equation into sums of products and checks that they cancel. Tested here are the sums and products with a minus, without one,
  and with the order of the factors kept, and the lists behind `constructive_ac`. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix

open Moves.ConstructiveRing

/-! ## Products of letters, as the list of their exponents: x is letter 0, y letter 1, z letter 2 -/

-- x·y² times x³·z⁴ is x⁴·y²·z⁴, whichever is longer, and 1 is the empty list.
#guard Mon.mul [1, 2] [3, 0, 4] = [4, 2, 4]
#guard Mon.mul [3, 0, 4] [1, 2] = [4, 2, 4]
#guard Mon.mul [1, 2] [] = [1, 2]
#guard Mon.mul [] [1, 2] = [1, 2]
#guard Mon.atom 0 = [1]
#guard Mon.atom 2 = [0, 0, 1]

-- The order: exponent by exponent, and a shorter list comes first.
#guard Mon.cmp [1, 2] [1, 3] = .lt
#guard Mon.cmp [1, 3] [1, 2] = .gt
#guard Mon.cmp [2] [1, 5] = .gt
#guard Mon.cmp [1, 5] [2] = .lt
#guard Mon.cmp [1] [1, 1] = .lt
#guard Mon.cmp [1, 1] [1] = .gt
#guard Mon.cmp [1, 2] [1, 2] = .eq
#guard Mon.cmp [] [] = .eq

-- 2x · −3xy = −6x²y.
#guard Term.mul (2, [1]) (-3, [1, 1]) = (-6, [2, 1])
#guard Term.flip (2, [1, 3]) = (-2, [1, 3])

/-! ## Sums of them -/

/-- The same terms, each as often, in any order. -/
private def sameTerms {T : Type} [DecidableEq T] (p q : List T) : Bool := p.isPerm q

-- Into 2y + 4x: 3x joins the 4x, −4x takes it away, 3 is new, and 0·x² leaves no trace.
#guard sameTerms (Poly.insert (3, [1]) [(2, [0, 1]), (4, [1])]) [(2, [0, 1]), (7, [1])]
#guard sameTerms (Poly.insert (-4, [1]) [(2, [0, 1]), (4, [1])]) [(2, [0, 1])]
#guard sameTerms (Poly.insert (-2, [0, 1]) [(2, [0, 1]), (4, [1])]) [(4, [1])]
#guard sameTerms (Poly.insert (3, []) [(2, [0, 1]), (4, [1])]) [(2, [0, 1]), (4, [1]), (3, [])]
#guard sameTerms (Poly.insert (0, [2]) [(2, [0, 1]), (4, [1])]) [(2, [0, 1]), (4, [1])]
#guard Poly.insert (3, [1]) [] = [(3, [1])]

-- (x + 2) + (3x + 5y − 2) = 4x + 5y.
#guard sameTerms (Poly.add [(1, [1]), (2, [])] [(3, [1]), (5, [0, 1]), (-2, [])]) [(4, [1]), (5, [0, 1])]
#guard sameTerms (Poly.add [] [(3, [1]), (5, [])]) [(3, [1]), (5, [])]
#guard sameTerms (Poly.add [(3, [1]), (5, [])] []) [(3, [1]), (5, [])]
#guard Poly.neg [(3, [1]), (-5, [])] = [(-3, [1]), (5, [])]

-- (x + 1)(x − 2) = x² − x − 2, and nothing times anything is nothing.
#guard sameTerms (Poly.mul [(1, [1]), (1, [])] [(1, [1]), (-2, [])]) [(1, [2]), (-1, [1]), (-2, [])]
#guard Poly.mul [] [(1, [1])] = []
#guard Poly.mul [(1, [1])] [] = []
-- A number is one term, and 0 is none.
#guard Poly.ofNat 0 = []
#guard Poly.ofNat 3 = [(3, [])]
-- (x + 1)³ = x³ + 3x² + 3x + 1.
#guard sameTerms (Poly.pow [(1, [1]), (1, [])] 3) [(1, [3]), (3, [2]), (3, [1]), (1, [])]
#guard sameTerms (Poly.pow [(1, [1]), (1, [])] 1) [(1, [1]), (1, [])]
#guard Poly.pow [(1, [1]), (1, [])] 0 = [(1, [])]

/-! ## The same in one pass, on sums kept in order: 1, then y, then x -/

-- (1 + 2x) + (5 + 3y − 2x) = 6 + 3y.
#guard Poly.merge [(1, []), (2, [1])] [(5, []), (3, [0, 1]), (-2, [1])] = [(6, []), (3, [0, 1])]
#guard Poly.merge [(5, []), (3, [0, 1]), (-2, [1])] [(1, []), (2, [1])] = [(6, []), (3, [0, 1])]
#guard Poly.merge [] [(1, []), (2, [1])] = [(1, []), (2, [1])]
#guard Poly.merge [(1, []), (2, [1])] [] = [(1, []), (2, [1])]
-- One step of it, putting 2x and then 3x² into another sum: before xy, after 5, joining 1x, and taking −2x away.
#guard Poly.mergeInto (2, [1]) [(3, [2])] (Poly.merge [(3, [2])]) [(5, [1, 1])] = [(2, [1]), (5, [1, 1]), (3, [2])]
#guard Poly.mergeInto (2, [1]) [(3, [2])] (Poly.merge [(3, [2])]) [(5, [])] = [(5, []), (2, [1]), (3, [2])]
#guard Poly.mergeInto (2, [1]) [(3, [2])] (Poly.merge [(3, [2])]) [(1, [1]), (1, [2])] = [(3, [1]), (4, [2])]
#guard Poly.mergeInto (2, [1]) [(3, [2])] (Poly.merge [(3, [2])]) [(-2, [1]), (1, [2])] = [(4, [2])]
#guard Poly.mergeInto (2, [1]) [(3, [2])] (Poly.merge [(3, [2])]) [] = [(2, [1]), (3, [2])]

-- (1 + x)(−2 + x) = −2 − x + x², and (y + x)² = y² + 2xy + x².
#guard Poly.mulM [(1, []), (1, [1])] [(-2, []), (1, [1])] = [(-2, []), (-1, [1]), (1, [2])]
#guard Poly.mulM [(1, [0, 1]), (1, [1])] [(1, [0, 1]), (1, [1])] = [(1, [0, 2]), (2, [1, 1]), (1, [2])]
#guard Poly.mulM [] [(1, [1])] = []
#guard Poly.mulM [(1, [1])] [] = []
#guard Poly.powM [(1, []), (1, [1])] 3 = [(1, []), (3, [1]), (3, [2]), (1, [3])]
#guard Poly.powM [(1, []), (1, [1])] 1 = [(1, []), (1, [1])]
#guard Poly.powM [(1, []), (1, [1])] 0 = [(1, [])]

/-! ## What they mean, with x = 2, y = 3 and z = 5 -/

/-- The value of each letter. -/
private def valueOfLetter {R : Type} [Lean.Grind.Semiring R] : Nat → R
  | 0 => 2
  | 1 => 3
  | _ => 5

-- x·y² = 18. Read from letter 1 on, the same exponents are y·z² = 75.
#guard Mon.denote (α := Int) valueOfLetter 0 [1, 2] = 18
#guard Mon.denote (α := Int) valueOfLetter 1 [1, 2] = 75
#guard Mon.denote (α := Int) valueOfLetter 0 [] = 1
#guard Term.denote (α := Int) valueOfLetter (-4, [1, 2]) = -72
-- 2x − 5y + 7 = 4 − 15 + 7.
#guard Poly.denote (α := Int) valueOfLetter [(2, [1]), (-5, [0, 1]), (7, [])] = -4
#guard Poly.denote (α := Int) valueOfLetter [] = 0

/-! ## The prover for any ring where order doesn't matter: `constructive_ring` -/

/-- x as an expression, and y and z below. -/
private def firstLetter : RExpr := .atom 0
private def secondLetter : RExpr := .atom 1
private def thirdLetter : RExpr := .atom 2

#guard thirdLetter.denote (α := Int) valueOfLetter = 5
#guard (RExpr.num 7).denote (α := Int) valueOfLetter = 7
#guard (firstLetter.add thirdLetter).denote (α := Int) valueOfLetter = 7
#guard (firstLetter.mul thirdLetter).denote (α := Int) valueOfLetter = 10
#guard firstLetter.neg.denote (α := Int) valueOfLetter = -2
#guard (firstLetter.sub thirdLetter).denote (α := Int) valueOfLetter = -3
#guard (secondLetter.pow 4).denote (α := Int) valueOfLetter = 81
-- (x − z)·y + 7 = −9 + 7.
#guard (((firstLetter.sub thirdLetter).mul secondLetter).add (.num 7)).denote (α := Int) valueOfLetter = -2

#guard thirdLetter.toPoly = [(1, [0, 0, 1])]
#guard (RExpr.num 4).toPoly = [(4, [])]
#guard (firstLetter.add secondLetter).toPoly = [(1, [0, 1]), (1, [1])]
#guard (firstLetter.mul (secondLetter.add (.num 3))).toPoly = [(3, [1]), (1, [1, 1])]
#guard firstLetter.neg.toPoly = [(-1, [1])]
#guard (firstLetter.sub secondLetter).toPoly = [(-1, [0, 1]), (1, [1])]
#guard (firstLetter.sub firstLetter).toPoly = []
#guard ((firstLetter.add (.num 1)).pow 2).toPoly = [(1, []), (2, [1]), (1, [2])]

-- (x + y)² is x² + 2xy + y², and not x² + y².
#guard ((firstLetter.add secondLetter).pow 2).check
  (((firstLetter.pow 2).add ((RExpr.num 2).mul (firstLetter.mul secondLetter))).add (secondLetter.pow 2))
#guard ¬ ((firstLetter.add secondLetter).pow 2).check ((firstLetter.pow 2).add (secondLetter.pow 2))
#guard (firstLetter.mul secondLetter).check (secondLetter.mul firstLetter)
#guard (firstLetter.sub firstLetter).check (.num 0)
-- x is not y, not −x, not 2x and not 0.
#guard ¬ firstLetter.check secondLetter
#guard ¬ firstLetter.check firstLetter.neg
#guard ¬ firstLetter.check (firstLetter.add firstLetter)
#guard ¬ firstLetter.check (.num 0)
#guard ¬ (RExpr.num 0).check firstLetter

/-! ## Without a minus, for whole numbers and the like: every term is written out as often as it stands -/

-- (x + 1)(x + y) = x² + xy + x + y.
#guard sameTerms (SPoly.mul [[1], []] [[1], [0, 1]]) [[2], [1, 1], [1], [0, 1]]
#guard SPoly.mul [] [[1]] = []
#guard SPoly.ofNat 3 = [[], [], []]
#guard SPoly.ofNat 0 = []
#guard sameTerms (SPoly.pow [[1], []] 2) [[2], [1], [1], []]
#guard SPoly.pow [[1], []] 1 = [[1], []]
#guard SPoly.pow [[1], []] 0 = [[]]

-- One copy of x taken out of y + x + x; z isn't there to take.
#guard SPoly.remove [1] [[0, 1], [1], [1]] = some [[0, 1], [1]]
#guard SPoly.remove [0, 0, 1] [[0, 1], [1], [1]] = none
#guard SPoly.remove [1] [] = none
#guard SPoly.sameBag [[1], [0, 1], [1]] [[0, 1], [1], [1]]
#guard ¬ SPoly.sameBag [[1], [0, 1], [1]] [[0, 1], [1], [0, 1]]
#guard ¬ SPoly.sameBag [[1]] [[1], [1]]
#guard ¬ SPoly.sameBag [[1], [1]] [[1]]
#guard SPoly.sameBag [] []

#guard (SExpr.atom 1).toPoly = [[0, 1]]
#guard (SExpr.num 2).toPoly = [[], []]
#guard sameTerms (SExpr.add (.atom 0) (.atom 1)).toPoly [[1], [0, 1]]
#guard sameTerms (SExpr.mul (.atom 0) (.add (.atom 1) (.num 1))).toPoly [[1, 1], [1]]
#guard sameTerms (SExpr.pow (.add (.atom 0) (.num 1)) 2).toPoly [[2], [1], [1], []]

-- x + x is 2x, and not x.
#guard (SExpr.add (.atom 0) (.atom 0)).check (.mul (.num 2) (.atom 0))
#guard ¬ (SExpr.add (.atom 0) (.atom 0)).check (.atom 0)
#guard ¬ (SExpr.atom 0).check (.add (.atom 0) (.atom 0))
#guard (SExpr.mul (.atom 0) (.atom 1)).check (.mul (.atom 1) (.atom 0))

#guard (SExpr.atom 1).denote (α := Nat) valueOfLetter = 3
#guard (SExpr.num 7).denote (α := Nat) valueOfLetter = 7
#guard (SExpr.add (.atom 0) (.atom 2)).denote (α := Nat) valueOfLetter = 7
#guard (SExpr.mul (.atom 0) (.atom 2)).denote (α := Nat) valueOfLetter = 10
#guard (SExpr.pow (.atom 1) 4).denote (α := Nat) valueOfLetter = 81
-- x + x + y² = 2 + 2 + 9.
#guard SPoly.denote (α := Nat) valueOfLetter [[1], [1], [0, 2]] = 13
#guard SPoly.denote (α := Nat) valueOfLetter [] = 0

/-! ## Where the order of the factors matters: `constructive_noncomm_ring` keeps each product as a word -/

-- 2xy · −3y = −6xyy, and the other way round −6yxy.
#guard NTerm.mul (2, [0, 1]) (-3, [1]) = (-6, [0, 1, 1])
#guard NTerm.mul (-3, [1]) (2, [0, 1]) = (-6, [1, 0, 1])
#guard NTerm.flip (2, [0, 1]) = (-2, [0, 1])

-- Into 2yx + 4xy: 3xy joins the 4xy, −4xy takes it away, 3 is new, and 0·xx leaves no trace.
#guard sameTerms (NPoly.insert (3, [0, 1]) [(2, [1, 0]), (4, [0, 1])]) [(2, [1, 0]), (7, [0, 1])]
#guard sameTerms (NPoly.insert (-4, [0, 1]) [(2, [1, 0]), (4, [0, 1])]) [(2, [1, 0])]
#guard sameTerms (NPoly.insert (-2, [1, 0]) [(2, [1, 0]), (4, [0, 1])]) [(4, [0, 1])]
#guard sameTerms (NPoly.insert (3, []) [(2, [1, 0]), (4, [0, 1])]) [(2, [1, 0]), (4, [0, 1]), (3, [])]
#guard sameTerms (NPoly.insert (0, [0, 0]) [(2, [1, 0]), (4, [0, 1])]) [(2, [1, 0]), (4, [0, 1])]
#guard NPoly.insert (3, [0]) [] = [(3, [0])]

-- (x + 2) + (3x + 5y − 2) = 4x + 5y.
#guard sameTerms (NPoly.add [(1, [0]), (2, [])] [(3, [0]), (5, [1]), (-2, [])]) [(4, [0]), (5, [1])]
#guard sameTerms (NPoly.add [] [(3, [0]), (5, [])]) [(3, [0]), (5, [])]
#guard sameTerms (NPoly.add [(3, [0]), (5, [])] []) [(3, [0]), (5, [])]
#guard NPoly.neg [(3, [0]), (-5, [])] = [(-3, [0]), (5, [])]
-- (x + y)(x − 2y) = xx − 2xy + yx − 2yy.
#guard sameTerms (NPoly.mul [(1, [0]), (1, [1])] [(1, [0]), (-2, [1])])
  [(1, [0, 0]), (-2, [0, 1]), (1, [1, 0]), (-2, [1, 1])]
#guard NPoly.mul [] [(1, [0])] = []
#guard NPoly.mul [(1, [0])] [] = []
#guard NPoly.ofNat 0 = []
#guard NPoly.ofNat 3 = [(3, [])]
-- (x + 1)³, and (xy)² = xyxy.
#guard sameTerms (NPoly.pow [(1, [0]), (1, [])] 3) [(1, [0, 0, 0]), (3, [0, 0]), (3, [0]), (1, [])]
#guard NPoly.pow [(1, [0, 1])] 2 = [(1, [0, 1, 0, 1])]
#guard NPoly.pow [(1, [0, 1])] 0 = [(1, [])]

#guard (NExpr.atom 2).toPoly = [(1, [2])]
#guard (NExpr.num 4).toPoly = [(4, [])]
#guard sameTerms (NExpr.add (.atom 0) (.atom 1)).toPoly [(1, [0]), (1, [1])]
#guard (NExpr.mul (.atom 0) (.atom 1)).toPoly = [(1, [0, 1])]
#guard (NExpr.neg (.atom 0)).toPoly = [(-1, [0])]
#guard sameTerms (NExpr.sub (.atom 0) (.atom 1)).toPoly [(1, [0]), (-1, [1])]
#guard (NExpr.sub (.atom 0) (.atom 0)).toPoly = []
#guard (NExpr.pow (.mul (.atom 0) (.atom 1)) 2).toPoly = [(1, [0, 1, 0, 1])]

-- xy is not yx. So (x + y)² is xx + xy + yx + yy, and not xx + 2xy + yy.
#guard ¬ (NExpr.mul (.atom 0) (.atom 1)).check (.mul (.atom 1) (.atom 0))
#guard (NExpr.pow (.add (.atom 0) (.atom 1)) 2).check
  (.add (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 1)))
    (.add (.mul (.atom 1) (.atom 0)) (.mul (.atom 1) (.atom 1))))
#guard ¬ (NExpr.pow (.add (.atom 0) (.atom 1)) 2).check
  (.add (.add (.mul (.atom 0) (.atom 0)) (.mul (.num 2) (.mul (.atom 0) (.atom 1)))) (.mul (.atom 1) (.atom 1)))
#guard ¬ (NExpr.atom 0).check (.neg (.atom 0))
#guard ¬ (NExpr.num 0).check (.atom 0)

/-! ### What words mean

Read in the two-by-two matrices, where order matters. Lean asks for the ring laws before it will read a word there, so they
come first; each is checked entry by entry. -/

section Matrices
open CircleOp TwoByTwoMatrix

/-- Checks a law of matrices in each of the four entries. -/
local macro "check_entries " law:term : tactic => `(tactic| (
  show $law
  simp only [add, mul, neg, sub, scalar, TwoByTwoMatrix.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring))

private instance : Lean.Grind.Ring (TwoByTwoMatrix Int) where
  add := add
  mul := mul
  neg := neg
  sub := sub
  natCast := ⟨fun n => scalar n⟩
  ofNat n := ⟨scalar n⟩
  nsmul := ⟨fun n a => mul (scalar (n : Int)) a⟩
  npow := ⟨fun a n => n.rec one fun _ b => mul b a⟩
  intCast := ⟨scalar⟩
  zsmul := ⟨fun n a => mul (scalar n) a⟩
  add_zero a := by check_entries add a (scalar 0) = ⟨a.1, a.2, a.3, a.4⟩
  add_comm a b := by check_entries add a b = add b a
  add_assoc a b c := by check_entries add (add a b) c = add a (add b c)
  mul_assoc a b c := by check_entries mul (mul a b) c = mul a (mul b c)
  mul_one a := by check_entries mul a (scalar 1) = ⟨a.1, a.2, a.3, a.4⟩
  one_mul a := by check_entries mul (scalar 1) a = ⟨a.1, a.2, a.3, a.4⟩
  left_distrib a b c := by check_entries mul a (add b c) = add (mul a b) (mul a c)
  right_distrib a b c := by check_entries mul (add a b) c = add (mul a c) (mul b c)
  zero_mul a := by check_entries mul (scalar 0) a = scalar 0
  mul_zero a := by check_entries mul a (scalar 0) = scalar 0
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  neg_add_cancel a := by check_entries add (neg a) a = scalar 0
  sub_eq_add_neg a b := by check_entries sub a b = add a (neg b)
  neg_zsmul i a := by check_entries mul (scalar (-i)) a = neg (mul (scalar i) a)
  ofNat_succ n := by
    show scalar ((n + 1 : Nat) : Int) = add (scalar (n : Int)) (scalar 1)
    simp only [add, scalar, Int.natCast_add, Int.natCast_one, Int.add_zero]

/-- x is [[1, 1], [0, 1]], y is [[1, 0], [1, 1]] and z is [[2, 0], [0, 5]]. -/
private def matrixOfLetter : Nat → TwoByTwoMatrix Int
  | 0 => ⟨1, 1, 0, 1⟩
  | 1 => ⟨1, 0, 1, 1⟩
  | _ => ⟨2, 0, 0, 5⟩

-- xy = [[2, 1], [1, 1]] and yx = [[1, 1], [1, 2]]. The empty word is 1.
#guard Word.denote matrixOfLetter [0, 1] = ⟨2, 1, 1, 1⟩
#guard Word.denote matrixOfLetter [1, 0] = ⟨1, 1, 1, 2⟩
#guard Word.denote matrixOfLetter [0, 1, 2] = ⟨4, 5, 2, 5⟩
#guard Word.denote matrixOfLetter [] = ⟨1, 0, 0, 1⟩
#guard NTerm.denote matrixOfLetter (-3, [0, 1]) = ⟨-6, -3, -3, -3⟩
-- xy − 2yx + 4.
#guard NPoly.denote matrixOfLetter [(1, [0, 1]), (-2, [1, 0]), (4, [])] = ⟨4, -1, -1, 1⟩
#guard NPoly.denote matrixOfLetter [] = ⟨0, 0, 0, 0⟩

#guard (NExpr.atom 2).denote matrixOfLetter = ⟨2, 0, 0, 5⟩
#guard (NExpr.num 7).denote matrixOfLetter = ⟨7, 0, 0, 7⟩
#guard (NExpr.add (.atom 0) (.atom 2)).denote matrixOfLetter = ⟨3, 1, 0, 6⟩
#guard (NExpr.mul (.atom 0) (.atom 1)).denote matrixOfLetter = ⟨2, 1, 1, 1⟩
#guard (NExpr.mul (.atom 1) (.atom 0)).denote matrixOfLetter = ⟨1, 1, 1, 2⟩
#guard (NExpr.neg (.atom 2)).denote matrixOfLetter = ⟨-2, 0, 0, -5⟩
#guard (NExpr.sub (.atom 0) (.atom 2)).denote matrixOfLetter = ⟨-1, 1, 0, -4⟩
#guard (NExpr.pow (.atom 0) 3).denote matrixOfLetter = ⟨1, 3, 0, 1⟩

end Matrices

/-! ## Any one operation that can be regrouped and reordered: `constructive_ac` -/

-- A letter by its number, and what to hand back past the end of the list.
#guard atomAt 9 [4, 5, 6] 0 = 4
#guard atomAt 9 [4, 5, 6] 2 = 6
#guard atomAt 9 [4, 5, 6] 3 = 9
#guard atomAt 9 [] 0 = 9

-- a − (b − 1) with a = 2 and b = 3, where "−" is the operation and 1 stands in for the unit. And (a − b) − a.
#guard (ACExpr.op (.atom 0) (.op (.atom 1) .unit)).denote (· - ·) 1 (valueOfLetter (R := Int)) = 0
#guard (ACExpr.op (.op (.atom 0) (.atom 1)) (.atom 0)).denote (· - ·) 1 (valueOfLetter (R := Int)) = -3
#guard ACExpr.unit.denote (· - ·) 1 (valueOfLetter (R := Int)) = 1
#guard (ACExpr.op (.op (.atom 0) .unit) (.op (.atom 2) (.atom 1))).leaves = [0, 2, 1]
#guard ACExpr.unit.leaves = []
#guard (ACExpr.op (.atom 0) (.atom 1)).noUnit
#guard ¬ (ACExpr.op (.atom 0) .unit).noUnit
#guard ¬ (ACExpr.op .unit (.atom 0)).noUnit

-- 10 − 4, and one of them missing.
#guard acJoin (· - ·) (some (10 : Int)) (some 4) = some 6
#guard acJoin (· - ·) none (some (4 : Int)) = some 4
#guard acJoin (· - ·) (some (10 : Int)) none = some 10
#guard acJoin (· - ·) (none : Option Int) none = none
-- Folded from the right: 2 − (3 − 5) = 4.
#guard acList (· - ·) (valueOfLetter (R := Int)) [0, 1, 2] = some 4
#guard acList (· - ·) (valueOfLetter (R := Int)) [1] = some 3
#guard acList (· - ·) (valueOfLetter (R := Int)) [] = none

#guard acRemove 2 [1, 2, 3, 2] = some [1, 3, 2]
#guard acRemove 4 [1, 2, 3, 2] = none
#guard acRemove 2 [] = none
#guard acSameBag [1, 2, 2] [2, 1, 2]
#guard ¬ acSameBag [1, 2, 2] [1, 1, 2]
#guard ¬ acSameBag [1] [1, 1]
#guard ¬ acSameBag [1, 1] [1]
#guard ¬ acSameBag [] [1]
#guard ¬ acSameBag [1] []
#guard acSameBag [] []
