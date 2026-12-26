/-
  Tests of Lean_9_2_5__ConstructiveRing: the arithmetic behind the ring provers. Each prover reads both sides of an
  equation into sums of products and checks that they cancel. Tested here are the sums and products with a minus, without one,
  and with the order of the factors kept; the lists behind `constructive_ac`; the search for a contradiction between
  comparisons, behind `constructive_linarith`; and the division behind `constructive_field`. How tests work here:
  docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction

open Moves.ConstructiveRing

/-! ## Products of letters, as the list of their exponents: x is letter 0, y letter 1, z letter 2 -/

-- x·y² times x³·z⁴ is x⁴·y²·z⁴, whichever is longer, and 1 is the empty list.
#guard Mon.mul [1, 2] [3, 0, 4] = [4, 2, 4]
#guard Mon.mul [3, 0, 4] [1, 2] = [4, 2, 4]
#guard Mon.mul [1, 2] [] = [1, 2]
#guard Mon.mul [] [1, 2] = [1, 2]
#guard Mon.atom 0 = [1]
#guard Mon.atom 2 = [0, 0, 1]

-- The order: exponent by exponent, and where one list runs out first, it comes first.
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
-- (x + y)(x + y), with the middle written twice.
#guard sameTerms (SPoly.mul [[1], [0, 1]] [[1], [0, 1]]) [[2], [1, 1], [1, 1], [0, 2]]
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
#guard ¬ (SExpr.atom 0).check (.atom 1)
#guard (SExpr.mul (.num 0) (.atom 0)).check (.num 0)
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
#guard (NExpr.sub (.atom 0) (.atom 0)).check (.num 0)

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
#guard acRemove 4 [2, 5, 4] = some [2, 5]
#guard acRemove 2 [] = none
#guard acSameBag [1, 2, 2] [2, 1, 2]
#guard ¬ acSameBag [1, 2, 2] [1, 1, 2]
#guard ¬ acSameBag [1] [1, 1]
#guard ¬ acSameBag [1, 1] [1]
#guard ¬ acSameBag [] [1]
#guard ¬ acSameBag [1] []
#guard acSameBag [] []

/-! ## Comparisons of whole numbers: `constructive_linarith`

A linear form is a list of coefficients, one for each letter, and a constant: 2x − 3y + 5 is ⟨#[2, -3], 5⟩. A fact says that
its form is at least 0. -/

/-- A linear form as its coefficients and its constant, so that two can be compared. -/
private def formAsPair (f : LinForm) : List Int × Int := (f.coeffs.toList, f.const)

-- A letter past the end has coefficient 0.
#guard (LinForm.mk #[2, -3] 5).get 0 = 2
#guard (LinForm.mk #[2, -3] 5).get 1 = -3
#guard (LinForm.mk #[2, -3] 5).get 2 = 0
#guard formAsPair (LinForm.scale (-2) ⟨#[2, -3], 5⟩) = ([-4, 6], -10)
#guard formAsPair (LinForm.add ⟨#[2, -3], 5⟩ ⟨#[1, 4, 7], -2⟩) = ([3, 1, 7], 3)
#guard formAsPair (LinForm.add ⟨#[1, 4, 7], -2⟩ ⟨#[2, -3], 5⟩) = ([3, 1, 7], 3)
#guard formAsPair (LinForm.atom 0) = ([1], 0)
#guard formAsPair (LinForm.atom 2) = ([0, 0, 1], 0)
#guard formAsPair (LinForm.const' 7) = ([], 7)
#guard (LinForm.mk #[0, 0] 5).isConst
#guard (LinForm.const' 7).isConst
#guard ¬ (LinForm.mk #[0, 3] 5).isConst
#guard ¬ (LinForm.mk #[3, 0] 0).isConst

-- The search hands back how often to take each fact so that the sum is a negative number.
-- 3 ≤ x and x ≤ 2: once each. 2x ≤ 3 and 5 ≤ 3x: three times and twice, 9 − 10. 9 ≤ 4x and 2x ≤ 4: once and twice, 8 − 9.
#guard fourierMotzkin #[⟨⟨#[1], -3⟩, #[1, 0]⟩, ⟨⟨#[-1], 2⟩, #[0, 1]⟩] 1 = some #[1, 1]
#guard fourierMotzkin #[⟨⟨#[-2], 3⟩, #[1, 0]⟩, ⟨⟨#[3], -5⟩, #[0, 1]⟩] 1 = some #[3, 2]
#guard fourierMotzkin #[⟨⟨#[4], -9⟩, #[1, 0]⟩, ⟨⟨#[-2], 4⟩, #[0, 1]⟩] 1 = some #[1, 2]
-- x ≤ y, 4 ≤ x and y ≤ 3, and with a fact in between that isn't needed.
#guard fourierMotzkin #[⟨⟨#[-1, 1], 0⟩, #[1, 0, 0]⟩, ⟨⟨#[1], -4⟩, #[0, 1, 0]⟩, ⟨⟨#[0, -1], 3⟩, #[0, 0, 1]⟩] 2 = some #[1, 1, 1]
#guard fourierMotzkin #[⟨⟨#[1], -3⟩, #[1]⟩, ⟨⟨#[0, 1], 0⟩, #[0, 1]⟩, ⟨⟨#[-1], 2⟩, #[0, 0, 1]⟩] 2 = some #[1, 0, 1]
#guard fourierMotzkin #[⟨⟨#[-1], 2⟩, #[1]⟩, ⟨⟨#[0, 1], 0⟩, #[0, 1]⟩, ⟨⟨#[1], -3⟩, #[0, 0, 1]⟩] 2 = some #[1, 0, 1]
-- y ≤ x, x ≤ 3 and 4 ≤ y: taking x out leaves y ≤ 3, which taking y out needs. With x ≤ y, 4 ≤ x, 0 ≤ x and y ≤ 3 it leaves
-- 4 ≤ y and 0 ≤ y, and only the first of the two is of use.
#guard fourierMotzkin #[⟨⟨#[1, -1], 0⟩, #[1, 0, 0]⟩, ⟨⟨#[-1], 3⟩, #[0, 1, 0]⟩, ⟨⟨#[0, 1], -4⟩, #[0, 0, 1]⟩] 2 =
  some #[1, 1, 1]
#guard fourierMotzkin #[⟨⟨#[-1, 1], 0⟩, #[1, 0, 0, 0]⟩, ⟨⟨#[1], -4⟩, #[0, 1, 0, 0]⟩, ⟨⟨#[1], 0⟩, #[0, 0, 1, 0]⟩,
  ⟨⟨#[0, -1], 3⟩, #[0, 0, 0, 1]⟩] 2 = some #[1, 1, 0, 1]
-- With three letters, x ≤ z, 4 ≤ x and z ≤ 3: taking x out leaves 4 ≤ z, which has to last while y is taken out.
#guard fourierMotzkin #[⟨⟨#[-1, 0, 1], 0⟩, #[1, 0, 0]⟩, ⟨⟨#[1], -4⟩, #[0, 1, 0]⟩, ⟨⟨#[0, 0, -1], 3⟩, #[0, 0, 1]⟩] 3 =
  some #[1, 1, 1]
-- 0 ≤ −1 needs no search. Nothing is wrong with 0 ≤ 0, with 3 ≤ x ≤ 5, or with 2 ≤ x ≤ 2.
#guard fourierMotzkin #[⟨⟨#[0], 0⟩, #[1]⟩] 0 = none
#guard fourierMotzkin #[⟨⟨#[0], -1⟩, #[1]⟩] 0 = some #[1]
#guard fourierMotzkin #[⟨⟨#[1], -3⟩, #[1, 0]⟩, ⟨⟨#[-1], 5⟩, #[0, 1]⟩] 1 = none
#guard fourierMotzkin #[⟨⟨#[1], -2⟩, #[1, 0]⟩, ⟨⟨#[-1], 2⟩, #[0, 1]⟩] 1 = none
-- x ≤ y, 4 ≤ x and y ≤ 3 leave two facts after the first step. With room for two it goes on, and with room for one it gives up.
#guard fourierMotzkin #[⟨⟨#[-1, 1], 0⟩, #[1, 0, 0]⟩, ⟨⟨#[1], -4⟩, #[0, 1, 0]⟩, ⟨⟨#[0, -1], 3⟩, #[0, 0, 1]⟩] 2 2 =
  some #[1, 1, 1]
#guard fourierMotzkin #[⟨⟨#[-1, 1], 0⟩, #[1, 0, 0]⟩, ⟨⟨#[1], -4⟩, #[0, 1, 0]⟩, ⟨⟨#[0, -1], 3⟩, #[0, 0, 1]⟩] 2 1 = none

-- Rounded down, also below 0: 7 = 2·3 + 1 and −7 = 2·(−4) + 1.
#guard floorDivMod 7 2 = (3, 1)
#guard floorDivMod (-7) 2 = (-4, 1)
#guard floorDivMod 6 2 = (3, 0)
#guard floorDivMod (-6) 2 = (-3, 0)
#guard floorDivMod (-1) 3 = (-1, 2)
#guard floorDivMod 0 3 = (0, 0)

/-- How a fact of the rounding search was made, written out. -/
private def historyWritten : TDeriv → String
  | .inp i => s!"fact {i}"
  | .lin a p b q => s!"({a}·{historyWritten p} + {b}·{historyWritten q})"
  | .tight p => s!"rounded {historyWritten p}"

/-- A fact of the rounding search as its coefficients, its constant and how it was made. -/
private def factWritten (f : SFact) : (List Int × Int) × String := (formAsPair f.form, historyWritten f.d)

-- 0 ≤ 4x − 6y + 7 says 0 ≤ 2x − 3y + 3, and with −7 the constant is −4. Without a common factor nothing changes.
#guard factWritten (SFact.tighten ⟨⟨#[4, -6], 7⟩, .inp 0⟩) = (([2, -3], 3), "rounded fact 0")
#guard factWritten (SFact.tighten ⟨⟨#[4, -6], -7⟩, .inp 0⟩) = (([2, -3], -4), "rounded fact 0")
#guard factWritten (SFact.tighten ⟨⟨#[6, 10, 15], 7⟩, .inp 0⟩) = (([6, 10, 15], 7), "fact 0")
#guard factWritten (SFact.tighten ⟨⟨#[], -5⟩, .inp 0⟩) = (([], -5), "fact 0")

-- 2x = 2y + 1 has no whole-number answer. Rounding finds it: x − y ≥ 1 and y − x ≥ 0. Without rounding nothing is wrong.
#guard (tightSearchForms #[⟨#[2, -2], -1⟩, ⟨#[-2, 2], 1⟩] 2).map factWritten =
  some (([0, 0], -1), "(1·rounded fact 0 + 1·rounded fact 1)")
#guard fourierMotzkin #[⟨⟨#[2, -2], -1⟩, #[1, 0]⟩, ⟨⟨#[-2, 2], 1⟩, #[0, 1]⟩] 2 = none
-- 2x ≤ 3 and 5 ≤ 3x: rounded, x ≤ 1 and 2 ≤ x.
#guard (tightSearchForms #[⟨#[-2], 3⟩, ⟨#[3], -5⟩] 1).map factWritten =
  some (([0], -1), "(1·rounded fact 1 + 1·rounded fact 0)")
-- 3y ≤ 4x, 2x ≤ 3y and y ≤ −1. The first and twice the second give 0 ≤ 3y, which is rounded to 0 ≤ y. That leaves two facts,
-- so it needs room for two.
#guard [1500, 2, 1].map (fun room =>
    (tightSearchForms #[⟨#[4, -3], 0⟩, ⟨#[-2, 3], 0⟩, ⟨#[0, -1], -1⟩] 2 room).map factWritten) =
  [some (([0, 0], -1), "(1·rounded (1·fact 0 + 2·fact 1) + 1·fact 2)"),
   some (([0, 0], -1), "(1·rounded (1·fact 0 + 2·fact 1) + 1·fact 2)"), none]
-- 0 ≤ x + 2y, 5 ≤ x − 2y and x ≤ 2. Taking y out first makes one new fact, and taking x out makes two, so y goes first.
#guard (tightSearchForms #[⟨#[1, 2], 0⟩, ⟨#[1, -2], -5⟩, ⟨#[-1], 2⟩] 2).map factWritten =
  some (([0, 0], -1), "(1·rounded (1·fact 0 + 1·fact 1) + 1·fact 2)")
-- Taking x out would make four new facts (two of these say at least, two at most), and taking y out makes three.
#guard (tightSearchForms #[⟨#[1, 2], 0⟩, ⟨#[1], -3⟩, ⟨#[-1, 2], 0⟩, ⟨#[-1, -2], 5⟩, ⟨#[0, 1], -1⟩] 2).map factWritten =
  some (([0, 0], -1), "(1·fact 1 + 1·rounded (1·fact 2 + 1·fact 3))")
-- 5y ≤ 6x and 9x ≤ 8y: x goes away with three of the first and two of the second, since 6 and 9 share a 3.
#guard (tightSearchForms #[⟨#[6, -5], 0⟩, ⟨#[-9, 8], 0⟩, ⟨#[0, -1], -1⟩] 2).map factWritten =
  some (([0, 0], -1), "(1·(3·fact 0 + 2·fact 1) + 1·fact 2)")
-- y + 1 ≤ 3x, 2x + 1 ≤ y and y ≤ 4: twice the first and three times the second give 5 ≤ y.
#guard (tightSearchForms #[⟨#[3, -1], -1⟩, ⟨#[-2, 1], -1⟩, ⟨#[0, -1], 4⟩] 2).map factWritten =
  some (([0, 0], -1), "(1·(2·fact 0 + 3·fact 1) + 1·fact 2)")
-- x ≤ y ≤ z, z ≤ 3 and 4 ≤ x, with three more facts that aren't needed: 3 ≤ x, 2 ≤ x and z ≤ 9. Taking x out makes three new
-- facts, y one and z two, so y goes first, then z, then x.
#guard (tightSearchForms #[⟨#[-1, 1], 0⟩, ⟨#[0, -1, 1], 0⟩, ⟨#[1], -4⟩, ⟨#[0, 0, -1], 3⟩, ⟨#[1], -3⟩, ⟨#[1], -2⟩,
    ⟨#[0, 0, -1], 9⟩] 3).map factWritten =
  some (([0, 0, 0], -1), "(1·fact 2 + 1·(1·(1·fact 0 + 1·fact 1) + 1·fact 3))")
-- The same with y and z trading places, so that the letter with the fewest new facts is the last one.
#guard (tightSearchForms #[⟨#[-1, 0, 1], 0⟩, ⟨#[0, 1, -1], 0⟩, ⟨#[1], -4⟩, ⟨#[0, -1], 3⟩, ⟨#[1], -3⟩, ⟨#[1], -2⟩,
    ⟨#[0, -1], 9⟩] 3).map factWritten =
  some (([0, 0, 0], -1), "(1·fact 2 + 1·(1·(1·fact 0 + 1·fact 1) + 1·fact 3))")
-- x = 2y + 1 and x = 2z + 2: no number is both odd and even. An equality in x lets x go first, though y makes fewer facts.
#guard (tightSearchForms #[⟨#[1, -2], -1⟩, ⟨#[-1, 2], 1⟩, ⟨#[1, 0, -2], -2⟩, ⟨#[-1, 0, 2], 2⟩] 3).any fun f =>
  f.form.isConst && f.form.const < 0
#guard (tightSearchForms #[⟨#[0], -1⟩] 0).map factWritten = some (([0], -1), "fact 0")
#guard (tightSearchForms #[⟨#[0], 0⟩] 0).isNone
#guard (tightSearchForms #[⟨#[2, -2], 0⟩, ⟨#[-2, 2], 0⟩] 2).isNone

/-! ## Comparisons of fractions: first the numbers under the line are cleared -/

open Moves

#guard (FExpr.atom 2).denote (α := Fraction) valueOfLetter = 5
#guard (FExpr.num 7).denote (α := Fraction) valueOfLetter = 7
#guard (FExpr.add (.atom 0) (.atom 2)).denote (α := Fraction) valueOfLetter = 7
#guard (FExpr.mul (.atom 0) (.atom 2)).denote (α := Fraction) valueOfLetter = 10
#guard (FExpr.neg (.atom 0)).denote (α := Fraction) valueOfLetter = -2
#guard (FExpr.sub (.atom 0) (.atom 2)).denote (α := Fraction) valueOfLetter = -3
#guard (FExpr.pow (.atom 1) 4).denote (α := Fraction) valueOfLetter = 81
#guard (FExpr.invNum 7).denote (α := Fraction) valueOfLetter = 1 / 7
#guard (FExpr.invAtom 2).denote (α := Fraction) valueOfLetter = 1 / 5
#guard (FExpr.divNum (.atom 0) 7).denote (α := Fraction) valueOfLetter = 2 / 7
#guard (FExpr.divAtom (.atom 0) 2).denote (α := Fraction) valueOfLetter = 2 / 5
-- Each letter is followed by its inverse: x, 1/x, y, 1/y, z, 1/z.
#guard (List.range 6).map (extEnv (α := Fraction) valueOfLetter) = [2, 1 / 2, 3, 1 / 3, 5, 1 / 5]

#guard (numProd [2, 3, 5]).denote (α := Int) valueOfLetter = 30
#guard (numProd []).denote (α := Int) valueOfLetter = 1
#guard repeatList [1, 2] 3 = [1, 2, 1, 2, 1, 2]
#guard repeatList [1, 2] 1 = [1, 2]
#guard repeatList [1, 2] 0 = []
#guard allPos [1, 2]
#guard allPos []
#guard ¬ allPos [2, 0]
#guard ¬ allPos [0, 2]

/-- Whether clearing e gives these numbers under the line and this on top, where x is letter 0, 1/x letter 1 and y letter 2. -/
private def clearedGives (e : FExpr) (under : List Nat) (top : RExpr) : Bool := e.clear.1 = under && e.clear.2.check top

#guard clearedGives (.atom 1) [] (.atom 2)
#guard clearedGives (.num 7) [] (.num 7)
-- x/2 + y/3 = (3x + 2y)/6, x/2 − y/3 = (3x − 2y)/6, x/2 · y/3 = xy/6 and (x/2)³ = x³/8.
#guard clearedGives (.add (.divNum (.atom 0) 2) (.divNum (.atom 1) 3)) [2, 3] (.add (.mul (.num 3) (.atom 0)) (.mul (.num 2)
  (.atom 2)))
#guard clearedGives (.sub (.divNum (.atom 0) 2) (.divNum (.atom 1) 3)) [2, 3] (.sub (.mul (.num 3) (.atom 0)) (.mul (.num 2)
  (.atom 2)))
#guard clearedGives (.mul (.divNum (.atom 0) 2) (.divNum (.atom 1) 3)) [2, 3] (.mul (.atom 0) (.atom 2))
#guard clearedGives (.pow (.divNum (.atom 0) 2) 3) [2, 2, 2] (.pow (.atom 0) 3)
#guard clearedGives (.neg (.divNum (.atom 0) 2)) [2] (.neg (.atom 0))
#guard clearedGives (.invNum 4) [4] (.num 1)
#guard clearedGives (.divNum (.divNum (.atom 0) 2) 3) [2, 3] (.atom 0)
-- 1/y stays as a letter of its own.
#guard clearedGives (.invAtom 1) [] (.atom 3)
#guard clearedGives (.divAtom (.divNum (.atom 0) 2) 1) [2] (.mul (.atom 0) (.atom 3))
#guard clearedGives (.invAtom 0) [] (.atom 1)
#guard clearedGives (.divAtom (.atom 1) 2) [] (.mul (.atom 2) (.atom 5))
-- Dividing by 0 gives 0, by convention.
#guard clearedGives (.invNum 0) [] (.num 0)
#guard clearedGives (.divNum (.atom 0) 0) [] (.num 0)

/-! For the search a product is the list of its letters in order: x·x·y is [0, 0, 1]. -/

#guard sortAtoms [2, 0, 1, 0] = [0, 0, 1, 2]
#guard sortAtoms [] = []
#guard sortAtoms.insert 1 [0, 2] = [0, 1, 2]
#guard sortAtoms.insert 5 [0, 2] = [0, 2, 5]
#guard sortAtoms.insert 3 [] = [3]
-- Into 2x + 3y: 4y joins the 3y, −3y takes it away, 5xy is new, and 0 leaves no trace.
#guard sameTerms (MPoly.addTerm [([0], 2), ([1], 3)] [1] 4) [([0], 2), ([1], 7)]
#guard sameTerms (MPoly.addTerm [([0], 2), ([1], 3)] [1] (-3)) [([0], 2)]
#guard sameTerms (MPoly.addTerm [([0], 2), ([1], 3)] [0, 1] 5) [([0], 2), ([1], 3), ([0, 1], 5)]
#guard sameTerms (MPoly.addTerm [([0], 2), ([1], 3)] [0, 1] 0) [([0], 2), ([1], 3)]
#guard sameTerms (MPoly.add [([0], 2), ([1], 3)] [([1], -3), ([], 4), ([0], 1)]) [([0], 3), ([], 4)]
#guard sameTerms (MPoly.scale (-2) [([0], 2), ([1], 3)]) [([0], -4), ([1], -6)]
#guard MPoly.scale 0 [([0], 2), ([1], 3)] = []
-- (x + y)(x − 2y) = x² − xy − 2y².
#guard sameTerms (MPoly.mul [([0], 1), ([1], 1)] [([0], 1), ([1], -2)]) [([0, 0], 1), ([0, 1], -1), ([1, 1], -2)]
#guard MPoly.mul [] [([0], 1)] = []
-- (x − 2)·y + (−x)² + 3 = x² + xy − 2y + 3.
#guard sameTerms
  (RExpr.add (.add (.mul (.sub (.atom 0) (.num 2)) (.atom 1)) (.pow (.neg (.atom 0)) 2)) (.num 3)).mpoly
  [([0, 0], 1), ([0, 1], 1), ([1], -2), ([], 3)]
#guard (RExpr.num 0).mpoly = []
#guard (RExpr.neg (.atom 0)).mpoly = [([0], -1)]

/-- What the search over fractions found: how often to take each fact, and whether the sum is said to be above 0. -/
private def multiplesAndStrictness (f : FLinFact) : List Nat × Bool := (f.comb.toList, f.strict)

-- The last entry says whether the fact is strict. 0 < x and x ≤ 0 clash, either way round; 0 ≤ x and x ≤ 0 don't.
#guard (fourierMotzkinF #[⟨⟨#[1], 0⟩, #[1, 0], true⟩, ⟨⟨#[-1], 0⟩, #[0, 1], false⟩] 1).map multiplesAndStrictness =
  some ([1, 1], true)
#guard (fourierMotzkinF #[⟨⟨#[1], 0⟩, #[1, 0], false⟩, ⟨⟨#[-1], 0⟩, #[0, 1], true⟩] 1).map multiplesAndStrictness =
  some ([1, 1], true)
#guard (fourierMotzkinF #[⟨⟨#[1], 0⟩, #[1, 0], false⟩, ⟨⟨#[-1], 0⟩, #[0, 1], false⟩] 1).isNone
-- 2x ≤ 3 and 5 ≤ 3x: three times and twice. 9 ≤ 4x and 2x ≤ 4: once and twice.
#guard (fourierMotzkinF #[⟨⟨#[-2], 3⟩, #[1, 0], false⟩, ⟨⟨#[3], -5⟩, #[0, 1], false⟩] 1).map multiplesAndStrictness =
  some ([3, 2], false)
#guard (fourierMotzkinF #[⟨⟨#[4], -9⟩, #[1, 0], false⟩, ⟨⟨#[-2], 4⟩, #[0, 1], false⟩] 1).map multiplesAndStrictness =
  some ([1, 2], false)
-- x < y, 4 ≤ x and y ≤ 4, with room for as many facts as it needs, for two, and for one, where it gives up.
#guard (fourierMotzkinF #[⟨⟨#[-1, 1], 0⟩, #[1], true⟩,
    ⟨⟨#[1], -4⟩, #[0, 1], false⟩, ⟨⟨#[0, -1], 4⟩, #[0, 0, 1], false⟩] 2).map
  multiplesAndStrictness = some ([1, 1, 1], true)
#guard (fourierMotzkinF #[⟨⟨#[-1, 1], 0⟩, #[1], true⟩,
    ⟨⟨#[1], -4⟩, #[0, 1], false⟩, ⟨⟨#[0, -1], 4⟩, #[0, 0, 1], false⟩] 2 2).map
  multiplesAndStrictness = some ([1, 1, 1], true)
#guard (fourierMotzkinF #[⟨⟨#[-1, 1], 0⟩, #[1], true⟩,
    ⟨⟨#[1], -4⟩, #[0, 1], false⟩, ⟨⟨#[0, -1], 4⟩, #[0, 0, 1], false⟩] 2 1).isNone
-- y < x, x ≤ 3 and 3 ≤ y: taking x out leaves y < 3, which taking y out needs. And x < z, 4 ≤ x and z ≤ 4, as above.
#guard (fourierMotzkinF #[⟨⟨#[1, -1], 0⟩, #[1], true⟩,
    ⟨⟨#[-1], 3⟩, #[0, 1], false⟩, ⟨⟨#[0, 1], -3⟩, #[0, 0, 1], false⟩] 2).map
  multiplesAndStrictness = some ([1, 1, 1], true)
#guard (fourierMotzkinF #[⟨⟨#[-1, 0, 1], 0⟩, #[1], true⟩,
    ⟨⟨#[1], -4⟩, #[0, 1], false⟩, ⟨⟨#[0, 0, -1], 4⟩, #[0, 0, 1], false⟩] 3).map
  multiplesAndStrictness = some ([1, 1, 1], true)
-- x ≤ y ≤ z, 4 ≤ x and z ≤ 3: once x is out three facts are left, and once y is out two, so room for three is enough.
#guard [3, 2].map (fun room => (fourierMotzkinF #[⟨⟨#[-1, 1], 0⟩, #[1], false⟩, ⟨⟨#[0, -1, 1], 0⟩, #[0, 1], false⟩,
    ⟨⟨#[1], -4⟩, #[0, 0, 1], false⟩, ⟨⟨#[0, 0, -1], 3⟩, #[0, 0, 0, 1], false⟩] 3 room).map multiplesAndStrictness) =
  [some ([1, 1, 1, 1], false), none]
-- 0 < 0 and 0 ≤ −1 need no search, and 0 ≤ 0 is fine.
#guard (fourierMotzkinF #[⟨⟨#[], 0⟩, #[1], true⟩] 0).map multiplesAndStrictness = some ([1], true)
#guard (fourierMotzkinF #[⟨⟨#[], -1⟩, #[1], false⟩] 0).map multiplesAndStrictness = some ([1], false)
#guard (fourierMotzkinF #[⟨⟨#[], 0⟩, #[1], false⟩] 0).isNone
-- So is 0 < 1, and so are 0 < x and x ≤ 5, which add up to 0 < 5.
#guard (fourierMotzkinF #[⟨⟨#[], 1⟩, #[1], true⟩] 0).isNone
#guard (fourierMotzkinF #[⟨⟨#[1], 0⟩, #[1, 0], true⟩, ⟨⟨#[-1], 5⟩, #[0, 1], false⟩] 1).isNone

/-! ## Letters under the line: `constructive_field` divides sums of products by the facts it knows -/

-- In x·z³: the power of each letter, x·y⁴·z³ with one letter's power made 0, and with one letter taken out.
#guard Field.Mon.degIn [1, 0, 3] 0 = 1
#guard Field.Mon.degIn [1, 0, 3] 2 = 3
#guard Field.Mon.degIn [1, 0, 3] 3 = 0
#guard Field.Mon.zeroIn [1, 4, 3] 0 = [0, 4, 3]
#guard Field.Mon.zeroIn [1, 4, 3] 1 = [1, 0, 3]
#guard Field.Mon.zeroIn [1, 4, 3] 3 = [1, 4, 3]
#guard Field.Mon.dropIn [1, 4, 3] 2 = [1, 4]
#guard Field.Mon.dropIn [1, 0, 3] 2 = [1]
#guard Field.Mon.dropIn [1, 4, 3] 1 = [1, 0, 3]
#guard Field.Mon.dropIn [5] 0 = []
#guard Field.Mon.deg [1, 0, 3] = 4
#guard Field.Mon.deg [] = 0

-- The higher total power comes first, then the higher power of the first letter that differs.
#guard Field.Mon.gt [1, 1, 1] [2]
#guard ¬ Field.Mon.gt [2] [1, 1, 1]
#guard Field.Mon.gt [2, 1] [1, 2]
#guard ¬ Field.Mon.gt [1, 2] [2, 1]
#guard Field.Mon.gt [1, 0, 1] [0, 2]
#guard Field.Mon.gt [1, 1] [1, 0, 1]
#guard ¬ Field.Mon.gt [1, 0, 1] [1, 1]
#guard ¬ Field.Mon.gt [2, 1] [2, 1]
-- The first letter that differs is the second one here: y² comes before y·z.
#guard Field.Mon.gt [0, 2] [0, 1, 1]
-- x·y² divides x·y³·z and leaves y·z. It doesn't divide x²·y.
#guard Field.Mon.dvd [1, 2] [1, 3, 1]
#guard ¬ Field.Mon.dvd [1, 2] [2, 1]
#guard ¬ Field.Mon.dvd [2, 1] [1, 2]
#guard ¬ Field.Mon.dvd [0, 0, 1] [1, 1]
#guard Field.Mon.dvd [] [1]
#guard Field.Mon.quot [1, 3, 1] [1, 2] = [0, 1, 1]
#guard Field.Mon.quot [2, 3] [1, 3] = [1]
#guard Field.Mon.quot [2, 3] [2, 3] = []
#guard Field.Mon.lcmM [2, 0, 1] [1, 3] = [2, 3, 1]
#guard Field.Mon.lcmM [1, 3] [2, 0, 1] = [2, 3, 1]
#guard Field.Mon.lcmM [] [1, 3] = [1, 3]
#guard Field.Mon.lcmM [1, 3] [] = [1, 3]

-- In x³ + x²y the highest power of x is 3, of y is 1 and of z is 0.
#guard Field.Poly.degIn [(1, [3]), (1, [2, 1])] 0 = 3
#guard Field.Poly.degIn [(1, [3]), (1, [2, 1])] 1 = 1
#guard Field.Poly.degIn [(1, [3]), (1, [2, 1])] 2 = 0
-- 2x²y + 5x² + 3x + 7 is (2y + 5)·x² + 3·x + 7.
#guard sameTerms (Field.Poly.coeffIn [(2, [2, 1]), (5, [2]), (3, [1]), (7, [])] 0 2) [(2, [0, 1]), (5, [])]
#guard Field.Poly.coeffIn [(2, [2, 1]), (5, [2]), (3, [1]), (7, [])] 0 1 = [(3, [])]
#guard Field.Poly.coeffIn [(2, [2, 1]), (5, [2]), (3, [1]), (7, [])] 0 0 = [(7, [])]
#guard Field.Poly.coeffIn [(2, [2, 1]), (5, [2]), (3, [1]), (7, [])] 0 3 = []
-- By the powers of y instead, the part of 2x²y + 5x² that y multiplies is 2x².
#guard Field.Poly.coeffIn [(2, [2, 1]), (5, [2])] 1 1 = [(2, [2])]
#guard Field.Poly.atomPow 1 3 = [(1, [0, 3])]
#guard Field.Poly.atomPow 1 0 = [(1, [])]
#guard Field.Poly.atomPow 2 2 = [(1, [0, 0, 2])]
#guard Field.Poly.lead [(5, []), (3, [2]), (2, [1, 1])] = some (3, [2])
#guard Field.Poly.lead [(5, []), (2, [1, 1]), (3, [2])] = some (3, [2])
#guard Field.Poly.lead [] = none
-- 3x·(x − 2y) = 3x² − 6xy.
#guard sameTerms (Field.Poly.scaleBy 3 [1] [(1, [1]), (-2, [0, 1])]) [(3, [2]), (-6, [1, 1])]

/-- The same sums in the same places. -/
private def sameSums (found expected : List Poly) : Bool :=
  found.length = expected.length && (found.zip expected).all fun pair => sameTerms pair.1 pair.2

/-- The facts, each times its factor, added up. -/
private def combination (factors facts : List Poly) : Poly :=
  (factors.zip facts).foldl (fun total pair => Poly.add total (Poly.mul pair.1 pair.2)) []

-- By x − y and y − 1: x − 1 is one of each, and 2x² − 2xy is 2x of the first. x alone leaves 1 over.
#guard (Field.divideBy #[[(1, [1]), (-1, [0, 1])], [(1, [0, 1]), (-1, [])]] false 9 [(1, [1]), (-1, [])] #[[], []]).any
  fun factors => sameSums factors.toList [[(1, [])], [(1, [])]]
#guard (Field.divideBy #[[(1, [1]), (-1, [0, 1])], [(1, [0, 1]), (-1, [])]] false 9 [(2, [2]), (-2, [1, 1])] #[[], []]).any
  fun factors => sameSums factors.toList [[(2, [1])], []]
#guard (Field.divideBy #[[(1, [1]), (-1, [0, 1])], [(1, [0, 1]), (-1, [])]] false 9 [(1, [1])] #[[], []]).isNone
-- 6x is 3 of 2x, and x isn't a whole number of 2x. What was found before is kept: 5 + 3.
#guard Field.divideBy #[[(2, [1])]] false 9 [(6, [1])] #[[(5, [])]] = some #[[(8, [])]]
#guard (Field.divideBy #[[(2, [1])]] false 9 [(1, [1])] #[[]]).isNone
-- 3x isn't a whole number of 2x, so x is taken instead, three times. And 6x is −3 of −2x.
#guard Field.divideBy #[[(2, [1])], [(1, [1])]] false 9 [(3, [1])] #[[], []] = some #[[], [(3, [])]]
#guard Field.divideBy #[[(-2, [1])]] false 9 [(6, [1])] #[[]] = some #[[(-3, [])]]
-- An empty fact is passed over.
#guard Field.divideBy #[[], [(1, [1])]] false 9 [(1, [1])] #[[], []] = some #[[], [(1, [])]]
-- With two facts that would do, the first is taken, or the last when asked. Without steps left it gives up.
#guard Field.divideBy #[[(1, [1])], [(1, [1])]] false 9 [(1, [1])] #[[], []] = some #[[(1, [])], []]
#guard Field.divideBy #[[(1, [1])], [(1, [1])]] true 9 [(1, [1])] #[[], []] = some #[[], [(1, [])]]
#guard (Field.divideBy #[[(1, [1])]] false 0 [(1, [1])] #[[]]).isNone

/-! A sum with a record of how it was made from the facts. -/

/-- The same sum and the same record. -/
private def sameTracked (found : Field.Tracked) (sum : Poly) (record : List Poly) : Bool :=
  sameTerms found.1 sum && sameSums found.2.toList record

#guard sameTracked (Field.Tracked.scale (-2) [0, 1] ([(1, [1])], #[[(1, [])], [(3, [1])]]))
  [(-2, [1, 1])] [[(-2, [0, 1])], [(-6, [1, 1])]]
#guard sameTracked (Field.Tracked.sub ([(1, [1])], #[[(1, [])]]) ([(1, [0, 1])], #[[(5, [])], [(3, [])]]))
  [(1, [1]), (-1, [0, 1])] [[(-4, [])], [(-3, [])]]
#guard sameTracked (Field.Tracked.sub ([(1, [0, 1])], #[[(5, [])], [(3, [])]]) ([(1, [1])], #[[(1, [])]]))
  [(1, [0, 1]), (-1, [1])] [[(4, [])], [(3, [])]]

-- x² less x and then y times x − y leaves y². And 2·x less 2x − y leaves y, where the 2 is handed back.
#guard match Field.topReduce #[([(1, [1]), (-1, [0, 1])], #[[(1, [])]])] 9 1 ([(1, [2])], #[[]]) with
  | (scale, rest) => scale = 1 && sameTracked rest [(1, [0, 2])] [[(-1, [1]), (-1, [0, 1])]]
#guard match Field.topReduce #[([(2, [1]), (-1, [0, 1])], #[[(1, [])]])] 9 1 ([(1, [1])], #[[]]) with
  | (scale, rest) => scale = 2 && sameTracked rest [(1, [0, 1])] [[(-1, [])]]
-- The scale so far is kept, and an empty fact is passed over: 5 times 2, and 2·3x less 3 times 2x − y leaves 3y.
#guard match Field.topReduce #[([], #[[]]), ([(2, [1]), (-1, [0, 1])], #[[(1, [])]])] 9 5 ([(3, [1])], #[[]]) with
  | (scale, rest) => scale = 10 && sameTracked rest [(3, [0, 1])] [[(-3, [])]]
-- x³ takes three steps to y³. With two steps allowed it stops at x·y².
#guard match Field.topReduce #[([(1, [1]), (-1, [0, 1])], #[[(1, [])]])] 2 1 ([(1, [3])], #[[]]) with
  | (scale, rest) => scale = 1 && sameTracked rest [(1, [1, 2])] [[(-1, [2]), (-1, [1, 1])]]
#guard match Field.topReduce #[([(1, [1]), (-1, [0, 1])], #[[(1, [])]])] 0 1 ([(1, [2])], #[[]]) with
  | (scale, rest) => scale = 1 && sameTracked rest [(1, [2])] [[]]
#guard match Field.topReduce #[([(1, [1]), (-1, [0, 1])], #[[(1, [])]])] 0 5 ([(1, [2])], #[[]]) with
  | (scale, rest) => scale = 5 && sameTracked rest [(1, [2])] [[]]
-- 4x − 2y is twice 2x − y, so nothing is left. The scale goes from 5 to 5·2, and the record says 4 times the fact came off.
#guard match Field.topReduce #[([(2, [1]), (-1, [0, 1])], #[[(1, [])]])] 9 5 ([(4, [1]), (-2, [0, 1])], #[[]]) with
  | (scale, rest) => scale = 10 && sameTracked rest [] [[(-4, [])]]

-- xy − 1 and y² − x give one more fact, y times the first less x times the second: x² − y. After that nothing new comes.
#guard match (Field.complete #[([(1, [1, 1]), (-1, [])], #[[(1, [])], []]), ([(1, [0, 2]), (-1, [1])], #[[], [(1, [])]])]
    [(0, 1)] 99).toList with
  | [_, _, third] => sameTracked third [(1, [2]), (-1, [0, 1])] [[(1, [0, 1])], [(-1, [1])]]
  | _ => false

-- 2xy − 1 and 3y² − x, the second taken first: 2x times it less 3y times the other is −2x² + 3y.
#guard match (Field.complete #[([(2, [1, 1]), (-1, [])], #[[(1, [])], []]), ([(3, [0, 2]), (-1, [1])], #[[], [(1, [])]])]
    [(1, 0)] 2).toList with
  | [_, _, third] => sameTracked third [(-2, [2]), (3, [0, 1])] [[(-3, [0, 1])], [(2, [1])]]
  | _ => false
-- With the first taken first, 3y times it less 2x times the other is 2x² − 3y.
#guard match (Field.complete #[([(2, [1, 1]), (-1, [])], #[[(1, [])], []]), ([(3, [0, 2]), (-1, [1])], #[[], [(1, [])]])]
    [(0, 1)] 1).toList with
  | [_, _, third] => sameTracked third [(2, [2]), (-3, [0, 1])] [[(3, [0, 1])], [(-2, [1])]]
  | _ => false

/-- The sums that the completion of these facts holds, with this many steps allowed. The records are left empty. -/
private def completed (facts : List Poly) (pairs : List (Nat × Nat)) (steps : Nat) : List Poly :=
  (Field.complete (facts.map fun fact => (fact, #[])).toArray pairs steps).toList.map Prod.fst

-- The textbook pair x³ − 2xy and x²y − 2y² + x gives, one step each, −x², then 2xy, then 2y² − x, and nothing after that.
#guard sameSums (completed [[(1, [3]), (-2, [1, 1])], [(1, [2, 1]), (-2, [0, 2]), (1, [1])]] [(0, 1)] 99)
  [[(1, [3]), (-2, [1, 1])], [(1, [2, 1]), (-2, [0, 2]), (1, [1])], [(-1, [2])], [(2, [1, 1])], [(2, [0, 2]), (-1, [1])]]
#guard [0, 1, 2, 3].map (fun steps => (completed [[(1, [3]), (-2, [1, 1])], [(1, [2, 1]), (-2, [0, 2]), (1, [1])]]
  [(0, 1)] steps).length) = [2, 3, 4, 5]
-- x − y and x² − 1 give 1 − xy, and y times the first fact on top of that leaves 1 − y².
#guard sameSums (completed [[(1, [1]), (-1, [0, 1])], [(1, [2]), (-1, [])]] [(0, 1)] 99)
  [[(1, [1]), (-1, [0, 1])], [(1, [2]), (-1, [])], [(-1, [0, 2]), (1, [])]]
-- A pair that gives nothing takes a step too: with no letter shared (z), the same fact twice, or an empty fact.
#guard [[(1, [0, 0, 1])], [(1, [3]), (-2, [1, 1])], []].map (fun first => [1, 2].map fun steps => (completed
  [first, [(1, [3]), (-2, [1, 1])], [(1, [2, 1]), (-2, [0, 2]), (1, [1])]] [(0, 1), (1, 2)] steps).length) =
  [[3, 4], [3, 4], [3, 4]]
#guard [1, 2].map (fun steps => (completed [[], [(1, [3]), (-2, [1, 1])], [(1, [2, 1]), (-2, [0, 2]), (1, [1])]]
  [(1, 0), (1, 2)] steps).length) = [3, 4]

-- From x·u = 1, y·v = 1 and u = v follows x = y, by some combination of the three.
#guard (Field.groebnerCofactors
    #[[(1, [1, 0, 1]), (-1, [])], [(1, [0, 1, 0, 1]), (-1, [])], [(1, [0, 0, 1]), (-1, [0, 0, 0, 1])]]
    [(1, [1]), (-1, [0, 1])]).any fun (scale, factors) => scale ≠ 0 &&
  sameTerms (combination factors.toList
      [[(1, [1, 0, 1]), (-1, [])], [(1, [0, 1, 0, 1]), (-1, [])], [(1, [0, 0, 1]), (-1, [0, 0, 0, 1])]])
    [(scale, [1]), (-scale, [0, 1])]
-- Twice x − 1 is 2x − 2. The scale and the factors share no number: 2x − 2 is once 2x − 2, not twice of it by 2.
#guard Field.groebnerCofactors #[[(2, [1]), (-2, [])]] [(1, [1]), (-1, [])] = some (2, #[[(1, [])]])
#guard Field.groebnerCofactors #[[(2, [1]), (-2, [])]] [(2, [1]), (-2, [])] = some (1, #[[(1, [])]])
-- The same when the scale is negative: −1 times 2x − 2 is −2x + 2. And twice (2x − 1)(2y + 1) is 2y + 1 times 4x − 2.
#guard Field.groebnerCofactors #[[(-2, [1]), (2, [])]] [(2, [1]), (-2, [])] = some (-1, #[[(1, [])]])
#guard (Field.groebnerCofactors #[[(4, [1]), (-2, [])]] [(4, [1, 1]), (2, [1]), (-2, [0, 1]), (-1, [])]).any
  fun (scale, factors) => scale = 2 && sameSums factors.toList [[(2, [0, 1]), (1, [])]]
-- An empty fact is passed over, nothing is needed for 0, and x = 1 says nothing about y.
#guard Field.groebnerCofactors #[[], [(1, [1]), (-1, [])]] [(3, [1]), (-3, [])] = some (1, #[[], [(3, [])]])
#guard Field.groebnerCofactors #[[(1, [1]), (-1, [])]] [] = some (1, #[[]])
#guard (Field.groebnerCofactors #[[(1, [1]), (-1, [])]] [(1, [0, 1])]).isNone
-- v = 5, x·u = 1 and y·u = 1 give x = y, from the last two alone: y times the second less x times the third.
#guard (Field.groebnerCofactors
    #[[(1, [0, 0, 0, 1]), (-5, [])], [(1, [1, 0, 1]), (-1, [])], [(1, [0, 1, 1]), (-1, [])]]
    [(1, [1]), (-1, [0, 1])]).any fun (scale, factors) => scale ≠ 0 &&
  sameTerms (combination factors.toList
      [[(1, [0, 0, 0, 1]), (-5, [])], [(1, [1, 0, 1]), (-1, [])], [(1, [0, 1, 1]), (-1, [])]])
    [(scale, [1]), (-scale, [0, 1])]

-- With u = 1/x: x·u − 1 is once the tie x·u = 1, and x²·u² − 1 is (x·u + 1) times it. x alone isn't a multiple of it.
#guard Field.certify [(1, [1, 1]), (-1, [])] [(7, (1, [(1, [1])]))] = some [(7, [(1, [])])]
#guard match Field.certify [(1, [2, 2]), (-1, [])] [(7, (1, [(1, [1])]))] with
  | some [(7, factor)] => sameTerms factor [(1, [1, 1]), (1, [])]
  | _ => false
#guard (Field.certify [(1, [1])] [(7, (1, [(1, [1])]))]).isNone
-- Nor is x·u alone: the tie is used once, and x is left over.
#guard (Field.certify [(1, [1, 1])] [(7, (1, [(1, [1])]))]).isNone
-- The number that names a tie is only a name: 0 does as well as 7.
#guard Field.certify [(1, [1, 1]), (-1, [])] [(0, (1, [(1, [1])]))] = some [(0, [(1, [])])]
#guard Field.certify [] [] = some []
-- With v = 1/y: y²·v² − 1 is (y·v + 1) times the tie y·v = 1. A tie whose letter isn't there is passed over.
#guard match Field.certify [(1, [0, 0, 2, 2]), (-1, [])] [(5, (1, [(1, [1])])), (7, (3, [(1, [0, 0, 1])]))] with
  | some [(7, factor)] => sameTerms factor [(1, [0, 0, 1, 1]), (1, [])]
  | _ => false
-- x·u + y·v − 2 is (2 − x·u) times the tie of y and y·v times the tie of x.
#guard match Field.certify [(1, [1, 1]), (1, [0, 0, 1, 1]), (-2, [])] [(5, (3, [(1, [0, 0, 1])])), (7, (1, [(1, [1])]))] with
  | some [(5, first), (7, second)] => sameTerms first [(2, []), (-1, [1, 1])] && sameTerms second [(1, [0, 0, 1, 1])]
  | _ => false

-- 3x·u·y·v − 3 is 3 times the tie of y and 3y·v times the tie of x.
#guard match Field.certify [(3, [1, 1, 1, 1]), (-3, [])] [(5, (3, [(1, [0, 0, 1])])), (7, (1, [(1, [1])]))] with
  | some [(5, first), (7, second)] => sameTerms first [(3, [])] && sameTerms second [(3, [0, 0, 1, 1])]
  | _ => false
-- x²·u²·y·v − 1, with the tie of x used first, is (x·u + 1) times that tie and x²·u² times the tie of y.
#guard match Field.certify [(1, [2, 2, 1, 1]), (-1, [])] [(7, (1, [(1, [1])])), (5, (3, [(1, [0, 0, 1])]))] with
  | some [(7, first), (5, second)] => sameTerms first [(1, [1, 1]), (1, [])] && sameTerms second [(1, [2, 2])]
  | _ => false

/-! When dividing gets stuck, one letter is cleared from under the line first. The letters are
x, y, z, u = 1/x, w, s, r and v = 1/w. -/

/-- z = x·y, x·u = 1, r = w·s and w·v = 1, as sums that are 0. -/
private def tiedFacts : Array Poly :=
  #[[(1, [0, 0, 1]), (-1, [1, 1])], [(1, [1, 0, 0, 1]), (-1, [])],
    [(1, [0, 0, 0, 0, 0, 0, 1]), (-1, [0, 0, 0, 0, 1, 1])], [(1, [0, 0, 0, 0, 1, 0, 0, 1]), (-1, [])]]

/-- Whether the sum t is found from those facts with this many letters cleared, and the factors do give t. -/
private def foundByDivision (t : Poly) (clearings : Nat) : Bool :=
  (Field.clearAndDivide tiedFacts [(1, 3, [(1, [1])]), (3, 7, [(1, [0, 0, 0, 0, 1])])] clearings t).any fun factors =>
    sameTerms (combination factors.toList tiedFacts.toList) t

-- u·z = y, u²·z² = y², and v·r = s, each by clearing one letter. For u·z + v·r = y + s two have to go.
#guard foundByDivision [(1, [0, 0, 1, 1]), (-1, [0, 1])] 1
#guard ¬ foundByDivision [(1, [0, 0, 1, 1]), (-1, [0, 1])] 0
#guard foundByDivision [(1, [0, 0, 2, 2]), (-1, [0, 2])] 1
#guard foundByDivision [(1, [0, 0, 0, 0, 0, 0, 1, 1]), (-1, [0, 0, 0, 0, 0, 1])] 1
#guard foundByDivision [(1, [0, 0, 1, 1]), (1, [0, 0, 0, 0, 0, 0, 1, 1]), (-1, [0, 1]), (-1, [0, 0, 0, 0, 0, 1])] 2
#guard ¬ foundByDivision [(1, [0, 0, 1, 1]), (1, [0, 0, 0, 0, 0, 0, 1, 1]), (-1, [0, 1]), (-1, [0, 0, 0, 0, 0, 1])] 1
-- u·z = y + 1 doesn't follow, however many are cleared.
#guard ¬ foundByDivision [(1, [0, 0, 1, 1]), (-1, [0, 1]), (-1, [])] 2
-- The facts are tried from the first, then from the last, then one at a time. Each of these needs its own way.
#guard Field.clearAndDivide #[[(1, [1]), (-1, [0, 0, 1])], [(1, [0, 0, 1])], [(1, [1]), (-1, [0, 1])]] [] 0 [(1, [1])] =
  some #[[(1, [])], [(1, [])], []]
#guard Field.clearAndDivide #[[(1, [1]), (-1, [0, 1])], [(1, [0, 0, 1])], [(1, [1]), (-1, [0, 0, 1])]] [] 0 [(1, [1])] =
  some #[[], [(1, [])], [(1, [])]]
#guard Field.clearAndDivide
    #[[(1, [1]), (-1, [0, 1])], [(1, [1]), (-1, [0, 0, 1])], [(1, [1])], [(1, [1]), (-1, [0, 0, 0, 1])]] [] 0 [(1, [1])] =
  some #[[], [], [(1, [])], []]
-- With x² = 4 and x·u = 1, 4u² − 1 is u² times 4 − x² and more of the tie. Both powers of u have to go in one clearing.
#guard (Field.clearAndDivide #[[(1, [2]), (-4, [])], [(1, [1, 1]), (-1, [])]] [(1, 1, [(1, [1])])] 1
    [(4, [0, 2]), (-1, [])]).any fun factors =>
  sameTerms (combination factors.toList [[(1, [2]), (-4, [])], [(1, [1, 1]), (-1, [])]]) [(4, [0, 2]), (-1, [])]
-- The same with u as the first letter: a tie on letter 0 is cleared like any other.
#guard (Field.clearAndDivide #[[(1, [1, 1]), (-1, [])], [(1, [0, 2]), (-4, [])]] [(0, 0, [(1, [0, 1])])] 1
    [(4, [2]), (-1, [])]).any fun factors =>
  sameTerms (combination factors.toList [[(1, [1, 1]), (-1, [])], [(1, [0, 2]), (-4, [])]]) [(4, [2]), (-1, [])]
