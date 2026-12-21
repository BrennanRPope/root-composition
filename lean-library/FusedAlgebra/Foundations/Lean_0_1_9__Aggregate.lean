/-
  FusedAlgebra.Foundations.Lean_0_1_9__Aggregate: the operation folded over many elements, on both dials (tree 0.1.9)
  ==================================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page: topics/0__trunk/0_1_9__aggregate/README.md.
  DRAFT on a branch: a proposal, not on main until Brennan says yes.

  Brennan, Dec 18, 2026: "There may be an aggregate operation that relies on the weighted circle operation", then
  "Explore the aggregate", "We do need to understand the grain of each dial", and "It's still technically built on
  one operation".

  Picture: the operation combines two things. The aggregate combines a whole list (a column, a group) by running the
  operation along it, the way SQL's SUM runs + down a column. Because the operation groups any way and ignores order,
  the list can be split anywhere, each part totalled on its own, and the part totals combined: the answer is the same
  (map-reduce, GROUP BY then a total of the groups).

  On dial k alone this aggregate is already in the library as `Moves.Borrowed.chain` (with its lift `stretch_chain`,
  order-freedom `chain_perm`, splitting `Moves.Borrowed.fold_append` and the slice-by-slice total
  `yield_chain_of_whole_equal_chain_of_level_set_chains`). This file does not define it again (one proof per fact).
  What it adds is the second dial d, a ∘ b = (a + b + k·ab)/(1 − d·ab), and what changes there:

  1. **Carry a pair, divide once at the end.** Each element x becomes the pair (1, x), read as 1 + x·ε in the number
     system with ε² = k·ε − d. Multiplying pairs is total, groups any way and ignores order
     (`QuadraticPair.mulOnDials_assoc`, `_comm`, `one_mulOnDials`), so the running total of a list (`aggregateState`)
     splits at any point (`aggregateState_append`) and ignores order (`aggregateState_perm`). Two elements give the
     plane law's numerator and denominator exactly (`aggregateState_pair`); the value is numerator over denominator,
     taken once at the end (`QuadraticPair.finalize`, `finalize_aggregateState_pair`). This is SQL's AVG pattern:
     a state (sum, count) is carried and divided only at the end.
  2. **d = 0 needs no division.** With d = 0 the pair's first part stays 1 for the whole list and its second part is
     the dial-k aggregate `chain` (`aggregateState_det_zero`). In SQL's words: on d = 0 the aggregate is
     distributive (the running value is the answer), on d ≠ 0 it is algebraic (a fixed-size state and one final step).
  3. **The generator multiplies along the list.** The norm of the pair (1, x) is 1 + k·x + d·x², the operation's
     generator (`QuadraticPair.normOnDials_ofValue`), and the norm of a product is the product of the norms
     (`QuadraticPair.normOnDials_mulOnDials`), so the state's norm is the product of the elements' generators
     (`normOnDials_aggregateState`).
  4. **The undo slides the window.** Taking the first element back out of a dial-k total is one composition with its
     undo (`differenceOnDial_chain_cons`): the moving-aggregate step of SQL window functions.
  5. **Keep the bag, take any part back out.** A composed value alone splits in many ways (on dial 4, 110 = 2 ∘ 12 =
     5 ∘ 5). Recording the tree of how it was built only allows splits along that tree. Because the operation groups
     any way and ignores order, the record can be lighter: the bag of parts (a list up to reordering). The value is the
     aggregate of the bag; any sub-bag can be taken out, and the rest's value is fixed by the bag and the part removed
     (`chain_of_perm_append`, `chain_rest_eq_of_perm_append`), on every dial and on whole numbers, with no undo at
     all. The undo is only the shortcut that gets the rest from the total alone, when the part removed has one
     (`chain_rest_eq_differenceOnDial`). The same holds for the two-dial state (`aggregateState_of_perm_append`).

  Known mathematics throughout: the quadratic algebra R[ε]/(ε² − kε + d) (Mathlib `QuadraticAlgebra R (-d) k`), the
  Möbius (rational) formal group law, homogeneous coordinates on the projective line, the norm form's
  multiplicativity (the Brahmagupta–Fibonacci identity in general form), and the distributive / algebraic split of
  aggregate functions (data-cube literature, 1997). New here is only the packaging: one aggregate of the operation on
  both dials, with the division moved to the end.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates
import FusedAlgebra.Foundations.Lean_0_1_8__Undo
import FusedAlgebra.Foundations.Lean_9_2_5_1__LevelSets

namespace CircleOp

open Lean.Grind Moves.Borrowed

set_option linter.unusedSectionVars false

/-! ## 1. Dial k alone: the aggregate already in the library, and the undo sliding the window -/

section DialK
variable {R : Type} [CommSemiring R]

/-- **The undo slides the window**: take the first element back out of a dial-k total and the rest is left.
    Plain words: if you know the total of a list and the first element carries its undo, removing it is one step,
    with no need to total the rest again.
    Formal: (a ∘ₖ chain k l) ⊖ₖ a = chain k l, for a carrying its undo.
    Standard terms: inverse transition function, moving-aggregate mode (SQL window functions, PostgreSQL `MINVFUNC`);
    subtract-on-evict in a sliding window (stream processing). -/
theorem differenceOnDial_chain_cons {k a : R} (ha : InvertibleOnDial k a) (l : List R) :
    differenceOnDial k (chain k (a :: l)) ha = chain k l :=
  (eq_differenceOnDial_of_comp_eq ha (by simp only [chain]; rw [circK_comm])).symm

end DialK

/-! ## 2. Both dials: a pair in the number system ε² = k·ε − d -/

/-- **A pair in the number system with ε² = k·ε − d**: the value re + im·ε.
    Plain words: two numbers carried together. An element x of the operation is carried as (1, x); combining
    elements multiplies the pairs, and the value is read at the end as the second number over the first.
    Formal: an element of the quadratic algebra R[ε]/(ε² − k·ε + d) (trace k, determinant d); the dials are passed to
    the multiplication, not stored. Read as a point (re : im) of the projective line, it is homogeneous coordinates.
    Standard terms: quadratic algebra (algebra; Mathlib `QuadraticAlgebra R (-d) k`, fields `re`, `im`); complex,
    split-complex and dual numbers at (k, d) = (0, 1), (0, −1), (0, 0) (number systems); homogeneous coordinates
    (projective geometry, graphics); aggregate state (SQL `STYPE`, a Spark aggregation buffer); accumulator
    (computer science). -/
@[ext]
structure QuadraticPair (R : Type) where
  /-- **re**: the plain part.
      Plain words: the first number of the pair; for a running total it is the denominator read at the end.
      Formal: the coefficient of 1 in re + im·ε.
      Standard terms: real part (complex numbers; Mathlib `QuadraticAlgebra.re`); weight coordinate w (homogeneous
      coordinates); the count in SQL AVG's state. -/
  re : R
  /-- **im**: the ε part.
      Plain words: the second number of the pair; for a running total it is the numerator read at the end.
      Formal: the coefficient of ε in re + im·ε.
      Standard terms: imaginary part (complex numbers; Mathlib `QuadraticAlgebra.im`); the sum in SQL AVG's state. -/
  im : R

namespace QuadraticPair

section Ring
variable {R : Type} [CommRing R]

/-- **Multiply two pairs on dials k and d.**
    Plain words: multiply out (a + bε)(c + eε) and replace ε·ε by k·ε − d.
    Formal: (a, b)·(c, e) = (a·c − d·b·e, a·e + b·c + k·b·e).
    Standard terms: multiplication in the quadratic algebra (algebra); complex multiplication at (k, d) = (0, 1);
    the combine function of the aggregate (SQL `COMBINEFUNC`). -/
def mulOnDials (k d : R) (x y : QuadraticPair R) : QuadraticPair R :=
  ⟨x.re * y.re - d * x.im * y.im, x.re * y.im + x.im * y.re + k * x.im * y.im⟩

/-- **The pair (1, 0)**: the number 1, which changes nothing when multiplied in.
    Plain words: the empty total.
    Formal: the unit 1 + 0·ε of the quadratic algebra.
    Standard terms: identity element (algebra); the initial state (SQL `INITCOND`). -/
def one : QuadraticPair R := ⟨1, 0⟩

/-- **An element of the operation as a pair**: x becomes (1, x), the number 1 + x·ε.
    Plain words: one row entering the total.
    Formal: x ↦ 1 + x·ε, the point (1 : x) of the projective line.
    Standard terms: homogeneous coordinates of an affine point (projective geometry, graphics); the transition input
    (SQL `SFUNC`). -/
def ofValue (x : R) : QuadraticPair R := ⟨1, x⟩

/-- Multiplying pairs groups either way. -/
theorem mulOnDials_assoc (k d : R) (x y z : QuadraticPair R) :
    mulOnDials k d (mulOnDials k d x y) z = mulOnDials k d x (mulOnDials k d y z) :=
  QuadraticPair.ext (by simp only [mulOnDials]; constructive_ring) (by simp only [mulOnDials]; constructive_ring)

/-- Multiplying pairs ignores order. -/
theorem mulOnDials_comm (k d : R) (x y : QuadraticPair R) : mulOnDials k d x y = mulOnDials k d y x :=
  QuadraticPair.ext (by simp only [mulOnDials]; constructive_ring) (by simp only [mulOnDials]; constructive_ring)

/-- The pair (1, 0) changes nothing. -/
theorem one_mulOnDials (k d : R) (x : QuadraticPair R) : mulOnDials k d one x = x :=
  QuadraticPair.ext (by simp only [mulOnDials, one]; constructive_ring)
    (by simp only [mulOnDials, one]; constructive_ring)

/-- **Two elements multiply to the plane law's numerator and denominator.**
    (1 + a·ε)(1 + b·ε) = (1 − d·ab) + (a + b + k·ab)·ε. -/
theorem mulOnDials_ofValue (k d a b : R) :
    mulOnDials k d (ofValue a) (ofValue b) = ⟨1 - d * a * b, circK k a b⟩ :=
  QuadraticPair.ext (by simp only [mulOnDials, ofValue]; constructive_ring)
    (by simp only [mulOnDials, ofValue, circK]; constructive_ring)

/-- **The norm of a pair on dials k and d.**
    Plain words: the one number a pair keeps when it is multiplied: norms multiply.
    Formal: N(re + im·ε) = re² + k·re·im + d·im², the product of re + im·ε and its conjugate.
    Standard terms: norm form (algebra; Mathlib `QuadraticAlgebra.norm`); the squared modulus at (k, d) = (0, 1);
    the Minkowski interval at (0, −1); the determinant of the 2 × 2 matrix of multiplication by the pair. -/
def normOnDials (k d : R) (x : QuadraticPair R) : R := x.re * x.re + k * x.re * x.im + d * x.im * x.im

/-- **Norms multiply** (the Brahmagupta–Fibonacci identity in general form). -/
theorem normOnDials_mulOnDials (k d : R) (x y : QuadraticPair R) :
    normOnDials k d (mulOnDials k d x y) = normOnDials k d x * normOnDials k d y := by
  simp only [normOnDials, mulOnDials]; constructive_ring

/-- **The norm of an element's pair is the operation's generator**: N(1 + x·ε) = 1 + k·x + d·x². -/
theorem normOnDials_ofValue (k d x : R) : normOnDials k d (ofValue x) = 1 + k * x + d * x * x := by
  simp only [normOnDials, ofValue]; constructive_ring

end Ring

section Field
variable {K : Type} [Field K]

/-- **Read a pair as one value**: the ε part over the plain part.
    Plain words: the one division, done at the end.
    Formal: (re : im) ↦ im / re, the affine reading of a point of the projective line.
    Standard terms: dehomogenisation, the perspective divide (projective geometry, graphics); the final function
    (SQL `FINALFUNC`, as AVG divides sum by count). -/
def finalize (x : QuadraticPair K) : K := x.im / x.re

end Field

end QuadraticPair

open QuadraticPair

/-! ## 3. The aggregate on both dials -/

section Aggregate
variable {R : Type} [CommRing R]

/-- **The aggregate state of a list on dials k and d**: the product of the pairs (1, x) over the list.
    Plain words: run down the list, multiplying each element's pair into a running pair; no division is done.
    Formal: aggregateState k d [x₁, …, xₙ] = ∏ᵢ (1 + xᵢ·ε) in R[ε]/(ε² − k·ε + d).
    Standard terms: fold, reduce (computer science); the state of an aggregate function after its transition steps
    (SQL); the product of Möbius transformations fixing the same point (geometry). -/
def aggregateState (k d : R) : List R → QuadraticPair R
  | [] => one
  | x :: l => mulOnDials k d (ofValue x) (aggregateState k d l)

/-- **The state splits anywhere**: the state of a list run together is the product of the two states.
    Standard terms: the combine step (SQL `COMBINEFUNC`); merge of partial aggregates (map-reduce). -/
theorem aggregateState_append (k d : R) :
    ∀ l l' : List R, aggregateState k d (l ++ l') = mulOnDials k d (aggregateState k d l) (aggregateState k d l')
  | [], l' => by simp only [List.nil_append, aggregateState]; rw [one_mulOnDials]
  | x :: l, l' => by
    simp only [List.cons_append, aggregateState]
    rw [aggregateState_append k d l l', mulOnDials_assoc]

/-- **The state ignores order**: any reshuffle of the list gives the same state. -/
theorem aggregateState_perm (k d : R) {l l' : List R} (h : l.Perm l') :
    aggregateState k d l = aggregateState k d l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [aggregateState]; rw [ih]
  | swap x y l =>
    simp only [aggregateState]
    rw [← mulOnDials_assoc, ← mulOnDials_assoc, mulOnDials_comm k d (ofValue y) (ofValue x)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Two elements give the plane law, before its one division**: numerator a ∘ₖ b, denominator 1 − d·ab. -/
theorem aggregateState_pair (k d a b : R) :
    aggregateState k d [a, b] = ⟨1 - d * a * b, circK k a b⟩ :=
  QuadraticPair.ext (by simp only [aggregateState, mulOnDials, ofValue, one]; constructive_ring)
    (by simp only [aggregateState, mulOnDials, ofValue, one, circK]; constructive_ring)

/-- **On d = 0 the aggregate needs no final division**: the plain part stays 1 and the ε part is the dial-k
    aggregate `chain`.
    Plain words: with no second dial, the running total is the answer at every step.
    Formal: aggregateState k 0 l = (1, chain k l).
    Standard terms: a distributive aggregate (SQL, data-cube literature: SUM, COUNT, MIN, MAX), against an algebraic
    one with a fixed-size state and a final step (AVG). -/
theorem aggregateState_det_zero (k : R) : ∀ l : List R, aggregateState k 0 l = ⟨1, chain k l⟩
  | [] => QuadraticPair.ext rfl rfl
  | x :: l => by
    simp only [aggregateState]
    rw [aggregateState_det_zero k l]
    exact QuadraticPair.ext (by simp only [mulOnDials, ofValue]; constructive_ring)
      (by simp only [mulOnDials, ofValue, chain, circK]; constructive_ring)

/-- **The state's norm is the product of the elements' generators**: N(state) = ∏ (1 + k·xᵢ + d·xᵢ²). -/
theorem normOnDials_aggregateState (k d : R) :
    ∀ l : List R, normOnDials k d (aggregateState k d l) = prodL (l.map (fun x => 1 + k * x + d * x * x))
  | [] => by simp only [aggregateState, List.map, prodL, normOnDials, one]; constructive_ring
  | x :: l => by
    simp only [aggregateState, List.map, prodL]
    rw [normOnDials_mulOnDials, normOnDials_ofValue, normOnDials_aggregateState k d l]

end Aggregate

section AggregateField
variable {K : Type} [Field K]

/-- **The aggregate of two elements is the plane law**: finalize (state [a, b]) = (a + b + k·ab)/(1 − d·ab). -/
theorem finalize_aggregateState_pair (k d a b : K) :
    finalize (aggregateState k d [a, b]) = (a + b + k * a * b) / (1 - d * a * b) := by
  rw [aggregateState_pair]; rfl

end AggregateField

/-! ## 4. Taking parts back out: the bag of parts is the record -/

section Bag
variable {R : Type} [CommSemiring R]

/-- **Split a recorded bag at any part**: if the bag is the part and the rest, reordered, its total is the part's total
    composed with the rest's.
    Plain words: keep the list of what went in, not the order or the brackets, and you can lift out any handful of
    parts; what is left is the total of the rest.
    Formal: bag ~ sub ++ rest (a permutation) gives chain k bag = chain k sub ∘ₖ chain k rest.
    Standard terms: the free commutative monoid on the elements, with the aggregate as its fold (algebra); a table
    and its aggregate, split by a WHERE (SQL); a multiset and its fold (Mathlib `Multiset.fold`). -/
theorem chain_of_perm_append (k : R) {bag sub rest : List R} (h : bag.Perm (sub ++ rest)) :
    chain k bag = circK k (chain k sub) (chain k rest) := by
  rw [Moves.LevelSets.chain_perm k h, fold_append]

/-- **The rest is fixed by the bag and the part removed**: two ways of writing the bag as the same part plus a rest give
    rests with the same total, on every dial and on whole numbers, with no undo needed.
    Plain words: taking the same parts out of the same bag always leaves the same total.
    Formal: bag ~ sub ++ rest and bag ~ sub ++ rest' give chain k rest = chain k rest'.
    Standard terms: multiset difference (algebra; Mathlib `Multiset.sub`); cancellation in the free commutative
    monoid. -/
theorem chain_rest_eq_of_perm_append (k : R) {bag sub rest rest' : List R} (h : bag.Perm (sub ++ rest))
    (h' : bag.Perm (sub ++ rest')) : chain k rest = chain k rest' :=
  Moves.LevelSets.chain_perm k ((List.perm_append_left_iff sub).mp (h.symm.trans h'))

/-- **The undo reads the rest off the total**: when the part removed has an undo, the rest's total is the bag's total
    minus the part, with no need to refold the rest.
    Plain words: the shortcut when you keep only totals; it needs the removed part to be off the wall.
    Formal: bag ~ sub ++ rest and an undo of chain k sub give chain k rest = chain k bag ⊖ₖ chain k sub.
    Standard terms: inverse transition function (SQL moving aggregates); subtraction of a partial aggregate. -/
theorem chain_rest_eq_differenceOnDial (k : R) {bag sub rest : List R} (h : bag.Perm (sub ++ rest))
    (hs : InvertibleOnDial k (chain k sub)) : chain k rest = differenceOnDial k (chain k bag) hs :=
  eq_differenceOnDial_of_comp_eq hs (by rw [chain_of_perm_append k h, circK_comm])

end Bag

section BagTwoDials
variable {R : Type} [CommRing R]

/-- **The two-dial state of a bag splits at any part** in the same way.
    Formal: bag ~ sub ++ rest gives aggregateState k d bag = aggregateState k d sub · aggregateState k d rest. -/
theorem aggregateState_of_perm_append (k d : R) {bag sub rest : List R} (h : bag.Perm (sub ++ rest)) :
    aggregateState k d bag = mulOnDials k d (aggregateState k d sub) (aggregateState k d rest) := by
  rw [aggregateState_perm k d h, aggregateState_append]

end BagTwoDials

/-! ## 5. One compose and one decompose, defined on the most general record; the simpler levels fall out

Brennan, Dec 18, 2026: "I think we could have a version of the operations at each level, for both composition and
decomposition", then "the grid would fall out of it, simplified for the level you are working at". So compose and
decompose are defined once, on the tree of how a value was built (the record that keeps everything), and the list and
bag levels are theorems: what the same definitions become once the operation groups, and once it also ignores order. -/

/-- **The tree a value was built by**: its parts at the leaves, one ∘ at each fork.
    Plain words: the full record of a composition, brackets and order kept; the "structural log".
    Formal: the free magma on the parts (binary trees with leaves in α).
    Standard terms: free magma (algebra; Mathlib `FreeMagma`); expression tree, abstract syntax tree (computer science);
    a query plan's join tree (databases). -/
inductive CompositionTree (α : Type) where
  | leaf : α → CompositionTree α
  | node : CompositionTree α → CompositionTree α → CompositionTree α

/-- **A tree with one branch cut out**: where a part sat, with the rest of the tree around it.
    Plain words: the record of everything but one branch, with a marked gap.
    Formal: a one-hole context of a binary tree.
    Standard terms: one-hole context, zipper (computer science); a context in term rewriting. -/
inductive CompositionHole (α : Type) where
  | here : CompositionHole α
  | left : CompositionHole α → CompositionTree α → CompositionHole α
  | right : CompositionTree α → CompositionHole α → CompositionHole α

namespace CompositionTree
variable {α R : Type}

/-- **Compose**: evaluate the record with the operation. One definition for every level.
    Plain words: run the operation at every fork, from the leaves up.
    Formal: the fold of the free magma into (R, op).
    Standard terms: fold, catamorphism (computer science); the evaluation map out of a free magma (algebra). -/
def eval (op : R → R → R) : CompositionTree R → R
  | leaf a => a
  | node l r => op (eval op l) (eval op r)

/-- **The parts in order**: the leaves read left to right, brackets dropped. -/
def leaves : CompositionTree α → List α
  | leaf a => [a]
  | node l r => leaves l ++ leaves r

end CompositionTree

namespace CompositionHole
variable {α : Type}

/-- **Put a branch in the gap.**
    Formal: plugging a tree into a one-hole context. -/
def fill : CompositionHole α → CompositionTree α → CompositionTree α
  | here, s => s
  | left h r, s => .node (fill h s) r
  | right l h, s => .node l (fill h s)

/-- **Decompose**: cut a branch out of a record; what is left is the record with the identity in the gap.
    Plain words: take a part out by putting "nothing" where it was. One definition for every level.
    Formal: rest h e = h[e], the context filled with the identity e. -/
def rest (h : CompositionHole α) (e : α) : CompositionTree α := fill h (.leaf e)

/-- The parts before the gap, in order. -/
def leavesBefore : CompositionHole α → List α
  | here => []
  | left h _ => leavesBefore h
  | right l h => l.leaves ++ leavesBefore h

/-- The parts after the gap, in order. -/
def leavesAfter : CompositionHole α → List α
  | here => []
  | left h r => leavesAfter h ++ r.leaves
  | right _ h => leavesAfter h

/-- Filling the gap puts the branch's parts between the parts before and after it. -/
theorem leaves_fill : ∀ (h : CompositionHole α) (s : CompositionTree α),
    (fill h s).leaves = leavesBefore h ++ s.leaves ++ leavesAfter h
  | here, s => by simp only [fill, leavesBefore, leavesAfter, List.nil_append, List.append_nil]
  | left h r, s => by
    simp only [fill, CompositionTree.leaves, leavesBefore, leavesAfter]
    rw [leaves_fill h s]; simp only [List.append_assoc]
  | right l h, s => by
    simp only [fill, CompositionTree.leaves, leavesBefore, leavesAfter]
    rw [leaves_fill h s]; simp only [List.append_assoc]

end CompositionHole

section Levels
variable {R : Type} (op : R → R → R) (e : R)

/-- Folding two lists run together, for an operation that groups and has e as its identity on the left. -/
theorem foldr_append_of_assoc (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hleft : ∀ a, op e a = a) :
    ∀ l l' : List R, (l ++ l').foldr op e = op (l.foldr op e) (l'.foldr op e)
  | [], l' => by simp only [List.nil_append, List.foldr_nil]; rw [hleft]
  | a :: l, l' => by
    simp only [List.cons_append, List.foldr_cons]; rw [foldr_append_of_assoc hassoc hleft l l', hassoc]

/-- Folding an operation that groups and ignores order gives the same value for any reordering of the list. -/
theorem foldr_eq_of_perm (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hcomm : ∀ a b, op a b = op b a)
    {l l' : List R} (h : l.Perm l') : l.foldr op e = l'.foldr op e := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons]; rw [ih]
  | swap x y l => simp only [List.foldr_cons]; rw [← hassoc, ← hassoc, hcomm y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **List level falls out**: once the operation groups (with an identity), composing the tree is folding its parts in
    order; the brackets no longer matter.
    Plain words: if brackets don't change the answer, the record can forget them and keep the row of parts.
    Formal: for op associative with two-sided identity e, eval op t = foldr op e (leaves t).
    Standard terms: the free magma maps onto the free monoid (algebra); flattening an expression tree. -/
theorem eval_eq_foldr_leaves (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hleft : ∀ a, op e a = a)
    (hright : ∀ a, op a e = a) : ∀ t : CompositionTree R, t.eval op = t.leaves.foldr op e
  | .leaf a => by simp only [CompositionTree.eval, CompositionTree.leaves, List.foldr_cons, List.foldr_nil]; rw [hright]
  | .node l r => by
    simp only [CompositionTree.eval, CompositionTree.leaves]
    rw [foldr_append_of_assoc op e hassoc hleft, eval_eq_foldr_leaves hassoc hleft hright l,
      eval_eq_foldr_leaves hassoc hleft hright r]

/-- **Bag level falls out**: once the operation also ignores order, two records with the same parts in any order
    compose to the same value; only the bag of parts is left.
    Formal: for op associative and commutative with identity e, leaves t ~ leaves t' gives eval op t = eval op t'.
    Standard terms: the free monoid maps onto the free commutative monoid (algebra). -/
theorem eval_eq_of_perm_leaves (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hcomm : ∀ a b, op a b = op b a)
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a) {t t' : CompositionTree R} (h : t.leaves.Perm t'.leaves) :
    t.eval op = t'.eval op := by
  rw [eval_eq_foldr_leaves op e hassoc hleft hright, eval_eq_foldr_leaves op e hassoc hleft hright]
  exact foldr_eq_of_perm op e hassoc hcomm h

/-- **Decompose at the list level**: once the operation groups, a record with a branch in its gap is the parts before,
    then the branch, then the parts after. So a branch at either end comes off the total with one undo on that side,
    and one in the middle is fixed by its neighbours. -/
theorem eval_fill_of_assoc (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hleft : ∀ a, op e a = a)
    (hright : ∀ a, op a e = a) (h : CompositionHole R) (s : CompositionTree R) :
    (h.fill s).eval op = op (h.leavesBefore.foldr op e) (op (s.eval op) (h.leavesAfter.foldr op e)) := by
  rw [eval_eq_foldr_leaves op e hassoc hleft hright, CompositionHole.leaves_fill,
    foldr_append_of_assoc op e hassoc hleft, foldr_append_of_assoc op e hassoc hleft,
    eval_eq_foldr_leaves op e hassoc hleft hright s, hassoc]

/-- **Decompose at the bag level**: once the operation groups and ignores order, the value of a record is the value of
    its rest (the gap filled with the identity) composed with the branch taken out, for any branch anywhere.
    Plain words: take any part out; what is left is the record with nothing in its place.
    Formal: eval (h[s]) = eval (h[e]) ∘ eval s. -/
theorem eval_fill_of_comm (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hcomm : ∀ a b, op a b = op b a)
    (hleft : ∀ a, op e a = a) (hright : ∀ a, op a e = a) (h : CompositionHole R) (s : CompositionTree R) :
    (h.fill s).eval op = op ((h.rest e).eval op) (s.eval op) := by
  simp only [CompositionHole.rest]
  rw [eval_fill_of_assoc op e hassoc hleft hright h s, eval_fill_of_assoc op e hassoc hleft hright h (.leaf e)]
  simp only [CompositionTree.eval]
  rw [hleft, hassoc, hcomm (s.eval op) (List.foldr op e h.leavesAfter)]

end Levels

section LevelsOnDials
variable {R : Type} [CommSemiring R]

/-- `chain` is the fold of the operation with 0 at the start. -/
theorem foldr_circK_eq_chain (k : R) : ∀ l : List R, l.foldr (circK k) 0 = chain k l
  | [] => rfl
  | a :: l => by simp only [List.foldr_cons, chain]; rw [foldr_circK_eq_chain k l]

/-- On the operation itself the bag level holds on every dial: composing any record is `chain` of its parts. -/
theorem eval_circK_eq_chain (k : R) (t : CompositionTree R) : t.eval (circK k) = chain k t.leaves := by
  rw [eval_eq_foldr_leaves (circK k) 0 (circK_assoc k) (zero_compose k) (circK_zero k) t, foldr_circK_eq_chain]

/-- And any branch comes out on every dial: the record's value is its rest composed with the branch. -/
theorem eval_circK_fill (k : R) (h : CompositionHole R) (s : CompositionTree R) :
    (h.fill s).eval (circK k) = circK k ((h.rest 0).eval (circK k)) (s.eval (circK k)) :=
  eval_fill_of_comm (circK k) 0 (circK_assoc k) (circK_comm k) (zero_compose k) (circK_zero k) h s

end LevelsOnDials

/-! ## 5b. Two-number steps: the operation on row matrices

A step that carries a place and a shrink-and-turn separately is the operation itself on 2 × 2 matrices whose bottom row
is zero. The matrix [[p, q], [0, 0]] has lift I + k·M = [[1 + k·p, k·q], [0, 1]], the matrix of the affine map
x ↦ (1 + k·p)·x + k·q. Below, the matrix product is written out entry by entry, so nothing beyond the ring is used. -/

section RowMatrices
variable {R : Type} [CommRing R]

/-- **The operation on row matrices, entry by entry.** For M = [[p, q], [0, 0]] and N = [[r, s], [0, 0]],
    M + N + k·M·N is again a row matrix: its top row is (p ∘ₖ r, q + (1 + k·p)·s) and its bottom row stays zero.
    Plain words: two steps that each carry a place and a stretch combine by the one operation, and the result is
    again such a step.
    Formal: the four entries of M + N + k·(M·N), with (M·N)ᵢⱼ = Mᵢ₁·N₁ⱼ + Mᵢ₂·N₂ⱼ. -/
theorem rowMatrix_circK_entries (k p q r s : R) :
    p + r + k * (p * r + q * 0) = circK k p r ∧
    q + s + k * (p * s + q * 0) = q + (1 + k * p) * s ∧
    (0 : R) + 0 + k * (0 * r + 0 * 0) = 0 ∧
    (0 : R) + 0 + k * (0 * s + 0 * 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try unfold circK) <;> constructive_ring

/-- **Two-number steps compose as affine maps.** Read a row matrix as the step (place b, stretch m) with
    b = k·q and m = 1 + k·p. Then the operation on row matrices combines steps as (a, m)(b, n) = (a + m·b, m·n).
    Plain words: the second step's place is stretched and turned by the first step before it is added, and the
    stretches multiply; this is the board's address, one level at a time.
    Formal: k·(q + (1 + k·p)·s) = k·q + (1 + k·p)·(k·s) and 1 + k·(p ∘ₖ r) = (1 + k·p)·(1 + k·r). -/
theorem rowMatrix_circK_affine (k p q r s : R) :
    k * (q + (1 + k * p) * s) = k * q + (1 + k * p) * (k * s) ∧
    1 + k * circK k p r = (1 + k * p) * (1 + k * r) := by
  refine ⟨?_, ?_⟩ <;> (try unfold circK) <;> constructive_ring

end RowMatrices

/-! ## 6. Small checks -/

/-- A blind split is not unique: on dial 4, 2 ∘ 12 and 5 ∘ 5 are both 110. -/
example : chain (4 : Nat) [2, 12] = chain 4 [5, 5] := rfl

/-- On (k, d) = (1, 2): 1, 2, 3 carried as pairs and multiplied, in two orders, give one state. -/
example : aggregateState (1 : Int) 2 [1, 2, 3] = aggregateState 1 2 [3, 1, 2] :=
  aggregateState_perm 1 2 (by decide)

end CircleOp
