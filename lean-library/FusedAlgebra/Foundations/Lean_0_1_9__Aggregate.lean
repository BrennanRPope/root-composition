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
  the list can be split anywhere, each part composed on its own, and the parts' aggregates composed: the answer is the same
  (map-reduce, GROUP BY then one aggregate of the groups).

  On dial k alone this aggregate is already in the library, `(chain k l).aggregate` (with its lift `stretch_aggregate`,
  order-freedom `aggregate_perm`, splitting `Moves.Borrowed.fold_append` and the slice-by-slice aggregate
  `yield_aggregate_equal_by_levelwise_composition`). This file does not define it again (one proof per fact).
  What it adds is the second dial d, a ∘ b = (a + b + k·ab)/(1 − d·ab), and what changes there:

  1. **Carry a pair, divide once at the end.** Each element x becomes the pair (1, x), read as 1 + x·ε in the number
     system with ε² = k·ε − d. Multiplying pairs is total, groups any way and ignores order
     (`QuadraticPair.mulOnDials_assoc`, `_comm`, `one_mulOnDials`), so the running aggregate of a list (`aggregateState`)
     splits at any point (`aggregateState_append`) and ignores order (`aggregateState_perm`). Two elements give the
     plane law's numerator and denominator exactly (`aggregateState_pair`); the value is numerator over denominator,
     taken once at the end (`QuadraticPair.finalize`, `finalize_aggregateState_pair`). This is SQL's AVG pattern:
     a state (sum, count) is carried and divided only at the end.
  2. **d = 0 needs no division.** With d = 0 the pair's first part stays 1 for the whole list and its second part is
     the dial-k aggregate `(chain k l).aggregate` (`aggregateState_det_zero`). In SQL's words: on d = 0 the aggregate is
     distributive (the running value is the answer), on d ≠ 0 it is algebraic (a fixed-size state and one final step).
  3. **The generator multiplies along the list.** The norm of the pair (1, x) is 1 + k·x + d·x², the operation's
     generator (`QuadraticPair.normOnDials_ofValue`), and the norm of a product is the product of the norms
     (`QuadraticPair.normOnDials_mulOnDials`), so the state's norm is the product of the elements' generators
     (`normOnDials_aggregateState`).
  4. **The undo slides the window.** Taking the first element back out of a dial-k aggregate is one composition with its
     undo (`differenceOnDial_aggregate_cons`): the moving-aggregate step of SQL window functions.
  5. **Keep the bag, take any part back out.** A composed value alone splits in many ways (on dial 4, 110 = 2 ∘ 12 =
     5 ∘ 5). Recording the tree of how it was built only allows splits along that tree. Because the operation groups
     any way and ignores order, the record can be lighter: the bag of parts (a list up to reordering). The value is the
     aggregate of the bag; any sub-bag can be taken out, and the rest's value is fixed by the bag and the part removed
     (`aggregate_of_perm_append`, `aggregate_rest_eq_of_perm_append`), on every dial and on whole numbers, with no undo at
     all. The undo is only the shortcut that gets the rest from the aggregate alone, when the part removed has one
     (`aggregate_rest_eq_differenceOnDial`). The same holds for the two-dial state (`aggregateState_of_perm_append`).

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
import FusedAlgebra.Topics.Lean_9_2_4__Patterns

namespace CircleOp

open Lean.Grind Moves.Borrowed

set_option linter.unusedSectionVars false

/-! ## 1. Dial k alone: the aggregate already in the library, and the undo sliding the window -/

section DialK
variable {R : Type} [CommSemiring R]

/-- **The undo slides the window**: take the first element back out of a dial-k aggregate and the rest is left.
    Plain words: if you know the aggregate of a list and the first element carries its undo, removing it is one step,
    with no need to compose the rest again.
    Formal: with A the aggregate of l, (a ∘ₖ A) ⊖ₖ a = A, for a carrying its undo.
    Standard terms: inverse transition function, moving-aggregate mode (SQL window functions, PostgreSQL `MINVFUNC`);
    subtract-on-evict in a sliding window (stream processing). -/
theorem differenceOnDial_aggregate_cons {k a : R} (ha : InvertibleOnDial k a) (l : List R) :
    differenceOnDial k (chain k (a :: l)).aggregate ha = (chain k l).aggregate :=
  (eq_differenceOnDial_of_comp_eq ha (circK_comm k _ _)).symm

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
      Plain words: the first number of the pair; for a running aggregate it is the denominator read at the end.
      Formal: the coefficient of 1 in re + im·ε.
      Standard terms: real part (complex numbers; Mathlib `QuadraticAlgebra.re`); weight coordinate w (homogeneous
      coordinates); the count in SQL AVG's state. -/
  re : R
  /-- **im**: the ε part.
      Plain words: the second number of the pair; for a running aggregate it is the numerator read at the end.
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
    Plain words: the empty aggregate.
    Formal: the unit 1 + 0·ε of the quadratic algebra.
    Standard terms: identity element (algebra); the initial state (SQL `INITCOND`). -/
def one : QuadraticPair R := ⟨1, 0⟩

/-- **An element of the operation as a pair**: x becomes (1, x), the number 1 + x·ε.
    Plain words: one row entering the aggregate.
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
def aggregateState (k d : R) (l : List R) : QuadraticPair R := (Chain.mk (mulOnDials k d) one (l.map ofValue)).aggregate

theorem aggregateState_cons (k d x : R) (l : List R) :
    aggregateState k d (x :: l) = mulOnDials k d (ofValue x) (aggregateState k d l) := rfl

/-- **The state splits anywhere**: the state of a list run together is the product of the two states.
    Standard terms: the combine step (SQL `COMBINEFUNC`); merge of partial aggregates (map-reduce). -/
theorem aggregateState_append (k d : R) (l l' : List R) :
    aggregateState k d (l ++ l') = mulOnDials k d (aggregateState k d l) (aggregateState k d l') := by
  rw [aggregateState, List.map_append]
  exact foldr_append_of_assoc (mulOnDials k d) one (mulOnDials_assoc k d) (one_mulOnDials k d) _ _

/-- **The state ignores order**: any reshuffle of the list gives the same state. -/
theorem aggregateState_perm (k d : R) {l l' : List R} (h : l.Perm l') :
    aggregateState k d l = aggregateState k d l' :=
  foldr_eq_of_perm (mulOnDials k d) one (mulOnDials_assoc k d) (mulOnDials_comm k d) (h.map ofValue)

/-- **Two elements give the plane law, before its one division**: numerator a ∘ₖ b, denominator 1 − d·ab. -/
theorem aggregateState_pair (k d a b : R) :
    aggregateState k d [a, b] = ⟨1 - d * a * b, circK k a b⟩ := by
  rw [aggregateState_cons, aggregateState_cons, mulOnDials_comm k d (ofValue b)]
  exact (congrArg (mulOnDials k d (ofValue a)) (one_mulOnDials k d (ofValue b))).trans (mulOnDials_ofValue k d a b)

/-- **On d = 0 the aggregate needs no final division**: the plain part stays 1 and the ε part is the dial-k
    aggregate. The pair (1, r) goes with the aggregate r, and yield aggregate relation by stepwise relation (page
    9.2.5.9) carries that along the list.
    Plain words: with no second dial, the running aggregate is the answer at every step.
    Formal: aggregateState k 0 l = (1, (chain k l).aggregate).
    Standard terms: a distributive aggregate (SQL, data-cube literature: SUM, COUNT, MIN, MAX), against an algebraic
    one with a fixed-size state and a final step (AVG). -/
theorem aggregateState_det_zero (k : R) (l : List R) : aggregateState k 0 l = ⟨1, (chain k l).aggregate⟩ :=
  (Moves.map_aggregate (op' := mulOnDials k 0) (e' := one) ofValue rfl (fun a b => by
    rw [mulOnDials_ofValue]; exact QuadraticPair.ext (by simp only [ofValue]; constructive_ring) rfl) l).symm

/-- **The state's norm is the product of the elements' generators**: N(state) = ∏ (1 + k·xᵢ + d·xᵢ²). -/
theorem normOnDials_aggregateState (k d : R) :
    ∀ l : List R, normOnDials k d (aggregateState k d l) = prodL (l.map (fun x => 1 + k * x + d * x * x))
  | [] => by simp only [aggregateState, Chain.aggregate, List.map, List.foldr, prodL, normOnDials, one]; constructive_ring
  | x :: l => by
    rw [aggregateState_cons, normOnDials_mulOnDials, normOnDials_ofValue, normOnDials_aggregateState k d l]
    simp only [List.map, prodL]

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

/-- **Split a recorded bag at any part**: if the bag is the part and the rest, reordered, its aggregate is the part's aggregate
    composed with the rest's.
    Plain words: keep the list of what went in, not the order or the brackets, and you can lift out any handful of
    parts; what is left is the aggregate of the rest.
    Formal: bag ~ sub ++ rest (a permutation) gives: the aggregate of bag is that of sub ∘ₖ that of rest.
    Standard terms: the free commutative monoid on the elements, with the aggregate as its fold (algebra); a table
    and its aggregate, split by a WHERE (SQL); a multiset and its fold (Mathlib `Multiset.fold`). -/
theorem aggregate_of_perm_append (k : R) {bag sub rest : List R} (h : bag.Perm (sub ++ rest)) :
    (chain k bag).aggregate = circK k (chain k sub).aggregate (chain k rest).aggregate := by
  rw [Moves.LevelSets.aggregate_perm k h, fold_append]

/-- **The rest is fixed by the bag and the part removed**: two ways of writing the bag as the same part plus a rest give
    rests with the same aggregate, on every dial and on whole numbers, with no undo needed.
    Plain words: taking the same parts out of the same bag always leaves the same aggregate.
    Formal: bag ~ sub ++ rest and bag ~ sub ++ rest' give rest and rest' the same aggregate.
    Standard terms: multiset difference (algebra; Mathlib `Multiset.sub`); cancellation in the free commutative
    monoid. -/
theorem aggregate_rest_eq_of_perm_append (k : R) {bag sub rest rest' : List R} (h : bag.Perm (sub ++ rest))
    (h' : bag.Perm (sub ++ rest')) : (chain k rest).aggregate = (chain k rest').aggregate :=
  Moves.LevelSets.aggregate_perm k ((List.perm_append_left_iff sub).mp (h.symm.trans h'))

/-- **The undo reads the rest off the aggregate**: when the part removed has an undo, the rest's aggregate is the bag's aggregate
    minus the part, with no need to refold the rest.
    Plain words: the shortcut when you keep only aggregates; it needs the removed part to be off the wall.
    Formal: bag ~ sub ++ rest and an undo of sub's aggregate give: rest's aggregate is bag's ⊖ₖ sub's.
    Standard terms: inverse transition function (SQL moving aggregates); subtraction of a partial aggregate. -/
theorem aggregate_rest_eq_differenceOnDial (k : R) {bag sub rest : List R} (h : bag.Perm (sub ++ rest))
    (hs : InvertibleOnDial k (chain k sub).aggregate) : (chain k rest).aggregate = differenceOnDial k (chain k bag).aggregate hs :=
  eq_differenceOnDial_of_comp_eq hs (by rw [aggregate_of_perm_append k h, circK_comm])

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

-- `foldr_append_of_assoc` and `foldr_eq_of_perm` (a fold can be cut anywhere, and ignores order) are in the base file,
-- where the aggregate of a chain, the plain circle fold and the two-dial state below all read them.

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
    then the branch, then the parts after. So a branch at either end comes off the aggregate with one undo on that side,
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

/-- The aggregate of a chain is the fold of the operation with 0 at the start. -/
theorem foldr_circK_eq_aggregate (k : R) (l : List R) : l.foldr (circK k) 0 = (chain k l).aggregate := rfl

/-- On the operation itself the bag level holds on every dial: composing any record is the aggregate of its parts. -/
theorem eval_circK_eq_aggregate (k : R) (t : CompositionTree R) : t.eval (circK k) = (chain k t.leaves).aggregate := by
  rw [eval_eq_foldr_leaves (circK k) 0 (circK_assoc k) (zero_compose k) (circK_zero k) t, foldr_circK_eq_aggregate]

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

/-- **Every affine step is a row matrix** (the way back), on any dial k with an inverse k⁻¹. The step with place b and
    stretch m is the row matrix with top row ((m − 1)·k⁻¹, b·k⁻¹): reading it back gives place b and stretch m. So the
    operation on row matrices and the affine maps x ↦ m·x + b of the line are one thing, read two ways; the maps whose
    stretch has an undo are the affine group.
    Plain words: any place-and-stretch step can be written as a row matrix, and nothing is lost going there and back.
    Formal: k·(b·k⁻¹) = b and 1 + k·((m − 1)·k⁻¹) = m, given k·k⁻¹ = 1. -/
theorem rowMatrix_of_affineStep (k kInv b m : R) (hk : k * kInv = 1) :
    k * (b * kInv) = b ∧ 1 + k * ((m - 1) * kInv) = m := by
  refine ⟨?_, ?_⟩
  · calc k * (b * kInv) = b * (k * kInv) := by constructive_ring
      _ = b := by rw [hk]; constructive_ring
  · calc 1 + k * ((m - 1) * kInv) = 1 + (m - 1) * (k * kInv) := by constructive_ring
      _ = m := by rw [hk]; constructive_ring

end RowMatrices

/-! ## 5c. Words: a step next to its undo cancels

A word is a list of letters; a letter is a generator read forwards or backwards (its undo). The aggregate of a word
is the fold of its letters' values. A letter followed by its own undo can be removed without changing the aggregate,
and removing such pairs until none is left gives one reduced word per class: the free group's normal form, reached
here by a stack that cancels as it goes, with no choice made along the way. -/

section Words
variable {G : Type} [DecidableEq G]

/-- **The letter undone**: a generator read the other way. -/
def flipLetter (x : G × Bool) : G × Bool := (x.1, !x.2)

theorem flipLetter_flipLetter (x : G × Bool) : flipLetter (flipLetter x) = x := by
  cases x with | mk g b => cases b <;> rfl

/-- A word is **reduced** when no letter stands next to its own undo. -/
def ReducedWord : List (G × Bool) → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => y ≠ flipLetter x ∧ ReducedWord (y :: t)

theorem ReducedWord.tail {x : G × Bool} {t : List (G × Bool)} (h : ReducedWord (x :: t)) : ReducedWord t := by
  cases t with
  | nil => trivial
  | cons y r => exact h.2

/-- **Push a letter on a reduced word**, cancelling it against its undo if that is what stands next to it. -/
def pushLetter (x : G × Bool) : List (G × Bool) → List (G × Bool)
  | [] => [x]
  | y :: t => if y = flipLetter x then t else x :: y :: t

/-- **Reduce a word**: push its letters from the right, cancelling as they meet. -/
def reduceWord : List (G × Bool) → List (G × Bool)
  | [] => []
  | x :: w => pushLetter x (reduceWord w)

theorem pushLetter_reduced (x : G × Bool) : ∀ {s : List (G × Bool)}, ReducedWord s → ReducedWord (pushLetter x s)
  | [], _ => trivial
  | y :: t, h => by
    simp only [pushLetter]
    split
    · exact h.tail
    · next hne => exact ⟨hne, h⟩

/-- Every reduced word is reduced. -/
theorem reduceWord_reduced : ∀ w : List (G × Bool), ReducedWord (reduceWord w)
  | [] => trivial
  | x :: w => pushLetter_reduced x (reduceWord_reduced w)

/-- **A step and its undo cancel on a reduced word**: pushing the undo of x and then x gives the word back. -/
theorem pushLetter_pushLetter_flip (x : G × Bool) :
    ∀ {s : List (G × Bool)}, ReducedWord s → pushLetter x (pushLetter (flipLetter x) s) = s
  | [], _ => by simp only [pushLetter, ↓reduceIte]
  | y :: t, h => by
    by_cases hy : y = x
    · subst hy
      have h1 : pushLetter (flipLetter y) (y :: t) = t := by
        simp only [pushLetter, flipLetter_flipLetter, ↓reduceIte]
      rw [h1]
      cases t with
      | nil => rfl
      | cons z r =>
        have hz : z ≠ flipLetter y := h.1
        simp only [pushLetter, hz, ↓reduceIte]
    · have h1 : pushLetter (flipLetter x) (y :: t) = flipLetter x :: y :: t := by
        simp only [pushLetter, flipLetter_flipLetter, hy, ↓reduceIte]
      rw [h1]
      simp only [pushLetter, ↓reduceIte]

/-- **Cancelling a step next to its undo leaves the reduced word unchanged**, wherever the pair stands. -/
theorem reduceWord_cancel (x : G × Bool) (v : List (G × Bool)) :
    ∀ u : List (G × Bool), reduceWord (u ++ x :: flipLetter x :: v) = reduceWord (u ++ v)
  | [] => by
    simp only [List.nil_append, reduceWord]
    have := pushLetter_pushLetter_flip x (reduceWord_reduced v)
    exact this
  | a :: u => by simp only [List.cons_append, reduceWord]; rw [reduceWord_cancel x v u]

/-- A reduced word is its own reduced form. -/
theorem reduceWord_of_reduced : ∀ {w : List (G × Bool)}, ReducedWord w → reduceWord w = w
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: t, h => by
    have ih := reduceWord_of_reduced (w := y :: t) h.2
    simp only [reduceWord] at ih ⊢
    rw [ih]
    simp only [pushLetter, h.1, ↓reduceIte]

/-- **Equal up to cancelling**: the smallest equivalence on words that removes or inserts a step next to its undo. -/
inductive CancelEquiv : List (G × Bool) → List (G × Bool) → Prop
  | refl (w) : CancelEquiv w w
  | cancel (u v x) : CancelEquiv (u ++ x :: flipLetter x :: v) (u ++ v)
  | symm {w w'} : CancelEquiv w w' → CancelEquiv w' w
  | trans {w w' w''} : CancelEquiv w w' → CancelEquiv w' w'' → CancelEquiv w w''

/-- **One reduced word per class** (the free group's normal form): words equal up to cancelling reduce alike. -/
theorem reduceWord_eq_of_cancelEquiv {w w' : List (G × Bool)} (h : CancelEquiv w w') :
    reduceWord w = reduceWord w' := by
  induction h with
  | refl => rfl
  | cancel u v x => exact reduceWord_cancel x v u
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Cancelling inside a word survives putting a letter in front. -/
theorem CancelEquiv.cons (x : G × Bool) {w w' : List (G × Bool)} (h : CancelEquiv w w') :
    CancelEquiv (x :: w) (x :: w') := by
  induction h with
  | refl => exact .refl _
  | cancel u v y => exact CancelEquiv.cancel (x :: u) v y
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Cancelling inside a word survives putting another word behind. -/
theorem CancelEquiv.append_right (b : List (G × Bool)) {w w' : List (G × Bool)} (h : CancelEquiv w w') :
    CancelEquiv (w ++ b) (w' ++ b) := by
  induction h with
  | refl => exact .refl _
  | cancel u v x => simpa only [List.append_assoc, List.cons_append] using CancelEquiv.cancel u (v ++ b) x
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Every word is equal up to cancelling to its reduced form. -/
theorem cancelEquiv_reduceWord : ∀ w : List (G × Bool), CancelEquiv w (reduceWord w)
  | [] => .refl _
  | x :: w => by
    refine (CancelEquiv.cons x (cancelEquiv_reduceWord w)).trans ?_
    simp only [reduceWord]
    generalize reduceWord w = s
    cases s with
    | nil => exact .refl _
    | cons y t =>
      simp only [pushLetter]
      split
      · next hy => subst hy; exact CancelEquiv.cancel [] t x
      · exact .refl _

/-- Pushing a letter on only ever takes letters out: what is left stands in its old order. -/
theorem pushLetter_sublist (x : G × Bool) : ∀ s : List (G × Bool), (pushLetter x s).Sublist (x :: s)
  | [] => .refl _
  | y :: t => by
    simp only [pushLetter]
    split
    · exact .cons x (.cons y (.refl t))
    · exact .refl _

/-- **Reducing only takes letters out**: the reduced word is what is left of the word, in its old order. -/
theorem reduceWord_sublist : ∀ w : List (G × Bool), (reduceWord w).Sublist w
  | [] => .refl _
  | x :: w => (pushLetter_sublist x (reduceWord w)).trans ((List.Sublist.refl [x]).append (reduceWord_sublist w))

/-- So two words are equal up to cancelling exactly when they reduce to the same word. -/
theorem cancelEquiv_iff_reduceWord_eq (w w' : List (G × Bool)) :
    CancelEquiv w w' ↔ reduceWord w = reduceWord w' :=
  ⟨reduceWord_eq_of_cancelEquiv, fun h =>
    (cancelEquiv_reduceWord w).trans (h ▸ (cancelEquiv_reduceWord w').symm)⟩

section Aggregate
variable {R : Type} (op : R → R → R) (e : R) (f : G → R) (undo : G → R)

/-- **The value of a letter**: the generator's value, or its undo when read backwards. -/
def letterValue (x : G × Bool) : R := if x.2 then f x.1 else undo x.1

/-- **The aggregate of a word**: the fold of its letters' values. -/
def wordValue (w : List (G × Bool)) : R := (w.map (letterValue f undo)).foldr op e

variable (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hleft : ∀ a, op e a = a)
  (hcancel : ∀ g, op (f g) (undo g) = e) (hcancel' : ∀ g, op (undo g) (f g) = e)
include hassoc hleft hcancel hcancel'

theorem letterValue_cancel (x : G × Bool) (a : R) :
    op (letterValue f undo x) (op (letterValue f undo (flipLetter x)) a) = a := by
  cases x with
  | mk g b =>
    cases b <;> simp only [letterValue, flipLetter, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] <;> rw [← hassoc]
    · rw [hcancel' g, hleft]
    · rw [hcancel g, hleft]

theorem wordValue_pushLetter (x : G × Bool) (s : List (G × Bool)) :
    wordValue op e f undo (pushLetter x s) = op (letterValue f undo x) (wordValue op e f undo s) := by
  cases s with
  | nil => rfl
  | cons y t =>
    simp only [pushLetter]
    split
    · next hy =>
      subst hy
      simp only [wordValue, List.map_cons, List.foldr_cons]
      rw [letterValue_cancel op e f undo hassoc hleft hcancel hcancel' x]
    · rfl

/-- **Shrinking a word never changes its aggregate.** -/
theorem wordValue_reduceWord : ∀ w : List (G × Bool), wordValue op e f undo (reduceWord w) = wordValue op e f undo w
  | [] => rfl
  | x :: w => by
    simp only [reduceWord]
    rw [wordValue_pushLetter op e f undo hassoc hleft hcancel hcancel', wordValue_reduceWord w]
    rfl

/-- **A step next to its undo can be removed without changing the aggregate**, and so can any chain of such
    removals and insertions. -/
theorem wordValue_eq_of_cancelEquiv {w w' : List (G × Bool)} (h : CancelEquiv w w') :
    wordValue op e f undo w = wordValue op e f undo w' := by
  rw [← wordValue_reduceWord op e f undo hassoc hleft hcancel hcancel' w,
    ← wordValue_reduceWord op e f undo hassoc hleft hcancel hcancel' w', reduceWord_eq_of_cancelEquiv h]

end Aggregate

/-- **On the operation itself**: on dial k, take generators that each have an undo (core result 2.12). Cancelling a
    step next to its undo, or any chain of such removals and insertions, leaves the word's aggregate unchanged. -/
theorem wordValue_circK_eq_of_cancelEquiv {R : Type} [CommRing R] (k : R) (f : G → R)
    (hu : ∀ g, InvertibleOnDial k (f g)) {w w' : List (G × Bool)} (h : CancelEquiv w w') :
    wordValue (circK k) 0 f (fun g => (hu g).inverse) w = wordValue (circK k) 0 f (fun g => (hu g).inverse) w' :=
  wordValue_eq_of_cancelEquiv (circK k) 0 f (fun g => (hu g).inverse) (circK_assoc k) (zero_compose k)
    (fun g => (hu g).comp_inverse) (fun g => by rw [circK_comm k]; exact (hu g).comp_inverse) h

/-- On dial k the aggregate of a word is the aggregate of the chain of its letters' values. -/
theorem wordValue_circK_eq_aggregate {R : Type} [CommSemiring R] (k : R) (f undo : G → R) (w : List (G × Bool)) :
    wordValue (circK k) 0 f undo w = (chain k (w.map (letterValue f undo))).aggregate :=
  foldr_circK_eq_aggregate k _

end Words

/-! ## 5d. Loops on a finite complex: the edge-path group, and the aggregate as a flat rule

A finite complex here is points, edges between them and filled triangles. A loop is a word of edges (each read forwards
or backwards) that comes back to where it started. Two moves shrink a loop: cancel an edge next to its own reverse
(the cancelling step of 5c), and remove the three edges round a filled triangle. Loops equal up to these moves, with
joining as the product, are the edge-path group, which is the fundamental group of the complex. The aggregate of a
word under a rule that gives each edge a value with an undo, and gives the boundary of every filled triangle the
value zero, is the same for every loop in a class. A loop with a nonzero aggregate therefore can't be shrunk. -/

section EdgePaths
variable {V E T : Type} [DecidableEq E]

/-- Where a letter (an edge read forwards or backwards) starts. -/
def letterStart (src tgt : E → V) (x : E × Bool) : V := if x.2 then src x.1 else tgt x.1

/-- Where a letter ends. -/
def letterFinish (src tgt : E → V) (x : E × Bool) : V := if x.2 then tgt x.1 else src x.1

/-- **An edge path from u to v**: each letter starts where the last one finished. -/
def IsEdgePath (src tgt : E → V) : V → V → List (E × Bool) → Prop
  | u, v, [] => u = v
  | u, v, x :: w => letterStart src tgt x = u ∧ IsEdgePath src tgt (letterFinish src tgt x) v w

/-- **Equal up to the two moves**: cancel an edge next to its reverse, or remove the boundary of a filled triangle,
    anywhere in the word, in either direction. -/
inductive EdgeHomotopic (boundary : T → List (E × Bool)) : List (E × Bool) → List (E × Bool) → Prop
  | refl (w) : EdgeHomotopic boundary w w
  | cancel (u v x) : EdgeHomotopic boundary (u ++ x :: flipLetter x :: v) (u ++ v)
  | triangle (u v t) : EdgeHomotopic boundary (u ++ boundary t ++ v) (u ++ v)
  | symm {w w'} : EdgeHomotopic boundary w w' → EdgeHomotopic boundary w' w
  | trans {w w' w''} : EdgeHomotopic boundary w w' → EdgeHomotopic boundary w' w'' → EdgeHomotopic boundary w w''

variable {boundary : T → List (E × Bool)}

/-- The cancelling step of 5c is one of the two moves. -/
theorem EdgeHomotopic.of_cancelEquiv {w w' : List (E × Bool)} (h : CancelEquiv w w') : EdgeHomotopic boundary w w' := by
  induction h with
  | refl => exact .refl _
  | cancel u v x => exact .cancel u v x
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The moves survive joining another word on the left. -/
theorem EdgeHomotopic.append_left (a : List (E × Bool)) {w w' : List (E × Bool)} (h : EdgeHomotopic boundary w w') :
    EdgeHomotopic boundary (a ++ w) (a ++ w') := by
  induction h with
  | refl => exact .refl _
  | cancel u v x => simpa only [List.append_assoc] using EdgeHomotopic.cancel (a ++ u) v x
  | triangle u v t => simpa only [List.append_assoc] using EdgeHomotopic.triangle (a ++ u) v t
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The moves survive joining another word on the right. -/
theorem EdgeHomotopic.append_right (b : List (E × Bool)) {w w' : List (E × Bool)} (h : EdgeHomotopic boundary w w') :
    EdgeHomotopic boundary (w ++ b) (w' ++ b) := by
  induction h with
  | refl => exact .refl _
  | cancel u v x => simpa only [List.append_assoc, List.cons_append] using EdgeHomotopic.cancel u (v ++ b) x
  | triangle u v t => simpa only [List.append_assoc] using EdgeHomotopic.triangle u (v ++ b) t
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Joining is well defined on classes**: equal loops joined give equal loops. -/
theorem EdgeHomotopic.append {w w' z z' : List (E × Bool)} (hw : EdgeHomotopic boundary w w')
    (hz : EdgeHomotopic boundary z z') : EdgeHomotopic boundary (w ++ z) (w' ++ z') :=
  (EdgeHomotopic.append_right z hw).trans (EdgeHomotopic.append_left w' hz)

/-- **The way back**: a word read backwards, each letter flipped. -/
def reverseWord (w : List (E × Bool)) : List (E × Bool) := (w.map flipLetter).reverse

/-- **Every loop has an inverse class**: a word followed by itself backwards shrinks to the empty word. -/
theorem EdgeHomotopic.append_reverseWord : ∀ w : List (E × Bool), EdgeHomotopic boundary (w ++ reverseWord w) []
  | [] => .refl _
  | x :: w => by
    have hw : EdgeHomotopic boundary (w ++ reverseWord w) [] := EdgeHomotopic.append_reverseWord w
    have e1 : x :: w ++ reverseWord (x :: w) = [x] ++ (w ++ reverseWord w) ++ [flipLetter x] := by
      simp only [reverseWord, List.map_cons, List.reverse_cons, List.cons_append, List.nil_append,
        List.append_assoc]
    rw [e1]
    have e2 := EdgeHomotopic.append_right [flipLetter x] (EdgeHomotopic.append_left [x] hw)
    refine e2.trans ?_
    simpa only [List.append_nil, List.nil_append, List.cons_append] using
      (EdgeHomotopic.cancel (boundary := boundary) [] [] x)

/-- Joining a word's reverse with the word also shrinks to the empty word. -/
theorem EdgeHomotopic.reverseWord_append (w : List (E × Bool)) : EdgeHomotopic boundary (reverseWord w ++ w) [] := by
  have h : EdgeHomotopic boundary (reverseWord w ++ reverseWord (reverseWord w)) [] :=
    EdgeHomotopic.append_reverseWord (reverseWord w)
  have hr : reverseWord (reverseWord w) = w := by
    simp only [reverseWord, List.map_reverse, List.reverse_reverse, List.map_map]
    have : (flipLetter ∘ flipLetter : E × Bool → E × Bool) = id := by
      funext y; exact flipLetter_flipLetter y
    rw [this, List.map_id]
  rwa [hr] at h

section FlatRule
variable {R : Type} (op : R → R → R) (e : R) (f undo : E → R)
  (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hleft : ∀ a, op e a = a)
  (hcancel : ∀ g, op (f g) (undo g) = e) (hcancel' : ∀ g, op (undo g) (f g) = e)

/-- The aggregate of two words run together is the aggregate of each, composed. -/
theorem wordValue_append (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (hleft : ∀ a, op e a = a)
    (u v : List (E × Bool)) :
    wordValue op e f undo (u ++ v) = op (wordValue op e f undo u) (wordValue op e f undo v) := by
  simp only [wordValue, List.map_append]
  exact foldr_append_of_assoc op e hassoc hleft _ _

include hassoc hleft hcancel hcancel' in
/-- **A flat rule gives every class one aggregate.** If every filled triangle's boundary aggregates to zero, the two
    moves never change a word's aggregate; so a loop's aggregate depends only on its class in the edge-path group.
    Plain words: give each edge a value with an undo; if going round each filled triangle adds up to nothing, then
    shrinking a loop never changes what it adds up to.
    Formal: (∀ t, wordValue (∂t) = e) → EdgeHomotopic w w' → wordValue w = wordValue w'. -/
theorem wordValue_eq_of_edgeHomotopic (hflat : ∀ t, wordValue op e f undo (boundary t) = e)
    {w w' : List (E × Bool)} (h : EdgeHomotopic boundary w w') :
    wordValue op e f undo w = wordValue op e f undo w' := by
  induction h with
  | refl => rfl
  | cancel u v x =>
    exact wordValue_eq_of_cancelEquiv op e f undo hassoc hleft hcancel hcancel' (CancelEquiv.cancel u v x)
  | triangle u v t =>
    rw [wordValue_append op e f undo hassoc hleft, wordValue_append op e f undo hassoc hleft, hflat t, hassoc,
      hleft, wordValue_append op e f undo hassoc hleft]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end FlatRule

/-! A triangle whose inside is missing: three edges a → b → c → a with nothing filled. The loop round it can't be
shrunk, since the rule "edge 0 counts one, the others nothing" (on dial 0, where the operation is +) is flat
(there are no filled triangles) and gives the loop the value 1, while the empty loop has value 0. Filling the triangle
in shrinks the loop to nothing in one move. -/

/-- The loop once round the hollow triangle, as a word of its three edges. -/
def hollowLoop : List (Fin 3 × Bool) := [(0, true), (1, true), (2, true)]

/-- **A loop round a hole can't be shrunk**: on the hollow triangle (no filled triangles) the loop is not equal to the
    empty loop up to the two moves. -/
theorem hollowLoop_not_shrinkable : ¬ EdgeHomotopic (fun t : Empty => nomatch t) hollowLoop [] := by
  intro h
  have := wordValue_eq_of_edgeHomotopic (· + ·) (0 : Int) (fun g : Fin 3 => if g = 0 then 1 else 0)
    (fun g => -(if g = 0 then 1 else 0)) (fun a b c => Int.add_assoc a b c) (fun a => Int.zero_add a)
    (fun g => Int.add_right_neg _) (fun g => Int.add_left_neg _) (fun t => nomatch t) h
  revert this
  decide

/-- **Filled in, the same loop shrinks**: with the triangle filled, the loop is its boundary and one move removes it. -/
theorem hollowLoop_shrinks_when_filled : EdgeHomotopic (fun _ : Unit => hollowLoop) hollowLoop [] := by
  simpa only [List.nil_append, List.append_nil] using EdgeHomotopic.triangle (boundary := fun _ : Unit => hollowLoop) [] [] ()

/-- The loop round the triangle is an edge path from point 0 back to point 0, with edge i running from i to i + 1. -/
example : IsEdgePath (V := Fin 3) (fun i => i) (fun i => i + 1) 0 0 hollowLoop := by
  simp only [hollowLoop, IsEdgePath, letterStart, letterFinish]; decide

/-! ### Which dials tell loops apart

With two holes (one point, two edge loops a and b, nothing filled: the figure eight) the loop a·b·a⁻·b⁻ is a reduced
word, so it can't be shrunk; but any aggregate that ignores order gives it the value zero. Over commuting numbers the
operation ignores order on every dial, so it can tell loops round one hole apart and can't see a commutator. The same
operation on 2 × 2 whole-number matrices (still one dial, k = 1, but numbers that don't commute) keeps order, and the
same loop gets a nonzero value there. -/

/-- The commutator loop on the figure eight: a, then b, then a backwards, then b backwards. -/
def commutatorLoop : List (Fin 2 × Bool) := [(0, true), (1, true), (0, false), (1, false)]

/-- **Commuting numbers can't see the commutator**: on any dial k over a commutative ring, whatever values with undos
    the two loops get, the commutator loop aggregates to 0, the value of the empty loop. -/
theorem wordValue_circK_commutatorLoop {R : Type} [CommRing R] (k : R) (f undo : Fin 2 → R)
    (hcancel : ∀ g, circK k (f g) (undo g) = 0) :
    wordValue (circK k) 0 f undo commutatorLoop = 0 := by
  rw [wordValue_circK_eq_aggregate]
  have hp : (commutatorLoop.map (letterValue f undo)).Perm [f 0, undo 0, f 1, undo 1] := by
    simp only [commutatorLoop, List.map_cons, List.map_nil, letterValue, ↓reduceIte, Bool.false_eq_true]
    exact List.Perm.cons _ (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.refl _)))
  rw [Moves.LevelSets.aggregate_perm k hp]
  simp only [aggregate_cons, aggregate_nil]
  rw [circK_zero, ← circK_assoc, ← circK_assoc, hcancel 0, zero_compose, hcancel 1]

/-- **A word that is already reduced**: the commutator loop has no letter next to its own undo. -/
theorem commutatorLoop_reduced : ReducedWord commutatorLoop := by
  simp only [commutatorLoop, ReducedWord, flipLetter]; decide

/-- A 2 × 2 whole-number matrix, read row by row. -/
abbrev IntMatrix2 := Int × Int × Int × Int

/-- **The operation on 2 × 2 whole-number matrices** at k = 1: X ∘ Y = X + Y + X·Y. -/
def matrixCirc (x y : IntMatrix2) : IntMatrix2 :=
  let (a, b, c, d) := x
  let (p, q, r, s) := y
  (a + p + (a * p + b * r), b + q + (a * q + b * s), c + r + (c * p + d * r), d + s + (c * q + d * s))

theorem matrixCirc_assoc (x y z : IntMatrix2) : matrixCirc (matrixCirc x y) z = matrixCirc x (matrixCirc y z) := by
  obtain ⟨a, b, c, d⟩ := x; obtain ⟨p, q, r, s⟩ := y; obtain ⟨t, u, v, w⟩ := z
  simp only [matrixCirc, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring

theorem zero_matrixCirc (x : IntMatrix2) : matrixCirc (0, 0, 0, 0) x = x := by
  obtain ⟨p, q, r, s⟩ := x
  simp only [matrixCirc, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring

/-- The two steps: lifts [[1, 2], [0, 1]] and [[1, 0], [2, 1]] (each step is its lift minus the identity). -/
def pingStep : Fin 2 → IntMatrix2 := fun g => if g = 0 then (0, 2, 0, 0) else (0, 0, 2, 0)

/-- Their undos: lifts [[1, −2], [0, 1]] and [[1, 0], [−2, 1]]. -/
def pingUndo : Fin 2 → IntMatrix2 := fun g => if g = 0 then (0, -2, 0, 0) else (0, 0, -2, 0)

/-- **Matrices keep order**: with these two steps the commutator loop aggregates to a nonzero matrix (lift
    [[21, −8], [8, −3]]), so the loop round two holes can't be shrunk, which commuting numbers could not show. -/
theorem commutatorLoop_not_shrinkable :
    ¬ EdgeHomotopic (fun t : Empty => nomatch t) commutatorLoop [] := by
  intro h
  have := wordValue_eq_of_edgeHomotopic matrixCirc (0, 0, 0, 0) pingStep pingUndo matrixCirc_assoc zero_matrixCirc
    (by decide) (by decide) (fun t => nomatch t) h
  revert this
  decide

end EdgePaths

/-! ## 5e. Knot colourings: a crossing is a turn about the over-arc

Colour each arc of a knot diagram by a value. At a crossing the arc coming out from under is the arc going in, turned
by the stretch t about the over-arc's value b: c = t·a + (1 − t)·b. That is a two-number step (place (1 − t)·b,
stretch t), and on the dial whose wall sits at b (k·b = −1) it is the operation itself. All arcs one colour always
works and says nothing; two different colours need t to be a zero of the knot's Alexander polynomial (a known
theorem). Here the trefoil's condition is proved both ways; the other knots are computed. -/

section KnotColourings
variable {R : Type} [CommRing R]

/-- **A crossing is the operation**: on the dial k whose wall −1/k sits at the over-arc b (k·b = −1), composing the
    under-arc a with the element (1 − t)·b turns a about b by the stretch t.
    Plain words: crossing under an arc turns your colour about that arc's colour.
    Formal: k·b = −1 → a ∘ₖ ((1 − t)·b) = t·a + (1 − t)·b. -/
theorem crossing_is_circK (k a b t : R) (hk : k * b = -1) : circK k a ((1 - t) * b) = t * a + (1 - t) * b := by
  unfold circK
  calc a + (1 - t) * b + k * a * ((1 - t) * b) = a + (1 - t) * b + a * (1 - t) * (k * b) := by constructive_ring
    _ = t * a + (1 - t) * b := by rw [hk]; constructive_ring

/-- **The trefoil's condition, both ways**: its three arcs can be coloured with two of them 0 and 1 exactly when
    t² − t + 1 = 0 (crossings: arc 1 = turn of arc 0 about arc 2, arc 2 = turn of arc 1 about arc 0, arc 0 = turn of
    arc 2 about arc 1). Any colouring with two arcs whose difference has an undo can be moved and scaled to this one.
    Formal: (∃ x, 1 = t·0 + (1 − t)·x ∧ x = t·1 + (1 − t)·0 ∧ 0 = t·x + (1 − t)·1) ↔ t² − t + 1 = 0. -/
theorem trefoil_colouring_iff (t : R) :
    (∃ x : R, 1 = t * 0 + (1 - t) * x ∧ x = t * 1 + (1 - t) * 0 ∧ 0 = t * x + (1 - t) * 1) ↔
      t * t - t + 1 = 0 := by
  constructor
  · rintro ⟨x, h1, h2, -⟩
    have hx : x = t := by rw [h2]; constructive_ring
    subst hx
    calc x * x - x + 1 = x * x - x + (x * 0 + (1 - x) * x) := by rw [← h1]
      _ = 0 := by constructive_ring
  · intro h
    refine ⟨t, ?_, by constructive_ring, ?_⟩
    · calc (1 : R) = (t * 0 + (1 - t) * t) + (t * t - t + 1) := by constructive_ring
        _ = t * 0 + (1 - t) * t := by rw [h]; constructive_ring
    · calc (0 : R) = t * t - t + 1 := h.symm
        _ = t * t + (1 - t) * 1 := by constructive_ring

/-! A knot's polynomial reads the same forwards and backwards, so it is t^n times a polynomial in the trace
s = t + u of the number t and its undo u (t·u = 1): the trace dial k = s with the determinant dial d = 1. Each zero s
is one setting of the trace dial. One proof covers every length. The zeros of each knot's trace polynomial are
computed, not proved. -/

/-- **A turn and its undo, read on the trace**: tⁿ + uⁿ = 2·U(n+1) − s·U(n), where U is the Lucas sequence of the
    trace s = t + u and the determinant t·u.
    Plain words: n steps forward plus n steps back is a fixed recipe in the trace alone.
    Geometric: on the circle t turns one way and u the other; tⁿ + uⁿ is twice the shadow of n turns on the axis, and
    the shadow of n + 2 turns comes from the last two by the same rule that steps the trace dial.
    Formal: tⁿ + uⁿ = 2·lucas (t + u) (t·u) (n + 1) − (t + u)·lucas (t + u) (t·u) n. -/
theorem pow_add_pow_eq_trace_lucas (t u : R) :
    ∀ n : Nat, t ^ n + u ^ n =
      2 * Patterns.lucas (t + u) (t * u) (n + 1) - (t + u) * Patterns.lucas (t + u) (t * u) n := by
  have two : ∀ n : Nat, (t ^ n + u ^ n = 2 * Patterns.lucas (t + u) (t * u) (n + 1) -
      (t + u) * Patterns.lucas (t + u) (t * u) n) ∧ (t ^ (n + 1) + u ^ (n + 1) =
      2 * Patterns.lucas (t + u) (t * u) (n + 2) - (t + u) * Patterns.lucas (t + u) (t * u) (n + 1)) := by
    intro n
    induction n with
    | zero =>
      simp only [Patterns.lucas, OrderedFieldFacts.pow_zero]
      exact ⟨by constructive_ring, by constructive_ring⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hL3 : Patterns.lucas (t + u) (t * u) (n + 3) = (t + u) * Patterns.lucas (t + u) (t * u) (n + 2) -
          t * u * Patterns.lucas (t + u) (t * u) (n + 1) := Patterns.lucas_succ_succ _ _ (n + 1)
      have hL2 : Patterns.lucas (t + u) (t * u) (n + 2) = (t + u) * Patterns.lucas (t + u) (t * u) (n + 1) -
          t * u * Patterns.lucas (t + u) (t * u) n := Patterns.lucas_succ_succ _ _ n
      have e : t ^ (n + 2) + u ^ (n + 2) = (t + u) * (t ^ (n + 1) + u ^ (n + 1)) - t * u * (t ^ n + u ^ n) := by
        simp only [OrderedFieldFacts.pow_succ]; constructive_ring
      show t ^ (n + 2) + u ^ (n + 2) =
        2 * Patterns.lucas (t + u) (t * u) (n + 3) - (t + u) * Patterns.lucas (t + u) (t * u) (n + 2)
      rw [e, ih.1, ih.2, hL3, hL2]
      constructive_ring
  intro n; exact (two n).1

/-- **The trace polynomial of the j-th side**: 2·U(j+1) − s·U(j) on the trace dial s with the determinant dial 1. -/
def traceSide (s : R) (j : Nat) : R := 2 * Patterns.lucas s 1 (j + 1) - s * Patterns.lucas s 1 j

/-- **A palindrome on the trace dial**: centre coefficient c 0 and side coefficients c 1, …, c m, each side read
    by its trace polynomial. -/
def traceForm (s : R) (c : Nat → R) : Nat → R
  | 0 => c 0
  | m + 1 => traceForm s c m + c (m + 1) * traceSide s (m + 1)

/-- **A palindrome of degree 2n, first m side pairs**: c 0·tⁿ + Σⱼ c j·(t^(n+j) + t^(n−j)). -/
def palindromePoly (t : R) (c : Nat → R) (n : Nat) : Nat → R
  | 0 => c 0 * t ^ n
  | m + 1 => palindromePoly t c n m + c (m + 1) * (t ^ (n + (m + 1)) + t ^ (n - (m + 1)))

/-- **Every palindrome is a polynomial in the trace**, for every length: with t·u = 1 and m ≤ n,
    the first m side pairs of a degree-2n palindrome are tⁿ times the trace form in s = t + u.
    Plain words: a knot polynomial is a list of settings of one dial, the trace, with the determinant dial at 1.
    Geometric: each pair t^(n+j) + t^(n−j) is the turn t^j and its undo u^j around the middle power, so the whole
    polynomial is the middle power times shadows of turns, all read on the trace.
    Formal: t·u = 1 → m ≤ n → palindromePoly t c n m = tⁿ·traceForm (t + u) c m. -/
theorem palindromePoly_eq_trace (t u : R) (h : t * u = 1) (c : Nat → R) (n : Nat) :
    ∀ m, m ≤ n → palindromePoly t c n m = t ^ n * traceForm (t + u) c m
  | 0, _ => by simp only [palindromePoly, traceForm]; constructive_ring
  | m + 1, hm => by
    have ih := palindromePoly_eq_trace t u h c n m (Nat.le_of_succ_le hm)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
    have hside : traceSide (t + u) (m + 1) = t ^ (m + 1) + u ^ (m + 1) := by
      rw [pow_add_pow_eq_trace_lucas t u (m + 1), h]; rfl
    have hsub : n - (m + 1) = r := by rw [hr]; exact Nat.add_sub_cancel_left (m + 1) r
    have hpow : t ^ n * u ^ (m + 1) = t ^ r := by
      rw [hr, Nat.add_comm (m + 1) r, OrderedFieldFacts.pow_add, Semiring.mul_assoc,
        ← OrderedFieldFacts.mul_pow, h, OrderedFieldFacts.one_pow, Semiring.mul_one]
    have hpow2 : t ^ (n + (m + 1)) = t ^ n * t ^ (m + 1) := OrderedFieldFacts.pow_add t n (m + 1)
    simp only [palindromePoly, traceForm]
    rw [ih, hside, hsub, hpow2, ← hpow]
    constructive_ring

/-- **The wall at s = 2 is the value at t = 1**: the trace form at 2 is the palindrome at 1. A knot's polynomial is
    ±1 at t = 1 (a known fact about knots), so no knot has a setting on this wall. -/
theorem traceForm_two (c : Nat → R) (n : Nat) : traceForm 2 c n = palindromePoly 1 c n n := by
  rw [palindromePoly_eq_trace 1 1 (by constructive_ring) c n n (Nat.le_refl n), OrderedFieldFacts.one_pow]
  have : (1 : R) + 1 = 2 := by constructive_ring
  rw [this]; constructive_ring

/-- **The wall at s = −2 is the value at t = −1**: the palindrome at −1 is (−1)ⁿ times the trace form at −2. A knot's
    polynomial at t = −1 is odd (its determinant, a known fact about knots), so no knot has a setting on this wall
    either. -/
theorem palindromePoly_neg_one (c : Nat → R) (n : Nat) :
    palindromePoly (-1) c n n = (-1) ^ n * traceForm (-2) c n := by
  rw [palindromePoly_eq_trace (-1) (-1) (by constructive_ring) c n n (Nat.le_refl n)]
  have : (-1 : R) + -1 = -2 := by constructive_ring
  rw [this]

end KnotColourings

/-! ## 6. Small checks -/

/-- A blind split is not unique: on dial 4, 2 ∘ 12 and 5 ∘ 5 are both 110. -/
example : (chain (4 : Nat) [2, 12]).aggregate = (chain 4 [5, 5]).aggregate := rfl

/-- On (k, d) = (1, 2): 1, 2, 3 carried as pairs and multiplied, in two orders, give one state. -/
example : aggregateState (1 : Int) 2 [1, 2, 3] = aggregateState 1 2 [3, 1, 2] :=
  aggregateState_perm 1 2 (by decide)

end CircleOp
