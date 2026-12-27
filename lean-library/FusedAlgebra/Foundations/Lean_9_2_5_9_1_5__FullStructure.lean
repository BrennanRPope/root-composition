/-
  FusedAlgebra.Foundations.Lean_9_2_5_9_1_5__FullStructure: the full structure a chain builds (tree 9.2.5.9.1.5)
  ==============================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_5__full-structure/README.md.
  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice).

  **What is built.** Compose 2, 3 and 5 and you build three lengths, three rectangles and a box. The *full structure* is
  the list of all of them, each one a *piece* that keeps its own sides. Nothing is added up. Two structures join by the
  operation's own shape, a + b + a·b, read on lists: keep the first, keep the second, and put every piece of the first
  with every piece of the second.

    question                                  answer                                                    theorem
    what is it to a chain?                    a field, worked out from the links                        `Chain.fullStructure`
    does it still aggregate?                  add up its pieces' sizes and you have the aggregate,      `yield_aggregate_equal_sum_of_sizes_of_pieces`
                                              for every operation of the form a + b + (cross term)
    where are the layer aggregates?           they are one such sum, on every dial                         `layerAggregatesOfSteps_eq_sum_of_pieces`
    step by step, or all at once?             the same pieces                                           `fullStructure_perm_groups`
    an earlier moment, or a stretch of time?  read off the finished structure                           `fullStructure_window`
    can a join be undone?                     yes, from one number: how many pieces came first          `firstPart_join`, `secondPart_join`
    how else could it come apart?             only at a cut of the chain                                `split_of_fullStructure`

  Known mathematics: the pieces are the nonempty sublists of the links (the faces of a simplex, the corners of a cube
  but one); `join` is the join of simplicial complexes, kept in order; one plus the sum over pieces is the subset
  expansion of a product (`CircleOp.one_add_foldCirc_eq_corners`); with letters for links it is the Magnus
  transformation of a word. What is ours is the arrangement: the operation run on the pieces themselves, so that every
  aggregate is a reading of it.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_1__LevelSets
import FusedAlgebra.Foundations.Lean_9_2_5_9_1_1__CurveAggregates

namespace Moves.Layers

open CircleOp Lean.Grind Limits Limits.BracketConstructiveReals

set_option linter.unusedSectionVars false

/-! ## 1. Pieces, and joining two structures -/

section Pieces
variable {A B : Type}

/-- **Piece**: a choice of steps, one or more, in the order they were taken.
    Plain words: one step is a length, two make a rectangle, three a box, and so on. A piece keeps its sides; its size is
    worked out from them when it is wanted.
    Formal: a nonempty list over A, kept as its first entry and the rest.
    Standard terms: a nonempty scattered subword (combinatorics on words); a face of a simplex (topology). -/
structure Piece (A : Type) where
  /-- The earliest side. -/
  first : A
  /-- The later sides, in order. -/
  later : List A
deriving DecidableEq

namespace Piece

/-- **sides**: the steps a piece is made of, in order. -/
def sides (p : Piece A) : List A := p.first :: p.later

/-- **dimension**: how many sides. 1 is a length, 2 a rectangle, 3 a box. -/
def dimension (p : Piece A) : Nat := p.later.length + 1

/-- A step on its own: a piece with one side. -/
def ofStep (a : A) : Piece A := ⟨a, []⟩

/-- **followedBy**: the piece whose sides are those of s and then those of t. Dimensions add. -/
def followedBy (s t : Piece A) : Piece A := ⟨s.first, s.later ++ t.sides⟩

theorem followedBy_assoc (s t u : Piece A) : (s.followedBy t).followedBy u = s.followedBy (t.followedBy u) := by
  show Piece.mk _ ((s.later ++ (t.first :: t.later)) ++ u.sides) = Piece.mk _ (s.later ++ (t.first :: (t.later ++ u.sides)))
  rw [List.append_assoc]; rfl

theorem sides_followedBy (s t : Piece A) : (s.followedBy t).sides = s.sides ++ t.sides := rfl

theorem sides_injective : ∀ {p q : Piece A}, p.sides = q.sides → p = q
  | ⟨_, _⟩, ⟨_, _⟩, h => congr (congrArg Piece.mk (List.cons.inj h).1) (List.cons.inj h).2

end Piece

/-- **join**: two structures, one after the other.
    Plain words: keep every piece of S. Then, for each piece t of T, keep t, and put it after each piece of S.
    Formal: S ++ [t, s₁t, s₂t, … for t in T]: the operation a + b + a·b with "side by side" for + and "each with each"
    for ·, in the order in which the pieces are made.
    Standard terms: the join of two simplicial complexes (topology); `S UNION ALL T UNION ALL S CROSS JOIN T` (SQL). -/
def join (S T : List (Piece A)) : List (Piece A) := S ++ T.flatMap fun t => t :: S.map (·.followedBy t)

theorem nil_join (T : List (Piece A)) : join [] T = T := by
  show T.flatMap (fun t => [t]) = T; induction T with
  | nil => rfl
  | cons t T ih => rw [List.flatMap_cons, ih]; rfl

theorem join_nil (S : List (Piece A)) : join S [] = S := List.append_nil S

/-- Brackets don't matter, and the order of the pieces comes out the same too. -/
theorem join_assoc (S T U : List (Piece A)) : join (join S T) U = join S (join T U) := by
  unfold join
  rw [List.flatMap_append, List.append_assoc, List.flatMap_assoc]
  congr 2
  refine congrArg (fun g => List.flatMap g U) (funext fun u => ?_)
  rw [List.flatMap_cons, List.flatMap_map, List.map_append, List.map_flatMap]
  show u :: (_ ++ _) = (u :: _) ++ _
  rw [List.cons_append]
  congr 2
  refine congrArg (fun g => List.flatMap g T) (funext fun t => ?_)
  rw [List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => Piece.followedBy_assoc s t u

/-- **Counting pieces is dial 1**: with one more for "nothing", counts multiply. -/
theorem length_join (S T : List (Piece A)) : (join S T).length + 1 = (S.length + 1) * (T.length + 1) := by
  have h : ∀ T : List (Piece A), (T.flatMap fun t => t :: S.map (·.followedBy t)).length = T.length * (S.length + 1) := fun T => by
    induction T with
    | nil => exact (Nat.zero_mul _).symm
    | cons t T ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_map, List.length_cons, Nat.succ_mul, Nat.add_comm]
  unfold join
  rw [List.length_append, h, Nat.mul_succ, Nat.mul_comm (S.length + 1)]
  constructive_ring

/-! ## 2. The full structure of a chain -/

/-- **fullStructure**: every piece that a list of steps builds.
    Plain words: start with nothing and join the steps on, one at a time. For 2, 3, 5 it is 2, 3, 2·3, 5, 2·5, 3·5, 2·3·5.
    Formal: the aggregate of the chain of single steps under `join`: an aggregate that forgets nothing.
    Its order is the order in which pieces are made, so where a piece stands says which steps it uses: number the pieces from
    1, write the number in binary, and the 1s are the steps (first step in the last place).
    Standard terms: the nonempty subsequences of a list, in colexicographic order. -/
def fullStructure (l : List A) : List (Piece A) := (Chain.mk join [] (l.map fun a => [Piece.ofStep a])).aggregate

/-- **fullStructure** as a field of a chain: worked out from the links, so nothing new is stored. -/
def _root_.CircleOp.Chain.fullStructure (c : Chain A) : List (Piece A) := Moves.Layers.fullStructure c.links

theorem fullStructure_cons (a : A) (l : List A) : fullStructure (a :: l) = join [Piece.ofStep a] (fullStructure l) := rfl

/-- One step builds one piece, the line that is the step. So an entry of the log is the snapshot of a log with only that entry
    in it. -/
theorem fullStructure_of_one_step (a : A) : fullStructure [a] = [Piece.ofStep a] := rfl

/-- **Cut a chain anywhere and its structure is the join of the two parts' structures.** -/
theorem fullStructure_append (l l' : List A) : fullStructure (l ++ l') = join (fullStructure l) (fullStructure l') := by
  unfold fullStructure; rw [List.map_append]
  exact foldr_append_of_assoc join [] join_assoc nil_join _ _

/-- n steps build 2ⁿ − 1 pieces. -/
theorem length_fullStructure : ∀ l : List A, (fullStructure l).length + 1 = 2 ^ l.length
  | [] => rfl
  | a :: l => by
    rw [fullStructure_cons, length_join, length_fullStructure l]
    show 2 * 2 ^ l.length = 2 ^ (l.length + 1); rw [Nat.pow_succ, Nat.mul_comm]

/-! ## 3. Step by step -/

/-- **builtBy**: what one more step x adds to a structure S: itself, and one new piece on top of each piece already there. -/
def builtBy (S : List (Piece A)) (x : A) : List (Piece A) := Piece.ofStep x :: S.map (·.followedBy (Piece.ofStep x))

/-- **The structure only ever grows at its end**: a step adds what it builds and changes nothing already there. -/
theorem fullStructure_step (l : List A) (x : A) : fullStructure (l ++ [x]) = fullStructure l ++ builtBy (fullStructure l) x := by
  rw [fullStructure_append]
  show _ ++ (_ ++ []) = _; rw [List.append_nil]; rfl

/-- What each step of l builds, when S is already there: one list of pieces for each step. -/
def builtByEach : List (Piece A) → List A → List (List (Piece A))
  | _, [] => []
  | S, x :: l => builtBy S x :: builtByEach (S ++ builtBy S x) l

/-- **stepByStep**: the structure kept by step. The n-th entry holds the lines, planes, volumes and so on that step n made.
    Standard terms: the changes that each entry of an event log made (computing). The log itself is the list of steps. -/
def stepByStep (l : List A) : List (List (Piece A)) := builtByEach [] l

/-- **Run the steps' entries together and you have the full structure**, piece for piece and in the same order. -/
theorem flatten_stepByStep (l : List A) : (stepByStep l).flatten = fullStructure l := by
  have h : ∀ (l : List A) (S : List (Piece A)), S ++ (builtByEach S l).flatten = join S (fullStructure l) := fun l => by
    induction l with
    | nil => intro S; rfl
    | cons x l ih =>
      intro S
      have b : S ++ builtBy S x = join S [Piece.ofStep x] := by unfold join; rw [List.flatMap_cons]; exact congrArg (S ++ ·) (List.append_nil _).symm
      show S ++ (builtBy S x ++ (builtByEach (S ++ builtBy S x) l).flatten) = _
      rw [← List.append_assoc, ih, b, join_assoc]; rfl
  exact (h l []).trans (nil_join _)

/-- **ofDimension**: the pieces with d sides: 1 for the lines, 2 for the planes, 3 for the volumes. -/
def ofDimension (d : Nat) (S : List (Piece A)) : List (Piece A) := S.filter fun p => decide (d = p.dimension)

/-- **A step sweeps what is there.** Its line is itself. Its planes are the lines already there, each swept along it; its volumes
    are the planes already there, each swept along it; and so on up, in one statement for every dimension.
    Formal: the pieces with d + 1 sides that x adds to S are the pieces of S with d sides, each followed by x, and x itself when
    d = 0.
    Standard terms: extrusion (graphics); Pascal's rule, on the pieces themselves (combinatorics). -/
theorem ofDimension_builtBy (d : Nat) (S : List (Piece A)) (x : A) :
    ofDimension (d + 1) (builtBy S x) = ofDimension (d + 1) [Piece.ofStep x] ++ (ofDimension d S).map (·.followedBy (Piece.ofStep x)) := by
  unfold ofDimension builtBy
  rw [← List.singleton_append, List.filter_append, List.filter_map]
  congr 2
  exact congrArg (List.filter · S) (funext fun p => by
    show decide (d + 1 = (p.later ++ [x]).length + 1) = decide (d = p.later.length + 1)
    rw [List.length_append]; exact decide_eq_decide.mpr ⟨Nat.succ.inj, congrArg (· + 1)⟩)

end Pieces

/-! ## 4. It still aggregates -/

/-- **CrossTerm**: a way to put two things together that spreads over sums and doesn't mind brackets.
    Plain words: what composing adds beyond the two parts. For numbers on dial k it is k·a·b.
    Formal: an associative product on a commutative monoid (B, +, 0), additive in each input, with 0 absorbing. The dial is
    inside it, so one statement covers every dial.
    Standard terms: the multiplication of a semiring that need not have a 1 (algebra).
    Settings: numbers on dial k (`CrossTerm.onDial`); layer aggregates on dial k (`CrossTerm.ofLayerAggregates`). -/
structure CrossTerm (B : Type) [AddCommMonoid B] where
  /-- The product itself. -/
  cross : B → B → B
  assoc : ∀ a b c, cross (cross a b) c = cross a (cross b c)
  add_left : ∀ a b c, cross (a + b) c = cross a c + cross b c
  add_right : ∀ a b c, cross a (b + c) = cross a b + cross a c
  zero_left : ∀ a, cross 0 a = 0
  zero_right : ∀ a, cross a 0 = 0

namespace CrossTerm
variable {A B : Type} [AddCommMonoid B] (X : CrossTerm B) (f : A → B)

/-- **compose**: the operation with this cross term, a + b + (a crossed with b). -/
def compose (a b : B) : B := a + b + X.cross a b

/-- The size of the piece with first side a and later sides l. -/
def sizeFrom : A → List A → B
  | a, [] => f a
  | a, b :: l => X.cross (f a) (sizeFrom b l)

/-- **size**: a piece's sides, read by f and crossed together. On dial k a piece with n sides has size k^(n − 1) times
    their product (`size_onDial`). -/
def size (p : Piece A) : B := X.sizeFrom f p.first p.later

theorem size_followedBy (s t : Piece A) : X.size f (s.followedBy t) = X.cross (X.size f s) (X.size f t) := by
  have h : ∀ (l : List A) (a : A), X.sizeFrom f a (l ++ t.sides) = X.cross (X.sizeFrom f a l) (X.size f t) := fun l => by
    induction l with
    | nil => intro a; rfl
    | cons b l ih => intro a; show X.cross (f a) (X.sizeFrom f b (l ++ t.sides)) = _; rw [ih b, ← X.assoc]; rfl
  exact h s.later s.first

/-- **sumOfSizes**: add up the sizes of a list of pieces. -/
def sumOfSizes (S : List (Piece A)) : B := (Chain.mk (· + ·) 0 (S.map (X.size f))).aggregate

theorem zero_add' (a : B) : 0 + a = a := by rw [AddCommMonoid.add_comm, AddCommMonoid.add_zero]

theorem add_shuffle (a b c d : B) : a + b + (c + d) = a + c + (b + d) := by
  rw [AddCommMonoid.add_assoc, ← AddCommMonoid.add_assoc b c d, AddCommMonoid.add_comm b c, AddCommMonoid.add_assoc c b d, ← AddCommMonoid.add_assoc]

theorem sumOfSizes_cons (p : Piece A) (S : List (Piece A)) : X.sumOfSizes f (p :: S) = X.size f p + X.sumOfSizes f S := rfl

theorem sumOfSizes_append (S T : List (Piece A)) : X.sumOfSizes f (S ++ T) = X.sumOfSizes f S + X.sumOfSizes f T := by
  unfold sumOfSizes; rw [List.map_append]
  exact foldr_append_of_assoc (· + ·) 0 AddCommMonoid.add_assoc zero_add' _ _

theorem sumOfSizes_map_followedBy (t : Piece A) : ∀ S : List (Piece A),
    X.sumOfSizes f (S.map (·.followedBy t)) = X.cross (X.sumOfSizes f S) (X.size f t)
  | [] => (X.zero_left _).symm
  | s :: S => by
    rw [List.map_cons, sumOfSizes_cons, sumOfSizes_cons, X.add_left, sumOfSizes_map_followedBy t S, size_followedBy]

/-- **Join, then add up, or add up, then compose: the same.** The pieces made across the join are the cross term. -/
theorem sumOfSizes_join (S T : List (Piece A)) : X.sumOfSizes f (join S T) = X.compose (X.sumOfSizes f S) (X.sumOfSizes f T) := by
  have h : ∀ T : List (Piece A), X.sumOfSizes f (T.flatMap fun t => t :: S.map (·.followedBy t))
      = X.sumOfSizes f T + X.cross (X.sumOfSizes f S) (X.sumOfSizes f T) := fun T => by
    induction T with
    | nil => show (0 : B) = 0 + X.cross _ 0; rw [X.zero_right, zero_add']
    | cons t T ih =>
      rw [List.flatMap_cons, sumOfSizes_append, ih, sumOfSizes_cons, sumOfSizes_cons, sumOfSizes_map_followedBy, X.add_right]
      exact add_shuffle _ _ _ _
  unfold join compose; rw [sumOfSizes_append, h, AddCommMonoid.add_assoc]

/-- **yield aggregate equal sum of sizes of pieces** (a candidate move; name to be settled).
    Plain words: build every piece, work out each one's size, add them up, and you have what composing the steps gives. So
    nothing is lost by keeping the pieces: the aggregate is still there to be read, and so is the sum over any
    part of them.
    Formal: for any operation a + b + cross(a, b) and any reading f of the steps, the sum over the pieces of l of their
    sizes is the aggregate of f x₁, …, f xₙ.
    A flow move: yield aggregate relation by stepwise relation, with the relation
    "this is the sum of that structure's sizes", which `sumOfSizes_join` says composing keeps.
    Shape: a block that has grown by one slab per step is its starting cube and all the pieces the cuts leave.
    Settings: numbers on dial k (`aggregate_on_dial_eq_sum_of_pieces`); layer aggregates (`layerAggregatesOfSteps_eq_sum_of_pieces`); a curve's
    layer aggregates, from any cut of it (`Curve.sum_over_pieces_of_cut_eq_layerAggregates`).
    Standard terms: the subset expansion of a product, ∏(1 + xᵢ) = Σ over subsets (algebra); inclusion–exclusion on
    dial −1 (probability); a replay of an event log (computing: there the word for it is a projection, and "aggregate"
    names the object that owns the log).
    Mathlib: `Finset.prod_one_add`, for a commutative product with a 1. -/
theorem yield_aggregate_equal_sum_of_sizes_of_pieces (l : List A) :
    X.sumOfSizes f (fullStructure l) = (Chain.mk X.compose 0 (l.map f)).aggregate :=
  yield_aggregate_relation_by_stepwise_relation
    (.ofMap (op := join) (e := []) (op' := X.compose) (e' := 0) (X.sumOfSizes f) rfl (X.sumOfSizes_join f))
    (fun a => [Piece.ofStep a]) f l fun a _ => AddCommMonoid.add_zero (f a)

/-- One step builds one piece, itself. -/
theorem sumOfSizes_of_one_step (a : A) : X.sumOfSizes f (fullStructure [a]) = f a := AddCommMonoid.add_zero (f a)

/-- **What one step adds**: its own size, and its cross term with everything before it. -/
theorem sumOfSizes_builtBy (S : List (Piece A)) (x : A) :
    X.sumOfSizes f (builtBy S x) = f x + X.cross (X.sumOfSizes f S) (f x) := by
  unfold builtBy; rw [sumOfSizes_cons, sumOfSizes_map_followedBy]; rfl

/-- **What one step adds in one dimension**: from planes on up, the pieces one dimension down that were already there, summed and
    then crossed with the step. On dial 1, after 2 and 3 a step of 5 adds (2 + 3)·5 = 25 of plane and 6·5 = 30 of volume. -/
theorem sumOfSizes_ofDimension_builtBy (d : Nat) (S : List (Piece A)) (x : A) :
    X.sumOfSizes f (ofDimension (d + 2) (builtBy S x)) = X.cross (X.sumOfSizes f (ofDimension (d + 1) S)) (f x) := by
  rw [ofDimension_builtBy, sumOfSizes_append, sumOfSizes_map_followedBy]
  exact zero_add' _

end CrossTerm

/-! ### Numbers, on every dial -/

section Dial
variable {A R : Type} [CommSemiring R]

/-- The cross term of numbers on dial k: k·(a·b). -/
def CrossTerm.onDial (k : R) : CrossTerm R where
  cross a b := k * (a * b)
  assoc a b c := by constructive_ring
  add_left a b c := by constructive_ring
  add_right a b c := by constructive_ring
  zero_left a := by constructive_ring
  zero_right a := by constructive_ring

theorem compose_onDial (k : R) : (CrossTerm.onDial k).compose = circK k := funext fun a => funext fun b => by
  show a + b + k * (a * b) = circK k a b; unfold circK; constructive_ring

/-- **The size of a piece on dial k**: k once for every side after the first, times the product of the sides. -/
theorem size_onDial (k : R) (f : A → R) : ∀ p : Piece A, (CrossTerm.onDial k).size f p = k ^ p.later.length * prodL (p.sides.map f)
  | ⟨a, l⟩ => by
    show (CrossTerm.onDial k).sizeFrom f a l = k ^ l.length * (f a * prodL (l.map f))
    induction l generalizing a with
    | nil => show f a = k ^ 0 * (f a * 1); rw [Semiring.pow_zero]; constructive_ring
    | cons b l ih =>
      show k * (f a * (CrossTerm.onDial k).sizeFrom f b l) = k ^ (l.length + 1) * (f a * (f b * prodL (l.map f)))
      rw [ih b, Semiring.pow_succ]; constructive_ring

/-- **Every aggregate is a sum over pieces**: the number a chain comes to on dial k is the sum, over every choice of its
    links, of k^(sides − 1) times the product of the sides. On dial 0 only the lengths count; on dial 1 every piece counts
    once; on dial −1 the signs alternate. -/
theorem aggregate_on_dial_eq_sum_of_pieces (k : R) (l : List R) :
    (chain k l).aggregate = (chain 0 ((fullStructure l).map fun p => k ^ p.later.length * prodL p.sides)).aggregate := by
  have h := (CrossTerm.onDial k).yield_aggregate_equal_sum_of_sizes_of_pieces (fun a => a) l
  rw [List.map_id', compose_onDial] at h
  refine Eq.trans h.symm ?_
  unfold CrossTerm.sumOfSizes chain
  rw [show (circK (0 : R)) = (· + ·) from funext fun a => funext fun b => circK_weight_zero a b]
  congr 2
  exact List.map_congr_left fun p _ => by rw [size_onDial, List.map_id']

/-- **What one step adds on dial k**: the step times the slope so far, 1 + k·(the aggregate so far). -/
theorem sum_builtBy_on_dial (k : R) (l : List R) (x : R) :
    (CrossTerm.onDial k).sumOfSizes (fun a => a) (builtBy (fullStructure l) x) = x * (1 + k * (chain k l).aggregate) := by
  rw [CrossTerm.sumOfSizes_builtBy, CrossTerm.yield_aggregate_equal_sum_of_sizes_of_pieces, List.map_id', compose_onDial]
  show x + k * ((chain k l).aggregate * x) = _; constructive_ring

end Dial

/-! ### Layer aggregates -/

section LayerAggregatesAsSums
variable {A R ι : Type} [CommSemiring R]
open LayerAggregates

-- `cutSum_nothing_after` (nothing at the back makes nothing): same statement as `cutSum_zero_right` (page 9.2.5.9.1),
-- kept there (one proof per fact, Dec 25, 2026).

/-- Layer aggregates add entry by entry. -/
instance : AddCommMonoid (LayerAggregates R ι) where
  zero := rest
  add a b := ⟨fun w => a.entry w + b.entry w, by rw [a.empty, b.empty]; constructive_ring⟩
  add_zero a := LayerAggregates.ext (funext fun w => by show a.entry w + 0 = _; constructive_ring)
  add_comm a b := LayerAggregates.ext (funext fun w => by show a.entry w + b.entry w = b.entry w + a.entry w; constructive_ring)
  add_assoc a b c := LayerAggregates.ext (funext fun w => by
    show a.entry w + b.entry w + c.entry w = a.entry w + (b.entry w + c.entry w); constructive_ring)

/-- The cross term of layer aggregates on dial k: k times the cut sum. Composing with it is composing layer aggregates.
    Was: CrossTerm.ofRecords (renamed Dec 24, 2026, with LayerAggregates). -/
def CrossTerm.ofLayerAggregates (k : R) : CrossTerm (LayerAggregates R ι) where
  cross a b := ⟨fun w => k * cutSum a.entry b.entry w, by simp only [cutSum]; rw [a.empty]; constructive_ring⟩
  assoc a b c := LayerAggregates.ext (funext fun w => by
    show k * cutSum (fun u => k * cutSum a.entry b.entry u) c.entry w = k * cutSum a.entry (fun u => k * cutSum b.entry c.entry u) w
    have h1 := cutSum_add_mul_left k c.entry (cutSum a.entry b.entry) (fun _ => 0) w
    have h2 := cutSum_add_mul_right k (fun _ => 0) (cutSum b.entry c.entry) a.entry w
    rw [cutSum_of_zero_after c.entry (fun _ => 0) w fun _ _ => rfl] at h1
    rw [cutSum_zero_right] at h2
    rw [show (fun u => k * cutSum a.entry b.entry u) = fun u => k * cutSum a.entry b.entry u + 0 from funext fun u => by constructive_ring, h1,
      show (fun u => k * cutSum b.entry c.entry u) = fun u => 0 + k * cutSum b.entry c.entry u from funext fun u => by constructive_ring, h2,
      cutSum_assoc]
    constructive_ring)
  add_left a b c := LayerAggregates.ext (funext fun w => by
    show k * cutSum (fun u => a.entry u + b.entry u) c.entry w = k * cutSum a.entry c.entry w + k * cutSum b.entry c.entry w
    have h := cutSum_add_mul_left 1 c.entry a.entry b.entry w
    rw [show (fun u => a.entry u + b.entry u) = fun u => 1 * a.entry u + b.entry u from funext fun u => by constructive_ring, h]
    constructive_ring)
  add_right a b c := LayerAggregates.ext (funext fun w => by
    show k * cutSum a.entry (fun u => b.entry u + c.entry u) w = k * cutSum a.entry b.entry w + k * cutSum a.entry c.entry w
    have h := cutSum_add_mul_right 1 b.entry c.entry a.entry w
    rw [show (fun u => b.entry u + c.entry u) = fun u => b.entry u + 1 * c.entry u from funext fun u => by constructive_ring, h]
    constructive_ring)
  zero_left a := LayerAggregates.ext (funext fun w => by
    show k * cutSum (fun _ => 0) a.entry w = 0
    rw [cutSum_of_zero_after a.entry (fun _ => 0) w fun _ _ => rfl]; constructive_ring)
  zero_right a := LayerAggregates.ext (funext fun w => by
    show k * cutSum a.entry (fun _ => 0) w = 0; rw [cutSum_zero_right]; constructive_ring)

theorem compose_ofLayerAggregates (k : R) : (CrossTerm.ofLayerAggregates (R := R) (ι := ι) k).compose = LayerAggregates.compose k := rfl

/-- **The layer aggregates are a sum over pieces**: add up the layer aggregates of all the pieces and you have the layer aggregates the steps
    compose to, on every dial. -/
theorem layerAggregatesOfSteps_eq_sum_of_pieces (k : R) (v : A → ι → R) (l : List A) :
    layerAggregatesOfSteps k (l.map v) = (CrossTerm.ofLayerAggregates k).sumOfSizes (fun a => step (v a)) (fullStructure l) := by
  rw [CrossTerm.yield_aggregate_equal_sum_of_sizes_of_pieces]
  unfold layerAggregatesOfSteps; rw [List.map_map]; rfl

/-- **A piece has one kind of entry**: at a word with as many letters as it has sides, k^(sides − 1) times what each side has
    of its letter; everywhere else, 0. -/
theorem entry_size (k : R) (v : A → ι → R) (p : Piece A) (w : List ι) :
    ((CrossTerm.ofLayerAggregates k).size (fun a => step (v a)) p).entry w
      = if w.length = p.dimension then k ^ p.later.length * productOfSides (p.sides.map v) w else 0 := by
  obtain ⟨a, l⟩ := p
  show ((CrossTerm.ofLayerAggregates k).sizeFrom (fun a => step (v a)) a l).entry w
    = if w.length = l.length + 1 then k ^ l.length * productOfSides (v a :: l.map v) w else 0
  induction l generalizing a w with
  | nil =>
    match w with
    | [] => rfl
    | [i] => show v a i = k ^ 0 * (v a i * 1); rw [Semiring.pow_zero]; constructive_ring
    | _ :: _ :: w => exact (ite_eq_right (Nat.succ_ne_zero w.length ∘ Nat.succ.inj)).symm
  | cons b l ih =>
    match w with
    | [] => exact LayerAggregates.empty _
    | i :: w =>
      show k * ((step (v a)).entry [] * _ + cutSum (fun u => (step (v a)).entry (i :: u)) ((CrossTerm.ofLayerAggregates k).sizeFrom _ b l).entry w) = _
      rw [cutSum_of_zero_after _ (fun u => (step (v a)).entry (i :: u)) w fun _ _ => rfl, ih w b]
      show k * (0 * _ + v a i * _) = _
      by_cases h : w.length = l.length + 1
      · rw [ite_eq_left h, ite_eq_left (show (i :: w).length = (b :: l).length + 1 from congrArg (· + 1) h)]
        show _ = k ^ (l.length + 1) * (v a i * productOfSides (v b :: l.map v) w)
        rw [Semiring.pow_succ]; constructive_ring
      · rw [ite_eq_right h, ite_eq_right (show ¬ (i :: w).length = (b :: l).length + 1 from fun e => h (Nat.succ.inj e))]; constructive_ring

/-- Reading one entry of a sum of layer aggregates is adding up that entry. -/
theorem entry_sumOfSizes (X : CrossTerm (LayerAggregates R ι)) (f : A → LayerAggregates R ι) (w : List ι) : ∀ S : List (Piece A),
    (X.sumOfSizes f S).entry w = (chain 0 (S.map fun p => (X.size f p).entry w)).aggregate := fun S => by
  unfold CrossTerm.sumOfSizes
  rw [map_aggregate_of_any_operation (op' := circK 0) (e' := 0) (fun b : LayerAggregates R ι => b.entry w) rfl
    (fun a b => (circK_weight_zero _ _).symm), List.map_map]; rfl

/-- Adding up over the pieces that pass a test is adding up over all of them, with 0 for the rest. -/
theorem sum_filter {α : Type} (P : α → Prop) [DecidablePred P] (g : α → R) : ∀ S : List α,
    (chain 0 (S.map fun p => if P p then g p else 0)).aggregate = (chain 0 ((S.filter fun p => decide (P p)).map g)).aggregate
  | [] => rfl
  | p :: S => by
    rw [List.map_cons, aggregate_cons, sum_filter P g S]
    by_cases h : P p
    · rw [ite_eq_left h, List.filter_cons_of_pos (p := fun p => decide (P p)) (decide_eq_true h), List.map_cons, aggregate_cons]
    · rw [ite_eq_right h, List.filter_cons_of_neg (p := fun p => decide (P p)) (by rw [decide_eq_false h]; exact Bool.false_ne_true), circK_weight_zero]; constructive_ring

/-- **One sum for each order of directions**: an entry of the layer aggregates adds up the pieces with that many sides, each
    read in those directions, first side along the first letter and so on. -/
theorem entry_layerAggregatesOfSteps_eq_sum_of_pieces (k : R) (v : A → ι → R) (l : List A) (w : List ι) :
    (layerAggregatesOfSteps k (l.map v)).entry w
      = (chain 0 ((ofDimension w.length (fullStructure l)).map
          fun p => k ^ p.later.length * productOfSides (p.sides.map v) w)).aggregate := by
  unfold ofDimension; rw [layerAggregatesOfSteps_eq_sum_of_pieces, entry_sumOfSizes, ← sum_filter]
  congr 2
  exact List.map_congr_left fun p _ => entry_size k v p w

/-- **One sum for each dimension**: on dial k, the pieces with n + 1 sides add up to kⁿ times the elementary symmetric
    polynomial of that degree. -/
theorem sum_of_dimension_eq_esymm (k : R) (l : List R) (n : Nat) :
    (chain 0 ((ofDimension (n + 1) (fullStructure l)).map fun p => k ^ p.later.length * prodL p.sides)).aggregate
      = k ^ n * Moves.Borrowed.esymm l (n + 1) := by
  have h := entry_layerAggregatesOfSteps_eq_sum_of_pieces k (fun a (_ : Unit) => a) l (() :: List.replicate n ())
  rw [yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum, List.length_replicate,
    show () :: List.replicate n () = List.replicate (n + 1) () from rfl, iteratedSum_one_direction, List.length_replicate] at h
  rw [h]
  have e : ∀ (l : List R) (n : Nat), n = l.length → productOfSides (l.map fun a (_ : Unit) => a) (List.replicate n ()) = prodL l := fun l => by
    induction l with
    | nil => intro n h; subst h; rfl
    | cons a l ih => intro n h; subst h; show a * _ = a * _; rw [ih _ rfl]
  congr 2
  exact List.map_congr_left fun p hp => by
    rw [e p.sides (n + 1) (of_decide_eq_true (List.mem_filter.mp hp).2)]

/-- **The sums by dimension add up to the aggregate**: the recipe is yield aggregate equal by levelwise composition on dial 0,
    with a piece's dimension as the key. Any other key, such as which directions the sides take, works the same way. -/
theorem aggregate_eq_sum_over_dimensions (k : R) (l : List R) :
    (chain k l).aggregate = (chain 0 ((LevelSets.partition_into_level_sets Piece.dimension (fullStructure l)).map fun U =>
      (chain 0 (((fullStructure l).filter U).map fun p => k ^ p.later.length * prodL p.sides)).aggregate)).aggregate :=
  (aggregate_on_dial_eq_sum_of_pieces k l).trans (LevelSets.yield_aggregate_equal_by_levelwise_composition 0 _ _ _)

/-- **Give every step a direction of its own and the layer aggregates count pieces**: on dial 1 the entry at a word is how many pieces
    have exactly those sides. So the full structure is a set of layer aggregates too: that of the walk in which no two steps share
    a direction. Here a step's direction is its name in the list, so for that walk the names have to be different (each step's
    place in the chain will do), and then every entry is 0 or 1. Steps with one name share a direction, and are counted. The layer aggregates of the walk itself fold directions together. -/
theorem entry_of_own_directions_counts_pieces [DecidableEq A] (l w : List A) :
    (layerAggregatesOfSteps (1 : Nat) (l.map fun a i => if i = a then 1 else 0)).entry w = ((fullStructure l).filter fun p => decide (p.sides = w)).length := by
  have e : ∀ l w : List A, w.length = l.length → productOfSides (l.map fun a i => if i = a then (1 : Nat) else 0) w = if l = w then 1 else 0 := fun l => by
    induction l with
    | nil => intro w h; match w with | [] => rfl
    | cons a l ih =>
      intro w h
      match w, h with
      | i :: w, h =>
        show (if i = a then 1 else 0) * productOfSides _ w = _
        rw [ih w (Nat.succ.inj h)]
        by_cases h1 : i = a <;> by_cases h2 : l = w
        · subst h1; subst h2; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, Nat.mul_one]
        · rw [ite_eq_right h2, Nat.mul_zero, ite_eq_right fun e => h2 (List.cons.inj e).2]
        · rw [ite_eq_right h1, Nat.zero_mul, ite_eq_right fun e => h1 (List.cons.inj e).1.symm]
        · rw [ite_eq_right h1, Nat.zero_mul, ite_eq_right fun e => h1 (List.cons.inj e).1.symm]
  have count : ∀ S : List (Piece A), (chain (0 : Nat) (S.map fun _ => 1)).aggregate = S.length := fun S => by
    induction S with
    | nil => rfl
    | cons p S ih => rw [List.map_cons, aggregate_cons, ih, circK_weight_zero, List.length_cons, Nat.add_comm]
  rw [layerAggregatesOfSteps_eq_sum_of_pieces, entry_sumOfSizes, ← count, ← sum_filter]
  congr 2
  exact List.map_congr_left fun p _ => by
    refine (entry_size 1 (fun a i => if i = a then 1 else 0) p w).trans ?_
    by_cases h : w.length = p.dimension
    · rw [ite_eq_left h, e p.sides w h, Nat.one_pow, Nat.one_mul]
    · rw [ite_eq_right h, ite_eq_right fun e => h (by rw [← e]; rfl)]

end LayerAggregatesAsSums

/-! ## 5. All at once -/

section Views
variable {A : Type}

/-- **The two views hold the same pieces.** Step by step, a structure is what each step built, in the order it was built. All at
    once, it is the corners of a cube with one axis for each step (`CircleOp.groups`): every way to say yes or no to each
    step. With one more for "no to all", the lists are reorderings of each other. -/
theorem fullStructure_perm_groups : ∀ l : List A, ([] :: (fullStructure l).map Piece.sides).Perm (groups l)
  | [] => .refl _
  | a :: l => by
    have ih := fullStructure_perm_groups l
    have pairs := map_append_map_perm_pairs (fun x => x) (fun x : List A => a :: x) ([] :: (fullStructure l).map Piece.sides)
    rw [List.map_id'] at pairs
    have e : [] :: (fullStructure (a :: l)).map Piece.sides
        = (([] :: (fullStructure l).map Piece.sides).map fun x => [x, a :: x]).flatten := by
      rw [fullStructure_cons, List.map_cons, List.flatten_cons]
      show [] :: [a] :: _ = [] :: [a] :: _
      congr 2
      generalize fullStructure l = S
      show List.map _ (S.flatMap fun t => [t, (Piece.ofStep a).followedBy t]) = _
      rw [List.map_flatMap, List.map_map, List.flatMap_def]; rfl
    rw [e]
    exact pairs.symm.trans (ih.append (ih.map _))

/-- **Any earlier moment is the front of the finished structure**: the first 2^m − 1 pieces are what the first m steps built.
    That front is the *snapshot* after m entries of the log: the entire structure at one moment, given by a rule. -/
theorem fullStructure_take (l : List A) (m : Nat) (h : m ≤ l.length) : (fullStructure l).take (2 ^ m - 1) = fullStructure (l.take m) := by
  have c := length_fullStructure (l.take m)
  rw [List.length_take_of_le h] at c
  have e : fullStructure l = join (fullStructure (l.take m)) (fullStructure (l.drop m)) := by
    rw [← fullStructure_append, List.take_append_drop]
  rw [e, ← c, Nat.add_sub_cancel]; exact List.take_left

end Views

/-! ## 6. Taking a join apart -/

section Undo
variable {A : Type}

/-- The first entry of every block of m + 1. The number n only has to be at least how many blocks there are. -/
def everyBlockHead {B : Type} (m : Nat) : Nat → List B → List B
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: r => x :: everyBlockHead m n (r.drop m)

/-- **firstPart**: the first of two joined structures, when it had m pieces. -/
def firstPart (m : Nat) (S : List (Piece A)) : List (Piece A) := S.take m

/-- **secondPart**: the second of two joined structures, when the first had m pieces: skip those, then keep one piece in every
    m + 1. -/
def secondPart (m : Nat) (S : List (Piece A)) : List (Piece A) := everyBlockHead m S.length (S.drop m)

theorem firstPart_join (S T : List (Piece A)) : firstPart S.length (join S T) = S := List.take_left

/-- **A join can be undone, exactly.** One number says where: how many pieces came first. -/
theorem secondPart_join (S T : List (Piece A)) : secondPart S.length (join S T) = T := by
  have h : ∀ (T : List (Piece A)) (n : Nat), T.length ≤ n →
      everyBlockHead S.length n (T.flatMap fun t => t :: S.map (·.followedBy t)) = T := fun T => by
    induction T with
    | nil => intro n _; cases n <;> rfl
    | cons t T ih =>
      intro n hn
      match n, hn with
      | n + 1, hn =>
        rw [List.flatMap_cons]
        show t :: everyBlockHead S.length n ((S.map _ ++ _).drop S.length) = _
        have d : (S.map (·.followedBy t) ++ T.flatMap fun t => t :: S.map (·.followedBy t)).drop S.length = T.flatMap fun t => t :: S.map (·.followedBy t) := by
          have := List.drop_left (l₁ := S.map (·.followedBy t)) (l₂ := T.flatMap fun t => t :: S.map (·.followedBy t))
          rwa [List.length_map] at this
        rw [d, ih n (Nat.le_of_succ_le_succ hn)]
  have c : T.length ≤ (join S T).length := Nat.le_of_succ_le_succ (by
    show T.length + 1 ≤ (join S T).length + 1
    rw [length_join]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold secondPart
  rw [show (join S T).drop S.length = T.flatMap fun t => t :: S.map (·.followedBy t) from List.drop_left]
  exact h T _ c

/-- Two joins that agree, and whose first parts have as many pieces, have the same two parts. -/
theorem parts_eq_of_join_eq {S S' T T' : List (Piece A)} (h : join S T = join S' T') (c : S.length = S'.length) : S = S' ∧ T = T' :=
  ⟨by rw [← firstPart_join S T, h, c, firstPart_join], by rw [← secondPart_join S T, h, c, secondPart_join]⟩

/-- Know the whole and the second part, and the first is settled. (Know the first, and the second is: `secondPart_join`.) -/
theorem first_eq_of_join_eq {S S' T : List (Piece A)} (h : join S T = join S' T) : S = S' := by
  have e := length_join S T
  rw [h, length_join] at e
  exact (parts_eq_of_join_eq h (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) e)).symm).1

/-- **Any stretch of time, read off the finished structure.** For steps a, then b, then c: cut off what came after b, then
    take out what came before it, and what is left is what b builds alone. -/
theorem fullStructure_window (a b c : List A) :
    secondPart (2 ^ a.length - 1) ((fullStructure (a ++ b ++ c)).take (2 ^ (a ++ b).length - 1)) = fullStructure b := by
  have h := fullStructure_take (a ++ b ++ c) (a ++ b).length (by rw [List.length_append (as := a ++ b)]; exact Nat.le_add_right _ _)
  rw [h, List.take_left, fullStructure_append, ← length_fullStructure a, Nat.add_sub_cancel, secondPart_join]

/-- **links**: the pieces with one side, read as steps. -/
def links (S : List (Piece A)) : List A := S.filterMap fun p => match p.later with | [] => some p.first | _ :: _ => none

theorem links_join (S T : List (Piece A)) : links (join S T) = links S ++ links T := by
  have none (t : Piece A) (S : List (Piece A)) : links (S.map (·.followedBy t)) = [] := by
    induction S with
    | nil => rfl
    | cons s S ih =>
      rw [List.map_cons]; unfold links; rw [List.filterMap_cons_none]
      · exact ih
      · obtain ⟨a, l⟩ := s; cases l <;> rfl
  unfold join links
  rw [List.filterMap_append]
  congr 1
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih, ← List.singleton_append (x := t), List.filterMap_append, ← List.singleton_append (x := t) (l := T),
      List.filterMap_append]
    have := none t S; unfold links at this
    rw [this, List.append_nil]

/-- **Every step can be read back**, in order: the chain is the lengths of its structure. That includes a step of nothing, and
    two steps along one line. So the structure and the list of steps settle each other. -/
theorem links_fullStructure : ∀ l : List A, links (fullStructure l) = l
  | [] => rfl
  | a :: l => by rw [fullStructure_cons, links_join, links_fullStructure l]; rfl

theorem fullStructure_injective {l l' : List A} (h : fullStructure l = fullStructure l') : l = l' := by
  rw [← links_fullStructure l, h, links_fullStructure]

/-- Two whole numbers that multiply to a power of two are powers of two. -/
theorem factor_of_two_pow : ∀ (n a b : Nat), a * b = 2 ^ n → ∃ m, m ≤ n ∧ a = 2 ^ m
  | 0, _, _, h => ⟨0, Nat.le_refl _, Nat.eq_one_of_mul_eq_one_right h⟩
  | n + 1, a, b, h => by
    rw [Nat.pow_succ] at h
    rcases Nat.mod_two_eq_zero_or_one a with e | e
    · obtain ⟨c, rfl⟩ : ∃ c, a = c * 2 := ⟨a / 2, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero e)).symm⟩
      rw [Nat.mul_right_comm] at h
      obtain ⟨m, hm, e⟩ := factor_of_two_pow n c b (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos 1) h)
      exact ⟨m + 1, Nat.succ_le_succ hm, by rw [e, Nat.pow_succ]⟩
    · have hb : b % 2 = 0 := by
        have t := congrArg (· % 2) h
        simp only [Nat.mul_mod_left] at t
        rw [Nat.mul_mod, e, Nat.one_mul, Nat.mod_mod] at t; exact t
      obtain ⟨c, rfl⟩ : ∃ c, b = c * 2 := ⟨b / 2, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb)).symm⟩
      rw [← Nat.mul_assoc] at h
      obtain ⟨m, hm, e⟩ := factor_of_two_pow n a c (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos 1) h)
      exact ⟨m, Nat.le_succ_of_le hm, e⟩

/-- **A structure comes apart only at the cuts of its chain.** If any two structures join to what the steps l build, then l is
    cut in two somewhere and they are what the two halves build. So a chain of n steps has n + 1 ways apart and no others, and
    single steps are the parts that can't be split.
    Standard terms: unique factorization in the monoid of structures under `join`, which is therefore free on the steps. -/
theorem split_of_fullStructure {l : List A} {S T : List (Piece A)} (h : join S T = fullStructure l) :
    ∃ a b, l = a ++ b ∧ S = fullStructure a ∧ T = fullStructure b := by
  have c := length_join S T
  rw [h, length_fullStructure] at c
  obtain ⟨m, hm, e⟩ := factor_of_two_pow _ _ _ c.symm
  refine ⟨l.take m, l.drop m, (List.take_append_drop m l).symm, ?_⟩
  refine parts_eq_of_join_eq (h.trans ?_) ?_
  · rw [← fullStructure_append, List.take_append_drop]
  · refine Nat.succ.inj (e.trans ?_)
    have := length_fullStructure (l.take m)
    rw [List.length_take_of_le hm] at this; exact this.symm

/-- **Layer aggregates come apart every way at once**: whatever a and c are, some b composes with a to give c. So knowing only the
    total says nothing about where it was cut, which is what the pieces add. -/
theorem exists_compose_eq {R ι : Type} [CommRing R] (k : R) (a c : LayerAggregates R ι) : ∃ b, LayerAggregates.compose k a b = c :=
  ⟨LayerAggregates.compose k (a.undo k) c, by rw [← LayerAggregates.compose_assoc, compose_undo, LayerAggregates.rest_compose]⟩

end Undo

/-! ## 7. Cutting finer -/

section Finer
variable {A B : Type}

/-- **madeAcross**: the pieces that joining S and T makes, and neither had: every piece of S followed by every piece of T.
    Standard terms: a cross join (SQL). -/
def madeAcross (S T : List (Piece A)) : List (Piece A) := T.flatMap fun t => S.map (·.followedBy t)

/-- The pieces inside the piece with first side a and later sides l, when g says which pieces are inside each side. -/
def insideFrom (g : A → List (Piece B)) : A → List A → List (Piece B)
  | a, [] => g a
  | a, b :: l => madeAcross (g a) (insideFrom g b l)

/-- **inside**: what a piece is made of when each of its sides is cut into finer steps: one finer piece from each side, put
    together, in every way. -/
def inside (g : A → List (Piece B)) (p : Piece A) : List (Piece B) := insideFrom g p.first p.later

theorem madeAcross_assoc (S T U : List (Piece A)) : madeAcross (madeAcross S T) U = madeAcross S (madeAcross T U) := by
  unfold madeAcross
  rw [List.flatMap_assoc]
  refine congrArg (fun g => List.flatMap g U) (funext fun u => ?_)
  rw [List.map_flatMap, List.flatMap_map]
  refine congrArg (fun g => List.flatMap g T) (funext fun t => ?_)
  rw [List.map_map]
  exact List.map_congr_left fun s _ => Piece.followedBy_assoc s t u

theorem inside_followedBy (g : A → List (Piece B)) (s t : Piece A) : inside g (s.followedBy t) = madeAcross (inside g s) (inside g t) := by
  have h : ∀ (l : List A) (a : A), insideFrom g a (l ++ t.sides) = madeAcross (insideFrom g a l) (inside g t) := fun l => by
    induction l with
    | nil => intro a; rfl
    | cons b l ih => intro a; show madeAcross (g a) (insideFrom g b (l ++ t.sides)) = _; rw [ih b, ← madeAcross_assoc]; rfl
  exact h s.later s.first

theorem sumOfSizes_madeAcross [AddCommMonoid B] (X : CrossTerm B) (f : A → B) (S : List (Piece A)) : ∀ T : List (Piece A),
    X.sumOfSizes f (madeAcross S T) = X.cross (X.sumOfSizes f S) (X.sumOfSizes f T)
  | [] => (X.zero_right _).symm
  | t :: T => by
    show X.sumOfSizes f (S.map _ ++ madeAcross S T) = _
    rw [CrossTerm.sumOfSizes_append, sumOfSizes_madeAcross X f S T, CrossTerm.sumOfSizes_map_followedBy, ← X.add_right]; rfl

/-- **A piece is exactly the sum of the finer pieces inside it**, on every dial. Cut each side into finer steps, let the side
    stand for what those steps come to, and the piece's size is the sum of the sizes of the finer pieces inside it. -/
theorem size_eq_sum_inside {C : Type} [AddCommMonoid C] (X : CrossTerm C) (f : B → C) (g : A → List (Piece B)) (p : Piece A) :
    X.size (fun a => X.sumOfSizes f (g a)) p = X.sumOfSizes f (inside g p) := by
  obtain ⟨a, l⟩ := p
  show X.sizeFrom _ a l = X.sumOfSizes f (insideFrom g a l)
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => show X.cross _ (X.sizeFrom _ b l) = X.sumOfSizes f (madeAcross _ _); rw [ih b, sumOfSizes_madeAcross]

/-- Two runs through every point can be made one after the other, or side by side. -/
theorem flatMap_append_perm {α β : Type} (f g : α → List β) : ∀ xs : List α,
    (xs.flatMap fun x => f x ++ g x).Perm (xs.flatMap f ++ xs.flatMap g)
  | [] => .refl _
  | x :: xs => by
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc]
    refine List.Perm.append_left _ (((flatMap_append_perm f g xs).append_left (g x)).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- Rows first or columns first: the same entries. -/
theorem flatMap_comm_perm {α β γ : Type} (h : α → β → List γ) (ys : List β) : ∀ xs : List α,
    (xs.flatMap fun x => ys.flatMap (h x)).Perm (ys.flatMap fun y => xs.flatMap fun x => h x y)
  | [] => by
    rw [show (ys.flatMap fun y => ([] : List α).flatMap fun x => h x y) = [] by induction ys with | nil => rfl | cons y ys ih => exact ih]
    exact .refl _
  | x :: xs => by
    rw [List.flatMap_cons]
    refine ((flatMap_comm_perm h ys xs).append_left _).trans ?_
    exact (flatMap_append_perm (h x) (fun y => xs.flatMap fun x => h x y) ys).symm

/-- A join is its two parts and what is made across, in some order. -/
theorem join_perm (S T : List (Piece A)) : (join S T).Perm (S ++ (T ++ madeAcross S T)) := by
  refine List.Perm.append_left S ?_
  have h := flatMap_append_perm (fun t : Piece A => [t]) (fun t => S.map (·.followedBy t)) T
  rw [show (T.flatMap fun t => [t]) = T from nil_join T] at h
  exact h

/-- Joining, then cutting finer, gives the same pieces as cutting finer, then joining. -/
theorem inside_join_perm (g : A → List (Piece B)) (S T : List (Piece A)) :
    ((join S T).flatMap (inside g)).Perm (join (S.flatMap (inside g)) (T.flatMap (inside g))) := by
  refine ((join_perm S T).flatMap_right _).trans (.trans ?_ (join_perm _ _).symm)
  rw [List.flatMap_append, List.flatMap_append]
  refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
  unfold madeAcross
  rw [List.flatMap_assoc, List.flatMap_assoc]
  have h : ∀ T : List (Piece A), (T.flatMap fun t => (S.map (·.followedBy t)).flatMap (inside g)).Perm
      (T.flatMap fun t => (inside g t).flatMap fun t' => (S.flatMap (inside g)).map (·.followedBy t')) := fun T => by
    induction T with
    | nil => exact .refl _
    | cons t T ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      refine List.Perm.append ?_ ih
      rw [List.flatMap_map, show (fun s : Piece A => inside g (s.followedBy t))
        = fun s => (inside g t).flatMap fun t' => (inside g s).map (·.followedBy t') from funext fun s => inside_followedBy g s t]
      refine (flatMap_comm_perm _ _ _).trans ?_
      rw [show (fun t' : Piece B => (S.flatMap (inside g)).map (·.followedBy t'))
        = fun t' => S.flatMap fun s => (inside g s).map (·.followedBy t') from funext fun t' => List.map_flatMap ..]
  exact h T

/-- **Cutting finer splits every piece, and loses and invents none.** Take a chain of blocks. The pieces of the blocks, each
    opened up into the finer pieces inside it, are exactly the pieces of all the steps run together.
    So the structures at different cuts are one system: a coarse one is a finer one with its pieces gathered up. -/
theorem fullStructure_flatten_perm : ∀ blocks : List (List A),
    ((fullStructure blocks).flatMap (inside fullStructure)).Perm (fullStructure blocks.flatten)
  | [] => .refl _
  | b :: blocks => by
    rw [fullStructure_cons, List.flatten_cons, fullStructure_append]
    refine (inside_join_perm _ _ _).trans ?_
    rw [show [Piece.ofStep b].flatMap (inside fullStructure) = fullStructure b from List.append_nil _]
    refine (join_perm _ _).trans (.trans ?_ (join_perm _ _).symm)
    have ih := fullStructure_flatten_perm blocks
    exact List.Perm.append_left _ (ih.append (ih.flatMap_right _))

end Finer

/-! ## 8. A curve -/

section Curves
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **Every cut of a curve has a full structure, and it adds up to the curve's layer aggregates exactly**, however coarse the cut.
    Plain words: cut a stretch of a curve wherever you like, take the layer aggregates of each part as a step, and build every piece. The
    pieces add up to the layer aggregates of the whole stretch, with no error to bound. A curve has no smallest step, so it has no
    last piece; what it has is one structure for every cut, and `fullStructure_flatten_perm` says how each sits inside the finer ones.
    Formal: for times p 0 ≤ p 1 ≤ … ≤ p (m + 1) in [a, b] and L t the layer aggregates of C on [p t, p (t + 1)], the sum over the pieces
    of L 0, …, L m of their sizes on dial 1 is those of C on [p 0, p (m + 1)].
    Setting of `CrossTerm.yield_aggregate_equal_sum_of_sizes_of_pieces`, then of yield end equal start composed with aggregate of
    steps on layer aggregates, whose steps are the parts and whose places are the stretches from p 0, with
    `Curve.yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point`. -/
theorem Curve.sum_over_pieces_of_cut_eq_layerAggregates {a b : α} (C : Curve ι a b) (p : Nat → α) (inside : ∀ t, a ≤ p t ∧ p t ≤ b)
    (rises : ∀ t, p t ≤ p (t + 1)) (L : Nat → LayerAggregates (BracketConstructiveReal α) ι)
    (hL : ∀ t, L t = (C.part (inside t).1 (rises t) (inside (t + 1)).2).layerAggregates) : ∀ (m : Nat) (h : p 0 ≤ p (m + 1)),
    (CrossTerm.ofLayerAggregates 1).sumOfSizes (fun r => r) (fullStructure ((List.range (m + 1)).map L)) = (C.part (inside 0).1 h (inside (m + 1)).2).layerAggregates :=
  fun m h => by
  have up : ∀ m, p 0 ≤ p (m + 1) := fun m => by
    induction m with
    | zero => exact rises 0
    | succ m ih => exact OrderedFieldFacts.le_trans ih (rises (m + 1))
  rw [CrossTerm.yield_aggregate_equal_sum_of_sizes_of_pieces, List.map_id', List.range_succ_eq_map, List.map_cons, List.map_map]
  show LayerAggregates.compose 1 (L 0) (Chain.mk (LayerAggregates.compose 1) LayerAggregates.rest ((List.range m).map fun t => L (t + 1))).aggregate = _
  rw [hL 0]
  exact yield_end_equal_start_composed_with_aggregate_of_steps (fun t => L (t + 1))
    (fun t => (C.part (inside 0).1 (up t) (inside (t + 1)).2).layerAggregates) m fun t _ => by
      show LayerAggregates.compose 1 _ (L (t + 1)) = _
      rw [hL (t + 1)]
      exact ((C.part (inside 0).1 (up (t + 1)) (inside (t + 1 + 1)).2).yield_layer_aggregates_equal_composition_of_layer_aggregates_split_at_point
        (up t) (rises (t + 1))).symm

end Curves

/-! ## Examples -/

section Examples

-- Seven pieces from three steps, in the order they are built.
example : (fullStructure [2, 3, 5]).map Piece.sides = [[2], [3], [2, 3], [5], [2, 5], [3, 5], [2, 3, 5]] := by decide

-- On dial 1: lengths 10, rectangles 31, box 30, and 71 in all, which is what composing 2, 3 and 5 gives.
example : ([1, 2, 3].map fun d => (((fullStructure [2, 3, 5]).filter fun p => p.dimension == d).map fun p => prodL p.sides).sum) = [10, 31, 30]
    ∧ (chain (1 : Nat) [2, 3, 5]).aggregate = 71 := by decide

-- What each step added: 2, then 9, then 60.
example : ([([], 2), ([2], 3), ([2, 3], 5)].map fun s : List Nat × Nat => ((builtBy (fullStructure s.1) s.2).map fun p => prodL p.sides).sum) = [2, 9, 60] := by decide

-- The middle step alone, read off the finished structure.
example : secondPart 1 ((fullStructure [2, 3, 5]).take 3) = fullStructure [3] := fullStructure_window [2] [3] [5]

end Examples

end Moves.Layers
