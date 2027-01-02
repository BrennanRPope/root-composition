/-
  FusedAlgebra.Foundations.Lean_9_2_5_9_1__LayerAggregates: area and volume as layers of a composition (tree 9.2.5.9.1)
  ================================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/README.md. Core Lean 4 only (no mathlib,
  no `sorry`, no real numbers, no choice).

  **What is built.** A walk is a list of steps, each step so much of every direction. Its *layer aggregates* are the totals
  that come from running the operation
  a ∘ₖ b = a + b + k·a·b run along the walk, with a product that keeps directions apart: going right and then up is not
  going up and then right. There is one total for each word of directions:

    word      field     what it holds
    i         length    how far the walk goes in direction i
    i j       face      the rectangles "first some i, later some j": area
    h i j     box       the boxes "some h, later some i, later some j": volume
    any       entry     the layer of any number of directions

  **Three moves on it.**

    working name   move                                                             says
    grow           yield layer aggregate of steps equal dial power times iterated sum    a step has length and nothing else;
                                                                                    composing makes the higher layers
    fill           yield opposite faces and step corners equal product of lengths   the two regions either side of a walk
                                                                                    fill its rectangle
    turn           yield commutator of layer aggregates equal cross product of lengths       what order leaves behind is signed area

  Known mathematics: layer aggregates are iterated-sums signatures (the discrete form of a path signature), `fill` is
  the quasi-shuffle relation in degree two (summation by parts), `turn` is the Heisenberg commutator, and the closed walk
  is the shoelace formula. What is ours is reading them as one composition on any dial, next to the chain moves.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5_8__FormalPowerSeries
import FusedAlgebra.Topics.Lean_0_3_1__E

namespace Moves.Layers

open CircleOp CircleOp.E Lean.Grind SlopeIntercept Moves.Borrowed

set_option linter.unusedSectionVars false

/-! ## 1. The product that keeps directions apart -/

section LayerAggregatesOfAWalk
variable {R ι : Type} [CommSemiring R]

/-- The product of two readings of words: cut the word in two in every way, read the front by `a` and the back by `b`,
    and add up. Standard terms: concatenation (Cauchy) product of series in letters that don't commute. -/
def cutSum : (List ι → R) → (List ι → R) → List ι → R
  | a, b, [] => a [] * b []
  | a, b, i :: w => a [] * b (i :: w) + cutSum (fun u => a (i :: u)) b w

theorem cutSum_add_mul_left (c : R) (b : List ι → R) : ∀ (a a' : List ι → R) (w : List ι),
    cutSum (fun u => c * a u + a' u) b w = c * cutSum a b w + cutSum a' b w
  | a, a', [] => by simp only [cutSum]; constructive_ring
  | a, a', i :: w => by
    simp only [cutSum]; rw [cutSum_add_mul_left c b (fun u => a (i :: u)) (fun u => a' (i :: u)) w]; constructive_ring

theorem cutSum_add_mul_right (c : R) (b b' : List ι → R) : ∀ (a : List ι → R) (w : List ι),
    cutSum a (fun u => b u + c * b' u) w = cutSum a b w + c * cutSum a b' w
  | a, [] => by simp only [cutSum]; constructive_ring
  | a, i :: w => by
    simp only [cutSum]; rw [cutSum_add_mul_right c b b' (fun u => a (i :: u)) w]; constructive_ring

theorem cutSum_assoc (b c : List ι → R) : ∀ (a : List ι → R) (w : List ι),
    cutSum (cutSum a b) c w = cutSum a (cutSum b c) w
  | a, [] => by simp only [cutSum]; constructive_ring
  | a, i :: w => by
    have e := cutSum_add_mul_left (a []) c (fun u => b (i :: u)) (cutSum (fun u => a (i :: u)) b) w
    simp only [cutSum]; rw [e, cutSum_assoc b c (fun u => a (i :: u)) w]; constructive_ring

/-- Reading the front by something that is `c` at the empty word and 0 elsewhere only scales. -/
theorem cutSum_of_zero_after (b : List ι → R) : ∀ (a : List ι → R) (w : List ι), (∀ i u, a (i :: u) = 0) →
    cutSum a b w = a [] * b w
  | a, [], _ => rfl
  | a, i :: w, h => by
    simp only [cutSum]; rw [cutSum_of_zero_after b (fun u => a (i :: u)) w fun j u => h i (j :: u), h i []]
    constructive_ring

/-- Nothing composed at the back makes nothing. -/
theorem cutSum_zero_right : ∀ (a : List ι → R) (w : List ι), cutSum a (fun _ => 0) w = 0
  | a, [] => by simp only [cutSum]; constructive_ring
  | a, i :: w => by simp only [cutSum]; rw [cutSum_zero_right]; constructive_ring

/-! ## 2. The layer aggregates, their fields, and composing two of them -/

/-- **LayerAggregates**: the totals of what a walk has made, one for each order of directions.
    Plain words: how far the walk went in every direction, the rectangles it made from pairs of directions, the boxes it
    made from triples, and so on, added up within each order of directions and never across two. Order between directions
    counts: across then up is not up then across. The pieces themselves are the full structure (page 9.2.5.9.1.5).
    Formal: a function on words of directions that is 0 at the empty word.
    Standard terms: a (discrete) path signature, an iterated-sums signature without its leading 1 (analysis); a series in
    letters that don't commute (algebra); a truncated one is a point of a nilpotent group (geometry); a `GROUP BY` the order
    of directions, then `SUM` (SQL).
    Was: LayerRecord (renamed Dec 24, 2026: a record is written once and never changed, page 9.2.5.9.1.5; these are totals). -/
@[ext]
structure LayerAggregates (R ι : Type) [CommSemiring R] where
  /-- **entry**: what the layer aggregates hold for a word of directions.
      Plain words: one place per ordered choice of directions, holding what the walk made in that order.
      Formal: a function on words, List ι → R; `length`, `face` and `box` read it at one, two and three letters. -/
  entry : List ι → R
  /-- Nothing is held for the empty word. -/
  empty : entry [] = 0

namespace LayerAggregates

/-- **length**: how far the walk goes in direction i.
    Plain words: end less start, along i. Formal: the entry at the one-letter word i; it adds under composing.
    Standard terms: displacement; level one of the signature. -/
def length (a : LayerAggregates R ι) (i : ι) : R := a.entry [i]

/-- **face**: the area of the rectangles made by some of direction i and, later on, some of direction j.
    Plain words: going right and later up leaves the region above and left of the walk; going up and later right leaves
    the region under it.
    Formal: the entry at the two-letter word i j; composing adds k·(length i of the first)·(length j of the second).
    Standard terms: a double iterated sum; level two of the signature. -/
def face (a : LayerAggregates R ι) (i j : ι) : R := a.entry [i, j]

/-- **box**: the volume of the boxes made by some of h, later some of i, later some of j.
    Plain words: a face swept along a third direction.
    Formal: the entry at the three-letter word h i j; composing adds k·(a length by a face, and a face by a length).
    Standard terms: a triple iterated sum; level three of the signature. -/
def box (a : LayerAggregates R ι) (h i j : ι) : R := a.entry [h, i, j]

/-- The layer aggregates of not moving. -/
def rest : LayerAggregates R ι := ⟨fun _ => 0, rfl⟩

/-- **Layer aggregates add entry by entry.** -/
instance : Add (LayerAggregates R ι) := ⟨fun a b => ⟨fun w => a.entry w + b.entry w, by rw [a.empty, b.empty]; constructive_ring⟩⟩

/-- Not moving is their 0. -/
instance : Zero (LayerAggregates R ι) := ⟨rest⟩

/-- Their addition groups, and order doesn't matter to it. -/
instance : AddCommMonoid (LayerAggregates R ι) where
  add_zero a := LayerAggregates.ext (funext fun w => by show a.entry w + 0 = _; constructive_ring)
  add_comm a b := LayerAggregates.ext (funext fun w => by show a.entry w + b.entry w = b.entry w + a.entry w; constructive_ring)
  add_assoc a b c := LayerAggregates.ext (funext fun w => by
    show a.entry w + b.entry w + c.entry w = a.entry w + (b.entry w + c.entry w); constructive_ring)

/-- **crossTerm**: what two walks make together, k times the cut sum.
    Plain words: every length, area or volume with its earlier sides in the first walk and its later sides in the second.
    Formal: the entry at a word is k·Σ over its cuts into two of (a at the front part)·(b at the back part). -/
def crossTerm (k : R) (a b : LayerAggregates R ι) : LayerAggregates R ι where
  entry w := k * cutSum a.entry b.entry w
  empty := by simp only [cutSum]; rw [a.empty]; constructive_ring

/-- Crossing distributes over addition: cut either walk's aggregates into a sum and the crossings add. -/
theorem distributesOverAddition_crossTerm (k : R) : DistributesOverAddition (crossTerm (ι := ι) k) where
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

/-- Crossing three walks groups either way: a word is cut in three, and both sides count the same cuts. -/
theorem crossTerm_assoc (k : R) (a b c : LayerAggregates R ι) : crossTerm k (crossTerm k a b) c = crossTerm k a (crossTerm k b c) :=
  LayerAggregates.ext (funext fun w => by
    show k * cutSum (fun u => k * cutSum a.entry b.entry u) c.entry w = k * cutSum a.entry (fun u => k * cutSum b.entry c.entry u) w
    have h1 := cutSum_add_mul_left k c.entry (cutSum a.entry b.entry) (fun _ => 0) w
    have h2 := cutSum_add_mul_right k (fun _ => 0) (cutSum b.entry c.entry) a.entry w
    rw [cutSum_of_zero_after c.entry (fun _ => 0) w fun _ _ => rfl] at h1
    rw [cutSum_zero_right] at h2
    rw [show (fun u => k * cutSum a.entry b.entry u) = fun u => k * cutSum a.entry b.entry u + 0 from funext fun u => by constructive_ring, h1,
      show (fun u => k * cutSum b.entry c.entry u) = fun u => 0 + k * cutSum b.entry c.entry u from funext fun u => by constructive_ring, h2,
      cutSum_assoc]
    constructive_ring)

/-- Nothing is made by crossing with not moving. -/
theorem zero_crossTerm (k : R) (a : LayerAggregates R ι) : crossTerm k 0 a = 0 :=
  LayerAggregates.ext (funext fun w => by
    show k * cutSum (fun _ => 0) a.entry w = 0
    rw [cutSum_of_zero_after a.entry (fun _ => 0) w fun _ _ => rfl]; constructive_ring)

/-- Nor on the other side. -/
theorem crossTerm_zero (k : R) (a : LayerAggregates R ι) : crossTerm k a 0 = 0 :=
  LayerAggregates.ext (funext fun w => by
    show k * cutSum a.entry (fun _ => 0) w = 0; rw [cutSum_zero_right]; constructive_ring)

/-- **The operation on layer aggregates**: a ∘ₖ b = a + b + k·(a·b), with the product that keeps directions apart. It is the
    operation of page 0.1 with `crossTerm k` for its cross term. -/
def compose (k : R) : LayerAggregates R ι → LayerAggregates R ι → LayerAggregates R ι := composeWithCrossTerm (crossTerm k)

theorem compose_assoc (k : R) (a b c : LayerAggregates R ι) : compose k (compose k a b) c = compose k a (compose k b c) :=
  composeWithCrossTerm_assoc (distributesOverAddition_crossTerm k) (crossTerm_assoc k a b c)

theorem rest_compose (k : R) (a : LayerAggregates R ι) : compose k rest a = a := zero_composeWithCrossTerm (zero_crossTerm k a)

/-- Composing with nothing on the right changes nothing. -/
theorem compose_rest (k : R) (a : LayerAggregates R ι) : compose k a rest = a := composeWithCrossTerm_zero (crossTerm_zero k a)

/-- The operation on layer aggregates groups, in the form that the moves for any operation ask for. It sees order, so it has
    no instance for commuting. -/
instance instAssociativeLayerAggregates (k : R) : Std.Associative (compose (R := R) (ι := ι) k) := ⟨compose_assoc k⟩

/-- Not moving is the unit of the operation on layer aggregates, in the same form. -/
instance instIdentityLayerAggregates (k : R) : Std.LawfulIdentity (compose (R := R) (ι := ι) k) rest where
  left_id := rest_compose k
  right_id := compose_rest k

/-- Lengths add. -/
theorem length_compose (k : R) (a b : LayerAggregates R ι) (i : ι) :
    (compose k a b).length i = a.length i + b.length i := by
  show a.entry [i] + b.entry [i] + k * (a.entry [] * b.entry [i] + a.entry [i] * b.entry []) = _
  rw [a.empty, b.empty]; unfold length; constructive_ring

/-- **Faces add, and composing makes one new rectangle**: the first walk's length in i by the second's in j. -/
theorem face_compose (k : R) (a b : LayerAggregates R ι) (i j : ι) :
    (compose k a b).face i j = a.face i j + b.face i j + k * (a.length i * b.length j) := by
  show a.entry [i, j] + b.entry [i, j]
    + k * (a.entry [] * b.entry [i, j] + (a.entry [i] * b.entry [j] + a.entry [i, j] * b.entry [])) = _
  rw [a.empty, b.empty]; unfold length face; constructive_ring

/-- **Boxes add, and composing makes two new slabs**: a length by a face, and a face by a length. -/
theorem box_compose (k : R) (a b : LayerAggregates R ι) (h i j : ι) :
    (compose k a b).box h i j
      = a.box h i j + b.box h i j + k * (a.length h * b.face i j + a.face h i * b.length j) := by
  show a.entry [h, i, j] + b.entry [h, i, j] + k * (a.entry [] * b.entry [h, i, j]
    + (a.entry [h] * b.entry [i, j] + (a.entry [h, i] * b.entry [j] + a.entry [h, i, j] * b.entry []))) = _
  rw [a.empty, b.empty]; unfold length face box; constructive_ring

end LayerAggregates

open LayerAggregates

/-! ## 3. Steps and walks -/

/-- **step**: a straight step, `v i` of each direction i. It has length and nothing in any higher layer. -/
def step (v : ι → R) : LayerAggregates R ι where
  entry | [] => 0 | [i] => v i | _ :: _ :: _ => 0
  empty := rfl

/-- **layerAggregatesOfSteps**: the layer aggregates of a list of steps, composed in order: the aggregate of
    the chain whose links are the single steps' layer aggregates.
    Was: chainOfSteps (renamed Dec 24, 2026: a chain keeps its links, and this is an aggregate). -/
def layerAggregatesOfSteps (k : R) (l : List (ι → R)) : LayerAggregates R ι := (Chain.mk (compose k) rest (l.map step)).aggregate

theorem layerAggregatesOfSteps_cons (k : R) (v : ι → R) (l : List (ι → R)) : layerAggregatesOfSteps k (v :: l) = compose k (step v) (layerAggregatesOfSteps k l) := rfl

/-- Joining two walks composes their layer aggregates: cut a walk anywhere. -/
theorem layerAggregatesOfSteps_append (k : R) (l l' : List (ι → R)) : layerAggregatesOfSteps k (l ++ l') = compose k (layerAggregatesOfSteps k l) (layerAggregatesOfSteps k l') := by
  unfold layerAggregatesOfSteps; rw [List.map_append]
  exact foldr_append_of_assoc (compose k) rest (compose_assoc k) (rest_compose k) _ _

/-- The iterated sum of a list of steps at a word: choose one step for each letter, in order, multiply what they have of
    their letters, and add over all choices. Standard terms: iterated sum; with one direction, an elementary symmetric
    polynomial (`iteratedSum_one_direction`). -/
def iteratedSum : List (ι → R) → List ι → R
  | _, [] => 1
  | [], _ :: _ => 0
  | v :: l, i :: w => iteratedSum l (i :: w) + v i * iteratedSum l w

/-! ## 4. Grow: where area and volume come from -/

/-- **yield layer aggregate of steps equal dial power times iterated sum** (working name: grow; where area comes from).
    Plain words: a step has length and nothing else. Every rectangle and every box in the layer aggregates was made by composing:
    pick one step for each direction of the word, in order, multiply, and add over all the picks. Each time two pieces are
    composed the dial k comes in once, so the power of k counts how many times: 0 for lengths, 1 for areas, 2 for volumes.
    Formal: for steps v₁, …, vₙ, the entry of their layer aggregates at a word i₁…iₘ with m ≥ 1 is
    k^(m − 1) · Σ_{t₁ < … < tₘ} v_{t₁}(i₁) ⋯ v_{tₘ}(iₘ).
    Shape: for two directions, one rectangle for every pair of steps, the earlier step along i and the later along j.
    Settings: more directions than steps, nothing (`layer_zero_of_fewer_steps`); as many, the one box whose sides are the
    steps (`layer_equal_product_of_sides`, with `face_of_two_steps` and `box_of_three_steps`); one direction, the
    elementary symmetric polynomials (`iteratedSum_one_direction`); two directions through corners, a left sum
    (`face_layerAggregatesThroughCorners`).
    Standard terms: the iterated-sums signature (time series); the discrete form of Chen's iterated integrals (topology,
    rough paths); a `JOIN` of a table with itself on earlier < later, then `SUM` of the products (SQL).
    Mathlib: none found; with one direction, `Finset.prod_one_add`.
    Was: yield layer of chain of steps equal dial power times iterated sum (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the links). -/
theorem yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum (k : R) : ∀ (l : List (ι → R)) (i : ι) (w : List ι),
    (layerAggregatesOfSteps k l).entry (i :: w) = k ^ w.length * iteratedSum l (i :: w)
  | [], i, w => by show (0 : R) = _ * 0; constructive_ring
  | v :: l, i, w => by
    have c := cutSum_of_zero_after (layerAggregatesOfSteps k l).entry (fun u => (step v).entry (i :: u)) w fun _ _ => rfl
    show (step v).entry (i :: w) + (layerAggregatesOfSteps k l).entry (i :: w)
      + k * ((step v).entry [] * (layerAggregatesOfSteps k l).entry (i :: w) + cutSum (fun u => (step v).entry (i :: u)) (layerAggregatesOfSteps k l).entry w) = _
    rw [c, yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum k l i w]
    cases w with
    | nil =>
      rw [(layerAggregatesOfSteps k l).empty]
      show v i + _ + k * (0 * _ + v i * 0) = k ^ 0 * (iteratedSum l [i] + v i * iteratedSum l [])
      rw [show iteratedSum l [] = (1 : R) by cases l <;> rfl, List.length_nil, Semiring.pow_zero]
      constructive_ring
    | cons j w =>
      rw [yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum k l j w]
      show 0 + _ + k * (0 * _ + v i * _) = k ^ (w.length + 1) * (iteratedSum l (i :: j :: w) + v i * iteratedSum l (j :: w))
      show 0 + k ^ (w.length + 1) * _ + _ = _
      rw [Semiring.pow_succ]; constructive_ring

/-- Choosing more steps than there are is impossible. -/
theorem iteratedSum_of_lt : ∀ (l : List (ι → R)) (w : List ι), l.length < w.length → iteratedSum l w = 0
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | [], _ :: _, _ => rfl
  | v :: l, i :: w, h => by
    have h' : l.length < w.length := Nat.lt_of_succ_lt_succ h
    show iteratedSum l (i :: w) + v i * iteratedSum l w = 0
    rw [iteratedSum_of_lt l (i :: w) (Nat.lt_succ_of_lt h'), iteratedSum_of_lt l w h']; constructive_ring

/-- **No layer comes before its steps**: a walk of n steps holds nothing for more than n directions. One step has no
    area, two have no volume. -/
theorem layer_zero_of_fewer_steps (k : R) (l : List (ι → R)) (w : List ι) (h : l.length < w.length) :
    (layerAggregatesOfSteps k l).entry w = 0 := by
  cases w with
  | nil => exact (layerAggregatesOfSteps k l).empty
  | cons i w => rw [yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum, iteratedSum_of_lt l _ h]; constructive_ring

/-- The product of the sides: what step t has of letter t. -/
def productOfSides : List (ι → R) → List ι → R
  | v :: l, i :: w => v i * productOfSides l w
  | [], _ => 1
  | _ :: _, [] => 1

theorem iteratedSum_of_length_eq : ∀ (l : List (ι → R)) (w : List ι), l.length = w.length →
    iteratedSum l w = productOfSides l w
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | v :: l, i :: w, h => by
    have h' : l.length = w.length := Nat.succ.inj h
    show iteratedSum l (i :: w) + v i * iteratedSum l w = v i * productOfSides l w
    rw [iteratedSum_of_lt l (i :: w) (by rw [h']; exact Nat.lt_succ_self _), iteratedSum_of_length_eq l w h']
    constructive_ring

/-- **The n-th step completes the n-dimensional box**: a walk of n + 1 steps holds, for n + 1 directions, k^n times the
    product of its sides. Two steps make a rectangle, three a box, in every dimension at once. -/
theorem layer_equal_product_of_sides (k : R) (v : ι → R) (l : List (ι → R)) (i : ι) (w : List ι)
    (h : l.length = w.length) : (layerAggregatesOfSteps k (v :: l)).entry (i :: w) = k ^ w.length * (v i * productOfSides l w) := by
  rw [yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum, iteratedSum_of_length_eq _ _ (congrArg (· + 1) h)]; rfl

/-- One step has no area. -/
theorem face_step (v : ι → R) (i j : ι) : (step v).face i j = 0 := rfl

/-- Two steps make a rectangle. -/
theorem face_of_two_steps (k : R) (u v : ι → R) (i j : ι) : (layerAggregatesOfSteps k [u, v]).face i j = k * (u i * v j) := by
  have h := layer_equal_product_of_sides k u [v] i [j] rfl
  refine h.trans ?_
  show k ^ (0 + 1) * (u i * (v j * 1)) = _; rw [Semiring.pow_succ, Semiring.pow_zero]; constructive_ring

/-- Three steps make a box. -/
theorem box_of_three_steps (k : R) (u v x : ι → R) (h i j : ι) :
    (layerAggregatesOfSteps k [u, v, x]).box h i j = k * k * (u h * v i * x j) := by
  have e := layer_equal_product_of_sides k u [v, x] h [i, j] rfl
  refine e.trans ?_
  show k ^ (0 + 1 + 1) * (u h * (v i * (x j * 1))) = _
  rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero]; constructive_ring

/-! ## 5. Fill: the two regions either side of a walk -/

/-- "The two opposite faces, with the corner each step cuts, fill the rectangle": a relation that composing keeps. The
    left side is a walk's layer aggregates, the right side the running sum of the steps' own corners. -/
def fillsRectangle (k : R) (i j : ι) : CompositionCompatibleRelation (compose (ι := ι) k) rest (circK (0 : R)) 0 where
  rel a d := a.face i j + a.face j i + k * d = k * (a.length i * a.length j)
  identity := by show (0 : R) + 0 + k * 0 = k * (0 * 0); constructive_ring
  composition {a d a' d'} h h' := by
    rw [face_compose, face_compose, length_compose, length_compose, circK_weight_zero]
    calc _ = (a.face i j + a.face j i + k * d) + (a'.face i j + a'.face j i + k * d')
          + k * (a.length i * a'.length j + a.length j * a'.length i) := by constructive_ring
      _ = _ := by rw [h, h']; constructive_ring

/-- **yield opposite faces and step corners equal product of lengths** (working name: fill).
    Plain words: a walk across a rectangle splits it in two: the region under the walk and the region beside it. Together,
    with the small corner that each slanted step cuts, they fill the rectangle.
    Formal: for a chain of steps v₁, …, vₙ on dial k, face i j + face j i + k·Σ v_t(i)·v_t(j) = k·(length i)·(length j).
    A flow move: yield aggregate relation by stepwise relation, with the relation
    `fillsRectangle`.
    Settings: steps along one direction at a time, no corners; steps with as much of i as of j, two equal halves
    (`face_eq_of_equal_directions`); through corners, summation by parts
    (`areas_beside_layerAggregatesThroughCorners_fill_rectangle`).
    Standard terms: summation by parts (analysis); the quasi-shuffle relation in degree two (algebra); integration by parts
    in the limit. Mathlib: `Finset.sum_range_by_parts`. -/
theorem yield_opposite_faces_and_step_corners_equal_product_of_lengths (k : R) (l : List (ι → R)) (i j : ι) :
    (layerAggregatesOfSteps k l).face i j + (layerAggregatesOfSteps k l).face j i + k * (chain 0 (l.map fun v => v i * v j)).aggregate
      = k * ((layerAggregatesOfSteps k l).length i * (layerAggregatesOfSteps k l).length j) :=
  yield_aggregate_relation_by_stepwise_relation (fillsRectangle k i j) step (fun v => v i * v j) l fun v _ => by
    show (0 : R) + 0 + k * (v i * v j) = k * (v i * v j); constructive_ring

/-- When every step has as much of i as of j, trading the two directions changes nothing, so the two regions are the
    same size: the diagonal cuts the rectangle in half. -/
theorem face_eq_of_equal_directions (k : R) (l : List (ι → R)) (i j : ι) (h : ∀ v ∈ l, v i = v j) :
    (layerAggregatesOfSteps k l).face i j = (layerAggregatesOfSteps k l).face j i :=
  (yield_aggregate_relation_by_stepwise_relation
    (.ofProperty (op := compose (ι := ι) k) (e := rest)
      (fun a => a.length i = a.length j ∧ a.face i j = a.face j i) ⟨rfl, rfl⟩ fun a b ha hb =>
      ⟨by rw [length_compose, length_compose, ha.1, hb.1], by rw [face_compose, face_compose, ha.1, hb.1, ha.2, hb.2]⟩)
    step (fun _ => ()) l fun v hv => ⟨h v hv, rfl⟩).2

/-! ## 6. What layer aggregates forget -/

/-- Layer aggregates forget a step of nothing. -/
theorem layerAggregatesOfSteps_zero_step (k : R) (l : List (ι → R)) : layerAggregatesOfSteps k ((fun _ => 0) :: l) = layerAggregatesOfSteps k l := by
  rw [layerAggregatesOfSteps_cons, show step (fun _ : ι => (0 : R)) = rest from LayerAggregates.ext (funext fun w => by
    match w with | [] => rfl | [_] => rfl | _ :: _ :: _ => rfl), rest_compose]

/-- Layer aggregates forget the order of two steps along one line, next to each other, and keep every other order: two steps
    commute exactly when every rectangle they make is the same either way round. -/
theorem steps_commute_iff (k : R) (u v : ι → R) :
    compose k (step u) (step v) = compose k (step v) (step u) ↔ ∀ i j, k * (u i * v j) = k * (v i * u j) := by
  constructor
  · intro h i j
    have e := congrArg (fun a => a.face i j) h
    simp only [face_compose] at e
    calc k * (u i * v j) = 0 + 0 + k * (u i * v j) := by constructive_ring
      _ = 0 + 0 + k * (v i * u j) := e
      _ = _ := by constructive_ring
  · intro h
    apply LayerAggregates.ext; funext w
    match w with
    | [] => rfl
    | [i] =>
      show (compose k (step u) (step v)).length i = (compose k (step v) (step u)).length i
      rw [length_compose, length_compose]; constructive_ring
    | [i, j] =>
      show (compose k (step u) (step v)).face i j = (compose k (step v) (step u)).face i j
      rw [face_compose, face_compose]
      show 0 + 0 + k * (u i * v j) = 0 + 0 + k * (v i * u j)
      rw [h]
    | i :: j :: m :: w =>
      have z : ∀ a b : ι → R, (compose k (step a) (step b)).entry (i :: j :: m :: w) = 0 := fun a b => by
        have c := cutSum_of_zero_after (step b).entry (fun x => (step a).entry (i :: x)) (j :: m :: w) fun _ _ => rfl
        show 0 + 0 + k * (0 * 0 + cutSum (fun x => (step a).entry (i :: x)) (step b).entry (j :: m :: w)) = 0
        rw [c]; show 0 + 0 + k * (0 * 0 + a i * 0) = 0; constructive_ring
      rw [z, z]

/-- With one direction the iterated sums are the elementary symmetric polynomials: the numbers' own layers. -/
theorem iteratedSum_one_direction : ∀ (l : List R) (n : Nat),
    iteratedSum (l.map fun a (_ : Unit) => a) (List.replicate n ()) = esymm l n
  | l, 0 => by cases l <;> rfl
  | [], _ + 1 => rfl
  | a :: l, n + 1 => by
    have h1 := iteratedSum_one_direction l (n + 1)
    have h2 := iteratedSum_one_direction l n
    show iteratedSum (l.map fun a (_ : Unit) => a) (List.replicate (n + 1) ()) + a * iteratedSum _ (List.replicate n ()) = _
    rw [h1, h2]; rfl

end LayerAggregatesOfAWalk

open LayerAggregates

/-! ## 7. Leave the dial open, and what fixing it loses -/

section OpenDial
variable {R : Type} [CommRing R]

/-- **An open dial keeps the layers apart**: compose numbers with the dial left as a letter q, and the coefficient of qⁿ is
    layer n + 1: lengths, then faces, then volume. -/
theorem coeff_aggregate_open_dial_equal_esymm : ∀ (l : List R) (n : Nat),
    (chain FormalPowerSeries.indeterminate (l.map FormalPowerSeries.constant)).aggregate.coeff n = esymm l (n + 1)
  | [], n => FormalPowerSeries.coeff_zero_series n
  | a :: l, n => by
    have ih := coeff_aggregate_open_dial_equal_esymm l
    show (circK _ (FormalPowerSeries.constant a) (chain _ (l.map FormalPowerSeries.constant)).aggregate).coeff n
      = esymm l (n + 1) + a * esymm l n
    generalize (chain _ (l.map FormalPowerSeries.constant)).aggregate = c at ih ⊢
    rw [circK_eq_add_add_mul, FormalPowerSeries.coeff_add, FormalPowerSeries.coeff_add, FormalPowerSeries.mul_assoc, ih]
    cases n with
    | zero =>
      rw [FormalPowerSeries.coeff_indeterminate_mul_zero, FormalPowerSeries.coeff_constant_zero,
        show esymm l 0 = (1 : R) by cases l <;> rfl]; constructive_ring
    | succ n =>
      rw [FormalPowerSeries.coeff_indeterminate_mul_succ, FormalPowerSeries.coeff_constant_mul, ih,
        FormalPowerSeries.coeff_constant_succ]; constructive_ring

/-- The layers of a box don't see the order of its sides. -/
theorem esymm_perm {l l' : List R} (h : l.Perm l') (n : Nat) : esymm l (n + 1) = esymm l' (n + 1) := by
  rw [← coeff_aggregate_open_dial_equal_esymm, ← coeff_aggregate_open_dial_equal_esymm, LevelSets.aggregate_perm _ (h.map _)]

/-- **Fixing the dial merges the layers**, and all that is left is the product of the slopes 1 + k·a. -/
theorem aggregate_eq_iff_product_of_slopes_eq {k u : R} (hu : u * k = 1) (l l' : List R) :
    (chain k l).aggregate = (chain k l').aggregate ↔
      (l.map fun a => 1 + k * a).foldr (· * ·) 1 = (l'.map fun a => 1 + k * a).foldr (· * ·) 1 := by
  show _ ↔ (Chain.mk (· * ·) 1 _).aggregate = (Chain.mk (· * ·) 1 _).aggregate
  rw [aggregate_mul_eq_prodL, aggregate_mul_eq_prodL, ← slope_of_circK_aggregate_equal_product_of_slopes, ← slope_of_circK_aggregate_equal_product_of_slopes]
  constructor
  · intro h; rw [h]
  · intro h
    calc (chain k l).aggregate = u * k * (chain k l).aggregate := by rw [hu]; constructive_ring
      _ = u * (1 + k * (chain k l).aggregate) - u := by constructive_ring
      _ = u * (1 + k * (chain k l').aggregate) - u := by rw [h]
      _ = u * k * (chain k l').aggregate := by constructive_ring
      _ = _ := by rw [hu]; constructive_ring

end OpenDial

/-! ## 8. Turn: what order leaves behind -/

section Turn
variable {R ι : Type} [CommRing R]

/-- **twiceSignedArea**: one region less the other, counted with a sign.
    Formal: face i j − face j i.
    Plain words: on dial 1, twice the area between a walk and the straight line from its start to its end; for a closed walk, twice
    the area it goes round, positive when the turn from i to j comes first. On dial k, k times that.
    Standard terms: twice the Lévy area; the shoelace sum (geometry). -/
def LayerAggregates.twiceSignedArea (a : LayerAggregates R ι) (i j : ι) : R := a.face i j - a.face j i

/-- **yield commutator of layer aggregates equal cross product of lengths** (working name: turn).
    Plain words: do two walks in either order and you end at the same place, but the rectangles differ. What the order
    leaves behind is the signed area of the parallelogram the two displacements span.
    Formal: face i j of a ∘ₖ b less face i j of b ∘ₖ a is k·(aᵢ·bⱼ − bᵢ·aⱼ), with aᵢ, bᵢ the lengths.
    Settings: two steps, where it is the same number the commutator of affine maps leaves
    (`affine_commutator_eq_layerAggregates_commutator`); a closed chain, the sum of the corners' cross products
    (`twiceSignedArea_of_closed_chain_equal_successive_cross_products`).
    Standard terms: the commutator in the Heisenberg group (algebra, quantum mechanics); a determinant or wedge product
    (geometry); the Lévy area (probability). Mathlib: `commutatorElement`, `Matrix.det_fin_two`.
    Was: yield commutator of records equal cross product of lengths (renamed Dec 24, 2026, with LayerAggregates). -/
theorem yield_commutator_of_layer_aggregates_equal_cross_product_of_lengths (k : R) (a b : LayerAggregates R ι) (i j : ι) :
    (compose k a b).face i j - (compose k b a).face i j
      = k * cross (a.length i, a.length j) (b.length i, b.length j) := by
  rw [face_compose, face_compose]; unfold cross; constructive_ring

/-- The affine map of a step: slope 1 + k·x from one direction, intercept y from the other. On two such maps the commutator
    of affine maps and the commutator of layer aggregates leave the same number. -/
theorem affine_commutator_eq_layerAggregates_commutator (k : R) (u v : ι → R) (i j : ι) :
    cross (arrow ⟨1 + k * u i, u j⟩) (arrow ⟨1 + k * v i, v j⟩)
      = (compose k (step u) (step v)).face i j - (compose k (step v) (step u)).face i j := by
  rw [yield_commutator_of_layer_aggregates_equal_cross_product_of_lengths]
  show (1 + k * u i - 1) * v j - (1 + k * v i - 1) * u j = k * (u i * v j - v i * u j); constructive_ring

/-! ## 9. Walks through corners: area under a curve, and round a loop -/

/-- **layerAggregatesThroughCorners**: the layer aggregates of the walk through the corners P 0, P 1, …, P m.
    Was: chainThroughCorners (renamed Dec 24, 2026, with LayerAggregates). -/
def layerAggregatesThroughCorners (k : R) (P : Nat → ι → R) (m : Nat) : LayerAggregates R ι :=
  layerAggregatesOfSteps k ((List.range m).map fun t i => P (t + 1) i - P t i)

theorem layerAggregatesThroughCorners_succ (k : R) (P : Nat → ι → R) (m : Nat) :
    layerAggregatesThroughCorners k P (m + 1) = compose k (layerAggregatesThroughCorners k P m) (step fun i => P (m + 1) i - P m i) := by
  unfold layerAggregatesThroughCorners; rw [List.range_succ, List.map_append, layerAggregatesOfSteps_append]
  exact congrArg _ (compose_rest k _)

/-- **How far a walk goes is its last place less its first.** Carry takes the lengths of the steps to a plain sum, and collapse
    adds that sum up. -/
theorem length_layerAggregatesThroughCorners (k : R) (P : Nat → ι → R) (i : ι) (m : Nat) : (layerAggregatesThroughCorners k P m).length i = P m i - P 0 i := by
  have c := yield_aggregate_relation_by_stepwise_relation (.ofMap (fun a : LayerAggregates R ι => a.length i) (op := compose k) (e := rest) (op' := circK 0) (e' := 0) rfl
    fun a b => (length_compose k a b i).trans (circK_weight_zero _ _).symm) (fun t => step fun i => P (t + 1) i - P t i)
      (fun t => P (t + 1) i - P t i) (List.range m) fun _ _ => rfl
  rw [← rsum_telescope (fun t => P t i) m, ← aggregate_zero_range_eq_rsum]
  unfold layerAggregatesThroughCorners layerAggregatesOfSteps; rw [List.map_map]; exact c

/-- **A face of a walk is an area under a curve**: height so far times the next bit of width, added up. -/
theorem face_layerAggregatesThroughCorners (k : R) (P : Nat → ι → R) (i j : ι) : ∀ m,
    (layerAggregatesThroughCorners k P m).face i j = k * rsum (fun t => (P t i - P 0 i) * (P (t + 1) j - P t j)) m
  | 0 => by show (0 : R) = k * 0; constructive_ring
  | m + 1 => by
    rw [layerAggregatesThroughCorners_succ, face_compose, face_layerAggregatesThroughCorners k P i j m, length_layerAggregatesThroughCorners]
    show _ + 0 + k * ((P m i - P 0 i) * (P (m + 1) j - P m j))
      = k * (rsum (fun t => (P t i - P 0 i) * (P (t + 1) j - P t j)) m + (P m i - P 0 i) * (P (m + 1) j - P m j))
    constructive_ring

/-- **The two areas beside a walk fill its rectangle**, up to the corner each step cuts (summation by parts): fill, read
    on corners. -/
theorem areas_beside_layerAggregatesThroughCorners_fill_rectangle (P : Nat → ι → R) (i j : ι) (m : Nat) :
    rsum (fun t => (P t i - P 0 i) * (P (t + 1) j - P t j)) m + rsum (fun t => (P t j - P 0 j) * (P (t + 1) i - P t i)) m
      + rsum (fun t => (P (t + 1) i - P t i) * (P (t + 1) j - P t j)) m = (P m i - P 0 i) * (P m j - P 0 j) := by
  have f : (layerAggregatesThroughCorners 1 P m).face i j + (layerAggregatesThroughCorners 1 P m).face j i
      + 1 * rsum (fun t => (P (t + 1) i - P t i) * (P (t + 1) j - P t j)) m
      = 1 * ((layerAggregatesThroughCorners 1 P m).length i * (layerAggregatesThroughCorners 1 P m).length j) := by
    have f := yield_opposite_faces_and_step_corners_equal_product_of_lengths (1 : R)
      ((List.range m).map fun t i => P (t + 1) i - P t i) i j
    rw [← aggregate_zero_range_eq_rsum]; rw [List.map_map] at f; exact f
  rw [face_layerAggregatesThroughCorners, face_layerAggregatesThroughCorners, length_layerAggregatesThroughCorners, length_layerAggregatesThroughCorners] at f
  calc _ = _ := by constructive_ring
    _ = _ := f
    _ = _ := by constructive_ring

/-- **Round a closed walk, the signed area is the sum of the corners' cross products** (the shoelace formula), for any
    number of corners. The closed-loop reading of collapse removes the dependence on where the walk starts. -/
theorem twiceSignedArea_of_closed_chain_equal_successive_cross_products (k : R) (P : Nat → ι → R) (i j : ι) (m : Nat) (closed : P m = P 0) :
    (layerAggregatesThroughCorners k P m).twiceSignedArea i j = k * rsum (fun t => cross (P t i, P t j) (P (t + 1) i, P (t + 1) j)) m := by
  unfold twiceSignedArea
  rw [face_layerAggregatesThroughCorners, face_layerAggregatesThroughCorners,
    ← rsum_eq_of_closed_loop (fun t => cross (P t i, P t j) (P (t + 1) i, P (t + 1) j))
      (fun t => (P t i - P 0 i) * (P (t + 1) j - P t j) - (P t j - P 0 j) * (P (t + 1) i - P t i))
      (fun t => P 0 j * P t i - P 0 i * P t j) m (fun t _ => by unfold cross; constructive_ring) (by rw [closed]), rsum_sub]
  constructive_ring

end Turn

section Examples

-- One step has no area; two make a rectangle; three make a box (dial 1; directions 0, 1, 2; sides 2, 3, 5).
def side (d : Nat) (x : Int) : Nat → Int := fun i => if i = d then x else 0

example : (layerAggregatesOfSteps 1 [side 0 2]).face 0 1 = 0 := by decide
example : (layerAggregatesOfSteps 1 [side 0 2, side 1 3]).face 0 1 = 6 ∧ (layerAggregatesOfSteps 1 [side 0 2, side 1 3]).face 1 0 = 0 := by decide
example : (layerAggregatesOfSteps 1 [side 0 2, side 1 3, side 2 5]).box 0 1 2 = 30 := by decide

-- Fixing the dial merges the layers: on dial 1 a 1 by 1 square and a bare length 3 both total 3; their layers differ.
example : (chain (1 : Int) [1, 1]).aggregate = (chain 1 [3, 0]).aggregate ∧ esymm [(1 : Int), 1] 2 ≠ esymm [(3 : Int), 0] 2 := by decide

-- A miss that marks a bound: round a unit square the layer aggregates hold the area, 1 (twice it is 2), while the same four steps as
-- affine maps, slope 1 + x and intercept y, do not compose to a shift at all. Out by x and back by −x, the slopes multiply to
-- (1 + x)(1 − x) = 1 − x², which is 1 only for x = 0: here 0, and −3 for x = 2.
example : (layerAggregatesOfSteps 1 [side 0 1, side 1 1, side 0 (-1), side 1 (-1)]).twiceSignedArea 0 1 = 2 := by decide
example : (Aff.comp ⟨2, 0⟩ (Aff.comp ⟨1, 1⟩ (Aff.comp ⟨0, 0⟩ (⟨1, -1⟩ : Aff Int)))).slope = 0 := by decide
example : (Aff.comp ⟨3, 0⟩ (Aff.comp ⟨1, 2⟩ (Aff.comp ⟨-1, 0⟩ (⟨1, -2⟩ : Aff Int)))).slope = -3 := by decide

end Examples

end Moves.Layers
