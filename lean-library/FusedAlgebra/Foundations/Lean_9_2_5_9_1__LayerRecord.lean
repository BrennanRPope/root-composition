/-
  FusedAlgebra.Foundations.Lean_9_2_5_9_1__LayerRecord: area and volume as layers of a composition (tree 9.2.5.9.1)
  ================================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/README.md. Core Lean 4 only (no mathlib,
  no `sorry`, no real numbers, no choice).

  **What is built.** A walk is a list of steps, each step so much of every direction. Its *record* is the operation
  a ∘ₖ b = a + b + k·a·b run along the walk, with a product that keeps directions apart: going right and then up is not
  going up and then right. A record is read in layers, by words of directions:

    word      field     what it holds
    i         length    how far the walk goes in direction i
    i j       face      the rectangles "first some i, later some j": area
    h i j     box       the boxes "some h, later some i, later some j": volume
    any       entry     the layer of any number of directions

  **Three moves on it.**

    working name   move                                                             says
    grow           yield layer of chain of steps equal dial power times iterated sum    a step has length and nothing else;
                                                                                    composing makes the higher layers
    fill           yield opposite faces and step corners equal product of lengths   the two regions either side of a walk
                                                                                    fill its rectangle
    turn           yield commutator of records equal cross product of lengths       what order leaves behind is signed area

  Known mathematics: records of this kind are iterated-sums signatures (the discrete form of a path signature), `fill` is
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

section Record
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

/-! ## 2. The record, its fields, and composing two of them -/

/-- **LayerRecord**: everything a walk has made, layer by layer.
    Plain words: how far the walk went in every direction, the rectangles it made from pairs of directions, the boxes it
    made from triples, and so on, each kept in its own place and none merged into another.
    Formal: a function on words of directions that is 0 at the empty word.
    Standard terms: a (discrete) path signature, an iterated-sums signature without its leading 1 (analysis); a series in
    letters that don't commute (algebra); a truncated one is a point of a nilpotent group (geometry). -/
@[ext]
structure LayerRecord (R ι : Type) [CommSemiring R] where
  /-- **entry**: what the record holds for a word of directions.
      Plain words: one place per ordered choice of directions, holding what the walk made in that order.
      Formal: a function on words, List ι → R; `length`, `face` and `box` read it at one, two and three letters. -/
  entry : List ι → R
  /-- Nothing is held for the empty word. -/
  empty : entry [] = 0

namespace LayerRecord

/-- **length**: how far the walk goes in direction i.
    Plain words: end less start, along i. Formal: the entry at the one-letter word i; it adds under composing.
    Standard terms: displacement; level one of the signature. -/
def length (a : LayerRecord R ι) (i : ι) : R := a.entry [i]

/-- **face**: the area of the rectangles made by some of direction i and, later on, some of direction j.
    Plain words: going right and later up leaves the region above and left of the walk; going up and later right leaves
    the region under it.
    Formal: the entry at the two-letter word i j; composing adds k·(length i of the first)·(length j of the second).
    Standard terms: a double iterated sum; level two of the signature. -/
def face (a : LayerRecord R ι) (i j : ι) : R := a.entry [i, j]

/-- **box**: the volume of the boxes made by some of h, later some of i, later some of j.
    Plain words: a face swept along a third direction.
    Formal: the entry at the three-letter word h i j; composing adds k·(a length by a face, and a face by a length).
    Standard terms: a triple iterated sum; level three of the signature. -/
def box (a : LayerRecord R ι) (h i j : ι) : R := a.entry [h, i, j]

/-- The record of not moving. -/
def rest : LayerRecord R ι := ⟨fun _ => 0, rfl⟩

/-- **The operation on records**: a ∘ₖ b = a + b + k·(a·b), with the product that keeps directions apart. -/
def compose (k : R) (a b : LayerRecord R ι) : LayerRecord R ι where
  entry w := a.entry w + b.entry w + k * cutSum a.entry b.entry w
  empty := by simp only [cutSum]; rw [a.empty, b.empty]; constructive_ring

theorem compose_assoc (k : R) (a b c : LayerRecord R ι) : compose k (compose k a b) c = compose k a (compose k b c) := by
  apply LayerRecord.ext; funext w
  show (a.entry w + b.entry w + k * cutSum a.entry b.entry w) + c.entry w
      + k * cutSum (fun u => a.entry u + b.entry u + k * cutSum a.entry b.entry u) c.entry w
    = a.entry w + (b.entry w + c.entry w + k * cutSum b.entry c.entry w)
      + k * cutSum a.entry (fun u => b.entry u + c.entry u + k * cutSum b.entry c.entry u) w
  have l1 := cutSum_add_mul_left k c.entry (cutSum a.entry b.entry) (fun u => a.entry u + b.entry u) w
  have l2 := cutSum_add_mul_left 1 c.entry a.entry b.entry w
  have r1 := cutSum_add_mul_right k (fun u => b.entry u + c.entry u) (cutSum b.entry c.entry) a.entry w
  have r2 := cutSum_add_mul_right 1 b.entry c.entry a.entry w
  rw [show (fun u => a.entry u + b.entry u + k * cutSum a.entry b.entry u)
      = fun u => k * cutSum a.entry b.entry u + (a.entry u + b.entry u) from funext fun u => by constructive_ring, l1, r1,
    show (fun u => a.entry u + b.entry u) = fun u => 1 * a.entry u + b.entry u from funext fun u => by constructive_ring, l2,
    show (fun u => b.entry u + c.entry u) = fun u => b.entry u + 1 * c.entry u from funext fun u => by constructive_ring, r2,
    cutSum_assoc]
  constructive_ring

theorem rest_compose (k : R) (a : LayerRecord R ι) : compose k rest a = a := by
  apply LayerRecord.ext; funext w
  show 0 + a.entry w + k * cutSum (fun _ => 0) a.entry w = a.entry w
  rw [cutSum_of_zero_after a.entry (fun _ => 0) w fun _ _ => rfl]; constructive_ring

/-- Lengths add. -/
theorem length_compose (k : R) (a b : LayerRecord R ι) (i : ι) :
    (compose k a b).length i = a.length i + b.length i := by
  show a.entry [i] + b.entry [i] + k * (a.entry [] * b.entry [i] + a.entry [i] * b.entry []) = _
  rw [a.empty, b.empty]; unfold length; constructive_ring

/-- **Faces add, and composing makes one new rectangle**: the first walk's length in i by the second's in j. -/
theorem face_compose (k : R) (a b : LayerRecord R ι) (i j : ι) :
    (compose k a b).face i j = a.face i j + b.face i j + k * (a.length i * b.length j) := by
  show a.entry [i, j] + b.entry [i, j]
    + k * (a.entry [] * b.entry [i, j] + (a.entry [i] * b.entry [j] + a.entry [i, j] * b.entry [])) = _
  rw [a.empty, b.empty]; unfold length face; constructive_ring

/-- **Boxes add, and composing makes two new slabs**: a length by a face, and a face by a length. -/
theorem box_compose (k : R) (a b : LayerRecord R ι) (h i j : ι) :
    (compose k a b).box h i j
      = a.box h i j + b.box h i j + k * (a.length h * b.face i j + a.face h i * b.length j) := by
  show a.entry [h, i, j] + b.entry [h, i, j] + k * (a.entry [] * b.entry [h, i, j]
    + (a.entry [h] * b.entry [i, j] + (a.entry [h, i] * b.entry [j] + a.entry [h, i, j] * b.entry []))) = _
  rw [a.empty, b.empty]; unfold length face box; constructive_ring

end LayerRecord

open LayerRecord

/-! ## 3. Steps and walks -/

/-- **step**: a straight step, `v i` of each direction i. It has length and nothing in any higher layer. -/
def step (v : ι → R) : LayerRecord R ι where
  entry | [] => 0 | [i] => v i | _ :: _ :: _ => 0
  empty := rfl

/-- **chainOfSteps**: the record of a list of steps, composed in order: the aggregate of the chain of their records. -/
def chainOfSteps (k : R) (l : List (ι → R)) : LayerRecord R ι := (Chain.mk (compose k) rest (l.map step)).aggregate

theorem chainOfSteps_cons (k : R) (v : ι → R) (l : List (ι → R)) : chainOfSteps k (v :: l) = compose k (step v) (chainOfSteps k l) := rfl

/-- Joining two walks composes their records: cut a walk anywhere. -/
theorem chainOfSteps_append (k : R) (l l' : List (ι → R)) : chainOfSteps k (l ++ l') = compose k (chainOfSteps k l) (chainOfSteps k l') := by
  unfold chainOfSteps; rw [List.map_append]
  exact foldr_append_of_assoc (compose k) rest (compose_assoc k) (rest_compose k) _ _

/-- The iterated sum of a list of steps at a word: choose one step for each letter, in order, multiply what they have of
    their letters, and add over all choices. Standard terms: iterated sum; with one direction, an elementary symmetric
    polynomial (`iteratedSum_one_direction`). -/
def iteratedSum : List (ι → R) → List ι → R
  | _, [] => 1
  | [], _ :: _ => 0
  | v :: l, i :: w => iteratedSum l (i :: w) + v i * iteratedSum l w

/-! ## 4. Grow: where area and volume come from -/

/-- **yield layer of chain of steps equal dial power times iterated sum** (working name: grow; where area comes from).
    Plain words: a step has length and nothing else. Every rectangle and every box in the record was made by composing:
    pick one step for each direction of the word, in order, multiply, and add over all the picks. Each time two pieces are
    composed the dial k comes in once, so the power of k counts how many times: 0 for lengths, 1 for areas, 2 for volumes.
    Formal: for steps v₁, …, vₙ, the entry of their composed record at a word i₁…iₘ with m ≥ 1 is
    k^(m − 1) · Σ_{t₁ < … < tₘ} v_{t₁}(i₁) ⋯ v_{tₘ}(iₘ).
    Shape: for two directions, one rectangle for every pair of steps, the earlier step along i and the later along j.
    Settings: more directions than steps, nothing (`layer_zero_of_fewer_steps`); as many, the one box whose sides are the
    steps (`layer_equal_product_of_sides`, with `face_of_two_steps` and `box_of_three_steps`); one direction, the
    elementary symmetric polynomials (`iteratedSum_one_direction`); two directions through corners, a left sum
    (`face_chainThroughCorners`).
    Standard terms: the iterated-sums signature (time series); the discrete form of Chen's iterated integrals (topology,
    rough paths); a `JOIN` of a table with itself on earlier < later, then `SUM` of the products (SQL).
    Mathlib: none found; with one direction, `Finset.prod_one_add`. -/
theorem yield_layer_of_chain_of_steps_equal_dial_power_times_iterated_sum (k : R) : ∀ (l : List (ι → R)) (i : ι) (w : List ι),
    (chainOfSteps k l).entry (i :: w) = k ^ w.length * iteratedSum l (i :: w)
  | [], i, w => by show (0 : R) = _ * 0; constructive_ring
  | v :: l, i, w => by
    have c := cutSum_of_zero_after (chainOfSteps k l).entry (fun u => (step v).entry (i :: u)) w fun _ _ => rfl
    show (step v).entry (i :: w) + (chainOfSteps k l).entry (i :: w)
      + k * ((step v).entry [] * (chainOfSteps k l).entry (i :: w) + cutSum (fun u => (step v).entry (i :: u)) (chainOfSteps k l).entry w) = _
    rw [c, yield_layer_of_chain_of_steps_equal_dial_power_times_iterated_sum k l i w]
    cases w with
    | nil =>
      rw [(chainOfSteps k l).empty]
      show v i + _ + k * (0 * _ + v i * 0) = k ^ 0 * (iteratedSum l [i] + v i * iteratedSum l [])
      rw [show iteratedSum l [] = (1 : R) by cases l <;> rfl, List.length_nil, Semiring.pow_zero]
      constructive_ring
    | cons j w =>
      rw [yield_layer_of_chain_of_steps_equal_dial_power_times_iterated_sum k l j w]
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
    (chainOfSteps k l).entry w = 0 := by
  cases w with
  | nil => exact (chainOfSteps k l).empty
  | cons i w => rw [yield_layer_of_chain_of_steps_equal_dial_power_times_iterated_sum, iteratedSum_of_lt l _ h]; constructive_ring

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
    (h : l.length = w.length) : (chainOfSteps k (v :: l)).entry (i :: w) = k ^ w.length * (v i * productOfSides l w) := by
  rw [yield_layer_of_chain_of_steps_equal_dial_power_times_iterated_sum, iteratedSum_of_length_eq _ _ (congrArg (· + 1) h)]; rfl

/-- One step has no area. -/
theorem face_step (v : ι → R) (i j : ι) : (step v).face i j = 0 := rfl

/-- Two steps make a rectangle. -/
theorem face_of_two_steps (k : R) (u v : ι → R) (i j : ι) : (chainOfSteps k [u, v]).face i j = k * (u i * v j) := by
  have h := layer_equal_product_of_sides k u [v] i [j] rfl
  refine h.trans ?_
  show k ^ (0 + 1) * (u i * (v j * 1)) = _; rw [Semiring.pow_succ, Semiring.pow_zero]; constructive_ring

/-- Three steps make a box. -/
theorem box_of_three_steps (k : R) (u v x : ι → R) (h i j : ι) :
    (chainOfSteps k [u, v, x]).box h i j = k * k * (u h * v i * x j) := by
  have e := layer_equal_product_of_sides k u [v, x] h [i, j] rfl
  refine e.trans ?_
  show k ^ (0 + 1 + 1) * (u h * (v i * (x j * 1))) = _
  rw [Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero]; constructive_ring

/-! ## 5. Fill: the two regions either side of a walk -/

/-- "The two opposite faces, with the corner each step cuts, fill the rectangle": a relation that composing keeps. The
    left side is a record, the right side the running sum of the steps' own corners. -/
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
    A flow move: yield chain relation by stepwise relation, for any two operations (`CompositionCompatibleRelation.fold`), with the relation
    `fillsRectangle`.
    Settings: steps along one direction at a time, no corners; steps with as much of i as of j, two equal halves
    (`face_eq_of_equal_directions`); through corners, summation by parts
    (`areas_beside_chainThroughCorners_fill_rectangle`).
    Standard terms: summation by parts (analysis); the quasi-shuffle relation in degree two (algebra); integration by parts
    in the limit. Mathlib: `Finset.sum_range_by_parts`. -/
theorem yield_opposite_faces_and_step_corners_equal_product_of_lengths (k : R) (l : List (ι → R)) (i j : ι) :
    (chainOfSteps k l).face i j + (chainOfSteps k l).face j i + k * (chain 0 (l.map fun v => v i * v j)).aggregate
      = k * ((chainOfSteps k l).length i * (chainOfSteps k l).length j) :=
  (fillsRectangle k i j).fold step (fun v => v i * v j) l fun v _ => by
    show (0 : R) + 0 + k * (v i * v j) = k * (v i * v j); constructive_ring

/-- When every step has as much of i as of j, trading the two directions changes nothing, so the two regions are the
    same size: the diagonal cuts the rectangle in half. -/
theorem face_eq_of_equal_directions (k : R) (l : List (ι → R)) (i j : ι) (h : ∀ v ∈ l, v i = v j) :
    (chainOfSteps k l).face i j = (chainOfSteps k l).face j i :=
  ((CompositionCompatibleRelation.ofProperty (op := compose (ι := ι) k) (e := rest)
      (fun a => a.length i = a.length j ∧ a.face i j = a.face j i) ⟨rfl, rfl⟩ fun a b ha hb =>
      ⟨by rw [length_compose, length_compose, ha.1, hb.1], by rw [face_compose, face_compose, ha.1, hb.1, ha.2, hb.2]⟩).fold
    step (fun _ => ()) l fun v hv => ⟨h v hv, rfl⟩).2

/-! ## 6. What a record forgets -/

/-- A record forgets a step of nothing. -/
theorem chainOfSteps_zero_step (k : R) (l : List (ι → R)) : chainOfSteps k ((fun _ => 0) :: l) = chainOfSteps k l := by
  rw [chainOfSteps_cons, show step (fun _ : ι => (0 : R)) = rest from LayerRecord.ext (funext fun w => by
    match w with | [] => rfl | [_] => rfl | _ :: _ :: _ => rfl), rest_compose]

/-- A record forgets the order of two steps along one line, next to each other, and keeps every other order: two steps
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
    apply LayerRecord.ext; funext w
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

end Record

open LayerRecord

/-! ## 7. Leave the dial open, and what fixing it loses -/

section OpenDial
variable {R : Type} [CommRing R]

/-- **An open dial keeps the layers apart**: compose numbers with the dial left as a letter q, and the coefficient of qⁿ is
    layer n + 1: lengths, then faces, then volume. -/
theorem coeff_chain_open_dial_equal_esymm : ∀ (l : List R) (n : Nat),
    (chain FormalPowerSeries.indeterminate (l.map FormalPowerSeries.constant)).aggregate.coeff n = esymm l (n + 1)
  | [], n => FormalPowerSeries.coeff_zero_series n
  | a :: l, n => by
    have ih := coeff_chain_open_dial_equal_esymm l
    show (circK _ (FormalPowerSeries.constant a) (chain _ (l.map FormalPowerSeries.constant)).aggregate).coeff n
      = esymm l (n + 1) + a * esymm l n
    generalize (chain _ (l.map FormalPowerSeries.constant)).aggregate = c at ih ⊢
    unfold circK
    rw [FormalPowerSeries.coeff_add, FormalPowerSeries.coeff_add, FormalPowerSeries.mul_assoc, ih]
    cases n with
    | zero =>
      rw [FormalPowerSeries.coeff_indeterminate_mul_zero, FormalPowerSeries.coeff_constant_zero,
        show esymm l 0 = (1 : R) by cases l <;> rfl]; constructive_ring
    | succ n =>
      rw [FormalPowerSeries.coeff_indeterminate_mul_succ, FormalPowerSeries.coeff_constant_mul, ih,
        FormalPowerSeries.coeff_constant_succ]; constructive_ring

/-- The layers of a box don't see the order of its sides. -/
theorem esymm_perm {l l' : List R} (h : l.Perm l') (n : Nat) : esymm l (n + 1) = esymm l' (n + 1) := by
  rw [← coeff_chain_open_dial_equal_esymm, ← coeff_chain_open_dial_equal_esymm, LevelSets.chain_perm _ (h.map _)]

/-- **Fixing the dial merges the layers**, and all that is left is the product of the slopes 1 + k·a. -/
theorem chain_eq_iff_product_of_slopes_eq {k u : R} (hu : u * k = 1) (l l' : List R) :
    (chain k l).aggregate = (chain k l').aggregate ↔
      (l.map fun a => 1 + k * a).foldr (· * ·) 1 = (l'.map fun a => 1 + k * a).foldr (· * ·) 1 := by
  rw [← stretch_chain, ← stretch_chain]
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
def LayerRecord.twiceSignedArea (a : LayerRecord R ι) (i j : ι) : R := a.face i j - a.face j i

/-- **yield commutator of records equal cross product of lengths** (working name: turn).
    Plain words: do two walks in either order and you end at the same place, but the rectangles differ. What the order
    leaves behind is the signed area of the parallelogram the two displacements span.
    Formal: face i j of a ∘ₖ b less face i j of b ∘ₖ a is k·(aᵢ·bⱼ − bᵢ·aⱼ), with aᵢ, bᵢ the lengths.
    Settings: two steps, where it is the same number the commutator of affine maps leaves
    (`affine_commutator_eq_record_commutator`); a closed chain, the sum of the corners' cross products
    (`twiceSignedArea_of_closed_chain_equal_successive_cross_products`).
    Standard terms: the commutator in the Heisenberg group (algebra, quantum mechanics); a determinant or wedge product
    (geometry); the Lévy area (probability). Mathlib: `commutatorElement`, `Matrix.det_fin_two`. -/
theorem yield_commutator_of_records_equal_cross_product_of_lengths (k : R) (a b : LayerRecord R ι) (i j : ι) :
    (compose k a b).face i j - (compose k b a).face i j
      = k * cross (a.length i, a.length j) (b.length i, b.length j) := by
  rw [face_compose, face_compose]; unfold cross; constructive_ring

/-- The affine map of a step: slope 1 + k·x from one direction, intercept y from the other. On two such maps the commutator
    of affine maps and the commutator of records leave the same number. -/
theorem affine_commutator_eq_record_commutator (k : R) (u v : ι → R) (i j : ι) :
    cross (arrow ⟨1 + k * u i, u j⟩) (arrow ⟨1 + k * v i, v j⟩)
      = (compose k (step u) (step v)).face i j - (compose k (step v) (step u)).face i j := by
  rw [yield_commutator_of_records_equal_cross_product_of_lengths]
  show (1 + k * u i - 1) * v j - (1 + k * v i - 1) * u j = k * (u i * v j - v i * u j); constructive_ring

/-! ## 9. Walks through corners: area under a curve, and round a loop -/

/-- The walk through the corners P 0, P 1, …, P m. -/
def chainThroughCorners (k : R) (P : Nat → ι → R) (m : Nat) : LayerRecord R ι :=
  chainOfSteps k ((List.range m).map fun t i => P (t + 1) i - P t i)

theorem chainThroughCorners_succ (k : R) (P : Nat → ι → R) (m : Nat) :
    chainThroughCorners k P (m + 1) = compose k (chainThroughCorners k P m) (step fun i => P (m + 1) i - P m i) := by
  unfold chainThroughCorners; rw [List.range_succ, List.map_append, chainOfSteps_append]
  congr 1
  apply LayerRecord.ext; funext w
  show (step _).entry w + 0 + k * cutSum _ (fun _ => 0) w = _
  rw [cutSum_zero_right]; constructive_ring

/-- **How far a walk goes is its last place less its first.** Carry takes the lengths of the steps to a plain sum, and collapse
    adds that sum up. -/
theorem length_chainThroughCorners (k : R) (P : Nat → ι → R) (i : ι) (m : Nat) : (chainThroughCorners k P m).length i = P m i - P 0 i := by
  have c := (CompositionCompatibleRelation.ofMap (fun a : LayerRecord R ι => a.length i) (op := compose k) (e := rest) (op' := circK 0) (e' := 0) rfl
    fun a b => (length_compose k a b i).trans (circK_weight_zero _ _).symm).fold (fun t => step fun i => P (t + 1) i - P t i)
      (fun t => P (t + 1) i - P t i) (List.range m) fun _ _ => rfl
  rw [← rsum_telescope (fun t => P t i) m, ← chain_zero_range_eq_rsum]
  unfold chainThroughCorners chainOfSteps; rw [List.map_map]; exact c

/-- **A face of a walk is an area under a curve**: height so far times the next bit of width, added up. -/
theorem face_chainThroughCorners (k : R) (P : Nat → ι → R) (i j : ι) : ∀ m,
    (chainThroughCorners k P m).face i j = k * rsum (fun t => (P t i - P 0 i) * (P (t + 1) j - P t j)) m
  | 0 => by show (0 : R) = k * 0; constructive_ring
  | m + 1 => by
    rw [chainThroughCorners_succ, face_compose, face_chainThroughCorners k P i j m, length_chainThroughCorners]
    show _ + 0 + k * ((P m i - P 0 i) * (P (m + 1) j - P m j))
      = k * (rsum (fun t => (P t i - P 0 i) * (P (t + 1) j - P t j)) m + (P m i - P 0 i) * (P (m + 1) j - P m j))
    constructive_ring

/-- **The two areas beside a walk fill its rectangle**, up to the corner each step cuts (summation by parts): fill, read
    on corners. -/
theorem areas_beside_chainThroughCorners_fill_rectangle (P : Nat → ι → R) (i j : ι) (m : Nat) :
    rsum (fun t => (P t i - P 0 i) * (P (t + 1) j - P t j)) m + rsum (fun t => (P t j - P 0 j) * (P (t + 1) i - P t i)) m
      + rsum (fun t => (P (t + 1) i - P t i) * (P (t + 1) j - P t j)) m = (P m i - P 0 i) * (P m j - P 0 j) := by
  have f : (chainThroughCorners 1 P m).face i j + (chainThroughCorners 1 P m).face j i
      + 1 * rsum (fun t => (P (t + 1) i - P t i) * (P (t + 1) j - P t j)) m
      = 1 * ((chainThroughCorners 1 P m).length i * (chainThroughCorners 1 P m).length j) := by
    have f := yield_opposite_faces_and_step_corners_equal_product_of_lengths (1 : R)
      ((List.range m).map fun t i => P (t + 1) i - P t i) i j
    rw [← chain_zero_range_eq_rsum]; rw [List.map_map] at f; exact f
  rw [face_chainThroughCorners, face_chainThroughCorners, length_chainThroughCorners, length_chainThroughCorners] at f
  calc _ = _ := by constructive_ring
    _ = _ := f
    _ = _ := by constructive_ring

/-- **Round a closed walk, the signed area is the sum of the corners' cross products** (the shoelace formula), for any
    number of corners. The closed-loop reading of collapse removes the dependence on where the walk starts. -/
theorem twiceSignedArea_of_closed_chain_equal_successive_cross_products (k : R) (P : Nat → ι → R) (i j : ι) (m : Nat) (closed : P m = P 0) :
    (chainThroughCorners k P m).twiceSignedArea i j = k * rsum (fun t => cross (P t i, P t j) (P (t + 1) i, P (t + 1) j)) m := by
  unfold twiceSignedArea
  rw [face_chainThroughCorners, face_chainThroughCorners,
    ← rsum_eq_of_closed_loop (fun t => cross (P t i, P t j) (P (t + 1) i, P (t + 1) j))
      (fun t => (P t i - P 0 i) * (P (t + 1) j - P t j) - (P t j - P 0 j) * (P (t + 1) i - P t i))
      (fun t => P 0 j * P t i - P 0 i * P t j) m (fun t _ => by unfold cross; constructive_ring) (by rw [closed]), rsum_sub]
  constructive_ring

end Turn

section Examples

-- One step has no area; two make a rectangle; three make a box (dial 1; directions 0, 1, 2; sides 2, 3, 5).
def side (d : Nat) (x : Int) : Nat → Int := fun i => if i = d then x else 0

example : (chainOfSteps 1 [side 0 2]).face 0 1 = 0 := by decide
example : (chainOfSteps 1 [side 0 2, side 1 3]).face 0 1 = 6 ∧ (chainOfSteps 1 [side 0 2, side 1 3]).face 1 0 = 0 := by decide
example : (chainOfSteps 1 [side 0 2, side 1 3, side 2 5]).box 0 1 2 = 30 := by decide

-- Fixing the dial merges the layers: on dial 1 a 1 by 1 square and a bare length 3 both total 3; their layers differ.
example : (chain (1 : Int) [1, 1]).aggregate = (chain 1 [3, 0]).aggregate ∧ esymm [(1 : Int), 1] 2 ≠ esymm [(3 : Int), 0] 2 := by decide

-- A miss that marks a bound: round a unit square the record holds the area, 1 (twice it is 2), while the same four steps as
-- affine maps, slope 1 + x and intercept y, do not compose to a shift at all. Out by x and back by −x, the slopes multiply to
-- (1 + x)(1 − x) = 1 − x², which is 1 only for x = 0: here 0, and −3 for x = 2.
example : (chainOfSteps 1 [side 0 1, side 1 1, side 0 (-1), side 1 (-1)]).twiceSignedArea 0 1 = 2 := by decide
example : (Aff.comp ⟨2, 0⟩ (Aff.comp ⟨1, 1⟩ (Aff.comp ⟨0, 0⟩ (⟨1, -1⟩ : Aff Int)))).slope = 0 := by decide
example : (Aff.comp ⟨3, 0⟩ (Aff.comp ⟨1, 2⟩ (Aff.comp ⟨-1, 0⟩ (⟨1, -2⟩ : Aff Int)))).slope = -3 := by decide

end Examples

end Moves.Layers
