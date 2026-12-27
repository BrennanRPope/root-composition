/-
# Fill, in every layer at once (9.2.5.9.1.4)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_4__signature/

  Page 9.2.5.9.1 proves that the two regions beside a walk, with the corner each step cuts, fill its rectangle. That is
  layer two. Here is the same fact for any two layers, on any dial, by one argument:

    multiply two entries of a walk's layer aggregates, and the answer is the sum of the entries at every way of interleaving the two
    words, where two letters may also land on the same step and merge.

  A merged letter is a corner, and it comes in with a weight. For a chain of steps on dial k the weight is k. For a
  curve it is 0: only the interleavings without a merge are left.

  How the proof goes. "These layer aggregates multiply by interleaving" is a property that composing keeps, so it is enough to
  check it on one step (carry). A curve is the same statement with the weight equal to the width of an even step: every
  entry stays bounded, so as the width closes in on 0 the merged terms go with it, all layers together.

  Known mathematics: the quasi-shuffle relation of iterated-sums signatures (Hoffman; Diehl, Ebrahimi-Fard and Tapia),
  with an adjustable weight (Guo and Xie), and the shuffle relation of path signatures (Ree, Chen). Ours: one weight that
  runs from a chain of steps to a curve in one constructive proof over any ordered field, in core Lean with no real
  numbers and no choice.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9_1__Vectors

namespace Moves.Limits.BoxAreas
end Moves.Limits.BoxAreas

namespace Moves.Layers

open CircleOp CircleOp.E Lean.Grind Moves.Limits Moves.Limits.Integral Moves.Limits.BoxAreas
open Moves.Limits.BracketConstructiveReals LayerAggregates

set_option linter.unusedSectionVars false

/-! ## 1. Every way of interleaving two words -/

section Interleave
variable {R ι : Type} [CommSemiring R]

/-- One more letter in front of the first word: `rest` handles the first word without it. A helper of `interleaveSum`. -/
def interleaveAfter (h : R) (m : ι → ι → ι) (i : ι) (w : List ι) (rest : (List ι → R) → List ι → R) :
    (List ι → R) → List ι → R
  | F, [] => F (i :: w)
  | F, j :: w' => rest (fun u => F (i :: u)) (j :: w') + interleaveAfter h m i w rest (fun u => F (j :: u)) w'
      + h * rest (fun u => F (m i j :: u)) w'

/-- **interleaveSum**: read F at every interleaving of two words, and add up.
    Plain words: shuffle two words together like two halves of a deck, keeping the order inside each. A letter of one may
    also land exactly on a letter of the other; the two merge into one letter, and each merge costs a factor h.
    Formal: S([], w') = F w', S(w, []) = F w, and S(i w, j w') = S(w, j w') read after i + S(i w, w') read after j +
    h·S(w, w') read after m i j, with m the merge of two letters.
    Settings: h = 0, no merges (the shuffle product); h = 1, every merge counted once (the quasi-shuffle product).
    Standard terms: the quasi-shuffle, stuffle or mixable shuffle product of weight h, paired with F (algebra); a merge of
    two sorted lists with ties (computer science). -/
def interleaveSum (h : R) (m : ι → ι → ι) : List ι → (List ι → R) → List ι → R
  | [], F, w' => F w'
  | i :: w, F, w' => interleaveAfter h m i w (interleaveSum h m w) F w'

/-- Interleaving with nothing changes nothing. -/
theorem interleaveSum_nil_right (h : R) (m : ι → ι → ι) (F : List ι → R) : ∀ w, interleaveSum h m w F [] = F w
  | [] => rfl
  | _ :: _ => rfl

/-- The first letter comes from the first word, from the second, or from both at once. -/
theorem interleaveSum_cons_cons (h : R) (m : ι → ι → ι) (F : List ι → R) (i j : ι) (w w' : List ι) :
    interleaveSum h m (i :: w) F (j :: w') = interleaveSum h m w (fun u => F (i :: u)) (j :: w')
      + interleaveSum h m (i :: w) (fun u => F (j :: u)) w' + h * interleaveSum h m w (fun u => F (m i j :: u)) w' := rfl

/-- Induction on two words: check one word empty, then the other, then one more letter on both. -/
theorem twoWords {P : List ι → List ι → Prop} (left : ∀ w', P [] w') (right : ∀ w, P w [])
    (both : ∀ i w j w', P w (j :: w') → P (i :: w) w' → P w w' → P (i :: w) (j :: w')) : ∀ w w', P w w'
  | [], w' => left w'
  | i :: w, w' => by
    have ih := twoWords left right both w
    induction w' with
    | nil => exact right _
    | cons j w' ih' => exact both i w j w' (ih _) ih' (ih _)

/-- The sum over interleavings adds and scales with what is read. -/
theorem interleaveSum_add_mul (h : R) (m : ι → ι → ι) (c : R) : ∀ (w w' : List ι) (F G : List ι → R),
    interleaveSum h m w (fun u => c * F u + G u) w' = c * interleaveSum h m w F w' + interleaveSum h m w G w' := by
  apply twoWords
  · intro w' F G; rfl
  · intro w F G; rw [interleaveSum_nil_right, interleaveSum_nil_right, interleaveSum_nil_right]
  · intro i w j w' h1 h2 h3 F G
    rw [interleaveSum_cons_cons, interleaveSum_cons_cons, interleaveSum_cons_cons, h1, h2, h3]; constructive_ring

/-- Cut both words in two in every way, read the two fronts by A and the two backs by B, and add up. -/
def cutBoth : (List ι → List ι → R) → (List ι → List ι → R) → List ι → List ι → R
  | A, B, [], w' => cutSum (A []) (B []) w'
  | A, B, i :: w, w' => cutSum (A []) (B (i :: w)) w' + cutBoth (fun u => A (i :: u)) B w w'

/-- The double cut sum adds and scales with the front reading. -/
theorem cutBoth_add_mul (c : R) (B : List ι → List ι → R) (w' : List ι) : ∀ (w : List ι) (A A' : List ι → List ι → R),
    cutBoth (fun u u' => c * A u u' + A' u u') B w w' = c * cutBoth A B w w' + cutBoth A' B w w'
  | [], A, A' => cutSum_add_mul_left c _ _ _ w'
  | i :: w, A, A' => by
    simp only [cutBoth]
    rw [cutSum_add_mul_left, cutBoth_add_mul c B w' w (fun u => A (i :: u)) (fun u => A' (i :: u))]; constructive_ring

/-- The double cut sum, one letter off the second word. -/
theorem cutBoth_cons_right (B : List ι → List ι → R) (j : ι) (w' : List ι) : ∀ (w : List ι) (A : List ι → List ι → R),
    cutBoth A B w (j :: w') = cutSum (fun u => A u []) (fun u => B u (j :: w')) w + cutBoth (fun u u' => A u (j :: u')) B w w'
  | [], A => rfl
  | i :: w, A => by
    simp only [cutBoth, cutSum]
    rw [cutBoth_cons_right B j w' w (fun u => A (i :: u))]; constructive_ring

/-- With no second word it is a plain cut sum. -/
theorem cutBoth_nil_right (B : List ι → List ι → R) : ∀ (w : List ι) (A : List ι → List ι → R),
    cutBoth A B w [] = cutSum (fun u => A u []) (fun u => B u []) w
  | [], A => rfl
  | i :: w, A => by simp only [cutBoth, cutSum]; rw [cutBoth_nil_right B w fun u => A (i :: u)]

/-- **Interleaving and cutting can be done in either order.** Interleave two words and cut the result, or cut each word and
    interleave the fronts and the backs: the same terms, once each. This is the whole content of the filling rule, and it
    asks nothing of the merge m and nothing of the weight h.
    Standard terms: the deconcatenation coproduct is a homomorphism for the quasi-shuffle product (Hoffman). -/
theorem interleaveSum_cutSum (h : R) (m : ι → ι → ι) (G : List ι → R) : ∀ (w w' : List ι) (F : List ι → R),
    interleaveSum h m w (cutSum F G) w'
      = cutBoth (fun u u' => interleaveSum h m u F u') (fun v v' => interleaveSum h m v G v') w w' := by
  apply twoWords
  · intro w' F; rfl
  · intro w F
    rw [cutBoth_nil_right, interleaveSum_nil_right]
    simp only [interleaveSum_nil_right]
  · intro i w j w' h1 h2 h3 F
    have s1 := interleaveSum_add_mul h m (F []) w (j :: w') (fun u => G (i :: u)) (cutSum (fun u => F (i :: u)) G)
    have s2 := interleaveSum_add_mul h m (F []) (i :: w) w' (fun u => G (j :: u)) (cutSum (fun u => F (j :: u)) G)
    have s3 := interleaveSum_add_mul h m (F []) w w' (fun u => G (m i j :: u)) (cutSum (fun u => F (m i j :: u)) G)
    rw [h1] at s1; rw [h2] at s2; rw [h3] at s3
    rw [interleaveSum_cons_cons]
    refine (congr (congrArg _ (congr (congrArg _ s1) s2)) (congrArg _ s3)).trans ?_
    rw [cutBoth_cons_right]
    simp only [cutBoth]
    rw [cutBoth_cons_right]
    have e : (fun u u' => interleaveSum h m (i :: u) F (j :: u')) = fun u u' =>
        h * interleaveSum h m u (fun x => F (m i j :: x)) u'
          + (1 * interleaveSum h m u (fun x => F (i :: x)) (j :: u') + interleaveSum h m (i :: u) (fun x => F (j :: x)) u') :=
      funext fun u => funext fun u' => by rw [interleaveSum_cons_cons]; constructive_ring
    rw [e, cutBoth_add_mul, cutBoth_add_mul]
    simp only [interleaveSum_nil_right, cutSum]
    rw [interleaveSum_cons_cons]
    simp only [interleaveSum]
    constructive_ring

/-- Constants come out of a cut sum. -/
theorem cutSum_mul_mul (c d : R) : ∀ (a b : List ι → R) (w : List ι),
    cutSum (fun u => c * a u) (fun u => d * b u) w = c * d * cutSum a b w
  | a, b, [] => by simp only [cutSum]; constructive_ring
  | a, b, i :: w => by simp only [cutSum]; rw [cutSum_mul_mul c d (fun u => a (i :: u)) b w]; constructive_ring

/-- When both readings are products, the double cut sum is the product of two cut sums. -/
theorem cutBoth_mul (F' G G' : List ι → R) (w' : List ι) : ∀ (w : List ι) (F : List ι → R),
    cutBoth (fun u u' => F u * F' u') (fun v v' => G v * G' v') w w' = cutSum F G w * cutSum F' G' w'
  | [], F => cutSum_mul_mul _ _ _ _ _
  | i :: w, F => by
    simp only [cutBoth, cutSum]
    rw [cutSum_mul_mul, cutBoth_mul F' G G' w' w fun u => F (i :: u)]; constructive_ring

/-- **Interleaves**: multiplying two entries is adding up the entries at every interleaving.
    Plain words: the reading F turns "times" into "shuffle together and add".
    Formal: F [] = 1 and F w · F w' = interleaveSum h m w F w' for all words w, w'.
    Standard terms: a character of the quasi-shuffle algebra of weight h; for h = 0, of the shuffle algebra, where it is
    also called a group-like element. -/
structure Interleaves (h : R) (m : ι → ι → ι) (F : List ι → R) : Prop where
  one : F [] = 1
  mul : ∀ w w', F w * F w' = interleaveSum h m w F w'

/-- **Composing keeps the filling rule**: if two readings multiply by interleaving, so does their cut sum. -/
theorem Interleaves.cutSum {h : R} {m : ι → ι → ι} {F G : List ι → R} (hF : Interleaves h m F) (hG : Interleaves h m G) :
    Interleaves h m (Layers.cutSum F G) where
  one := by simp only [Layers.cutSum]; rw [hF.one, hG.one]; constructive_ring
  mul w w' := by
    rw [interleaveSum_cutSum, ← cutBoth_mul]
    exact congr (congrFun (congr (congrArg _ (funext fun u => funext fun u' => hF.mul u u'))
      (funext fun v => funext fun v' => hG.mul v v')) w) rfl

/-- A reading that is 0 on all words as long as both gives 0. -/
theorem interleaveSum_eq_zero (h : R) (m : ι → ι → ι) : ∀ (w w' : List ι) (F : List ι → R),
    (∀ u, w.length ≤ u.length → w'.length ≤ u.length → F u = 0) → interleaveSum h m w F w' = 0 := by
  apply twoWords
  · intro w' F z; exact z w' (Nat.zero_le _) (Nat.le_refl _)
  · intro w F z; rw [interleaveSum_nil_right]; exact z w (Nat.le_refl _) (Nat.zero_le _)
  · intro i w j w' h1 h2 h3 F z
    rw [interleaveSum_cons_cons, h1 _ fun u a b => z (i :: u) (Nat.succ_le_succ a) (Nat.le_succ_of_le b),
      h2 _ fun u a b => z (j :: u) (Nat.le_succ_of_le a) (Nat.succ_le_succ b),
      h3 _ fun u a b => z (m i j :: u) (Nat.succ_le_succ a) (Nat.succ_le_succ b)]
    constructive_ring

/-! ## 2. The filling rule on layer aggregates -/

/-- **slope**: layer aggregates with a 1 put back in front: 1 + k·a, read by words.
    Plain words: the slope of a number a on dial k is 1 + k·a; this is the same for layer aggregates, one word at a time.
    Formal: 1 at the empty word, k·(entry w) elsewhere. Composing layer aggregates multiplies slopes (`slope_compose`).
    Standard terms: the signature with its leading 1. -/
def LayerAggregates.slope (k : R) (a : LayerAggregates R ι) : List ι → R
  | [] => 1
  | i :: w => k * a.entry (i :: w)

/-- Reading the back by a slope is keeping the whole word at the front, plus k times the cut sum. -/
theorem cutSum_slope (k : R) (b : LayerAggregates R ι) : ∀ (a : List ι → R) (w : List ι),
    cutSum a (b.slope k) w = a w + k * cutSum a b.entry w
  | a, [] => by simp only [cutSum, LayerAggregates.slope]; rw [b.empty]; constructive_ring
  | a, i :: w => by
    simp only [cutSum, LayerAggregates.slope]; rw [cutSum_slope k b (fun u => a (i :: u)) w]; constructive_ring

/-- Composing two sets of layer aggregates multiplies their slopes, on any dial, as it does for numbers. -/
theorem slope_compose (k : R) (a b : LayerAggregates R ι) : (compose k a b).slope k = cutSum (a.slope k) (b.slope k) := by
  funext w
  match w with
  | [] => show (1 : R) = 1 * 1; constructive_ring
  | i :: w =>
    show k * (a.entry (i :: w) + b.entry (i :: w) + k * (a.entry [] * b.entry (i :: w) + cutSum (fun u => a.entry (i :: u)) b.entry w))
      = 1 * (k * b.entry (i :: w)) + cutSum (fun u => k * a.entry (i :: u)) (b.slope k) w
    have e := cutSum_mul_mul k 1 (fun u => a.entry (i :: u)) b.entry w
    simp only [Semiring.one_mul] at e
    rw [cutSum_slope, a.empty, e]; constructive_ring

/-- "Its slope multiplies by interleaving" is a relation that composing keeps, on any dial, with any weight and any merge. -/
def composeKeepsInterleaving (k h : R) (m : ι → ι → ι) :
    CompositionCompatibleRelation (compose (ι := ι) k) rest (fun _ _ : Unit => ()) () :=
  .ofProperty (fun a => Interleaves h m (a.slope k))
    ⟨rfl, fun w w' => by
      match w, w' with
      | [], w' => show 1 * _ = _; rw [Semiring.one_mul]; rfl
      | i :: w, [] => show _ * 1 = _; rw [Semiring.mul_one]; rfl
      | i :: w, j :: w' =>
        rw [interleaveSum_eq_zero h m _ _ _ fun u hu _ => by
          match u with
          | [] => exact absurd hu (Nat.not_succ_le_zero _)
          | _ :: _ => show k * 0 = 0; constructive_ring]
        show k * 0 * _ = 0; constructive_ring⟩
    fun a b ha hb => by rw [slope_compose]; exact ha.cutSum hb

/-- One step obeys the filling rule when the merge of two letters holds their product, up to the weight. -/
theorem step_interleaves {k h : R} {m : ι → ι → ι} {v : ι → R} (hv : ∀ i j, k * (v i * v j) = h * v (m i j)) :
    Interleaves h m ((step v).slope k) where
  one := rfl
  mul w w' := by
    have z : ∀ (n : Nat) (u : List ι), n + 2 ≤ u.length → (step v).slope k u = 0 := fun n u hu => by
      match u with
      | [] => exact absurd hu (Nat.not_succ_le_zero _)
      | [_] => exact absurd (Nat.le_of_succ_le_succ hu) (Nat.not_succ_le_zero _)
      | _ :: _ :: _ => show k * 0 = 0; constructive_ring
    match w, w' with
    | [], w' => show 1 * _ = _; rw [Semiring.one_mul]; rfl
    | i :: w, [] => show _ * 1 = _; rw [Semiring.mul_one]; rfl
    | [i], [j] =>
      show k * v i * (k * v j) = k * 0 + k * 0 + h * (k * v (m i j))
      calc _ = k * (k * (v i * v j)) := by constructive_ring
        _ = _ := by rw [hv]; constructive_ring
    | i :: i' :: w, j :: w' =>
      rw [interleaveSum_eq_zero h m _ _ _ fun u hu _ => z _ u hu, z w.length (i :: i' :: w) (Nat.le_refl _)]; constructive_ring
    | [i], j :: j' :: w' =>
      rw [interleaveSum_eq_zero h m _ _ _ fun u _ hu => z _ u hu, z w'.length (j :: j' :: w') (Nat.le_refl _)]; constructive_ring

/-- **A chain of steps obeys the filling rule**: carry, with `composeKeepsInterleaving`. -/
theorem layerAggregatesOfSteps_interleaves {k h : R} {m : ι → ι → ι} (l : List (ι → R))
    (hl : ∀ v ∈ l, ∀ i j, k * (v i * v j) = h * v (m i j)) : Interleaves h m ((layerAggregatesOfSteps k l).slope k) :=
  yield_aggregate_relation_by_stepwise_relation (composeKeepsInterleaving k h m) step (fun _ => ()) l fun v hv => step_interleaves (hl v hv)

/-- The slope of a chain is k to the number of letters, times the iterated sum (grow, with the leading 1). -/
theorem slope_layerAggregatesOfSteps (k : R) (l : List (ι → R)) : ∀ w, (layerAggregatesOfSteps k l).slope k w = k ^ w.length * iteratedSum l w
  | [] => by show (1 : R) = k ^ 0 * iteratedSum l []; rw [show iteratedSum l [] = (1 : R) by cases l <;> rfl, Semiring.pow_zero]; constructive_ring
  | i :: w => by
    show k * _ = _
    rw [yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum, List.length_cons, Semiring.pow_succ]; constructive_ring

/-- The iterated sums themselves obey the filling rule, with weight h when the steps carry it. -/
theorem iteratedSum_interleaves {h : R} {m : ι → ι → ι} (l : List (ι → R)) (hl : ∀ v ∈ l, ∀ i j, v i * v j = h * v (m i j)) :
    Interleaves h m (iteratedSum l) := by
  have c := layerAggregatesOfSteps_interleaves (k := (1 : R)) l fun v hv i j => by rw [hl v hv, Semiring.one_mul]
  rwa [show (layerAggregatesOfSteps 1 l).slope 1 = iteratedSum l from funext fun w => by
    rw [slope_layerAggregatesOfSteps, OrderedFieldFacts.one_pow]; constructive_ring] at c

/-- A power of k for each letter turns weight 1 into weight k, since a merge uses up one letter. -/
theorem interleaveSum_dial_power (k : R) (m : ι → ι → ι) : ∀ (w w' : List ι) (c : R) (F : List ι → R),
    interleaveSum k m w (fun u => c * k ^ u.length * F u) w' = c * k ^ (w.length + w'.length) * interleaveSum 1 m w F w' := by
  have p : ∀ (c : R) (F : List ι → R) (i : ι), (fun u => c * k ^ (i :: u).length * F (i :: u))
      = fun u => (c * k) * k ^ u.length * F (i :: u) := fun c F i => funext fun u => by
    rw [List.length_cons, Semiring.pow_succ]; constructive_ring
  apply twoWords
  · intro w' c F; rw [List.length_nil, Nat.zero_add]; rfl
  · intro w c F; rw [List.length_nil, Nat.add_zero, interleaveSum_nil_right, interleaveSum_nil_right]
  · intro i w j w' h1 h2 h3 c F
    rw [interleaveSum_cons_cons, interleaveSum_cons_cons]
    simp only [p]
    rw [h1, h2, h3]
    have e1 : (i :: w).length + (j :: w').length = w.length + w'.length + 1 + 1 := by
      rw [List.length_cons, List.length_cons, Nat.succ_add_eq_add_succ]; rfl
    have e2 : w.length + (j :: w').length = w.length + w'.length + 1 := rfl
    have e3 : (i :: w).length + w'.length = w.length + w'.length + 1 := by rw [List.length_cons, Nat.succ_add]
    rw [e1, e2, e3]; simp only [Semiring.pow_succ]; constructive_ring

/-- **Fill, in every layer, on any dial** (working name: fill every layer).
    Plain words: take any two numbers off a walk's layer aggregates and multiply them. The answer is already among them: shuffle
    the two words together in every way and add up what the layer aggregates hold there, with one more dial factor for each corner
    where two letters land on one step.
    Formal: for nonempty words w, w' and steps whose merged letters hold products, v i · v j = v (m i j),
    k·(entry w)·(entry w') = the sum over interleavings of weight k. No dial is excluded, and the numbers need no
    subtraction and no order.
    Settings: one letter each, the two regions beside a walk and its corners fill the rectangle
    (`yield_opposite_faces_and_step_corners_equal_product_of_lengths`); dial 0, both sides are 0 in every layer above
    lengths. A curve has weight 0: `Curve.yield_product_of_layers_of_curve_equal_sum_over_interleavings`.
    Standard terms: the quasi-shuffle identity of iterated-sums signatures. -/
theorem yield_product_of_layers_equal_sum_over_interleavings (k : R) (m : ι → ι → ι) (l : List (ι → R))
    (hl : ∀ v ∈ l, ∀ i j, v i * v j = v (m i j)) (i j : ι) (w w' : List ι) :
    k * ((layerAggregatesOfSteps k l).entry (i :: w) * (layerAggregatesOfSteps k l).entry (j :: w'))
      = interleaveSum k m (i :: w) (layerAggregatesOfSteps k l).entry (j :: w') := by
  have c := (iteratedSum_interleaves (h := 1) l fun v hv i j => by rw [hl v hv]; constructive_ring).mul (i :: w) (j :: w')
  have p : ∀ i, (fun u => (layerAggregatesOfSteps k l).entry (i :: u)) = fun u => 1 * k ^ u.length * iteratedSum l (i :: u) :=
    fun i => funext fun u => by rw [yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum]; constructive_ring
  rw [interleaveSum_cons_cons] at c ⊢
  rw [p, p, p, interleaveSum_dial_power, interleaveSum_dial_power, interleaveSum_dial_power,
    yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum, yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum]
  have e2 : w.length + (j :: w').length = w.length + w'.length + 1 := rfl
  have e3 : (i :: w).length + w'.length = w.length + w'.length + 1 := by rw [List.length_cons, Nat.succ_add]
  rw [e2, e3, Semiring.pow_succ, OrderedFieldFacts.pow_add]
  calc _ = k ^ w.length * k ^ w'.length * k * (iteratedSum l (i :: w) * iteratedSum l (j :: w')) := by constructive_ring
    _ = _ := by rw [c]; constructive_ring

/-- A word read as one letter: the product of what the step has of each. A corner of i and j is the letter i j. -/
def productOfDirections (v : ι → R) : List ι → R
  | [] => 1
  | i :: u => v i * productOfDirections v u

/-- The product along a word is the product of a list (page 0.1). -/
theorem productOfDirections_eq_prodL (v : ι → R) (w : List ι) : productOfDirections v w = prodL (w.map v) :=
  list_product_eq_prodL (productOfDirections v) v rfl (fun _ _ => rfl) w

/-- Merging two such letters multiplies them. -/
theorem productOfDirections_append (v : ι → R) (u' : List ι) : ∀ u,
    productOfDirections v (u ++ u') = productOfDirections v u * productOfDirections v u' := fun u => by
  simp only [productOfDirections_eq_prodL, List.map_append]; exact prodL_append _ _

/-- Rename the letters and keep what the steps hold of them: the iterated sums stay the same. -/
theorem iteratedSum_relabel {τ κ : Type} (e : ι → κ) (g : τ → κ → R) (f : τ → ι → R) : ∀ (ts : List τ),
    (∀ t ∈ ts, ∀ i, g t (e i) = f t i) → ∀ w : List ι, iteratedSum (ts.map g) (w.map e) = iteratedSum (ts.map f) w
  | [], _, [] => rfl
  | _ :: _, _, [] => rfl
  | [], _, _ :: _ => rfl
  | t :: ts, h, i :: w => by
    show iteratedSum (ts.map g) ((i :: w).map e) + g t (e i) * iteratedSum (ts.map g) (w.map e) = iteratedSum (ts.map f) (i :: w) + f t i * iteratedSum (ts.map f) w
    have h' : ∀ t ∈ ts, ∀ i, g t (e i) = f t i := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [iteratedSum_relabel e g f ts h' (i :: w), iteratedSum_relabel e g f ts h' w, h t List.mem_cons_self]

/-- Reading each direction as a one-letter product changes nothing. -/
theorem iteratedSum_productOfDirections (l : List (ι → R)) (w : List ι) :
    iteratedSum (l.map productOfDirections) (w.map fun i => [i]) = iteratedSum l w := by
  have r := iteratedSum_relabel (fun i : ι => [i]) productOfDirections (fun v => v) l
    (fun v _ i => by show v i * 1 = v i; constructive_ring) w
  rwa [List.map_id'] at r

/-- The filling rule for any chain, with nothing asked of its steps: merged letters are products of directions. -/
theorem iteratedSum_mul (l : List (ι → R)) (w w' : List ι) : iteratedSum l w * iteratedSum l w'
    = interleaveSum 1 (· ++ ·) (w.map fun i => [i]) (iteratedSum (l.map productOfDirections)) (w'.map fun i => [i]) := by
  rw [← iteratedSum_productOfDirections l w, ← iteratedSum_productOfDirections l w']
  exact (iteratedSum_interleaves (l.map productOfDirections) fun v hv i j => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    rw [productOfDirections_append]; constructive_ring).mul _ _

/-! ## 3. What the dial can change -/

/-- **A dial with a zero power stops at a layer**: if kⁿ = 0, a chain holds nothing for more than n directions. n = 1 is dial 0:
    lengths only. Standard terms: a truncated signature; a point of a nilpotent group. -/
theorem layer_zero_of_dial_power_zero {k : R} {n : Nat} (hk : k ^ n = 0) (l : List (ι → R)) (w : List ι) (hw : n < w.length) :
    (layerAggregatesOfSteps k l).entry w = 0 := by
  match w with
  | [] => exact absurd hw (Nat.not_lt_zero _)
  | i :: w =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hw)
    rw [yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum, hd, OrderedFieldFacts.pow_add, hk]; constructive_ring

/-- Putting one letter into a word at every place (`insertedSum`) is interleaving with a one-letter word, with no merge. -/
theorem insertedSum_eq_interleaveSum {R ι : Type} [CommRing R] (m : ι → ι → ι) (j : ι) : ∀ (w : List ι) (F : List ι → R),
    insertedSum F j w = interleaveSum 0 m [j] F w
  | [], _ => rfl
  | i :: w, F => by
    rw [interleaveSum_cons_cons, ← insertedSum_eq_interleaveSum m j w]
    show F (j :: i :: w) + insertedSum (fun u => F (i :: u)) j w = F (j :: i :: w) + _ + 0 * _; constructive_ring

/-- With weight 0 no letters merge, so only the names of the letters matter, and they can be changed. -/
theorem interleaveSum_zero_relabel {κ : Type} (e : ι → κ) (m : ι → ι → ι) (m' : κ → κ → κ) : ∀ (w w' : List ι) (F : List κ → R),
    interleaveSum 0 m' (w.map e) F (w'.map e) = interleaveSum 0 m w (fun u => F (u.map e)) w' := by
  apply twoWords
  · intro w' F; rfl
  · intro w F; rw [interleaveSum_nil_right]; exact interleaveSum_nil_right _ _ _ _
  · intro i w j w' h1 h2 h3 F
    have a1 := h1 (fun u => F (e i :: u)); have a2 := h2 (fun u => F (e j :: u))
    show interleaveSum 0 m' (w.map e) (fun u => F (e i :: u)) ((j :: w').map e)
      + interleaveSum 0 m' ((i :: w).map e) (fun u => F (e j :: u)) (w'.map e) + 0 * _ = _
    rw [a1, a2, interleaveSum_cons_cons]
    simp only [List.map_cons]; constructive_ring

/-- The filling rule read on entries, for two nonempty words on dial 1. -/
theorem Interleaves.entry_mul {h : R} {m : ι → ι → ι} {a : LayerAggregates R ι} (H : Interleaves h m (a.slope 1))
    (i j : ι) (w w' : List ι) : a.entry (i :: w) * a.entry (j :: w') = interleaveSum h m (i :: w) a.entry (j :: w') := by
  have c := H.mul (i :: w) (j :: w')
  rw [interleaveSum_cons_cons] at c ⊢
  simp only [LayerAggregates.slope, Semiring.one_mul] at c
  exact c

end Interleave

/-! ## 4. Curves: the weight is the width of a step -/

section Bounds
variable {α κ : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **The merged terms are small when the weight is.** For fixed words there is one number N such that, for every weight h up to
    H and every reading bounded letter by letter, the sum with weight h and the sum with weight 0 differ by at most h·N.
    One induction on the two words; no layer is treated apart. -/
theorem interleaveSum_near_weight_zero (m : κ → κ → κ) (b : κ → α) (hb : ∀ i, 0 ≤ b i) {H : α} (hH : 0 ≤ H) : ∀ w w' : List κ,
    ∃ N : α, 0 ≤ N ∧ ∀ h : α, 0 ≤ h → h ≤ H → ∀ c : α, 0 ≤ c → ∀ F : List κ → α,
      (∀ u, -(c * productOfDirections b u) ≤ F u ∧ F u ≤ c * productOfDirections b u) →
      (-(c * N) ≤ interleaveSum h m w F w' ∧ interleaveSum h m w F w' ≤ c * N) ∧
      (-(h * (c * N)) ≤ interleaveSum h m w F w' - interleaveSum 0 m w F w' ∧
        interleaveSum h m w F w' - interleaveSum 0 m w F w' ≤ h * (c * N)) := by
  have pos : ∀ w : List κ, 0 ≤ productOfDirections b w := fun w => by
    induction w with
    | nil => exact OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one
    | cons i w ih => exact OrderedFieldFacts.mul_nonneg (hb i) ih
  apply twoWords
  · intro w'
    refine ⟨productOfDirections b w', pos w', fun h h0 _ c hc F hF => ⟨hF w', ?_⟩⟩
    have := OrderedFieldFacts.mul_nonneg h0 (OrderedFieldFacts.mul_nonneg hc (pos w'))
    show _ ≤ F w' - F w' ∧ F w' - F w' ≤ _
    constructor <;> constructive_linarith
  · intro w
    refine ⟨productOfDirections b w, pos w, fun h h0 _ c hc F hF => ?_⟩
    have := OrderedFieldFacts.mul_nonneg h0 (OrderedFieldFacts.mul_nonneg hc (pos w))
    rw [interleaveSum_nil_right, interleaveSum_nil_right]
    refine ⟨hF w, ?_⟩
    constructor <;> constructive_linarith
  · intro i w j w' ⟨N1, p1, h1⟩ ⟨N2, p2, h2⟩ ⟨N3, p3, h3⟩
    have q1 := OrderedFieldFacts.mul_nonneg (hb i) p1
    have q2 := OrderedFieldFacts.mul_nonneg (hb j) p2
    have q3 := OrderedFieldFacts.mul_nonneg (hb (m i j)) p3
    have q4 := OrderedFieldFacts.mul_nonneg hH q3
    refine ⟨b i * N1 + b j * N2 + (H * (b (m i j) * N3) + b (m i j) * N3), by constructive_linarith, fun h h0 hh c hc F hF => ?_⟩
    have shift : ∀ x : κ, 0 ≤ c * b x ∧ ∀ u, -(c * b x * productOfDirections b u) ≤ F (x :: u) ∧ F (x :: u) ≤ c * b x * productOfDirections b u :=
      fun x => ⟨OrderedFieldFacts.mul_nonneg hc (hb x), fun u => by
        have e := hF (x :: u)
        rw [show c * productOfDirections b (x :: u) = c * b x * productOfDirections b u by
          show c * (b x * productOfDirections b u) = _; constructive_ring] at e
        exact e⟩
    obtain ⟨a1, d1⟩ := h1 h h0 hh _ (shift i).1 _ (shift i).2
    obtain ⟨a2, d2⟩ := h2 h h0 hh _ (shift j).1 _ (shift j).2
    obtain ⟨a3, _⟩ := h3 h h0 hh _ (shift (m i j)).1 _ (shift (m i j)).2
    have t1 := Limits.SeriesProduct.mul_within (u := h) (U := H) ⟨by constructive_linarith, hh⟩ a3
    have t2 := Limits.SeriesProduct.mul_within (u := h) (U := h) ⟨by constructive_linarith, OrderedFieldFacts.le_refl⟩ a3
    have r1 := OrderedFieldFacts.mul_nonneg hc q3
    have r2 := OrderedFieldFacts.mul_nonneg h0 (OrderedFieldFacts.mul_nonneg hc q4)
    rw [interleaveSum_cons_cons, interleaveSum_cons_cons]
    generalize interleaveSum h m w (fun u => F (i :: u)) (j :: w') = x1 at *
    generalize interleaveSum h m (i :: w) (fun u => F (j :: u)) w' = x2 at *
    generalize interleaveSum h m w (fun u => F (m i j :: u)) w' = x3 at *
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> constructive_linarith

/-- A product of bounded readings is within the product of the bounds. -/
theorem productOfDirections_within {f b : κ → α} (h : ∀ i, -(b i) ≤ f i ∧ f i ≤ b i) : ∀ w : List κ,
    -(productOfDirections b w) ≤ productOfDirections f w ∧ productOfDirections f w ≤ productOfDirections b w := fun w => by
  have one := OrderedFieldFacts.zero_lt_one (α := α)
  have c := yield_aggregate_relation_by_stepwise_relation (⟨fun a b => -b ≤ a ∧ a ≤ b, ⟨by constructive_linarith, OrderedFieldFacts.le_refl⟩, fun h h' => Limits.SeriesProduct.mul_within h h'⟩ : CompositionCompatibleRelation (fun a b : α => a * b) 1 (fun a b : α => a * b) 1) f b w
    fun i _ => h i
  rw [aggregate_mul_eq_prodL, aggregate_mul_eq_prodL] at c
  rw [productOfDirections_eq_prodL, productOfDirections_eq_prodL]; exact c

/-- Wider bounds give a wider product. -/
theorem productOfDirections_mono {b b' : κ → α} (h0 : ∀ i, 0 ≤ b i) (h : ∀ i, b i ≤ b' i) : ∀ w : List κ,
    0 ≤ productOfDirections b w ∧ productOfDirections b w ≤ productOfDirections b' w := fun w => by
  have c := yield_aggregate_relation_by_stepwise_relation (⟨fun a b => 0 ≤ a ∧ a ≤ b, ⟨OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one, OrderedFieldFacts.le_refl⟩, fun {a b a' b'} h h' => ⟨OrderedFieldFacts.mul_nonneg h.1 h'.1,
      OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left h'.2 h.1)
        (OrderedFieldFacts.mul_le_mul_of_nonneg_right h.2 (OrderedFieldFacts.le_trans h'.1 h'.2))⟩⟩ : CompositionCompatibleRelation (fun a b : α => a * b) 1 (fun a b : α => a * b) 1) b b' w
    fun i _ => ⟨h0 i, h i⟩
  rw [aggregate_mul_eq_prodL, aggregate_mul_eq_prodL] at c
  rw [productOfDirections_eq_prodL, productOfDirections_eq_prodL]; exact c

/-- If a step of width d holds at most s i · d of each letter, the iterated sum at a word is at most the product of s i times
    the total width, one factor for each letter. -/
theorem iteratedSum_within {τ : Type} (f : τ → κ → α) (s : κ → α) (d : τ → α) (hs : ∀ i, 0 ≤ s i) : ∀ (ts : List τ),
    (∀ t ∈ ts, 0 ≤ d t) → (∀ t ∈ ts, ∀ i, -(s i * d t) ≤ f t i ∧ f t i ≤ s i * d t) →
    0 ≤ (chain 0 (ts.map d)).aggregate ∧ ∀ (D : α), (chain 0 (ts.map d)).aggregate ≤ D → ∀ w : List κ,
    -(productOfDirections (fun i => s i * D) w) ≤ iteratedSum (ts.map f) w ∧ iteratedSum (ts.map f) w ≤ productOfDirections (fun i => s i * D) w
  | [], _, _ => by
    refine ⟨OrderedFieldFacts.le_refl, fun D hD w => ?_⟩
    have p := (productOfDirections_mono (fun i => OrderedFieldFacts.mul_nonneg (hs i) hD) (fun _ => OrderedFieldFacts.le_refl) w).1
    match w with
    | [] => have := OrderedFieldFacts.zero_lt_one (α := α); show -(1 : α) ≤ 1 ∧ (1 : α) ≤ 1; constructor <;> constructive_linarith
    | i :: w => show _ ≤ (0 : α) ∧ (0 : α) ≤ _; constructor <;> constructive_linarith
  | t :: ts, hd, hf => by
    obtain ⟨n, ih⟩ := iteratedSum_within f s d hs ts (fun x hx => hd x (List.mem_cons_of_mem _ hx)) (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have ht := hd t List.mem_cons_self
    have e : (chain 0 ((t :: ts).map d)).aggregate = d t + (chain 0 (ts.map d)).aggregate := by
      rw [List.map_cons, aggregate_cons, circK_weight_zero]
    rw [e]
    refine ⟨by constructive_linarith, fun D hD w => ?_⟩
    have ih := ih (D - d t) (by constructive_linarith)
    match w with
    | [] => have := OrderedFieldFacts.zero_lt_one (α := α); show -(1 : α) ≤ 1 ∧ (1 : α) ≤ 1; constructor <;> constructive_linarith
    | i :: w =>
      have g1 := ih (i :: w)
      have g2 := Limits.SeriesProduct.mul_within (hf t List.mem_cons_self i) (ih w)
      have q := (productOfDirections_mono (b := fun i => s i * (D - d t)) (b' := fun i => s i * D)
        (fun i => OrderedFieldFacts.mul_nonneg (hs i) (by constructive_linarith))
        (fun i => OrderedFieldFacts.mul_le_mul_of_nonneg_left (by constructive_linarith) (hs i)) w).2
      have r := OrderedFieldFacts.mul_le_mul_of_nonneg_left q (OrderedFieldFacts.mul_nonneg (hs i) (show 0 ≤ D by constructive_linarith))
      show -(s i * D * productOfDirections (fun i => s i * D) w) ≤ iteratedSum (ts.map f) (i :: w) + f t i * iteratedSum (ts.map f) w ∧
        iteratedSum (ts.map f) (i :: w) + f t i * iteratedSum (ts.map f) w ≤ s i * D * productOfDirections (fun i => s i * D) w
      have u : productOfDirections (fun i => s i * (D - d t)) (i :: w) = s i * (D - d t) * productOfDirections (fun i => s i * (D - d t)) w := rfl
      rw [u] at g1
      generalize productOfDirections (fun i => s i * (D - d t)) w = P at *
      generalize productOfDirections (fun i => s i * D) w = P' at *
      constructor <;> constructive_linarith

/-- A step no longer than L·δ is δ times a slope of at most L; also for δ = 0, where both are 0. -/
theorem average_slope {x δ L : α} (hδ : 0 ≤ δ) (hL : 0 ≤ L) (h : -(L * δ) ≤ x ∧ x ≤ L * δ) :
    x = δ * (x * δ⁻¹) ∧ -L ≤ x * δ⁻¹ ∧ x * δ⁻¹ ≤ L := by
  rcases OrderedFieldFacts.lt_or_eq_of_le hδ with p | p
  · have ne : δ ≠ 0 := fun e => OrderedFieldFacts.lt_irrefl (0 : α) (by rw [e] at p; exact p)
    have c := OrderedFieldFacts.mul_inv_cancel δ ne
    have i0 := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos.mpr p)
    have k := Limits.SeriesProduct.mul_within h (v := δ⁻¹) (V := δ⁻¹) ⟨by constructive_linarith, OrderedFieldFacts.le_refl⟩
    rw [show L * δ * δ⁻¹ = L * (δ * δ⁻¹) by constructive_ring, c, Semiring.mul_one] at k
    refine ⟨?_, k⟩
    rw [show δ * (x * δ⁻¹) = x * (δ * δ⁻¹) by constructive_ring, c, Semiring.mul_one]
  · subst p
    rw [Field.inv_zero]
    constructor
    · exact Std.le_antisymm (by have := h.2; constructive_linarith) (by have := h.1; constructive_linarith)
    · constructor <;> constructive_linarith

end Bounds

section CurveFill
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- The sum over interleavings without merges passes to the limit. -/
theorem ClosesOn.interleaveSum_zero (m : ι → ι → ι) : ∀ (w w' : List ι) (A : List ι → BracketConstructiveReal α) (S : List ι → Nat → α),
    (∀ u, ClosesOn (A u) (S u)) → ClosesOn (interleaveSum 0 m w A w') (fun n => interleaveSum 0 m w (fun u => S u n) w') := by
  apply twoWords
  · intro w' A S h; exact h w'
  · intro w A S h; simp only [interleaveSum_nil_right]; exact h w
  · intro i w j w' h1 h2 h3 A S h
    exact ((h1 _ _ fun u => h (i :: u)).add (h2 _ _ fun u => h (j :: u))).add ((ClosesOn.const 0).mul (h3 _ _ fun u => h (m i j :: u)))

namespace Curve
variable {a b : α} (C : Curve ι a b)

/-- How far the curve moves along i over the t-th of the even steps at stage n. -/
def evenStep (n t : Nat) (i : ι) : α := C.corners (boxPoint a b n) (t + 1) i - C.corners (boxPoint a b n) t i

/-- The iterated sums of the even steps close in on the curve's layer aggregates. -/
theorem slope_layerAggregates_closes (w : List ι) :
    ClosesOn (C.layerAggregates.slope 1 w) (fun n => iteratedSum ((List.range (boxCount n)).map (C.evenStep n)) w) := by
  have e : ∀ n, (C.stairs (boxPoint a b n) (boxCount n)).slope 1 w = iteratedSum ((List.range (boxCount n)).map (C.evenStep n)) w := fun n => by
    refine (slope_layerAggregatesOfSteps 1 _ w).trans ?_
    rw [OrderedFieldFacts.one_pow, Semiring.one_mul]; rfl
  rw [← funext e]
  match w with
  | [] => exact ClosesOn.const 1
  | i :: w => exact (ClosesOn.const 1).mul (C.layerAggregates_closes_even (i :: w))

/-- **A curve's layer aggregates multiply by interleaving, with no merges.** At stage n the steps are δ wide. Read a merged letter as δ
    times the product of the two slopes. The filling rule then holds exactly with weight δ, and every entry stays
    bounded, so the merged terms are at most δ·N and close in on 0. -/
theorem layerAggregates_interleaves (m : ι → ι → ι) : Interleaves 0 m (C.layerAggregates.slope 1) where
  one := rfl
  mul w w' := by
    have T : 0 ≤ b - a := by have := C.le; constructive_linarith
    obtain ⟨N, hN, near⟩ := interleaveSum_near_weight_zero (α := α) (κ := List ι) (· ++ ·)
      (fun u => productOfDirections (fun _ => C.speed) u * (b - a))
      (fun u => OrderedFieldFacts.mul_nonneg (productOfDirections_mono (fun _ => C.speed_nonneg) (fun _ => OrderedFieldFacts.le_refl) u).1 T)
      T (w.map fun i => [i]) (w'.map fun i => [i])
    refine ClosesOn.eq_of_near C.le hN ((C.slope_layerAggregates_closes w).mul (C.slope_layerAggregates_closes w'))
      (ClosesOn.interleaveSum_zero m w w' _ _ C.slope_layerAggregates_closes) fun n => ?_
    have δ0 := boxWidth_nonneg C.le n
    have cut := boxPoint_isCut C.le n
    have slopes : ∀ t ∈ List.range (boxCount n), ∀ i, C.evenStep n t i = boxWidth a b n * (C.evenStep n t i * (boxWidth a b n)⁻¹)
        ∧ -C.speed ≤ C.evenStep n t i * (boxWidth a b n)⁻¹ ∧ C.evenStep n t i * (boxWidth a b n)⁻¹ ≤ C.speed := fun t ht i => by
      have ht := List.mem_range.mp ht
      refine average_slope δ0 C.speed_nonneg ?_
      have k := C.steady i _ _ (cut.inside t (Nat.le_of_lt ht)).1 (cut.rises t ht) (cut.inside (t + 1) ht).2
      rw [show boxPoint a b n (t + 1) - boxPoint a b n t = boxWidth a b n by rw [boxPoint_succ]; constructive_ring] at k
      show _ ≤ C.place i _ - C.place i _ ∧ C.place i _ - C.place i _ ≤ _
      constructor
      · have := k.2; constructive_linarith
      · exact k.1
    let g : Nat → List ι → α := fun t u => boxWidth a b n * productOfDirections (fun i => C.evenStep n t i * (boxWidth a b n)⁻¹) u
    have rel := iteratedSum_relabel (fun i : ι => [i]) g (C.evenStep n) (List.range (boxCount n)) fun t ht i => by
      show boxWidth a b n * (C.evenStep n t i * (boxWidth a b n)⁻¹ * 1) = _
      rw [Semiring.mul_one]; exact (slopes t ht i).1.symm
    have fill := (iteratedSum_interleaves (h := boxWidth a b n) (m := (· ++ ·)) ((List.range (boxCount n)).map g) fun v hv u u' => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
      show boxWidth a b n * _ * (boxWidth a b n * _) = boxWidth a b n * (boxWidth a b n * productOfDirections _ (u ++ u'))
      rw [productOfDirections_append]; constructive_ring).mul (w.map fun i => [i]) (w'.map fun i => [i])
    have total : (chain 0 ((List.range (boxCount n)).map fun t => boxPoint a b n (t + 1) - boxPoint a b n t)).aggregate = b - a := by
      rw [aggregate_zero_range_eq_rsum, rsum_telescope, cut.start, cut.stop]
    have size := (iteratedSum_within g (fun u => productOfDirections (fun _ => C.speed) u)
      (fun t => boxPoint a b n (t + 1) - boxPoint a b n t)
      (fun u => (productOfDirections_mono (fun _ => C.speed_nonneg) (fun _ => OrderedFieldFacts.le_refl) u).1) (List.range (boxCount n))
      (fun t ht => by have := cut.rises t (List.mem_range.mp ht); constructive_linarith)
      (fun t ht u => by
        have q := Limits.SeriesProduct.mul_within (productOfDirections_within (fun i => (slopes t ht i).2) u)
          (v := boxWidth a b n) (V := boxWidth a b n) ⟨by constructive_linarith, OrderedFieldFacts.le_refl⟩
        rw [show boxPoint a b n (t + 1) - boxPoint a b n t = boxWidth a b n by rw [boxPoint_succ]; constructive_ring]
        show _ ≤ boxWidth a b n * _ ∧ boxWidth a b n * _ ≤ _
        constructor <;> constructive_linarith)).2 (b - a) (OrderedFieldFacts.le_of_eq total)
    have c := (near (boxWidth a b n) δ0 (boxWidth_anti C.le (Nat.zero_le n)) 1 (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one)
      (iteratedSum ((List.range (boxCount n)).map g)) fun u => by rw [Semiring.one_mul]; exact size u).2
    rw [← fill, rel, rel, interleaveSum_zero_relabel (fun i : ι => [i]) m, funext rel, Semiring.one_mul] at c
    constructor <;> constructive_linarith

/-- **Fill, in every layer, for a curve.**
    Plain words: multiply any two numbers off a curve's layer aggregates and the answer is the sum of what the layer aggregates hold at every
    shuffle of the two words. There are no corners left over.
    Formal: (entry w)·(entry w') = the sum over interleavings of weight 0, for nonempty words, on constructive reals.
    Settings: one letter each, `opposite_faces_of_curve_fill_rectangle`; two letters and one, three boxes
    (`area_of_product_of_heights_eq_two_boxes` rests on that count).
    Standard terms: the shuffle identity (Ree; Chen); a signature is group-like. -/
theorem yield_product_of_layers_of_curve_equal_sum_over_interleavings (m : ι → ι → ι) (i j : ι) (w w' : List ι) :
    C.layerAggregates.entry (i :: w) * C.layerAggregates.entry (j :: w') = interleaveSum 0 m (i :: w) C.layerAggregates.entry (j :: w') :=
  (C.layerAggregates_interleaves m).entry_mul i j w w'

/-- Recipe: one letter each is `opposite_faces_of_curve_fill_rectangle`. -/
example (i j : ι) : C.layerAggregates.length i * C.layerAggregates.length j = C.layerAggregates.face i j + C.layerAggregates.face j i := by
  have f := C.yield_product_of_layers_of_curve_equal_sum_over_interleavings (fun i _ => i) i j [] []
  simp only [interleaveSum, interleaveAfter] at f
  refine f.trans ?_
  show C.layerAggregates.face i j + C.layerAggregates.face j i + 0 * _ = _
  constructive_ring

end Curve
end CurveFill
end Moves.Layers
