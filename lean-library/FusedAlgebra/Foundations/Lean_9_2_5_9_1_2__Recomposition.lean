/-
  FusedAlgebra.Foundations.Lean_9_2_5_9_1_2__Recomposition: integrals as recomposed steps (tree 9.2.5.9.1.2)
  ==========================================================================================================

  Companion: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_2__recomposition/README.md.
  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice).

  Taking slopes takes a walk apart into steps. Integrating puts the steps back together. This file asks what the steps
  alone settle, and what they leave open:

    1. on any dial, the walks with given steps are C ∘ₖ (the walk from 0), one for each start C (`isRecomposition_iff`);
       a step at the wall forgets the start, and a place at the wall hides the step;
    2. the start is a step from zero: composed in front of the layer aggregates it turns areas above the start into areas down to
       the axis, and kept beside them it says which walks may be joined (`PlacedAggregates`);
    3. slope and area are one composition read two ways, exactly, step by step (`climbs_by_height_iff_equal_area`);
    4. a direction, a layer or an order that was not kept is free, and the freedom has a shape: one number for each
       unseen step, a closed loop, a cross product;
    5. steps in two directions recompose to a height exactly when the two ways round every cell agree;
    6. as steps shrink, the same statements hold with a remainder of (speed × width)².

  No new move: collapse (page 9.2.5.9), composition of layer aggregates (9.2.5.9.1) and the area by antiderivative (9.2.5.4.14).
  Known mathematics: telescoping and the discrete fundamental theorem, the constant of integration, the discrete
  Poincaré lemma, the kernel of the truncated signature. Ours: one statement on any dial, wall included, and the
  constant of integration read at every layer at once.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9_1_1__CurveAggregates
import FusedAlgebra.Foundations.Lean_0_1_8__Undo

namespace Moves.Layers

open CircleOp CircleOp.E Lean.Grind LayerAggregates

set_option linter.unusedSectionVars false

/-! ## 1. Known steps, on any dial: the start is the only freedom -/

section Dial
variable {R : Type} [CommSemiring R] {k : R} {d g h : Nat → R} {m : Nat}

/-- **IsRecomposition**: the places g are what the steps d recompose to.
    Plain words: start at g 0, compose with each step in turn, and you pass through g 1, g 2, …, g m.
    Formal: d i ∘ₖ g i = g (i + 1) for i < m. Standard terms: g is an antidifference, or discrete antiderivative, of d
    (dial 0); a solution of a first-order linear recurrence (any dial); a running total (SQL). -/
def IsRecomposition (k : R) (d g : Nat → R) (m : Nat) : Prop := ∀ i, i < m → circK k (d i) (g i) = g (i + 1)

/-- **recomposeFrom**: the walk with steps d that starts at C, C ∘ₖ (the aggregate of the first i steps). -/
def recomposeFrom (k : R) (d : Nat → R) (C : R) (i : Nat) : R := circK k C (chain k ((List.range i).map d)).aggregate

theorem recomposeFrom_zero (C : R) : recomposeFrom k d C 0 = C := circK_zero k C

theorem recomposeFrom_isRecomposition (k : R) (d : Nat → R) (C : R) (m : Nat) : IsRecomposition k d (recomposeFrom k d C) m := fun i _ => by
  unfold recomposeFrom
  rw [List.range_succ, List.map_append, Borrowed.aggregate_append]
  show _ = circK k C (circK k (chain k ((List.range i).map d)).aggregate (circK k (d i) 0))
  rw [circK_zero, ← circK_assoc k C, circK_comm k (d i)]

/-- **The walks with given steps are one walk from 0, composed with a start.**
    Plain words: if you know every step, only the start is missing. Each start gives one walk, and it is the walk from 0
    with the start composed in: on dial 0, "plus C"; on dial k, "∘ₖ C".
    Formal: d i ∘ₖ g i = g (i + 1) for all i < m exactly when g i = g 0 ∘ₖ (the aggregate of d 0, …, d (i − 1)) for all i ≤ m. On
    any dial, in any commutative semiring, walls included.
    Collapse (page 9.2.5.9) one way, composing one more step the other.
    Standard terms: the general antiderivative and its constant of integration; the general solution of a first-order
    linear recurrence. -/
theorem isRecomposition_iff : IsRecomposition k d g m ↔ ∀ i, i ≤ m → g i = recomposeFrom k d (g 0) i :=
  ⟨fun r i hi => (yield_end_equal_start_composed_with_aggregate_of_steps (op := circK k) (e := 0) d g i fun j hj =>
      (circK_comm k _ _).trans (r j (Nat.lt_of_lt_of_le hj hi))).symm,
    fun e i hi => by rw [e i (Nat.le_of_lt hi), e (i + 1) hi]; exact recomposeFrom_isRecomposition k d (g 0) m i hi⟩

/-- Same steps, same start, same walk. -/
theorem IsRecomposition.eq_of_start_eq (hg : IsRecomposition k d g m) (hh : IsRecomposition k d h m) (e : g 0 = h 0) :
    ∀ i, i ≤ m → g i = h i := fun i hi => by rw [isRecomposition_iff.mp hg i hi, isRecomposition_iff.mp hh i hi, e]

/-- **Any one known place settles the start**, when the steps up to it compose to something with an undo. -/
theorem IsRecomposition.start_eq_of_place_eq (hg : IsRecomposition k d g m) (hh : IsRecomposition k d h m) {j : Nat} (hj : j ≤ m)
    (undo : InvertibleOnDial k (chain k ((List.range j).map d)).aggregate) (e : g j = h j) : g 0 = h 0 :=
  undo.cancel_right (by rw [← recomposeFrom, ← recomposeFrom, ← isRecomposition_iff.mp hg j hj, ← isRecomposition_iff.mp hh j hj, e])

/-- **A step at the wall forgets the start.** Plain words: a step whose line is flat lands every walk on the same place, so
    from there on all the walks with these steps are one walk, and the places after it say nothing about the start.
    Formal: if 1 + k·(d j) = 0 for some j < m, any two recompositions of d agree at every place after j. -/
theorem IsRecomposition.eq_after_wall (hg : IsRecomposition k d g m) (hh : IsRecomposition k d h m) {j : Nat} (wall : 1 + k * d j = 0) :
    ∀ n, j + 1 + n ≤ m → g (j + 1 + n) = h (j + 1 + n)
  | 0, hj => by
    have w := fun b => (yield_composition_with_absorbing_element_equal_absorbing_element (k := k) (w := d j) wall b).1
    show g (j + 1) = h (j + 1); rw [← hg j hj, ← hh j hj, w, w]
  | n + 1, hn => by
    show g (j + 1 + n + 1) = h (j + 1 + n + 1)
    exact (hg (j + 1 + n) hn).symm.trans ((congrArg _ (eq_after_wall hg hh wall n (Nat.le_of_lt hn))).trans (hh (j + 1 + n) hn))

end Dial

section Ring
variable {R : Type} [CommRing R]

/-- **Round a closed ring of steps**: a walk comes back to its start x exactly when s·(1 + k·x) = 0, with s the steps'
    total. Plain words: on dial 0 the total must be nothing, and then any start will do. On another dial there is one more
    way: stand at the wall, where no step moves you. -/
theorem returns_to_start_iff (k s x : R) : circK k s x = x ↔ s * (1 + k * x) = 0 := by
  have e : circK k s x = x + s * (1 + k * x) := by unfold circK; constructive_ring
  rw [e]
  exact ⟨fun h => by
    calc s * (1 + k * x) = (x + s * (1 + k * x)) - x := by constructive_ring
      _ = 0 := by rw [h]; constructive_ring, fun h => by rw [h]; constructive_ring⟩

end Ring

/-! ## 2. The start is a step from zero -/

section Placed
variable {R ι : Type} [CommSemiring R]

/-- **PlacedAggregates**: a walk's layer aggregates together with the place it starts from.
    Plain words: layer aggregates know how far you went and what area you made, not where you were standing. Keep the start
    beside it and every place on the walk is settled.
    Formal: a place `start : ι → R` and layer aggregates. Standard terms: an arrow of an action groupoid; a definite
    integral with its lower value.
    Was: PlacedRecord, with the field record (renamed Dec 24, 2026, with LayerAggregates). -/
@[ext]
structure PlacedAggregates (R ι : Type) [CommSemiring R] where
  /-- **start**: the place the walk begins, in each direction.
      Plain words: the "plus C", one number for each direction. Formal: ι → R, not worked out from the layer aggregates.
      Standard terms: initial value; constant of integration. -/
  start : ι → R
  /-- **layerAggregates**: what the walk's steps make, layer by layer. -/
  layerAggregates : LayerAggregates R ι

namespace PlacedAggregates

/-- **stop**: where the walk ends, the start plus how far it went. -/
def stop (a : PlacedAggregates R ι) : ι → R := fun i => a.start i + a.layerAggregates.length i

/-- **fromZero**: the start taken as one more step, the first, from zero. Every field is then measured down to the axis. -/
def fromZero (k : R) (a : PlacedAggregates R ι) : LayerAggregates R ι := compose k (step a.start) a.layerAggregates

/-- **join**: one walk after another. It asks one thing: the second starts where the first stops. The second start is then
    already known, so only the first is kept. -/
def join (k : R) (a b : PlacedAggregates R ι) (_meets : b.start = a.stop) : PlacedAggregates R ι := ⟨a.start, compose k a.layerAggregates b.layerAggregates⟩

/-- Lengths from zero are places. -/
theorem length_fromZero (k : R) (a : PlacedAggregates R ι) (i : ι) : (a.fromZero k).length i = a.stop i := length_compose k _ _ i

/-- **Areas from zero reach down to the axis**: the area above the start, and the rectangle under it, start height times
    length across. -/
theorem face_fromZero (k : R) (a : PlacedAggregates R ι) (i j : ι) :
    (a.fromZero k).face i j = a.layerAggregates.face i j + k * (a.start i * a.layerAggregates.length j) := by
  unfold fromZero; rw [face_compose, face_step, AddCommMonoid.zero_add]; rfl

theorem stop_join (k : R) (a b : PlacedAggregates R ι) (meets : b.start = a.stop) : (a.join k b meets).stop = b.stop := funext fun i => by
  show a.start i + (compose k a.layerAggregates b.layerAggregates).length i = b.start i + b.layerAggregates.length i
  rw [length_compose, meets]; unfold stop; constructive_ring

theorem join_assoc (k : R) (a b c : PlacedAggregates R ι) (h : b.start = a.stop) (h' : c.start = b.stop) :
    (a.join k b h).join k c (h'.trans (stop_join k a b h).symm) = a.join k (b.join k c h') h :=
  PlacedAggregates.ext rfl (compose_assoc k _ _ _)

/-- **Joining composes the first walk from zero with the second walk's layer aggregates**: the second start is not composed in
    again. -/
theorem fromZero_join (k : R) (a b : PlacedAggregates R ι) (meets : b.start = a.stop) :
    (a.join k b meets).fromZero k = compose k (a.fromZero k) b.layerAggregates := (compose_assoc k _ _ _).symm

/-- Composing both walks from zero counts the second start twice: the end overshoots by exactly that start. -/
theorem length_compose_fromZero (k : R) (a b : PlacedAggregates R ι) (meets : b.start = a.stop) (i : ι) :
    (compose k (a.fromZero k) (b.fromZero k)).length i = (a.join k b meets).stop i + b.start i := by
  rw [length_compose, length_fromZero, length_fromZero, stop_join, meets, AddCommMonoid.add_comm]

end PlacedAggregates

/-- **Once composed in, the start can't be read back.** With one direction, starting at u and stepping v leaves the same
    layer aggregates as starting at v and stepping u. So the start is kept beside them, not inside them. -/
theorem fromZero_forgets_start (k u v : R) :
    (PlacedAggregates.mk (fun _ : Unit => u) (step fun _ => v)).fromZero k = (PlacedAggregates.mk (fun _ : Unit => v) (step fun _ => u)).fromZero k :=
  (steps_commute_iff k (fun _ => u) (fun _ => v)).mpr fun _ _ => by constructive_ring

end Placed

/-! ## 3. Slope and area, read off one composition -/

section Link
variable {R ι : Type} [CommRing R]

/-- The placed layer aggregates of the walk through the corners P 0, …, P m. -/
def placedThroughCorners (k : R) (P : Nat → ι → R) (m : Nat) : PlacedAggregates R ι := ⟨P 0, layerAggregatesThroughCorners k P m⟩

/-- **History known**: the start and the layer aggregates give back every place. -/
theorem stop_placedThroughCorners (k : R) (P : Nat → ι → R) (m : Nat) : (placedThroughCorners k P m).stop = P m := funext fun i => by
  show P 0 i + (layerAggregatesThroughCorners k P m).length i = P m i
  rw [length_layerAggregatesThroughCorners]; constructive_ring

/-- **One more step adds one rectangle, from the axis up to the walk**: the step across times the height there. The slope of
    the area is the height, exactly, with no limit. -/
theorem area_from_zero_grows_by_height (k : R) (P : Nat → ι → R) (i x : ι) (m : Nat) :
    ((placedThroughCorners k P (m + 1)).fromZero k).face i x
      = ((placedThroughCorners k P m).fromZero k).face i x + k * (P m i * (P (m + 1) x - P m x)) := by
  have s := congrFun (stop_placedThroughCorners k P m) i
  have j : (placedThroughCorners k P (m + 1)).fromZero k
      = compose k ((placedThroughCorners k P m).fromZero k) (step fun i => P (m + 1) i - P m i) := by
    unfold placedThroughCorners PlacedAggregates.fromZero; rw [layerAggregatesThroughCorners_succ, compose_assoc]
  rw [j, face_compose, face_step, PlacedAggregates.length_fromZero, s, AddCommMonoid.add_zero]; rfl

/-- **Slope and area are one composition read two ways** (the finite fundamental theorem, both halves in one statement).
    Plain words: let direction y climb, at every step, by the height in direction i times the step along x. Then its climb is
    the area under i, down to the axis. And if its climb is that area at every place, it climbs by the height at every step.
    Formal: on dial k, for all t < m, y's step is k·(P t i)·(x's step), exactly when for all n ≤ m, P n y − P 0 y is the
    face i x of the first n steps composed from zero.
    Shape: each step adds one rectangle; y counts the rectangles.
    So integrating is composing, slope is its last step, and all that the area leaves open is where y starts.
    Standard terms: the discrete fundamental theorem of calculus. -/
theorem climbs_by_height_iff_equal_area (k : R) (P : Nat → ι → R) (i x y : ι) (m : Nat) :
    (∀ t, t < m → P (t + 1) y - P t y = k * (P t i * (P (t + 1) x - P t x))) ↔
      ∀ n, n ≤ m → P n y - P 0 y = ((placedThroughCorners k P n).fromZero k).face i x := by
  constructor
  · intro h n
    induction n with
    | zero =>
      intro _
      rw [PlacedAggregates.face_fromZero]
      show P 0 y - P 0 y = 0 + k * (P 0 i * 0); constructive_ring
    | succ n ih =>
      intro hn
      rw [area_from_zero_grows_by_height, ← ih (Nat.le_of_lt hn), ← h n hn]; constructive_ring
  · intro h t ht
    have a := h (t + 1) ht
    rw [area_from_zero_grows_by_height, ← h t (Nat.le_of_lt ht)] at a
    calc P (t + 1) y - P t y = (P (t + 1) y - P 0 y) - (P t y - P 0 y) := by constructive_ring
      _ = _ := by rw [a]; constructive_ring

/-! ## 4. What was not kept -/

/-- **addDirection**: a walk given one more direction, `none`, with its own start and steps. -/
def addDirection (P : Nat → ι → R) (C : R) (s : Nat → R) : Nat → Option ι → R
  | t, none => C + rsum s t
  | t, some i => P t i

theorem cutSum_map {κ : Type} (e : ι → κ) (a b : List κ → R) : ∀ w : List ι,
    cutSum (fun u => a (u.map e)) (fun u => b (u.map e)) w = cutSum a b (w.map e)
  | [] => rfl
  | i :: w => congrArg (a [] * b (e i :: w.map e) + ·) (cutSum_map e (fun u => a (e i :: u)) b w)

/-- **A direction nobody kept is free, step by step.** Plain words: give the walk any new direction at all, any start,
    any steps. Every length, area and volume of the old directions stays as it was, so the old aggregates can't tell which it
    was: one unknown for the start and one for each step.
    Formal: entries at words in the old letters do not change. With a rule for the steps, such as "climb by the height"
    (`area_as_new_direction`), only the start is left. -/
theorem entry_addDirection (k : R) (P : Nat → ι → R) (C : R) (s : Nat → R) : ∀ (m : Nat) (w : List ι),
    (layerAggregatesThroughCorners k (addDirection P C s) m).entry (w.map some) = (layerAggregatesThroughCorners k P m).entry w
  | 0, _ => rfl
  | m + 1, w => by
    have ih := funext fun u => entry_addDirection k P C s m u
    have st : (fun u : List ι => (step fun i => addDirection P C s (m + 1) i - addDirection P C s m i).entry (u.map some))
        = (step fun i => P (m + 1) i - P m i).entry := funext fun u => by
      match u with | [] => rfl | [_] => rfl | _ :: _ :: _ => rfl
    rw [layerAggregatesThroughCorners_succ, layerAggregatesThroughCorners_succ]
    show _ + (step _).entry (w.map some) + k * cutSum _ _ (w.map some) = _ + _ + k * cutSum _ _ w
    rw [← cutSum_map, ih, st, congrFun ih w, congrFun st w]

/-- **An area is a place in a new direction.** Give the walk a new direction that climbs by the height i at every step along
    x. Its place is C plus the area so far, for every C: known steps, unknown start. -/
theorem area_as_new_direction (k : R) (P : Nat → ι → R) (i x : ι) (C : R) (m : Nat) :
    addDirection P C (fun t => k * (P t i * (P (t + 1) x - P t x))) m none = C + ((placedThroughCorners k P m).fromZero k).face i x := by
  let s := fun t => k * (P t i * (P (t + 1) x - P t x))
  induction m with
  | zero =>
    rw [PlacedAggregates.face_fromZero]
    show C + 0 = C + (0 + k * (P 0 i * 0)); constructive_ring
  | succ m ih =>
    have ih' : C + rsum s m = _ := ih
    rw [area_from_zero_grows_by_height]
    show C + (rsum s m + s m) = _
    rw [← AddCommMonoid.add_assoc, ih', AddCommMonoid.add_assoc]

/-- **Plus C, at every layer.** Plain words: suppose two walks agree in every layer you kept, up to layer n. Then one is
    the other composed with something that has nothing in those layers. For n = 1, same lengths, the something is a closed
    loop: it goes nowhere, and it can hold area.
    Formal: a and b agree on words of at most n letters exactly when b = a ∘ₖ z with z zero on them. -/
theorem agree_up_to_layer_iff (k : R) (a b : LayerAggregates R ι) (n : Nat) :
    (∀ w, w.length ≤ n → a.entry w = b.entry w) ↔ ∃ z : LayerAggregates R ι, (∀ w, w.length ≤ n → z.entry w = 0) ∧ b = compose k a z := by
  constructor
  · intro h
    refine ⟨compose k (a.undo k) b, fun w hw => ?_, by rw [← compose_assoc, compose_undo, rest_compose]⟩
    have c := cutSum_congr_right (a.undo k).entry w fun u hu => (h u (Nat.le_trans hu hw)).symm
    show (a.undo k).entry w + b.entry w + k * cutSum (a.undo k).entry b.entry w = 0
    rw [c, ← h w hw]; exact congrArg (fun r => r.entry w) (undo_compose k a)
  · rintro ⟨z, hz, rfl⟩ w hw
    have c := cutSum_congr_right a.entry w fun u hu => hz u (Nat.le_trans hu hw)
    show _ = a.entry w + z.entry w + k * cutSum a.entry z.entry w
    rw [c, cutSum_zero_right, hz w hw]; constructive_ring

/-- **The first layer not kept is known up to a plain sum**: there z only adds, on any dial, with no cross term. -/
theorem first_layer_not_kept (k : R) (a z : LayerAggregates R ι) (n : Nat) (hz : ∀ w, w.length ≤ n → z.entry w = 0)
    (w : List ι) (hw : w.length = n + 1) : (compose k a z).entry w = a.entry w + z.entry w := by
  have c := cutSum_congr_shorter a w fun u hu => hz u (Nat.le_of_lt_succ (Nat.lt_of_lt_of_eq hu hw))
  show a.entry w + z.entry w + k * cutSum a.entry z.entry w = _
  rw [c, cutSum_zero_right]; constructive_ring

variable [DecidableEq ι]

/-- c along direction i, nothing along the others. -/
def along (i : ι) (c : R) : ι → R := fun m => if m = i then c else 0

/-- Round a rectangle, c by 1, and back to where it began. -/
def rectangleLoop (i j : ι) (c : R) : List (ι → R) := [along i c, along j 1, along i (-c), along j (-1)]

/-- **Every area is possible when only lengths were kept.** Put a loop on the end of a walk: it stops at the same place,
    and its area in i, j has changed by k·c, for any c you like. -/
theorem lengths_leave_area_free (k : R) (l : List (ι → R)) {i j : ι} (hij : i ≠ j) (c : R) :
    (∀ n, (layerAggregatesOfSteps k (l ++ rectangleLoop i j c)).length n = (layerAggregatesOfSteps k l).length n) ∧
      (layerAggregatesOfSteps k (l ++ rectangleLoop i j c)).face i j = (layerAggregatesOfSteps k l).face i j + k * c := by
  have neg : ∀ (i n : ι) (c : R), along i (-c) n = -along i c n := fun i n c => by
    unfold along; by_cases h : n = i
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]; constructive_ring
  have on : ∀ (i : ι) (c : R), along i c i = c := fun i c => ite_eq_left rfl
  have off : ∀ {i j : ι} (c : R), j ≠ i → along i c j = 0 := fun c h => ite_eq_right h
  have len : ∀ n, (layerAggregatesOfSteps k (rectangleLoop i j c)).length n = 0 := fun n => by
    simp only [rectangleLoop, layerAggregatesOfSteps_cons, length_compose]
    show along i c n + (along j 1 n + (along i (-c) n + (along j (-1) n + 0))) = 0
    rw [neg, neg]; constructive_ring
  refine ⟨fun n => by rw [layerAggregatesOfSteps_append, length_compose, len, AddCommMonoid.add_zero], ?_⟩
  rw [layerAggregatesOfSteps_append, face_compose, len]
  have f : (layerAggregatesOfSteps k (rectangleLoop i j c)).face i j = k * c := by
    simp only [rectangleLoop, layerAggregatesOfSteps_cons, face_compose, length_compose, face_step]
    show 0 + (0 + (0 + (0 + 0 + k * (along j (-1) i * 0)) + k * (along i (-c) i * (along j (-1) j + 0)))
      + k * (along j 1 i * (along i (-c) j + (along j (-1) j + 0)))) + k * (along i c i * (along j 1 j + (along i (-c) j + (along j (-1) j + 0)))) = k * c
    simp only [on]
    rw [off (i := j) (j := i) 1 hij, off (i := i) (j := j) (-c) (Ne.symm hij)]; constructive_ring
  rw [f]; constructive_ring

omit [DecidableEq ι] in
/-- **Known steps in an unknown order**: swap two neighbouring steps and the walk stops at the same place, while its area
    moves by k times the cross product of the two. So the order is a second unknown, unless every pair of steps lies along
    one line. Read off turn (page 9.2.5.9.1). -/
theorem swap_neighbouring_steps (k : R) (l l' : List (ι → R)) (u v : ι → R) (i j : ι) :
    (layerAggregatesOfSteps k (l ++ u :: v :: l')).length i = (layerAggregatesOfSteps k (l ++ v :: u :: l')).length i ∧
      (layerAggregatesOfSteps k (l ++ u :: v :: l')).face i j - (layerAggregatesOfSteps k (l ++ v :: u :: l')).face i j = k * Moves.Borrowed.cross (u i, u j) (v i, v j) := by
  have t := yield_commutator_of_layer_aggregates_equal_cross_product_of_lengths k (step u) (step v) i j
  simp only [layerAggregatesOfSteps_append, layerAggregatesOfSteps_cons, face_compose, length_compose] at t ⊢
  refine ⟨by constructive_ring, ?_⟩
  refine Eq.trans ?_ t
  constructive_ring

end Link

/-! ## 5. Steps in two directions -/

section Grid
variable {R : Type} [CommSemiring R] {k : R} {a b g h : Nat → Nat → R}

/-- **IsHeight**: g is a height over the grid whose steps are a, to the right, and b, up. Standard terms: a potential. -/
def IsHeight (k : R) (a b g : Nat → Nat → R) : Prop :=
  (∀ x y, circK k (a x y) (g x y) = g (x + 1) y) ∧ ∀ x y, circK k (b x y) (g x y) = g x (y + 1)

/-- **ClosesRoundEveryCell**: right then up composes to the same as up then right. Standard terms: curl-free; a closed
    1-form; mixed differences that agree. -/
def ClosesRoundEveryCell (k : R) (a b : Nat → Nat → R) : Prop :=
  ∀ x y, circK k (b (x + 1) y) (a x y) = circK k (a x (y + 1)) (b x y)

/-- **Steps that agree round every cell recompose to a height, from every start.** Plain words: walk along the bottom, then
    up. If the two ways round each cell agree, so do any two ways to the same place.
    Formal: the height with start C is C ∘ₖ (right steps along the bottom) ∘ₖ (up steps). On any dial, walls included.
    Standard terms: the discrete Poincaré lemma on a grid with no holes. -/
theorem exists_height_from_every_start (c : ClosesRoundEveryCell k a b) (C : R) : ∃ g, IsHeight k a b g ∧ g 0 0 = C := by
  let g : Nat → Nat → R := fun x y => recomposeFrom k (b x) (recomposeFrom k (fun x => a x 0) C x) y
  have up : ∀ x y, circK k (b x y) (g x y) = g x (y + 1) := fun x y =>
    recomposeFrom_isRecomposition k (b x) _ (y + 1) y (Nat.lt_succ_self y)
  have right : ∀ x y, circK k (a x y) (g x y) = g (x + 1) y := fun x y => by
    induction y with
    | zero =>
      show circK k (a x 0) (recomposeFrom k _ _ 0) = recomposeFrom k _ _ 0
      rw [recomposeFrom_zero, recomposeFrom_zero]
      exact recomposeFrom_isRecomposition k (fun x => a x 0) C (x + 1) x (Nat.lt_succ_self x)
    | succ y ih => rw [← up, ← circK_assoc, ← c, circK_assoc, ih, up]
  exact ⟨g, ⟨right, up⟩, by show recomposeFrom k _ (recomposeFrom k _ C 0) 0 = C; rw [recomposeFrom_zero, recomposeFrom_zero]⟩

/-- **The start is again the only freedom.** -/
theorem IsHeight.eq_of_start_eq (hg : IsHeight k a b g) (hh : IsHeight k a b h) (e : g 0 0 = h 0 0) (x y : Nat) : g x y = h x y := by
  have bottom := IsRecomposition.eq_of_start_eq (d := fun x => a x 0) (g := fun x => g x 0) (h := fun x => h x 0) (m := x)
    (fun i _ => hg.1 i 0) (fun i _ => hh.1 i 0) e x (Nat.le_refl x)
  exact IsRecomposition.eq_of_start_eq (d := b x) (g := g x) (h := h x) (m := y) (fun i _ => hg.2 x i) (fun i _ => hh.2 x i)
    bottom y (Nat.le_refl y)

/-- **If a height exists, the two ways round a cell agree**, wherever the height has an undo. At the wall they need not: a
    place at the wall takes any step. -/
theorem IsHeight.closes_round_cell (hg : IsHeight k a b g) (x y : Nat) (undo : InvertibleOnDial k (g x y)) :
    circK k (b (x + 1) y) (a x y) = circK k (a x (y + 1)) (b x y) :=
  undo.cancel_right (by rw [circK_assoc, circK_assoc, hg.1, hg.2, hg.2, hg.1])

/-- **A place at the wall hides the steps.** The height that sits at the wall fits any steps at all, agreeing or not, since
    the wall takes every step and stays put. So places say what the steps were only off the wall, where the step is
    `differenceOnDial` and nothing else (`eq_differenceOnDial_of_comp_eq`, page 0.1.8). -/
theorem isHeight_at_wall {w : R} (wall : 1 + k * w = 0) (a b : Nat → Nat → R) : IsHeight k a b fun _ _ => w :=
  have stay := fun x => (yield_composition_with_absorbing_element_equal_absorbing_element (k := k) (w := w) wall x).2
  ⟨fun _ _ => stay _, fun _ _ => stay _⟩

end Grid

/-! ## 6. As the steps shrink -/

section Shrink
open Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.BracketConstructiveReals
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]
  [DecidableLE α] [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

namespace Curve
variable {a b : α} (C : Curve ι a b)

/-- A curve's layer aggregates with the curve's own start beside it. -/
def placed : PlacedAggregates (BracketConstructiveReal α) ι := ⟨fun i => BracketConstructiveReal.ofQ (C.place i a), C.layerAggregates⟩

/-- **History known, on a curve**: the start and the layer aggregates give back the end, exactly. Read on the stretch from a to t it
    gives back every place. -/
theorem stop_placed (i : ι) : C.placed.stop i = BracketConstructiveReal.ofQ (C.place i b) := by
  show BracketConstructiveReal.ofQ (C.place i a) + C.layerAggregates.length i = _
  rw [length_layerAggregates, ← BracketConstructiveReal.ofQ_add]
  exact congrArg _ (by constructive_ring)

/-- **The area under a curve is one field of the layer aggregates composed from zero**: the start height is no longer a separate
    term. -/
theorem area_under_equal_face_from_zero {x : ι} (hx : ∀ t, C.place x t = t) (i : ι) {L : α} (hL : 0 ≤ L)
    (hf : SlopeBound (C.place i) a b L) :
    BracketConstructiveReal.mk (areaUnder (C.place i) a b L C.le hL hf) = (C.placed.fromZero 1).face i x := by
  rw [area_under_equal_face C hx i hL hf, PlacedAggregates.face_fromZero]
  show _ = C.layerAggregates.face i x + 1 * (BracketConstructiveReal.ofQ (C.place i a) * C.layerAggregates.length x)
  rw [length_layerAggregates, hx, hx, BracketConstructiveReal.ofQ_mul]; constructive_ring

/-- **The slope of the area closes on the height.** Over a window from s to t, the area from zero grows by the height at s
    times the step along j, and a remainder of at most (speed × width)². The finite statement
    (`area_from_zero_grows_by_height`) has no remainder; here it shrinks one power faster than the window. -/
theorem area_from_zero_grows_by_height_over_window {s t : α} (h1 : a ≤ s) (h2 : s ≤ t) (h3 : t ≤ b) (i j : ι) :
    ∃ E : Bracket α, ((C.part OrderedFieldFacts.le_refl (OrderedFieldFacts.le_trans h1 h2) h3).placed.fromZero 1).face i j
        = ((C.part OrderedFieldFacts.le_refl h1 (OrderedFieldFacts.le_trans h2 h3)).placed.fromZero 1).face i j
          + BracketConstructiveReal.ofQ (C.place i s * (C.place j t - C.place j s)) + BracketConstructiveReal.mk E ∧
      ofRat (-((C.speed * (t - s)) * (C.speed * (t - s)))) ≤ E ∧ E ≤ ofRat ((C.speed * (t - s)) * (C.speed * (t - s))) := by
  obtain ⟨E, e, l, u⟩ := C.growth_of_face_over_window h1 h2 h3 i j
  refine ⟨E, ?_, l, u⟩
  rw [PlacedAggregates.face_fromZero, PlacedAggregates.face_fromZero]
  show (C.part _ _ _).layerAggregates.face i j + 1 * (BracketConstructiveReal.ofQ (C.place i a) * (C.part _ _ _).layerAggregates.length j)
    = (C.part _ _ _).layerAggregates.face i j + 1 * (BracketConstructiveReal.ofQ (C.place i a) * (C.part _ _ _).layerAggregates.length j) + _ + _
  rw [e, length_layerAggregates, length_layerAggregates]
  show _ + _ + _ + 1 * (BracketConstructiveReal.ofQ (C.place i a) * BracketConstructiveReal.ofQ (C.place j t - C.place j a))
    = _ + 1 * (BracketConstructiveReal.ofQ (C.place i a) * BracketConstructiveReal.ofQ (C.place j s - C.place j a)) + _ + _
  simp only [BracketConstructiveReal.ofQ_mul, BracketConstructiveReal.ofQ_sub]; constructive_ring

end Curve

/-- **Same slopes, and only the start is left.** Plain words: if F and G both climb like f, up to a square of the step, they
    climb by the same amount: they differ by where they started.
    Formal: with |F y − F x − f x·(y − x)| ≤ M·(y − x)² and the same for G on [a, b], F b − F a = G b − G a. Nothing is asked of f.
    Shape: one staircase under f stands close to both climbs (`leftSum_near_rise`), and finer stairs leave no room between them.
    Standard terms: two antiderivatives differ by a constant. -/
theorem climbs_equal_of_same_slope {f F G : α → α} {a b M : α} (hab : a ≤ b)
    (hF : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      F y - F x - f x * (y - x) ≤ M * (y - x) * (y - x) ∧ -(M * (y - x) * (y - x)) ≤ F y - F x - f x * (y - x))
    (hG : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      G y - G x - f x * (y - x) ≤ M * (y - x) * (y - x) ∧ -(M * (y - x) * (y - x)) ≤ G y - G x - f x * (y - x)) :
    F b - F a = G b - G a := by
  have room : ∀ {A B : α}, (∀ n, A - B ≤ 2 * (M * (b - a)) * boxWidth a b n) → A ≤ B := fun {A B} h => by
    rcases OrderedFieldFacts.le_total (a := A) (b := B) with c | c
    · exact c
    by_cases d : A ≤ B
    · exact d
    have pos : 0 < (A - B) / 2 := by have := OrderedFieldFacts.lt_of_not_le d; constructive_linarith
    obtain ⟨n, hn⟩ := halving_to_zero (fun j => 2 * (M * (b - a)) * boxWidth a b j)
      (fun j => by simp only [boxWidth]; (first | constructive_ring | constructive_linarith)) _ pos
    have := h n
    constructive_linarith
  have near := AreaLog.leftSum_near_rise hab hF
  have near' := AreaLog.leftSum_near_rise hab hG
  exact Std.le_antisymm (room fun n => by have := (near n).1; have := (near' n).2; constructive_linarith)
    (room fun n => by have := (near n).2; have := (near' n).1; constructive_linarith)

end Shrink

/-! ## 7. Examples -/

section Examples

-- History known: heights 3, 5, 4, 8 have steps 2, −1, 4; from start 3 they come back, from start 0 they come back 3 lower.
example : (List.range 4).map (recomposeFrom (0 : Int) (fun i => [2, -1, 4].getD i 0) 3) = [3, 5, 4, 8] := by decide
example : (List.range 4).map (recomposeFrom (0 : Int) (fun i => [2, -1, 4].getD i 0) 0) = [0, 2, 1, 5] := by decide

-- Dial 1, where −1 is the wall: steps 1, −1, 2. Starts 0 and 5 take different places, then the wall step joins them.
example : (List.range 4).map (recomposeFrom (1 : Int) (fun i => [1, -1, 2].getD i 0) 0) = [0, 1, -1, -1] ∧
    (List.range 4).map (recomposeFrom (1 : Int) (fun i => [1, -1, 2].getD i 0) 5) = [5, 11, -1, -1] := by decide

-- A closed ring of steps with total 3: no start on dial 0 comes back, and on dial 1 only the wall does.
example : circK (0 : Int) 3 7 ≠ 7 ∧ circK (1 : Int) 3 (-1) = -1 := by decide

end Examples

end Moves.Layers
