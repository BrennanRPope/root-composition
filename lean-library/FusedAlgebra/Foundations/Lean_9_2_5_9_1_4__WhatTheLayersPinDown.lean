/-
# What layer aggregates pin down (9.2.5.9.1.4)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_4__signature/

  Layer aggregates are totals, one for each order of directions (the signature). Page 9.2.5.9.1 shows two things that these
  totals lose: a step of nothing, and the order of two neighbouring steps along one line. Here is the other half: they
  lose nothing else. Two chains of steps have the same layer aggregates exactly when, with the steps of nothing taken out, one is the
  other with neighbours along one line swapped
  (`yield_equal_layer_aggregates_iff_reordered_along_lines`). A chain that turns at every corner is pinned down step by step
  (`eq_of_same_sums_of_turns`).

  How the proof goes: it finds the first step by hitting the wall. Read the layer aggregates against the first step v₀, so that a
  step's reading is an affine map with slope 1 − c·v i. The first step has slope 0, so it wipes out everything after it
  and the reading is 0. The other chain has the same layer aggregates, so its reading is 0 too, and that is only possible if it
  meets slope 0 before it turns off the line. The step with slope 0 there is v₀. Take it off both chains and go on.

  The steps are in any field where equality can be decided, such as the fractions, with finitely many directions.

  Known mathematics: with products of directions as letters, the iterated-sums signature determines a series up to steps of
  nothing (Diehl, Ebrahimi-Fard and Tapia, 2020, Theorem 3.15, over semirings with cancellation). Here the letters are the
  plain directions only, so the order along a line is lost, and the statement says so. It is a short consequence of known
  algebra: a chain is a product of elements 1 + v of a free algebra, and a derivative twisted by the slopes (Fox, Magnus)
  finds the first factor, as the page shows. The exact statement was not found in print; the case where every step has 1
  along a fixed direction is Lemma B.8 of Toth, Bonnier and Oberhauser (arXiv 2006.07027).
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9_1_4__FillEveryLayer

namespace Moves.Layers

open CircleOp CircleOp.E Lean.Grind LayerAggregates

set_option linter.unusedSectionVars false

/-! ## 1. Swaps along a line, and taking off the first step -/

section Swap
variable {R ι : Type} [CommRing R]

/-- **ReorderedAlongLines**: one chain is the other with neighbouring steps along one line swapped, any number of times.
    Plain words: a run of steps along one straight line may be shuffled; nothing may move past a turn.
    Formal: the smallest equivalence kept by adding a step in front that swaps neighbours u, v with u i · v j = v i · u j.
    Standard terms: equality in a partially commutative monoid (trace theory), here with "parallel" as the independence. -/
inductive ReorderedAlongLines : List (ι → R) → List (ι → R) → Prop
  | nil : ReorderedAlongLines [] []
  | cons (v : ι → R) {l l' : List (ι → R)} : ReorderedAlongLines l l' → ReorderedAlongLines (v :: l) (v :: l')
  | swap (u v : ι → R) (l : List (ι → R)) : (∀ i j, u i * v j = v i * u j) → ReorderedAlongLines (u :: v :: l) (v :: u :: l)
  | trans {l l' l'' : List (ι → R)} : ReorderedAlongLines l l' → ReorderedAlongLines l' l'' → ReorderedAlongLines l l''

/-- No swaps. -/
theorem ReorderedAlongLines.refl : ∀ l : List (ι → R), ReorderedAlongLines l l
  | [] => .nil
  | v :: l => .cons v (refl l)

/-- Swaps can be undone. -/
theorem ReorderedAlongLines.symm {l l' : List (ι → R)} (h : ReorderedAlongLines l l') : ReorderedAlongLines l' l := by
  induction h with
  | nil => exact .nil
  | cons v _ ih => exact .cons v ih
  | swap u v l h => exact .swap v u l fun i j => (h i j).symm
  | trans _ _ h1 h2 => exact .trans h2 h1

/-- The iterated sum at the empty word is 1. -/
theorem iteratedSum_nil (l : List (ι → R)) : iteratedSum l [] = 1 := by cases l <;> rfl

/-- One more step in front: skip it, or use it for the first letter. -/
theorem iteratedSum_cons (v : ι → R) (l : List (ι → R)) (i : ι) (w : List ι) :
    iteratedSum (v :: l) (i :: w) = iteratedSum l (i :: w) + v i * iteratedSum l w := rfl

/-- Swapping neighbours along one line changes no iterated sum. -/
theorem ReorderedAlongLines.iteratedSum_eq {l l' : List (ι → R)} (h : ReorderedAlongLines l l') : ∀ w, iteratedSum l w = iteratedSum l' w := by
  induction h with
  | nil => exact fun _ => rfl
  | cons v _ ih => intro w; match w with | [] => rfl | i :: w => rw [iteratedSum_cons, iteratedSum_cons, ih, ih]
  | swap u v l h =>
    intro w
    match w with
    | [] => rfl
    | [i] => simp only [iteratedSum_cons, iteratedSum_nil]; constructive_ring
    | i :: j :: w =>
      simp only [iteratedSum_cons]
      calc _ = iteratedSum l (i :: j :: w) + v i * iteratedSum l (j :: w) + u i * iteratedSum l (j :: w) + u i * v j * iteratedSum l w := by constructive_ring
        _ = _ := by rw [h]; constructive_ring
  | trans _ _ h1 h2 => intro w; rw [h1, h2]

/-- The same first step can be taken off two chains. -/
theorem iteratedSum_cancel_first {v : ι → R} {l l' : List (ι → R)} (h : ∀ w, iteratedSum (v :: l) w = iteratedSum (v :: l') w) :
    ∀ w, iteratedSum l w = iteratedSum l' w
  | [] => by rw [iteratedSum_nil, iteratedSum_nil]
  | i :: w => by
    have e := h (i :: w)
    rw [iteratedSum_cons, iteratedSum_cons, iteratedSum_cancel_first h w] at e
    calc _ = iteratedSum l (i :: w) + v i * iteratedSum l' w - v i * iteratedSum l' w := by constructive_ring
      _ = _ := by rw [e]; constructive_ring

/-- **readAgainst**: read a chain against a direction.
    Plain words: add up the entries at x, i x, i i x, … with signs, so that each step along i is met with a chosen slope.
    Formal: Σ_{n < M} (−c)ⁿ · (iterated sum at iⁿ x). It depends only on the layer aggregates (`readAgainst_congr`), and one more step in
    front acts on it as an affine map with slope 1 − c·v i (`readAgainst_first_step`).
    Standard terms: evaluating a generating function at −c. -/
def readAgainst (i : ι) (c : R) (l : List (ι → R)) (x : List ι) : Nat → R
  | 0 => 0
  | M + 1 => iteratedSum l x - c * readAgainst i c l (i :: x) M

/-- A word longer than the chain reads 0. -/
theorem readAgainst_eq_zero (i : ι) (c : R) (l : List (ι → R)) : ∀ (M : Nat) (x : List ι), l.length < x.length → readAgainst i c l x M = 0
  | 0, _, _ => rfl
  | M + 1, x, h => by
    show iteratedSum l x - c * readAgainst i c l (i :: x) M = 0
    rw [iteratedSum_of_lt l x h, readAgainst_eq_zero i c l M (i :: x) (Nat.lt_succ_of_lt h)]; constructive_ring

/-- Past the length of the chain, more terms change nothing. -/
theorem readAgainst_stable (i : ι) (c : R) (l : List (ι → R)) : ∀ (M : Nat) (x : List ι), l.length < M + x.length →
    readAgainst i c l x (M + 1) = readAgainst i c l x M
  | 0, x, h => readAgainst_eq_zero i c l 1 x (by rwa [Nat.zero_add] at h)
  | M + 1, x, h => by
    show iteratedSum l x - c * readAgainst i c l (i :: x) (M + 1) = iteratedSum l x - c * readAgainst i c l (i :: x) M
    rw [readAgainst_stable i c l M (i :: x) (by rw [List.length_cons, ← Nat.succ_add_eq_add_succ]; exact h)]

/-- One more step in front, before the terms settle. -/
theorem readAgainst_cons_cons (i : ι) (c : R) (v : ι → R) (l : List (ι → R)) : ∀ (M : Nat) (j : ι) (y : List ι),
    readAgainst i c (v :: l) (j :: y) (M + 1)
      = readAgainst i c l (j :: y) (M + 1) - c * v i * readAgainst i c l (j :: y) M + v j * iteratedSum l y
  | 0, j, y => by
    show iteratedSum l (j :: y) + v j * iteratedSum l y - c * 0 = iteratedSum l (j :: y) - c * 0 - c * v i * 0 + v j * iteratedSum l y
    constructive_ring
  | M + 1, j, y => by
    show iteratedSum l (j :: y) + v j * iteratedSum l y - c * readAgainst i c (v :: l) (i :: j :: y) (M + 1)
      = iteratedSum l (j :: y) - c * readAgainst i c l (i :: j :: y) (M + 1)
        - c * v i * (iteratedSum l (j :: y) - c * readAgainst i c l (i :: j :: y) M) + v j * iteratedSum l y
    rw [readAgainst_cons_cons i c v l M i (j :: y)]; constructive_ring

/-- **A step acts on the reading as y = m·x + b**: slope 1 − c·v i, intercept v j times the rest of the word. -/
theorem readAgainst_first_step (i : ι) (c : R) (v : ι → R) (l : List (ι → R)) {M : Nat} (h : (v :: l).length < M) (j : ι) (y : List ι) :
    readAgainst i c (v :: l) (j :: y) M = (1 - c * v i) * readAgainst i c l (j :: y) M + v j * iteratedSum l y := by
  match M with
  | 0 => exact absurd h (Nat.not_lt_zero _)
  | M + 1 =>
    rw [readAgainst_cons_cons, readAgainst_stable i c l M (j :: y) (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt_succ h) (Nat.le_add_right _ _))]
    constructive_ring

/-- With no word after it, only the slope is left. -/
theorem readAgainst_first_step_nil (i : ι) (c : R) (v : ι → R) (l : List (ι → R)) {M : Nat} (h : (v :: l).length < M) :
    readAgainst i c (v :: l) [] M = (1 - c * v i) * readAgainst i c l [] M := by
  match M with
  | 0 => exact absurd h (Nat.not_lt_zero _)
  | 1 => exact absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | M + 2 =>
    have e : readAgainst i c l [] (M + 2) = readAgainst i c l [] (M + 1) :=
      readAgainst_stable i c l (M + 1) [] (Nat.lt_of_succ_lt_succ h)
    have d : ∀ N, readAgainst i c l [] (N + 1) = 1 - c * readAgainst i c l [i] N := fun N => by
      show iteratedSum l [] - _ = _; rw [iteratedSum_nil]
    show iteratedSum (v :: l) [] - c * readAgainst i c (v :: l) [i] (M + 1) = _
    rw [readAgainst_cons_cons, iteratedSum_nil, iteratedSum_nil]
    calc _ = (1 - c * readAgainst i c l [i] (M + 1)) - c * v i * (1 - c * readAgainst i c l [i] M) := by constructive_ring
      _ = _ := by rw [← d, ← d, e]; constructive_ring

/-- Chains with the same iterated sums read the same. -/
theorem readAgainst_congr (i : ι) (c : R) {l l' : List (ι → R)} (h : ∀ w, iteratedSum l w = iteratedSum l' w) : ∀ (M : Nat) (x : List ι),
    readAgainst i c l x M = readAgainst i c l' x M
  | 0, _ => rfl
  | M + 1, x => by
    show iteratedSum l x - c * readAgainst i c l (i :: x) M = iteratedSum l' x - c * readAgainst i c l' (i :: x) M
    rw [h, readAgainst_congr i c h M]

/-- Two steps along one line: every rectangle they make is the same either way round. -/
def Parallel (u v : ι → R) : Prop := ∀ i j, u i * v j = v i * u j

/-- A step can be brought to the front past steps parallel to it. -/
theorem ReorderedAlongLines.bring_to_front (v : ι → R) (post : List (ι → R)) : ∀ pre : List (ι → R), (∀ u ∈ pre, Parallel u v) →
    ReorderedAlongLines (pre ++ v :: post) (v :: (pre ++ post))
  | [], _ => .refl _
  | u :: pre, h => .trans (.cons u (bring_to_front v post pre fun x hx => h x (List.mem_cons_of_mem _ hx)))
      (.swap u v _ (h u List.mem_cons_self))

end Swap

/-! ## 2. Finding the first step at the wall -/

section Unique
variable {R ι : Type} [Field R]

/-- A factor that is not 0 can be cancelled. -/
theorem eq_zero_of_mul_eq_zero {s x : R} (hs : s ≠ 0) (h : s * x = 0) : x = 0 := by
  calc x = s * s⁻¹ * x := by rw [Field.mul_inv_cancel hs]; constructive_ring
    _ = s⁻¹ * (s * x) := by constructive_ring
    _ = 0 := by rw [h]; constructive_ring

/-- **The biggest box**: a chain whose steps all go somewhere has a word with one letter for each step where its layer aggregates are not 0. -/
theorem exists_top_word : ∀ l : List (ι → R), (∀ v ∈ l, ∃ i, v i ≠ 0) → ∃ y : List ι, y.length = l.length ∧ iteratedSum l y ≠ 0
  | [], _ => ⟨[], rfl, fun h => Field.zero_ne_one h.symm⟩
  | v :: l, h => by
    obtain ⟨i, hi⟩ := h v List.mem_cons_self
    obtain ⟨y, hy, hn⟩ := exists_top_word l fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨i :: y, congrArg (· + 1) hy, fun e => hn (eq_zero_of_mul_eq_zero hi ?_)⟩
    rw [iteratedSum_cons, iteratedSum_of_lt l (i :: y) (by rw [List.length_cons, hy]; exact Nat.lt_succ_self _)] at e
    rw [← e]; constructive_ring

/-- Only the empty chain has the iterated sums of the empty chain. -/
theorem eq_nil_of_same_sums {l' : List (ι → R)} (hl' : ∀ v ∈ l', ∃ i, v i ≠ 0) (h : ∀ w, iteratedSum [] w = iteratedSum l' w) : l' = [] := by
  match l' with
  | [] => rfl
  | v :: r =>
    obtain ⟨y, hy, hn⟩ := exists_top_word _ hl'
    match y with
    | [] => exact absurd hy (Nat.succ_ne_zero _).symm
    | i :: y => exact absurd (h (i :: y)).symm hn

/-- No two neighbouring steps run along one line. -/
def TurnsAtEveryCorner : List (ι → R) → Prop
  | [] => True
  | u :: l => (∀ v ∈ l.head?, ¬ Parallel u v) ∧ TurnsAtEveryCorner l

/-- In a chain that turns at every corner, a run along one line has one step. -/
theorem TurnsAtEveryCorner.pre_eq_nil {v : ι → R} {post : List (ι → R)} : ∀ pre : List (ι → R), TurnsAtEveryCorner (pre ++ v :: post) →
    (∀ u ∈ pre, Parallel u v) → pre = []
  | [], _, _ => rfl
  | u :: pre, h, hp => by
    have n : pre = [] := pre_eq_nil pre h.2 fun x hx => hp x (List.mem_cons_of_mem _ hx)
    subst n
    exact absurd (hp u List.mem_cons_self) (h.1 v rfl)

/-- **On a dial you can divide by, nothing is lost in dial 1's units**: `timesDial` can be undone. With `timesDial_compose`
    (page 9.2.5.9.1), every such dial is dial 1 in other units. -/
theorem timesDial_injective {k u : R} (hu : u * k = 1) {a b : LayerAggregates R ι} (h : timesDial k a = timesDial k b) : a = b := by
  apply LayerAggregates.ext; funext w
  have e : k * a.entry w = k * b.entry w := congrArg (fun r => r.entry w) h
  calc a.entry w = u * k * a.entry w := by rw [hu]; constructive_ring
    _ = u * (k * a.entry w) := by constructive_ring
    _ = u * k * b.entry w := by rw [e]; constructive_ring
    _ = _ := by rw [hu]; constructive_ring

/-- On a dial with an inverse, layer aggregates are equal exactly when all iterated sums are. -/
theorem layerAggregates_eq_iff_same_sums {k u : R} (hu : u * k = 1) (l l' : List (ι → R)) :
    layerAggregatesOfSteps k l = layerAggregatesOfSteps k l' ↔ ∀ w, iteratedSum l w = iteratedSum l' w := by
  have up : ∀ n : Nat, u ^ n * k ^ n = 1 := fun n => by
    rw [← OrderedFieldFacts.mul_pow, hu, OrderedFieldFacts.one_pow]
  constructor
  · intro h w
    match w with
    | [] => rw [iteratedSum_nil, iteratedSum_nil]
    | i :: w =>
      have e := congrArg (fun a => a.entry (i :: w)) h
      simp only [yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum] at e
      calc _ = u ^ w.length * k ^ w.length * iteratedSum l (i :: w) := by rw [up]; constructive_ring
        _ = u ^ w.length * (k ^ w.length * iteratedSum l (i :: w)) := by constructive_ring
        _ = u ^ w.length * k ^ w.length * iteratedSum l' (i :: w) := by rw [e]; constructive_ring
        _ = _ := by rw [up]; constructive_ring
  · intro h
    apply LayerAggregates.ext; funext w
    match w with
    | [] => rw [(layerAggregatesOfSteps k l).empty, (layerAggregatesOfSteps k l').empty]
    | i :: w => rw [yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum, yield_layer_aggregate_of_steps_equal_dial_power_times_iterated_sum, h]

variable [DecidableEq R]

/-- On a list, a test that can be decided holds for all or fails for one that can be named. -/
theorem all_or_exists {β : Type} {p : β → Prop} [DecidablePred p] : ∀ l : List β, (∀ x ∈ l, p x) ∨ ∃ x ∈ l, ¬ p x
  | [] => .inl fun _ h => nomatch h
  | a :: l => by
    by_cases ha : p a
    · rcases all_or_exists (p := p) l with h | ⟨x, hx, hp⟩
      · exact .inl fun x hx => by
          rcases List.mem_cons.mp hx with e | hx
          · rw [e]; exact ha
          · exact h x hx
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, hp⟩
    · exact .inr ⟨a, List.mem_cons_self, ha⟩

/-- **Find the step at the wall.** If a chain reads 0 against v₀, then v₀ is one of its steps, and every step before it runs along
    the same line. A step along the line has slope 1 − c·v i, which is 0 only for v₀ itself, so it can be cancelled and the
    search goes on. A step off the line ends it: the biggest box behind that step would have to be 0. -/
theorem find_step_at_wall (dirs : List ι) (hd : ∀ i, i ∈ dirs) {v₀ : ι → R} {i : ι} {c : R} (hc : c * v₀ i = 1) {M : Nat} :
    ∀ l : List (ι → R), l.length < M → (∀ v ∈ l, ∃ j, v j ≠ 0) → readAgainst i c l [] M = 0 →
    (∀ j y, v₀ i * readAgainst i c l (j :: y) M - v₀ j * readAgainst i c l (i :: y) M = 0) →
    ∃ pre post, l = pre ++ v₀ :: post ∧ ∀ u ∈ pre, Parallel u v₀
  | [], hM, _, h0, _ => by
    match M with
    | 0 => exact absurd hM (Nat.not_lt_zero _)
    | M + 1 =>
      have e : (1 : R) - c * readAgainst i c [] [i] M = 0 := h0
      rw [readAgainst_eq_zero i c [] M [i] (Nat.zero_lt_succ _)] at e
      exact absurd (show (1 : R) = 0 by rw [← e]; constructive_ring) fun h => Field.zero_ne_one h.symm
  | v :: r, hM, hv, h0, h1 => by
    have hr := Nat.lt_of_succ_lt hM
    have hv' : ∀ u ∈ r, ∃ j, u j ≠ 0 := fun u hu => hv u (List.mem_cons_of_mem _ hu)
    rw [readAgainst_first_step_nil i c v r hM] at h0
    have h1 : ∀ j y, (1 - c * v i) * (v₀ i * readAgainst i c r (j :: y) M - v₀ j * readAgainst i c r (i :: y) M)
        + (v₀ i * v j - v₀ j * v i) * iteratedSum r y = 0 := fun j y => by
      rw [← h1 j y, readAgainst_first_step i c v r hM, readAgainst_first_step i c v r hM]; constructive_ring
    rcases all_or_exists (p := fun j => v₀ i * v j - v₀ j * v i = 0) dirs with par | ⟨j, _, hj⟩
    · have along : ∀ j, v j = c * v i * v₀ j := fun j => by
        calc v j = c * v₀ i * v j - c * (v₀ i * v j - v₀ j * v i) := by rw [hc, par j (hd j)]; constructive_ring
          _ = _ := by constructive_ring
      by_cases wall : 1 - c * v i = 0
      · refine ⟨[], r, ?_, fun _ h => nomatch h⟩
        have one : c * v i = 1 := by calc c * v i = 1 - (1 - c * v i) := by constructive_ring
                                      _ = 1 := by rw [wall]; constructive_ring
        rw [show v = v₀ from funext fun j => by rw [along j, one]; constructive_ring]; rfl
      · obtain ⟨pre, post, e, hp⟩ := find_step_at_wall dirs hd hc r hr hv' (eq_zero_of_mul_eq_zero wall h0) fun j y =>
          eq_zero_of_mul_eq_zero wall (by have := h1 j y; rw [par j (hd j)] at this; rw [← this]; constructive_ring)
        refine ⟨v :: pre, post, by rw [e]; rfl, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · intro a b; rw [along a, along b]; constructive_ring
        · exact hp u hu
    · obtain ⟨y, hy, hn⟩ := exists_top_word r hv'
      have long : ∀ j, readAgainst i c r (j :: y) M = 0 := fun j =>
        readAgainst_eq_zero i c r M (j :: y) (by rw [List.length_cons, hy]; exact Nat.lt_succ_self _)
      have := h1 j y
      rw [long, long] at this
      exact absurd (eq_zero_of_mul_eq_zero hj (by rw [← this]; constructive_ring)) hn

/-- Two chains with the same iterated sums: the first step of one is found in the other, and both go on without it. -/
theorem same_sums_find_first (dirs : List ι) (hd : ∀ i, i ∈ dirs) {v₀ : ι → R} {l l' : List (ι → R)} (h₀ : ∃ i, v₀ i ≠ 0)
    (hl' : ∀ v ∈ l', ∃ i, v i ≠ 0) (h : ∀ w, iteratedSum (v₀ :: l) w = iteratedSum l' w) :
    ∃ pre post, l' = pre ++ v₀ :: post ∧ (∀ u ∈ pre, Parallel u v₀) ∧ ∀ w, iteratedSum l w = iteratedSum (pre ++ post) w := by
  obtain ⟨i, hi⟩ := h₀
  have hc : (v₀ i)⁻¹ * v₀ i = 1 := by rw [CommSemiring.mul_comm]; exact Field.mul_inv_cancel hi
  have hM : (v₀ :: l).length < (v₀ :: l).length + l'.length + 1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  have hM' : l'.length < (v₀ :: l).length + l'.length + 1 := Nat.lt_succ_of_le (Nat.le_add_left _ _)
  obtain ⟨pre, post, e, hp⟩ := find_step_at_wall dirs hd hc l' hM' hl'
    (by rw [← readAgainst_congr i _ h, readAgainst_first_step_nil i _ v₀ l hM, hc]; constructive_ring)
    fun j y => by
      rw [← readAgainst_congr i _ h, ← readAgainst_congr i _ h, readAgainst_first_step i _ v₀ l hM, readAgainst_first_step i _ v₀ l hM, hc]
      constructive_ring
  refine ⟨pre, post, e, hp, iteratedSum_cancel_first (v := v₀) fun w => ?_⟩
  rw [h, e]; exact (ReorderedAlongLines.bring_to_front v₀ post pre hp).iteratedSum_eq w

/-- Chains of steps that all go somewhere, with the same iterated sums, differ by swaps along lines. -/
theorem reordered_of_same_sums (dirs : List ι) (hd : ∀ i, i ∈ dirs) : ∀ l l' : List (ι → R), (∀ v ∈ l, ∃ i, v i ≠ 0) → (∀ v ∈ l', ∃ i, v i ≠ 0) →
    (∀ w, iteratedSum l w = iteratedSum l' w) → ReorderedAlongLines l l'
  | [], l', _, hl', h => by rw [eq_nil_of_same_sums hl' h]; exact .nil
  | v :: l, l', hl, hl', h => by
    obtain ⟨pre, post, e, hp, h'⟩ := same_sums_find_first dirs hd (hl v List.mem_cons_self) hl' h
    subst e
    refine .trans (.cons v (reordered_of_same_sums dirs hd l (pre ++ post) (fun u hu => hl u (List.mem_cons_of_mem _ hu)) (fun u hu => hl' u ?_) h'))
      (ReorderedAlongLines.bring_to_front v post pre hp).symm
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append.mpr (.inl hu)
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hu))

/-- **A chain that turns at every corner is pinned down exactly**, step by step. -/
theorem eq_of_same_sums_of_turns (dirs : List ι) (hd : ∀ i, i ∈ dirs) : ∀ l l' : List (ι → R), (∀ v ∈ l, ∃ i, v i ≠ 0) → (∀ v ∈ l', ∃ i, v i ≠ 0) →
    TurnsAtEveryCorner l' → (∀ w, iteratedSum l w = iteratedSum l' w) → l = l'
  | [], l', _, hl', _, h => (eq_nil_of_same_sums hl' h).symm
  | v :: l, l', hl, hl', t, h => by
    obtain ⟨pre, post, e, hp, h'⟩ := same_sums_find_first dirs hd (hl v List.mem_cons_self) hl' h
    subst e
    have n := TurnsAtEveryCorner.pre_eq_nil pre t hp
    subst n
    exact congrArg (v :: ·) (eq_of_same_sums_of_turns dirs hd l post (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      (fun u hu => hl' u (List.mem_cons_of_mem _ hu)) t.2 h')

/-! ## 3. On any dial with an inverse, with steps of nothing allowed -/

/-- Whether a step is more than nothing in some direction. -/
def goesSomewhere (dirs : List ι) (v : ι → R) : Bool := dirs.any fun i => decide (v i ≠ 0)

/-- The chain without its steps of nothing. -/
def nonzeroSteps (dirs : List ι) (l : List (ι → R)) : List (ι → R) := l.filter (goesSomewhere dirs)

/-- Steps of nothing change no iterated sum. -/
theorem iteratedSum_nonzeroSteps (dirs : List ι) (hd : ∀ i, i ∈ dirs) : ∀ (l : List (ι → R)) (w : List ι),
    iteratedSum (nonzeroSteps dirs l) w = iteratedSum l w
  | [], _ => rfl
  | v :: l, w => by
    have ih := iteratedSum_nonzeroSteps dirs hd l
    unfold nonzeroSteps at ih ⊢
    by_cases h : goesSomewhere dirs v = true
    · rw [List.filter_cons_of_pos h]
      match w with
      | [] => rfl
      | i :: w => rw [iteratedSum_cons, iteratedSum_cons, ih, ih]
    · rw [List.filter_cons_of_neg h, ih]
      have z : ∀ i, v i = 0 := fun i => by
        by_cases e : v i = 0
        · exact e
        · exact absurd (List.any_eq_true.mpr ⟨i, hd i, decide_eq_true e⟩) h
      match w with
      | [] => rw [iteratedSum_nil, iteratedSum_nil]
      | i :: w => rw [iteratedSum_cons, z]; constructive_ring

/-- Every step left goes somewhere. -/
theorem nonzeroSteps_ne_zero (dirs : List ι) (l : List (ι → R)) : ∀ v ∈ nonzeroSteps dirs l, ∃ i, v i ≠ 0 := fun v hv => by
  obtain ⟨i, _, h⟩ := List.any_eq_true.mp (List.mem_filter.mp hv).2
  exact ⟨i, of_decide_eq_true h⟩

/-- **What layer aggregates pin down** (working name: pin down).
    Plain words: a chain of steps can be read back from its layer aggregates, except for steps of nothing and the order of neighbouring
    steps along one straight line.
    Formal: on a dial k with an inverse, over a field with decidable equality and finitely many directions, two chains have
    equal layer aggregates exactly when their nonzero steps are `ReorderedAlongLines`.
    Settings: a chain that turns at every corner, exact equality (`eq_of_same_sums_of_turns`); dial 0 is excluded, since
    there the layer aggregates are only the total lengths.
    Standard terms: injectivity of the discrete signature; for curves, the theorem of Hambly and Lyons.
    Was: yield equal layer records iff reordered along lines (renamed Dec 24, 2026, with LayerAggregates). -/
theorem yield_equal_layer_aggregates_iff_reordered_along_lines (dirs : List ι) (hd : ∀ i, i ∈ dirs) {k u : R} (hu : u * k = 1) (l l' : List (ι → R)) :
    layerAggregatesOfSteps k l = layerAggregatesOfSteps k l' ↔ ReorderedAlongLines (nonzeroSteps dirs l) (nonzeroSteps dirs l') := by
  rw [layerAggregates_eq_iff_same_sums hu]
  constructor
  · intro h
    exact reordered_of_same_sums dirs hd _ _ (nonzeroSteps_ne_zero dirs l) (nonzeroSteps_ne_zero dirs l') fun w => by
      rw [iteratedSum_nonzeroSteps dirs hd, iteratedSum_nonzeroSteps dirs hd, h]
  · intro h w
    rw [← iteratedSum_nonzeroSteps dirs hd l, ← iteratedSum_nonzeroSteps dirs hd l', h.iteratedSum_eq]

end Unique
end Moves.Layers
