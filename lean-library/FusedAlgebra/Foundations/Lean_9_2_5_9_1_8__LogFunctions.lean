/-
# Functions on the log of steps: compaction, partitions, snapshots (9.2.5.9.1.8)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_8__log-functions/

  The log is the list of steps in the order they were taken, an undo being one more entry (page 9.2.5.9.1.5). Distributed
  systems keep such logs too, with a well-tried set of operations on them. Most are here already: appending is Lean's `++`,
  reading from an offset is `List.drop`, replaying is `fullStructure` or the layer aggregates. One was missing:

    compaction      shorten the log without changing any total        `compactLog`

  This file defines it from two pieces that exist (leave out what a test rejects; cancel a letter against its undo,
  `CircleOp.reduceWord`) and proves

    it changes no layer aggregate, on any dial                        `layerAggregatesOfSignedSteps_compactLog`
    it only takes entries out, and never moves one                    `compactLog_sublist`
    the old part can be compacted first, and appending goes on        `compactLog_append`
    a log of steps taken can't be shorter than its nonzero steps      `length_le_of_equal_layer_aggregates`
    with no three tips on a line, nothing shorter has the same        `yield_equal_layer_aggregates_iff_equal_compacted_logs`,
    totals, and logs with equal totals compact to the same log        `length_compactLog_le_of_equal_layer_aggregates`

  Three facts about the operations that were there: the totals after a snapshot are composed on (`layerAggregatesOfSignedSteps_append`),
  the undo of an earlier snapshot leaves the window after it (`undo_compose_layerAggregatesOfSignedSteps_append`), and the totals
  of one partition stand in the whole log's, at the words in its own directions (`entry_layerAggregatesOfSignedSteps_filter`).

  Known mathematics: reduced words in a free group; the degree of a product of elements 1 + v; projection of a series in
  letters that don't commute onto some of its letters. Every name here is provisional. Core Lean 4 only: no `sorry`, no
  choice, no real numbers.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9_1_6__UndoneSteps
import FusedAlgebra.Foundations.Lean_0_1_9__Aggregate

namespace Moves.Layers

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. Snapshots: resume from one, and read a window from two -/

section Snapshots
variable {R ι : Type} [CommRing R]

/-- **Resume from a snapshot**: the totals of a log are those of its front, composed with those of the later entries.
    Plain words: keep the totals so far, and only the new entries have to be replayed.
    Formal: L(l ++ l') = L(l) ∘ₖ L(l') for the layer aggregates L on dial k.
    Standard terms: restore a state store from a checkpoint, then replay the rest of the log (stream processing); a
    homomorphism from lists under appending (algebra). -/
theorem layerAggregatesOfSignedSteps_append (k : R) (l l' : List (SignedStep R ι)) :
    layerAggregatesOfSignedSteps k (l ++ l')
      = LayerAggregates.compose k (layerAggregatesOfSignedSteps k l) (layerAggregatesOfSignedSteps k l') := by
  unfold layerAggregatesOfSignedSteps; rw [List.map_append]
  exact foldr_append_of_assoc (LayerAggregates.compose k) LayerAggregates.rest (LayerAggregates.compose_assoc k)
    (LayerAggregates.rest_compose k) _ _

/-- **A window from two snapshots**: undo the earlier snapshot's totals, compose with the later one's, and what is left are the
    totals of the entries in between.
    Plain words: no entry has to be replayed to know what happened between two moments.
    Formal: undo(L(l)) ∘ₖ L(l ++ l') = L(l'). For numbers on a dial this is `CircleOp.differenceOnDial_chain_cons`.
    Standard terms: the subtractor of a windowed aggregation (stream processing); an inverse transition function (SQL). -/
theorem undo_compose_layerAggregatesOfSignedSteps_append (k : R) (l l' : List (SignedStep R ι)) :
    LayerAggregates.compose k ((layerAggregatesOfSignedSteps k l).undo k) (layerAggregatesOfSignedSteps k (l ++ l'))
      = layerAggregatesOfSignedSteps k l' := by
  rw [layerAggregatesOfSignedSteps_append, ← LayerAggregates.compose_assoc, undo_compose, LayerAggregates.rest_compose]

end Snapshots

/-! ## 2. Leaving entries out: one partition, or the steps of nothing -/

section LeavingOut
variable {R ι : Type} [CommRing R]

/-- **AgreeOnDirections**: two sets of layer aggregates that hold the same at every word written in the directions K.
    Plain words: look only at some of the directions, and you can't tell the two apart.
    Formal: a.entry w = b.entry w for every word w whose letters all satisfy K.
    Standard terms: equal after setting the other letters to 0 (algebra); equal projections (geometry, SQL). -/
def AgreeOnDirections (K : ι → Prop) (a b : LayerAggregates R ι) : Prop := ∀ w : List ι, (∀ i ∈ w, K i) → a.entry w = b.entry w

/-- Composing keeps the agreement. -/
theorem AgreeOnDirections.compose {K : ι → Prop} (k : R) {a b a' b' : LayerAggregates R ι} (h : AgreeOnDirections K a b)
    (h' : AgreeOnDirections K a' b') : AgreeOnDirections K (LayerAggregates.compose k a a') (LayerAggregates.compose k b b') := by
  intro w hw
  have c : cutSum a.entry a'.entry w = cutSum b.entry b'.entry w :=
    cutSum_congr_cuts (b := a'.entry) (b' := b'.entry) w a.entry b.entry fun u v e => by
      rw [h u fun i hi => hw i (by rw [← e]; exact List.mem_append.mpr (.inl hi)),
        h' v fun i hi => hw i (by rw [← e]; exact List.mem_append.mpr (.inr hi))]
  show a.entry w + a'.entry w + k * cutSum a.entry a'.entry w = b.entry w + b'.entry w + k * cutSum b.entry b'.entry w
  rw [h w hw, h' w hw, c]

/-- Undoing keeps the agreement: a⁻¹ = a⁻¹ ∘ b ∘ b⁻¹, which agrees with a⁻¹ ∘ a ∘ b⁻¹ = b⁻¹. -/
theorem AgreeOnDirections.undo {K : ι → Prop} (k : R) {a b : LayerAggregates R ι} (h : AgreeOnDirections K a b) :
    AgreeOnDirections K (a.undo k) (b.undo k) := by
  have x : LayerAggregates.compose k (a.undo k) (LayerAggregates.compose k a (b.undo k)) = b.undo k := by
    rw [← LayerAggregates.compose_assoc, undo_compose, LayerAggregates.rest_compose]
  have y : LayerAggregates.compose k (a.undo k) (LayerAggregates.compose k b (b.undo k)) = a.undo k := by
    rw [compose_undo, compose_rest]
  have same : ∀ c : LayerAggregates R ι, AgreeOnDirections K c c := fun _ _ _ => rfl
  have e := (same (a.undo k)).compose k (h.compose k (same (b.undo k)))
  rw [x, y] at e
  exact fun w hw => (e w hw).symm

/-- The undo of rest is rest. -/
theorem undo_rest (k : R) : (LayerAggregates.rest : LayerAggregates R ι).undo k = LayerAggregates.rest :=
  (LayerAggregates.rest_compose k _).symm.trans (compose_undo k _)

/-- **Entries that never move in the directions K can be left out**, as far as words in those directions can tell. One argument for both
    uses below. -/
theorem agreeOnDirections_filter (K : ι → Prop) (k : R) (p : SignedStep R ι → Bool) : ∀ l : List (SignedStep R ι),
    (∀ s ∈ l, p s = false → ∀ i, K i → s.2 i = 0) →
    AgreeOnDirections K (layerAggregatesOfSignedSteps k (l.filter p)) (layerAggregatesOfSignedSteps k l)
  | [], _ => fun _ _ => rfl
  | (s, v) :: l, h => by
    have ih := agreeOnDirections_filter K k p l fun t ht => h t (List.mem_cons_of_mem _ ht)
    by_cases hp : p (s, v) = true
    · rw [List.filter_cons_of_pos hp]
      have same : AgreeOnDirections K (cond s ((step v).undo k) (step v)) (cond s ((step v).undo k) (step v)) := fun _ _ => rfl
      exact same.compose k ih
    · rw [List.filter_cons_of_neg hp]
      have z : ∀ i, K i → v i = 0 := h (s, v) List.mem_cons_self (Bool.eq_false_iff.mpr hp)
      have still : AgreeOnDirections K LayerAggregates.rest (step v) := fun w hw =>
        match w, hw with
        | [], _ => rfl
        | [i], hw => (z i (hw i List.mem_cons_self)).symm
        | _ :: _ :: _, _ => rfl
      have still' : AgreeOnDirections K LayerAggregates.rest (cond s ((step v).undo k) (step v)) := by
        cases s
        · exact still
        · have u := still.undo k
          rw [undo_rest] at u; exact u
      have c := still'.compose k ih
      rw [LayerAggregates.rest_compose] at c
      exact c

/-- **One partition's totals stand in the whole log's.**
    Plain words: sort the entries into partitions by the directions they move in. A partition keeps its own order and knows nothing of
    the others, and its totals are already there in the whole log's: read the words written in its own directions. What the whole
    log knows beyond its partitions is held at the words that mix them.
    Formal: if every entry of l that p rejects is 0 along each letter of w, then the log of the entries p accepts has the same entry at
    w as l. For partitions by a key, p is a level set of the key (`LevelSets.partition_into_level_sets`).
    Shape: the shadow of a walk on some of its axes.
    Standard terms: ordering within a partition (distributed logs); the image under letters ↦ 0 (algebra). -/
theorem entry_layerAggregatesOfSignedSteps_filter (k : R) (p : SignedStep R ι → Bool) (l : List (SignedStep R ι)) (w : List ι)
    (h : ∀ s ∈ l, p s = false → ∀ i ∈ w, s.2 i = 0) :
    (layerAggregatesOfSignedSteps k (l.filter p)).entry w = (layerAggregatesOfSignedSteps k l).entry w :=
  agreeOnDirections_filter (fun i => i ∈ w) k p l h w fun _ hi => hi

end LeavingOut

/-! ## 3. Compaction -/

section Letters
variable {R ι : Type}

/-- An entry as a letter of page 0.1.9: the step, read forwards when it is taken and backwards when it is undone. -/
def letterOfEntry (s : SignedStep R ι) : (ι → R) × Bool := (s.2, !s.1)

/-- The entry that a letter stands for. -/
def entryOfLetter (x : (ι → R) × Bool) : SignedStep R ι := (!x.2, x.1)

theorem map_letterOfEntry_map_entryOfLetter (w : List ((ι → R) × Bool)) : (w.map entryOfLetter).map letterOfEntry = w := by
  rw [List.map_map]
  refine (List.map_congr_left fun x _ => ?_).trans (List.map_id w)
  show (x.1, !(!x.2)) = id x
  rw [Bool.not_not]; rfl

theorem map_entryOfLetter_map_letterOfEntry (l : List (SignedStep R ι)) : (l.map letterOfEntry).map entryOfLetter = l := by
  rw [List.map_map]
  refine (List.map_congr_left fun s _ => ?_).trans (List.map_id l)
  show (!(!s.1), s.2) = id s
  rw [Bool.not_not]; rfl

end Letters

section Compaction
variable {R ι : Type} [CommRing R] [DecidableEq (ι → R)]

/-- Whether an entry goes anywhere: whether its step is more than nothing. -/
def isNonzeroEntry (s : SignedStep R ι) : Bool := decide (s.2 ≠ fun _ => 0)

/-- The log without its steps of nothing. For steps taken only, and a list of all directions, this is `nonzeroSteps`. -/
def nonzeroEntries (l : List (SignedStep R ι)) : List (SignedStep R ι) := l.filter isNonzeroEntry

theorem nonzeroEntries_cons_nothing (s : Bool) (l : List (SignedStep R ι)) :
    nonzeroEntries ((s, fun _ => 0) :: l) = nonzeroEntries l := by
  have n : ¬ isNonzeroEntry ((s, fun _ => 0) : SignedStep R ι) = true := fun e =>
    (of_decide_eq_true e : (fun _ : ι => (0 : R)) ≠ fun _ => 0) rfl
  unfold nonzeroEntries; exact List.filter_cons_of_neg n

theorem nonzeroEntries_cons_of_ne {v : ι → R} (h : v ≠ fun _ => 0) (s : Bool) (l : List (SignedStep R ι)) :
    nonzeroEntries ((s, v) :: l) = (s, v) :: nonzeroEntries l := by
  have n : isNonzeroEntry ((s, v) : SignedStep R ι) = true := decide_eq_true h
  unfold nonzeroEntries; exact List.filter_cons_of_pos n

/-- The compacted log as a word: the nonzero entries, reduced. -/
def compactWord (l : List (SignedStep R ι)) : List ((ι → R) × Bool) := reduceWord ((nonzeroEntries l).map letterOfEntry)

/-- **compactLog**: the log with everything taken out that cancels where it stands.
    Plain words: leave out the steps of nothing. Then, wherever a step stands next to its own undo, take out both, until no such pair is
    left. What is kept is kept as it was, in its old order.
    Formal: the reduced word of the nonzero entries (`CircleOp.reduceWord`), read back as entries.
    A flow function: it filters, then reduces, and does no work of its own.
    Shape: a walk with its there-and-backs drawn in, down to the walk that is left.
    Standard terms: log compaction (distributed logs), with a difference: there an entry gives way to a newer one with the same key, here a
    pair of entries goes because together they do nothing. Free reduction (group theory); peephole optimisation (compilers).
    What it keeps: every layer aggregate (`layerAggregatesOfSignedSteps_compactLog`). What it doesn't: the full structure, which gives back
    every entry (`links_fullStructure`), so no shorter log has the same one. -/
def compactLog (l : List (SignedStep R ι)) : List (SignedStep R ι) := (compactWord l).map entryOfLetter

/-! ### It changes no total -/

theorem layerAggregatesOfSignedSteps_nonzeroEntries (k : R) (l : List (SignedStep R ι)) :
    layerAggregatesOfSignedSteps k (nonzeroEntries l) = layerAggregatesOfSignedSteps k l := by
  have nothing : ∀ s ∈ l, isNonzeroEntry s = false → ∀ i, True → s.2 i = 0 := fun s _ hs i _ => by
    have e : s.2 = fun _ => 0 := Decidable.of_not_not (of_decide_eq_false hs)
    rw [e]
  apply LayerAggregates.ext; funext w
  exact agreeOnDirections_filter (fun _ => True) k isNonzeroEntry l nothing w fun _ _ => trivial

/-- The layer aggregates of a log are the value of its word (page 0.1.9), with composing for the operation. -/
theorem layerAggregatesOfSignedSteps_eq_wordValue (k : R) : ∀ l : List (SignedStep R ι),
    layerAggregatesOfSignedSteps k l
      = wordValue (LayerAggregates.compose k) LayerAggregates.rest step (fun v => (step v).undo k) (l.map letterOfEntry)
  | [] => rfl
  | (false, v) :: l => congrArg (LayerAggregates.compose k (step v)) (layerAggregatesOfSignedSteps_eq_wordValue k l)
  | (true, v) :: l => congrArg (LayerAggregates.compose k ((step v).undo k)) (layerAggregatesOfSignedSteps_eq_wordValue k l)

/-- **Compaction changes no total**, on any dial, 0 included.
    Plain words: every length, area and volume, in every order of directions, is the same before and after.
    Formal: the compacted log has the layer aggregates of the log, on every dial k over any commutative ring. -/
theorem layerAggregatesOfSignedSteps_compactLog (k : R) (l : List (SignedStep R ι)) :
    layerAggregatesOfSignedSteps k (compactLog l) = layerAggregatesOfSignedSteps k l := by
  refine Eq.trans ?_ (layerAggregatesOfSignedSteps_nonzeroEntries k l)
  rw [layerAggregatesOfSignedSteps_eq_wordValue k (compactLog l), layerAggregatesOfSignedSteps_eq_wordValue k (nonzeroEntries l)]
  unfold compactLog
  rw [map_letterOfEntry_map_entryOfLetter]
  exact wordValue_reduceWord _ _ _ _ (LayerAggregates.compose_assoc k) (LayerAggregates.rest_compose k)
    (fun v => compose_undo k (step v)) (fun v => undo_compose k (step v)) _

/-! ### It only takes entries out, and can be done as the log grows -/

theorem compactLog_sublist_nonzeroEntries (l : List (SignedStep R ι)) : (compactLog l).Sublist (nonzeroEntries l) := by
  have h := (reduceWord_sublist ((nonzeroEntries l).map letterOfEntry)).map entryOfLetter
  rw [map_entryOfLetter_map_letterOfEntry] at h
  exact h

/-- **Entries are taken out, never moved or changed**: the guarantee that compaction of a distributed log gives too. -/
theorem compactLog_sublist (l : List (SignedStep R ι)) : (compactLog l).Sublist l :=
  (compactLog_sublist_nonzeroEntries l).trans (List.filter_sublist ..)

/-- A compacted log holds no step of nothing. -/
theorem nonzeroEntries_compactLog (l : List (SignedStep R ι)) : nonzeroEntries (compactLog l) = compactLog l := by
  unfold nonzeroEntries
  refine List.filter_eq_self.mpr fun s hs => ?_
  have m : s ∈ nonzeroEntries l := (compactLog_sublist_nonzeroEntries l).subset hs
  exact (List.mem_filter.mp m).2

/-- **Compact the old part, and keep appending**: compacting again later gives what compacting everything would have given.
    Plain words: the clean front of the log never has to be opened up again.
    Formal: compactLog (compactLog l ++ l') = compactLog (l ++ l').
    Standard terms: the clean and the dirty part of a log (distributed logs); reduction as a monoid morphism onto reduced words
    (group theory). -/
theorem compactLog_append (l l' : List (SignedStep R ι)) : compactLog (compactLog l ++ l') = compactLog (l ++ l') := by
  have cut : ∀ a b : List (SignedStep R ι),
      (nonzeroEntries (a ++ b)).map letterOfEntry = (nonzeroEntries a).map letterOfEntry ++ (nonzeroEntries b).map letterOfEntry := fun a b => by
    unfold nonzeroEntries; rw [List.filter_append, List.map_append]
  have front : (nonzeroEntries (compactLog l)).map letterOfEntry = compactWord l := by
    rw [nonzeroEntries_compactLog]; exact map_letterOfEntry_map_entryOfLetter _
  have words : compactWord (compactLog l ++ l') = compactWord (l ++ l') := by
    unfold compactWord
    rw [cut (compactLog l) l', cut l l', front]
    exact (reduceWord_eq_of_cancelEquiv ((cancelEquiv_reduceWord _).append_right _)).symm
  exact congrArg (List.map entryOfLetter) words

/-- Compacting twice is compacting once. -/
theorem compactLog_compactLog (l : List (SignedStep R ι)) : compactLog (compactLog l) = compactLog l := by
  have h := compactLog_append l []
  rw [List.append_nil, List.append_nil] at h; exact h

/-! ### How the word changes, one entry in front at a time -/

theorem compactWord_nothing (s : Bool) (l : List (SignedStep R ι)) : compactWord ((s, fun _ => 0) :: l) = compactWord l := by
  unfold compactWord; rw [nonzeroEntries_cons_nothing]

theorem compactWord_cons_congr (s : SignedStep R ι) {l l' : List (SignedStep R ι)} (h : compactWord l = compactWord l') :
    compactWord (s :: l) = compactWord (s :: l') := by
  obtain ⟨s, v⟩ := s
  by_cases z : v = fun _ => 0
  · subst z; rw [compactWord_nothing, compactWord_nothing, h]
  · have p : ∀ m : List (SignedStep R ι), compactWord ((s, v) :: m) = pushLetter (letterOfEntry (s, v)) (compactWord m) := fun m =>
      congrArg (fun x : List (SignedStep R ι) => reduceWord (x.map letterOfEntry)) (nonzeroEntries_cons_of_ne z s m)
    rw [p l, p l', h]

theorem compactWord_cancel (s : Bool) (v : ι → R) (l : List (SignedStep R ι)) :
    compactWord ((s, v) :: (!s, v) :: l) = compactWord l := by
  by_cases z : v = fun _ => 0
  · subst z; rw [compactWord_nothing, compactWord_nothing]
  · unfold compactWord; rw [nonzeroEntries_cons_of_ne z, nonzeroEntries_cons_of_ne z]
    exact reduceWord_cancel (letterOfEntry (s, v)) ((nonzeroEntries l).map letterOfEntry) []

end Compaction

/-! ## 4. When nothing more can be taken out -/

/-- Steps can be told apart when numbers can and the directions are finitely many. -/
def decidableEqSteps {R ι : Type} [DecidableEq R] (dirs : List ι) (hd : ∀ i, i ∈ dirs) : DecidableEq (ι → R) := fun u v =>
  if h : ∀ i ∈ dirs, u i = v i then .isTrue (funext fun i => h i (hd i)) else .isFalse fun e => h fun i _ => congrFun e i

section NetStepCount
variable {R ι : Type} [CommRing R] [DecidableEq (ι → R)]

/-- What an entry counts for: 1 when its step is taken, −1 when it is undone, 0 when it goes nowhere. -/
def countOfEntry (s : SignedStep R ι) : Int := if s.2 = (fun _ => 0) then 0 else cond s.1 (-1) 1

theorem countOfEntry_nothing (s : Bool) : countOfEntry ((s, fun _ => 0) : SignedStep R ι) = 0 := if_pos rfl

theorem countOfEntry_of_ne {v : ι → R} (h : v ≠ fun _ => 0) (s : Bool) : countOfEntry (s, v) = cond s (-1) 1 := if_neg h

theorem countOfEntry_undo (s : Bool) (v : ι → R) : countOfEntry (s, v) + countOfEntry (!s, v) = 0 := by
  by_cases z : v = fun _ => 0
  · subst z; rw [countOfEntry_nothing, countOfEntry_nothing] <;> decide
  · rw [countOfEntry_of_ne z, countOfEntry_of_ne z] <;> cases s <;> decide

theorem countOfEntry_le_one (s : SignedStep R ι) : countOfEntry s ≤ 1 := by
  obtain ⟨s, v⟩ := s
  by_cases z : v = fun _ => 0
  · subst z; rw [countOfEntry_nothing] <;> decide
  · rw [countOfEntry_of_ne z] <;> cases s <;> decide

/-- **netStepCount**: the steps taken less the steps undone, not counting steps of nothing.
    Formal: the aggregate on dial 0 of the entries' counts. Standard terms: the degree of a product of elements 1 + v and their inverses
    (algebra); the exponent sum of a word (group theory). -/
def netStepCount (l : List (SignedStep R ι)) : Int := (chain 0 (l.map countOfEntry)).aggregate

theorem netStepCount_cons (s : SignedStep R ι) (l : List (SignedStep R ι)) : netStepCount (s :: l) = countOfEntry s + netStepCount l := by
  show circK 0 (countOfEntry s) (netStepCount l) = _
  exact circK_weight_zero _ _

/-- **Unwinding never changes the net count**: a cancelled pair counts 0, a trade counts the same three steps. -/
theorem UnwindsTo.netStepCount_eq {l l' : List (SignedStep R ι)} (h : UnwindsTo l l') : netStepCount l = netStepCount l' := by
  induction h with
  | refl => rfl
  | trans _ _ h1 h2 => exact h1.trans h2
  | cons s _ ih => rw [netStepCount_cons, netStepCount_cons, ih]
  | leave_out s l => rw [netStepCount_cons, countOfEntry_nothing, Int.zero_add]
  | put_in s l => rw [netStepCount_cons, countOfEntry_nothing, Int.zero_add]
  | cancel s v l => rw [netStepCount_cons, netStepCount_cons, ← Int.add_assoc, countOfEntry_undo, Int.zero_add]
  | trade s a b c l _ =>
    simp only [netStepCount_cons]
    constructive_ring

theorem length_cons_eq_one_add {α : Type} (a : α) (l : List α) : ((a :: l).length : Int) = 1 + (l.length : Int) := by
  rw [List.length_cons, Int.natCast_add]; exact Int.add_comm _ _

/-- A log has at least as many entries as its net count. -/
theorem netStepCount_le_length : ∀ l : List (SignedStep R ι), netStepCount l ≤ (l.length : Int)
  | [] => Int.le_refl 0
  | s :: l => by
    rw [netStepCount_cons, length_cons_eq_one_add]
    exact Int.add_le_add (countOfEntry_le_one s) (netStepCount_le_length l)

/-- When every step is taken and goes somewhere, the net count is the length. -/
theorem netStepCount_of_taken : ∀ l : List (ι → R), (∀ v ∈ l, v ≠ fun _ => 0) →
    netStepCount (l.map fun v => ((false, v) : SignedStep R ι)) = (l.length : Int)
  | [], _ => rfl
  | v :: l, h => by
    have rest := netStepCount_of_taken l fun u hu => h u (List.mem_cons_of_mem _ hu)
    have one : countOfEntry ((false, v) : SignedStep R ι) = 1 := countOfEntry_of_ne (h v List.mem_cons_self) false
    have cut : netStepCount ((v :: l).map fun v => ((false, v) : SignedStep R ι))
        = countOfEntry ((false, v) : SignedStep R ι) + netStepCount (l.map fun v => ((false, v) : SignedStep R ι)) := netStepCount_cons _ _
    rw [cut, one, rest, length_cons_eq_one_add]

end NetStepCount

section GeneralPosition
variable {R ι : Type} [CommRing R] [DecidableEq (ι → R)]

/-- **NoThreeCollinear**: among the points P, three tips on one straight line are never three different points.
    Formal: Collinear a b c, for a, b, c in P, only when two of them are equal.
    Standard terms: points in general position, a cap set (geometry). -/
def NoThreeCollinear (P : (ι → R) → Prop) : Prop := ∀ a b c, P a → P b → P c → Collinear a b c → a = b ∨ b = c ∨ a = c

/-- With no three tips on a line, every trade is a cancellation in disguise, so unwinding never changes the compacted log. -/
theorem UnwindsTo.compactWord_eq {P : (ι → R) → Prop} (start : P fun _ => 0) (general : NoThreeCollinear P)
    {l l' : List (SignedStep R ι)} (h : UnwindsTo l l') : (∀ s ∈ l, P s.2) → compactWord l = compactWord l' := by
  induction h with
  | refl => exact fun _ => rfl
  | trans h1 _ ih1 ih2 =>
    intro hp
    refine (ih1 hp).trans (ih2 fun s hs => ?_)
    rcases h1.no_new_step s hs with hs | e
    · exact hp s hs
    · rw [e]; exact start
  | cons s _ ih => exact fun hp => compactWord_cons_congr s (ih fun t ht => hp t (List.mem_cons_of_mem _ ht))
  | leave_out s l => exact fun _ => compactWord_nothing s l
  | put_in s l => exact fun _ => (compactWord_nothing s l).symm
  | cancel s v l => exact fun _ => compactWord_cancel s v l
  | trade s a b c l line =>
    intro hp
    have back : ∀ (v : ι → R) (m : List (SignedStep R ι)), compactWord ((!s, v) :: (s, v) :: m) = compactWord m := fun v m => by
      have e := compactWord_cancel (!s) v m
      rw [Bool.not_not] at e; exact e
    have ha : P a := hp (s, a) List.mem_cons_self
    have hb : P b := hp (!s, b) (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc : P c := hp (s, c) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases general a b c ha hb hc line with e | e | e
    · subst e
      exact (compactWord_cancel s a ((s, c) :: l)).trans (compactWord_cons_congr (s, c) (back a l).symm)
    · subst e
      exact (compactWord_cons_congr (s, a) (back b l)).trans (compactWord_cancel s b ((s, a) :: l)).symm
    · subst e; rfl

end GeneralPosition

section Shortest
variable {R ι : Type} [Field R] [DecidableEq R]

/-- **A log of steps taken can't be made shorter than its nonzero steps**, not even by a log that undoes some.
    Plain words: totals remember how many steps went somewhere. So once the steps of nothing are out, nothing more can go.
    Formal: on a dial with an inverse, over a field with decidable equality and finitely many directions, any log with the layer aggregates
    of n nonzero steps taken has at least n entries. Known: the degree of a product of elements 1 + v (algebra). -/
theorem length_le_of_equal_layer_aggregates (dirs : List ι) (hd : ∀ i, i ∈ dirs) {k u : R} (hu : u * k = 1) (l : List (ι → R))
    (hl : ∀ v ∈ l, v ≠ fun _ => 0) (l' : List (SignedStep R ι))
    (h : layerAggregatesOfSteps k l = layerAggregatesOfSignedSteps k l') : l.length ≤ l'.length := by
  letI : DecidableEq (ι → R) := decidableEqSteps dirs hd
  rw [← layerAggregatesOfSignedSteps_taken] at h
  obtain ⟨m, h1, h2⟩ := (yield_equal_layer_aggregates_with_undos_iff_common_unwinding dirs hd hu _ l').mp h
  have e := h1.netStepCount_eq.symm.trans h2.netStepCount_eq
  rw [netStepCount_of_taken l hl] at e
  exact Int.ofNat_le.mp (by rw [e]; exact netStepCount_le_length l')

variable [DecidableEq (ι → R)]

/-- **When no three tips share a line, the totals and the compacted log say the same** (provisional name).
    Plain words: draw the steps as points, with the start as one more point. If no straight line holds three of them, two logs of such steps
    have the same totals exactly when they compact to the same log.
    Formal: for P holding 0 with `NoThreeCollinear`, logs l and l' with steps in P, a dial with an inverse, a field with decidable equality and
    finitely many directions: equal layer aggregates if and only if compactLog l = compactLog l'.
    Where three tips do share a line, a trade (page 9.2.5.9.1.6) can bring a step next to its undo that compaction, which moves nothing,
    leaves apart: see the example below.
    Standard terms: the elements 1 + k·v generate a free group (algebra); a canonical form (computer science). -/
theorem yield_equal_layer_aggregates_iff_equal_compacted_logs (dirs : List ι) (hd : ∀ i, i ∈ dirs) {k u : R} (hu : u * k = 1)
    {P : (ι → R) → Prop} (start : P fun _ => 0) (general : NoThreeCollinear P) {l l' : List (SignedStep R ι)} (hl : ∀ s ∈ l, P s.2)
    (hl' : ∀ s ∈ l', P s.2) : layerAggregatesOfSignedSteps k l = layerAggregatesOfSignedSteps k l' ↔ compactLog l = compactLog l' := by
  constructor
  · intro h
    obtain ⟨m, h1, h2⟩ := (yield_equal_layer_aggregates_with_undos_iff_common_unwinding dirs hd hu l l').mp h
    obtain ⟨u1, u2⟩ := unwinds_to_both_of_reading_eq dirs hd (h1.reading_eq.symm.trans h2.reading_eq)
    have hp : ∀ s ∈ l' ++ (undoneChain l' ++ l), P s.2 := fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact hl' s hs
      · rcases List.mem_append.mp hs with hs | hs
        · unfold undoneChain at hs
          obtain ⟨t, ht, e⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
          rw [← e]; exact hl' t ht
        · exact hl s hs
    exact congrArg (List.map entryOfLetter) ((u1.compactWord_eq start general hp).symm.trans (u2.compactWord_eq start general hp))
  · intro h
    rw [← layerAggregatesOfSignedSteps_compactLog k l, h, layerAggregatesOfSignedSteps_compactLog]

/-- **Then the compacted log is the shortest**: no log of such steps with the same totals has fewer entries. -/
theorem length_compactLog_le_of_equal_layer_aggregates (dirs : List ι) (hd : ∀ i, i ∈ dirs) {k u : R} (hu : u * k = 1)
    {P : (ι → R) → Prop} (start : P fun _ => 0) (general : NoThreeCollinear P) {l l' : List (SignedStep R ι)} (hl : ∀ s ∈ l, P s.2)
    (hl' : ∀ s ∈ l', P s.2) (h : layerAggregatesOfSignedSteps k l = layerAggregatesOfSignedSteps k l') :
    (compactLog l).length ≤ l'.length := by
  rw [(yield_equal_layer_aggregates_iff_equal_compacted_logs dirs hd hu start general hl hl').mp h]
  exact (compactLog_sublist l').length_le

end Shortest

/-! ## Examples -/

section Examples

-- Three tips on a line: a, undo b, c, undo a has no step next to its own undo, and still unwinds to c, undo b.
example {R ι : Type} [CommRing R] {a b c : ι → R} (line : Collinear a b c) :
    UnwindsTo [(false, a), (true, b), (false, c), (true, a)] [(false, c), (true, b)] :=
  .trans (.trade false a b c [(true, a)] line) (.cons _ (.cons _ (.cancel false a [])))

end Examples

end Moves.Layers
