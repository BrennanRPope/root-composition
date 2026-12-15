/-
# Branch runs: composites of shared-centre affine maps (page 1.6.4, Dec 15, 2026)

Brennan picked "affine branch entropy from shared centres" as the next lead (Dec 15, 2026, call: "okay let's look at
branch entropy then"), then, once the literature check found it in print: "yes and we can still say it's our
formalization of the proof, or our new formalization."

Branches f_i(x) = s_i·x + (1 − s_i)·c_k(i) stretch by s_i about their centre c_k(i). Maps that share a centre commute,
so only the runs of a word matter: its maximal stretches of shared-centre letters, each with its bag of letters.

1. **A composite is an affine combination of the start point and the centres** (any commutative ring):
   f_w(x) = S·x + Σ over runs of (stretch before − stretch after)·c_k, and S plus the run weights is 1
   (`view_as_affine_combination_of_start_and_centres`).
2. **Equal free-symbol composites have equal runs.** With the slopes and centres as free symbols, the translation
   is the coefficient record `coefficientRecord`; each run leaves one telescoped weight (`coefficientRecord_eq_runsCoef`),
   and the weights read back to the runs (`yield_equal_shared_centre_runs_by_equal_coefficient_records`). So two
   words give the same free-symbol composite exactly when they have the same runs
   (`free_symbol_composites_equal_iff_same_shared_centre_runs`), and the number of distinct composites of length n
   is the Cartier–Foata count of the trace monoid.
3. Swapping two neighbouring letters with one centre changes no run (`sharedCentreRuns_swap_of_shared_centre`).

Known result: Choffrut (1988) for the affine representation; Bárány–Szvák (2021) and Bárány–Verma (2025) for
self-similar sets with common fixed points. The weighted-average proof is our formalization. Core Lean only, no real
numbers. Bags and records use classical choice for equality tests (`open Classical`), a standard axiom.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves

namespace CircleOp.BranchRuns

open Classical

noncomputable section

/-- A bag of letters: how many times each letter (branch) is used. A bag names a monomial in the slopes. -/
abbrev Bag := Nat → Nat

def Bag.zero : Bag := fun _ => 0
def Bag.add (a b : Bag) : Bag := fun j => a j + b j
def Bag.single (i : Nat) : Bag := fun j => if j = i then 1 else 0
def Bag.le (a b : Bag) : Prop := ∀ j, a j ≤ b j

theorem Bag.add_assoc (a b c : Bag) : Bag.add (Bag.add a b) c = Bag.add a (Bag.add b c) := by
  funext j; simp [Bag.add, Nat.add_assoc]
theorem Bag.add_comm (a b : Bag) : Bag.add a b = Bag.add b a := by
  funext j; simp [Bag.add, Nat.add_comm]
theorem Bag.le_add (a b : Bag) : Bag.le a (Bag.add a b) := fun j => by simp [Bag.add]
theorem Bag.le_trans {a b c : Bag} (h1 : Bag.le a b) (h2 : Bag.le b c) : Bag.le a c :=
  fun j => Nat.le_trans (h1 j) (h2 j)
theorem Bag.le_antisymm {a b : Bag} (h1 : Bag.le a b) (h2 : Bag.le b a) : a = b :=
  funext fun j => Nat.le_antisymm (h1 j) (h2 j)
theorem Bag.add_ne_self {a b : Bag} (hb : ∃ j, b j ≠ 0) : a ≠ Bag.add a b := by
  intro h; obtain ⟨j, hj⟩ := hb; have := congrFun h j; simp [Bag.add] at this; omega
theorem Bag.add_left_cancel {a b b' : Bag} (h : Bag.add a b = Bag.add a b') : b = b' := by
  funext j; have := congrFun h j; simp [Bag.add] at this; omega

/-- A coefficient record: for each centre k and bag m, the integer coefficient of c_k·(slopes of m) in the
    translation of a free-symbol composite. -/
abbrev Record := Nat → Bag → Int

/-- One run's weight on its centre k: +1 at the stretch before the run (a), −1 at the stretch after it (c). -/
def term (k : Nat) (a c : Bag) : Record := fun k' m =>
  if k' = k then ((if m = a then 1 else 0) - (if m = c then 1 else 0)) else 0

/-- Two neighbouring runs toward one centre merge into one: (a − b) + (b − c) = a − c on the record. A plain
    lemma (a telescoping sum of two terms), not a move. -/
theorem term_telescope (k : Nat) (a b c : Bag) (k' : Nat) (m : Bag) :
    term k a b k' m + term k b c k' m = term k a c k' m := by
  unfold term; split <;> omega

variable (κ : Nat → Nat)

/-- The free-symbol composite f_{i₁} ∘ ⋯ ∘ f_{iₙ}, f_i(x) = s_i·x + (1 − s_i)·c_{κ i}, read as its translation's
    coefficient record; `pre` is the stretch already applied before the word. -/
def coefficientRecord : Bag → List Nat → Record
  | _, [] => fun _ _ => 0
  | pre, i :: w => fun k m => term (κ i) pre (Bag.add pre (Bag.single i)) k m + coefficientRecord (Bag.add pre (Bag.single i)) w k m

/-- The runs (syllables) of a word: maximal stretches of letters that share a centre, each kept as its centre
    and its bag of letters. -/
def sharedCentreRuns : List Nat → List (Nat × Bag)
  | [] => []
  | i :: w => match sharedCentreRuns w with
    | [] => [(κ i, Bag.single i)]
    | (k, b) :: rest => if κ i = k then (k, Bag.add (Bag.single i) b) :: rest else (κ i, Bag.single i) :: (k, b) :: rest

/-- The record a list of runs leaves: each run puts (stretch before) − (stretch after) on its centre. -/
def runsCoef : Bag → List (Nat × Bag) → Record
  | _, [] => fun _ _ => 0
  | pre, (k, b) :: R => fun k' m => term k pre (Bag.add pre b) k' m + runsCoef (Bag.add pre b) R k' m

theorem coefficientRecord_eq_runsCoef : ∀ (w : List Nat) (pre : Bag), coefficientRecord κ pre w = runsCoef pre (sharedCentreRuns κ w) := by
  intro w
  induction w with
  | nil => intro pre; rfl
  | cons i w ih =>
    intro pre
    funext k' m
    simp only [coefficientRecord, ih]
    rcases hr : sharedCentreRuns κ w with _ | ⟨⟨k, b⟩, rest⟩
    · simp [sharedCentreRuns, hr, runsCoef]
    · by_cases hk : κ i = k
      · simp only [sharedCentreRuns, hr, hk, ite_true, runsCoef]
        rw [← Bag.add_assoc, ← Int.add_assoc, term_telescope]
      · simp only [sharedCentreRuns, hr, hk, ite_false, runsCoef]

def headCentreNe (k : Nat) : List (Nat × Bag) → Prop
  | [] => True
  | (k', _) :: _ => k ≠ k'

/-- A list of runs is in normal form: every bag is nonempty and neighbouring runs have different centres. -/
def Valid : List (Nat × Bag) → Prop
  | [] => True
  | (k, b) :: R => (∃ j, b j ≠ 0) ∧ headCentreNe k R ∧ Valid R

theorem valid_sharedCentreRuns : ∀ w : List Nat, Valid (sharedCentreRuns κ w) := by
  intro w
  induction w with
  | nil => trivial
  | cons i w ih =>
    rcases hr : sharedCentreRuns κ w with _ | ⟨⟨k, b⟩, rest⟩
    · simp only [sharedCentreRuns, hr]; exact ⟨⟨i, by simp [Bag.single]⟩, trivial, trivial⟩
    · rw [hr] at ih
      obtain ⟨hb, hne, hv⟩ := ih
      by_cases hk : κ i = k
      · simp only [sharedCentreRuns, hr, hk, ite_true]
        exact ⟨⟨i, by simp [Bag.add, Bag.single]⟩, hne, hv⟩
      · simp only [sharedCentreRuns, hr, hk, ite_false]
        exact ⟨⟨i, by simp [Bag.single]⟩, hk, hb, hne, hv⟩

theorem runsCoef_support : ∀ (R : List (Nat × Bag)) (pre : Bag) (k : Nat) (m : Bag),
    runsCoef pre R k m ≠ 0 → Bag.le pre m := by
  intro R
  induction R with
  | nil => intro pre k m h; exact absurd rfl h
  | cons r R ih =>
    intro pre k m h
    obtain ⟨k1, b⟩ := r
    simp only [runsCoef] at h
    by_cases ht : runsCoef (Bag.add pre b) R k m = 0
    · rw [ht] at h
      unfold term at h
      by_cases hm : m = pre
      · subst hm; exact fun j => Nat.le_refl _
      · by_cases hm2 : m = Bag.add pre b
        · subst hm2; exact Bag.le_add pre b
        · simp [hm, hm2] at h
    · exact Bag.le_trans (Bag.le_add pre b) (ih _ k m ht)

theorem runsCoef_at_start : ∀ (R : List (Nat × Bag)) (pre : Bag) (k : Nat), Valid R →
    runsCoef pre R k pre = match R with | [] => 0 | (k1, _) :: _ => if k = k1 then 1 else 0 := by
  intro R pre k hv
  match R, hv with
  | [], _ => rfl
  | (k1, b) :: T, ⟨hb, _, _⟩ =>
    simp only [runsCoef]
    have htail : runsCoef (Bag.add pre b) T k pre = 0 := by
      apply Classical.byContradiction; intro h
      have hle := runsCoef_support T _ k pre h
      exact Bag.add_ne_self hb (Bag.le_antisymm (Bag.le_add pre b) hle)
    rw [htail]
    have hne : pre ≠ Bag.add pre b := Bag.add_ne_self hb
    unfold term; split <;> simp

theorem head_boundary_le (pre : Bag) (k1 : Nat) (b b' : Bag) (T T' : List (Nat × Bag))
    (hv : Valid ((k1, b) :: T)) (hv' : Valid ((k1, b') :: T'))
    (h : runsCoef pre ((k1, b) :: T) = runsCoef pre ((k1, b') :: T')) :
    Bag.le (Bag.add pre b') (Bag.add pre b) := by
  obtain ⟨hb, hne, hvT⟩ := hv
  obtain ⟨hb', _, _⟩ := hv'
  have e := congrFun (congrFun h k1) (Bag.add pre b)
  simp only [runsCoef] at e
  have hT : runsCoef (Bag.add pre b) T k1 (Bag.add pre b) = 0 := by
    rw [runsCoef_at_start T _ k1 hvT]
    match T, hne with
    | [], _ => rfl
    | (k2, _) :: _, hne => simp [headCentreNe] at hne; simp [hne]
  have hpre : Bag.add pre b ≠ pre := fun e => Bag.add_ne_self hb e.symm
  by_cases heq : Bag.add pre b = Bag.add pre b'
  · rw [heq]; exact fun j => Nat.le_refl _
  · rw [hT] at e
    unfold term at e
    simp [hpre, heq] at e
    apply runsCoef_support T' _ k1 (Bag.add pre b)
    omega

/-- **yield equal shared centre runs by equal coefficient records** (candidate move, query level; Dec 15, 2026).

    Plain words: two lists of runs in normal form that leave the same weights on the same centres are the same list.
    Read the weights back in order: the first run's centre is the one weighted at the starting stretch, the run ends at
    the smallest stretch after that, and the rest is read the same way from there.

    Formal: for run lists R, R' in normal form (`Valid`: bags nonempty, neighbouring centres different) and any
    starting bag `pre`, `runsCoef pre R = runsCoef pre R'` implies R = R'.

    Standard terms: uniqueness of the normal form of a free product of free commutative monoids (syllable
    decomposition; the Cartier–Foata normal form of this trace monoid); decoding a signed boundary record (computer
    science: reading run-length encoding back). -/
theorem yield_equal_shared_centre_runs_by_equal_coefficient_records : ∀ (R R' : List (Nat × Bag)) (pre : Bag), Valid R → Valid R' →
    runsCoef pre R = runsCoef pre R' → R = R' := by
  intro R
  induction R with
  | nil =>
    intro R' pre _ hv' h
    match R', hv' with
    | [], _ => rfl
    | (k1, b) :: T, hv' =>
      have e := congrFun (congrFun h k1) pre
      rw [runsCoef_at_start ((k1, b) :: T) pre k1 hv'] at e
      simp [runsCoef] at e
  | cons r T ih =>
    intro R' pre hv hv' h
    obtain ⟨k1, b⟩ := r
    match R', hv' with
    | [], _ =>
      have e := congrFun (congrFun h k1) pre
      rw [runsCoef_at_start ((k1, b) :: T) pre k1 hv] at e
      simp [runsCoef] at e
    | (k1', b') :: T', hv' =>
      have e := congrFun (congrFun h k1) pre
      rw [runsCoef_at_start ((k1, b) :: T) pre k1 hv, runsCoef_at_start ((k1', b') :: T') pre k1 hv'] at e
      have hk : k1 = k1' := by
        apply Classical.byContradiction; intro hk; simp [hk] at e
      subst hk
      have hB : Bag.add pre b = Bag.add pre b' :=
        Bag.le_antisymm (head_boundary_le pre k1 b' b T' T hv' hv h.symm) (head_boundary_le pre k1 b b' T T' hv hv' h)
      have hbb := Bag.add_left_cancel hB
      subst hbb
      have htail : runsCoef (Bag.add pre b) T = runsCoef (Bag.add pre b) T' := by
        funext k m
        have e2 := congrFun (congrFun h k) m
        simp only [runsCoef] at e2
        omega
      rw [ih T' _ hv.2.2 hv'.2.2 htail]

/-- **Free-symbol composites are equal exactly when their shared-centre runs are equal** (the faithfulness step of
    page 1.6.4 §6, *Why the count is exact*). With the slopes and centres as free symbols, two words give the same
    translation (the same coefficient record) exactly when they have the same runs: same centres in the same order,
    same bag of letters in each run. Proof: each run leaves one telescoped weight (`coefficientRecord_eq_runsCoef`),
    and the weights read back to the runs (`yield_equal_shared_centre_runs_by_equal_coefficient_records`).
    Known result (Choffrut 1988; Bárány–Szvák 2021; Bárány–Verma 2025); this proof is our formalization. -/
theorem free_symbol_composites_equal_iff_same_shared_centre_runs (w v : List Nat) :
    coefficientRecord κ Bag.zero w = coefficientRecord κ Bag.zero v ↔ sharedCentreRuns κ w = sharedCentreRuns κ v := by
  constructor
  · intro h
    rw [coefficientRecord_eq_runsCoef, coefficientRecord_eq_runsCoef] at h
    exact yield_equal_shared_centre_runs_by_equal_coefficient_records _ _ _ (valid_sharedCentreRuns κ w) (valid_sharedCentreRuns κ v) h
  · intro h; rw [coefficientRecord_eq_runsCoef, coefficientRecord_eq_runsCoef, h]


/-! ## The weighted-average picture, on numbers -/

/-- The runs of a word with each run's letters kept in order (the numeric twin of `sharedCentreRuns`). -/
def sharedCentreRunLetters (κ : Nat → Nat) : List Nat → List (Nat × List Nat)
  | [] => []
  | i :: w => match sharedCentreRunLetters κ w with
    | [] => [(κ i, [i])]
    | (k, L) :: rest => if κ i = k then (k, i :: L) :: rest else (κ i, [i]) :: (k, L) :: rest

/-- The bag of a list of letters. -/
def bagOf : List Nat → Bag
  | [] => Bag.zero
  | i :: L => Bag.add (Bag.single i) (bagOf L)

/-- The two run readings agree: the runs with bags are the runs with letters, each list read as its bag. -/
theorem sharedCentreRuns_eq_map (κ : Nat → Nat) : ∀ w : List Nat,
    sharedCentreRuns κ w = (sharedCentreRunLetters κ w).map (fun r => (r.1, bagOf r.2)) := by
  intro w
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases hr : sharedCentreRunLetters κ w with _ | ⟨⟨k, L⟩, rest⟩
    · rw [hr] at ih
      simp only [sharedCentreRuns, sharedCentreRunLetters, ih, hr, List.map]
      have : bagOf [i] = Bag.single i := by funext j; simp [bagOf, Bag.add, Bag.zero]
      rw [this]
    · rw [hr] at ih
      by_cases hk : κ i = k
      · simp [sharedCentreRuns, sharedCentreRunLetters, ih, hr, hk, bagOf]
      · simp only [sharedCentreRuns, sharedCentreRunLetters, ih, hr, hk, ite_false, List.map]
        have : bagOf [i] = Bag.single i := by funext j; simp [bagOf, Bag.add, Bag.zero]
        rw [this]

section Ring
open SlopeIntercept Moves Lean.Grind
variable {R : Type} [CommRing R] (κ : Nat → Nat) (s c : Nat → R)

/-- The branch that stretches by s about the centre c: y = s·x + (1 − s)·c. -/
def centredMap (s c : R) : Aff R := ⟨s, (1 - s) * c⟩

/-- The composite f_{i₁} ∘ ⋯ ∘ f_{iₙ} of a word (do the last letter first). -/
def wordMap : List Nat → Aff R
  | [] => Aff.id
  | i :: w => centredMap (s i) (c (κ i)) ⊚ wordMap w

/-- The product of the slopes of a list of letters. -/
def slopeProduct : List Nat → R
  | [] => 1
  | i :: L => s i * slopeProduct L

/-- The run sum Σ (stretch before − stretch after)·centre, starting from stretch p. -/
def runWeightSum (p : R) : List (Nat × List Nat) → R
  | [] => 0
  | (k, L) :: rest => (p - p * slopeProduct s L) * c k + runWeightSum (p * slopeProduct s L) rest

theorem slope_wordMap : ∀ w : List Nat, (wordMap κ s c w).slope = slopeProduct s w := by
  intro w; induction w with
  | nil => rfl
  | cons i w ih => simp only [wordMap, yield_slope_of_composition_equal_product_of_slopes, ih, centredMap, slopeProduct]

/-- Each run's letters add (stretch before)·(1 − slope)·centre in turn, and those additions telescope to
    (stretch before the run − stretch after it)·centre. -/
theorem intercept_wordMap : ∀ (w : List Nat) (p : R),
    p * (wordMap κ s c w).b = runWeightSum s c p (sharedCentreRunLetters κ w) := by
  intro w; induction w with
  | nil => intro p; simp [wordMap, Aff.id, runWeightSum, sharedCentreRunLetters]; grind
  | cons i w ih =>
    intro p
    have e := ih (p * s i)
    rcases hr : sharedCentreRunLetters κ w with _ | ⟨⟨k, L⟩, rest⟩
    · rw [hr] at e
      simp only [wordMap, Aff.comp, centredMap, sharedCentreRunLetters, hr, runWeightSum, slopeProduct] at e ⊢
      grind
    · rw [hr] at e
      by_cases hk : κ i = k
      · subst hk
        simp only [wordMap, Aff.comp, centredMap, sharedCentreRunLetters, hr, ite_true, runWeightSum, slopeProduct] at e ⊢
        grind
      · simp only [wordMap, Aff.comp, centredMap, sharedCentreRunLetters, hr, hk, ite_false, runWeightSum,
          slopeProduct] at e ⊢
        grind

/-- With every centre at 1 the run weights are just the weights: they and the final stretch add to 1. -/
theorem slope_add_weights (w : List Nat) :
    slopeProduct s w + runWeightSum s (fun _ => (1 : R)) 1 (sharedCentreRunLetters κ w) = 1 := by
  have e := intercept_wordMap κ s (fun _ => (1 : R)) w 1
  have fix : ∀ v : List Nat, (wordMap κ s (fun _ => (1 : R)) v).slope + (wordMap κ s (fun _ => (1 : R)) v).b = 1 := by
    intro v; induction v with
    | nil => simp [wordMap, Aff.id]; grind
    | cons i v ih => simp only [wordMap, Aff.comp, centredMap]; grind
  rw [← e, ← slope_wordMap κ s (fun _ => (1 : R)) w]; grind

/-- **view as affine combination of start point and centres** (candidate move, camera level; Dec 15, 2026).

    Plain words: run a point x through a chain of branches, each of which pulls toward its own centre. The result is
    a weighted average of x and the centres. x keeps the stretch S that is left; each run of branches with one
    centre puts (stretch before the run − stretch after it) on that centre; and all the weights add to 1.

    Formal: for a word w over branches f_i(x) = s_i·x + (1 − s_i)·c_κ(i) in a commutative ring,
    f_w(x) = S·x + Σ_runs (P_before − P_after)·c_k with S = Π s_i, and S + Σ_runs (P_before − P_after) = 1.

    Standard terms: affine combination (weights add to 1); barycentric coordinates (mathematics, graphics); centre of
    mass (physics); convex combination when the slopes lie in [0, 1]; in computer science, a weighted mean of keys. -/
theorem view_as_affine_combination_of_start_and_centres (w : List Nat) (x : R) :
    (wordMap κ s c w).apply x = slopeProduct s w * x + runWeightSum s c 1 (sharedCentreRunLetters κ w) ∧
    slopeProduct s w + runWeightSum s (fun _ => (1 : R)) 1 (sharedCentreRunLetters κ w) = 1 := by
  refine ⟨?_, slope_add_weights κ s w⟩
  have e := intercept_wordMap κ s c w 1
  simp only [Aff.apply, slope_wordMap]
  rw [← e]; grind

end Ring

/-! ## Commuting inside a run -/

/-- Swapping two neighbouring letters with one centre changes no run: maps that share a centre commute. -/
theorem sharedCentreRuns_swap_of_shared_centre (κ : Nat → Nat) (i j : Nat) (w : List Nat) (h : κ i = κ j) :
    sharedCentreRuns κ (i :: j :: w) = sharedCentreRuns κ (j :: i :: w) := by
  have hc : Bag.add (Bag.single i) (Bag.single j) = Bag.add (Bag.single j) (Bag.single i) := Bag.add_comm _ _
  rcases hr : sharedCentreRuns κ w with _ | ⟨⟨k, b⟩, rest⟩
  · simp [sharedCentreRuns, hr, h, hc]
  · by_cases hk : κ j = k
    · have hk' : κ i = k := h ▸ hk
      have e : Bag.add (Bag.single i) (Bag.add (Bag.single j) b) = Bag.add (Bag.single j) (Bag.add (Bag.single i) b) := by
        funext x; simp only [Bag.add]; omega
      simp [sharedCentreRuns, hr, hk, hk', e]
    · have hk' : ¬ κ i = k := h ▸ hk
      simp [sharedCentreRuns, hr, hk, h, hc]

end

end CircleOp.BranchRuns
