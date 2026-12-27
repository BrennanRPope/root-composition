/-
  4.4.29.18 Local clocks that tend to agree: why every mass slows its clock the same way
  =======================================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_18__clock-sync/README.md, section "Why one
  sign (Dec 17, 2026)", and docs/PHYSICS-WITHOUT-TUNING.md. Core Lean only (no mathlib), no `sorry`, no real numbers.

  Background: the clock-sync page's forced fit is that every mass slows its clock the same way; without it, opposite
  clock offsets repel. The ledger's candidate was the rule behind `KeptTurns.cheapest_cannot_decay`: a cheapest state
  can't decay. This file shows what that rule gives once energy may take either sign.

  The setting (`PairWorld`): states with kept counts and a whole-number energy, and a move that adds one
  particle–antiparticle pair, keeping the counts and changing the energy by the pair's rest energy.

  Proved:
    1. a pair of negative rest energy leaves no cheapest state: from any state, adding pairs keeps the counts and
       lowers the energy past every bound (`negative_pair_runs_away`);
    2. so if every set of kept counts has a cheapest state, every pair's rest energy is at least zero
       (`pair_energy_nonneg`), and when the antiparticle has the particle's rest energy, every kind's is
       (`mass_nonneg`);
    3. the kept miss: the rule only bounds the sign; a world whose pairs cost any nonnegative amount has a cheapest
       state (`countingWorld_hasCheapest`), so it picks no mass.
    4. finitely many states don't give the rule for free (Dec 17, second pass): in a finite world where a pair can
       always be added, pairs cost nothing (`finite_world_free_pairs`, through `bounded_world_free_pairs`), so a finite
       world must run out of room for pairs; with room for N pairs, a cheapest state exists whatever the sign
       (`packed_world_has_cheapest`), and the sign comes back only from one floor for every size of world:
       the cheapest energy stays above one bound as the room grows exactly when the pair's rest energy is at least
       zero (`uniform_floor_iff`). So "a cheapest state exists" becomes the finite rule "one floor for every size".
    5. the same floor as axiom 3c (Dec 19, 2026): on the tick's own field, a pair is a kink and an antikink in the
       stretch between neighbours (a bump, up then down), kept by the net stretch; at rest the tick's kept quantity is
       n·Σ stretch² (`fieldKept_static`), so a pair costs 2n and each kink n, the antikink the same as the kink
       (`kink_antikink_same`, from the mirror `fieldKept_mirror`). That floor is one bound, 0, for a world of any size,
       and holds exactly when 0 ≤ n (`field_floor_iff`), which axiom 3c gives (round 16 of 4.4.29.32.1.4): so 3c's floor is
       step 4's "one floor for every size" for the field's own pairs, and their two masses are equal and at least zero
       (`field_pair_mass`). Miss kept: these pairs don't stay at rest (`bump_moves`); the field's pairs are waves, so
       whether massive matter is built from them stays open.
  With 4.4.29.25's Bondi cycle (energy is what slows clocks, given that energy has weight), every mass then slows its
  clock the same way, and like offsets attract.

  Known math: the positive-energy condition and vacuum stability (no runaway pair creation; Bondi 1957 on negative
  mass); the antiparticle's equal mass (CPT). Ours: the core-Lean statement on the repo's kept counts.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Topics.Lean_0_1_7__JetFields
namespace OneSignMass

/-- **A world with kept counts and an energy that may take either sign.** States `S`; each has its kept counts
(`count`, of any type) and an energy (`energy`, a whole number, negative allowed). `addPair` makes one more
particle–antiparticle pair: it keeps the counts and changes the energy by the pair's rest energy `pairEnergy`. -/
structure PairWorld (S K : Type) where
  count : S → K
  energy : S → Int
  addPair : S → S
  pairEnergy : Int
  pair_keeps_count : ∀ s, count (addPair s) = count s
  pair_energy : ∀ s, energy (addPair s) = energy s + pairEnergy

variable {S K : Type}

/-- Every set of kept counts has a cheapest state: some state with those counts costs no more than any other with
the same counts. This is the plain rule "something can't keep decaying forever". -/
def HasCheapest (w : PairWorld S K) : Prop :=
  ∀ s, ∃ t, w.count t = w.count s ∧ ∀ u, w.count u = w.count s → w.energy t ≤ w.energy u

/-- n more pairs: the energy moves by n times the pair's rest energy. -/
def addPairs (w : PairWorld S K) : Nat → S → S
  | 0, s => s
  | n + 1, s => w.addPair (addPairs w n s)

theorem addPairs_count (w : PairWorld S K) (n : Nat) (s : S) : w.count (addPairs w n s) = w.count s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [addPairs]; rw [w.pair_keeps_count, ih]

theorem addPairs_energy (w : PairWorld S K) (n : Nat) (s : S) :
    w.energy (addPairs w n s) = w.energy s + n * w.pairEnergy := by
  induction n with
  | zero => simp [addPairs]
  | succ n ih => simp only [addPairs]; rw [w.pair_energy, ih]; push_cast; constructive_arith

/-- **A pair of the other sign leaves no cheapest state.** If a pair's rest energy is below zero, then from any state,
adding pairs keeps the counts and lowers the energy past any bound: n pairs go below e for some n, whatever e is. -/
theorem negative_pair_runs_away (w : PairWorld S K) (hp : w.pairEnergy < 0) (s : S) (e : Int) :
    ∃ n, w.count (addPairs w n s) = w.count s ∧ w.energy (addPairs w n s) < e := by
  refine ⟨(w.energy s - e + 1).toNat, addPairs_count w _ s, ?_⟩
  rw [addPairs_energy]
  have h1 : ((w.energy s - e + 1).toNat : Int) ≥ w.energy s - e + 1 := Int.self_le_toNat _
  have h2 : ((w.energy s - e + 1).toNat : Int) ≥ 0 := Int.natCast_nonneg _
  have h3 : ((w.energy s - e + 1).toNat : Int) * w.pairEnergy ≤ ((w.energy s - e + 1).toNat : Int) * (-1) :=
    Int.mul_le_mul_of_nonneg_left (by constructive_linarith_cases) h2
  constructive_linarith_cases

/-- **One sign for pairs.** If every set of kept counts has a cheapest state, every pair that can be made freely has
rest energy at least zero. -/
theorem pair_energy_nonneg (w : PairWorld S K) (h : HasCheapest w) (s : S) : 0 ≤ w.pairEnergy := by
  obtain ⟨t, _, ht⟩ := h s
  have := ht (w.addPair t) (by rw [w.pair_keeps_count]; assumption)
  rw [w.pair_energy] at this
  constructive_linarith_cases

/-- **One sign for each kind.** If the antiparticle has the same rest energy m as the particle (its mirror twin), a
cheapest state for every set of kept counts forces m ≥ 0: no kind can carry negative mass. -/
theorem mass_nonneg (w : PairWorld S K) (h : HasCheapest w) (s : S) (m : Int) (hm : w.pairEnergy = 2 * m) :
    0 ≤ m := by
  have := pair_energy_nonneg w h s
  constructive_linarith_cases

/-- **Not enough on its own (kept miss).** The rule only bounds the sign: a world whose pairs cost 2 has a cheapest
state in every sector (here, the states are pair numbers and the empty one is cheapest), so the rule allows every
nonnegative mass and picks none. -/
def countingWorld (m : Nat) : PairWorld Nat Unit where
  count := fun _ => ()
  energy := fun n => n * (2 * m)
  addPair := fun n => n + 1
  pairEnergy := 2 * m
  pair_keeps_count := fun _ => rfl
  pair_energy := fun n => by push_cast; constructive_arith

theorem countingWorld_hasCheapest (m : Nat) : HasCheapest (countingWorld m) := by
  intro s
  refine ⟨0, rfl, fun u _ => ?_⟩
  show ((0 : Nat) : Int) * (2 * (m : Int)) ≤ (u : Int) * (2 * (m : Int))
  have : (0 : Int) ≤ (u : Int) * (2 * (m : Int)) := Int.mul_nonneg (Int.natCast_nonneg _) (by constructive_linarith_cases)
  simpa using this

/-! ### Finite worlds: what finitely many states give, and what they don't -/

/-- Every entry of a list is at most the sum of the entries' sizes. -/
theorem natAbs_le_sum {α : Type} (f : α → Int) :
    ∀ (l : List α) (x : α), x ∈ l → (f x).natAbs ≤ (l.map (fun y => (f y).natAbs)).sum
  | [], _, h => by cases h
  | y :: l, x, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · constructive_linarith_cases
    · have := natAbs_le_sum f l x h; constructive_linarith_cases

/-- **Finitely many states have bounded energies.** With N states, every energy lies between −B and B, for B the sum
of the energies' sizes. -/
theorem finite_energies_bounded (N : Nat) (e : Fin N → Int) :
    ∃ B : Int, ∀ i, e i ≤ B ∧ -B ≤ e i := by
  refine ⟨((List.finRange N).map (fun y => (e y).natAbs)).sum, fun i => ?_⟩
  have h := Int.ofNat_le.mpr (natAbs_le_sum e (List.finRange N) i (List.mem_finRange i))
  have h2 : e i ≤ (e i).natAbs := Int.le_natAbs
  have h3 : -e i ≤ (-e i).natAbs := Int.le_natAbs
  rw [Int.natAbs_neg] at h3
  exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- **Bounded energies and pairs that can always be added: the pairs are free.** If every energy lies between −B and
B and a pair can be added to every state, then 2B + 1 pairs would move the energy by more than 2B unless a pair costs
nothing. -/
theorem bounded_world_free_pairs (w : PairWorld S K) (B : Int) (hB : ∀ s, w.energy s ≤ B ∧ -B ≤ w.energy s)
    (s : S) : w.pairEnergy = 0 := by
  have hs := hB s
  have hn := hB (addPairs w (2 * B + 1).toNat s)
  rw [addPairs_energy] at hn
  have h2 : ((2 * B + 1).toNat : Int) = 2 * B + 1 := Int.toNat_of_nonneg (by constructive_linarith_cases)
  rw [h2] at hn
  refine Decidable.byContradiction fun hp => ?_
  rcases (by constructive_linarith_cases : 1 ≤ w.pairEnergy ∨ w.pairEnergy ≤ -1) with h | h
  · have := Int.mul_le_mul_of_nonneg_left h (by constructive_linarith_cases : (0:Int) ≤ 2 * B + 1); constructive_linarith_cases
  · have := Int.mul_le_mul_of_nonneg_left h (by constructive_linarith_cases : (0:Int) ≤ 2 * B + 1); constructive_linarith_cases

/-- **A finite world can't make pairs without limit unless they are free (kept miss).** With finitely many states, a
pair move that works on every state forces the pair's rest energy to be zero. So in a finite world, making pairs must
run out of room, and the runaway of `negative_pair_runs_away` can't happen inside one world. -/
theorem finite_world_free_pairs {N : Nat} (w : PairWorld (Fin N) K) (s : Fin N) : w.pairEnergy = 0 := by
  obtain ⟨B, hB⟩ := finite_energies_bounded N w.energy
  exact bounded_world_free_pairs w B hB s

/-- **With room for N pairs, a cheapest state exists whatever the sign (kept miss).** The states are the number of
pairs made, 0 to N, with energy j·p: if p ≥ 0 the empty state is cheapest, and if p < 0 the packed one is. Finiteness
gives a cheapest state for free, so on its own it can't fix the sign. -/
theorem packed_world_has_cheapest (N : Nat) (p : Int) :
    ∃ j, j ≤ N ∧ ∀ k, k ≤ N → (j : Int) * p ≤ k * p := by
  by_cases hp : 0 ≤ p
  · exact ⟨0, Nat.zero_le _, fun k _ => by simpa using Int.mul_nonneg (Int.natCast_nonneg k) hp⟩
  · refine ⟨N, Nat.le_refl _, fun k hk => ?_⟩
    have : (k : Int) ≤ N := by constructive_linarith_cases
    exact Int.mul_le_mul_of_nonpos_right this (by constructive_linarith_cases : p ≤ 0)

/-- **One floor for every size of world gives the sign back.** As the room N grows, the cheapest energy j·p (j ≤ N)
stays above one bound B for every N exactly when the pair's rest energy p is at least zero. This is the finite form of
"a cheapest state exists": one floor that doesn't depend on how big the world is. -/
theorem uniform_floor_iff (p : Int) :
    (∃ B : Int, ∀ N j : Nat, j ≤ N → B ≤ j * p) ↔ 0 ≤ p := by
  constructor
  · intro ⟨B, h⟩
    refine Decidable.byContradiction fun hp => ?_
    have hp : p ≤ -1 := by have := Int.not_le.mp hp; constructive_linarith_cases
    have h1 := h (-B + 1).toNat (-B + 1).toNat (Nat.le_refl _)
    have h2 : ((-B + 1).toNat : Int) ≥ -B + 1 := Int.self_le_toNat _
    have h3 : (((-B + 1).toNat : Nat) : Int) * p ≤ ((-B + 1).toNat : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg _)
    constructive_linarith_cases
  · intro hp
    exact ⟨0, fun _ j _ => Int.mul_nonneg (Int.natCast_nonneg j) hp⟩

/-! ## The same floor as axiom 3c: the tick's own pairs (Dec 19, 2026)

Axiom 3c says the quantity the tick keeps has a least value. On a line of cells that quantity is the motion squared
plus the pull's strength n times the stretch between neighbours at two ticks. Its own pairs are a kink and an
antikink in the stretch: a bump, one step up and one step down, which leaves the net stretch (the kept count) as it
was. So the field is a `PairWorld`, and 3c's floor is the floor step 4 above asked for, for every size of world. -/

section FieldPairs

/-- The sum of squares of a list of whole numbers. -/
def sumSq : List Int → Int
  | [] => 0
  | d :: s => d * d + sumSq s

/-- `sumSq` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem sumSq_eq_aggregate (l : List Int) : sumSq l = (CircleOp.chain 0 (l.map (fun d => d * d))).aggregate :=
  Moves.list_sum_eq_aggregate sumSq _ rfl (fun _ _ => rfl) l

/-- The net stretch: the sum of the stretches, the count a bump keeps. -/
def netStretch : List Int → Int
  | [] => 0
  | d :: s => d + netStretch s

/-- `netStretch` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem netStretch_eq_aggregate (l : List Int) : netStretch l = (CircleOp.chain 0 l).aggregate :=
  (Moves.list_sum_eq_aggregate netStretch (fun x => x) rfl (fun _ _ => rfl) l).trans (by rw [List.map_id'])

/-- Paired products of two lists of stretches, cell by cell (stops at the shorter). -/
def dot : List Int → List Int → Int
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: s, b :: t => a * b + dot s t

/-- **The tick's kept quantity on a line.** Plain words: the motion of every cell squared, plus n times each
neighbour stretch now multiplied by the same stretch a tick before. Formally: Σ v² + n·Σ dₜ₊₁·dₜ, the quantity round
16 of 4.4.29.32.1.4 found kept (`OwnZeroTick.keptQ` is it on the checkerboard). -/
def fieldKept (n : Int) (motion now before : List Int) : Int := sumSq motion + n * dot now before

theorem sumSq_zeros (k : Nat) : sumSq (List.replicate k 0) = 0 := by
  rw [sumSq_eq_aggregate, Moves.aggregate_map_congr 0 (g := fun _ => 0) fun d hd => by rw [(List.mem_replicate.mp hd).2]; rfl]
  exact Moves.LevelSets.aggregate_map_zero 0 _

theorem dot_self (s : List Int) : dot s s = sumSq s :=
  (Moves.list_sum_eq_aggregate (fun s => dot s s) _ rfl (fun _ _ => rfl) s).trans (sumSq_eq_aggregate s).symm

/-- **At rest the kept quantity is n·Σ stretch².** With no motion and the same stretches at both ticks. -/
theorem fieldKept_static (n : Int) (k : Nat) (s : List Int) :
    fieldKept n (List.replicate k 0) s s = n * sumSq s := by
  simp only [fieldKept, sumSq_zeros, dot_self]; constructive_ring

/-- **The mirror keeps it.** Flipping every value flips every motion and stretch, and the kept quantity is the same:
the antiparticle (the mirror image) costs what the particle costs. -/
theorem fieldKept_mirror (n : Int) (motion now before : List Int) :
    fieldKept n (motion.map (- ·)) (now.map (- ·)) (before.map (- ·)) = fieldKept n motion now before := by
  have hs : ∀ v : List Int, sumSq (v.map (- ·)) = sumSq v := by
    intro v; induction v with
    | nil => rfl
    | cons d v ih => simp only [List.map, sumSq, ih]; constructive_ring
  have hd : ∀ a b : List Int, dot (a.map (- ·)) (b.map (- ·)) = dot a b := by
    intro a; induction a with
    | nil => intro b; cases b <;> rfl
    | cons x a ih => intro b; cases b with
      | nil => rfl
      | cons y b => simp only [List.map, dot, ih]; constructive_ring
  simp only [fieldKept, hs, hd]

/-- **The field as a pair world.** States are the stretches of a line at rest; the kept count is the net stretch;
a pair is a bump, stretches 1 then −1, added at the line's end; its energy is the kept quantity at rest. -/
def fieldWorld (n : Int) : PairWorld (List Int) Int where
  count := netStretch
  energy s := n * sumSq s
  addPair s := 1 :: (-1) :: s
  pairEnergy := 2 * n
  pair_keeps_count s := by simp only [netStretch]; constructive_ring
  pair_energy s := by simp only [sumSq]; constructive_ring

/-- **A kink and an antikink cost the same.** Turning a step up into a step down leaves the energy unchanged. -/
theorem kink_antikink_same (n d : Int) (s : List Int) :
    (fieldWorld n).energy (d :: s) = (fieldWorld n).energy ((-d) :: s) := by
  show n * sumSq (d :: s) = n * sumSq ((-d) :: s)
  simp only [sumSq]; constructive_ring

theorem sumSq_nonneg (s : List Int) : 0 ≤ sumSq s := by
  rw [sumSq_eq_aggregate]
  refine Moves.aggregate_property_of_any_operation (fun a : Int => 0 ≤ a) (Int.le_refl 0) (fun a b ha hb => ?_) _ fun x hx => ?_
  · rw [CircleOp.circK_weight_zero]; exact Int.add_nonneg ha hb
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx; exact OrderedFieldFacts.mul_self_nonneg d

/-- **One floor for every size of world, exactly when 0 ≤ n.** The field's energy at rest is at least 0 on a line of
any length exactly when the pull's strength is at least zero; the bound 0 doesn't depend on the size. The pair [1, −1]
finds the edge. -/
theorem field_floor_iff (n : Int) : (∀ s, 0 ≤ (fieldWorld n).energy s) ↔ 0 ≤ n := by
  constructor
  · intro h
    have e := h [1, -1]
    have : (fieldWorld n).energy [1, -1] = 2 * n := by
      show n * sumSq [1, -1] = 2 * n
      simp only [sumSq]; constructive_ring
    rw [this] at e
    constructive_linarith
  · intro hn s
    show 0 ≤ n * sumSq s
    exact Int.mul_nonneg hn (sumSq_nonneg s)

/-- **Axiom 3c gives the field's pairs one sign of mass, the antiparticle's equal to the particle's.** With 3c's
floor (0 ≤ n, round 16), a kink costs n, its antikink the same, a pair 2n, and n ≥ 0: step 4's "one floor for every
size" and the antiparticle's equal mass, for the field's own pairs. -/
theorem field_pair_mass (n : Int) (h3c : 0 ≤ n) :
    (fieldWorld n).energy [1] = n ∧ (fieldWorld n).energy [-1] = n ∧ (fieldWorld n).pairEnergy = 2 * n ∧ 0 ≤ n := by
  refine ⟨?_, ?_, rfl, h3c⟩
  · show n * sumSq [1] = n; simp only [sumSq]; constructive_ring
  · show n * sumSq [-1] = n; simp only [sumSq]; constructive_ring

/-- **Miss kept: the field's pairs don't stay at rest.** At strength 1, a bump of height 1 at rest (neighbours 0)
turns to −1 on the next tick: 2·1 − 1 + 1·((0 − 1) + (0 − 1)) = −1. Only a straight line is at rest, so these pairs
are waves, not resting matter. -/
theorem bump_moves : 2 * (1 : Int) - 1 + 1 * ((0 - 1) + (0 - 1)) = -1 := by decide

end FieldPairs

end OneSignMass
