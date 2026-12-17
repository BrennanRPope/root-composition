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
  With 4.4.29.25's Bondi cycle (energy is what slows clocks, given that energy has weight), every mass then slows its
  clock the same way, and like offsets attract.

  Known math: the positive-energy condition and vacuum stability (no runaway pair creation; Bondi 1957 on negative
  mass); the antiparticle's equal mass (CPT). Ours: the core-Lean statement on the repo's kept counts.
-/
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
  | succ n ih => simp only [addPairs]; rw [w.pair_energy, ih]; push_cast; grind

/-- **A pair of the other sign leaves no cheapest state.** If a pair's rest energy is below zero, then from any state,
adding pairs keeps the counts and lowers the energy past any bound: n pairs go below e for some n, whatever e is. -/
theorem negative_pair_runs_away (w : PairWorld S K) (hp : w.pairEnergy < 0) (s : S) (e : Int) :
    ∃ n, w.count (addPairs w n s) = w.count s ∧ w.energy (addPairs w n s) < e := by
  refine ⟨(w.energy s - e + 1).toNat, addPairs_count w _ s, ?_⟩
  rw [addPairs_energy]
  have h1 : ((w.energy s - e + 1).toNat : Int) ≥ w.energy s - e + 1 := Int.self_le_toNat _
  have h2 : ((w.energy s - e + 1).toNat : Int) ≥ 0 := Int.natCast_nonneg _
  have h3 : ((w.energy s - e + 1).toNat : Int) * w.pairEnergy ≤ ((w.energy s - e + 1).toNat : Int) * (-1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) h2
  omega

/-- **One sign for pairs.** If every set of kept counts has a cheapest state, every pair that can be made freely has
rest energy at least zero. -/
theorem pair_energy_nonneg (w : PairWorld S K) (h : HasCheapest w) (s : S) : 0 ≤ w.pairEnergy := by
  obtain ⟨t, _, ht⟩ := h s
  have := ht (w.addPair t) (by rw [w.pair_keeps_count]; assumption)
  rw [w.pair_energy] at this
  omega

/-- **One sign for each kind.** If the antiparticle has the same rest energy m as the particle (its mirror twin), a
cheapest state for every set of kept counts forces m ≥ 0: no kind can carry negative mass. -/
theorem mass_nonneg (w : PairWorld S K) (h : HasCheapest w) (s : S) (m : Int) (hm : w.pairEnergy = 2 * m) :
    0 ≤ m := by
  have := pair_energy_nonneg w h s
  omega

/-- **Not enough on its own (kept miss).** The rule only bounds the sign: a world whose pairs cost 2 has a cheapest
state in every sector (here, the states are pair numbers and the empty one is cheapest), so the rule allows every
nonnegative mass and picks none. -/
def countingWorld (m : Nat) : PairWorld Nat Unit where
  count := fun _ => ()
  energy := fun n => n * (2 * m)
  addPair := fun n => n + 1
  pairEnergy := 2 * m
  pair_keeps_count := fun _ => rfl
  pair_energy := fun n => by push_cast; grind

theorem countingWorld_hasCheapest (m : Nat) : HasCheapest (countingWorld m) := by
  intro s
  refine ⟨0, rfl, fun u _ => ?_⟩
  show ((0 : Nat) : Int) * (2 * (m : Int)) ≤ (u : Int) * (2 * (m : Int))
  have : (0 : Int) ≤ (u : Int) * (2 * (m : Int)) := Int.mul_nonneg (Int.natCast_nonneg _) (by omega)
  simpa using this

end OneSignMass
