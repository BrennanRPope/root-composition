import CausalComposition
import RealityCheck

/-!
# Root Composition against Reality Check

Reality Check (https://github.com/BrennanRPope/reality-check) is a theory-neutral list of what we know about
reality. This file is Root Composition's answer sheet: one `Answer` per target id, with the evidence and the
Lean theorems behind it. Theorem names sit in double backticks, so this file stops compiling if one is renamed.

It is not part of `build.sh` (it needs the Reality Check sources). The workflow
`.github/workflows/reality-check.yml` hands it to Reality Check's reusable workflow, which builds the library,
compiles Reality Check next to it, runs `main` and publishes the score page, picture and badge to the
reality-check-results branch, on every push to main and once a day. A target counts as met only when it is
proved in Lean from the axioms; partly shown, checked, adapted, unproven and forced-fit answers stay open. Since the
Dec 5 review none was met until Dec 6, when L1 and L5 became the first (below). Reality Check audited and restated its targets later on Dec 5 (56 now count; M3, L6,
Q4 and T1 were merged into M7, L3, Q5 and T2, so this sheet no longer answers them; six more were added that
day, G10, G11, L7, Q10, Q11 and N6, so 62 counted, and all six are answered not yet; on
Dec 6, seven more were added for the gaps its regime grid showed, M14, F6, G13,
G14, Q12, T5 and K7, so 69 count, and all seven are answered not yet). L1 and L5 are proved for the pieces
handed over here (`l1`, `l5`). Since Dec 6, 2026 those pieces come from the speed ruler (C122,
`SpeedRuler`, page 4.1.5): a frame's clock and ruler read as one two-part value, a change of frame as a turn
that can't tell the frame's zero (C119), speed as cells per tick, and one observed constant, light's speed. The
ruler, the composition rule, light staying light, the clock rate and the boosts are then theorems, not Einstein's
and Bondi's formulas read in. The reading that a frame's own zero covers its state of motion, the relativity principle,
became part of axiom 2 on Dec 6, 2026, so L1 and L5 are met: the first
targets this sheet meets. T4's undoing is proved for the log as a closed system, but rests on axiom 6's tick, still
flagged, and the restated T4 also asks for spreading among coarse cells, which this sheet doesn't hand over, so it is
partly derived. The restated L4 asks for an influence travelling exactly at c, which this sheet's example
doesn't show, so that goal is not proved here. Labels follow docs/claims.csv; the claim ids are in the notes.

Since Dec 5, 2026 Reality Check grades a theory on the domains it claims to cover. Root Composition is graded on
every domain, so this sheet sets `unifies := true` (the standard it is held to, not a result): it is graded on every domain, which is every target (69 since Dec 6, 2026), and it
is also asked for the overlap tier (O1 black hole interiors, O2 the very early universe, O3 black hole entropy).
Those three are consistency requirements, not measurements, and are never counted in the score. All three are
answered not yet.

Each answer shows on the score page with a coloured label (since Dec 3, 2026): Derived (proved in Lean from
the axioms, the only one that counts), Partly derived (`.partly`, `.checked`), Adapted (`.adapted`, and
`.forcedFit`, the repo's FORCED FIT), Unproven (`.unproven`, the repo's unproven), Not yet. `origin` credits where
an idea first came from; an idea from elsewhere can still be Derived once it is proved in Lean from the axioms.
-/

namespace RootCompositionCheck

open RealityCheck

/-! ## The model: the pieces Root Composition hands over

Only what the axioms build is handed over. Constants: c = 1 (one cell per tick, C53; c's value is units, C114); the
theory fixes no ħ or k_B, so they are set to 1 as units only and no goal here leans on them.

Kinematics (Dec 6, 2026, the speed ruler, C122, page 4.1.5). A frame reads a step as t ticks of its clock and x
cells of its ruler, one two-part value t + x·u of the plane whose move u squares to 1/c² (the split plane; that
square is the one observed constant, and c = 1 here). A change to a moving frame is a turn at a cell, a rule that
can't tell the frame's zero, so it multiplies by one value of the plane (`SpeedRuler.frame_change_is_turn`, C119).
A velocity is named by D ≥ 0, how much its turn stretches the forward wall (`SpeedRuler.turnOf_plus`): D = 1 is
rest, and D = 0 is the wall itself, a ray of light (`SpeedRuler.clockRay`). Its speed is the ruler part of the turned
clock over its clock part (`SpeedRuler.speed`, cells per tick), composing two multiplies the stretches because
chaining turns multiplies values (`SpeedRuler.ray_mul`, `turnOf_mul`), which is the operation on the one-number
name (`SpeedRuler.ruler_is_operation`), and the clock rate 2D/(D² + 1) is one over the turn's clock part
(`SpeedRuler.turnOf_rate`, `clock_rate`), for turns of size one, which is what no time direction leaves
(`SpeedRuler.size_one_of_no_time_direction`). A boost acts on a step's reading by that turn (`ptBoost`).

Displacements, influences and histories come from the log (Dec 5, 2026). A displacement between two events of the
log is so many rows (ticks) and so many cells, kept in fractions so it can be scaled; its time is the rows, its
distance the cells, c = 1 cell per row. One event influences another when a change at the first, in a log written by
a local rule (each cell's next entry from its two neighbours' latest entries and its own entry one row back,
`GrownHelix.run`), changes the second. A history is such a log. Since Dec 6, 2026 a boost acts on a displacement,
as a frame's reading of it, by the plane's turn. It still leaves histories alone: a history here is a log on the
grid, and the grid has no exact boosts (smooth motion is the average over where the ticks fall, finding 18,
checked, not in Lean), so L2, which needs boosted histories and a rule for which histories are allowed, stays
unprovable rather than trivially true; with two directions only, so does L3. Speeds and distances are handed over
squared, as the kit asks since Dec 5, 2026. -/

/-- The theory's numbers: the project's own fractions (`Moves.Fraction`, page 9.2.5.7), pairs of whole numbers built
without choice, the numbers the library's theorems are about. An ordered field whose order can be decided, so Reality
Check's one number interface (`ConstructiveOrderedField`) takes it as is. -/
abbrev fractionScalars : Scalars := { S := Moves.Fraction }

/-- A velocity, named by D ≥ 0: how much the change to the moving frame stretches the forward wall
(`SpeedRuler.turnOf`); D = 0 is the wall itself, light (`SpeedRuler.clockRay`). -/
structure Vel where
  D : Moves.Fraction
  nonneg : 0 ≤ D

/-- A displacement between two events of the log: rows (ticks) and cells, in fractions so it can be scaled. -/
structure Pt where
  t : Moves.Fraction
  x : Moves.Fraction

def ptTime (d : Pt) : Moves.Fraction := d.t
def ptDist (d : Pt) : Moves.Fraction := LeaningHelix.Doppler.mag d.x
def ptInterval (d : Pt) : Moves.Fraction := -(d.t * d.t) + d.x * d.x

/-- One event influences another `n` rows later and `i` cells along: in some log written by a local rule, a change
at one cell of the first two rows changes that later cell. -/
def logInfluences (d : Pt) : Prop :=
  ∃ (n : Nat) (i : Int), d = ⟨((n : Int) : Moves.Fraction), (i : Moves.Fraction)⟩ ∧
    ∃ (α : Type) (F : α → α → α → α) (r0 r1 s0 s1 : Int → α),
      (∀ c, c ≠ 0 → r0 c = s0 c) ∧ (∀ c, c ≠ 0 → r1 c = s1 c) ∧
      GrownHelix.run F r0 r1 n i ≠ GrownHelix.run F s0 s1 n i

/-- A history: a log of numbers written by a local rule from its first two rows. -/
structure LogRun where
  F : Moves.Fraction → Moves.Fraction → Moves.Fraction → Moves.Fraction
  r0 : Int → Moves.Fraction
  r1 : Int → Moves.Fraction

/-- The change to the frame moving with D, on a step's reading (clock ticks, ruler cells): the plane's turn. -/
def ptBoost (D : Moves.Fraction) (d : Pt) : Pt :=
  ⟨(NumberJobs.pmul 0 1 ⟨d.t, d.x⟩ (SpeedRuler.turnOf 1 D)).x, (NumberJobs.pmul 0 1 ⟨d.t, d.x⟩ (SpeedRuler.turnOf 1 D)).y⟩

def ptAdd (a b : Pt) : Pt := ⟨a.t + b.t, a.x + b.x⟩
def ptScale (r : Moves.Fraction) (d : Pt) : Pt := ⟨r * d.t, r * d.x⟩

/-- `year` is the length of a year in the theory's unit of time; the theory fixes none, so it is 1 as a unit only
and no goal here leans on it. -/
def consts : Constants fractionScalars := { c := 1, hbar := 1, kB := 1, year := 1 }

def kin : Kinematics fractionScalars where
  Vel := Vel
  add u v := ⟨u.D * v.D, OrderedFieldFacts.mul_nonneg u.nonneg v.nonneg⟩
  speedSq v := SpeedRuler.speed (SpeedRuler.clockRay v.D) * SpeedRuler.speed (SpeedRuler.clockRay v.D)
  clockRate v := SpeedRuler.rate v.D
  Disp := Pt
  dadd := ptAdd
  smul := ptScale
  time := ptTime
  distSq d := ptDist d * ptDist d
  interval := ptInterval
  influences := logInfluences
  boost v d := ptBoost v.D d
  History := LogRun
  steps _ := []
  allowed _ := True
  boostHistory _ h := h

/-! ## The log as a closed system (Dec 5, 2026)

For T4 the sheet hands over the log as a closed system. A state is two consecutive rows of values on one dial, all
off the wall, together with the pull the cells feel. One tick writes each cell's next entry from its last two and
the pull read off the current row, next = now ∘ step ∘ pull with step = now ∘ undo(before): the form axiom 2's own
zero and own rest give a two-entry tick (`OwnZeroTick.tick_from_zero`, `NoSharedZero.rezero_is_mult`, C121). The pull is any
function of the current row that stays off the wall; it is not asked to be a meeting, so nothing here uses that
reading. The operation's self-writing rule next ∘ prev = left ∘ right (`GrownHelix.writes`, C28) is the case where
the pull is one meeting with the two neighbours (`meeting_tick_writes`). No finite list of states, coarse cells or
erasing heat are handed over (the list is empty), so T2 and T3 stay unprovable. -/

/-- The undo of `a` on dial `k`: the element whose slope is the reciprocal of a's. -/
def undoK (k a : Moves.Fraction) : Moves.Fraction := -a / (1 + k * a)

theorem undoK_undoes (k a : Moves.Fraction) (h : 1 + k * a ≠ 0) : CircleOp.circK k a (undoK k a) = 0 := by
  rw [undoK, ← CircleOp.inverse_ofSlopeNeZero_eq_div k a h]; exact CircleOp.InvertibleOnDial.comp_inverse _

theorem undoK_lift (k a : Moves.Fraction) (h : 1 + k * a ≠ 0) : (1 + k * undoK k a) * (1 + k * a) = 1 := by
  unfold undoK; constructive_arith

theorem undoK_off (k a : Moves.Fraction) (h : 1 + k * a ≠ 0) : 1 + k * undoK k a ≠ 0 := by
  have := undoK_lift k a h
  intro z; rw [z, OrderedFieldFacts.zero_mul] at this; exact Moves.Fraction.zero_ne_one this

theorem circK_off (k a b : Moves.Fraction) (ha : 1 + k * a ≠ 0) (hb : 1 + k * b ≠ 0) : 1 + k * CircleOp.circK k a b ≠ 0 := by
  rw [CircleOp.slope_of_circK_equal_product_of_slopes]
  intro z; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z
  · exact ha z
  · exact hb z

/-- One cell's tick: next = now ∘ now ∘ pull ∘ undo(before), which is now ∘ step ∘ pull with step = now ∘ undo(before). -/
def tickNext (k now before w : Moves.Fraction) : Moves.Fraction :=
  CircleOp.circK k (CircleOp.circK k (CircleOp.circK k now now) w) (undoK k before)

/-- The tick in the library's undo-free form: next ∘ before = (now ∘ now) ∘ pull. -/
theorem tickNext_writes (k now before w : Moves.Fraction) (h : 1 + k * before ≠ 0) :
    GrownHelix.writes k (tickNext k now before w) before (CircleOp.circK k now now) w := by
  unfold GrownHelix.writes tickNext
  rw [CircleOp.circK_assoc, CircleOp.circK_comm k (undoK k before) before, undoK_undoes k before h,
    CircleOp.circK_zero]

/-- Off the wall stays off the wall: the slopes multiply. -/
theorem tickNext_off (k now before w : Moves.Fraction) (hn : 1 + k * now ≠ 0) (hb : 1 + k * before ≠ 0)
    (hw : 1 + k * w ≠ 0) : 1 + k * tickNext k now before w ≠ 0 :=
  circK_off k _ _ (circK_off k _ _ (circK_off k _ _ hn hn) hw) (undoK_off k before hb)

/-- The tick is its own mirror (`GrownHelix.writes_mirror`): run from the new entry it gives back the old one
(`GrownHelix.writes_prev_unique`), whatever the pull. -/
theorem tickNext_back (k now before w : Moves.Fraction) (hn : 1 + k * now ≠ 0) (hb : 1 + k * before ≠ 0)
    (hw : 1 + k * w ≠ 0) : tickNext k now (tickNext k now before w) w = before := by
  have hx := tickNext_off k now before w hn hb hw
  have w1 := tickNext_writes k now before w hb
  have w2 := tickNext_writes k now (tickNext k now before w) w hx
  have m := (GrownHelix.writes_mirror k _ _ _ w).mp w2
  exact GrownHelix.writes_prev_unique k (tickNext k now before w) (undoK k (tickNext k now before w)) _ _ _ w
    (undoK_undoes k _ hx) m w1

/-- With the pull one meeting with the two neighbours, (left ∘ undo now) ∘ (right ∘ undo now), the tick is the
operation's self-writing rule next ∘ before = left ∘ right (C28). -/
theorem meeting_tick_writes (k now before l r : Moves.Fraction) (hn : 1 + k * now ≠ 0) (hb : 1 + k * before ≠ 0) :
    GrownHelix.writes k
      (tickNext k now before (CircleOp.circK k (CircleOp.circK k l (undoK k now)) (CircleOp.circK k r (undoK k now))))
      before l r := by
  have h := tickNext_writes k now before
    (CircleOp.circK k (CircleOp.circK k l (undoK k now)) (CircleOp.circK k r (undoK k now))) hb
  unfold GrownHelix.writes at h ⊢
  rw [h]
  have u := undoK_undoes k now hn
  have e : CircleOp.circK k (CircleOp.circK k now now)
      (CircleOp.circK k (CircleOp.circK k l (undoK k now)) (CircleOp.circK k r (undoK k now)))
      = CircleOp.circK k (CircleOp.circK k l r)
          (CircleOp.circK k (CircleOp.circK k now (undoK k now)) (CircleOp.circK k now (undoK k now))) := by
    rw [CircleOp.circK_circK_circK_comm k l _ r _, CircleOp.circK_comm, CircleOp.circK_assoc,
      CircleOp.circK_circK_circK_comm k _ _ now now, CircleOp.circK_comm k _ now]
  rw [e, u, CircleOp.circK_zero, CircleOp.circK_zero]

/-- A closed system: two consecutive rows of the log on dial `k`, every entry off the wall, and the pull each cell
feels, read off the current row and staying off the wall. -/
structure LogState where
  k : Moves.Fraction
  pull : (Int → Moves.Fraction) → Int → Moves.Fraction
  prev : Int → Moves.Fraction
  cur : Int → Moves.Fraction
  pullOff : ∀ c, (∀ i, 1 + k * c i ≠ 0) → ∀ i, 1 + k * pull c i ≠ 0
  prevOff : ∀ i, 1 + k * prev i ≠ 0
  curOff : ∀ i, 1 + k * cur i ≠ 0

theorem LogState.ext' (a b : LogState) (hk : a.k = b.k) (hf : a.pull = b.pull) (hp : a.prev = b.prev)
    (hc : a.cur = b.cur) : a = b := by
  cases a; cases b; simp only at hk hf hp hc; subst hk; subst hf; subst hp; subst hc; rfl

/-- One tick: write the next row, drop the oldest. -/
def logStep (s : LogState) : LogState where
  k := s.k
  pull := s.pull
  prev := s.cur
  cur := fun i => tickNext s.k (s.cur i) (s.prev i) (s.pull s.cur i)
  pullOff := s.pullOff
  prevOff := s.curOff
  curOff := fun i => tickNext_off s.k _ _ _ (s.curOff i) (s.prevOff i) (s.pullOff s.cur s.curOff i)

/-- The same tick run the other way: write the row before, drop the newest. -/
def logBack (s : LogState) : LogState where
  k := s.k
  pull := s.pull
  prev := fun i => tickNext s.k (s.prev i) (s.cur i) (s.pull s.prev i)
  cur := s.prev
  pullOff := s.pullOff
  prevOff := fun i => tickNext_off s.k _ _ _ (s.prevOff i) (s.curOff i) (s.pullOff s.prev s.prevOff i)
  curOff := s.prevOff

def thermo : Thermo fractionScalars where
  Micro := LogState
  step := logStep
  micros := []
  cell _ := 0
  startCell := 0
  eraseHeat _ := 0

def model : Model := { sc := fractionScalars, consts := some consts, kin := some kin, thermo := some thermo }

/-! ## L1 and L5 through the speed ruler (Dec 6, 2026) -/

open SpeedRuler in
theorem below {v : Vel} (h : kin.speedSq v < consts.c * consts.c) : 0 < v.D := by
  have h1 : v.D ≠ 0 := (ray_speed_sq_lt v.D).mp h
  rcases OrderedFieldFacts.lt_or_eq_of_le v.nonneg with h2 | h2
  · exact h2
  · exact absurd h2.symm h1

open SpeedRuler in
theorem below_of {D : Moves.Fraction} (h : 0 < D) : speed (clockRay D) * speed (clockRay D) < 1 * 1 :=
  (ray_speed_sq_lt D).mpr (OrderedFieldFacts.ne_of_gt h)

open SpeedRuler in
/-- Chaining two rays leaves a clock part. -/
theorem chain_clock (D E : Moves.Fraction) : (NumberJobs.pmul 0 1 (clockRay D) (clockRay E)).x ≠ 0 := by
  rw [ray_mul]
  show 2 * (clockRay (D * E)).x ≠ 0
  intro h0
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h0 with h1 | h1
  · exact absurd h1 (by decide +kernel)
  · exact ray_clock (D * E) h1

open SpeedRuler in
/-- The kit's way of composing, multiplying the stretches, is chaining the two turns. -/
theorem add_is_chain (u v : Vel) :
    kin.speedSq (kin.add u v) =
      speed (NumberJobs.pmul 0 1 (clockRay u.D) (clockRay v.D)) * speed (NumberJobs.pmul 0 1 (clockRay u.D) (clockRay v.D)) := by
  show speed (clockRay (u.D * v.D)) * speed (clockRay (u.D * v.D)) = _
  rw [ray_chain_speed]

open SpeedRuler in
theorem speed_ray_two : speed (clockRay 2) = 3 / 5 := by decide +kernel

open SpeedRuler in
theorem speed_ray_four : speed (clockRay (2 * 2)) = 15 / 17 := by decide +kernel

open SpeedRuler in
/-- L1 (as restated Dec 5, 2026, on squared speeds), through the speed ruler: light is the ray on the wall
(D = 0), slower rays are the ones of positive size, the wall absorbs (so light chained with anything slower is
light), sizes multiply (so slow chained with slow is slow), and two turns by D = 2 chain to one faster than either
(3/5 and 3/5 make 15/17). -/
theorem l1 : Statement .L1 model := by
  show Goals.L1 consts kin
  refine ⟨show (0:Moves.Fraction) < 1 by decide +kernel, ⟨⟨0, by decide +kernel⟩, ?_⟩, ⟨⟨2, by decide +kernel⟩, ?_⟩, ?_, ?_,
    ⟨⟨2, by decide +kernel⟩, ⟨2, by decide +kernel⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact (ray_speed_sq_eq 0).mpr rfl
  · refine ⟨?_, below_of (by decide +kernel)⟩
    show (0:Moves.Fraction) < speed (clockRay 2) * speed (clockRay 2)
    rw [speed_ray_two]; decide +kernel
  · intro u v _ hv
    show kin.speedSq (kin.add u v) = 1 * 1
    rw [add_is_chain u v, pmul_comm 0 1 (clockRay u.D) (clockRay v.D)]
    exact light_stays_light 1 1 (by decide +kernel) (clockRay v.D) (clockRay u.D) (ray_clock v.D) (chain_clock v.D u.D) hv
  · intro u v hu hv
    show kin.speedSq (kin.add u v) < 1 * 1
    rw [add_is_chain u v]
    exact (below_light_iff 1 1 (by decide +kernel) _ (chain_clock u.D v.D)).mpr
      (below_chain 1 _ _ ((below_light_iff 1 1 (by decide +kernel) _ (ray_clock u.D)).mp hu)
        ((below_light_iff 1 1 (by decide +kernel) _ (ray_clock v.D)).mp hv))
  · exact below_of (by decide +kernel)
  · exact below_of (by decide +kernel)
  · show speed (clockRay 2) * speed (clockRay 2) < speed (clockRay (2 * 2)) * speed (clockRay (2 * 2))
    rw [speed_ray_two, speed_ray_four]; decide +kernel
  · show speed (clockRay 2) * speed (clockRay 2) < speed (clockRay (2 * 2)) * speed (clockRay (2 * 2))
    rw [speed_ray_two, speed_ray_four]; decide +kernel

theorem tol_nn : (0:Moves.Fraction) ≤ 5 * (1 * 1) := by decide +kernel

/-- On a line, a displacement with no space part has x = 0. -/
theorem no_dist {d : Pt} (h : ptDist d * ptDist d = 0) : d.x = 0 := by
  have h0 : ptDist d = 0 := by
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h with h | h <;> exact h
  unfold ptDist LeaningHelix.Doppler.mag at h0
  split at h0
  · constructive_arith
  · exact h0

open SpeedRuler in
theorem speed_ray_75 : speed (clockRay (7 / 5)) = 12 / 37 := by decide +kernel

open SpeedRuler in
/-- L5 (as restated Dec 5, 2026), through the speed ruler: the turn by D = 7/5 moves at 12/37 of light speed
(0.324c); the clock of a size-one turn runs at 2D/(D² + 1), positive below light, with rate² = 1 − speed² exactly
(`SpeedRuler.clock_rate`), so inside the measured window; and that rate is the one the boost gives: a resting
clock's tick, read from the moving frame, lasts 1/rate as long (`SpeedRuler.clock_line`). -/
theorem l5 : Statement .L5 model := by
  show Goals.L5 consts kin
  refine ⟨show (0:Moves.Fraction) < 1 by decide +kernel, ⟨⟨7 / 5, by decide +kernel⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show (1024:Moves.Fraction) * (1 * 1) ≤ 10000 * (speed (clockRay (7 / 5)) * speed (clockRay (7 / 5)))
    rw [speed_ray_75]; decide +kernel
  · show (10000:Moves.Fraction) * (speed (clockRay (7 / 5)) * speed (clockRay (7 / 5))) ≤ 1225 * (1 * 1)
    rw [speed_ray_75]; decide +kernel
  · intro v hv
    exact rate_pos v.D (below hv)
  · intro v _ h2
    have hD : v.D ≠ 0 := by
      apply (ray_speed_sq_lt v.D).mp
      have h3 : (10000:Moves.Fraction) * (speed (clockRay v.D) * speed (clockRay v.D)) ≤ 1225 * (1 * 1) := h2
      generalize speed (clockRay v.D) * speed (clockRay v.D) = s at h3 ⊢
      constructive_arith
    have e : rate v.D * rate v.D * (1 * 1) =
        1 * 1 - speed (clockRay v.D) * speed (clockRay v.D) := by rw [rate_sq_ray v.D hD]; constructive_ring
    exact NearPart.of_eq (sc := fractionScalars) e tol_nn
  · intro v d hv hd
    have hD : v.D ≠ 0 := OrderedFieldFacts.ne_of_gt (below hv)
    have hx : d.x = 0 := no_dist hd
    show (NumberJobs.pmul 0 1 ⟨d.t, d.x⟩ (turnOf 1 v.D)).x * rate v.D = d.t
    rw [hx, clock_line, ← turnOf_rate 1 v.D hD]
    have hne : (turnOf 1 v.D).x ≠ 0 := by
      have hp : v.D * v.D + 1 ≠ 0 := by have := OrderedFieldFacts.mul_self_nonneg v.D; constructive_arith
      unfold turnOf; simp only; intro h0
      have : (v.D * v.D + 1) / (2 * v.D) * (2 * v.D) = v.D * v.D + 1 :=
        OrderedFieldFacts.div_mul_cancel (by constructive_arith)
      rw [h0] at this; constructive_arith
    simp only
    generalize (turnOf 1 v.D).x = a at *
    constructive_arith

/-! L4 (Dec 5, 2026). Reality Check restated the goal to ask also for an influence that travels exactly at c.
Counted from the log's first row, the sheet's example covers one cell in two rows, so that clause is not shown and
the proof of the old goal (`l4`) was taken off the sheet. The cone itself, one cell per row, stays proved in the
library (`GrownHelix.light_cone`). -/

/-- A log whose tick changes it: dial 0, no pull, the row before all 0 and the current row all 1. -/
def movingLog : LogState where
  k := 0
  pull := fun _ _ => 0
  prev := fun _ => 0
  cur := fun _ => 1
  pullOff := fun _ _ _ => show (1:Moves.Fraction) + 0 * 0 ≠ 0 by decide +kernel
  prevOff := fun _ => show (1:Moves.Fraction) + 0 * 0 ≠ 0 by decide +kernel
  curOff := fun _ => show (1:Moves.Fraction) + 0 * 1 ≠ 0 by decide +kernel

/-- Its tick moves the current row into the row before, so the state changes (Reality Check's T4 asks for a step
that does something, since Dec 5, 2026). -/
theorem movingLog_moves : logStep movingLog ≠ movingLog := by
  intro e
  have h := congrFun (congrArg LogState.prev e) 0
  have : (1 : Moves.Fraction) = 0 := h
  exact Moves.Fraction.zero_ne_one this.symm

/-! T4 (Dec 12, 2026). Reality Check tightened T4 on Dec 6, 2026 to ask also that an ordered start (every listed state
of one coarse cell) spreads among cells before it is undone. This sheet hands over no list of states or cells, so
that clause is not shown and the proof of the old goal (`t4`) was taken off the sheet. The undoing half stays
proved here (`log_undone`), and the tick changes the state (`movingLog_moves`). -/

/-- The log's tick is undone exactly, by the same tick run the other way, on both sides, for every pull. -/
theorem log_undone : ∀ x, logBack (logStep x) = x ∧ logStep (logBack x) = x := by
  intro x
  refine ⟨?_, ?_⟩
  · refine LogState.ext' (logBack (logStep x)) x rfl rfl ?_ rfl
    funext i
    exact tickNext_back x.k _ _ _ (x.curOff i) (x.prevOff i) (x.pullOff x.cur x.curOff i)
  · refine LogState.ext' (logStep (logBack x)) x rfl rfl rfl ?_
    funext i
    exact tickNext_back x.k _ _ _ (x.prevOff i) (x.curOff i) (x.pullOff x.prev x.prevOff i)

/-! ## The two-target test asks for the same as G5 and G13

Page 4.1.7.8 has an acceptance test in which one count of ticks has to give a clock's gain (G5) and a neutron's phase
(G13). It is in the ordinary build, which doesn't have Reality Check, so it says the two targets in the project's own
fractions. Here it is proved that they ask for the same, on both sides. No answer below rests on this, and no label changes: the test is passed
only in part, with a proposed rule that is under review (docs/AXIOMS.md). -/

/-- The clock half of the test as Reality Check's pieces: a place is a height, its potential is the fall rate times the height,
and a clock's rate there is `rate`. The pieces that G5 doesn't read are left empty. -/
def clocksAtHeights (fallRate : Moves.Fraction) (rate : Moves.Fraction → Moves.Fraction) : Gravity fractionScalars where
  Body := Unit
  Start := Unit
  accel _ _ := (0 : Moves.Fraction)
  pull _ _ _ _ := (0 : Moves.Fraction)
  Place := Moves.Fraction
  potential height := fallRate * height
  clockRate := rate
  waveSpeed := (0 : Moves.Fraction)
  Mode := Unit
  madd _ _ := ()
  msmul _ _ := ()
  turnMode _ _ _ := ()

/-- One model for both targets, read off one count, as on page 4.1.7.8. -/
def modelOfCount (experiment : TwoTargetTest.Experiment) (count : Moves.Fraction → SpeedRuler.V → Moves.Fraction) : Model where
  sc := fractionScalars
  consts := some { c := experiment.speedOfLight, hbar := (1 : Moves.Fraction), kB := (1 : Moves.Fraction), year := (1 : Moves.Fraction) }
  grav := some (clocksAtHeights experiment.fallRate fun height => count height SpeedRuler.tick)
  predict key := if key = "G13" then some (TwoTargetTest.neutronNumber experiment count) else none

/-- The test's clock target asks for the same as G5. -/
theorem meetsClockTarget_iff_g5 (experiment : TwoTargetTest.Experiment) (count : Moves.Fraction → SpeedRuler.V → Moves.Fraction) :
    TwoTargetTest.MeetsClockTarget experiment.speedOfLight experiment.fallRate (fun height => count height SpeedRuler.tick) ↔ Statement .G5 (modelOfCount experiment count) := by
  have million : (ofInt (sc := fractionScalars) (10 ^ 6) : Moves.Fraction) = 1000000 := by decide +kernel -- Reality Check's million, written out
  constructor
  · intro ⟨moves, nought, weak, allowance, near⟩
    refine ⟨moves, nought, weak, allowance, fun high low most above below => ?_⟩
    show NearPart (sc := fractionScalars) (10 ^ 6) _ _ _
    unfold NearPart; rw [million]; exact near high low most above below
  · intro ⟨moves, nought, weak, allowance, near⟩
    refine ⟨moves, nought, weak, allowance, fun high low most above below => ?_⟩
    have read : NearPart (sc := fractionScalars) (10 ^ 6) _ _ _ := near high low most above below
    unfold NearPart at read; rw [million] at read; exact read

/-- The test's neutron target asks for the same as G13. -/
theorem meetsNeutronTarget_iff_g13 (experiment : TwoTargetTest.Experiment) (count : Moves.Fraction → SpeedRuler.V → Moves.Fraction) :
    TwoTargetTest.MeetsNeutronTarget (TwoTargetTest.neutronNumber experiment count) ↔ Statement .G13 (modelOfCount experiment count) := Iff.rfl

/-! ## The level-ground test asks for the same as L5 and Q22

Page 4.1.7.9 has an acceptance test in which one count of ticks has to give a moving clock's slowing (L5) and the spacing of a slow
electron's stripes (Q22). As above, it says them in the project's own fractions, and here it is proved that they ask for the same. No answer
below rests on this, and no label changes: the test is passed with a proposed rule that is under review (docs/AXIOMS.md). -/

/-- The moving clock half of the test as Reality Check's pieces: a clock's rate is `perTime`, read on the leg of one tick. What a speed and a
change of observer are is page 4.1.5's. The pieces that L5 doesn't read are left empty. -/
def clocksThatMove (perTime : SpeedRuler.V → Moves.Fraction) : Kinematics fractionScalars where
  Vel := Vel
  add u v := ⟨u.D * v.D, OrderedFieldFacts.mul_nonneg u.nonneg v.nonneg⟩
  speedSq v := SpeedRuler.speed (SpeedRuler.clockRay v.D) * SpeedRuler.speed (SpeedRuler.clockRay v.D)
  clockRate v := perTime (SpeedRuler.turnOf 1 v.D)
  Disp := SpeedRuler.V
  dadd a b := ⟨a.x + b.x, a.y + b.y⟩
  smul r d := ⟨r * d.x, r * d.y⟩
  time d := d.x
  distSq d := d.y * d.y
  interval d := d.y * d.y - d.x * d.x
  influences _ := False
  boost v d := NumberJobs.pmul 0 1 d (SpeedRuler.turnOf 1 v.D)
  History := Unit
  steps _ := []
  allowed _ := False
  boostHistory _ h := h

/-- One model for both targets, from the two readings of one crowd, as on page 4.1.7.9. -/
def modelOfReadings (perTime perPlace : SpeedRuler.V → Moves.Fraction) : Model where
  sc := fractionScalars
  consts := some consts
  kin := some (clocksThatMove perTime)
  predict key := if key = "Q22" then some (LevelGroundTest.slowStripe perPlace) else none

/-- The test's moving clock target asks for the same as L5. -/
theorem meetsMovingClockTarget_iff_l5 (perTime perPlace : SpeedRuler.V → Moves.Fraction) :
    LevelGroundTest.MeetsMovingClockTarget perTime ↔ Statement .L5 (modelOfReadings perTime perPlace) := by
  have billion : (ofInt (sc := fractionScalars) (10 ^ 9) : Moves.Fraction) = 1000000000 := by decide +kernel
  have one : (1 : Moves.Fraction) * 1 = 1 := by decide +kernel
  show _ ↔ Goals.L5 consts (clocksThatMove perTime)
  constructor
  · intro ⟨⟨stretch, nonneg, low, high⟩, above, near, back⟩
    refine ⟨show (0 : Moves.Fraction) < 1 by decide +kernel, ⟨⟨stretch, nonneg⟩, ?_, ?_⟩, fun v slow => ?_, fun v lower upper => ?_, fun v d slow level => ?_⟩
    · show (1024 : Moves.Fraction) * (1 * 1) ≤ _
      rw [one, Moves.Fraction.mul_one]; exact low
    · show _ ≤ (1225 : Moves.Fraction) * (1 * 1)
      rw [one, Moves.Fraction.mul_one]; exact high
    · have slow : _ < (1 : Moves.Fraction) * 1 := slow
      rw [one] at slow; exact above v.D v.nonneg slow
    · have lower : (1089 : Moves.Fraction) * (1 * 1) ≤ _ := lower
      have upper : _ ≤ (1225 : Moves.Fraction) * (1 * 1) := upper
      rw [one, Moves.Fraction.mul_one] at lower upper
      show NearPart (sc := fractionScalars) (10 ^ 9) (_ * _ * ((1 : Moves.Fraction) * 1)) ((1 : Moves.Fraction) * 1 - _) ((5 : Moves.Fraction) * (1 * 1))
      unfold NearPart; rw [billion, one, Moves.Fraction.mul_one, Moves.Fraction.mul_one]
      exact near v.D v.nonneg lower upper
    · have slow : _ < (1 : Moves.Fraction) * 1 := slow
      rw [one] at slow
      have still : d.y = 0 := by
        have level : d.y * d.y = 0 := level
        rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero level with h | h <;> exact h
      have same : d = ⟨d.x, 0⟩ := NumberJobs.Pl.ext rfl still
      rw [same]; exact back v.D v.nonneg slow d.x
  · intro ⟨_, ⟨v, low, high⟩, above, near, back⟩
    have low : (1024 : Moves.Fraction) * (1 * 1) ≤ _ := low
    have high : _ ≤ (1225 : Moves.Fraction) * (1 * 1) := high
    rw [one, Moves.Fraction.mul_one] at low high
    refine ⟨⟨v.D, v.nonneg, low, high⟩, fun stretch nonneg slow => ?_, fun stretch nonneg lower upper => ?_, fun stretch nonneg slow wait => ?_⟩
    · exact above ⟨stretch, nonneg⟩ (show _ < (1 : Moves.Fraction) * 1 by rw [one]; exact slow)
    · have read : NearPart (sc := fractionScalars) (10 ^ 9) (_ * _ * ((1 : Moves.Fraction) * 1)) ((1 : Moves.Fraction) * 1 - _) ((5 : Moves.Fraction) * (1 * 1)) :=
        near ⟨stretch, nonneg⟩ (show (1089 : Moves.Fraction) * (1 * 1) ≤ _ by rw [one, Moves.Fraction.mul_one]; exact lower) (show _ ≤ (1225 : Moves.Fraction) * (1 * 1) by rw [one, Moves.Fraction.mul_one]; exact upper)
      unfold NearPart at read; rw [billion, one, Moves.Fraction.mul_one, Moves.Fraction.mul_one] at read; exact read
    · exact back ⟨stretch, nonneg⟩ ⟨wait, 0⟩ (show _ < (1 : Moves.Fraction) * 1 by rw [one]; exact slow) (show (0 : Moves.Fraction) * 0 = 0 by decide +kernel)

/-- The test's slow electron target asks for the same as Q22. -/
theorem meetsSlowElectronTarget_iff_q22 (perTime perPlace : SpeedRuler.V → Moves.Fraction) :
    LevelGroundTest.MeetsSlowElectronTarget (LevelGroundTest.slowStripe perPlace) ↔ Statement .Q22 (modelOfReadings perTime perPlace) := Iff.rfl

def answers : List Answer := [
  -- Matter and particles
  { id := "M1", evidence := .partly,
    proofs := [``LeaningHelix.Walker.step_keeps, ``LeaningHelix.Walker.tick_square, ``LeaningHelix.Walker.speed_below],
    origin := "the Feynman checkerboard (Feynman and Hibbs 1965) and quantum walks (Meyer 1996)",
    note := "Kept turns last on a cold net but never move (C75, C99); on a warm net they move but none lasts, and no travelling bump keeps its shape (4.4.29.33, C100). The light-speed writer with a turn weight both lasts and moves in a counted sense (Dec 5): one tick keeps its total weight on a ring, and every wave in it moves below light speed (proved). Its shape spreads, as a free electron's does, it rests on axiom 6's tick and axiom 7's complex values (both flagged), and nothing yet bars it from decaying into lighter things, so not yet derived." },
  { id := "M2", evidence := .partly, proofs := [``KeptTurns.cheapest_cannot_decay],
    note := "The cheapest kept turn cannot decay (proved). No half-lives or exponential decay yet." },
  { id := "M4", evidence := .forcedFit,
    origin := "the quark model (Gell-Mann and Zweig, 1964)",
    note := "Turn counts are whole by construction; charge in thirds comes from three coils chosen to match (C94, forced fit)." },
  { id := "M5", evidence := .partly,
    proofs := [``Whirl.two_pi_lift, ``Whirl.four_pi_lift, ``LeaningHelix.Zigzag.space_wave, ``LeaningHelix.Zigzag.one_plane_too_small],
    origin := "Dirac (1928)",
    note := "A held turn flips at one full turn and returns at two (proved). The light-speed writer's turning arrays, built from the operation's turns and their undo, need four real parts in full space, Dirac's four-part form (proved, Dec 4; built on flagged axiom 6's undo). A writer that lasts and moves exists in one dimension (M1), not yet in full space." },
  { id := "M6", evidence := .notYet, note := "Nothing yet on exclusion or bunching." },
  { id := "M7", evidence := .notYet, note := "Waits on a lasting particle (M1)." },
  { id := "M8", evidence := .partly,
    note := "Every kept turn has an opposite at the same cost (C89), and on a warm net a pair always meets and unwinds (4.4.29.33.3.1). Light from it, and masses to compare, wait on M1." },
  { id := "M9", evidence := .notYet, note := "Nothing yet." },
  { id := "M10", evidence := .forcedFit,
    origin := "quark confinement (the quark model and QCD)",
    note := "Quarks never alone comes out with coils chosen to match, but three quarks don't cancel and there is no string (C92, C94, C97)." },
  { id := "M11", evidence := .unproven,
    origin := "the Ginzburg–Landau size-holding cost (1950)",
    note := "A particle's width comes only from an unproven size-holding knob (C86, C89); without it, about 7 cells (C91)." },
  { id := "M12", evidence := .notYet, note := "Nothing yet." },
  { id := "M14", evidence := .notYet, note := "Nothing yet. Nothing here speaks to neutrinos changing kind." },
  -- Forces
  { id := "F1", evidence := .partly, proofs := [``Electromagnetism.wave_cross_zero_iff],
    note := "Boosting the wave equation is a step of the operation (proved, a reframing of known math). The 1/r² pull and the field itself are not derived." },
  { id := "F2", evidence := .notYet, note := "Nothing yet." },
  { id := "F3", evidence := .forcedFit,
    origin := "QCD's confinement and asymptotic freedom (Gross, Wilczek and Politzer, 1973)",
    note := "Binding grows with the log of distance, not in step with it; the coils were chosen to match (C92, C94, C97)." },
  { id := "F4", evidence := .notYet, note := "Nothing yet." },
  { id := "F5", evidence := .notYet, note := "Nothing yet." },
  { id := "F6", evidence := .notYet, note := "Nothing yet. Nothing here speaks to the weak force telling matter from antimatter." },
  -- Gravity
  { id := "G1", evidence := .partly,
    note := "Gravity enters as each place's clock rate, which anything with a clock reads the same way (C69, C70). That matter is made of the net's turns isn't shown." },
  { id := "G2", evidence := .unproven,
    origin := "Einstein's general relativity (1915)",
    note := "Comes with Einstein's equation, which the relabelling-fair frame gives; fairness to sliding points in 4D is unproven (C80, C81)." },
  { id := "G3", evidence := .unproven, value := some 1751000, proofs := [``SyncStretch.frame_sync_gamma_one],
    origin := "Einstein's general relativity (1915)",
    note := "1.751 arcseconds with nothing tuned (C69), but on the working assumption that relabelling points costs nothing, which at this order makes the theory general relativity; and the measured value is fitted through PPN's γ. Both make it unproven, so a Lean proof of the number would not make it count." },
  { id := "G4", evidence := .unproven, value := some 4298,
    origin := "Einstein's general relativity (1915)",
    note := "42.98 arcseconds a century (C69), on the same working assumption as G3, and the measured residual comes from ephemerides fitted in the PPN framework, so it is unproven twice over." },
  { id := "G5", evidence := .unproven, proofs := [``BudgetPrice.shadow_price_is_potential],
    origin := "Einstein's equivalence principle (1907–1911)",
    note := "The price of energy at a place is its clock rate (proved), which reads as the gravitational redshift (C70), compared with raw clock measurements. But that every mass slows clocks the same way is put in, the unproven piece of docs/AXIOMS.md section 4, so the slowing itself is unproven." },
  { id := "G6", evidence := .unproven,
    origin := "Einstein's gravitational waves (1916)",
    note := "Waves come with Einstein's equation from the relabelling-fair frame (C80), which borrows fairness to sliding points (C81)." },
  { id := "G7", evidence := .unproven,
    origin := "Kerr's spinning black hole (1963)",
    note := "The spinning hole is Kerr's and rings as GW250114 did, through the relabelling-fair frame (C80, C81). The earlier exponential patch rang about 15% low and was retired (C79)." },
  { id := "G8", evidence := .unproven, origin := "Lense and Thirring (1918) and Kerr (1963)",
    note := "Comes with the Kerr solution (C80)." },
  { id := "G9", evidence := .notYet, note := "Nothing yet." },
  { id := "G10", evidence := .notYet,
    note := "Not worked out. Waves come with Einstein's equation through the relabelling-fair frame (G6; C80, C81), which is unproven, and the binary pulsar's rate of orbital decay has not been computed here." },
  { id := "G11", evidence := .notYet,
    note := "Not worked out. The radar delay past the Sun has not been computed here; the frame behind the light-bending number (G3; C69) is unproven." },
  { id := "G13", evidence := .notYet,
    note := "Not met. An acceptance test on page 4.1.7.8 gives the measured phase and the gain of a higher clock (G5) from one count of ticks, but only with a proposed rule that is under review (docs/AXIOMS.md) and with a reading put in by hand, that a neutron's arrow counts ticks as a clock does. That reading is disputed (Wolf and others, arXiv:1012.1194). So nothing is claimed for it here." },
  { id := "G14", evidence := .notYet,
    note := "Not worked out. The discrete states of a neutron above a mirror in Earth's gravity have not been computed here." },
  -- Light, the speed limit and moving frames
  { id := "L1", evidence := .proved,
    proofs := [``l1, ``SpeedRuler.frame_change_is_turn, ``SpeedRuler.speed_chain, ``SpeedRuler.light_stays_light, ``SpeedRuler.below_chain, ``SpeedRuler.ruler_is_operation, ``SpeedRuler.speed_from_lift],
    origin := "Ignatowski (1910); Lévy-Leblond (1976); Einstein (1905); Bondi's k-calculus (1964)",
    note := "Derived (Dec 6, 2026, the speed ruler, C122, page 4.1.5, a core result since axiom 2 was widened). `l1` proves the goal through theorems now, not through Einstein's and Bondi's formulas read in: read a frame's clock and ruler as one two-part value and a change of frame as a turn that can't tell the frame's zero (C119), and the change multiplies by one value; speed is cells per tick; chaining gives Einstein's rule; rays on the wall move at c in every frame; slower chained with slower is slower; and the one-number name composes by the operation, with the old ruler (s − 1)/(s + 1) a theorem. One observed constant goes in, light's speed. The reading under it, that a frame's own zero covers its state of motion (the relativity principle), is part of axiom 2 since Dec 6; no flagged axiom is under it. c = 1 is a choice of units." },
  { id := "L2", evidence := .unproven,
    proofs := [``SpeedRuler.interval_kept, ``SpeedRuler.turn_undone],
    origin := "Einstein's general covariance (1915)",
    note := "Fairness to turning frames comes from the axioms; fairness to sliding points in 4D stays unproven (C81). Since Dec 6 boosts along one line act on a frame's readings and keep the interval and are undone (proved; C122). The goal also asks for boosted histories and a rule for which histories are allowed; a history here is a log on the grid, which has no exact boosts, so the goal is not proved." },
  { id := "L3", evidence := .partly,
    note := "Complex values give one time and three space directions (C47, C82), but only with flagged axioms 6 and 7. The speed ruler's boosts (C122, Dec 6) run along one line and commute, so they do not give the rotation that two boosts in different directions leave." },
  { id := "L4", evidence := .partly, proofs := [``GrownHelix.light_cone, ``AppendOnly.readBack_is_write],
    note := "In the log a change spreads at most one cell per row, so every influence stays inside the light cone (proved; C56). The goal as restated on Dec 5 also asks for an influence that travels exactly at c, which this sheet's example (one cell in two rows, counted from the log's first row) doesn't show, so the goal is not proved for these pieces any more. Partly derived either way: the log's local two-row write is axiom 6's tick, whose flag is still on (C113, C121)." },
  { id := "L5", evidence := .proved,
    proofs := [``l5, ``SpeedRuler.clock_rate, ``SpeedRuler.size_one_of_no_time_direction, ``SpeedRuler.clock_line, ``SpeedRuler.interval_kept],
    origin := "Ignatowski (1910); Lévy-Leblond (1976); Einstein (1905)",
    note := "Derived (Dec 6, 2026, the speed ruler, C122, page 4.1.5, a core result since axiom 2 was widened). `l5` proves the goal as restated on Dec 5, boosts included: a change of frame of size one moving at v slows the clock by r with r² = 1 − v²/c² (proved), the boost is that change acting on a frame's reading, and a resting tick read from the moving frame lasts 1/r as long (proved). Size one is what no time direction leaves the unit-keeping changes (proved; the axioms assume no time direction), where Ignatowski used isotropy. It rests on the same reading as L1, a frame's own zero covering its state of motion, part of axiom 2 since Dec 6." },
  { id := "L7", evidence := .notYet,
    note := "Nothing yet. Mass lost and energy given off are not built from the axioms." },
  -- Quantum behaviour
  { id := "Q1", evidence := .partly, proofs := [``CircleOp.LawNonComm.order_gap, ``CircleOp.LawNonComm.quat_order_matters],
    note := "Maps on different dials don't commute (proved; C06). Measurement itself isn't built from the axioms." },
  { id := "Q2", evidence := .partly, proofs := [``Checkerboard.circ_chain],
    origin := "Feynman's path integral (1948)",
    note := "Feynman's path sum is the operation at k = i (C15, C61, C65); a single particle to interfere waits on M1." },
  { id := "Q3", evidence := .partly, proofs := [``Entanglement.half_turn_trades_nothing],
    note := "For a pair read at two ends, the rule is forced to the half turn (1 + cos θ)/2 (C72), on flagged axioms 6 and 7. Not shown in general." },
  { id := "Q5", evidence := .partly, proofs := [``Entanglement.chshFixed_pm, ``Entanglement.half_turn_never_more, ``Entanglement.half_turn_reaches, ``Entanglement.half_turn_no_signal],
    origin := "Bell (1964) and Tsirelson (1980)",
    note := "The axioms alone stay within Bell's 2 (proved; C71). The half-turn rule reaches exactly 2√2, never more, and sends no signal (proved Dec 2; C72). Getting the half-turn rule still needs flagged axioms 6 and 7 (C98) and the append-only log (C25, a hypothesis), so it can't count yet." },
  { id := "Q6", evidence := .notYet,
    note := "An append-only log keeps one record (C25, a hypothesis); collapse fits it only as bookkeeping (C60)." },
  { id := "Q7", evidence := .adapted,
    origin := "Planck (1900) and Einstein (1905)",
    note := "Energy is read as a turning rate (C14, a position): Planck's and Einstein's E = ħω reworked into the operation's quantum dial, so adapted, not derived. No discrete levels yet." },
  { id := "Q8", evidence := .notYet, note := "Nothing yet." },
  { id := "Q9", evidence := .notYet, note := "Nothing yet." },
  { id := "Q10", evidence := .notYet,
    note := "Nothing yet. The work on Bell's limit (Q5) is for a pair read at two ends and does not cover a square of nine measurements." },
  { id := "Q11", evidence := .notYet, note := "Nothing yet." },
  { id := "Q12", evidence := .notYet, note := "Nothing yet. Nothing here speaks to superconductors or the flux step h/2e." },
  -- Time, heat and information
  { id := "T2", evidence := .notYet, note := "Carnot's step is a step of the operation (C18), but the second law isn't derived." },
  { id := "T3", evidence := .notYet, note := "Nothing yet." },
  { id := "T4", evidence := .partly,
    proofs := [``log_undone, ``movingLog_moves, ``tickNext_back, ``meeting_tick_writes, ``OwnZeroTick.tick_from_zero, ``NoSharedZero.rezero_is_mult, ``GrownHelix.writes_mirror, ``GrownHelix.writes_prev_unique, ``NoSharedZero.rezero_undone, ``AppendOnly.history_from_two],
    note := "Since Dec 6 the goal also asks an ordered start to spread among coarse cells; this sheet hands over no list of states or cells, so that is not shown and the Dec 5 proof of the old goal (`t4`) is off the sheet. The undoing is proved in Lean for the closed system this sheet hands over (`log_undone`): two rows of the log on any dial, off the wall, ticking by next = now ∘ step ∘ pull, are undone exactly by the same tick run the other way, for every pull read off the current row, a meeting or not; the operation's self-writing rule (C28) is the case of one meeting with the neighbours. Partly derived, not derived: the proof doesn't use the flagged reading that a pull is a meeting, but it does use that a frame's tick reads its last two entries and the pull only the current row. That two-entry form is axiom 6's tick part, whose flag is still on (C113, C121): its reason for two entries, that the tick is a turn, holds only when the pull is a meeting. And that the universe is such a log is a hypothesis (C25). The part with nothing flagged under it is narrower: any turn at one cell that can't tell where its zero sits is undone (C119), which covers a cell turning alone and no pull between cells, so it is not the theory's whole evolution and isn't offered as met." },
  { id := "T5", evidence := .notYet, note := "Nothing yet. Nothing here speaks to the heat capacity of a solid." },
  -- What is conserved
  { id := "C1", evidence := .partly, note := "A lossless net keeps its starting cost (C91). No energy tied to time yet." },
  { id := "C2", evidence := .notYet, note := "Nothing yet." },
  { id := "C3", evidence := .notYet, note := "Nothing yet." },
  { id := "C4", evidence := .partly, proofs := [``KeptTurns.total_append],
    note := "Kept-turn counts add up across any split (proved), so the total is kept. That kept turns are electric charge isn't shown." },
  -- The universe as a whole
  { id := "K1", evidence := .notYet, note := "Nothing yet." },
  { id := "K2", evidence := .notYet, note := "Nothing yet." },
  { id := "K3", evidence := .notYet, note := "Nothing yet." },
  { id := "K4", evidence := .notYet, note := "Nothing yet." },
  { id := "K5", evidence := .notYet, note := "Nothing yet." },
  { id := "K6", evidence := .notYet, note := "Nothing yet." },
  { id := "K7", evidence := .notYet, note := "Nothing yet. The afterglow's temperature at an earlier time has not been worked out here." },
  -- The numbers nature picked
  { id := "N1", evidence := .notYet, note := "Nothing yet." },
  { id := "N2", evidence := .notYet, note := "Nothing yet." },
  { id := "N3", evidence := .notYet,
    note := "The only knob-free try, squared turn counts, misses the muon's and tau's ratios by about 5% (C89)." },
  { id := "N4", evidence := .notYet,
    note := "The cell fixes only cell/tick = c; its size needs ħ and G (C53)." },
  { id := "N5", evidence := .notYet, note := "Nothing yet." },
  { id := "N6", evidence := .notYet, note := "Nothing yet." }
]

/-- Answers to Reality Check's overlap tier: consistency requirements for where domains meet (black hole
interiors, the very early universe, black hole entropy). They are not measurements and are never counted in the
score; a theory graded on every domain is asked for them. Nothing here yet, said plainly. -/
def overlap : List Answer := [
  { id := "O1", evidence := .notYet,
    note := "Nothing yet. The horizon-free exponential clock that once spoke to this was retired on Dec 2, 2026 (C74, C79, C80)." },
  { id := "O2", evidence := .notYet, note := "Nothing yet." },
  { id := "O3", evidence := .notYet, note := "Nothing yet." }
]

def theory : Theory :=
  { name := "Root Composition", answers := answers, model := model,
    -- Root Composition is graded on every domain (all 69 targets; a standard, not a result) and is asked for the
    -- overlap tier too (Reality Check, Dec 5, 2026: docs/DOMAINS.md there).
    unifies := true,
    overlap := overlap,
    -- L1 and L5 are met through the speed ruler (C122), a core result since axiom 2 was widened on Dec 6,
    -- 2026. T4's undoing (`log_undone`) rests on axiom 6's flagged tick, so it is not offered.
    met := [⟨.L1, l1⟩, ⟨.L5, l5⟩] }

end RootCompositionCheck

def main : IO UInt32 := RealityCheck.run RootCompositionCheck.theory
