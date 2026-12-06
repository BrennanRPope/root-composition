import FusedAlgebra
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
Dec 5 review none is met. Reality Check audited and restated its targets later on Dec 5 (56 now count; M3, L6,
Q4 and T1 were merged into M7, L3, Q5 and T2, so this sheet no longer answers them; six more were added that
day on Brennan's "Add all six", G10, G11, L7, Q10, Q11 and N6, so 62 counted, and all six are answered not yet; on
Dec 6, on Brennan's "Add the gaps first", seven more were added for the gaps its regime grid showed, M14, F6, G13,
G14, Q12, T5 and K7, so 69 count, and all seven are answered not yet). L1 is proved for the pieces
handed over here against the restated goal (on squared speeds), but those pieces are special relativity's
Doppler-factor algebra read onto the operation, not derived from it, so it is labelled adapted. T4 is proved for the
log as a closed system, but rests on axiom 6's tick, still flagged, so it is partly derived. The restated L4 and L5
ask for more than this sheet's pieces give (an influence travelling exactly at c; a clock rate that boosts give), so
the proofs of the old goals were taken off the sheet and those two goals are not proved here any more; their labels
did not move. Labels follow docs/claims.csv; the claim ids are in the notes.

Since Dec 5, 2026 Reality Check grades a theory on the domains it claims to cover. Root Composition claims to unify,
so this sheet sets `unifies := true`: it is graded on every domain, which is every target (69 since Dec 6, 2026), and it
is also asked for the overlap tier (O1 black hole interiors, O2 the very early universe, O3 black hole entropy).
Those three are consistency requirements, not measurements, and are never counted in the score. All three are
answered not yet.

Each answer shows on the score page with a coloured label (Brennan, Dec 3, 2026): Derived (proved in Lean from
the axioms, the only one that counts), Partly derived (`.partly`, `.checked`), Adapted (`.adapted`, and
`.forcedFit`, the repo's FORCED FIT), Unproven (`.unproven`, the repo's unproven), Not yet. `origin` credits where
an idea first came from; an idea from elsewhere can still be Derived once it is proved in Lean from the axioms.
-/

namespace RootCompositionCheck

open RealityCheck

/-! ## The model: the pieces Root Composition hands over

Only what the axioms build is handed over. Constants: c = 1 (one cell per tick, C53; c's value is units, C114); the
theory fixes no ħ or k_B, so they are set to 1 as units only and no goal here leans on them. Kinematics: a velocity is
named by its Doppler factor D ≥ 0, the element of the operation's dial whose lift is D² (C114), so D = 1 is rest and
D = 0 is the wall, light. Composing velocities multiplies Doppler factors, which is the operation
(`LeaningHelix.Doppler.compose_is_operation`).

Displacements, influences and histories come from the log (Dec 5, 2026). A displacement between two events of the
log is so many rows (ticks) and so many cells, kept in rationals so it can be scaled; its time is the rows, its
distance the cells, c = 1 cell per row. One event influences another when a change at the first, in a log written by
a local rule (each cell's next entry from its two neighbours' latest entries and its own entry one row back,
`GrownHelix.run`), changes the second. A history is such a log. Boosts are not handed over: the grid has no exact
boosts (smooth motion is the average over where the ticks fall, finding 18, checked, not in Lean), so a boost leaves
displacements and histories alone, and L2, which needs a boost that changes something, stays unprovable rather
than trivially true; with two directions only, so does L3. Speeds and distances are handed over squared, as the
kit asks since Dec 5, 2026. -/

/-- A velocity, named by its Doppler factor D ≥ 0. -/
structure Vel where
  D : Rat
  nonneg : 0 ≤ D

/-- A displacement between two events of the log: rows (ticks) and cells, in rationals so it can be scaled. -/
structure Pt where
  t : Rat
  x : Rat

def ptTime (d : Pt) : Rat := d.t
def ptDist (d : Pt) : Rat := LeaningHelix.Doppler.mag d.x
def ptInterval (d : Pt) : Rat := -(d.t * d.t) + d.x * d.x

/-- One event influences another `n` rows later and `i` cells along: in some log written by a local rule, a change
at one cell of the first two rows changes that later cell. -/
def logInfluences (d : Pt) : Prop :=
  ∃ (n : Nat) (i : Int), d = ⟨((n : Int) : Rat), (i : Rat)⟩ ∧
    ∃ (α : Type) (F : α → α → α → α) (r0 r1 s0 s1 : Int → α),
      (∀ c, c ≠ 0 → r0 c = s0 c) ∧ (∀ c, c ≠ 0 → r1 c = s1 c) ∧
      GrownHelix.run F r0 r1 n i ≠ GrownHelix.run F s0 s1 n i

/-- A history: a log of numbers written by a local rule from its first two rows. -/
structure LogRun where
  F : Rat → Rat → Rat → Rat
  r0 : Int → Rat
  r1 : Int → Rat

def ptAdd (a b : Pt) : Pt := ⟨a.t + b.t, a.x + b.x⟩
def ptScale (r : Rat) (d : Pt) : Pt := ⟨r * d.t, r * d.x⟩

/-- `year` is the length of a year in the theory's unit of time; the theory fixes none, so it is 1 as a unit only
and no goal here leans on it. -/
def consts : Constants ratScalars := { c := 1, hbar := 1, kB := 1, year := 1 }

def kin : Kinematics ratScalars where
  Vel := Vel
  add u v := ⟨u.D * v.D, Rat.mul_nonneg u.nonneg v.nonneg⟩
  speedSq v := LeaningHelix.Doppler.speed v.D * LeaningHelix.Doppler.speed v.D
  clockRate v := LeaningHelix.Doppler.rate v.D
  Disp := Pt
  dadd := ptAdd
  smul := ptScale
  time := ptTime
  distSq d := ptDist d * ptDist d
  interval := ptInterval
  influences := logInfluences
  boost _ d := d
  History := LogRun
  steps _ := []
  allowed _ := True
  boostHistory _ h := h

/-! ## The log as a closed system (Dec 5, 2026)

For T4 the sheet hands over the log as a closed system. A state is two consecutive rows of values on one dial, all
off the wall, together with the pull the cells feel. One tick writes each cell's next entry from its last two and
the pull read off the current row, next = now ∘ step ∘ pull with step = now ∘ undo(before): the form axiom 2's own
zero and own rest give a two-entry tick (`OwnZeroTick.tick_from_zero`, `tick_from_rest`, C121). The pull is any
function of the current row that stays off the wall; it is not asked to be a meeting, so nothing here uses that
reading. The operation's self-writing rule next ∘ prev = left ∘ right (`GrownHelix.writes`, C28) is the case where
the pull is one meeting with the two neighbours (`meeting_tick_writes`). No finite list of states, coarse cells or
erasing heat are handed over (the list is empty), so T2 and T3 stay unprovable. -/

/-- The undo of `a` on dial `k`: the element whose slope is the reciprocal of a's. -/
def undoK (k a : Rat) : Rat := -a / (1 + k * a)

theorem undoK_undoes (k a : Rat) (h : 1 + k * a ≠ 0) : CircleOp.circK k a (undoK k a) = 0 := by
  unfold CircleOp.circK undoK; grind

theorem undoK_lift (k a : Rat) (h : 1 + k * a ≠ 0) : (1 + k * undoK k a) * (1 + k * a) = 1 := by
  unfold undoK; grind

theorem undoK_off (k a : Rat) (h : 1 + k * a ≠ 0) : 1 + k * undoK k a ≠ 0 := by
  have := undoK_lift k a h
  intro z; rw [z, Rat.zero_mul] at this; grind

theorem circK_off (k a b : Rat) (ha : 1 + k * a ≠ 0) (hb : 1 + k * b ≠ 0) : 1 + k * CircleOp.circK k a b ≠ 0 := by
  rw [CircleOp.circK_lift]
  intro z; rcases Rat.mul_eq_zero.mp z with z | z
  · exact ha z
  · exact hb z

/-- One cell's tick: next = now ∘ now ∘ pull ∘ undo(before), which is now ∘ step ∘ pull with step = now ∘ undo(before). -/
def tickNext (k now before w : Rat) : Rat :=
  CircleOp.circK k (CircleOp.circK k (CircleOp.circK k now now) w) (undoK k before)

/-- The tick in the library's undo-free form: next ∘ before = (now ∘ now) ∘ pull. -/
theorem tickNext_writes (k now before w : Rat) (h : 1 + k * before ≠ 0) :
    GrownHelix.writes k (tickNext k now before w) before (CircleOp.circK k now now) w := by
  unfold GrownHelix.writes tickNext
  rw [CircleOp.circK_assoc, CircleOp.circK_comm k (undoK k before) before, undoK_undoes k before h,
    CircleOp.circK_zero]

/-- Off the wall stays off the wall: the slopes multiply. -/
theorem tickNext_off (k now before w : Rat) (hn : 1 + k * now ≠ 0) (hb : 1 + k * before ≠ 0)
    (hw : 1 + k * w ≠ 0) : 1 + k * tickNext k now before w ≠ 0 :=
  circK_off k _ _ (circK_off k _ _ (circK_off k _ _ hn hn) hw) (undoK_off k before hb)

/-- The tick is its own mirror (`GrownHelix.writes_mirror`): run from the new entry it gives back the old one
(`GrownHelix.writes_prev_unique`), whatever the pull. -/
theorem tickNext_back (k now before w : Rat) (hn : 1 + k * now ≠ 0) (hb : 1 + k * before ≠ 0)
    (hw : 1 + k * w ≠ 0) : tickNext k now (tickNext k now before w) w = before := by
  have hx := tickNext_off k now before w hn hb hw
  have w1 := tickNext_writes k now before w hb
  have w2 := tickNext_writes k now (tickNext k now before w) w hx
  have m := (GrownHelix.writes_mirror k _ _ _ w).mp w2
  exact GrownHelix.writes_prev_unique k (tickNext k now before w) (undoK k (tickNext k now before w)) _ _ _ w
    (undoK_undoes k _ hx) m w1

/-- With the pull one meeting with the two neighbours, (left ∘ undo now) ∘ (right ∘ undo now), the tick is the
operation's self-writing rule next ∘ before = left ∘ right (C28). -/
theorem meeting_tick_writes (k now before l r : Rat) (hn : 1 + k * now ≠ 0) (hb : 1 + k * before ≠ 0) :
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
    unfold CircleOp.circK; grind
  rw [e, u, CircleOp.circK_zero, CircleOp.circK_zero]

/-- A closed system: two consecutive rows of the log on dial `k`, every entry off the wall, and the pull each cell
feels, read off the current row and staying off the wall. -/
structure LogState where
  k : Rat
  pull : (Int → Rat) → Int → Rat
  prev : Int → Rat
  cur : Int → Rat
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

def thermo : Thermo ratScalars where
  Micro := LogState
  step := logStep
  micros := []
  cell _ := 0
  startCell := 0
  eraseHeat _ := 0

def model : Model := { consts := some consts, kin := some kin, thermo := some thermo }

/-! Squares and speeds: a speed is not negative, so comparing squares is comparing speeds. The speed here is the
same function as the shared kit's `RealityCheck.Lorentz.speed`. -/

theorem speed_nn (D : Rat) : 0 ≤ LeaningHelix.Doppler.speed D := RealityCheck.Lorentz.mag_nn _

theorem sq_lt_sq' {a b : Rat} (ha : 0 ≤ a) (hab : a < b) : a * a < b * b := by
  have : 0 < (b - a) * (b + a) := Rat.mul_pos (by grind) (by grind)
  grind

theorem sq_lt_one {s : Rat} (h0 : 0 ≤ s) : s * s < 1 * 1 ↔ s < 1 := by
  constructor
  · intro h
    have : s < 1 ∨ s = 1 ∨ 1 < s := by grind
    rcases this with h1 | h1 | h1
    · exact h1
    · rw [h1] at h; grind
    · have := sq_lt_sq' (show (0:Rat) ≤ 1 by grind) h1; grind
  · intro h; exact sq_lt_sq' h0 h

theorem sq_eq_one {s : Rat} (h0 : 0 ≤ s) : s * s = 1 * 1 ↔ s = 1 := by
  constructor
  · intro h
    have : s < 1 ∨ s = 1 ∨ 1 < s := by grind
    rcases this with h1 | h1 | h1
    · have := sq_lt_sq' h0 h1; grind
    · exact h1
    · have := sq_lt_sq' (show (0:Rat) ≤ 1 by grind) h1; grind
  · intro h; rw [h]

theorem below {v : Vel} (h : kin.speedSq v < consts.c * consts.c) : 0 < v.D :=
  (LeaningHelix.Doppler.below_iff v.D v.nonneg).mp ((sq_lt_one (speed_nn v.D)).mp h)

theorem below_of {D : Rat} (h0 : 0 ≤ D) (h : 0 < D) :
    LeaningHelix.Doppler.speed D * LeaningHelix.Doppler.speed D < 1 * 1 :=
  (sq_lt_one (speed_nn D)).mpr ((LeaningHelix.Doppler.below_iff D h0).mpr h)

/-- L1 (as restated Dec 5, 2026, on squared speeds): light has one speed, slower speeds exist, composing keeps
light at light and slow below it, and two boosts by D = 2 compose to one faster than either. -/
theorem l1 : Statement .L1 model := by
  show Goals.L1 consts kin
  -- Speeds add up: D = 2 twice makes D = 4, faster than either. The comparison is the shared kit's
  -- `RealityCheck.Lorentz.speed_lt_speed`, whose speed is the same function.
  have faster : LeaningHelix.Doppler.speed 2 < LeaningHelix.Doppler.speed (2 * 2) :=
    RealityCheck.Lorentz.speed_lt_speed 2 (2 * 2) (by grind) (by grind)
  refine ⟨show (0:Rat) < 1 by grind, ⟨⟨0, by grind⟩, ?_⟩, ⟨⟨2, by grind⟩, ?_⟩, ?_, ?_,
    ⟨⟨2, by grind⟩, ⟨2, by grind⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact (sq_eq_one (speed_nn 0)).mpr ((LeaningHelix.Doppler.light_iff_wall 0 (by grind)).mpr rfl)
  · exact ⟨Rat.mul_pos (LeaningHelix.Doppler.speed_pos 2 (by grind)) (LeaningHelix.Doppler.speed_pos 2 (by grind)),
      below_of (by grind) (by grind)⟩
  · intro u v _ hv
    have hv0 : v.D = 0 :=
      (LeaningHelix.Doppler.light_iff_wall v.D v.nonneg).mp ((sq_eq_one (speed_nn v.D)).mp hv)
    show LeaningHelix.Doppler.speed (u.D * v.D) * LeaningHelix.Doppler.speed (u.D * v.D) = 1 * 1
    rw [hv0, Rat.mul_zero]
    exact (sq_eq_one (speed_nn 0)).mpr ((LeaningHelix.Doppler.light_iff_wall 0 (by grind)).mpr rfl)
  · intro u v hu hv
    exact below_of (Rat.mul_nonneg u.nonneg v.nonneg) (Rat.mul_pos (below hu) (below hv))
  · exact below_of (by grind) (by grind)
  · exact below_of (by grind) (by grind)
  · exact sq_lt_sq' (speed_nn 2) faster
  · exact sq_lt_sq' (speed_nn 2) faster

/-! L4 and L5 (Dec 5, 2026). Reality Check restated both goals, and this sheet's pieces no longer prove them, so
the two proofs of the old goals (`l4`, `l5`) were taken off the sheet; nothing is claimed for them here.

- The restated L5 also asks that the clock rate be the one boosts give (a resting tick, boosted, lasts 1/rate as
  long). This sheet hands over no boosts, since the grid has no exact ones, so that clause fails for it. The
  leaning clock's own facts stay proved in the library (`LeaningHelix.Doppler.rate_pos`, `rate_sq`).
- The restated L4 also asks for an influence that travels exactly at c. Counted from the log's first row, the
  sheet's example covers one cell in two rows, so that clause is not shown. The cone itself, one cell per row,
  stays proved in the library (`GrownHelix.light_cone`). -/

/-- A log whose tick changes it: dial 0, no pull, the row before all 0 and the current row all 1. -/
def movingLog : LogState where
  k := 0
  pull := fun _ _ => 0
  prev := fun _ => 0
  cur := fun _ => 1
  pullOff := fun _ _ _ => by grind
  prevOff := fun _ => by grind
  curOff := fun _ => by grind

/-- Its tick moves the current row into the row before, so the state changes (Reality Check's T4 asks for a step
that does something, since Dec 5, 2026). -/
theorem movingLog_moves : logStep movingLog ≠ movingLog := by
  intro e
  have h := congrFun (congrArg LogState.prev e) 0
  have : (1 : Rat) = 0 := h
  grind

/-- T4: one tick of the log is undone exactly, by the same tick run the other way, for every pull. -/
theorem t4 : Statement .T4 model := by
  show Goals.T4 thermo
  refine ⟨⟨movingLog, movingLog_moves⟩, logBack, fun x => ⟨?_, ?_⟩⟩
  · refine LogState.ext' (logBack (logStep x)) x rfl rfl ?_ rfl
    funext i
    exact tickNext_back x.k _ _ _ (x.curOff i) (x.prevOff i) (x.pullOff x.cur x.curOff i)
  · refine LogState.ext' (logStep (logBack x)) x rfl rfl rfl ?_
    funext i
    exact tickNext_back x.k _ _ _ (x.prevOff i) (x.curOff i) (x.pullOff x.prev x.prevOff i)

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
    note := "Not worked out. The phase that Earth's gravity gives a neutron's wave has not been computed here, and nothing is claimed for it." },
  { id := "G14", evidence := .notYet,
    note := "Not worked out. The discrete states of a neutron above a mirror in Earth's gravity have not been computed here." },
  -- Light, the speed limit and moving frames
  { id := "L1", evidence := .adapted,
    proofs := [``l1, ``LeaningHelix.Doppler.below_iff, ``LeaningHelix.Doppler.light_iff_wall, ``LeaningHelix.Doppler.compose_is_operation],
    origin := "Einstein (1905); Bondi's k-calculus (1964)",
    note := "Adapted (Dec 5 review): `l1` proves the goal (as restated Dec 5, on squared speeds) for the pieces this sheet hands over, but the proof is special relativity's Doppler-factor algebra line for line, and the step that ties it to the operation (composing velocities is the operation, compose_is_operation) isn't used in it. Read the lift as the Doppler factor squared and the operation's wall is light speed (C114, C10); deriving the velocity kit from the axioms, rather than reading it, is what would make this derived. c = 1 is a choice of units." },
  { id := "L2", evidence := .unproven,
    origin := "Einstein's general covariance (1915)",
    note := "Fairness to turning frames comes from the axioms; fairness to sliding points in 4D stays unproven (C81)." },
  { id := "L3", evidence := .partly,
    note := "Complex values give one time and three space directions (C47, C82), but only with flagged axioms 6 and 7." },
  { id := "L4", evidence := .partly, proofs := [``GrownHelix.light_cone, ``AppendOnly.readBack_is_write],
    note := "In the log a change spreads at most one cell per row, so every influence stays inside the light cone (proved; C56). The goal as restated on Dec 5 also asks for an influence that travels exactly at c, which this sheet's example (one cell in two rows, counted from the log's first row) doesn't show, so the goal is not proved for these pieces any more. Partly derived either way: the log's local two-row write is axiom 6's tick, whose flag is still on (C113, C121)." },
  { id := "L5", evidence := .adapted,
    proofs := [``LeaningHelix.Doppler.rate_pos, ``LeaningHelix.Doppler.rate_sq, ``LeaningHelix.Wall.clock_stops_near_wall],
    origin := "Einstein (1905)",
    note := "Adapted (Dec 5 review): the clock rate 2D/(D² + 1) is put in as the kit's clock rather than derived from the axioms (C114). It is positive below light and its square is 1 − speed² (proved). The goal as restated on Dec 5 also asks that the rate be the one boosts give, and this sheet hands over no boosts, so the goal is not proved for these pieces any more." },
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
    proofs := [``t4, ``tickNext_back, ``meeting_tick_writes, ``OwnZeroTick.tick_from_zero, ``OwnZeroTick.tick_from_rest, ``GrownHelix.writes_mirror, ``GrownHelix.writes_prev_unique, ``NoSharedZero.rezero_undone, ``AppendOnly.history_from_two],
    note := "Proved in Lean for the closed system this sheet hands over (`t4`, Dec 5): two rows of the log on any dial, off the wall, ticking by next = now ∘ step ∘ pull, are undone exactly by the same tick run the other way, for every pull read off the current row, a meeting or not; the operation's self-writing rule (C28) is the case of one meeting with the neighbours. Partly derived, not derived: the proof doesn't use the flagged reading that a pull is a meeting, but it does use that a frame's tick reads its last two entries and the pull only the current row. That two-entry form is axiom 6's tick part, whose flag is still on (C113, C121): its reason for two entries, that the tick is a turn, holds only when the pull is a meeting. And that the universe is such a log is a hypothesis (C25). The part with nothing flagged under it is narrower: any turn at one cell that can't tell where its zero sits is undone (C119), which covers a cell turning alone and no pull between cells, so it is not the theory's whole evolution and isn't offered as met." },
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
score; a theory that claims to unify is asked for them. Nothing here yet, said plainly. -/
def overlap : List Answer := [
  { id := "O1", evidence := .notYet,
    note := "Nothing yet. The horizon-free exponential clock that once spoke to this was retired on Dec 2, 2026 (C74, C79, C80)." },
  { id := "O2", evidence := .notYet, note := "Nothing yet." },
  { id := "O3", evidence := .notYet, note := "Nothing yet." }
]

def theory : Theory :=
  { name := "Root Composition", answers := answers, model := model,
    -- Root Composition claims to unify, so it is graded on every domain (all 69 targets) and is asked for the
    -- overlap tier too (Reality Check, Dec 5, 2026: docs/DOMAINS.md there).
    unifies := true,
    overlap := overlap,
    -- L1 is proved for the handed-over pieces (`l1`) but labelled adapted, and T4 (`t4`) rests on axiom 6's flagged
    -- tick, so neither is offered as met.
    met := [] }

end RootCompositionCheck

def main : IO UInt32 := RealityCheck.run RootCompositionCheck.theory
