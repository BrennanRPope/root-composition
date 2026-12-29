/-
  3.3.3.4.34 One tied step: what the growing log hides by itself, and what a straight pull needs
  ===============================================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_34__one-tied-step/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A shared table has a value for each thing read here with each thing read there. 3.3.3.4.21 proves: if a clock's tick hides its order on every such table, its pull is
  straight. Does a growing log (4.4.38) give the hidden order, so that nobody has to assume it?

  1. Own readings. `order_never_shows_on_own_readings`: where each place keeps its own readings, any two steps that move with what they read hide their order, bent
     steps too. `log_of_own_readings_hides_order`: on the growing log this comes from its one history.
  2. The miss. `bent_pull_hides_order_on_own_readings`: so a bent pull passes. `same_gaps_on_every_page_if_and_only_if_own_readings`: these tables are exactly the
     ones on which a gap read here doesn't depend on what is read there.
  3. One tied step. `tick_hides_order_if_and_only_if_hidden_with_one_tied_step`: let one reading here and one reading there share a single step that belongs to both,
     and the pull is straight again, on every dial. `hidden_with_one_tied_step_if_and_only_if_pair_tick_local`: on a pull that is the same demand as ensemble additivity.
     `shared_tick_leaves_no_tied_step_on_own_readings`: a tick shared by two paths doesn't make such a step out of clock readings.
  4. The same for arrows. `bent_step_hides_order_on_own_arrows` and `adds_if_and_only_if_trades_with_one_tied_step`.

  Nothing here assumes that a pull sends no signal, ensemble additivity, or core result 2.11.
-/
import CausalComposition.Topics.Lean_3_3_3_4_18__OneTickForTwo
import CausalComposition.Topics.Lean_3_3_3_4_22__HiddenOrderAndAverages
import CausalComposition.Topics.Lean_3_3_3_4_24__FarStepAndRest
import CausalComposition.Topics.Lean_4_4_38__OneHiddenOrder

namespace OneTiedStep

open HiddenOrderGivesThePull HiddenOrderAndAverages HiddenOrderForcesAdding OwnZeroTick
open OneHiddenOrder EvenHere AnyNumberOfSteps

variable {ι κ V X : Type}

/-! ## 1. Each place keeps its own readings -/

/-- **A step moves with what it reads.** Plain words: put the same thing onto everything the step reads, and it goes onto what the step writes, and that is all.
With + it is a clock's own zero (axiom 2b). With × it says that a step on arrows doesn't care how long the whole arrow is. Formally: f(c ∘ w) = c ∘ f(w). -/
def MovesWithReadings (op : V → V → V) (f : (ι → V) → V) : Prop := ∀ c w, f (fun i => op c (w i)) = op c (f w)

/-- **The order never shows where each place keeps its own readings.** Plain words: the table holds each reading here put together with each reading there. Step here
and then there, or there and then here: the same is written, whatever the two steps are, as long as each moves with what it reads. They needn't be straight.
Shape: a floor made of two staircases, one each way. Walking along one never changes the steps of the other. Formally: g(j ↦ f(i ↦ xᵢ ∘ yⱼ)) = f(x) ∘ g(y) = f(i ↦ g(j ↦ xᵢ ∘ yⱼ)). -/
theorem order_never_shows_on_own_readings {op : V → V → V} (swap : ∀ a b, op a b = op b a) {f : (ι → V) → V} {g : (κ → V) → V}
    (here : MovesWithReadings op f) (there : MovesWithReadings op g) (x : ι → V) (y : κ → V) :
    g (fun far => f fun near => op (x near) (y far)) = op (f x) (g y) ∧ f (fun near => g fun far => op (x near) (y far)) = op (f x) (g y) := by
  constructor
  · rw [show (fun far => f fun near => op (x near) (y far)) = fun far => op (f x) (y far) from funext fun far => by
      rw [show (fun near => op (x near) (y far)) = fun near => op (y far) (x near) from funext fun near => swap ..]; exact (here ..).trans (swap ..)]
    exact there ..
  · rw [show (fun near => g fun far => op (x near) (y far)) = fun near => op (g y) (x near) from funext fun near => (there ..).trans (swap ..)]
    exact (here ..).trans (swap ..)

/-- The events of two clocks far apart: what each has read (`some`), and its next tick (`none`). -/
abbrev TwoClocks := Option Read ⊕ Option Read

/-- The four readings of one clock, by name. -/
def fourReadings (before now left right : V) : Read → V
  | .before => before
  | .now => now
  | .left => left
  | .right => right

/-- A tick, once all four of its readings are written. -/
def tickOnceRead (f : (Read → V) → V) (h : Read → Option V) : Option V :=
  (h .before).bind fun before => (h .now).bind fun now => (h .left).bind fun left => (h .right).bind fun right => some (f (fourReadings before now left right))

/-- **The log of two clocks,** each with its own readings and its own step. Axiom 3a: a tick reads its own four readings and nothing else. -/
def writeOwn (f g : (Read → V) → V) (x y : Read → V) : TwoClocks → History TwoClocks V → Option V
  | .inl (some i), _ => some (x i)
  | .inr (some j), _ => some (y j)
  | .inl none, h => tickOnceRead f fun i => h (.inl (some i))
  | .inr none, h => tickOnceRead g fun j => h (.inr (some j))

/-- A tick's parents are its own clock's readings. -/
def OwnReading : TwoClocks → TwoClocks → Prop
  | .inl (some _), e => e = .inl none
  | .inr (some _), e => e = .inr none
  | .inl none, _ => False
  | .inr none, _ => False

theorem all_read_of_tickOnceRead_eq_some {f : (Read → V) → V} {h : Read → Option V} {v : V} (written : tickOnceRead f h = some v) : ∃ w : Read → V, (∀ i, h i = some (w i)) ∧ v = f w := by
  unfold tickOnceRead at written
  cases b : h .before with
  | none => rw [b] at written; cases written
  | some before => cases n : h .now with
    | none => rw [b, n] at written; cases written
    | some now => cases l : h .left with
      | none => rw [b, n, l] at written; cases written
      | some left => cases r : h .right with
        | none => rw [b, n, l, r] at written; cases written
        | some right =>
          rw [b, n, l, r] at written
          exact ⟨fourReadings before now left right, fun i => by cases i <;> assumption, (Option.some.inj written).symm⟩

/-- The log of two clocks reads parents only, so 4.4.38 holds for it. -/
theorem writeOwn_reads_parents_only (f g : (Read → V) → V) (x y : Read → V) : ReadsParentsOnly OwnReading (writeOwn f g x y) where
  waits e h v written p parent := by
    cases p with
    | inl p => cases p with
      | none => exact parent.elim
      | some i =>
        have : e = .inl none := parent
        subst this
        have ⟨w, read, _⟩ := all_read_of_tickOnceRead_eq_some (f := f) (h := fun i => h (.inl (some i))) written; exact ⟨w i, read i⟩
    | inr p => cases p with
      | none => exact parent.elim
      | some i =>
        have : e = .inr none := parent
        subst this
        have ⟨w, read, _⟩ := all_read_of_tickOnceRead_eq_some (f := g) (h := fun i => h (.inr (some i))) written; exact ⟨w i, read i⟩
  reads e h h' alike := by
    cases e with
    | inl e => cases e with
      | none => exact congrArg (tickOnceRead f) (funext fun i => alike (.inl (some i)) rfl)
      | some _ => rfl
    | inr e => cases e with
      | none => exact congrArg (tickOnceRead g) (funext fun i => alike (.inr (some i)) rfl)
      | some _ => rfl

deriving instance DecidableEq for Read

/-- What each event of the finished log holds. -/
def ownRecord (f g : (Read → V) → V) (x y : Read → V) : TwoClocks → V
  | .inl (some i) => x i
  | .inr (some j) => y j
  | .inl none => f x
  | .inr none => g y

/-- However the log was grown, once it is finished every event holds its own record. -/
theorem finished_log_holds_own_record_of_each_event {f g : (Read → V) → V} {x y : Read → V} {l : List TwoClocks} {h : History TwoClocks V}
    (grown : Grows (writeOwn f g x y) l h) (finished : Finished (writeOwn f g x y) h) (e : TwoClocks) : h e = some (ownRecord f g x y e) := by
  have written (e : TwoClocks) {v : V} (now : writeOwn f g x y e h = some v) : h e = some v := by
    cases q : h e with
    | none => exact absurd ((finished e q).symm.trans now) (fun c => by cases c)
    | some u => exact (written_as_read (writeOwn_reads_parents_only f g x y) grown e u q).symm.trans now
  have readings (h' : Read → Option V) (z : Read → V) (all : ∀ i, h' i = some (z i)) (f : (Read → V) → V) : tickOnceRead f h' = some (f z) := by
    unfold tickOnceRead; rw [all, all, all, all]; exact congrArg some (congrArg f (funext fun i => by cases i <;> rfl))
  match e with
  | .inl (some i) => exact written _ rfl
  | .inr (some j) => exact written _ rfl
  | .inl none => exact written _ (readings (fun i => h (.inl (some i))) x (fun i => written (.inl (some i)) rfl) f)
  | .inr none => exact written _ (readings (fun j => h (.inr (some j))) y (fun j => written (.inr (some j)) rfl) g)

/-- The eight readings, written before either clock ticks. -/
def readingsFirst : List TwoClocks := [.inl (some .before), .inl (some .now), .inl (some .left), .inl (some .right), .inr (some .before), .inr (some .now), .inr (some .left), .inr (some .right)]

/-- **Either clock can tick first.** Both orders are grown to the end, so there is an order to hide. -/
theorem log_grows_with_either_clock_first (f g : (Read → V) → V) (x y : Read → V) :
    (∃ h, Grows (writeOwn f g x y) (.inr none :: .inl none :: readingsFirst) h ∧ Finished (writeOwn f g x y) h) ∧
    ∃ h, Grows (writeOwn f g x y) (.inl none :: .inr none :: readingsFirst) h ∧ Finished (writeOwn f g x y) h := by
  have eight : Grows (writeOwn f g x y) readingsFirst _ :=
    .born _ (x .before) (.born _ (x .now) (.born _ (x .left) (.born _ (x .right) (.born _ (y .before) (.born _ (y .now) (.born _ (y .left) (.born _ (y .right) .start
      rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl) rfl rfl
  constructor
  · refine ⟨_, .born _ (g y) (.born _ (f x) eight rfl ?_) rfl ?_, fun e missing => ?_⟩
    · exact congrArg some (congrArg f (funext fun i => by cases i <;> rfl))
    · exact congrArg some (congrArg g (funext fun i => by cases i <;> rfl))
    · match e with
      | .inl none | .inr none | .inl (some .before) | .inl (some .now) | .inl (some .left) | .inl (some .right) | .inr (some .before) | .inr (some .now) | .inr (some .left) | .inr (some .right) => cases missing
  · refine ⟨_, .born _ (f x) (.born _ (g y) eight rfl ?_) rfl ?_, fun e missing => ?_⟩
    · exact congrArg some (congrArg g (funext fun i => by cases i <;> rfl))
    · exact congrArg some (congrArg f (funext fun i => by cases i <;> rfl))
    · match e with
      | .inl none | .inr none | .inl (some .before) | .inl (some .now) | .inl (some .left) | .inl (some .right) | .inr (some .before) | .inr (some .now) | .inr (some .left) | .inr (some .right) => cases missing

/-- **The growing log hides the order by itself.** Plain words: two clocks far apart, each writing from its own readings only. Grow the log in any order. Put the two
ticks it holds together, and that is what the shared table gives, here first or there first. No order had to be assumed hidden. Formally: in every finished log the two
ticks a, b are written, and a ∘ b is the table's last entry by either route. -/
theorem log_of_own_readings_hides_order {op : V → V → V} (swap : ∀ a b, op a b = op b a) {f g : (Read → V) → V} (here : MovesWithReadings op f) (there : MovesWithReadings op g)
    {x y : Read → V} {l : List TwoClocks} {h : History TwoClocks V} (grown : Grows (writeOwn f g x y) l h) (finished : Finished (writeOwn f g x y) h) :
    ∃ a b, h (.inl none) = some a ∧ h (.inr none) = some b ∧
      (g fun far => f fun near => op (x near) (y far)) = op a b ∧ (f fun near => g fun far => op (x near) (y far)) = op a b :=
  ⟨f x, g y, finished_log_holds_own_record_of_each_event grown finished (.inl none), finished_log_holds_own_record_of_each_event grown finished (.inr none),
    order_never_shows_on_own_readings swap here there x y⟩

/-! ## 2. The miss: these tables ask nothing of the pull -/

/-- The tick of a pull with its own zero moves with what it reads. -/
theorem movesWithReadings_tick {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) : MovesWithReadings D.op (tick D P) := fun c w => D.ext (by
  rw [D.to_op, toSteps_tick zero, toSteps_tick zero]; simp only [D.to_op]
  rw [show D.toSteps c + D.toSteps (w .left) - (D.toSteps c + D.toSteps (w .now)) = D.toSteps (w .left) - D.toSteps (w .now) by constructive_ring,
    show D.toSteps c + D.toSteps (w .right) - (D.toSteps c + D.toSteps (w .now)) = D.toSteps (w .right) - D.toSteps (w .now) by constructive_ring]
  constructive_ring)

/-- Putting two values together doesn't ask which came first. -/
theorem op_comm (D : StepCoords X) (a b : X) : D.op a b = D.op b a := D.ext (by rw [D.to_op, D.to_op, Int.add_comm])

/-- **Any pull with its own zero hides its order there,** on every dial. Far-apart clocks that keep their own readings give no order to their ticks, however they pull. -/
theorem every_pull_hides_order_on_own_readings {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) (x y : Read → X) :
    (tick D P fun far => tick D P fun near => D.op (x near) (y far)) = tick D P fun near => tick D P fun far => D.op (x near) (y far) :=
  have ⟨one, other⟩ := order_never_shows_on_own_readings (op_comm D) (movesWithReadings_tick zero) (movesWithReadings_tick zero) x y
  one.trans other.symm

/-- **A bent pull passes, so the log alone doesn't give the straight pull.** The pull by the square of a gap has its own zero and hides its order on every table of own
readings. On some other table its order shows. -/
theorem bent_pull_hides_order_on_own_readings : KeepsZero intSteps squaredGap ∧
    (∀ x y : Read → Int, (tick intSteps squaredGap fun far => tick intSteps squaredGap fun near => x near + y far) = tick intSteps squaredGap fun near => tick intSteps squaredGap fun far => x near + y far) ∧
    ¬ HidesItsOrder (tick intSteps squaredGap) :=
  ⟨keepsZero_squaredGap, every_pull_hides_order_on_own_readings keepsZero_squaredGap, not_hidesItsOrder_tick_squaredGap⟩

/-- **Which tables these are.** Plain words: a table comes from own readings exactly when a gap between two readings here is the same on every far page. That is what
axiom 3a asks of a step that reads its own record only: nothing read there changes what it reads here. Shape: a floor of two staircases; every little square closes.
Formally: T(i, j) = xᵢ ∘ yⱼ for some x, y exactly when T(i, j) − T(i′, j) = T(i, j′) − T(i′, j′), counted in steps. -/
theorem same_gaps_on_every_page_if_and_only_if_own_readings (D : StepCoords X) (near₀ : ι) (far₀ : κ) (T : ι → κ → X) :
    (∀ i i' j j', D.toSteps (T i j) - D.toSteps (T i' j) = D.toSteps (T i j') - D.toSteps (T i' j')) ↔ ∃ (x : ι → X) (y : κ → X), ∀ i j, T i j = D.op (x i) (y j) := by
  constructor
  · intro same
    refine ⟨fun i => T i far₀, fun j => D.op (T near₀ j) (D.undo (T near₀ far₀)), fun i j => D.ext ?_⟩
    have h := same i near₀ j far₀
    simp only [D.to_op, StepCoords.undo, D.to_of]
    constructive_linarith
  · intro ⟨x, y, own⟩ i i' j j'
    rw [own, own, own, own]; simp only [D.to_op]; constructive_ring

/-! ## 3. One tied step brings the straight pull back -/

/-- **A table with one tied step.** Own readings everywhere, and in one entry a single step more. That step belongs to the reading here and the reading there together,
and to neither alone. -/
def oneTiedStep [DecidableEq ι] [DecidableEq κ] (D : StepCoords X) (x : ι → X) (y : κ → X) (near₀ : ι) (far₀ : κ) (near : ι) (far : κ) : X :=
  D.op (D.op (x near) (y far)) (if near = near₀ ∧ far = far₀ then D.ofSteps 1 else D.zero)

/-- **One tied step makes the pull here straight, whatever far clock it is tied to.** Plain words: tie one reading here to what a far clock read before. The far clock
goes on as it went, by any pull of its own. If the order stays hidden with the tie at each of the neighbours and at the reading now, the pull here is straight. Shape: a coasting far clock counts
"before" backwards. So a step up of a reading here has to move the pull as much as a step down. The sheet is ruled both ways, and tying the reading now does the same
on the diagonal: it is flat. Formally: if the ticks of P here and P′ there trade places on x ∘ y with one step more at (near₀, before), for all x, y and near₀ other than before, then
`PairNoSignal (pullInSteps D P)`. -/
theorem pull_has_no_signal_when_order_hidden_with_one_tied_step {D : StepCoords X} {P P' : X → X → X → X} (zero : KeepsZero D P) (zero_there : KeepsZero D P')
    (hidden : ∀ x y near₀, near₀ ≠ .before → (tick D P' fun far => tick D P fun near => oneTiedStep D x y near₀ .before near far) = tick D P fun near => tick D P' (oneTiedStep D x y near₀ .before near)) :
    PairNoSignal (pullInSteps D P) := by
  let level (c c' : Int) : Read → X := fun i => match i with | .before => D.zero | .now => D.zero | .left => D.ofSteps c | .right => D.ofSteps c'
  have tied (c c' : Int) (near₀ : Read) (later : near₀ ≠ .before) := congrArg D.toSteps (hidden (level c c') (fun _ => D.zero) near₀ later)
  simp only [toSteps_tick zero, toSteps_tick zero_there, oneTiedStep, level, D.to_op, D.to_of, StepCoords.zero] at tied
  have line := one_step_midpoints_affine (pullInSteps D P)
    (fun c c' => by
      have h := tied c c' .left (by decide)
      simp only [reduceCtorEq, and_true, and_false, ite_true, ite_false, D.to_of, Int.add_zero, Int.zero_add, Int.mul_zero, Int.sub_zero, Int.sub_self] at h
      generalize pullInSteps D P' (0, 0) = rest at h
      rw [show 2 * c - (c + 1) + rest - rest = c - 1 by constructive_ring, show 2 * c' - c' + rest - rest = c' by constructive_ring] at h
      constructive_linarith)
    (fun c c' => by
      have h := tied c c' .right (by decide)
      simp only [reduceCtorEq, and_true, and_false, ite_true, ite_false, D.to_of, Int.add_zero, Int.zero_add, Int.mul_zero, Int.sub_zero, Int.sub_self] at h
      generalize pullInSteps D P' (0, 0) = rest at h
      rw [show 2 * c - c + rest - rest = c by constructive_ring, show 2 * c' - (c' + 1) + rest - rest = c' - 1 by constructive_ring] at h
      constructive_linarith)
    (by
      have h := tied 0 0 .now (by decide)
      simp only [reduceCtorEq, and_true, and_false, ite_true, ite_false, D.to_of, Int.add_zero, Int.zero_add, Int.mul_zero, Int.sub_zero, Int.sub_self, Int.zero_sub] at h
      generalize pullInSteps D P' (0, 0) = rest at h
      rw [show rest - (-1 + rest) = 1 by constructive_ring] at h
      constructive_linarith)
  have flat : pullInSteps D P = fun v => pullInSteps D P (0, 0) + (pullInSteps D P (1, 0) - pullInSteps D P (0, 0)) * v.1 + (pullInSteps D P (0, 1) - pullInSteps D P (0, 0)) * v.2 := funext fun v => by
    have h : pullInSteps D P v = _ := line v.1 v.2
    rw [h]; constructive_ring
  rw [flat]; exact affine_pairNoSignal _ _ _

/-- **One tied step is enough.** Plain words: a clock's tick hides its order on every shared table exactly when it does on the tables that are a single tied step away
from own readings. So all that has to be added to the log is one step that two places share. Shape: a sheet that is ruled both ways and level on one diagonal is flat
(`pull_has_no_signal_when_order_hidden_with_one_tied_step`). Formally: `HidesItsOrder (tick D P)` exactly when the two routes agree for all x, y and all places of the tie. -/
theorem tick_hides_order_if_and_only_if_hidden_with_one_tied_step {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) :
    HidesItsOrder (tick D P) ↔ ∀ x y near₀ far₀, (tick D P fun far => tick D P fun near => oneTiedStep D x y near₀ far₀ near far) = tick D P fun near => tick D P (oneTiedStep D x y near₀ far₀ near) :=
  ⟨fun hidden x y near₀ far₀ => hidden (oneTiedStep D x y near₀ far₀),
    fun hidden => (tick_hides_order_if_and_only_if_pull_has_no_signal zero).2 (pull_has_no_signal_when_order_hidden_with_one_tied_step zero zero fun x y near₀ _ => hidden x y near₀ .before)⟩

/-- **As a condition on a pull this is ensemble additivity, no more and no less.** Plain words: until Dec 29, 2026 core result 2.11 assumed that a tick adds up member by member over
the readings a far frame leaves. A pull with its own zero does that exactly when it hides its order with one tied step. Each gives the other, so the tied step asks
nothing less of the pull. Formally: the two routes agree for all x, y and all places of the tie exactly when `LocalPairTick (pullInSteps D P)`. -/
theorem hidden_with_one_tied_step_if_and_only_if_pair_tick_local {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) :
    (∀ x y near₀ far₀, (tick D P fun far => tick D P fun near => oneTiedStep D x y near₀ far₀ near far) = tick D P fun near => tick D P (oneTiedStep D x y near₀ far₀ near)) ↔ LocalPairTick (pullInSteps D P) :=
  (tick_hides_order_if_and_only_if_hidden_with_one_tied_step zero).symm.trans (tick_hides_order_if_and_only_if_pair_tick_local zero)

/-- **A shared tick makes no tied step out of own readings.** Plain words: 3.3.3.4.18 lets two paths share one tick of a record with four cells, and that ties their
arrows. Read the four cells as clock readings instead, each a part of one clock's added to a part of the other's. The same tick leaves them so. Shape: the four
corners of a little square. The amount by which it fails to close swings by itself (`OneTickForTwo.wave_ticks`), so if it is nought before and now, it is nought next.
Formally: with N ≠ 0, if b(p, q) = x p + y q before and x′ p + y′ q now, the next mixed difference is 0. -/
theorem shared_tick_leaves_no_tied_step_on_own_readings {N a a' : Int} (still : N ≠ 0) {x y x' y' : Bool → Int} {next : Bool → Bool → Int}
    (shared : OneTickForTwo.SharedTick N a a' (fun p q => x p + y q) (fun p q => x' p + y' q) next) : next false false - next false true = next true false - next true true := by
  have h := OneTickForTwo.wave_ticks shared true true
  have closed (u v : Bool → Int) : OneTickForTwo.wave (fun p q => u p + v q) true true = 0 := by
    simp only [OneTickForTwo.wave, OneTickForTwo.sign]; constructive_ring
  rw [closed, closed, Int.mul_zero, Int.mul_zero, Int.sub_zero] at h
  have none := (Int.mul_eq_zero.1 h).resolve_left still
  simp only [OneTickForTwo.wave, OneTickForTwo.sign] at none
  constructive_linarith

/-! ## 4. The same for arrows -/

/-- Keep the first arrow part if the second is nought, and otherwise write nothing. Bent, and it doesn't care how long the whole arrow is. -/
def firstIfAlone (w : Bool → Int) : Int := if w true = 0 then w false else 0

theorem movesWithReadings_firstIfAlone : MovesWithReadings (· * ·) firstIfAlone := fun c w => by
  show (if c * w true = 0 then c * w false else 0) = c * if w true = 0 then w false else 0
  by_cases none : w true = 0
  · rw [ite_eq_left none, ite_eq_left (by rw [none, Int.mul_zero])]
  · rw [ite_eq_right none, Int.mul_zero]
    by_cases still : c = 0
    · simp only [still, Int.zero_mul, ite_true]
    · exact ite_eq_right (Int.mul_ne_zero still none)

/-- **Untied, a bent step on arrows hides its order too.** Plain words: a step here that doesn't care how long the whole arrow is, bent or not, and a far step that adds
two pages. While the arrow here and the arrow there are each their own, so that the shared table is one times the other, nobody can tell which step went first. -/
theorem bent_step_hides_order_on_own_arrows {f : (ι → Int) → Int} (here : MovesWithReadings (· * ·) f) (x : ι → Int) (y : Bool → Int) :
    f (fun near => x near * y false + x near * y true) = (f fun near => x near * y false) + f fun near => x near * y true :=
  have ⟨one, other⟩ := order_never_shows_on_own_readings (g := fun w : Bool → Int => w false + w true) Int.mul_comm here (fun c _ => (Int.mul_add c _ _).symm) x y
  other.trans one.symm

/-- **The order is hidden with one tied step.** Two far pages are added, on a table that has each arrow part here times each there, and one more in a single entry. -/
def TradesWithOneTiedStep [DecidableEq ι] (f : (ι → Int) → κ → Int) : Prop := ∀ (x : ι → Int) (y : Bool → Int) near₀ far₀,
  let T := fun far near => x near * y far + if near = near₀ ∧ far = far₀ then 1 else 0
  f (fun near => T false near + T true near) = fun k => f (T false) k + f (T true) k

/-- **For arrows too, one tied step is enough.** Plain words: a step on arrows adds exactly when it trades places with a far sum on the tables that are one tied step
away from own arrows. Shape: the tie lets the far step lay one unit arrow onto x. So each unit step along a side of the arrow is worth the same wherever it is taken,
and the whole is the sum of its sides. Formally: `Adds f` exactly when `TradesWithOneTiedStep f`, for entries that can be listed. -/
theorem adds_if_and_only_if_trades_with_one_tied_step [Entries ι] [DecidableEq ι] (some_part : ι) (f : (ι → Int) → κ → Int) : Adds f ↔ TradesWithOneTiedStep f := by
  refine ⟨fun adds _ _ _ _ => adds _ _, fun trades => ?_⟩
  have one (x : ι → Int) (e : ι) (k : κ) : f (fun i => x i + unit e i) k = f x k + f (unit e) k := by
    show f (fun i => x i + if i = e then 1 else 0) k = f x k + f (fun i => if i = e then 1 else 0) k
    have h := congrFun (trades x (fun far => if far then 0 else 1) e true) k
    simpa only [Bool.false_eq_true, and_false, and_true, ite_false, ite_true, Int.mul_one, Int.mul_zero, Int.add_zero, Int.zero_add] using h
  have times (x : ι → Int) (e : ι) (k : κ) (n : Int) : f (fun i => x i + n * unit e i) k = f x k + n * f (unit e) k := by
    have step (c : Int) : f (fun i => x i + (c + 1) * unit e i) k = f (fun i => x i + c * unit e i) k + f (unit e) k := by
      rw [← one]; exact congrArg (f · k) (funext fun i => by constructive_ring)
    have h := secondDiff_line (fun c => f (fun i => x i + c * unit e i) k) (fun c => by
      have back := step (c - 1); rw [show c - 1 + 1 = c by constructive_ring] at back
      have on := step c
      constructive_linarith) n
    have first := step 0
    have base : f (fun i => x i + 0 * unit e i) k = f x k := congrArg (f · k) (funext fun i => by constructive_ring)
    rw [h]; change f (fun i => x i + 1 * unit e i) k = _ at first
    rw [first, base]; constructive_ring
  have along (w : ι → Int) (k : κ) : ∀ (l : List ι) (x : ι → Int), f (fun i => x i + (l.map fun b => w b * unit b i).sum) k = f x k + (l.map fun b => w b * f (unit b) k).sum := by
    intro l
    induction l with
    | nil => intro x; show f (fun i => x i + 0) k = f x k + 0; simp only [Int.add_zero]
    | cons b l rest =>
      intro x
      have h := rest fun i => x i + w b * unit b i
      rw [times] at h
      simp only [List.map_cons, List.sum_cons]
      rw [← Int.add_assoc, ← h]; exact congrArg (f · k) (funext fun i => by constructive_ring)
  have whole (w : ι → Int) (i : ι) : ((Entries.list : List ι).map fun b => w b * unit b i).sum = w i := (units_give_back w i _ Entries.once).trans (ite_eq_left (Entries.all i))
  have mixed (w : ι → Int) (k : κ) := along w k Entries.list
  simp only [whole] at mixed
  intro u v; funext k
  have nought : f (fun _ => 0) k = 0 := by
    have h := one (fun _ => 0) some_part k; simp only [Int.zero_add] at h; constructive_linarith
  have alone := mixed v k fun _ => 0
  simp only [Int.zero_add, nought] at alone
  rw [mixed v k u, alone]

/-- **With one tied step the bent step shows its order.** -/
theorem not_tradesWithOneTiedStep_firstIfAlone : ¬ TradesWithOneTiedStep fun w (_ : Unit) => firstIfAlone w := fun trades =>
  absurd (congrFun (trades (fun i => if i then 0 else 1) (fun far => if far then 0 else 1) true true) ()) (by decide)

end OneTiedStep
