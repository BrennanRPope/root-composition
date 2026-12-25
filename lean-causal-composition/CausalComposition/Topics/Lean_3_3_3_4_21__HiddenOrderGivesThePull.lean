/-
  3.3.3.4.21 A hidden order gives the pull
  ========================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_21__hidden-order-gives-the-pull/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A pull P x l r takes a cell x and its neighbours l and r. Its values are counted in steps (`StepCoords`), which covers every dial at once: `OwnZeroTick.stepCountsOnDial` gives such values on any dial. A rule hides its order when the same rule, used here and far away on one shared table, writes the same value whichever end goes first (`HidesItsOrder`).
  1. `tick_hides_order_if_and_only_if_pull_has_no_signal`: for any pull with its own zero, the tick now ∘ (now ∘ ⊖before) ∘ P hides its order exactly when the pull sends no signal through a pair, core result 2.11's second condition.
  2. `tick_hides_order_if_and_only_if_pull_built_from_gaps`: and exactly when the pull is its rest composed with a value built from the two gaps, 2.11's conclusion.
  3. `step_keeps_zero_and_motion_if_and_only_if_tick_of_pull`: a step keeps its own zero and motion exactly when it is the tick of such a pull. So own motion asks nothing more of the pull.
  4. The bounds, where no clock coasts. `pull_alone_has_no_signal_when_order_hidden`: the bare pull as the step has to tell the gaps on one side apart, and `odd_or_even_hides` slips through without that. `larger_clock_hides`: a step that forgets how the clock was moving can hide its order and be bent.
  5. `hidden_order_gives_line`: against a far step that adds, sizes are enough, and nothing is left at rest (at dial zero).

  Nothing here assumes that a pull sends no signal, or ensemble additivity. Part 1 takes from 2.11's file the words of the condition and two facts of arithmetic: midpoints make a straight line (`midpoint_affine`), and straight lines send no signal and only they do (`affine_pairNoSignal`, `pairNoSignal_affine`). Part 2 then applies 2.11's own last step, `pull_is_meeting_on`, which asks for no signalling as a condition; part 1 supplies it.
  Known: Gisin 1990 and Polchinski 1991 for 5; operations that trade places with themselves (Aczél 1946, Toyoda 1941) for the rest. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_5__HiddenOrderForcesAdding
import CausalComposition.Topics.Lean_4_4_29_32_1_4__OwnZeroTick

namespace HiddenOrderGivesThePull

open HiddenOrderForcesAdding OwnZeroTick

variable {X : Type}

/-! ## The setting -/

/-- The three things a pull reads: the cell and its two neighbours. -/
inductive Place
  | cell
  | left
  | right

/-- The four things a clock's step reads: the cell before, the cell now, and its two neighbours now. -/
inductive Read
  | before
  | now
  | left
  | right

/-- **The order is hidden from the rule itself.** Plain words: the same rule is used here and far away, on one shared table with a value for each thing read here and each thing read there. Here first and then there, or there first and then here, it writes the same value. Formally: f of the columns' values equals f of the rows' values, on every table. -/
def HidesItsOrder {ι : Type} (f : (ι → X) → X) : Prop := ∀ T : ι → ι → X, f (fun far => f fun near => T near far) = f fun near => f (T near)

/-- A pull, as a rule on what it reads. -/
def atPlaces (P : X → X → X → X) (w : Place → X) : X := P (w .cell) (w .left) (w .right)

/-- **Own zero, on values counted in steps** (axiom 2b): moving the frame's zero by c moves the cell and both neighbours alike, and the pull doesn't change. At dial zero this is `OwnZeroTick.KeepsOwnZero`. -/
def KeepsZero (D : StepCoords X) (P : X → X → X → X) : Prop := ∀ c x l r, P (D.op c x) (D.op c l) (D.op c r) = P x l r

/-- **The tick of a pull.** Plain words: the clock goes on as it went, and the pull is added. Formally: now ∘ (now ∘ ⊖before) ∘ P(now, left, right); at dial zero, 2·now − before + P. -/
def tick (D : StepCoords X) (P : X → X → X → X) (w : Read → X) : X := D.op (D.op (w .now) (D.op (w .now) (D.undo (w .before)))) (P (w .now) (w .left) (w .right))

/-- A pull's own numbers: the steps it pulls by, for each pair of gaps counted in steps. -/
def pullInSteps (D : StepCoords X) (P : X → X → X → X) (gaps : Int × Int) : Int := D.toSteps (P D.zero (D.ofSteps gaps.1) (D.ofSteps gaps.2))

/-- With its own zero, a pull reads the two gaps and nothing else. -/
theorem toSteps_eq_pullInSteps {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) (x l r : X) :
    D.toSteps (P x l r) = pullInSteps D P (D.toSteps l - D.toSteps x, D.toSteps r - D.toSteps x) := by
  have moved (y : X) : D.op x (D.ofSteps (D.toSteps y - D.toSteps x)) = y := D.ext (by rw [D.to_op, D.to_of]; constructive_ring)
  have home : D.op x D.zero = x := D.ext (by rw [D.to_op, StepCoords.zero, D.to_of, Int.add_zero])
  have h := zero x D.zero (D.ofSteps (D.toSteps l - D.toSteps x)) (D.ofSteps (D.toSteps r - D.toSteps x))
  rw [home, moved, moved] at h
  exact congrArg D.toSteps h

/-- The tick, counted in steps: twice now, less before, and the pull of the gaps. -/
theorem toSteps_tick {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) (w : Read → X) :
    D.toSteps (tick D P w) = 2 * D.toSteps (w .now) - D.toSteps (w .before) + pullInSteps D P (D.toSteps (w .left) - D.toSteps (w .now), D.toSteps (w .right) - D.toSteps (w .now)) := by
  rw [tick, D.to_op, D.to_op, D.to_op, StepCoords.undo, D.to_of, toSteps_eq_pullInSteps zero]; constructive_ring

/-- The pull as a rule on arrows with an entry for each place, as 3.3.3.4.5 has them. -/
def onPlaces (P : Int → Int → Int → Int) (w : Place → Int) : Unit → Int := fun _ => atPlaces P w

/-! ## A. With a far step that adds, at dial zero -/

/-- A pull that adds and keeps its own zero is a straight line in the two gaps, with no rest. -/
theorem adding_gives_line {P : Int → Int → Int → Int} (zero : KeepsOwnZero P) (adds : Adds (onPlaces P)) (x l r : Int) :
    P x l r = P 0 1 0 * (l - x) + P 0 0 1 * (r - x) := by
  have weigh := congrFun (congrFun (adding_trades_places adds Bool Unit [false, true] (fun _ b => if b then r - x else l - x) fun b p =>
    if b then (match p with | .cell => 0 | .left => 0 | .right => 1) else (match p with | .cell => 0 | .left => 1 | .right => 0)) ()) ()
  have none (a b : Int) : a * 0 + (b * 0 + 0) = 0 := by constructive_ring
  have left (a b : Int) : a * 1 + (b * 0 + 0) = a := by constructive_ring
  have right (a b : Int) : a * 0 + (b * 1 + 0) = b := by constructive_ring
  have line : (l - x) * P 0 1 0 + ((r - x) * P 0 0 1 + 0) = P ((l - x) * 0 + ((r - x) * 0 + 0)) ((l - x) * 1 + ((r - x) * 0 + 0)) ((l - x) * 0 + ((r - x) * 1 + 0)) := weigh.symm
  rw [none, left, right, ← ownZero_reads_differences P zero] at line
  rw [← line]; constructive_ring

/-- **A hidden order gives the line.** Plain words: far away, two branches are replaced by their sum and their difference. If the sizes never show whether that or the pull came first, the pull is so much of one gap plus so much of the other, with nothing left at rest. Formally: for a pull with its own zero, and any reading that hides no more than a sign, `OrderHidden` holds exactly for the straight lines through zero. -/
theorem hidden_order_gives_line {before : Step → Step → Prop} (free : ¬ before .here .there) (free' : ¬ before .there .here) {ρ : Type} {r : Int → ρ} (sees : ∀ x y, r x = r y → x * x = y * y)
    {P : Int → Int → Int → Int} (zero : KeepsOwnZero P) :
    OrderHidden before r (onPlaces P) ↔ ∀ x l r, P x l r = P 0 1 0 * (l - x) + P 0 0 1 * (r - x) := by
  refine (hidden_order_forces_adding free free' sees (onPlaces P)).1.trans ⟨adding_gives_line zero, fun line u v => funext fun _ => ?_⟩
  show P (u .cell + v .cell) (u .left + v .left) (u .right + v .right) = P (u .cell) (u .left) (u .right) + P (v .cell) (v .left) (v .right)
  rw [line, line (u .cell), line (v .cell)]; constructive_ring

/-! ## B. The tick of a pull, on every dial -/

/-- If every midpoint holds, the pull sends no signal through a pair. -/
theorem pairNoSignal_of_midpoints (Q : Int × Int → Int) (midpoints : ∀ c c' a a' : Int, Q (c + a, c' + a') + Q (c - a, c' - a') = Q (c, c') + Q (c, c')) : PairNoSignal Q := by
  have line : Q = fun v => Q (0, 0) + (Q (1, 0) - Q (0, 0)) * v.1 + (Q (0, 1) - Q (0, 0)) * v.2 := funext fun v => by
    have h : Q v = _ := midpoint_affine Q midpoints v.1 v.2
    rw [h]; constructive_ring
  rw [line]; exact affine_pairNoSignal _ _ _

/-- **A coasting far clock does the adding.** The one table of the proof: nothing here has moved, and each neighbour here is tied to a far clock that goes from u to z with its own neighbours level. Ticking there first carries u and z on to 2z − u, so the pull of the middle is halfway between the pulls of the ends. -/
theorem coasting_gives_midpoints {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) (hidden : HidesItsOrder (tick D P)) (u u' z z' : Int) :
    pullInSteps D P (2 * z - u, 2 * z' - u') + pullInSteps D P (u, u') = pullInSteps D P (z, z') + pullInSteps D P (z, z') := by
  have h := congrArg D.toSteps (hidden fun near => match near with
    | .before => fun _ => D.ofSteps 0
    | .now => fun _ => D.ofSteps 0
    | .left => fun far => match far with | .before => D.ofSteps u | .now => D.ofSteps z | .left => D.ofSteps z | .right => D.ofSteps z
    | .right => fun far => match far with | .before => D.ofSteps u' | .now => D.ofSteps z' | .left => D.ofSteps z' | .right => D.ofSteps z')
  simp only [toSteps_tick zero, D.to_of, Int.sub_self, Int.sub_zero] at h
  generalize rest : pullInSteps D P (0, 0) = q at h
  rw [show 2 * z - u + q - (2 * 0 + q) = 2 * z - u by constructive_ring, show 2 * z' - u' + q - (2 * 0 + q) = 2 * z' - u' by constructive_ring] at h
  constructive_linarith

/-- **A tick hides its order exactly when its pull sends no signal.** Plain words: take any pull with its own zero, on any values counted in steps, so on every dial at once. Use its tick here and far away. Nobody can tell which end ticked first exactly when a far reading can't be seen through a pair of neighbours. The two demands are one. Formally: `HidesItsOrder (tick D P) ↔ PairNoSignal (s ∘ P e ∘ s⁻¹)`, the second being the condition of core result 2.11. -/
theorem tick_hides_order_if_and_only_if_pull_has_no_signal {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) : HidesItsOrder (tick D P) ↔ PairNoSignal (pullInSteps D P) := by
  constructor
  · intro hidden
    refine pairNoSignal_of_midpoints _ fun c c' a a' => ?_
    have h := coasting_gives_midpoints zero hidden (c - a) (c' - a') c c'
    rwa [show 2 * c - (c - a) = c + a by constructive_ring, show 2 * c' - (c' - a') = c' + a' by constructive_ring] at h
  · intro quiet T
    have ⟨q, n, m, line⟩ : ∃ q n m, ∀ d d', pullInSteps D P (d, d') = q + d * n + d' * m := ⟨_, _, _, pairNoSignal_affine _ quiet⟩
    refine D.ext ?_
    simp only [toSteps_tick zero, line]
    constructive_ring

/-- **A tick hides its order exactly when its pull is built from the two gaps.** This is core result 2.11's conclusion, on the same values and for the same pulls, with the hidden order in place of its second condition: P(x, l, r) = P(e, e, e) ∘ t(⊖x ∘ l, ⊖x ∘ r), for a value t built with the composition, the undo and the zero alone. -/
theorem tick_hides_order_if_and_only_if_pull_built_from_gaps {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) :
    HidesItsOrder (tick D P) ↔ ∃ t : Built, ∀ x l r, P x l r = D.op (P D.zero D.zero D.zero) (t.evalOn D (D.op (D.undo x) l) (D.op (D.undo x) r)) := by
  refine (tick_hides_order_if_and_only_if_pull_has_no_signal zero).trans ⟨pull_is_meeting_on D P zero, fun ⟨t, built⟩ => ?_⟩
  have line : pullInSteps D P = fun v => D.toSteps (P D.zero D.zero D.zero) + t.count.1 * v.1 + t.count.2 * v.2 := funext fun v => by
    rw [pullInSteps, built, D.to_op, Built.evalOn_steps, built_linear]
    simp only [D.to_op, StepCoords.undo, StepCoords.zero, D.to_of]; constructive_ring
  rw [line]; exact affine_pairNoSignal _ _ _

/-! ## C. Own motion says that the step is a tick -/

/-- **Own zero and own motion** (axioms 2b and 2c). Plain words: move the frame's zero by c, and let the frame drift by v a tick, and the step says the same thing. Formally: everything now moves by c, the entry before by c ∘ ⊖v, and the entry after by c ∘ v. -/
def KeepsZeroAndMotion (D : StepCoords X) (N : X → X → X → X → X) : Prop :=
  ∀ c v b x l r, N (D.op (D.op c (D.undo v)) b) (D.op c x) (D.op c l) (D.op c r) = D.op (D.op c v) (N b x l r)

/-- **A step keeps its own zero and motion exactly when it is the tick of a pull with its own zero.** So own motion asks nothing more of the pull. It says that the pull is written into a clock that goes on as it went. -/
theorem step_keeps_zero_and_motion_if_and_only_if_tick_of_pull (D : StepCoords X) (N : X → X → X → X → X) :
    KeepsZeroAndMotion D N ↔ ∃ P, KeepsZero D P ∧ ∀ w : Read → X, N (w .before) (w .now) (w .left) (w .right) = tick D P w := by
  constructor
  · intro keeps
    refine ⟨fun x l r => D.op (D.undo x) (N x x l r), fun c x l r => ?_, fun w => ?_⟩
    · have h := keeps c D.zero x x l r
      rw [show D.op (D.op c (D.undo D.zero)) x = D.op c x from D.ext (by simp only [D.to_op, StepCoords.undo, StepCoords.zero, D.to_of]; constructive_ring)] at h
      show D.op (D.undo (D.op c x)) (N (D.op c x) (D.op c x) (D.op c l) (D.op c r)) = _
      rw [h]; refine D.ext ?_
      simp only [D.to_op, StepCoords.undo, StepCoords.zero, D.to_of]; constructive_ring
    · have h := keeps D.zero (D.op (w .now) (D.undo (w .before))) (w .now) (w .now) (w .left) (w .right)
      have still (y : X) : D.op D.zero y = y := D.ext (by rw [D.to_op, StepCoords.zero, D.to_of, Int.zero_add])
      have back : D.op (D.undo (D.op (w .now) (D.undo (w .before)))) (w .now) = w .before := D.ext (by simp only [D.to_op, StepCoords.undo, D.to_of]; constructive_ring)
      rw [still, still, still, still, still, back] at h
      rw [h]; refine D.ext ?_
      simp only [tick, D.to_op, StepCoords.undo, D.to_of]; constructive_ring
  · intro ⟨P, zero, is_tick⟩ c v b x l r
    have reads (b x l r : X) : N b x l r = tick D P (fun i => match i with | .before => b | .now => x | .left => l | .right => r) := is_tick fun i => match i with | .before => b | .now => x | .left => l | .right => r
    rw [reads, reads]; refine D.ext ?_
    simp only [tick, zero c, D.to_op, StepCoords.undo, D.to_of]; constructive_ring

/-! ## D. The pull alone, without a clock that coasts -/

/-- The pull tells gaps apart on its left side: different gaps on that side give different pulls. -/
def TellsLeftGapsApart (D : StepCoords X) (P : X → X → X → X) : Prop := ∀ a b, P D.zero a D.zero = P D.zero b D.zero → a = b

/-- **A pull alone that hides its order and tells gaps apart sends no signal.** Plain words: here the step is the bare pull, with no clock that coasts. If it can tell the gaps to one neighbour apart, the hidden order still gives the straight line. -/
theorem pull_alone_has_no_signal_when_order_hidden {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) (tells : TellsLeftGapsApart D P) (hidden : HidesItsOrder (atPlaces P)) : PairNoSignal (pullInSteps D P) := by
  have table (d e d' e' : Int) : pullInSteps D P (pullInSteps D P (d, e) - pullInSteps D P (d', e'), 0) = pullInSteps D P (pullInSteps D P (d - d', 0) - pullInSteps D P (0, 0), pullInSteps D P (e - e', 0) - pullInSteps D P (0, 0)) := by
    have h := congrArg D.toSteps (hidden fun near => match near with
      | .cell => fun _ => D.ofSteps 0
      | .left => fun far => match far with | .cell => D.ofSteps d' | .left => D.ofSteps d | .right => D.ofSteps d'
      | .right => fun far => match far with | .cell => D.ofSteps e' | .left => D.ofSteps e | .right => D.ofSteps e')
    simpa only [atPlaces, toSteps_eq_pullInSteps zero, D.to_of, Int.sub_self, Int.sub_zero] using h
  have felt (d e : Int) (same : pullInSteps D P (d, 0) = pullInSteps D P (e, 0)) : d = e := by
    have h := congrArg D.toSteps (tells (D.ofSteps d) (D.ofSteps e) (D.ext same)); rwa [D.to_of, D.to_of] at h
  have differences (d e d' e' : Int) : pullInSteps D P (d, e) - pullInSteps D P (d', e') = pullInSteps D P (d - d', e - e') - pullInSteps D P (0, 0) :=
    felt _ _ (by rw [table, table (d - d') (e - e') 0 0]; simp only [Int.sub_zero])
  refine pairNoSignal_of_midpoints _ fun c c' a a' => ?_
  have up := differences (c + a) (c' + a') c c'
  have down := differences c c' (c - a) (c' - a')
  rw [show c + a - c = a by constructive_ring, show c' + a' - c' = a' by constructive_ring] at up
  rw [show c - (c - a) = a by constructive_ring, show c' - (c' - a') = a' by constructive_ring] at down
  constructive_linarith

/-- **A pull that sends no signal hides its order alone too,** whether or not it tells gaps apart. -/
theorem pull_alone_hides_order_when_no_signal {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) (quiet : PairNoSignal (pullInSteps D P)) : HidesItsOrder (atPlaces P) := fun T => by
  have ⟨q, n, m, line⟩ : ∃ q n m, ∀ d d', pullInSteps D P (d, d') = q + d * n + d' * m := ⟨_, _, _, pairNoSignal_affine _ quiet⟩
  refine D.ext ?_
  simp only [atPlaces, toSteps_eq_pullInSteps zero, line]
  constructive_ring

/-- The pull that reads only whether the left gap is odd or even. -/
def oddOrEven (x l _r : Int) : Int := (l - x) % 2

/-- **What "tells gaps apart" is for.** Odd or even keeps its own zero and hides its order alone, yet it signals. Written into a tick, it shows the order. -/
theorem odd_or_even_hides : KeepsZero intSteps oddOrEven ∧ HidesItsOrder (atPlaces oddOrEven) ∧ ¬ PairNoSignal (pullInSteps intSteps oddOrEven) ∧ ¬ HidesItsOrder (tick intSteps oddOrEven) := by
  have zero : KeepsZero intSteps oddOrEven := fun c x l r => congrArg (· % 2) (by show c + l - (c + x) = l - x; constructive_ring)
  have loud : ¬ PairNoSignal (pullInSteps intSteps oddOrEven) := fun quiet => absurd (pairNoSignal_affine _ quiet 2 0) (by decide)
  refine ⟨zero, fun T => ?_, loud, fun hidden => loud ((tick_hides_order_if_and_only_if_pull_has_no_signal zero).1 hidden)⟩
  show ((T .left .left - T .cell .left) % 2 - (T .left .cell - T .cell .cell) % 2) % 2 = ((T .left .left - T .left .cell) % 2 - (T .cell .left - T .cell .cell) % 2) % 2
  rw [← Int.sub_emod, ← Int.sub_emod]
  exact congrArg (· % 2) (by constructive_ring)

/-- **What a clock that coasts is for.** "Take the larger of my clock and my left neighbour's" forgets how the clock was moving. It keeps its own zero and hides its order, and it is bent: one step ahead moves the cell by one, one step behind by nothing. -/
theorem larger_clock_hides : (∀ c x l : Int, max (c + x) (c + l) = c + max x l) ∧ HidesItsOrder (fun w : Place → Int => max (w .cell) (w .left)) ∧ max (0 : Int) 1 - max 0 0 ≠ max (0 : Int) 0 - max 0 (-1) := by
  refine ⟨Int.max_add_left, fun T => ?_, by decide⟩
  show max (max (T .cell .cell) (T .left .cell)) (max (T .cell .left) (T .left .left)) = max (max (T .cell .cell) (T .cell .left)) (max (T .left .cell) (T .left .left))
  have swap (a b c d : Int) : max (max a b) (max c d) ≤ max (max a c) (max b d) := Int.max_le.2
    ⟨Int.max_le.2 ⟨Int.le_trans (Int.le_max_left a c) (Int.le_max_left ..), Int.le_trans (Int.le_max_left b d) (Int.le_max_right ..)⟩,
      Int.max_le.2 ⟨Int.le_trans (Int.le_max_right a c) (Int.le_max_left ..), Int.le_trans (Int.le_max_right b d) (Int.le_max_right ..)⟩⟩
  exact Int.le_antisymm (swap ..) (swap ..)

end HiddenOrderGivesThePull
