/-
  3.3.3.4.21 A hidden order gives the pull
  ========================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_21__hidden-order-gives-the-pull/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A pull P x l r takes a cell x and its neighbours l and r. It keeps its own zero, and acts on each far branch of a joint table by itself.
  1. `hidden_order_gives_line`: if the sizes never show whether the pull or a far adding step came first, the pull is n·(l − x) + m·(r − x), and the other way round.
  2. `same_step_gives_line`: no adding step. Take any step that writes a cell's next value from its last two and its neighbours, and keeps its own zero and its own motion. The same step at both ends hides which end went first exactly when it is 2·now − before plus a rest, plus n·(l − x) + m·(r − x).
  3. `larger_clock_hides`: own motion is needed. "Take the larger clock" keeps its own zero and hides, and is no line.
  4. `same_step_sends_no_signal`: so the reading that core result 2.11 rests on follows from a hidden order.

  Parts 1 to 3 use nothing that rests on that reading. From 2.11's file they take the definition of own zero, `ownZero_reads_differences` and `midpoint_affine` (midpoints make a straight line).
  Known: Gisin 1990 and Polchinski 1991 for 1; operations that trade places with themselves (Aczél 1946, Toyoda 1941) for 2. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_5__HiddenOrderForcesAdding
import CausalComposition.Topics.Lean_4_4_29_32_1_4__OwnZeroTick

namespace HiddenOrderGivesThePull

open HiddenOrderForcesAdding OwnZeroTick

/-- The three places a pull reads. -/
inductive Place
  | cell
  | left
  | right

/-- The pull as a rule on arrows with an entry for each place. -/
def onPlaces (P : Int → Int → Int → Int) (w : Place → Int) : Unit → Int := fun _ => P (w .cell) (w .left) (w .right)

/-! ## A. With a far step that adds -/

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

/-! ## B. The same step at both ends -/

/-- What a step reads: the cell before, the cell now, and its two neighbours now. -/
inductive Read
  | before
  | now
  | left
  | right

/-- A step that writes a cell's next value from what it reads. -/
def next (N : Int → Int → Int → Int → Int) (w : Read → Int) : Int := N (w .before) (w .now) (w .left) (w .right)

/-- **Own zero and own motion.** Plain words: move the frame's zero by c, and let the frame drift by v a tick, and the step says the same thing. Formally: everything now moves by c, the entry before by c − v, and the entry after by c + v. -/
def KeepsZeroAndMotion (N : Int → Int → Int → Int → Int) : Prop := ∀ c v b x l r, N (c - v + b) (c + x) (c + l) (c + r) = c + v + N b x l r

/-- **The order is hidden from the step itself.** A joint table T has a value for each thing read here and each thing read there. The step here and then there writes the same number as the step there and then here. -/
def HidesFromItself (N : Int → Int → Int → Int → Int) : Prop := ∀ T : Read → Read → Int, next N (fun far => next N fun near => T near far) = next N fun near => next N (T near)

/-- Own zero and own motion leave a step only its pull to choose: the cell goes on as it went, and the rest reads the two gaps. -/
theorem zero_and_motion_leave_a_pull {N : Int → Int → Int → Int → Int} (keeps : KeepsZeroAndMotion N) (b x l r : Int) : N b x l r = 2 * x - b + N 0 0 (l - x) (r - x) := by
  have h := keeps x (x - b) 0 0 (l - x) (r - x)
  rw [show x - (x - b) + 0 = b by constructive_ring, Int.add_zero, show x + (l - x) = l by constructive_ring, show x + (r - x) = r by constructive_ring] at h
  rw [h]; constructive_ring

/-- **A coasting far cell does the adding.** The one table of the proof: nothing here has moved, and each neighbour here is tied to a far cell that goes from u to z with its own neighbours level. Stepping there first carries u and z on to 2z − u. -/
theorem coasting_gives_midpoints {N : Int → Int → Int → Int → Int} (keeps : KeepsZeroAndMotion N) (hidden : HidesFromItself N) (u u' z z' : Int) :
    N 0 0 (2 * z - u) (2 * z' - u') + N 0 0 u u' = N 0 0 z z' + N 0 0 z z' := by
  have h : N (N 0 0 u u') (N 0 0 z z') (N 0 0 z z') (N 0 0 z z') = N (N 0 0 0 0) (N 0 0 0 0) (N u z z z) (N u' z' z' z') := hidden fun near => match near with
    | .before => fun _ => 0
    | .now => fun _ => 0
    | .left => fun far => match far with | .before => u | .now => z | .left => z | .right => z
    | .right => fun far => match far with | .before => u' | .now => z' | .left => z' | .right => z'
  rw [zero_and_motion_leave_a_pull keeps (N 0 0 u u'), zero_and_motion_leave_a_pull keeps (N 0 0 0 0), zero_and_motion_leave_a_pull keeps u z, zero_and_motion_leave_a_pull keeps u' z'] at h
  simp only [Int.sub_self] at h
  rw [show 2 * z - u + N 0 0 0 0 - N 0 0 0 0 = 2 * z - u by constructive_ring, show 2 * z' - u' + N 0 0 0 0 - N 0 0 0 0 = 2 * z' - u' by constructive_ring] at h
  constructive_linarith

/-- **The same step at both ends gives the line.** Plain words: nothing about adding is put in. A step that has no zero and no motion of its own to show, used here and far away, hides which end went first exactly when its pull is a value at rest, plus so much of one gap, plus so much of the other. -/
theorem same_step_gives_line {N : Int → Int → Int → Int → Int} (keeps : KeepsZeroAndMotion N) :
    HidesFromItself N ↔ ∀ b x l r, N b x l r = 2 * x - b + (N 0 0 0 0 + (l - x) * (N 0 0 1 0 - N 0 0 0 0) + (r - x) * (N 0 0 0 1 - N 0 0 0 0)) := by
  constructor
  · intro hidden b x l r
    rw [zero_and_motion_leave_a_pull keeps b]
    refine congrArg (2 * x - b + ·) (midpoint_affine (fun v => N 0 0 v.1 v.2) (fun c c' a a' => ?_) (l - x) (r - x))
    have h := coasting_gives_midpoints keeps hidden (c - a) (c' - a') c c'
    rwa [show 2 * c - (c - a) = c + a by constructive_ring, show 2 * c' - (c' - a') = c' + a' by constructive_ring] at h
  · intro line T
    generalize N 0 0 0 0 = q at line; generalize N 0 0 1 0 - q = n at line; generalize N 0 0 0 1 - q = m at line
    simp only [next, line]; constructive_ring

/-! ## C. What own motion is for -/

/-- **Take the larger clock.** Plain words: a step that forgets how the cell was moving can hide the order and still be bent. Taking the larger of the cell and its left neighbour keeps the cell's own zero and hides which end went first, but doesn't keep its own motion. -/
theorem larger_clock_hides : (∀ c x l : Int, max (c + x) (c + l) = c + max x l) ∧
    HidesFromItself (fun _ x l _ => max x l) ∧ ¬ KeepsZeroAndMotion (fun _ x l _ => max x l) := by
  refine ⟨Int.max_add_left, fun T => ?_, fun h => absurd (h 0 1 0 0 0 0) (by decide)⟩
  show max (max (T .now .now) (T .left .now)) (max (T .now .left) (T .left .left)) = max (max (T .now .now) (T .now .left)) (max (T .left .now) (T .left .left))
  have swap (a b c d : Int) : max (max a b) (max c d) ≤ max (max a c) (max b d) := Int.max_le.2
    ⟨Int.max_le.2 ⟨Int.le_trans (Int.le_max_left a c) (Int.le_max_left ..), Int.le_trans (Int.le_max_left b d) (Int.le_max_right ..)⟩,
      Int.max_le.2 ⟨Int.le_trans (Int.le_max_right a c) (Int.le_max_left ..), Int.le_trans (Int.le_max_right b d) (Int.le_max_right ..)⟩⟩
  exact Int.le_antisymm (swap ..) (swap ..)

/-! ## D. Back to core result 2.11 -/

/-- **The reading under 2.11 follows.** The pull of a step that keeps its own zero and motion, and hides the order from itself, sends no signal through a pair, in 2.11's own sense. -/
theorem same_step_sends_no_signal {N : Int → Int → Int → Int → Int} (keeps : KeepsZeroAndMotion N) (hidden : HidesFromItself N) : PairNoSignal fun v => N 0 0 v.1 v.2 := by
  have line : (fun v : Int × Int => N 0 0 v.1 v.2) = fun v => N 0 0 0 0 + (N 0 0 1 0 - N 0 0 0 0) * v.1 + (N 0 0 0 1 - N 0 0 0 0) * v.2 := funext fun v => by
    rw [(same_step_gives_line keeps).1 hidden 0 0 v.1 v.2]; constructive_ring
  rw [line]; exact affine_pairNoSignal _ _ _

end HiddenOrderGivesThePull
