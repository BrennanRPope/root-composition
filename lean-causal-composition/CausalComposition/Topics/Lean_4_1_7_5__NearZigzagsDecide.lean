/-
  4.1.7.5 The zigzags near the straight path decide the total
  ============================================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_5__near-zigzags-decide/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom. One line of space.

  Put in by hand: square tiles in rows that stand still, with one line of space and steps at the speed of light, as on Feynman's checkerboard. They are borrowed to list every path once. Nothing in the axioms forces them. The arrows of different zigzags add, and a turn weighs `s` at a right angle to the weight `c` of going on.

  The picture. A clock that waits starts smooth, spread over some places. Its arrows go on in every zigzag there is. Put a gate around the straight path at a few stops on the way, and keep the zigzags that go through every gate. What all the others add up to is little, and it gets as small as you like for a wider start and a longer wait.

  1. `steadyAstray_oneStepOn`: the one line that carries the proof. A step moves a crowd of arrows astray only by how uneven it is, once the shaking is taken out. `unevenness_oneStepOn`: and a step keeps how uneven it is.
  2. `crowd_stays_close_to_straight_path`: so after any number of steps the crowd is astray by little more than at the start.
  3. `crowd_near_at_every_stop_is_sum_of_zigzags_near_at_every_stop`: dropping what isn't near at each stop is the same as adding only the zigzags that were near at every stop.
  4. `isNear_all_along`: those are near all along, since light speed gives them no time to stray between stops.
  5. For quantum theory, `zigzags_near_the_straight_path_decide_the_total`, for any smooth start, weight and stops, and `strays_add_up_to_little`, with a start and stops of one's own choice. For relativity, `clock_astray_shows_less_by_square`. Both rest on `four_light_readings_are_square_of_steps_less_square_of_astray`.

  What needs the tiles: 1 to 4. What doesn't: `le_mul_mul_of_square_nonneg` and that lengths add, that what is far astray can't be much (`squareAt_dropNear_le`), the count of stops, and the result for relativity.

  Known physics: a broad wave packet follows the classical path (Ehrenfest), and its shaking (Schrodinger's Zitterbewegung).
-/
import CausalComposition.Topics.Lean_4_1_7_4__TurnsMakeTheTick

namespace NearZigzagsDecide

open NumberJobs SpeedRuler CausalOrder Moves CircleOp CircleOp.E TicksAlongAPath TurnsMakeTheTick

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast OrderedFieldFacts.decEqOfDecLE

/-! ## A crowd of arrows on the grid of light -/

/-- **A crowd**: an arrow at each place for each way of going. `true` is what goes to the right, `false` what goes to the left. The place counts steps to the right. -/
abbrev Crowd := Bool → Nat → ComplexNumber Fraction

/-- **One step more** for a crowd. What goes on has the weight of going on, and what turns has the weight of a turn. A step to the right adds one to the place. -/
def oneStepOn (stay turn : ComplexNumber Fraction) (crowd : Crowd) : Crowd
  | true, 0 => 0
  | true, place + 1 => stay * crowd true place + turn * crowd false place
  | false, place => stay * crowd false place + turn * crowd true place

/-- The crowd after so many steps. -/
def after (stay turn : ComplexNumber Fraction) (start : Crowd) : Nat → Crowd
  | 0 => start
  | steps + 1 => oneStepOn stay turn (after stay turn start steps)

/-- The square of the arrows at one place, both ways of going. -/
def squareAt (crowd : Crowd) (place : Nat) : Fraction := ComplexNumber.squaredNorm (crowd true place) + ComplexNumber.squaredNorm (crowd false place)

/-- **The square of a crowd**: the squares of its arrows, added over the first `far` places. -/
def squareUpTo (far : Nat) (crowd : Crowd) : Fraction := rsum (squareAt crowd) far

/-- **At most so many times as long.** The crowd is at most `times` as long as one whose square is `whole`. Said with squares, so no square root is needed. -/
def CrowdAtMost (whole : Fraction) (far : Nat) (crowd : Crowd) (times : Fraction) : Prop := 0 ≤ times ∧ squareUpTo far crowd ≤ times * times * whole

theorem squareAt_nonneg (crowd : Crowd) (place : Nat) : 0 ≤ squareAt crowd place :=
  OrderedFieldFacts.add_nonneg (TimePathsFollowClocks.squaredNorm_nonneg _) (TimePathsFollowClocks.squaredNorm_nonneg _)

theorem squareUpTo_nonneg (far : Nat) (crowd : Crowd) : 0 ≤ squareUpTo far crowd := rsum_nonneg _ _ fun place _ => squareAt_nonneg crowd place

/-- Place by place no longer, so no longer. -/
theorem CrowdAtMost.of_squareAt_le {whole : Fraction} {far : Nat} {crowd other : Crowd} {times : Fraction} (short : CrowdAtMost whole far other times) (each : ∀ place, squareAt crowd place ≤ squareAt other place) : CrowdAtMost whole far crowd times :=
  ⟨short.1, OrderedFieldFacts.le_trans (rsum_le _ _ _ fun place _ => each place) short.2⟩

/-- A larger bound will do. -/
theorem CrowdAtMost.mono {whole : Fraction} {far : Nat} {crowd : Crowd} {times more : Fraction} (nonneg : 0 ≤ whole) (short : CrowdAtMost whole far crowd times) (le : times ≤ more) : CrowdAtMost whole far crowd more :=
  ⟨OrderedFieldFacts.le_trans short.1 le, OrderedFieldFacts.le_trans short.2 (OrderedFieldFacts.mul_le_mul_of_nonneg_right (Moves.Shortcuts.mul_le_mul' short.1 short.1 le le) nonneg)⟩

/-- Times one number throughout. -/
theorem squareAt_mul (z : ComplexNumber Fraction) (crowd : Crowd) (place : Nat) : squareAt (fun going place => z * crowd going place) place = ComplexNumber.squaredNorm z * squareAt crowd place := by
  show ComplexNumber.squaredNorm (ComplexNumber.mul _ _) + ComplexNumber.squaredNorm (ComplexNumber.mul _ _) = _ * (ComplexNumber.squaredNorm _ + ComplexNumber.squaredNorm _)
  rw [ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms]; constructive_ring

/-- Times a number that isn't below nought. -/
theorem CrowdAtMost.scale {whole : Fraction} {far : Nat} {crowd : Crowd} {times size : Fraction} (size_nonneg : 0 ≤ size) (short : CrowdAtMost whole far crowd times) : CrowdAtMost whole far (fun going place => ⟨size, 0⟩ * crowd going place) (size * times) := by
  refine ⟨OrderedFieldFacts.mul_nonneg size_nonneg short.1, ?_⟩
  have scaled : squareUpTo far (fun going place => ⟨size, 0⟩ * crowd going place) = size * size * squareUpTo far crowd := by
    unfold squareUpTo; rw [← rsum_mul]; refine rsum_congr _ fun place _ => ?_
    rw [squareAt_mul]; show (size * size + 0 * 0) * _ = _; constructive_ring
  rw [scaled]
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_left short.2 (OrderedFieldFacts.mul_self_nonneg size)
  constructive_linarith

/-- How far two crowds point along each other at one place. -/
def alongAt (first second : Crowd) (place : Nat) : Fraction :=
  (first true place).re * (second true place).re + (first true place).im * (second true place).im + ((first false place).re * (second false place).re + (first false place).im * (second false place).im)

theorem squareUpTo_add (p q : Fraction) (far : Nat) (first second : Crowd) :
    squareUpTo far (fun going place => ⟨p, 0⟩ * first going place + ⟨q, 0⟩ * second going place) = p * p * squareUpTo far first + 2 * (p * q) * rsum (alongAt first second) far + q * q * squareUpTo far second := by
  unfold squareUpTo; rw [← rsum_mul, ← rsum_mul, ← rsum_mul, ← rsum_add, ← rsum_add]
  refine rsum_congr _ fun place _ => ?_
  have one (z w : ComplexNumber Fraction) : ComplexNumber.squaredNorm (⟨p, 0⟩ * z + ⟨q, 0⟩ * w) = p * p * ComplexNumber.squaredNorm z + 2 * (p * q) * (z.re * w.re + z.im * w.im) + q * q * ComplexNumber.squaredNorm w := by
    show (p * z.re - 0 * z.im + (q * w.re - 0 * w.im)) * (p * z.re - 0 * z.im + (q * w.re - 0 * w.im)) + (p * z.im + 0 * z.re + (q * w.im + 0 * w.re)) * (p * z.im + 0 * z.re + (q * w.im + 0 * w.re)) = p * p * (z.re * z.re + z.im * z.im) + 2 * (p * q) * (z.re * w.re + z.im * w.im) + q * q * (w.re * w.re + w.im * w.im)
    constructive_ring
  unfold squareAt alongAt; rw [one, one]; constructive_ring

/-- **Lengths of crowds add.** *Standard terms:* the triangle inequality. -/
theorem CrowdAtMost.add {whole : Fraction} {far : Nat} {first second : Crowd} {a b : Fraction} (first_short : CrowdAtMost whole far first a) (second_short : CrowdAtMost whole far second b) : CrowdAtMost whole far (fun going place => first going place + second going place) (a + b) := by
  have cross := TimePathsFollowClocks.le_mul_mul_of_square_nonneg first_short.1 second_short.1 first_short.2 second_short.2 fun p q => by
    have h := squareUpTo_nonneg far fun going place => ⟨p, 0⟩ * first going place + ⟨q, 0⟩ * second going place
    rwa [squareUpTo_add] at h
  have expand := squareUpTo_add 1 1 far first second
  rw [show (fun going place => (⟨1, 0⟩ : ComplexNumber Fraction) * first going place + ⟨1, 0⟩ * second going place) = fun going place => first going place + second going place from funext fun going => funext fun place => by show (1 : ComplexNumber Fraction) * _ + 1 * _ = _; constructive_ring] at expand
  have s := first_short.2; have s' := second_short.2
  exact ⟨OrderedFieldFacts.add_nonneg first_short.1 second_short.1, by rw [expand]; constructive_linarith⟩

/-! ## What a step keeps -/

/-- The weight of going on, `c`, and of a turn, `s` at a right angle to it. -/
abbrev stayOf (c : Fraction) : ComplexNumber Fraction := ⟨c, 0⟩
@[inherit_doc stayOf] abbrev turnOf (s : Fraction) : ComplexNumber Fraction := ⟨0, s⟩

/-- What stands at a place once it has gone on or turned, and hasn't moved yet. -/
def turnedOrNot (stay turn : ComplexNumber Fraction) (crowd : Crowd) : Crowd := fun going place => stay * crowd going place + turn * crowd (!going) place

/-- Turning or going on keeps the square at each place, since the two weights stand at a right angle and their squares make one. -/
theorem squareAt_turnedOrNot {c s : Fraction} (weights : c * c + s * s = 1) (crowd : Crowd) (place : Nat) : squareAt (turnedOrNot (stayOf c) (turnOf s) crowd) place = squareAt crowd place := by
  have both (z w : ComplexNumber Fraction) : ComplexNumber.squaredNorm (stayOf c * z + turnOf s * w) + ComplexNumber.squaredNorm (stayOf c * w + turnOf s * z) = (c * c + s * s) * (ComplexNumber.squaredNorm z + ComplexNumber.squaredNorm w) := by
    show (c * z.re - 0 * z.im + (0 * w.re - s * w.im)) * (c * z.re - 0 * z.im + (0 * w.re - s * w.im)) + (c * z.im + 0 * z.re + (0 * w.im + s * w.re)) * (c * z.im + 0 * z.re + (0 * w.im + s * w.re)) + ((c * w.re - 0 * w.im + (0 * z.re - s * z.im)) * (c * w.re - 0 * w.im + (0 * z.re - s * z.im)) + (c * w.im + 0 * w.re + (0 * z.im + s * z.re)) * (c * w.im + 0 * w.re + (0 * z.im + s * z.re))) = (c * c + s * s) * (z.re * z.re + z.im * z.im + (w.re * w.re + w.im * w.im))
    constructive_ring
  exact (both _ _).trans (by rw [weights]; exact Lean.Grind.Semiring.one_mul _)

/-- What goes to the right moves on by one place. -/
def moved (crowd : Crowd) : Crowd
  | true, 0 => 0
  | true, place + 1 => crowd true place
  | false, place => crowd false place

theorem oneStepOn_eq_moved_turnedOrNot (stay turn : ComplexNumber Fraction) (crowd : Crowd) : oneStepOn stay turn crowd = moved (turnedOrNot stay turn crowd) := by
  funext going place; cases going <;> cases place <;> rfl

/-- Moving on makes no crowd longer. -/
theorem squareUpTo_moved_le (far : Nat) (crowd : Crowd) : squareUpTo far (moved crowd) ≤ squareUpTo far crowd := by
  cases far with
  | zero => exact OrderedFieldFacts.le_refl
  | succ far =>
    have right_only : rsum (fun place => ComplexNumber.squaredNorm (moved crowd true place)) (far + 1) ≤ rsum (fun place => ComplexNumber.squaredNorm (crowd true place)) (far + 1) := by
      rw [rsum_shift]
      show (0 * 0 + 0 * 0) + rsum (fun place => ComplexNumber.squaredNorm (crowd true place)) far ≤ rsum (fun place => ComplexNumber.squaredNorm (crowd true place)) far + ComplexNumber.squaredNorm (crowd true far)
      have := TimePathsFollowClocks.squaredNorm_nonneg (crowd true far); constructive_linarith
    have split (crowd : Crowd) : squareUpTo (far + 1) crowd = rsum (fun place => ComplexNumber.squaredNorm (crowd true place)) (far + 1) + rsum (fun place => ComplexNumber.squaredNorm (crowd false place)) (far + 1) := rsum_add _ _ _
    rw [split, split]; exact OrderedFieldFacts.add_le_add_right right_only _

/-- **A step makes no crowd longer.** *Standard terms:* the step is unitary, and the places past `far` are left out. -/
theorem CrowdAtMost.oneStepOn {c s : Fraction} (weights : c * c + s * s = 1) {whole : Fraction} {far : Nat} {crowd : Crowd} {times : Fraction} (short : CrowdAtMost whole far crowd times) : CrowdAtMost whole far (oneStepOn (stayOf c) (turnOf s) crowd) times := by
  refine ⟨short.1, OrderedFieldFacts.le_trans ?_ short.2⟩
  rw [oneStepOn_eq_moved_turnedOrNot]
  exact OrderedFieldFacts.le_trans (squareUpTo_moved_le _ _) (OrderedFieldFacts.le_of_eq (rsum_congr _ fun place _ => squareAt_turnedOrNot weights crowd place))

/-- **Nothing is lost while there is room.** While the crowd hasn't come to the last place, a step keeps its square just as it is. So the whole can't shrink to nought, whatever the arrows do. -/
theorem squareUpTo_oneStepOn {c s : Fraction} (weights : c * c + s * s = 1) {far : Nat} {crowd : Crowd} (room : ∀ going, crowd going far = 0) : squareUpTo (far + 1) (oneStepOn (stayOf c) (turnOf s) crowd) = squareUpTo (far + 1) crowd := by
  have empty : squareAt crowd far = 0 := by unfold squareAt; rw [room, room]; show (0 * 0 + 0 * 0) + (0 * 0 + 0 * 0) = (0 : Fraction); constructive_ring
  have empty' : squareAt (turnedOrNot (stayOf c) (turnOf s) crowd) far = 0 := (squareAt_turnedOrNot weights crowd far).trans empty
  have none : ComplexNumber.squaredNorm (turnedOrNot (stayOf c) (turnOf s) crowd true far) = 0 := by
    unfold turnedOrNot; rw [room, room]
    show (c * 0 - 0 * 0 + (0 * 0 - s * 0)) * (c * 0 - 0 * 0 + (0 * 0 - s * 0)) + (c * 0 + 0 * 0 + (0 * 0 + s * 0)) * (c * 0 + 0 * 0 + (0 * 0 + s * 0)) = 0; constructive_ring
  rw [oneStepOn_eq_moved_turnedOrNot]
  refine Eq.trans ?_ (rsum_congr (far + 1) fun place _ => squareAt_turnedOrNot weights crowd place)
  generalize turnedOrNot (stayOf c) (turnOf s) crowd = there at none
  have split (crowd : Crowd) : squareUpTo (far + 1) crowd = rsum (fun place => ComplexNumber.squaredNorm (crowd true place)) (far + 1) + rsum (fun place => ComplexNumber.squaredNorm (crowd false place)) (far + 1) := rsum_add _ _ _
  refine (split _).trans (Eq.trans ?_ (split there).symm)
  refine congrArg (· + _) ?_
  rw [rsum_shift]
  show (0 * 0 + 0 * 0) + rsum (fun place => ComplexNumber.squaredNorm (there true place)) far = rsum (fun place => ComplexNumber.squaredNorm (there true place)) far + ComplexNumber.squaredNorm (there true far)
  rw [none]; constructive_ring

/-! ## How far astray a crowd is -/

/-- **How far astray** a place is after so many steps: how many more steps went to the right than to the left, counted from the middle of the start. The straight path is astray by nought. -/
def astray (middle : Fraction) (steps place : Nat) : Fraction := 2 * (place - middle) - steps

/-- Weigh each arrow by how far astray it is. -/
def weighedAstray (middle : Fraction) (steps : Nat) (crowd : Crowd) : Crowd := fun going place => ⟨astray middle steps place, 0⟩ * crowd going place

/-- A small swap of the two ways of going, which takes the shaking out of how far astray a crowd is. -/
def leaning (c s : Fraction) (crowd : Crowd) : Crowd
  | true, place => ⟨-s, 0⟩ * crowd true place + ⟨0, c⟩ * crowd false place
  | false, place => ⟨s, 0⟩ * crowd false place + ⟨0, -c⟩ * crowd true place

/-- How far astray, with the shaking taken out: `2s` times how far astray, and the small swap. -/
def steadyAstray (c s middle : Fraction) (steps : Nat) (crowd : Crowd) : Crowd := fun going place => ⟨2 * s, 0⟩ * weighedAstray middle steps crowd going place + leaning c s crowd going place

/-- The crowd one place on. -/
def onePlaceOn (crowd : Crowd) : Crowd
  | _, 0 => 0
  | going, place + 1 => crowd going place

/-- **How uneven a crowd is**: what each place has more than the place before it. -/
def unevenness (crowd : Crowd) : Crowd := fun going place => crowd going place - onePlaceOn crowd going place

/-- Being uneven goes along with the crowd, since a step does the same at every place. -/
theorem unevenness_oneStepOn (stay turn : ComplexNumber Fraction) (crowd : Crowd) : unevenness (oneStepOn stay turn crowd) = oneStepOn stay turn (unevenness crowd) := by
  funext going place
  cases going
  · cases place with
    | zero => show stay * crowd false 0 + turn * crowd true 0 - 0 = stay * (crowd false 0 - 0) + turn * (crowd true 0 - 0); constructive_ring
    | succ place => show stay * crowd false (place + 1) + turn * crowd true (place + 1) - (stay * crowd false place + turn * crowd true place) = stay * (crowd false (place + 1) - crowd false place) + turn * (crowd true (place + 1) - crowd true place); constructive_ring
  · cases place with
    | zero => show (0 : ComplexNumber Fraction) - 0 = 0; constructive_ring
    | succ place => cases place with
      | zero => show stay * crowd true 0 + turn * crowd false 0 - 0 = stay * (crowd true 0 - 0) + turn * (crowd false 0 - 0); constructive_ring
      | succ place => show stay * crowd true (place + 1) + turn * crowd false (place + 1) - (stay * crowd true place + turn * crowd false place) = stay * (crowd true (place + 1) - crowd true place) + turn * (crowd false (place + 1) - crowd false place); constructive_ring

/-- What stays, for `steadyAstray_oneStepOn`: `z` and `w` are what goes to the right and to the left at a place, and `z'` and `w'` at the place before. -/
theorem steady_at_place_that_stays (c s x : Fraction) (z w z' w' : ComplexNumber Fraction) :
    ⟨2 * s, 0⟩ * (⟨x - 1, 0⟩ * (stayOf c * w + turnOf s * z)) + (⟨s, 0⟩ * (stayOf c * w + turnOf s * z) + ⟨0, -c⟩ * (stayOf c * z' + turnOf s * w')) = stayOf c * (⟨2 * s, 0⟩ * (⟨x, 0⟩ * w) + (⟨s, 0⟩ * w + ⟨0, -c⟩ * z)) + turnOf s * (⟨2 * s, 0⟩ * (⟨x, 0⟩ * z) + (⟨-s, 0⟩ * z + ⟨0, c⟩ * w)) + ⟨0, c⟩ * (stayOf c * (z - z') + turnOf s * (w - w')) := by
  obtain ⟨a, b⟩ := z; obtain ⟨d, e⟩ := w; obtain ⟨a', b'⟩ := z'; obtain ⟨d', e'⟩ := w'
  refine ComplexNumber.ext ?_ ?_
  · show (2 * s) * ((x - 1) * (c * d - 0 * e + (0 * a - s * b)) - 0 * (c * e + 0 * d + (0 * b + s * a))) - 0 * ((x - 1) * (c * e + 0 * d + (0 * b + s * a)) + 0 * (c * d - 0 * e + (0 * a - s * b))) + (s * (c * d - 0 * e + (0 * a - s * b)) - 0 * (c * e + 0 * d + (0 * b + s * a)) + (0 * (c * a' - 0 * b' + (0 * d' - s * e')) - -c * (c * b' + 0 * a' + (0 * e' + s * d')))) =
      c * ((2 * s) * (x * d - 0 * e) - 0 * (x * e + 0 * d) + (s * d - 0 * e + (0 * a - -c * b))) - 0 * ((2 * s) * (x * e + 0 * d) + 0 * (x * d - 0 * e) + (s * e + 0 * d + (0 * b + -c * a))) + (0 * ((2 * s) * (x * a - 0 * b) - 0 * (x * b + 0 * a) + (-s * a - 0 * b + (0 * d - c * e))) - s * ((2 * s) * (x * b + 0 * a) + 0 * (x * a - 0 * b) + (-s * b + 0 * a + (0 * e + c * d)))) + (0 * (c * (a - a') - 0 * (b - b') + (0 * (d - d') - s * (e - e'))) - c * (c * (b - b') + 0 * (a - a') + (0 * (e - e') + s * (d - d'))))
    constructive_ring
  · show (2 * s) * ((x - 1) * (c * e + 0 * d + (0 * b + s * a)) + 0 * (c * d - 0 * e + (0 * a - s * b))) + 0 * ((x - 1) * (c * d - 0 * e + (0 * a - s * b)) - 0 * (c * e + 0 * d + (0 * b + s * a))) + (s * (c * e + 0 * d + (0 * b + s * a)) + 0 * (c * d - 0 * e + (0 * a - s * b)) + (0 * (c * b' + 0 * a' + (0 * e' + s * d')) + -c * (c * a' - 0 * b' + (0 * d' - s * e')))) =
      c * ((2 * s) * (x * e + 0 * d) + 0 * (x * d - 0 * e) + (s * e + 0 * d + (0 * b + -c * a))) + 0 * ((2 * s) * (x * d - 0 * e) - 0 * (x * e + 0 * d) + (s * d - 0 * e + (0 * a - -c * b))) + (0 * ((2 * s) * (x * b + 0 * a) + 0 * (x * a - 0 * b) + (-s * b + 0 * a + (0 * e + c * d))) + s * ((2 * s) * (x * a - 0 * b) - 0 * (x * b + 0 * a) + (-s * a - 0 * b + (0 * d - c * e)))) + (0 * (c * (b - b') + 0 * (a - a') + (0 * (e - e') + s * (d - d'))) + c * (c * (a - a') - 0 * (b - b') + (0 * (d - d') - s * (e - e'))))
    constructive_ring

/-- What moves on: the same with the two ways of going the other way round. -/
theorem steady_at_place_that_moves (c s x : Fraction) (z w z' w' : ComplexNumber Fraction) :
    ⟨2 * s, 0⟩ * (⟨x + 1, 0⟩ * (stayOf c * z' + turnOf s * w')) + (⟨-s, 0⟩ * (stayOf c * z' + turnOf s * w') + ⟨0, c⟩ * (stayOf c * w + turnOf s * z)) = stayOf c * (⟨2 * s, 0⟩ * (⟨x, 0⟩ * z') + (⟨-s, 0⟩ * z' + ⟨0, c⟩ * w')) + turnOf s * (⟨2 * s, 0⟩ * (⟨x, 0⟩ * w') + (⟨s, 0⟩ * w' + ⟨0, -c⟩ * z')) + ⟨0, c⟩ * (stayOf c * (w - w') + turnOf s * (z - z')) := by
  obtain ⟨a, b⟩ := z; obtain ⟨d, e⟩ := w; obtain ⟨a', b'⟩ := z'; obtain ⟨d', e'⟩ := w'
  refine ComplexNumber.ext ?_ ?_
  · show (2 * s) * ((x + 1) * (c * a' - 0 * b' + (0 * d' - s * e')) - 0 * (c * b' + 0 * a' + (0 * e' + s * d'))) - 0 * ((x + 1) * (c * b' + 0 * a' + (0 * e' + s * d')) + 0 * (c * a' - 0 * b' + (0 * d' - s * e'))) + (-s * (c * a' - 0 * b' + (0 * d' - s * e')) - 0 * (c * b' + 0 * a' + (0 * e' + s * d')) + (0 * (c * d - 0 * e + (0 * a - s * b)) - c * (c * e + 0 * d + (0 * b + s * a)))) =
      c * ((2 * s) * (x * a' - 0 * b') - 0 * (x * b' + 0 * a') + (-s * a' - 0 * b' + (0 * d' - c * e'))) - 0 * ((2 * s) * (x * b' + 0 * a') + 0 * (x * a' - 0 * b') + (-s * b' + 0 * a' + (0 * e' + c * d'))) + (0 * ((2 * s) * (x * d' - 0 * e') - 0 * (x * e' + 0 * d') + (s * d' - 0 * e' + (0 * a' - -c * b'))) - s * ((2 * s) * (x * e' + 0 * d') + 0 * (x * d' - 0 * e') + (s * e' + 0 * d' + (0 * b' + -c * a')))) + (0 * (c * (d - d') - 0 * (e - e') + (0 * (a - a') - s * (b - b'))) - c * (c * (e - e') + 0 * (d - d') + (0 * (b - b') + s * (a - a'))))
    constructive_ring
  · show (2 * s) * ((x + 1) * (c * b' + 0 * a' + (0 * e' + s * d')) + 0 * (c * a' - 0 * b' + (0 * d' - s * e'))) + 0 * ((x + 1) * (c * a' - 0 * b' + (0 * d' - s * e')) - 0 * (c * b' + 0 * a' + (0 * e' + s * d'))) + (-s * (c * b' + 0 * a' + (0 * e' + s * d')) + 0 * (c * a' - 0 * b' + (0 * d' - s * e')) + (0 * (c * e + 0 * d + (0 * b + s * a)) + c * (c * d - 0 * e + (0 * a - s * b)))) =
      c * ((2 * s) * (x * b' + 0 * a') + 0 * (x * a' - 0 * b') + (-s * b' + 0 * a' + (0 * e' + c * d'))) + 0 * ((2 * s) * (x * a' - 0 * b') - 0 * (x * b' + 0 * a') + (-s * a' - 0 * b' + (0 * d' - c * e'))) + (0 * ((2 * s) * (x * e' + 0 * d') + 0 * (x * d' - 0 * e') + (s * e' + 0 * d' + (0 * b' + -c * a'))) + s * ((2 * s) * (x * d' - 0 * e') - 0 * (x * e' + 0 * d') + (s * d' - 0 * e' + (0 * a' - -c * b')))) + (0 * (c * (e - e') + 0 * (d - d') + (0 * (b - b') + s * (a - a'))) + c * (c * (d - d') - 0 * (e - e') + (0 * (a - a') - s * (b - b'))))
    constructive_ring

/-- **A step moves a crowd astray only by how uneven it is.** Plain words: with the shaking taken out, a step changes how far astray the crowd is by nothing but its unevenness, times the weight of going on. An even crowd stays where it is. -/
theorem steadyAstray_oneStepOn (c s middle : Fraction) (steps : Nat) (crowd : Crowd) :
    steadyAstray c s middle (steps + 1) (oneStepOn (stayOf c) (turnOf s) crowd) = fun going place => oneStepOn (stayOf c) (turnOf s) (steadyAstray c s middle steps crowd) going place + ⟨0, c⟩ * turnedOrNot (stayOf c) (turnOf s) (unevenness crowd) (!going) place := by
  have count (place : Nat) : ((place + 1 : Nat) : Fraction) = place + 1 := Lean.Grind.Semiring.natCast_succ place
  have stays (place : Nat) : astray middle (steps + 1) place = astray middle steps place - 1 := by unfold astray; rw [count]; constructive_ring
  have moves (place : Nat) : astray middle (steps + 1) (place + 1) = astray middle steps place + 1 := by unfold astray; rw [count, count]; constructive_ring
  funext going place
  cases going
  · have here := steady_at_place_that_stays c s (astray middle steps place) (crowd true place) (crowd false place) (onePlaceOn crowd true place) (onePlaceOn crowd false place)
    refine Eq.trans ?_ here
    show (⟨2 * s, 0⟩ : ComplexNumber Fraction) * (⟨astray middle (steps + 1) place, 0⟩ * _) + _ = _
    rw [stays]
    cases place with
    | zero => rw [show stayOf c * onePlaceOn crowd true 0 + turnOf s * onePlaceOn crowd false 0 = 0 by show stayOf c * 0 + turnOf s * 0 = 0; constructive_ring]; rfl
    | succ place => rfl
  · cases place with
    | zero =>
      show ⟨2 * s, 0⟩ * (⟨astray middle (steps + 1) 0, 0⟩ * 0) + (⟨-s, 0⟩ * 0 + ⟨0, c⟩ * (stayOf c * crowd false 0 + turnOf s * crowd true 0)) = 0 + ⟨0, c⟩ * (stayOf c * (crowd false 0 - 0) + turnOf s * (crowd true 0 - 0))
      constructive_ring
    | succ place =>
      refine Eq.trans ?_ (steady_at_place_that_moves c s (astray middle steps place) (crowd true (place + 1)) (crowd false (place + 1)) (crowd true place) (crowd false place))
      show (⟨2 * s, 0⟩ : ComplexNumber Fraction) * (⟨astray middle (steps + 1) (place + 1), 0⟩ * _) + _ = _
      rw [moves]; rfl

/-- The small swap is no longer than the crowd itself. -/
theorem squareAt_leaning {c s : Fraction} (weights : c * c + s * s = 1) (crowd : Crowd) (place : Nat) : squareAt (leaning c s crowd) place = squareAt crowd place := by
  have both (z w : ComplexNumber Fraction) : ComplexNumber.squaredNorm (⟨-s, 0⟩ * z + ⟨0, c⟩ * w) + ComplexNumber.squaredNorm (⟨s, 0⟩ * w + ⟨0, -c⟩ * z) = (c * c + s * s) * (ComplexNumber.squaredNorm z + ComplexNumber.squaredNorm w) := by
    show (-s * z.re - 0 * z.im + (0 * w.re - c * w.im)) * (-s * z.re - 0 * z.im + (0 * w.re - c * w.im)) + (-s * z.im + 0 * z.re + (0 * w.im + c * w.re)) * (-s * z.im + 0 * z.re + (0 * w.im + c * w.re)) + ((s * w.re - 0 * w.im + (0 * z.re - -c * z.im)) * (s * w.re - 0 * w.im + (0 * z.re - -c * z.im)) + (s * w.im + 0 * w.re + (0 * z.im + -c * z.re)) * (s * w.im + 0 * w.re + (0 * z.im + -c * z.re))) = (c * c + s * s) * (z.re * z.re + z.im * z.im + (w.re * w.re + w.im * w.im))
    constructive_ring
  exact (both _ _).trans (by rw [weights]; exact Lean.Grind.Semiring.one_mul _)

/-- **How far astray a crowd can get.** Plain words: let a crowd start at most `spread` astray and at most `uneven` uneven. After any number of steps it is astray by no more than it was, and one over the weight of a turn, and a share of its unevenness for each step. So a crowd that starts smooth stays close to the straight path, whichever ways it goes at the start. All here is said of `2s` times how far astray.

*Known:* a wave packet at rest spreads only by its range of speeds, and the shaking is the *Zitterbewegung*. -/
theorem crowd_stays_close_to_straight_path {c s : Fraction} (stay_nonneg : 0 ≤ c) (turn_nonneg : 0 ≤ s) (weights : c * c + s * s = 1) {whole : Fraction} {far : Nat} {start : Crowd} {middle spread uneven : Fraction}
    (itself : CrowdAtMost whole far start 1) (starts_near : CrowdAtMost whole far (weighedAstray middle 0 start) spread) (starts_smooth : CrowdAtMost whole far (unevenness start) uneven) (steps : Nat) :
    CrowdAtMost whole far (fun going place => ⟨2 * s, 0⟩ * weighedAstray middle steps (after (stayOf c) (turnOf s) start steps) going place) (2 * s * spread + 2 + steps * (c * uneven)) := by
  have smooth (steps : Nat) : CrowdAtMost whole far (unevenness (after (stayOf c) (turnOf s) start steps)) uneven := by
    induction steps with
    | zero => exact starts_smooth
    | succ steps known => show CrowdAtMost whole far (unevenness (oneStepOn _ _ _)) uneven; rw [unevenness_oneStepOn]; exact known.oneStepOn weights
  have length (steps : Nat) : CrowdAtMost whole far (after (stayOf c) (turnOf s) start steps) 1 := by
    induction steps with
    | zero => exact itself
    | succ steps known => exact known.oneStepOn weights
  have twice_nonneg : 0 ≤ 2 * s := by constructive_linarith
  have steady (steps : Nat) : CrowdAtMost whole far (steadyAstray c s middle steps (after (stayOf c) (turnOf s) start steps)) (2 * s * spread + 1 + steps * (c * uneven)) := by
    induction steps with
    | zero =>
      have := (starts_near.scale twice_nonneg).add (itself.of_squareAt_le fun place => OrderedFieldFacts.le_of_eq (squareAt_leaning weights start place))
      rw [Lean.Grind.Semiring.natCast_zero, show 2 * s * spread + 1 + 0 * (c * uneven) = 2 * s * spread + 1 by constructive_ring]; exact this
    | succ steps known =>
      show CrowdAtMost whole far (steadyAstray c s middle (steps + 1) (oneStepOn _ _ _)) _
      rw [steadyAstray_oneStepOn, Lean.Grind.Semiring.natCast_succ, show 2 * s * spread + 1 + ((steps : Fraction) + 1) * (c * uneven) = 2 * s * spread + 1 + steps * (c * uneven) + c * uneven by constructive_ring]
      refine (known.oneStepOn weights).add (((smooth steps).scale stay_nonneg).of_squareAt_le fun place => OrderedFieldFacts.le_of_eq ?_)
      refine Eq.trans ?_ ((congrArg (c * c * ·) (squareAt_turnedOrNot weights (unevenness (after (stayOf c) (turnOf s) start steps)) place)).trans ?_)
      · refine (Lean.Grind.Semiring.add_comm _ _).trans ((squareAt_mul ⟨0, c⟩ (turnedOrNot (stayOf c) (turnOf s) (unevenness (after (stayOf c) (turnOf s) start steps))) place).trans ?_)
        show (0 * 0 + c * c) * _ = _; constructive_ring
      · rw [squareAt_mul]; show _ = (c * c + 0 * 0) * _; constructive_ring
  have back := (steady steps).add ((length steps).of_squareAt_le (crowd := fun going place => -1 * leaning c s (after (stayOf c) (turnOf s) start steps) going place) fun place => OrderedFieldFacts.le_of_eq ?_)
  · rw [show 2 * s * spread + 2 + steps * (c * uneven) = 2 * s * spread + 1 + steps * (c * uneven) + 1 by constructive_ring]
    rwa [show (fun going place => ⟨2 * s, 0⟩ * weighedAstray middle steps (after (stayOf c) (turnOf s) start steps) going place) = fun going place => steadyAstray c s middle steps (after (stayOf c) (turnOf s) start steps) going place + -1 * leaning c s (after (stayOf c) (turnOf s) start steps) going place from funext fun going => funext fun place => by unfold steadyAstray; constructive_ring]
  · rw [squareAt_mul, squareAt_leaning weights, show ComplexNumber.squaredNorm (-1 : ComplexNumber Fraction) = 1 by decide +kernel]; exact Lean.Grind.Semiring.one_mul _

/-! ## Leaving out what strays -/

/-- Whether a place is within `near` of the straight path. -/
def IsNear (middle near : Fraction) (steps place : Nat) : Prop := -near ≤ astray middle steps place ∧ astray middle steps place ≤ near

instance (middle near : Fraction) (steps place : Nat) : Decidable (IsNear middle near steps place) := inferInstanceAs (Decidable (_ ∧ _))

/-- Keep what is near the straight path and drop the rest. -/
def keepNear (middle near : Fraction) (steps : Nat) (crowd : Crowd) : Crowd := fun going place => if IsNear middle near steps place then crowd going place else 0

/-- What is dropped. -/
def dropNear (middle near : Fraction) (steps : Nat) (crowd : Crowd) : Crowd := fun going place => if IsNear middle near steps place then 0 else crowd going place

/-- **The crowd of the zigzags that are near at every stop.** It goes on as `after` does. At each step that is a stop, what isn't near the straight path is dropped. -/
def nearAtStops (stay turn : ComplexNumber Fraction) (stop : Nat → Bool) (middle near : Fraction) (start : Crowd) : Nat → Crowd
  | 0 => start
  | steps + 1 => if stop (steps + 1) then keepNear middle near (steps + 1) (oneStepOn stay turn (nearAtStops stay turn stop middle near start steps)) else oneStepOn stay turn (nearAtStops stay turn stop middle near start steps)

/-- How many stops there are up to a step. -/
def stopsUpTo (stop : Nat → Bool) : Nat → Nat
  | 0 => 0
  | steps + 1 => stopsUpTo stop steps + if stop (steps + 1) then 1 else 0

theorem squareAt_zero : squareAt (fun _ _ => 0) = fun _ => 0 := by
  funext place; show (0 * 0 + 0 * 0) + (0 * 0 + 0 * 0) = (0 : Fraction); constructive_ring

/-- What is far astray weighs more for it, so there can't be much of it. *Standard terms:* Chebyshev's inequality. -/
theorem squareAt_dropNear_le {middle near : Fraction} (near_nonneg : 0 ≤ near) (steps : Nat) (crowd : Crowd) (place : Nat) :
    squareAt (fun going place => ⟨near, 0⟩ * dropNear middle near steps crowd going place) place ≤ squareAt (weighedAstray middle steps crowd) place := by
  have weighed : squareAt (weighedAstray middle steps crowd) place = astray middle steps place * astray middle steps place * squareAt crowd place := by
    show squareAt (fun going _ => ⟨astray middle steps place, 0⟩ * crowd going place) place = _
    rw [squareAt_mul ⟨astray middle steps place, 0⟩ fun going _ => crowd going place]; show (_ * _ + 0 * 0) * squareAt crowd place = _; constructive_ring
  rw [squareAt_mul, weighed]
  show (near * near + 0 * 0) * _ ≤ _
  by_cases is_near : IsNear middle near steps place
  · have nought : squareAt (dropNear middle near steps crowd) place = 0 := by
      show ComplexNumber.squaredNorm (if _ then _ else _) + ComplexNumber.squaredNorm (if _ then _ else _) = _
      rw [ite_eq_left is_near, ite_eq_left is_near]; show (0 * 0 + 0 * 0) + (0 * 0 + 0 * 0) = (0 : Fraction); constructive_ring
    rw [nought]; have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_self_nonneg (astray middle steps place)) (squareAt_nonneg crowd place); constructive_linarith
  · have all : squareAt (dropNear middle near steps crowd) place = squareAt crowd place := by
      show ComplexNumber.squaredNorm (if _ then _ else _) + ComplexNumber.squaredNorm (if _ then _ else _) = _
      rw [ite_eq_right is_near, ite_eq_right is_near]; rfl
    rw [all]
    refine OrderedFieldFacts.mul_le_mul_of_nonneg_right ?_ (squareAt_nonneg crowd place)
    generalize gap : astray middle steps place = x at *
    by_cases left : -near ≤ x
    · have right : near < x := OrderedFieldFacts.lt_of_not_le fun le => is_near ⟨by rw [gap]; exact left, by rw [gap]; exact le⟩
      have := Moves.Shortcuts.mul_le_mul' near_nonneg near_nonneg (OrderedFieldFacts.le_of_lt right) (OrderedFieldFacts.le_of_lt right)
      constructive_linarith
    · have low : near ≤ -x := by have := OrderedFieldFacts.lt_of_not_le left; constructive_linarith
      have := Moves.Shortcuts.mul_le_mul' near_nonneg near_nonneg low low
      constructive_linarith

theorem squareAt_keepNear_le (middle near : Fraction) (steps : Nat) (crowd : Crowd) (place : Nat) : squareAt (keepNear middle near steps crowd) place ≤ squareAt crowd place := by
  have nonneg := squareAt_nonneg crowd place
  by_cases is_near : IsNear middle near steps place
  · refine OrderedFieldFacts.le_of_eq ?_
    show ComplexNumber.squaredNorm (if _ then _ else _) + ComplexNumber.squaredNorm (if _ then _ else _) = _
    rw [ite_eq_left is_near, ite_eq_left is_near]; rfl
  · show ComplexNumber.squaredNorm (if _ then _ else _) + ComplexNumber.squaredNorm (if _ then _ else _) ≤ _
    rw [ite_eq_right is_near, ite_eq_right is_near]; show (0 * 0 + 0 * 0) + (0 * 0 + 0 * 0) ≤ _; constructive_linarith

theorem oneStepOn_mul_sub (stay turn size : ComplexNumber Fraction) (first second : Crowd) : oneStepOn stay turn (fun going place => size * (first going place - second going place)) = fun going place => size * (oneStepOn stay turn first going place - oneStepOn stay turn second going place) := by
  funext going place
  cases going
  · show stay * (size * (first false place - second false place)) + turn * (size * (first true place - second true place)) = size * (stay * first false place + turn * first true place - (stay * second false place + turn * second true place)); constructive_ring
  · cases place with
    | zero => show (0 : ComplexNumber Fraction) = size * (0 - 0); constructive_ring
    | succ place => show stay * (size * (first true place - second true place)) + turn * (size * (first false place - second false place)) = size * (stay * first true place + turn * first false place - (stay * second true place + turn * second false place)); constructive_ring

/-- **What the zigzags that stray add up to.** Plain words: the whole crowd less the crowd that is near at every stop is what all the zigzags that stray at some stop come to. Each stop adds to it no more than what is far astray there. So it is at most the number of stops times how far astray the crowd can get, over how far is still near. -/
theorem rest_at_most_stops_times_share_astray {c s : Fraction} (stay_nonneg : 0 ≤ c) (turn_nonneg : 0 ≤ s) (weights : c * c + s * s = 1) {whole : Fraction} (whole_nonneg : 0 ≤ whole) {far : Nat} {start : Crowd} {middle spread uneven near : Fraction} (near_nonneg : 0 ≤ near)
    (itself : CrowdAtMost whole far start 1) (starts_near : CrowdAtMost whole far (weighedAstray middle 0 start) spread) (starts_smooth : CrowdAtMost whole far (unevenness start) uneven) (stop : Nat → Bool) (all : Nat) {steps : Nat} (within : steps ≤ all) :
    CrowdAtMost whole far (fun going place => ⟨2 * s * near, 0⟩ * (after (stayOf c) (turnOf s) start steps going place - nearAtStops (stayOf c) (turnOf s) stop middle near start steps going place)) (stopsUpTo stop steps * (2 * s * spread + 2 + all * (c * uneven))) := by
  induction steps with
  | zero =>
    show CrowdAtMost whole far (fun going place => _ * (start going place - start going place)) (((0 : Nat) : Fraction) * _)
    rw [Lean.Grind.Semiring.natCast_zero, show (fun going place => (⟨2 * s * near, 0⟩ : ComplexNumber Fraction) * (start going place - start going place)) = fun _ _ => 0 from funext fun _ => funext fun _ => by constructive_ring]
    refine ⟨OrderedFieldFacts.le_of_eq (by constructive_ring), OrderedFieldFacts.le_of_eq ?_⟩
    unfold squareUpTo; rw [squareAt_zero, rsum_zero]; constructive_ring
  | succ steps before =>
    have known := (before (Nat.le_of_succ_le within)).oneStepOn weights
    rw [oneStepOn_mul_sub] at known
    rw [show nearAtStops (stayOf c) (turnOf s) stop middle near start (steps + 1) = if stop (steps + 1) then keepNear middle near (steps + 1) (oneStepOn (stayOf c) (turnOf s) (nearAtStops (stayOf c) (turnOf s) stop middle near start steps)) else oneStepOn (stayOf c) (turnOf s) (nearAtStops (stayOf c) (turnOf s) stop middle near start steps) from rfl,
      show stopsUpTo stop (steps + 1) = stopsUpTo stop steps + if stop (steps + 1) then 1 else 0 from rfl, show after (stayOf c) (turnOf s) start (steps + 1) = oneStepOn (stayOf c) (turnOf s) (after (stayOf c) (turnOf s) start steps) from rfl]
    by_cases stops : stop (steps + 1) = true
    · rw [ite_eq_left stops, ite_eq_left stops, Lean.Grind.Semiring.natCast_succ]
      have twice_nonneg : 0 ≤ 2 * s := by constructive_linarith
      have astray_there := crowd_stays_close_to_straight_path stay_nonneg turn_nonneg weights itself starts_near starts_smooth (steps + 1)
      have dropped : CrowdAtMost whole far (fun going place => ⟨2 * s * near, 0⟩ * dropNear middle near (steps + 1) (after (stayOf c) (turnOf s) start (steps + 1)) going place) (2 * s * spread + 2 + ((steps + 1 : Nat) : Fraction) * (c * uneven)) := astray_there.of_squareAt_le fun place => by
        rw [squareAt_mul]
        refine OrderedFieldFacts.le_trans ?_ (OrderedFieldFacts.le_of_eq (squareAt_mul ⟨2 * s, 0⟩ (weighedAstray middle (steps + 1) (after (stayOf c) (turnOf s) start (steps + 1))) place).symm)
        refine OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_eq ?_) (OrderedFieldFacts.mul_le_mul_of_nonneg_left (squareAt_dropNear_le near_nonneg (steps + 1) (after (stayOf c) (turnOf s) start (steps + 1)) place) (TimePathsFollowClocks.squaredNorm_nonneg _))
        rw [squareAt_mul]; show (2 * s * near * (2 * s * near) + 0 * 0) * _ = (2 * s * (2 * s) + 0 * 0) * ((near * near + 0 * 0) * _); constructive_ring
      have more : 2 * s * spread + 2 + ((steps + 1 : Nat) : Fraction) * (c * uneven) ≤ 2 * s * spread + 2 + all * (c * uneven) := by
        have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le (α := Fraction) within) (OrderedFieldFacts.mul_nonneg stay_nonneg starts_smooth.1)
        constructive_linarith
      have kept := known.of_squareAt_le fun place => squareAt_keepNear_le middle near (steps + 1) _ place
      have both := kept.add (dropped.mono whole_nonneg more)
      rw [show ((stopsUpTo stop steps : Fraction) + 1) * (2 * s * spread + 2 + all * (c * uneven)) = stopsUpTo stop steps * (2 * s * spread + 2 + all * (c * uneven)) + (2 * s * spread + 2 + all * (c * uneven)) by constructive_ring]
      refine both.of_squareAt_le fun place => OrderedFieldFacts.le_of_eq (congrArg (fun crowd => squareAt crowd place) (funext fun going => funext fun place => ?_))
      show _ * (_ - if IsNear middle near (steps + 1) place then _ else _) = (if IsNear middle near (steps + 1) place then _ else _) + _ * (if IsNear middle near (steps + 1) place then _ else _)
      by_cases is_near : IsNear middle near (steps + 1) place
      · rw [ite_eq_left is_near, ite_eq_left is_near, ite_eq_left is_near]; dsimp only; constructive_ring
      · rw [ite_eq_right is_near, ite_eq_right is_near, ite_eq_right is_near]
        show _ = 0 + _ * oneStepOn _ _ (after _ _ start steps) going place; constructive_ring
    · rw [ite_eq_right stops, ite_eq_right stops]; exact known

/-! ## Zigzag by zigzag -/

/-- **The arrow one zigzag brings to a place.** The zigzag is read backwards: the way it goes now, then the ways it went before, back to the way it started. -/
def broughtBy (stay turn : ComplexNumber Fraction) (start : Crowd) : Bool → List Bool → Nat → ComplexNumber Fraction
  | now, [], place => start now place
  | true, _ :: _, 0 => 0
  | true, before :: earlier, place + 1 => (if before then stay else turn) * broughtBy stay turn start before earlier place
  | false, before :: earlier, place => (if before then turn else stay) * broughtBy stay turn start before earlier place

/-- Where the zigzag was at each time, read backwards from the place where it is now. -/
def placeAt : Bool → List Bool → Nat → Nat → Nat
  | _, [], place, _ => place
  | now, before :: earlier, place, time => if time = (before :: earlier).length then place else placeAt before earlier (if now then place - 1 else place) time

/-- Whether the zigzag was near the straight path at every stop. -/
def isNearAtStops (stop : Nat → Bool) (middle near : Fraction) : Bool → List Bool → Nat → Bool
  | _, [], _ => true
  | now, before :: earlier, place => (!stop (before :: earlier).length || decide (IsNear middle near (before :: earlier).length place)) && isNearAtStops stop middle near before earlier (if now then place - 1 else place)

theorem length_of_mem_stepsWithOrWithoutTurn : ∀ {steps : Nat} {zigzag : List Bool}, zigzag ∈ stepsWithOrWithoutTurn steps → zigzag.length = steps
  | 0, _, here => by rw [List.mem_singleton.1 here]; rfl
  | steps + 1, _, here => by
    rcases List.mem_append.1 here with here | here <;> obtain ⟨_, there, rfl⟩ := List.mem_map.1 here <;> exact congrArg (· + 1) (length_of_mem_stepsWithOrWithoutTurn there)

theorem sum_map_ite_and_mul (always : Bool) (weight : ComplexNumber Fraction) (group : List (List Bool)) (holds : List Bool → Bool) (f : List Bool → ComplexNumber Fraction) :
    (group.map fun zigzag => if always && holds zigzag then weight * f zigzag else 0).sum = if always then weight * (group.map fun zigzag => if holds zigzag then f zigzag else 0).sum else 0 := by
  cases always
  · show (group.map fun _ => (0 : ComplexNumber Fraction)).sum = 0
    induction group with
    | nil => rfl
    | cons _ rest known => rw [List.map_cons, List.sum_cons, known]; constructive_ring
  · show (group.map fun zigzag => if holds zigzag then weight * f zigzag else 0).sum = weight * _
    induction group with
    | nil => show (0 : ComplexNumber Fraction) = weight * 0; constructive_ring
    | cons one rest known =>
      rw [List.map_cons, List.sum_cons, known, List.map_cons, List.sum_cons]
      cases holds one
      · show 0 + _ = weight * (0 + _); constructive_ring
      · show weight * f one + _ = weight * (f one + _); constructive_ring

/-- **The crowd near at every stop is the sum over the zigzags that were.** Plain words: list every zigzag of so many steps, take the arrow that each brings to a place, and add up those of the zigzags that were near the straight path at every stop. That is the crowd `nearAtStops`. With no stops it is the whole crowd. -/
theorem crowd_near_at_every_stop_is_sum_of_zigzags_near_at_every_stop (stay turn : ComplexNumber Fraction) (stop : Nat → Bool) (middle near : Fraction) (start : Crowd) : ∀ (steps : Nat) (going : Bool) (place : Nat),
    nearAtStops stay turn stop middle near start steps going place = ((stepsWithOrWithoutTurn steps).map fun earlier => if isNearAtStops stop middle near going earlier place then broughtBy stay turn start going earlier place else 0).sum
  | 0, going, place => by show start going place = start going place + 0; constructive_ring
  | steps + 1, going, place => by
    have known := crowd_near_at_every_stop_is_sum_of_zigzags_near_at_every_stop stay turn stop middle near start steps
    have kept : nearAtStops stay turn stop middle near start (steps + 1) going place = if (!stop (steps + 1) || decide (IsNear middle near (steps + 1) place)) then oneStepOn stay turn (nearAtStops stay turn stop middle near start steps) going place else 0 := by
      show (if stop (steps + 1) then _ else _ : Crowd) going place = _
      by_cases stops : stop (steps + 1) = true
      · rw [ite_eq_left stops, stops]
        show (if IsNear middle near (steps + 1) place then _ else _) = if (decide _) = true then _ else _
        by_cases is_near : IsNear middle near (steps + 1) place
        · rw [ite_eq_left is_near, ite_eq_left (decide_eq_true is_near)]
        · rw [ite_eq_right is_near, ite_eq_right fun yes => is_near (of_decide_eq_true yes)]
      · rw [ite_eq_right stops, (Bool.not_eq_true _).mp stops]; rfl
    rw [kept]
    show _ = ((((stepsWithOrWithoutTurn steps).map (true :: ·)) ++ (stepsWithOrWithoutTurn steps).map (false :: ·)).map _).sum
    rw [List.map_append, sum_append, List.map_map, List.map_map]
    generalize always_is : (!stop (steps + 1) || decide (IsNear middle near (steps + 1) place)) = always
    have part (before : Bool) (weight : ComplexNumber Fraction) (there : Nat) (goes_there : (if going then place - 1 else place) = there) (brings : ∀ earlier, broughtBy stay turn start going (before :: earlier) place = weight * broughtBy stay turn start before earlier there) :
        ((stepsWithOrWithoutTurn steps).map ((fun earlier => if isNearAtStops stop middle near going earlier place then broughtBy stay turn start going earlier place else 0) ∘ (before :: ·))).sum = if always then weight * nearAtStops stay turn stop middle near start steps before there else 0 := by
      rw [known, ← sum_map_ite_and_mul]
      refine congrArg List.sum (List.map_congr_left fun earlier here => ?_)
      show (if (!stop (earlier.length + 1) || decide (IsNear middle near (earlier.length + 1) place)) && isNearAtStops stop middle near before earlier (if going then place - 1 else place) then _ else _) = _
      rw [length_of_mem_stepsWithOrWithoutTurn here, always_is, goes_there, brings]
    cases going
    · rw [part true turn place rfl fun _ => rfl, part false stay place rfl fun _ => rfl]
      cases always
      · show (0 : ComplexNumber Fraction) = 0 + 0; constructive_ring
      · show stay * _ + turn * _ = turn * _ + stay * _; constructive_ring
    · cases place with
      | zero =>
        rw [part true 0 0 rfl fun _ => by show (0 : ComplexNumber Fraction) = 0 * _; constructive_ring, part false 0 0 rfl fun _ => by show (0 : ComplexNumber Fraction) = 0 * _; constructive_ring]
        cases always
        · show (0 : ComplexNumber Fraction) = 0 + 0; constructive_ring
        · show (0 : ComplexNumber Fraction) = 0 * _ + 0 * _; constructive_ring
      | succ place =>
        rw [part true stay place rfl fun _ => rfl, part false turn place rfl fun _ => rfl]
        cases always
        · show (0 : ComplexNumber Fraction) = 0 + 0; constructive_ring
        · rfl

/-! ## Near at the stops, near all along -/

theorem placeAt_length : ∀ (now : Bool) (earlier : List Bool) (place : Nat), placeAt now earlier place earlier.length = place
  | _, [], _ => rfl
  | _, _ :: _, _ => ite_eq_left rfl

/-- From one time to the next a zigzag's place stays or goes up by one. That is the speed of light, on these tiles. -/
theorem placeAt_succ : ∀ (now : Bool) (earlier : List Bool) (place : Nat) {time : Nat}, time < earlier.length → placeAt now earlier place (time + 1) = placeAt now earlier place time ∨ placeAt now earlier place (time + 1) = placeAt now earlier place time + 1
  | _, [], _, _, sooner => absurd sooner (Nat.not_lt_zero _)
  | now, before :: earlier, place, time, sooner => by
    have not_yet : time ≠ (before :: earlier).length := Nat.ne_of_lt sooner
    have then_there : placeAt now (before :: earlier) place time = placeAt before earlier (if now then place - 1 else place) time := ite_eq_right not_yet
    rw [then_there]
    by_cases last : time + 1 = (before :: earlier).length
    · rw [show placeAt now (before :: earlier) place (time + 1) = place from ite_eq_left last, show time = earlier.length from Nat.succ.inj last, placeAt_length]
      cases now
      · exact .inl rfl
      · cases place with
        | zero => exact .inl rfl
        | succ place => exact .inr rfl
    · rw [show placeAt now (before :: earlier) place (time + 1) = placeAt before earlier (if now then place - 1 else place) (time + 1) from ite_eq_right last]
      exact placeAt_succ before earlier _ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ sooner) fun same => last (congrArg (· + 1) same))

/-- What a kept zigzag was at each stop: near. -/
theorem isNear_of_isNearAtStops {stop : Nat → Bool} {middle near : Fraction} : ∀ {now : Bool} {earlier : List Bool} {place : Nat}, isNearAtStops stop middle near now earlier place = true → ∀ {time : Nat}, 0 < time → time ≤ earlier.length → stop time = true → IsNear middle near time (placeAt now earlier place time)
  | _, [], _, _, _, later, within, _ => absurd (Nat.lt_of_lt_of_le later within) (Nat.lt_irrefl _)
  | now, before :: earlier, place, near_at_stops, time, later, within, stops => by
    have both := Bool.and_eq_true_iff.1 near_at_stops
    by_cases last : time = (before :: earlier).length
    · rw [show placeAt now (before :: earlier) place time = place from ite_eq_left last]
      have here := both.1; rw [← last, stops] at here
      exact of_decide_eq_true here
    · rw [show placeAt now (before :: earlier) place time = placeAt before earlier (if now then place - 1 else place) time from ite_eq_right last]
      exact isNear_of_isNearAtStops both.2 later (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne within last)) stops

/-- **No zigzag strays faster than light.** Plain words: in so many steps a zigzag goes no further astray, and comes no nearer, than by one for each step. -/
theorem astray_changes_by_at_most_one_each_step (middle : Fraction) (now : Bool) (earlier : List Bool) (place time : Nat) : ∀ more : Nat, time + more ≤ earlier.length →
    astray middle (time + more) (placeAt now earlier place (time + more)) - more ≤ astray middle time (placeAt now earlier place time) ∧ astray middle time (placeAt now earlier place time) ≤ astray middle (time + more) (placeAt now earlier place (time + more)) + more
  | 0, _ => by rw [Lean.Grind.Semiring.natCast_zero, Nat.add_zero]; exact ⟨by constructive_linarith, by constructive_linarith⟩
  | more + 1, within => by
    have known := astray_changes_by_at_most_one_each_step middle now earlier place time more (Nat.le_of_succ_le within)
    have count (n : Nat) : ((n + 1 : Nat) : Fraction) = n + 1 := Lean.Grind.Semiring.natCast_succ n
    rw [show time + (more + 1) = time + more + 1 from rfl, count more]
    unfold astray at known ⊢
    rw [count (time + more)]
    rcases placeAt_succ now earlier place (time := time + more) within with same | up
    · rw [same]; exact ⟨by constructive_linarith, by constructive_linarith⟩
    · rw [up, count]; exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- **Near at the stops, near all along.** Plain words: if a zigzag was near at every stop, and there is a stop within so many steps after each time, then it was at every time no further astray than `near` and that many more. Light speed leaves it no time to go further. -/
theorem isNear_all_along {stop : Nat → Bool} {middle near : Fraction} {now : Bool} {earlier : List Bool} {place : Nat} (near_at_stops : isNearAtStops stop middle near now earlier place = true) {apart : Nat}
    (stop_within : ∀ time, 0 < time → time ≤ earlier.length → ∃ more, more ≤ apart ∧ time + more ≤ earlier.length ∧ stop (time + more) = true) {time : Nat} (later : 0 < time) (within : time ≤ earlier.length) :
    IsNear middle (near + apart) time (placeAt now earlier place time) := by
  obtain ⟨more, soon, inside, stops⟩ := stop_within time later within
  have there := isNear_of_isNearAtStops near_at_stops (Nat.lt_of_lt_of_le later (Nat.le_add_right _ _)) inside stops
  have between := astray_changes_by_at_most_one_each_step middle now earlier place time more inside
  have few : (more : Fraction) ≤ apart := OrderedFieldFacts.natCast_le_natCast_of_le soon
  have low := there.1; have high := there.2
  exact ⟨by constructive_linarith, by constructive_linarith⟩

/-! ## What straying costs in ticks, for both sides -/

/-- **Four times the two light readings are the square of the steps, less the square of how far astray.** Plain words: a place is reached with so many steps to the right and so many to the left. Four times the one times the other is the square of all the steps, less the square of the steps by which it is astray. *Shape:* a rectangle and a square with the same way round. The rectangle is smaller by the square of what it is out of square. *Known:* Euclid II.5. -/
theorem four_light_readings_are_square_of_steps_less_square_of_astray (middle : Fraction) (steps place : Nat) : 4 * ((place - middle) * (steps - (place - middle))) = (steps : Fraction) * steps - astray middle steps place * astray middle steps place := by
  unfold astray; constructive_ring

/-- **Going astray costs a clock its square.** For relativity. Plain words: take the places that are reached in as many steps of light. A clock goes straight from the start to one of them. Twice what it shows, squared, is the square of the steps less the square of how far astray, in its own ticks. So the clock that isn't astray shows the most, and one a little astray falls short by very little. It holds when the clock shows a whole number of ticks on the way, for every clock that looks the same to all observers and adds at rest, and for an observer moving at any speed, who sees the steps to the right and to the left stretched by `r` and one over `r`.

*Shape:* the rectangle of the two light readings, whose way round is fixed. It is largest when it is a square. -/
theorem clock_astray_shows_less_by_square {mark : V → Fraction} {q speed r middle : Fraction} (light : q * (speed * speed) = 1) (same : SameForEveryObserver q speed mark) (adds : AddsAtRest (· + ·) 0 mark)
    {step : V} {ticks steps place : Nat} (whole : WholeTicks speed step ticks) (to_right : plus speed step = r * (place - middle)) (to_left : r * minus speed step = steps - (place - middle)) :
    4 * (mark step * mark step) + astray middle steps place * astray middle steps place * (mark tick * mark tick) = (steps : Fraction) * steps * (mark tick * mark tick) := by
  have shown : mark step = ticks * mark tick := by
    rw [straight_run_carries_one_equal_mark_for_each_tick light same adds whole, marksInARow_add_eq_mul]
  have square : (ticks : Fraction) * ticks = (place - middle) * (steps - (place - middle)) := by rw [← whole.2.2, to_right, ← to_left]; constructive_ring
  have rectangle := four_light_readings_are_square_of_steps_less_square_of_astray middle steps place
  rw [← square] at rectangle
  rw [shown]
  calc _ = 4 * ((ticks : Fraction) * ticks) * (mark tick * mark tick) + astray middle steps place * astray middle steps place * (mark tick * mark tick) := by constructive_ring
    _ = _ := by rw [rectangle]; constructive_ring

/-- **The zigzags near the straight path decide the total.** For quantum theory. Plain words: a crowd of arrows starts smooth and near the middle, and goes on in every zigzag there is, each step going on or turning, which adds the arrows of all of them. Look at some stops on the way. Keep the zigzags that are near the straight path at each stop.

1. The kept ones are near all along, since light speed gives them no time to stray between stops. So at each time they are where a clock from the middle would show nearly the most.
2. All the others together come to at most the number of stops times how far astray the crowd can get, over how far is near.

It is one argument for any number of steps, any weight of a turn, and any stops. *Known:* a broad wave packet follows the classical path. -/
theorem zigzags_near_the_straight_path_decide_the_total {c s : Fraction} (stay_nonneg : 0 ≤ c) (turn_nonneg : 0 ≤ s) (weights : c * c + s * s = 1) {whole : Fraction} (whole_nonneg : 0 ≤ whole) {far : Nat} {start : Crowd} {middle spread uneven near : Fraction} (near_nonneg : 0 ≤ near)
    (itself : CrowdAtMost whole far start 1) (starts_near : CrowdAtMost whole far (weighedAstray middle 0 start) spread) (starts_smooth : CrowdAtMost whole far (unevenness start) uneven) {stop : Nat → Bool} {steps apart : Nat}
    (stop_within : ∀ time, 0 < time → time ≤ steps → ∃ more, more ≤ apart ∧ time + more ≤ steps ∧ stop (time + more) = true) :
    (∀ (now : Bool) (earlier : List Bool) (place : Nat), earlier.length = steps → isNearAtStops stop middle near now earlier place = true → ∀ time, 0 < time → time ≤ steps →
      (time : Fraction) * time - (near + apart) * (near + apart) ≤ 4 * ((placeAt now earlier place time - middle) * (time - (placeAt now earlier place time - middle)))) ∧
    CrowdAtMost whole far (fun going place => ⟨2 * s * near, 0⟩ * (after (stayOf c) (turnOf s) start steps going place - ((stepsWithOrWithoutTurn steps).map fun earlier => if isNearAtStops stop middle near going earlier place then broughtBy (stayOf c) (turnOf s) start going earlier place else 0).sum)) (stopsUpTo stop steps * (2 * s * spread + 2 + steps * (c * uneven))) := by
  refine ⟨fun now earlier place long near_at_stops time later within => ?_, ?_⟩
  · subst long
    have there := isNear_all_along near_at_stops stop_within later within
    rw [four_light_readings_are_square_of_steps_less_square_of_astray]
    have low := there.1; have high := there.2
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.sub_nonneg_of_le low) (OrderedFieldFacts.sub_nonneg_of_le high)
    constructive_linarith
  · have rest := rest_at_most_stops_times_share_astray stay_nonneg turn_nonneg weights whole_nonneg near_nonneg itself starts_near starts_smooth stop steps (Nat.le_refl _)
    refine rest.of_squareAt_le fun place => OrderedFieldFacts.le_of_eq (congrArg (fun crowd => squareAt crowd place) (funext fun going => funext fun place => ?_))
    rw [crowd_near_at_every_stop_is_sum_of_zigzags_near_at_every_stop]

/-! ## A start that is smooth, and how small the rest gets -/

/-- A hill: it rises from nought, is highest at `half`, and is nought again at twice `half`. -/
def hill (half place : Nat) : Fraction := if place ≤ 2 * half then place * (2 * half - place) else 0

/-- **A smooth start**: a crowd as high as the hill at each place, with one arrow for what goes to the right and one for what goes to the left. -/
def smoothStart (half : Nat) (to_right to_left : ComplexNumber Fraction) : Crowd := fun going place => ⟨hill half place, 0⟩ * if going then to_right else to_left

theorem squareAt_smoothStart (half : Nat) (to_right to_left : ComplexNumber Fraction) (place : Nat) : squareAt (smoothStart half to_right to_left) place = hill half place * hill half place * (ComplexNumber.squaredNorm to_right + ComplexNumber.squaredNorm to_left) := by
  refine (squareAt_mul ⟨hill half place, 0⟩ (fun going _ => if going then to_right else to_left) place).trans ?_
  show (_ * _ + 0 * 0) * (ComplexNumber.squaredNorm to_right + ComplexNumber.squaredNorm to_left) = _; constructive_ring

/-- The hill's own square, added up. -/
theorem sum_of_squares_of_hill (across : Fraction) : ∀ places : Nat, 30 * rsum (fun place => ((place : Fraction) * (across - place)) * (place * (across - place))) places = 5 * (across * across) * (((places : Fraction) - 1) * places * (2 * places - 1)) - 15 * across * ((((places : Fraction) - 1) * places) * ((places - 1) * places)) + ((places : Fraction) - 1) * places * (2 * places - 1) * (3 * (places * places) - 3 * places - 1)
  | 0 => by rw [Lean.Grind.Semiring.natCast_zero]; show 30 * (0 : Fraction) = _; constructive_ring
  | places + 1 => by
    show 30 * (rsum _ places + _) = _
    rw [Lean.Grind.Semiring.left_distrib, sum_of_squares_of_hill across places, Lean.Grind.Semiring.natCast_succ]; dsimp only; constructive_ring

/-- The squares of the hill's rises, added up. -/
theorem sum_of_squares_of_rises (across : Fraction) : ∀ places : Nat, 3 * rsum (fun place => (across - 1 - 2 * (place : Fraction)) * (across - 1 - 2 * place)) places = 3 * places * ((across - 1) * (across - 1)) - 6 * (across - 1) * (places * (places - 1)) + 2 * (places * (places - 1) * (2 * places - 1))
  | 0 => by rw [Lean.Grind.Semiring.natCast_zero]; show 3 * (0 : Fraction) = _; constructive_ring
  | places + 1 => by
    show 3 * (rsum _ places + _) = _
    rw [Lean.Grind.Semiring.left_distrib, sum_of_squares_of_rises across places, Lean.Grind.Semiring.natCast_succ]; dsimp only; constructive_ring

/-- The square of a smooth start, by its hill. -/
theorem squareUpTo_smoothStart (half more : Nat) (to_right to_left : ComplexNumber Fraction) : squareUpTo (2 * half + 1 + more) (smoothStart half to_right to_left) = rsum (fun place => ((place : Fraction) * (((2 * half : Nat) : Fraction) - place)) * (place * (((2 * half : Nat) : Fraction) - place))) (2 * half + 1) * (ComplexNumber.squaredNorm to_right + ComplexNumber.squaredNorm to_left) := by
  have double : ((2 * half : Nat) : Fraction) = 2 * half := OrderedFieldFacts.natCast_mul 2 half
  unfold squareUpTo
  rw [rsum_stable _ (2 * half + 1) (fun place past => ?_) _ (Nat.le_add_right _ _), ← rsum_mul_right]
  · refine rsum_congr _ fun place below => ?_
    rw [squareAt_smoothStart, double]; unfold hill; rw [ite_eq_left (Nat.le_of_lt_succ below)]
  · rw [squareAt_smoothStart]; unfold hill; rw [ite_eq_right (Nat.not_le_of_lt past)]; constructive_ring

/-- **A smooth start is near the middle.** No place of it is further astray than twice its half. -/
theorem crowdAtMost_weighedAstray_smoothStart (half far : Nat) (to_right to_left : ComplexNumber Fraction) : CrowdAtMost (squareUpTo far (smoothStart half to_right to_left)) far (weighedAstray half 0 (smoothStart half to_right to_left)) (2 * half) := by
  have half_nonneg : (0 : Fraction) ≤ half := OrderedFieldFacts.natCast_nonneg
  refine ⟨by constructive_linarith, ?_⟩
  unfold squareUpTo; rw [← rsum_mul]
  refine rsum_le _ _ _ fun place _ => ?_
  have weighed : squareAt (weighedAstray half 0 (smoothStart half to_right to_left)) place = astray half 0 place * astray half 0 place * squareAt (smoothStart half to_right to_left) place := by
    refine (squareAt_mul ⟨astray half 0 place, 0⟩ (fun going _ => smoothStart half to_right to_left going place) place).trans ?_
    show (_ * _ + 0 * 0) * squareAt (smoothStart half to_right to_left) place = _; constructive_ring
  rw [weighed]
  by_cases on : place ≤ 2 * half
  · refine OrderedFieldFacts.mul_le_mul_of_nonneg_right ?_ (squareAt_nonneg _ _)
    have low : (0 : Fraction) ≤ place := OrderedFieldFacts.natCast_nonneg
    have high : (place : Fraction) ≤ 2 * half := by rw [← show ((2 * half : Nat) : Fraction) = 2 * half from OrderedFieldFacts.natCast_mul 2 half]; exact OrderedFieldFacts.natCast_le_natCast_of_le on
    have := OrderedFieldFacts.mul_nonneg low (OrderedFieldFacts.sub_nonneg_of_le high)
    unfold astray; rw [Lean.Grind.Semiring.natCast_zero]; constructive_linarith
  · rw [squareAt_smoothStart]; unfold hill; rw [ite_eq_right on]
    exact OrderedFieldFacts.le_of_eq (by constructive_ring)

/-- **A wide start is smooth.** From one place to the next it changes by at most two parts in its half. -/
theorem crowdAtMost_unevenness_smoothStart {half : Nat} (positive_half : 0 < half) (more : Nat) (to_right to_left : ComplexNumber Fraction) :
    CrowdAtMost (squareUpTo (2 * half + 1 + more) (smoothStart half to_right to_left)) (2 * half + 1 + more) (unevenness (smoothStart half to_right to_left)) (2 * (half : Fraction)⁻¹) := by
  have half_pos : (0 : Fraction) < half := OrderedFieldFacts.natCast_pos.2 positive_half
  have double : ((2 * half : Nat) : Fraction) = 2 * half := OrderedFieldFacts.natCast_mul 2 half
  have inverse := OrderedFieldFacts.inv_pos_of_pos half_pos
  refine ⟨by constructive_linarith, ?_⟩
  let size := ComplexNumber.squaredNorm to_right + ComplexNumber.squaredNorm to_left
  have size_nonneg : 0 ≤ size := OrderedFieldFacts.add_nonneg (TimePathsFollowClocks.squaredNorm_nonneg _) (TimePathsFollowClocks.squaredNorm_nonneg _)
  have rise (place : Nat) : squareAt (unevenness (smoothStart half to_right to_left)) (place + 1) = (hill half (place + 1) - hill half place) * (hill half (place + 1) - hill half place) * size := by
    show squareAt (fun going _ => ⟨hill half (place + 1), 0⟩ * (if going then to_right else to_left) - ⟨hill half place, 0⟩ * if going then to_right else to_left) (place + 1) = _
    rw [show (fun (going : Bool) (_ : Nat) => (⟨hill half (place + 1), 0⟩ : ComplexNumber Fraction) * (if going then to_right else to_left) - ⟨hill half place, 0⟩ * if going then to_right else to_left) = fun going _ => (⟨hill half (place + 1), 0⟩ - ⟨hill half place, 0⟩) * if going then to_right else to_left from funext fun _ => funext fun _ => by constructive_ring]
    refine (squareAt_mul _ (fun going _ => if going then to_right else to_left) _).trans ?_
    show ((_ - _) * (_ - _) + (0 - 0) * (0 - 0)) * (ComplexNumber.squaredNorm to_right + ComplexNumber.squaredNorm to_left) = _ * (ComplexNumber.squaredNorm to_right + ComplexNumber.squaredNorm to_left); constructive_ring
  have rises : squareUpTo (2 * half + 1 + more) (unevenness (smoothStart half to_right to_left)) = rsum (fun place => (((2 * half : Nat) : Fraction) - 1 - 2 * (place : Fraction)) * (((2 * half : Nat) : Fraction) - 1 - 2 * place)) (2 * half) * size := by
    unfold squareUpTo
    rw [rsum_stable _ (2 * half + 1) (fun place past => ?_) _ (Nat.le_add_right _ _), rsum_shift, ← rsum_mul_right]
    · have first : squareAt (unevenness (smoothStart half to_right to_left)) 0 = 0 := by
        have nought (z : ComplexNumber Fraction) : (⟨((0 : Nat) : Fraction) * (2 * half - ((0 : Nat) : Fraction)), 0⟩ : ComplexNumber Fraction) * z - 0 = 0 := by
          rw [Lean.Grind.Semiring.natCast_zero, show (0 : Fraction) * (2 * half - 0) = 0 by constructive_ring]; show (0 : ComplexNumber Fraction) * z - 0 = 0; constructive_ring
        show ComplexNumber.squaredNorm (⟨((0 : Nat) : Fraction) * (2 * half - ((0 : Nat) : Fraction)), 0⟩ * to_right - 0) + ComplexNumber.squaredNorm (⟨((0 : Nat) : Fraction) * (2 * half - ((0 : Nat) : Fraction)), 0⟩ * to_left - 0) = 0
        rw [nought, nought]; show (0 * 0 + 0 * 0) + (0 * 0 + 0 * 0) = (0 : Fraction); constructive_ring
      rw [first, show ∀ x : Fraction, 0 + x = x from fun x => by constructive_ring]
      refine rsum_congr _ fun place below => ?_
      rw [rise, double]; unfold hill
      rw [ite_eq_left (Nat.succ_le_of_lt below), ite_eq_left (Nat.le_of_lt below), Lean.Grind.Semiring.natCast_succ]; constructive_ring
    · cases place with
      | zero => exact absurd past (Nat.not_succ_le_zero _)
      | succ place =>
        have none : hill half place = 0 := by
          unfold hill
          by_cases last : place ≤ 2 * half
          · rw [ite_eq_left last, Nat.le_antisymm last (Nat.le_of_succ_le_succ past), double]; constructive_ring
          · exact ite_eq_right last
        rw [rise, none, show hill half (place + 1) = 0 from ite_eq_right (Nat.not_le_of_lt past)]; constructive_ring
  rw [rises, squareUpTo_smoothStart]
  have low := sum_of_squares_of_rises ((2 * half : Nat) : Fraction) (2 * half)
  have high := sum_of_squares_of_hill ((2 * half : Nat) : Fraction) (2 * half + 1)
  rw [Lean.Grind.Semiring.natCast_succ] at high
  generalize rsum (fun place => (((2 * half : Nat) : Fraction) - 1 - 2 * (place : Fraction)) * (((2 * half : Nat) : Fraction) - 1 - 2 * place)) (2 * half) = small at low ⊢
  generalize rsum (fun place => ((place : Fraction) * (((2 * half : Nat) : Fraction) - place)) * (place * (((2 * half : Nat) : Fraction) - place))) (2 * half + 1) = large at high ⊢
  show small * size ≤ 2 * (half : Fraction)⁻¹ * (2 * (half : Fraction)⁻¹) * (large * size)
  rw [double] at low high
  have unit := OrderedFieldFacts.mul_inv_cancel (half : Fraction) (OrderedFieldFacts.ne_of_gt half_pos)
  have one_le : (1 : Fraction) ≤ half := by have := OrderedFieldFacts.natCast_le_natCast_of_le (α := Fraction) positive_half; rwa [show ((0 + 1 : Nat) : Fraction) = 1 by rw [Lean.Grind.Semiring.natCast_succ, Lean.Grind.Semiring.natCast_zero]; constructive_ring] at this
  generalize (half : Fraction) = h at *
  generalize h⁻¹ = t at *
  have small_enough : h * h * small ≤ 4 * large := by
    have square := Moves.Shortcuts.mul_le_mul' (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) one_le one_le
    have cube := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt half_pos) (show 0 ≤ 4 * (h * h) - 1 by constructive_linarith)
    have more := OrderedFieldFacts.mul_nonneg cube (show 0 ≤ 6 * (h * h) + 4 by constructive_linarith)
    have low_too := congrArg (h * h * ·) low
    constructive_linarith
  have part : small ≤ 2 * t * (2 * t) * large := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left small_enough (OrderedFieldFacts.mul_self_nonneg t)
    have same : t * t * (h * h * small) = small := by
      rw [show t * t * (h * h * small) = (h * t) * (h * t) * small by constructive_ring, unit]; constructive_ring
    rw [same] at this; constructive_linarith
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_right part size_nonneg
  constructive_linarith

/-! ## Stops at even stretches -/

/-- A stop after each stretch of so many steps. -/
def stopEvery (stretch time : Nat) : Bool := time % stretch == 0

theorem stopsUpTo_stopEvery {stretch : Nat} (positive_length : 0 < stretch) (stops : Nat) : stopsUpTo (stopEvery stretch) (stretch * stops) = stops := by
  have within (stops more : Nat) (below : more < stretch) : stopsUpTo (stopEvery stretch) (stretch * stops + more) = stopsUpTo (stopEvery stretch) (stretch * stops) := by
    induction more with
    | zero => rfl
    | succ more before =>
      have no_stop : stopEvery stretch (stretch * stops + more + 1) = false := by
        unfold stopEvery
        rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt below]; rfl
      show stopsUpTo _ (stretch * stops + more) + (if stopEvery stretch (stretch * stops + more + 1) then 1 else 0) = _
      rw [no_stop, before (Nat.lt_of_succ_lt below)]; rfl
  induction stops with
  | zero => rfl
  | succ stops known =>
    obtain ⟨most, rfl⟩ : ∃ most, stretch = most + 1 := ⟨stretch - 1, (Nat.succ_pred_eq_of_pos positive_length).symm⟩
    have a_stop : stopEvery (most + 1) ((most + 1) * (stops + 1)) = true := by unfold stopEvery; rw [Nat.mul_mod_right]; rfl
    show stopsUpTo _ ((most + 1) * stops + most) + (if stopEvery (most + 1) ((most + 1) * (stops + 1)) then 1 else 0) = _
    rw [a_stop, within stops most (Nat.lt_succ_self _), known]; rfl

theorem exists_stopEvery_add_eq_true {stretch : Nat} (positive_length : 0 < stretch) {stops time : Nat} (within : time ≤ stretch * stops) : ∃ more, more ≤ stretch ∧ time + more ≤ stretch * stops ∧ stopEvery stretch (time + more) = true := by
  have parts := Nat.div_add_mod time stretch
  have part := Nat.mod_lt time positive_length
  by_cases now : time % stretch = 0
  · exact ⟨0, Nat.zero_le _, within, by unfold stopEvery; rw [Nat.add_zero, now]; rfl⟩
  · have fewer : time / stretch < stops := Nat.lt_of_not_le fun no_fewer => now (by have := Nat.mul_le_mul_left stretch no_fewer; constructive_linarith_cases)
    have next : time + (stretch - time % stretch) = stretch * (time / stretch + 1) := by rw [Nat.mul_succ]; constructive_linarith_cases
    exact ⟨stretch - time % stretch, Nat.sub_le _ _, by rw [next]; exact Nat.mul_le_mul_left _ fewer, by unfold stopEvery; rw [next, Nat.mul_mod_right]; rfl⟩

/-- **The rest gets as small as you like.** For quantum theory. Plain words: start smooth, over twice `half` places, with any arrows for the two ways of going. Go on for `half` times `half` steps, in so many equal stretches. Keep the zigzags that are within one stretch of the straight path at the end of each stretch. The others together, however many they are, come to at most four times the square of the number of stretches, over `half` and the weight of a turn, as a share of the whole's length. That is for any weight of a turn but nought: with no turns everything leaves at light speed, and the statement says nothing. `more` is how far the places added up reach past the start; from `half` times `half` on, they hold the whole crowd (`squareUpTo_after`).

So make the start wider and wait longer. Then the zigzags within any small share of the way decide the total as nearly as you like: big things go straight. A heavier turn helps too. -/
theorem strays_add_up_to_little {c s : Fraction} (stay_nonneg : 0 ≤ c) (turn_nonneg : 0 ≤ s) (weights : c * c + s * s = 1) {half stretch stops : Nat} (positive_half : 0 < half) (stops_share_the_steps : stretch * stops = half * half) (more : Nat) (to_right to_left : ComplexNumber Fraction) :
    CrowdAtMost (squareUpTo (2 * half + 1 + more) (smoothStart half to_right to_left)) (2 * half + 1 + more) (fun going place => ⟨s * half, 0⟩ * (after (stayOf c) (turnOf s) (smoothStart half to_right to_left) (half * half) going place -
      ((stepsWithOrWithoutTurn (half * half)).map fun earlier => if isNearAtStops (stopEvery stretch) half stretch going earlier place then broughtBy (stayOf c) (turnOf s) (smoothStart half to_right to_left) going earlier place else 0).sum)) (4 * (stops * stops)) := by
  have both_some : 0 < stretch * stops := by rw [stops_share_the_steps]; exact Nat.mul_pos positive_half positive_half
  have stretch_some : 0 < stretch := Nat.pos_of_mul_pos_right both_some
  have half_pos : (0 : Fraction) < half := OrderedFieldFacts.natCast_pos.2 positive_half
  have stretch_pos : (0 : Fraction) < stretch := OrderedFieldFacts.natCast_pos.2 stretch_some
  have stops_pos : (0 : Fraction) < stops := OrderedFieldFacts.natCast_pos.2 (Nat.pos_of_mul_pos_left both_some)
  have steps_too : (stretch : Fraction) * stops = half * half := by rw [← OrderedFieldFacts.natCast_mul, stops_share_the_steps, OrderedFieldFacts.natCast_mul]
  have whole_nonneg := squareUpTo_nonneg (2 * half + 1 + more) (smoothStart half to_right to_left)
  have itself : CrowdAtMost (squareUpTo (2 * half + 1 + more) (smoothStart half to_right to_left)) (2 * half + 1 + more) (smoothStart half to_right to_left) 1 := ⟨OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one, OrderedFieldFacts.le_of_eq (by constructive_ring)⟩
  have rest := (zigzags_near_the_straight_path_decide_the_total stay_nonneg turn_nonneg weights whole_nonneg (OrderedFieldFacts.le_of_lt stretch_pos) itself (crowdAtMost_weighedAstray_smoothStart half _ to_right to_left) (crowdAtMost_unevenness_smoothStart positive_half more to_right to_left)
    (stop := stopEvery stretch) (steps := half * half) (apart := stretch) fun time _ within => by rw [← stops_share_the_steps] at within ⊢; exact exists_stopEvery_add_eq_true stretch_some within).2
  have double_inv := OrderedFieldFacts.inv_pos_of_pos (show (0 : Fraction) < 2 * half by constructive_linarith)
  have unit := OrderedFieldFacts.mul_inv_cancel (2 * (half : Fraction)) (OrderedFieldFacts.ne_of_gt (by constructive_linarith))
  have unit_too := OrderedFieldFacts.mul_inv_cancel (half : Fraction) (OrderedFieldFacts.ne_of_gt half_pos)
  have share := rest.scale (size := stops * (2 * (half : Fraction))⁻¹) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt stops_pos) (OrderedFieldFacts.le_of_lt double_inv))
  have at_most_one {x y : Fraction} (x_nonneg : 0 ≤ x) (one : x * x + y * y = 1) : x ≤ 1 := Moves.Roots.le_of_sq_le (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (by have := OrderedFieldFacts.mul_self_nonneg y; constructive_linarith)
  have stay_small := at_most_one stay_nonneg weights
  have turn_small := at_most_one turn_nonneg (show s * s + c * c = 1 by constructive_linarith)
  have one_le : (1 : Fraction) ≤ half := by have := OrderedFieldFacts.natCast_le_natCast_of_le (α := Fraction) positive_half; rwa [show ((0 + 1 : Nat) : Fraction) = 1 by rw [Lean.Grind.Semiring.natCast_succ, Lean.Grind.Semiring.natCast_zero]; constructive_ring] at this
  have count : stopsUpTo (stopEvery stretch) (half * half) = stops := by rw [← stops_share_the_steps]; exact stopsUpTo_stopEvery stretch_some stops
  rw [count, OrderedFieldFacts.natCast_mul] at share
  generalize (half : Fraction)⁻¹ = t at unit_too share
  generalize (2 * (half : Fraction))⁻¹ = u at unit share double_inv
  refine CrowdAtMost.mono whole_nonneg (times := stops * u * (stops * (2 * s * (2 * half) + 2 + half * half * (c * (2 * t))))) ?_ ?_
  · refine share.of_squareAt_le fun place => OrderedFieldFacts.le_of_eq (congrArg (fun crowd => squareAt crowd place) (funext fun going => funext fun place => ?_))
    have size : s * half = stops * u * (2 * s * stretch) := by
      calc s * half = s * half * (2 * half * u) := by rw [unit]; constructive_ring
        _ = s * 2 * u * (half * half) := by constructive_ring
        _ = _ := by rw [← steps_too]; constructive_ring
    rw [size, show (⟨stops * u * (2 * s * stretch), 0⟩ : ComplexNumber Fraction) = ⟨stops * u, 0⟩ * ⟨2 * s * stretch, 0⟩ from ComplexNumber.ext (by show stops * u * (2 * s * stretch) = stops * u * (2 * s * stretch) - 0 * 0; constructive_ring) (by show (0 : Fraction) = stops * u * 0 + 0 * (2 * s * stretch); constructive_ring)]
    constructive_ring
  · have same : (stops : Fraction) * u * (stops * (2 * s * (2 * half) + 2 + half * half * (c * (2 * t)))) = stops * stops * (2 * s * (2 * half * u) + 2 * u + c * (half * t) * (2 * half * u)) := by constructive_ring
    rw [same, unit, unit_too]
    have half_u : 2 * u ≤ 1 := by
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_right one_le (OrderedFieldFacts.le_of_lt double_inv)
      constructive_linarith
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 2 * s * 1 + 2 * u + c * 1 * 1 ≤ 4 by constructive_linarith) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt stops_pos) (OrderedFieldFacts.le_of_lt stops_pos))
    constructive_linarith

/-- **The whole is kept.** While there is room, the crowd's square stays what it was at the start, so the rest is a share of something that can't vanish. -/
theorem squareUpTo_after {c s : Fraction} (weights : c * c + s * s = 1) {start : Crowd} {width : Nat} (empty : ∀ going place, width ≤ place → start going place = 0) {far : Nat} : ∀ steps, width + steps ≤ far →
    squareUpTo far (after (stayOf c) (turnOf s) start steps) = squareUpTo far start := by
  have empty_after (steps : Nat) : ∀ going place, width + steps ≤ place → after (stayOf c) (turnOf s) start steps going place = 0 := by
    induction steps with
    | zero => exact empty
    | succ steps known =>
      intro going place past
      have nought (z w : ComplexNumber Fraction) (none : z = 0) (none' : w = 0) : stayOf c * z + turnOf s * w = 0 := by rw [none, none']; constructive_ring
      cases place with
      | zero => exact absurd past (Nat.not_succ_le_zero _)
      | succ place => cases going
                      · exact nought _ _ (known _ _ (Nat.le_of_succ_le past)) (known _ _ (Nat.le_of_succ_le past))
                      · exact nought _ _ (known _ _ (Nat.le_of_succ_le_succ past)) (known _ _ (Nat.le_of_succ_le_succ past))
  intro steps
  induction steps with
  | zero => exact fun _ => rfl
  | succ steps known =>
    intro within
    cases far with
    | zero => rfl
    | succ far => exact (squareUpTo_oneStepOn weights fun going => empty_after steps going far (Nat.le_of_succ_le_succ within)).trans (known (Nat.le_of_succ_le within))

end NearZigzagsDecide
