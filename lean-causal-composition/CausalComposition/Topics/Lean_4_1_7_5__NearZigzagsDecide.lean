import CausalComposition.Topics.Lean_4_1_7_4__TurnsMakeTheTick

namespace NearZigzagsDecide

open NumberJobs SpeedRuler CausalOrder Moves CircleOp TicksAlongAPath TurnsMakeTheTick CircleOp.EFromOp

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

/-- Times a number that isn't below nought. -/
theorem CrowdAtMost.scale {whole : Fraction} {far : Nat} {crowd : Crowd} {times size : Fraction} (size_nonneg : 0 ≤ size) (short : CrowdAtMost whole far crowd times) : CrowdAtMost whole far (fun going place => ⟨size, 0⟩ * crowd going place) (size * times) := by
  refine ⟨OrderedFieldFacts.mul_nonneg size_nonneg short.1, ?_⟩
  have scaled : squareUpTo far (fun going place => ⟨size, 0⟩ * crowd going place) = size * size * squareUpTo far crowd := by
    unfold squareUpTo; rw [← rsum_mul]; refine rsum_congr _ fun place _ => ?_
    unfold squareAt; rw [ComplexNumber.squaredNorm_mul, ComplexNumber.squaredNorm_mul]
    show (size * size + 0 * 0) * _ + (size * size + 0 * 0) * _ = _; constructive_ring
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

/-- **A step moves a crowd astray only by how uneven it is.** Plain words: with the shaking taken out, a step changes how far astray the crowd is by nothing but its unevenness, times the weight of going on. An even crowd stays where it is. -/
theorem steadyAstray_oneStepOn (c s middle : Fraction) (steps : Nat) (crowd : Crowd) :
    steadyAstray c s middle (steps + 1) (oneStepOn (stayOf c) (turnOf s) crowd) = fun going place => oneStepOn (stayOf c) (turnOf s) (steadyAstray c s middle steps crowd) going place + ⟨0, c⟩ * turnedOrNot (stayOf c) (turnOf s) (unevenness crowd) (!going) place := by
  have count (place : Nat) : ((place + 1 : Nat) : Fraction) = place + 1 := Lean.Grind.Semiring.natCast_succ place
  funext going place
  cases going
  · cases place with
    | zero =>
      show ⟨2 * s, 0⟩ * (⟨2 * (((0 : Nat) : Fraction) - middle) - ((steps + 1 : Nat) : Fraction), 0⟩ * (stayOf c * crowd false 0 + turnOf s * crowd true 0)) + (⟨s, 0⟩ * (stayOf c * crowd false 0 + turnOf s * crowd true 0) + ⟨0, -c⟩ * 0) = (stayOf c * (⟨2 * s, 0⟩ * (⟨2 * (((0 : Nat) : Fraction) - middle) - steps, 0⟩ * crowd false 0) + (⟨s, 0⟩ * crowd false 0 + ⟨0, -c⟩ * crowd true 0)) + turnOf s * (⟨2 * s, 0⟩ * (⟨2 * (((0 : Nat) : Fraction) - middle) - steps, 0⟩ * crowd true 0) + (⟨-s, 0⟩ * crowd true 0 + ⟨0, c⟩ * crowd false 0))) + ⟨0, c⟩ * (stayOf c * (crowd true 0 - 0) + turnOf s * (crowd false 0 - 0))
      rw [count]
      generalize crowd true 0 = z; generalize crowd false 0 = w; generalize ((0 : Nat) : Fraction) = p; generalize (steps : Fraction) = n
      sorry
    | succ place => sorry
  · sorry

end NearZigzagsDecide
