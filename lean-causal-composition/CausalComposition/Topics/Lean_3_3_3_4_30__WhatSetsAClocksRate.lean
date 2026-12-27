/-
  3.3.3.4.30 What sets how fast a clock turns?
  ============================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_30__what-sets-a-clocks-rate/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Two cells hold a hand each, and a step writes a cell's next hand as so much of its own and so much of the other's (`exchange`). What stands in a cell is its hand's square.

  1. `nothing_moves_between_equal_hands_if_and_only_if_weights_at_right_angles`: with equal hands nothing moves, whatever the hands, exactly when the weight of the other cell stands at a right angle to the cell's own weight.
  2. `amount_moved_equal_sine_and_spread_when_weights_at_right_angles`: then what a cell gains is a strength times the sideways part of the other hand, and a share of the difference in what stands there. `total_amount_moved_equal_sine_and_spread_when_weights_at_right_angles` says it for a cell whose hand is written on any finite number of pages, as for one path among many.
  3. `turn_by_own_square_is_one_turn_for_all_when_order_hidden`: a step that turns a hand by an amount worked out from the hand's own square, and hides its order from a far step that adds and subtracts pages, turns all hands alike.
  4. `turn_by_count_hides_order`: a step that turns each page by an amount worked out from the count written on it hides its order.
  5. `clock_goes_on_by_one_turn_for_each_time_path_in_cell`: if each two paths in a cell add one fixed turn at each tick and nothing moves, the gap from a page with n paths there to a page with one more goes on by n turns a tick.

  The count, and the turn for each two paths, are put in by hand.
-/
import CausalComposition.Topics.Lean_3_3_3_4_28__SineFromWholeSteps

namespace WhatSetsAClocksRate

open CircleOp
open SinePullOnArrows (gap)
open FarStepAndRest HiddenOrderForcesAdding AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts WhyOnlyTheRecord TheTickMixesArrows HandsOnALine TotalOfClocks HeldLength SineFromWholeSteps

variable {R : Type} [Lean.Grind.CommRing R]

/-! ## 1. What moves between two cells -/

/-- **A cell's next hand**: so much of its own hand and so much of the other cell's. `stay` and `go` are arrows, so the step may also turn what it passes on. -/
def exchange (stay go own other : ComplexNumber R) : ComplexNumber R := stay * own + go * other

/-- What stands in a cell after the exchange, written out: its own share, the other's share, and what the two hands do together. -/
theorem squaredNorm_exchange (stay go own other : ComplexNumber R) :
    ComplexNumber.squaredNorm (exchange stay go own other) = ComplexNumber.squaredNorm stay * ComplexNumber.squaredNorm own + ComplexNumber.squaredNorm go * ComplexNumber.squaredNorm other +
      2 * ((gap stay go).re * (gap own other).re - (gap stay go).im * (gap own other).im) := by
  show ((stay.re * own.re - stay.im * own.im) + (go.re * other.re - go.im * other.im)) * ((stay.re * own.re - stay.im * own.im) + (go.re * other.re - go.im * other.im)) + ((stay.re * own.im + stay.im * own.re) + (go.re * other.im + go.im * other.re)) * ((stay.re * own.im + stay.im * own.re) + (go.re * other.im + go.im * other.re)) =
    (stay.re * stay.re + stay.im * stay.im) * (own.re * own.re + own.im * own.im) + (go.re * go.re + go.im * go.im) * (other.re * other.re + other.im * other.im) + 2 * ((stay.re * go.re - -stay.im * go.im) * (own.re * other.re - -own.im * other.im) - (stay.re * go.im + -stay.im * go.re) * (own.re * other.im + -own.im * other.re))
  constructive_ring

/-- **When does nothing move between equal hands?** Plain words: two cells hold one and the same hand. After the step the cell holds as much as before (grown by the two weights' squares together, which is the growth of a step that holds the total). That is so for every hand exactly when what comes from the other cell is turned by a quarter turn against what stays.

*Shape:* two arrows added tip to tail. The square on the sum is the two squares together only when the arrows stand at a right angle. -/
theorem nothing_moves_between_equal_hands_if_and_only_if_weights_at_right_angles (stay go : ComplexNumber Int) :
    (∀ hand, ComplexNumber.squaredNorm (exchange stay go hand hand) = (ComplexNumber.squaredNorm stay + ComplexNumber.squaredNorm go) * ComplexNumber.squaredNorm hand) ↔ (gap stay go).re = 0 := by
  have side_of_itself : ∀ hand : ComplexNumber Int, (gap hand hand).im = 0 := fun hand => show hand.re * hand.im + -hand.im * hand.re = 0 by constructive_ring
  constructor
  · intro still
    have at_one := still 1
    rw [squaredNorm_exchange, side_of_itself] at at_one
    have square_of_one : ComplexNumber.squaredNorm (1 : ComplexNumber Int) = 1 := by decide
    have gap_of_one : (gap (1 : ComplexNumber Int) 1).re = 1 := by decide
    rw [square_of_one, gap_of_one] at at_one
    constructive_linarith
  · intro right_angle hand
    rw [squaredNorm_exchange, side_of_itself, right_angle]; constructive_ring

/-- **What moves is the sine, and a spread.** Plain words: the weights stand at a right angle, so that nothing moves between equal hands. Then what a cell gains is made of two parts. One is the strength (twice the sideways part of the weights) times how far the other hand stands to the side of its own: for hands of one length, the sine of the gap. The other is a share of the difference in what stands in the two cells, and it is nought when they hold the same. Nothing is said about the size of the gap: it holds for all.

*Shape:* the hand gets a small arrow added at a right angle to the other cell's hand. How much longer it gets is how much of that small arrow points along it. -/
theorem amount_moved_equal_sine_and_spread_when_weights_at_right_angles {stay go : ComplexNumber R} (right_angle : (gap stay go).re = 0) (own other : ComplexNumber R) :
    ComplexNumber.squaredNorm (exchange stay go own other) - (ComplexNumber.squaredNorm stay + ComplexNumber.squaredNorm go) * ComplexNumber.squaredNorm own =
      -(2 * (gap stay go).im) * (gap own other).im + ComplexNumber.squaredNorm go * (ComplexNumber.squaredNorm other - ComplexNumber.squaredNorm own) := by
  rw [squaredNorm_exchange, right_angle]; constructive_ring

/-- **The same for a hand written on many pages.** Plain words: the pages say which cell each of the other paths runs through. On each page this path has a hand here and a hand in the cell next door. Add the squares over all pages: that is how much of what follows this path is here, on average. It changes by the strength times the sideways parts, added over the pages, and by the share of the difference. So with many paths that each take this step, the average count in a cell changes by the same rule, path by path. -/
theorem total_amount_moved_equal_sine_and_spread_when_weights_at_right_angles {Page : Type} [Entries Page] {stay go : ComplexNumber Int} (right_angle : (gap stay go).re = 0) (own other : Page → ComplexNumber Int) :
    (total fun page => ComplexNumber.squaredNorm (exchange stay go (own page) (other page))) - (ComplexNumber.squaredNorm stay + ComplexNumber.squaredNorm go) * (total fun page => ComplexNumber.squaredNorm (own page)) =
      -(2 * (gap stay go).im) * (total fun page => (gap (own page) (other page)).im) + ComplexNumber.squaredNorm go * ((total fun page => ComplexNumber.squaredNorm (other page)) - total fun page => ComplexNumber.squaredNorm (own page)) := by
  have each : ∀ page, ComplexNumber.squaredNorm (exchange stay go (own page) (other page)) =
      ComplexNumber.squaredNorm stay * ComplexNumber.squaredNorm (own page) + (ComplexNumber.squaredNorm go * ComplexNumber.squaredNorm (other page) + -(2 * (gap stay go).im) * (gap (own page) (other page)).im) := fun page => by
    rw [squaredNorm_exchange, right_angle]; constructive_ring
  rw [total_congr each, total_add, total_add, total_times, total_times, total_times]; constructive_ring

/-! ## 2. What may set the rate -/

/-- A step on one cell that turns the hand by an amount worked out from the hand's own square. -/
def turnByOwnSquare (turnOf : Int → ComplexNumber Int) (hand : Bool → Int) : Bool → Int := ofComplex (turnOf (dot hand hand) * toComplex hand)

/-- **A hand can't set its own rate, if the order is to stay hidden.** Plain words: far away, two pages of the record are added and subtracted. Here a hand is turned, by an amount that its own square sets. If nobody can ever tell which came first, the amount is the same for every hand: the turn of a hand of length one. So the square sets nothing.

*Shape:* a step that adds is fixed by what it does to two arrows, one along and one up, both of length one. Both get the same turn, and so does every sum of them. -/
theorem turn_by_own_square_is_one_turn_for_all_when_order_hidden {ρ : Type} {before : Step → Step → Prop} (here_not_before_there : ¬ before .here .there) (there_not_before_here : ¬ before .there .here) {r : Int → ρ} (reading_shows_size : ∀ x y, r x = r y → x * x = y * y)
    {turnOf : Int → ComplexNumber Int} (hidden : OrderHidden before r (turnByOwnSquare turnOf)) (hand : Bool → Int) :
    turnByOwnSquare turnOf hand = ofComplex (turnOf 1 * toComplex hand) := by
  have shares := (order_hidden_if_and_only_if_shares here_not_before_there there_not_before_here reading_shows_size _).1 hidden
  have along : dot (unit false) (unit false : Bool → Int) = 1 := by decide
  have up : dot (unit true) (unit true : Bool → Int) = 1 := by decide
  funext part
  rw [shares hand part, total_two]
  show ofComplex (turnOf (dot (unit false) (unit false)) * toComplex (unit false)) part * hand false + ofComplex (turnOf (dot (unit true) (unit true)) * toComplex (unit true)) part * hand true = _
  rw [along, up]
  cases part
  · show ((turnOf 1).re * 1 - (turnOf 1).im * 0) * hand false + ((turnOf 1).re * 0 - (turnOf 1).im * 1) * hand true = (turnOf 1).re * hand false - (turnOf 1).im * hand true; constructive_ring
  · show ((turnOf 1).re * 0 + (turnOf 1).im * 1) * hand false + ((turnOf 1).re * 1 + (turnOf 1).im * 0) * hand true = (turnOf 1).re * hand true + (turnOf 1).im * hand false; constructive_ring

/-- A step that turns the hand on each page by an amount worked out from what is written on the page, such as how many paths run through a cell. -/
def turnByCount {Count : Type} (turnOf : Count → ComplexNumber Int) (hands : Count × Bool → Int) : Count × Bool → Int := fun (count, part) => ofComplex (turnOf count * toComplex fun along => hands (count, along)) part

/-- **A count that is written on the page can set the rate, and the order stays hidden.** Plain words: the page says how many run through here, and each page is turned by its own amount. That treats a sum of two records as the sum of its parts, so nobody can tell whether it came before or after a far step that adds and subtracts pages. It holds for any turns at all. -/
theorem turn_by_count_hides_order {Count ρ : Type} {before : Step → Step → Prop} (here_not_before_there : ¬ before .here .there) (there_not_before_here : ¬ before .there .here) {r : Int → ρ} (reading_shows_size : ∀ x y, r x = r y → x * x = y * y)
    (turnOf : Count → ComplexNumber Int) : OrderHidden before r (turnByCount turnOf) := by
  refine (hidden_order_forces_adding here_not_before_there there_not_before_here reading_shows_size _).1.2 fun u v => funext fun (count, part) => ?_
  cases part
  · show (turnOf count).re * (u (count, false) + v (count, false)) - (turnOf count).im * (u (count, true) + v (count, true)) = ((turnOf count).re * u (count, false) - (turnOf count).im * u (count, true)) + ((turnOf count).re * v (count, false) - (turnOf count).im * v (count, true)); constructive_ring
  · show (turnOf count).re * (u (count, true) + v (count, true)) + (turnOf count).im * (u (count, false) + v (count, false)) = ((turnOf count).re * u (count, true) + (turnOf count).im * u (count, false)) + ((turnOf count).re * v (count, true) + (turnOf count).im * v (count, false)); constructive_ring

/-! ## 3. One turn for each two paths -/

/-- **One turn for each two paths that run through one cell.** With no path there is nothing to turn. One more path meets each of the n that are there, and adds n turns. -/
def pairTurn (turn : ComplexNumber R) : Nat → ComplexNumber R
  | 0 => 1
  | paths + 1 => turn ^ paths * pairTurn turn paths

theorem squaredNorm_pow_of_one {turn : ComplexNumber R} (whole : ComplexNumber.squaredNorm turn = 1) (n : Nat) : ComplexNumber.squaredNorm (turn ^ n) = 1 := by
  induction n with
  | zero => show (1 : R) * 1 + 0 * 0 = 1; constructive_ring
  | succ n known => show ComplexNumber.squaredNorm (ComplexNumber.mul (turn ^ n) turn) = 1; rw [ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, known, whole]; constructive_ring

theorem squaredNorm_pairTurn {turn : ComplexNumber R} (whole : ComplexNumber.squaredNorm turn = 1) (paths : Nat) : ComplexNumber.squaredNorm (pairTurn turn paths) = 1 := by
  induction paths with
  | zero => show (1 : R) * 1 + 0 * 0 = 1; constructive_ring
  | succ paths known => show ComplexNumber.squaredNorm (ComplexNumber.mul (turn ^ paths) (pairTurn turn paths)) = 1; rw [ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, squaredNorm_pow_of_one whole, known]; constructive_ring

/-- The hands on the pages after so many ticks in which nothing moves: each page is turned once a tick for each two paths in the cell. -/
def afterTicks (turn : ComplexNumber R) (hands : Nat → ComplexNumber R) : Nat → Nat → ComplexNumber R
  | 0 => hands
  | ticks + 1 => fun paths => pairTurn turn paths * afterTicks turn hands ticks paths

/-- **A clock goes on by one turn for each path that runs through it.** Plain words: a cell's hand is seen in the gap from a page with n paths to a page with one more. Nothing moves, and each two paths in the cell add one fixed turn a tick. Then that gap goes on by n turns at every tick. So how many run through it is how fast the clock turns, and it can be read off a page with no look at the page before.

*Shape:* the newcomer shakes hands once with each one who is there. n handshakes, n turns. -/
theorem clock_goes_on_by_one_turn_for_each_time_path_in_cell {turn : ComplexNumber R} (whole : ComplexNumber.squaredNorm turn = 1) (hands : Nat → ComplexNumber R) (paths ticks : Nat) :
    gap (afterTicks turn hands ticks paths) (afterTicks turn hands ticks (paths + 1)) = (turn ^ paths) ^ ticks * gap (hands paths) (hands (paths + 1)) := by
  induction ticks with
  | zero => show _ = (1 : ComplexNumber R) * _; exact (Lean.Grind.Semiring.one_mul _).symm
  | succ ticks known =>
    let near := afterTicks turn hands ticks paths
    let far := afterTicks turn hands ticks (paths + 1)
    show gap (pairTurn turn paths * near) (turn ^ paths * pairTurn turn paths * far) = (turn ^ paths) ^ ticks * turn ^ paths * gap (hands paths) (hands (paths + 1))
    have undone : ComplexNumber.conjugate (pairTurn turn paths) * pairTurn turn paths = 1 := by
      rw [show ComplexNumber.conjugate (pairTurn turn paths) * pairTurn turn paths = pairTurn turn paths * ComplexNumber.conjugate (pairTurn turn paths) from Lean.Grind.CommSemiring.mul_comm _ _, ComplexNumber.mul_conjugate_eq_ofReal_squaredNorm, squaredNorm_pairTurn whole]; rfl
    show ComplexNumber.conjugate (pairTurn turn paths * near) * (turn ^ paths * pairTurn turn paths * far) = _
    rw [ComplexNumber.conjugate_mul, show ComplexNumber.conjugate (pairTurn turn paths) * ComplexNumber.conjugate near * (turn ^ paths * pairTurn turn paths * far) = ComplexNumber.conjugate (pairTurn turn paths) * pairTurn turn paths * turn ^ paths * (ComplexNumber.conjugate near * far) by constructive_ring, undone]
    rw [show ComplexNumber.conjugate near * far = _ from known]; constructive_ring

end WhatSetsAClocksRate
