/-
  3.3.3.4.23 The sine pull, seen on arrows
  ========================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_23__sine-pull-on-arrows/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  The clock net pulls each clock by the sines of the gaps to its neighbours. An arrow is a complex value; a clock is an arrow of length one. Any commutative numbers, any set of neighbours.
  A. `turning_of_arrow_tick_changes_by_sines`: a straight pull on arrows changes how fast an arrow turns by exactly the sines. `squared_distance_of_clocks_equal_twice_one_minus_cosine`: the net's cost, 1 − cos, is the straight pull's cost on arrows of length one.
  B. `arrow_tick_hides_order`: every straight tick on arrows hides its order. `arrow_tick_undone_by_itself`, `arrow_tick_keeps_turn_zero`, `arrow_tick_changes_length_of_one_example`: it is undone by the same rule and has its own zero, and still lets lengths change.
  C. `sine_pull_twice_equal_pull_of_no_gap_twice_if_order_hidden`: the clock net's rule, which steps the angle, or any pull worked out from the sines. If the order is hidden, the pull is the same at every gap, taken twice. `strength_and_sine_product_is_zero_if_tick_held_by_push_hides_order`: the straight tick itself, with a push along the arrow that holds the length. `composition_of_turns_hides_order`: what does hide its order on held clocks is composing the turns, and `square_of_sum_equal_squared_length_times_product`: with two neighbours at strength one the straight tick, held by a mirror, is that.

  Nothing here uses ensemble additivity or core result 2.11.
  Known: Josephson 1962 and Kuramoto 1975 for the sine; the classical XY model for the cost. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_22__HiddenOrderAndAverages
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber

namespace SinePullOnArrows

open CircleOp Moves HiddenOrderGivesThePull HiddenOrderAndAverages

variable {R : Type} [Lean.Grind.CommRing R] {Neighbor : Type}

/-- What a clock's step reads: its value before, its value now, and each neighbour's value now. -/
inductive Reading (Neighbor : Type)
  | before
  | now
  | beside (neighbor : Neighbor)
  deriving DecidableEq

/-- **The gap from one arrow to another**, as an arrow. For arrows of length one it is the turn that carries the first to the second: its first part is the cosine of the gap and its second part the sine. -/
def gap (first second : ComplexNumber R) : ComplexNumber R := ComplexNumber.conjugate first * second

/-- **The tick of a straight pull on arrows.** Plain words: go on as before, and add so much of the arrow itself and so much of each neighbour. Formally: own · now − before + Σ weight i · neighbour i. A pull of strength n toward each of N neighbours has weight n and own = 2 − N·n. -/
def arrowTick (own : ComplexNumber R) (weight : Neighbor → ComplexNumber R) (places : List Neighbor) (w : Reading Neighbor → ComplexNumber R) : ComplexNumber R :=
  own * w .now - w .before + sumL (places.map fun i => weight i * w (.beside i))

/-! ## A. The sine is the sideways part of a straight pull -/

/-- **A straight pull turns an arrow by the sines.** Plain words: how fast an arrow turns, counted as the sideways part of its next value, is what it was before plus so much of the sideways part of each neighbour. Whatever pushes along the arrow drops out. So a push along the arrow that holds the length keeps this account; dividing by the length or mirroring does not. Formally: Im(gap now next) = Im(gap before now) + Σ nᵢ · Im(gap now neighbourᵢ), for any real own weight. For arrows of length one, Im(gap) is the sine of the angle between them. -/
theorem turning_of_arrow_tick_changes_by_sines (own : R) (strength : Neighbor → R) (places : List Neighbor) (w : Reading Neighbor → ComplexNumber R) :
    (gap (w .now) (arrowTick (ComplexNumber.ofReal own) (fun i => ComplexNumber.ofReal (strength i)) places w)).im = (gap (w .before) (w .now)).im + sumL (places.map fun i => strength i * (gap (w .now) (w (.beside i))).im) := by
  have sideways := map_sumL (fun arrow : ComplexNumber R => (gap (w .now) arrow).im) (show (w .now).re * 0 + -(w .now).im * 0 = 0 by constructive_ring)
    (fun a b => show (w .now).re * (a.im + b.im) + -(w .now).im * (a.re + b.re) = ((w .now).re * a.im + -(w .now).im * a.re) + ((w .now).re * b.im + -(w .now).im * b.re) by constructive_ring) (places.map fun i => ComplexNumber.ofReal (strength i) * w (.beside i))
  rw [List.map_map] at sideways
  have each : ((fun arrow : ComplexNumber R => (gap (w .now) arrow).im) ∘ fun i => ComplexNumber.ofReal (strength i) * w (.beside i)) = fun i => strength i * (gap (w .now) (w (.beside i))).im := funext fun i => by
    show (w .now).re * (strength i * (w (.beside i)).im + 0 * (w (.beside i)).re) + -(w .now).im * (strength i * (w (.beside i)).re - 0 * (w (.beside i)).im) = strength i * ((w .now).re * (w (.beside i)).im + -(w .now).im * (w (.beside i)).re)
    constructive_ring
  rw [each] at sideways
  rw [← sideways, arrowTick]
  generalize sumL (places.map fun i => ComplexNumber.ofReal (strength i) * w (.beside i)) = pulled
  show (w .now).re * ((own * (w .now).im + 0 * (w .now).re) - (w .before).im + pulled.im) + -(w .now).im * ((own * (w .now).re - 0 * (w .now).im) - (w .before).re + pulled.re) =
    ((w .before).re * (w .now).im + -(w .before).im * (w .now).re) + ((w .now).re * pulled.im + -(w .now).im * pulled.re)
  constructive_ring

/-- **The clock net's cost is the straight one.** For arrows of length one, the squared distance between them is twice 1 − cos of the gap. -/
theorem squared_distance_of_clocks_equal_twice_one_minus_cosine (first second : ComplexNumber R) (first_length : ComplexNumber.squaredNorm first = 1) (second_length : ComplexNumber.squaredNorm second = 1) : ComplexNumber.squaredNorm (first - second) = 2 * (1 - (gap first second).re) := by
  have a : first.re * first.re + first.im * first.im = 1 := first_length
  have b : second.re * second.re + second.im * second.im = 1 := second_length
  show (first.re - second.re) * (first.re - second.re) + (first.im - second.im) * (first.im - second.im) = 2 * (1 - (first.re * second.re - -first.im * second.im))
  rw [show (first.re - second.re) * (first.re - second.re) + (first.im - second.im) * (first.im - second.im) = (first.re * first.re + first.im * first.im) + (second.re * second.re + second.im * second.im) - 2 * (first.re * second.re + first.im * second.im) by constructive_ring, a, b]
  constructive_ring

/-! ## B. Straight ticks on arrows hide their order, and don't hold the length -/

/-- **Every straight tick on arrows hides its order,** for any weights and any number of neighbours, whatever the lengths. -/
theorem arrow_tick_hides_order (own : ComplexNumber R) (weight : Neighbor → ComplexNumber R) (places : List Neighbor) : HidesItsOrder (arrowTick own weight places) := fun T => by
  have split (u v x : Neighbor → ComplexNumber R) : sumL (places.map fun i => weight i * (own * u i - v i + x i)) = own * sumL (places.map fun i => weight i * u i) - sumL (places.map fun i => weight i * v i) + sumL (places.map fun i => weight i * x i) := by
    rw [show (fun i => weight i * (own * u i - v i + x i)) = fun i => (own * (weight i * u i) + -1 * (weight i * v i)) + weight i * x i from funext fun i => by constructive_ring, sumL_map_add, sumL_map_add, sumL_map_mul, sumL_map_mul]
    constructive_ring
  have inside (T : Neighbor → Neighbor → ComplexNumber R) : sumL (places.map fun i => weight i * sumL (places.map fun j => weight j * T i j)) = sumL (places.map fun j => weight j * sumL (places.map fun i => weight i * T i j)) := by
    simp only [← sumL_map_mul]
    rw [sumL_swap]
    exact congrArg sumL (congrArg (places.map ·) (funext fun j => congrArg sumL (congrArg (places.map ·) (funext fun i => by constructive_ring))))
  simp only [arrowTick]
  rw [split, split, inside fun i j => T (.beside j) (.beside i)]
  constructive_ring

/-- **The same rule undoes a straight tick,** so nothing is lost: put the next value where the value before stood. -/
theorem arrow_tick_undone_by_itself (own : ComplexNumber R) (weight : Neighbor → ComplexNumber R) (places : List Neighbor) (w : Reading Neighbor → ComplexNumber R) :
    arrowTick own weight places (fun i => match i with | .before => arrowTick own weight places w | .now => w .now | .beside i => w (.beside i)) = w .before := by
  simp only [arrowTick]; constructive_ring

/-- **A straight tick has its own zero of turn and size** (axiom 2b): turn and stretch everything alike, and the next value is turned and stretched alike. -/
theorem arrow_tick_keeps_turn_zero (own : ComplexNumber R) (weight : Neighbor → ComplexNumber R) (places : List Neighbor) (shared : ComplexNumber R) (w : Reading Neighbor → ComplexNumber R) :
    arrowTick own weight places (fun i => shared * w i) = shared * arrowTick own weight places w := by
  simp only [arrowTick]
  rw [show (fun i => weight i * (shared * w (.beside i))) = fun i => shared * (weight i * w (.beside i)) from funext fun i => by constructive_ring, sumL_map_mul]
  constructive_ring

/-- **And it lets the length change.** An arrow at rest, with both neighbours a quarter turn ahead, at strength one: all of length one, and the next value is −1 + 2i, of squared length five. -/
theorem arrow_tick_changes_length_of_one_example : let next := arrowTick (0 : ComplexNumber Int) (fun _ : Bool => 1) [false, true] (fun i => match i with | .before => 1 | .now => 1 | .beside _ => ComplexNumber.imaginaryUnit); next = ⟨-1, 2⟩ ∧ ComplexNumber.squaredNorm next = 5 := by decide

/-! ## C. Holding the length -/

/-- A clock: an arrow of length one, a point of the unit circle. -/
abbrev Clock (R : Type) [Lean.Grind.CommRing R] : Type := UnitCircle R

/-- **The tick of a clock.** Plain words: go on turning as before, and then turn by a pull that is worked out from the gaps to the neighbours. Formally: now² · before⁻¹ · pull(now⁻¹ · neighbour). The clock net's own rule is of this kind, with a pull whose angle is a strength times the sum of the sines. -/
def clockTick (pull : (Neighbor → Clock R) → Clock R) (w : Reading Neighbor → Clock R) : Clock R :=
  w .now * w .now * (w .before)⁻¹ * pull fun i => (w .now)⁻¹ * w (.beside i)

/-- **A coasting far clock again.** Here nothing has moved, and each neighbour here is tied to a far clock that goes from p to z with its own neighbours level. If the order is hidden, the pull of the middle of two gaps, taken twice, is the pulls of the two together. -/
theorem hidden_order_gives_middle_gap {pull : (Neighbor → Clock R) → Clock R} (hidden : HidesItsOrder (clockTick pull)) (p z : Neighbor → Clock R) :
    (pull fun i => z i * z i * (p i)⁻¹) * pull p = pull z * pull z := by
  have h := hidden fun near far => match near with
    | .before => 1
    | .now => 1
    | .beside i => match far with | .before => p i | .now => z i | .beside _ => z i
  have dropped (a b : Clock R) : a⁻¹ * (b * a) = b := by rw [UnitCircle.mul_comm, UnitCircle.mul_inv_cancel_right]
  simp only [clockTick, UnitCircle.inv_one, UnitCircle.one_mul, UnitCircle.mul_one, UnitCircle.inv_mul_cancel, dropped] at h
  rw [UnitCircle.mul_inv_cancel_right, UnitCircle.mul_comm (pull fun _ => 1)] at h
  have middle := UnitCircle.mul_right_cancel _ h
  rw [← middle, UnitCircle.mul_assoc, UnitCircle.inv_mul_cancel, UnitCircle.mul_one]

/-- **A pull that reads the sines and hides its order is the same at every gap, taken twice.** Plain words: let a clock go on turning as before and then turn by a pull, and let that pull be worked out from the sines of the gaps in any way at all, with any number of neighbours. The clock net's own rule is of this kind. If nobody can tell which of two far-apart clocks ticked first, the pull at any gaps, taken twice, is the pull with no gaps, taken twice; and at any gaps that are twice other gaps it is the pull with no gaps. On a full circle every gap is twice another.
The reason fits in a line: g and half a turn less g have the same sine, and between them lies the quarter turn, whatever g is. Formally: Q(g) = Q(h) whenever Im gᵢ = Im hᵢ for every i, and `HidesItsOrder`, give Q(g)² = Q(1)² and Q(g²) = Q(1). -/
theorem sine_pull_twice_equal_pull_of_no_gap_twice_if_order_hidden {pull : (Neighbor → Clock R) → Clock R} (reads_sines : ∀ g h : Neighbor → Clock R, (∀ i, (g i).1.im = (h i).1.im) → pull g = pull h) (hidden : HidesItsOrder (clockTick pull)) (g : Neighbor → Clock R) :
    pull g * pull g = (pull fun _ => 1) * (pull fun _ => 1) ∧ (pull fun i => g i * g i) = pull fun _ => 1 := by
  have mirrored (g : Neighbor → Clock R) : (pull fun i => UnitCircle.quarterTurn * UnitCircle.quarterTurn * (g i)⁻¹) = pull g := reads_sines _ _ fun i => by
    show (0 * 0 - 1 * 1) * -(g i).1.im + (0 * 1 + 1 * 0) * (g i).1.re = (g i).1.im
    constructive_ring
  have twice (g : Neighbor → Clock R) : pull g * pull g = (pull fun _ => UnitCircle.quarterTurn) * (pull fun _ => UnitCircle.quarterTurn) := by
    rw [← hidden_order_gives_middle_gap hidden g fun _ => UnitCircle.quarterTurn, mirrored]
  have squares := (twice g).trans (twice fun _ => 1).symm
  have doubled := hidden_order_gives_middle_gap hidden (fun _ => 1) g
  simp only [UnitCircle.inv_one, UnitCircle.mul_one] at doubled
  exact ⟨squares, UnitCircle.mul_right_cancel _ (doubled.trans squares)⟩

/-- Two turns, the second's sine being so many times the first's. If the doubled turns' sines are in the same proportion, the number is nothing, one or minus one, or there is no sine: 4n²(1 − n²)s⁴ = 0. Each side is a doubled sine, squared, with the cosines traded for sines. -/
theorem four_mul_eq_zero_of_mul_add_mul_eq {cosine sine strength turned : R} (gap_length : cosine * cosine + sine * sine = 1) (turned_length : turned * turned + strength * sine * (strength * sine) = 1)
    (doubled : turned * (strength * sine) + strength * sine * turned = strength * (cosine * sine + sine * cosine)) : 4 * (strength * strength * (1 - strength * strength)) * ((sine * sine) * (sine * sine)) = 0 := by
  have squared := congrArg (fun x => x * x) doubled
  have a : turned * turned = 1 - strength * sine * (strength * sine) := by rw [← turned_length]; constructive_ring
  have b : cosine * cosine = 1 - sine * sine := by rw [← gap_length]; constructive_ring
  have left : (turned * (strength * sine) + strength * sine * turned) * (turned * (strength * sine) + strength * sine * turned) = 4 * (turned * turned) * (strength * sine * (strength * sine)) := by constructive_ring
  have right : strength * (cosine * sine + sine * cosine) * (strength * (cosine * sine + sine * cosine)) = 4 * (cosine * cosine) * (strength * strength * (sine * sine)) := by constructive_ring
  have both := left.symm.trans (squared.trans right)
  rw [a, b] at both
  rw [show 4 * (strength * strength * (1 - strength * strength)) * ((sine * sine) * (sine * sine)) = 4 * (1 - strength * sine * (strength * sine)) * (strength * sine * (strength * sine)) - 4 * (1 - sine * sine) * (strength * strength * (sine * sine)) by constructive_ring, both]
  constructive_ring

/-- A clock at rest at no turn: some neighbours stand at a gap, and the others stand level. -/
def gapBesideClockAtRest (moved : Neighbor → Bool) (neighbor : Clock R) : Reading Neighbor → Clock R
  | .before => 1
  | .now => 1
  | .beside i => if moved i then neighbor else 1

/-- A clock that has gone from no turn to `now`, with every neighbour level with it. -/
def clockTurnedWithEachNeighbor (now : Clock R) : Reading Neighbor → Clock R
  | .before => 1
  | .now => now
  | .beside _ => now

/-- **The straight tick with a push that holds the length: only the strengths 0, 1 and −1 can hide their order.** Plain words: a clock takes the straight tick, and then a push along the arrow puts its length back. So the sine of its turn is N times the sine of the gap, N being the strength of all the neighbours that stand at that gap together; and with every neighbour level it goes on turning as before. If the order is hidden on tables that hold only "no turn" and the gap z, then, over the fractions or any field where two is not nought, N is 0, 1 or −1, or the gap has no sine.
Nothing is asked of large gaps, where a push can't hold the length: for any strength there are gaps z small enough. With two neighbours of strength n each, moving one says that n is 0, 1 or −1, and moving both says it of 2n, so only n = 0 is left (where three is not nought either: counting by threes, two is −1, and strength one passes both).
Shape: tick twice through the same gap, or once through the doubled gap. The first gives the sine of a doubled turn, the second N times the sine of the doubled gap. They agree only if the turn's cosine is the gap's: only if the sine wasn't scaled. Formally: 4·N²·(1 − N²)·(Im z)⁴ = 0. -/
theorem strength_and_sine_product_is_zero_if_tick_held_by_push_hides_order {step : (Reading Neighbor → Clock R) → Clock R} {moved : Neighbor → Bool} {strength : R} {z turned : Clock R} (hidden : HidesItsOrderOn (fun clock => clock = 1 ∨ clock = z) step)
    (goes_on : ∀ now, now = 1 ∨ now = z ∨ now = turned → step (clockTurnedWithEachNeighbor now) = now * now) (turns : step (gapBesideClockAtRest moved z) = turned) (sine_of_gap : turned.1.im = strength * z.1.im) (sine_of_doubled_gap : (step (gapBesideClockAtRest moved (z * z))).1.im = strength * (z * z).1.im) :
    4 * (strength * strength * (1 - strength * strength)) * ((z.1.im * z.1.im) * (z.1.im * z.1.im)) = 0 := by
  have level : step (fun _ => 1) = (1 : Clock R) := (congrArg step (funext fun i => by cases i <;> rfl)).trans ((goes_on 1 (Or.inl rfl)).trans (UnitCircle.mul_one 1))
  have all_level : gapBesideClockAtRest moved 1 = fun _ => (1 : Clock R) := funext fun near => by
    cases near with
    | before => rfl
    | now => rfl
    | beside i => exact ite_self 1
  -- Each neighbour here is tied to a far clock that goes from no turn to z, or stays.
  have h := hidden (fun near far => gapBesideClockAtRest moved (clockTurnedWithEachNeighbor z far) near) fun near far => by
    cases near with
    | before => exact Or.inl rfl
    | now => exact Or.inl rfl
    | beside i =>
      cases m : moved i
      · simp only [gapBesideClockAtRest, m]; exact Or.inl rfl
      · simp only [gapBesideClockAtRest, m]; cases far <;> first | exact Or.inl rfl | exact Or.inr rfl
  have far_first : (fun near => step fun far => gapBesideClockAtRest moved (clockTurnedWithEachNeighbor z far) near) = gapBesideClockAtRest moved (z * z) := funext fun near => by
    cases near with
    | before => exact level
    | now => exact level
    | beside i =>
      cases m : moved i
      · simp only [gapBesideClockAtRest, m]; exact level
      · simp only [gapBesideClockAtRest, m]; exact goes_on z (Or.inr (Or.inl rfl))
  have here_first : (fun far : Reading Neighbor => step fun near => gapBesideClockAtRest moved (clockTurnedWithEachNeighbor z far) near) = clockTurnedWithEachNeighbor turned := funext fun far => by
    cases far with
    | before => exact (congrArg step all_level).trans level
    | now => exact turns
    | beside _ => exact turns
  rw [here_first, goes_on turned (Or.inr (Or.inr rfl))] at h
  rw [show (fun near => step ((fun near far => gapBesideClockAtRest moved (clockTurnedWithEachNeighbor z far) near) near)) = gapBesideClockAtRest moved (z * z) from far_first] at h
  rw [← h] at sine_of_doubled_gap
  have doubled : turned.1.re * turned.1.im + turned.1.im * turned.1.re = strength * (z.1.re * z.1.im + z.1.im * z.1.re) := sine_of_doubled_gap
  have length : turned.1.re * turned.1.re + turned.1.im * turned.1.im = 1 := turned.2
  rw [sine_of_gap] at doubled length
  exact four_mul_eq_zero_of_mul_add_mul_eq z.2 length doubled

/-- **What hides its order on held clocks: composing the gaps.** With two neighbours, "left times right, with before undone" is the straight pull on the turns themselves. It wraps round with the clocks. -/
theorem composition_of_turns_hides_order : HidesItsOrder fun w : Reading Bool → Clock R => w (.beside false) * w (.beside true) * (w .before)⁻¹ := fun T => by
  simp only [UnitCircle.mul_inv, UnitCircle.inv_inv]
  generalize (T .before (.beside false))⁻¹ = a, (T .before (.beside true))⁻¹ = b, (T (.beside false) .before)⁻¹ = c, (T (.beside true) .before)⁻¹ = d
  refine UnitCircle.ext ?_
  show (T (.beside false) (.beside false)).1 * (T (.beside true) (.beside false)).1 * a.1 * ((T (.beside false) (.beside true)).1 * (T (.beside true) (.beside true)).1 * b.1) * (c.1 * d.1 * (T .before .before).1) =
    (T (.beside false) (.beside false)).1 * (T (.beside false) (.beside true)).1 * c.1 * ((T (.beside true) (.beside false)).1 * (T (.beside true) (.beside true)).1 * d.1) * (a.1 * b.1 * (T .before .before).1)
  constructive_ring

/-- **Strength one, with the length put back, is that pull.** At strength one with two neighbours the straight tick is left + right − before. Put the length back by mirroring "before" through the direction of left + right. For arrows of length one this is left times right with before undone: no sine is left in it. Formally: (l + r)² = |l + r|² · l·r. -/
theorem square_of_sum_equal_squared_length_times_product (left right : Clock R) : (left.1 + right.1) * (left.1 + right.1) = ComplexNumber.ofReal (ComplexNumber.squaredNorm (left.1 + right.1)) * (left.1 * right.1) := by
  have a : left.1 * ComplexNumber.conjugate left.1 = 1 := by rw [ComplexNumber.mul_conjugate_eq_ofReal_squaredNorm, left.2]; rfl
  have b : right.1 * ComplexNumber.conjugate right.1 = 1 := by rw [ComplexNumber.mul_conjugate_eq_ofReal_squaredNorm, right.2]; rfl
  rw [← ComplexNumber.mul_conjugate_eq_ofReal_squaredNorm, ComplexNumber.conjugate_add]
  rw [show (left.1 + right.1) * (ComplexNumber.conjugate left.1 + ComplexNumber.conjugate right.1) * (left.1 * right.1) = (left.1 + right.1) * ((left.1 * ComplexNumber.conjugate left.1) * right.1 + (right.1 * ComplexNumber.conjugate right.1) * left.1) by constructive_ring, a, b]
  constructive_ring

end SinePullOnArrows
