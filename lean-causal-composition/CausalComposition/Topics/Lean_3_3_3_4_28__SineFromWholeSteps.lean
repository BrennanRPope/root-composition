/-
  3.3.3.4.28 Does the sine come out as an average of whole steps?
  ===============================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_28__sine-from-whole-steps/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Many histories, each a clock on a dial that pulls by a whole number of gaps. The *mix* adds up the arrows of all histories, each with its share. Everything is grown by the total share, so there are no fractions.

  1. `square_lost_by_mix_equal_spread`: what the mix loses of its squares is the spread between the histories' arrows, for any finite number of histories and any shares.
  2. A clock: all histories agree on it before and now, and it goes on by turning as before. In some its neighbour pulls it by the whole gap, in the others not. `mix_of_coasting_and_pulled_hand_stands_sideways_by_share_of_sine`: the mix stands sideways by the share times the sine of the gap, exactly. That is a height, not an angle. `square_lost_by_mix_of_coasting_and_pulled_hand_equal_link_cost`: its square falls short by twice both shares times the link's cost, one minus the cosine.
  3. A path, `square_lost_by_mix_of_two_cells_equal_square_across`: a path's tick, with nothing across at first, makes the same mix of a cell and the next, and the square that the mix loses stands in the path's across part.
  4. `whole_pull_hides_order`: every single history hides which of two such far-apart ticks came first.
  5. `average_hand_does_not_fix_next_average`: the averages before and now needn't settle what the average will be next.
-/
import CausalComposition.Topics.Lean_3_3_3_4_27__HeldLength

namespace SineFromWholeSteps

open SinePullOnArrows (Reading)
open CircleOp (ComplexNumber)
open FarStepAndRest AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts WhyOnlyTheRecord TheTickMixesArrows HandsOnALine TotalOfClocks HeldLength

variable {α κ C : Type}

/-! ## 1. A mix, and what it loses -/

section Mix
variable [Entries α] [Entries κ]

/-- The arrows of all histories added up, each with its share. -/
def mix (share : α → Int) (arrow : α → κ → Int) : κ → Int := fun part => total fun a => share a * arrow a part

theorem dot_mix (share : α → Int) (arrow : α → κ → Int) (v : κ → Int) : dot (mix share arrow) v = total fun a => share a * dot (arrow a) v := by
  show (total fun part => (total fun a => share a * arrow a part) * v part) = _
  rw [show (fun part => (total fun a => share a * arrow a part) * v part) = fun part => total fun a => share a * (arrow a part * v part) from funext fun part => (Int.mul_comm _ _).trans ((total_times _ _).symm.trans (total_congr fun a => by constructive_ring)), total_swap]
  exact total_congr fun a => total_times _ _

/-- **What a mix loses is the spread.** Plain words: many histories each hold an arrow. Add the arrows up, each with its share. If all the arrows agree, nothing is lost. If they don't, the square of the sum falls short, and it falls short by just this much: take every pair of histories, square the distance between their two arrows, and add up, each pair with both its shares.

*Shape:* arrows of one length laid tip to tail reach furthest when they all point one way. What they fall short by is measured by the straight lines between their tips. -/
theorem square_lost_by_mix_equal_spread (share : α → Int) (arrow : α → κ → Int) :
    2 * (total share * (total fun a => share a * dot (arrow a) (arrow a)) - dot (mix share arrow) (mix share arrow)) = total fun a => total fun b => share a * share b * dot (fun part => arrow a part + -1 * arrow b part) fun part => arrow a part + -1 * arrow b part := by
  have apart : ∀ a b, share a * share b * dot (fun part => arrow a part + -1 * arrow b part) (fun part => arrow a part + -1 * arrow b part) = share a * dot (arrow a) (arrow a) * share b + ((-2 * share a) * (share b * dot (arrow b) (arrow a)) + share a * (share b * dot (arrow b) (arrow b))) := fun a b => by
    rw [dot_add_add, dot_comm (arrow a) fun part => -1 * _, dot_mul_left, dot_mul_left, dot_comm (arrow b) fun part => -1 * _, dot_mul_left]; constructive_ring
  have inner : ∀ a, (total fun b => share a * share b * dot (fun part => arrow a part + -1 * arrow b part) fun part => arrow a part + -1 * arrow b part) = total share * (share a * dot (arrow a) (arrow a)) + (-2 * (share a * dot (arrow a) (mix share arrow)) + (total fun b => share b * dot (arrow b) (arrow b)) * share a) := fun a => by
    rw [total_congr (apart a), total_add, total_add, total_times, total_times, total_times, ← dot_mix, dot_comm (mix share arrow)]; constructive_ring
  rw [total_congr inner, total_add, total_add, total_times, total_times, total_times, ← dot_mix]
  constructive_ring

end Mix

/-- Two histories, or two kinds of history: what is lost is both shares times the square of the distance. -/
theorem square_lost_by_mix_of_two [Entries κ] (stay go : Int) (first second : κ → Int) :
    (stay + go) * (stay * dot first first + go * dot second second) - dot (fun part => stay * first part + go * second part) (fun part => stay * first part + go * second part) = stay * go * dot (fun part => first part + -1 * second part) fun part => first part + -1 * second part := by
  let share : Bool → Int := fun b => if b then go else stay
  let arrow : Bool → κ → Int := fun b => if b then second else first
  have spread := square_lost_by_mix_equal_spread share arrow
  have swapped : dot (fun part => second part + -1 * first part) (fun part => second part + -1 * first part) = dot (fun part => first part + -1 * second part) fun part => first part + -1 * second part := total_congr fun part => show (second part + -1 * first part) * (second part + -1 * first part) = (first part + -1 * second part) * (first part + -1 * second part) by constructive_ring
  have none : ∀ v : κ → Int, dot (fun part => v part + -1 * v part) (fun part => v part + -1 * v part) = 0 := fun v => (total_congr fun part => show (v part + -1 * v part) * (v part + -1 * v part) = 0 by constructive_ring).trans total_zero
  have mixed : mix share arrow = fun part => stay * first part + go * second part := funext fun part => total_two _
  rw [mixed, total_two, total_two, total_two, total_two, total_two] at spread
  have shown : 2 * ((stay + go) * (stay * dot first first + go * dot second second) - dot (fun part => stay * first part + go * second part) (fun part => stay * first part + go * second part)) = stay * stay * dot (fun part => first part + -1 * first part) (fun part => first part + -1 * first part) + stay * go * dot (fun part => first part + -1 * second part) (fun part => first part + -1 * second part) + (go * stay * dot (fun part => second part + -1 * first part) (fun part => second part + -1 * first part) + go * go * dot (fun part => second part + -1 * second part) fun part => second part + -1 * second part) := spread
  rw [none, none, swapped] at shown
  constructive_linarith

/-! ## 2. Clocks: the sine, and its price -/

/-- An arrow of two parts as a complex number, its first part along and its second part up. -/
def toComplex (u : Bool → Int) : ComplexNumber Int := ⟨u false, u true⟩

/-- A complex number as an arrow of two parts. -/
def ofComplex (z : ComplexNumber Int) : Bool → Int := fun part => if part then z.im else z.re

/-- One arrow turned by another: the product of complex numbers. -/
def turned (u v : Bool → Int) : Bool → Int := ofComplex (toComplex u * toComplex v)

/-- The same arrow mirrored: a turn the other way. -/
def undone (u : Bool → Int) : Bool → Int := ofComplex (ComplexNumber.conjugate (toComplex u))

/-- The gap from one hand to another, as an arrow (`SinePullOnArrows.gap`): its first part goes by the cosine, its second by the sine. -/
def gapArrow (now beside : Bool → Int) : Bool → Int := ofComplex (SinePullOnArrows.gap (toComplex now) (toComplex beside))

/-- How far an arrow stands to the side of another: the second part of the gap between them. -/
def sideways (u v : Bool → Int) : Int := gapArrow u v true

/-- A clock that goes on as it went, by turning once more as it turned last, before any pull. So it stays a hand. (`HeldLength.pulledHand` goes on straight, by adding arrows, and that lets the length go by itself.) -/
def goesOn (before now : Bool → Int) : Bool → Int := turned (turned now now) (undone before)

theorem dot_self_eq_squaredNorm (u : Bool → Int) : dot u u = ComplexNumber.squaredNorm (toComplex u) := total_two _

/-- Turning multiplies squared lengths. -/
theorem dot_turned (u v : Bool → Int) : dot (turned u v) (turned u v) = dot u u * dot v v := by
  rw [dot_self_eq_squaredNorm, dot_self_eq_squaredNorm, dot_self_eq_squaredNorm]; exact ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms ..

/-- **With a share of whole pulls, the hands together stand sideways by that share of the sine.** Plain words: all histories agree on where a clock would go with no pull (`coasting`), and on the gap to one neighbour. In some histories the neighbour pulls it by the whole gap, in the others not at all. Add up the hands of all histories. The sum stands to the side by the share that pulled times the sine of the gap, at every gap, though no history knows a sine. This is a height, sideways, and not an angle: the sum's own turn is the share times the sine only while the share is small.

It holds for any arrow in the place of `coasting`. For a clock it is `goesOn before now`: that the hand goes on by turning is what each history's hand is taken to be, and the algebra asks only that the histories share it.

*Shape:* some hands point here and some a gap further on. The sum lies on the straight line between them, as high as its share of the way. -/
theorem mix_of_coasting_and_pulled_hand_stands_sideways_by_share_of_sine (coasting now beside : Bool → Int) (size stay go : Int) :
    sideways coasting (fun part => stay * (size * coasting part) + go * turned coasting (gapArrow now beside) part) = go * (dot coasting coasting * sideways now beside) := by
  rw [show dot coasting coasting = coasting false * coasting false + coasting true * coasting true from total_two _]
  show coasting false * (stay * (size * coasting true) + go * (coasting false * sideways now beside + coasting true * gapArrow now beside false)) + -coasting true * (stay * (size * coasting false) + go * (coasting false * gapArrow now beside false - coasting true * sideways now beside)) = _
  constructive_ring

/-- **What those hands lose of their square is the link's cost.** Plain words: the same histories, with hands of one length for the clock and its neighbour. The sum is shorter than hands that agree: its square falls short by twice both shares times one minus the cosine of the gap, which is what the clock net charges for the link.

*Shape:* the straight line between two hands dips below the circle, and the dip is the chord's. -/
theorem square_lost_by_mix_of_coasting_and_pulled_hand_equal_link_cost {now beside : Bool → Int} {size : Int} (now_length : dot now now = size) (beside_length : dot beside beside = size) (coasting : Bool → Int) (stay go : Int) :
    let hands : Bool → Int := fun part => stay * (size * coasting part) + go * turned coasting (gapArrow now beside) part
    (stay + go) * (stay + go) * (size * size * dot coasting coasting) - dot hands hands = stay * go * (dot coasting coasting * (2 * size * (size - gapArrow now beside false))) := by
  intro hands
  let gap := gapArrow now beside
  have two : ∀ u : Bool → Int, dot u u = u false * u false + u true * u true := fun u => total_two _
  have gap_length : gap false * gap false + gap true * gap true = size * size := by
    have mirrored : ComplexNumber.squaredNorm (ComplexNumber.conjugate (toComplex now)) = size := (ComplexNumber.squaredNorm_conjugate _).trans ((dot_self_eq_squaredNorm now).symm.trans now_length)
    rw [← two, show size * size = ComplexNumber.squaredNorm (ComplexNumber.conjugate (toComplex now)) * ComplexNumber.squaredNorm (toComplex beside) by rw [mirrored, ← dot_self_eq_squaredNorm, beside_length], dot_self_eq_squaredNorm]
    exact ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms ..
  have pulled_length : dot (turned coasting gap) (turned coasting gap) = size * size * dot coasting coasting := by
    rw [dot_turned, two gap, gap_length]; constructive_ring
  have lost := square_lost_by_mix_of_two stay go (fun part => size * coasting part) (turned coasting gap)
  have unpulled_length : dot (fun part => size * coasting part) (fun part => size * coasting part) = size * size * dot coasting coasting := by rw [two, two]; constructive_ring
  have cost : dot (fun part => size * coasting part + -1 * turned coasting gap part) (fun part => size * coasting part + -1 * turned coasting gap part) = dot coasting coasting * (2 * size * (size - gap false)) := by
    rw [two, two]
    show (size * coasting false + -1 * (coasting false * gap false - coasting true * gap true)) * (size * coasting false + -1 * (coasting false * gap false - coasting true * gap true)) + (size * coasting true + -1 * (coasting false * gap true + coasting true * gap false)) * (size * coasting true + -1 * (coasting false * gap true + coasting true * gap false)) = _
    rw [show (coasting false * coasting false + coasting true * coasting true) * (2 * size * (size - gap false)) = (coasting false * coasting false + coasting true * coasting true) * (size * size - 2 * size * gap false + size * size) by constructive_ring]
    rw [show (coasting false * coasting false + coasting true * coasting true) * (size * size - 2 * size * gap false + size * size) = (coasting false * coasting false + coasting true * coasting true) * (size * size - 2 * size * gap false + (gap false * gap false + gap true * gap true)) by rw [gap_length]]
    constructive_ring
  rw [pulled_length, unpulled_length, cost] at lost
  rw [← lost]; constructive_ring

/-- Turn every hand alike, and the gap is the same, grown by the turn's own size: the pull has a zero of its own. -/
theorem gapArrow_turned (z now beside : Bool → Int) : gapArrow (turned now z) (turned beside z) = fun part => dot z z * gapArrow now beside part := funext fun part => by
  rw [show dot z z = z false * z false + z true * z true from total_two _]
  cases part
  · show (now false * z false - now true * z true) * (beside false * z false - beside true * z true) - -(now false * z true + now true * z false) * (beside false * z true + beside true * z false) = _ * (now false * beside false - -now true * beside true)
    constructive_ring
  · show (now false * z false - now true * z true) * (beside false * z true + beside true * z false) + -(now false * z true + now true * z false) * (beside false * z false - beside true * z true) = _ * (now false * beside true + -now true * beside false)
    constructive_ring

/-! ## 3. A path keeps what the mix loses -/

/-- **What the mix loses, a path with nothing across at first keeps across.** Plain words: take a path with nothing in its across parts and let it tick. Along, each cell gets a mix of itself and the next one, in shares k·k and m·m, just as a crowd of clocks would. That mix loses some of the square. In a path the lost square isn't gone: it is the square of the across part next door, to the last whole number.

*Shape:* the crowd only knows the point on the chord. The path also knows how long the chord is, and writes that down at right angles. -/
theorem square_lost_by_mix_of_two_cells_equal_square_across [Entries C] [DecidableEq C] (o : Row C) (k m : Int) {v : C × Bool → Int} (nothing_across : ∀ j, v (j, true) = 0) (j : C) :
    let next := onArrows (lineTable o k m) v
    next (j, false) = (k * k) * v (j, false) + (m * m) * v (o.next j, false) ∧
      (k * k + m * m) * ((k * k) * (v (j, false) * v (j, false)) + (m * m) * (v (o.next j, false) * v (o.next j, false))) - next (j, false) * next (j, false) = next (o.next j, true) * next (o.next j, true) := by
  intro next
  have along : next (j, false) = (k * k) * v (j, false) + (m * m) * v (o.next j, false) := by
    rw [show next (j, false) = _ from (line_table_is_the_tick o k m v j).1, nothing_across, nothing_across]; constructive_ring
  have across : next (o.next j, true) = (k * m) * (v (o.next j, false) - v (j, false)) := by
    rw [show next (o.next j, true) = _ from (line_table_is_the_tick o k m v (o.next j)).2, nothing_across, nothing_across, o.there j]; constructive_ring
  refine ⟨along, ?_⟩
  -- one number is an arrow with nothing in its second part
  have lost := square_lost_by_mix_of_two (κ := Bool) (k * k) (m * m) (fun b => if b then 0 else v (j, false)) fun b => if b then 0 else v (o.next j, false)
  unfold dot at lost
  rw [total_two, total_two, total_two, total_two] at lost
  have shown : (k * k + m * m) * ((k * k) * (v (j, false) * v (j, false) + 0 * 0) + (m * m) * (v (o.next j, false) * v (o.next j, false) + 0 * 0)) - (((k * k) * v (j, false) + (m * m) * v (o.next j, false)) * ((k * k) * v (j, false) + (m * m) * v (o.next j, false)) + ((k * k) * 0 + (m * m) * 0) * ((k * k) * 0 + (m * m) * 0)) = (k * k) * (m * m) * ((v (j, false) + -1 * v (o.next j, false)) * (v (j, false) + -1 * v (o.next j, false)) + (0 + -1 * 0) * (0 + -1 * 0)) := lost
  rw [along, across]
  rw [show (k * m) * (v (o.next j, false) - v (j, false)) * ((k * m) * (v (o.next j, false) - v (j, false))) = (k * k) * (m * m) * ((v (j, false) + -1 * v (o.next j, false)) * (v (j, false) + -1 * v (o.next j, false)) + (0 + -1 * 0) * (0 + -1 * 0)) by constructive_ring, ← shown]
  constructive_ring

/-! ## 4. Every single history hides its order -/

/-- One tick on the marks of a dial: go on as before, and add a whole number of gaps. -/
def wholeTick (pull : Int) (w : Reading Unit → Int) : Int := 2 * w .now - w .before + pull * (w (.beside ()) - w .now)

/-- **Every history hides its order,** whichever whole numbers of gaps it pulls by here and there. So what is counted over many histories hides it too. -/
theorem whole_pull_hides_order (here there : Int) (T : Reading Unit → Reading Unit → Int) : wholeTick here (fun i => wholeTick there (T i)) = wholeTick there fun j => wholeTick here fun i => T i j := by
  show 2 * (2 * T .now .now - T .now .before + there * (T .now (.beside ()) - T .now .now)) - (2 * T .before .now - T .before .before + there * (T .before (.beside ()) - T .before .now)) + here * ((2 * T (.beside ()) .now - T (.beside ()) .before + there * (T (.beside ()) (.beside ()) - T (.beside ()) .now)) - (2 * T .now .now - T .now .before + there * (T .now (.beside ()) - T .now .now))) =
    2 * (2 * T .now .now - T .before .now + here * (T (.beside ()) .now - T .now .now)) - (2 * T .now .before - T .before .before + here * (T (.beside ()) .before - T .now .before)) + there * ((2 * T .now (.beside ()) - T .before (.beside ()) + here * (T (.beside ()) (.beside ()) - T .now (.beside ()))) - (2 * T .now .now - T .before .now + here * (T (.beside ()) .now - T .now .now)))
  constructive_ring

/-! ## 5. The average isn't a clock -/

/-- **The average hand needn't say where it goes next.** Plain words: two crowds of clocks with no pull at all. Added up, their hands agree before and agree now. One tick later their sums point opposite ways. So the average can't be a clock of its own. -/
theorem average_hand_does_not_fix_next_average : ∃ before now before' now' : Bool → Bool → Int, (∀ a, dot (before a) (before a) = 25 ∧ dot (now a) (now a) = 25 ∧ dot (before' a) (before' a) = 25 ∧ dot (now' a) (now' a) = 25) ∧
    (∀ part, mix (fun _ => 1) before part = mix (fun _ => 1) before' part ∧ mix (fun _ => 1) now part = mix (fun _ => 1) now' part) ∧
    mix (fun _ => 1) (fun a => goesOn (before a) (now a)) false = 250 ∧ mix (fun _ => 1) (fun a => goesOn (before' a) (now' a)) false = -250 :=
  ⟨fun a part => if part then 0 else if a then -5 else 5, fun a part => if part = a then 5 else 0, fun a part => if part then 0 else if a then -5 else 5, fun a part => if part = a then 0 else 5, by decide, by decide, by decide, by decide⟩

end SineFromWholeSteps
