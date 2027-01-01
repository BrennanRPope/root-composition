/-
  4.1.7.11 The crowd rule, link by link
  =====================================

  Companion: topics/4__gravity/4_1_7__ticks-along-a-path/4_1_7_11__crowd-rule-link-by-link/README.md.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Two houses, each with its clock set to its own town's time. To see if the clocks agree, carry one over. An arrow here and an
  arrow there are compared the same way: each place reads against its own zero, so one of the two is carried along links.

  The rules, proposed and **under review** (docs/AXIOMS.md). Here they are hypotheses:
    Arrow.  A thing has an arrow at each place and moment, read against the zero there. Here: `arrow : P → K`, and `readAgainst`
            says how the reading changes when the zeros do.
    Alike.  Take a thing left alone on a level, and two places at one moment for whoever goes along with it. Carried by any way
            of links from one to the other, its arrow matches the one there. Here: `AlikeAlongLinks`.
    Tick.   Carried along the road that a thing goes, its arrow turns with its own ticks. Here: `TurnsWithTheTicksAlongLinks`.
  Page 4.1.7.8.2 says Alike and Tick without links, as `AllAlikeForWhoRunsAlong` and `TurnsWithTheTicks`. This file shows that on
  a level those are the same rules, read from zeros that fit.

  1. `WayOfLinks`: a way from place to neighbor, and `WayOfLinks.turn`, what it does to an arrow carried back along it.
  2. Any zeros. `carried_arrow_turned_alike_from_any_zeros`: new zeros change nothing that is compared along links. So
     `alike_along_links_unchanged_by_new_zeros` and `tick_along_links_unchanged_by_new_zeros`. Said without links, alike is lost
     by new zeros (`alike_without_links_lost_by_new_zeros`), and zeros alone make any arrows look like any others
     (`arrows_read_as_any_arrows_by_new_zeros`).
  3. A level. `zeros_that_fit_exist_if_and_only_if_level`: zeros can be found from which no link turns, exactly when
     nothing is left over round any loop.
  4. The old wording. `alike_along_links_if_and_only_if_alike_from_zeros_that_fit` and
     `turns_with_ticks_along_links_if_and_only_if_turns_from_zeros_that_fit`: from those zeros the rules are the old ones, so what
     pages 4.1.7.8.2 and 4.1.7.9 prove stands. `stagger_along_links_on_a_level` says one of them, an electron's stripes, for any zeros.

  Plain turns: numbers that commute. A link's turn is the one of page 4.4.29.15, and new zeros act on it as on page 4.4.29.18
  (`ClockSync.relink`). Known mathematics: lattice gauge theory (Weyl 1929, Wilson 1974); part 3 is "flat means pure gauge".
  The proofs along a way are the move intertwine, page 9.2.5.9.
-/
import CausalComposition.Topics.Lean_4_1_7_9__LevelGroundTest
import CausalComposition.Topics.Lean_4_4_29_18__ClockSync

namespace ArrowsAlongLinks

open CircleOp Lean.Grind NumberJobs LevelGroundTest SpeedRuler Moves TicksAlongAPath MostTicksFromArrows ClockSync

/-! ## 1. Ways of links -/

section Ways
variable {P : Type} {near : P → P → Prop} {a b c : P}

/-- **A way of links.** Plain words: start somewhere, step to a neighbor, and go on until you are there. Formal: places p 0, …, p m with p 0 = start, p m = stop and p i a neighbor of p (i + 1) for each i < m. Which places are neighbors is left open (`near`): finitely many points, or any two. *Standard:* a path in a graph. -/
structure WayOfLinks (near : P → P → Prop) (start stop : P) where
  place : Nat → P
  links : Nat
  starts : place 0 = start
  stops : place links = stop
  linked : ∀ i, i < links → near (place i) (place (i + 1))

/-- The shortest way: one link. -/
def WayOfLinks.oneLink (linked : near a b) : WayOfLinks near a b where
  place | 0 => a | _ + 1 => b
  links := 1
  starts := rfl
  stops := rfl
  linked | 0, _ => linked | i + 1, few => absurd (Nat.lt_of_succ_lt_succ few) (Nat.not_lt_zero i)

/-- One row of places, then another: the first `many` from the one, the rest from the other. -/
def placesOneAfterTheOther (many : Nat) (first second : Nat → P) (i : Nat) : P := if i < many then first i else second (i - many)

/-- Up to and with the place where they meet, it is the first row. -/
theorem placesOneAfterTheOther_of_le {many : Nat} {first second : Nat → P} (meet : first many = second 0) {i : Nat} (early : i ≤ many) :
    placesOneAfterTheOther many first second i = first i := by
  unfold placesOneAfterTheOther
  cases Nat.lt_or_eq_of_le early with
  | inl before => rw [ite_eq_left before]
  | inr last => subst last; rw [ite_eq_right (Nat.lt_irrefl i), Nat.sub_self, meet]

/-- From there on it is the second. -/
theorem placesOneAfterTheOther_add (many : Nat) (first second : Nat → P) (i : Nat) : placesOneAfterTheOther many first second (many + i) = second i := by
  unfold placesOneAfterTheOther
  rw [ite_eq_right (Nat.not_lt.2 (Nat.le_add_right many i)), Nat.add_sub_cancel_left]

/-- One way, and then another from where it ends. -/
def WayOfLinks.andThen (first : WayOfLinks near a b) (second : WayOfLinks near b c) : WayOfLinks near a c where
  place := placesOneAfterTheOther first.links first.place second.place
  links := first.links + second.links
  starts := (placesOneAfterTheOther_of_le (first.stops.trans second.starts.symm) (Nat.zero_le _)).trans first.starts
  stops := (placesOneAfterTheOther_add _ _ _ _).trans second.stops
  linked i few := by
    have meet := first.stops.trans second.starts.symm
    cases Nat.lt_or_ge i first.links with
    | inl early => rw [placesOneAfterTheOther_of_le meet (Nat.le_of_lt early), placesOneAfterTheOther_of_le meet early]; exact first.linked i early
    | inr late =>
      obtain ⟨past, rfl⟩ := Nat.exists_eq_add_of_le late
      rw [Nat.add_assoc, placesOneAfterTheOther_add, placesOneAfterTheOther_add]
      exact second.linked past (Nat.lt_of_add_lt_add_left few)

end Ways

section Turns
variable {K P : Type} [CommRing K] {near : P → P → Prop} {a b c : P}

/-- **What a way does to an arrow.** Plain words: carry the arrow at the end of the way back to its start. Each link turns it, and this is all the turns together. Formal: L(p 0, p 1)·L(p 1, p 2)·…·L(p (m−1), p m), where L x y brings an arrow at y to x, as on page 4.4.29.18. *Standard:* parallel transport; round a loop, the holonomy (Wilson 1974). -/
def WayOfLinks.turn (L : P → P → K) (way : WayOfLinks near a b) : K :=
  (Chain.mk (· * ·) 1 ((List.range way.links).map fun i => L (way.place i) (way.place (i + 1)))).aggregate

/-- One link turns as the link does. -/
theorem turn_oneLink (L : P → P → K) (linked : near a b) : (WayOfLinks.oneLink linked).turn L = L a b :=
  Semiring.mul_one _

/-- One way after the other turns by both. -/
theorem turn_andThen (L : P → P → K) (first : WayOfLinks near a b) (second : WayOfLinks near b c) :
    (first.andThen second).turn L = first.turn L * second.turn L := by
  have meet := first.stops.trans second.starts.symm
  have before : (List.range first.links).map (fun i => L ((first.andThen second).place i) ((first.andThen second).place (i + 1)))
      = (List.range first.links).map fun i => L (first.place i) (first.place (i + 1)) :=
    List.map_congr_left fun i member => congr (congrArg L (placesOneAfterTheOther_of_le meet (Nat.le_of_lt (List.mem_range.1 member))))
      (placesOneAfterTheOther_of_le meet (List.mem_range.1 member))
  have after : ((List.range second.links).map (first.links + ·)).map (fun i => L ((first.andThen second).place i) ((first.andThen second).place (i + 1)))
      = (List.range second.links).map fun i => L (second.place i) (second.place (i + 1)) :=
    (List.map_map ..).trans (List.map_congr_left fun i _ => congr (congrArg L (placesOneAfterTheOther_add _ _ _ i)) (placesOneAfterTheOther_add _ _ _ (i + 1)))
  show ((List.range (first.links + second.links)).map _).foldr (· * ·) 1 = _
  rw [List.range_add, List.map_append, before, after]
  exact foldr_append_of_assoc (· * ·) (1 : K) Semiring.mul_assoc Semiring.one_mul _ _

/-- **Alike, along links: the crowd rule, proposed and under review.** Plain words: take two places at one moment for whoever goes along with the thing. Carried by any way of links from the one to the other, its arrow matches the one there, in angle and in size. Formal: turn(way)·arrow(b) = arrow(a) for each a and b at one moment and each way of links from a to b. That the thing is left alone on a level is the rule's premise, and is said beside it (`IsALevel`). -/
def AlikeAlongLinks (near : P → P → Prop) (L : P → P → K) (oneMoment : P → P → Prop) (arrow : P → K) : Prop :=
  ∀ a b, oneMoment a b → ∀ way : WayOfLinks near a b, way.turn L * arrow b = arrow a

/-- **A level,** as the rule means it. Plain words: carried round any loop of links, every arrow comes back as it was. Formal: turn(loop)·arrow = arrow for each loop of links and each arrow. *Standard:* a flat connection without holonomy. -/
def IsALevel (near : P → P → Prop) (L : P → P → K) : Prop :=
  ∀ (place : P) (loop : WayOfLinks near place place) (arrow : K), loop.turn L * arrow = arrow

/-- **Read against other zeros.** Each place turns and sizes its zero anew, at each moment if it likes, and its reading goes with it. The links are then read as `ClockSync.relink`. -/
def readAgainst (zeros : LocalClocks K P) (arrow : P → K) (place : P) : K := zeros.clock place * arrow place

/-- **Link by link is enough.** If the arrows match along each link of a way, they match along the whole way. The ladder with nothing on its second rail. -/
theorem arrows_alike_at_each_link_are_alike_along_way {L : P → P → K} {arrow : P → K} (way : WayOfLinks near a b)
    (each : ∀ i, i < way.links → L (way.place i) (way.place (i + 1)) * arrow (way.place (i + 1)) = arrow (way.place i)) : way.turn L * arrow b = arrow a := by
  have ladder := Moves.yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining (op := (· * ·)) (e := (1 : K))
    (fun i => L (way.place i) (way.place (i + 1))) (fun _ => 1) (fun i => arrow (way.place i)) way.links fun i few => (Semiring.mul_one _).trans (each i few).symm
  have blank : (Chain.mk (· * ·) (1 : K) ((List.range way.links).map fun _ => 1)).aggregate = 1 :=
    Moves.aggregate_property_of_any_operation (· = 1) rfl (fun x y first second => by rw [first, second]; exact Semiring.one_mul 1) _
      fun _ member => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl
  rw [blank, way.starts, way.stops] at ladder
  exact ladder.symm.trans (Semiring.mul_one _)

/-- Where no link turns, no way does. -/
theorem way_turns_nothing_if_no_link_does {L : P → P → K} (no_link_turns : ∀ x y, near x y → L x y = 1) (way : WayOfLinks near a b) : way.turn L = 1 :=
  (Semiring.mul_one _).symm.trans (arrows_alike_at_each_link_are_alike_along_way (arrow := fun _ => 1) way fun i few => by rw [no_link_turns _ _ (way.linked i few)]; exact Semiring.mul_one 1)

/-! ## 2. Any zeros -/

/-- **New zeros and a way.** Only the zeros at its two ends are felt: those in between cancel. The ladder, with the zeros as rungs. -/
theorem way_turned_by_new_zeros_at_its_ends_only (zeros : LocalClocks K P) (L : P → P → K) (way : WayOfLinks near a b) :
    zeros.clock a * way.turn L = way.turn (relink zeros L) * zeros.clock b := by
  have ladder := Moves.yield_start_composed_with_aggregate_equal_aggregate_composed_with_end_by_stepwise_intertwining (op := (· * ·)) (e := (1 : K))
    (fun i => relink zeros L (way.place i) (way.place (i + 1))) (fun i => L (way.place i) (way.place (i + 1))) (fun i => zeros.clock (way.place i)) way.links fun i _ => by
      show _ = zeros.clock _ * L _ _ * zeros.inv _ * zeros.clock _
      rw [Semiring.mul_assoc _ (zeros.inv _), zeros.inv_mul, Semiring.mul_one]
  rw [way.starts, way.stops] at ladder
  exact ladder

/-- **New zeros change nothing that is compared along links.** Plain words: carry the arrow there back to here, and see by how much it is turned against the one here. Everybody finds the same amount, whatever zeros they use. Formal: turn′(way)·arrow′(b) = amount·arrow′(a) exactly when turn(way)·arrow(b) = amount·arrow(a), with ′ for the reading from the other zeros. -/
theorem carried_arrow_turned_alike_from_any_zeros (zeros : LocalClocks K P) (L : P → P → K) (arrow : P → K) (way : WayOfLinks near a b) (amount : K) :
    way.turn (relink zeros L) * readAgainst zeros arrow b = amount * readAgainst zeros arrow a ↔ way.turn L * arrow b = amount * arrow a := by
  unfold readAgainst
  have left : way.turn (relink zeros L) * (zeros.clock b * arrow b) = zeros.clock a * (way.turn L * arrow b) := by
    rw [← Semiring.mul_assoc, ← way_turned_by_new_zeros_at_its_ends_only, Semiring.mul_assoc]
  have right : amount * (zeros.clock a * arrow a) = zeros.clock a * (amount * arrow a) := by constructive_ring
  rw [left, right]
  refine ⟨fun same => ?_, congrArg _⟩
  have undone := congrArg (zeros.inv a * ·) same
  simpa only [← Semiring.mul_assoc, zeros.inv_mul, Semiring.one_mul] using undone

/-- **Alike, from any zeros.** The rule Alike (proposed, under review) holds from one choice of zeros exactly when it holds from every other. -/
theorem alike_along_links_unchanged_by_new_zeros (zeros : LocalClocks K P) (L : P → P → K) (oneMoment : P → P → Prop) (arrow : P → K) :
    AlikeAlongLinks near (relink zeros L) oneMoment (readAgainst zeros arrow) ↔ AlikeAlongLinks near L oneMoment arrow := by
  have each {a b : P} (way : WayOfLinks near a b) := carried_arrow_turned_alike_from_any_zeros zeros L arrow way 1
  simp only [Semiring.one_mul] at each
  exact ⟨fun alike a b together way => (each way).1 (alike a b together way), fun alike a b together way => (each way).2 (alike a b together way)⟩

/-- **Without links, arrows say nothing about one another.** Plain words: let every place choose its zero, and any arrows can be read as any others, such as those of a running thing as those of a thing at rest. (Arrows that can be undone, so none is nought.) -/
theorem arrows_read_as_any_arrows_by_new_zeros {before after undoBefore undoAfter : P → K} (before_undone : ∀ place, undoBefore place * before place = 1)
    (after_undone : ∀ place, undoAfter place * after place = 1) : ∃ zeros : LocalClocks K P, readAgainst zeros before = after := by
  refine ⟨⟨fun place => after place * undoBefore place, fun place => undoAfter place * before place, fun place => ?_⟩, funext fun place => ?_⟩
  · calc _ = undoAfter place * after place * (undoBefore place * before place) := by constructive_ring
      _ = 1 := by rw [before_undone, after_undone]; exact Semiring.mul_one 1
  · show after place * undoBefore place * before place = _
    rw [Semiring.mul_assoc, before_undone, Semiring.mul_one]

/-! ## 3. On a level -/

/-- Every place can be reached from one place, and left for it. -/
structure JoinedThereAndBack (near : P → P → Prop) (base : P) where
  out : ∀ place, WayOfLinks near base place
  back : ∀ place, WayOfLinks near place base

/-- On a level a loop turns nothing. -/
theorem loop_turns_nothing_on_level {L : P → P → K} (level : IsALevel near L) (loop : WayOfLinks near a a) : loop.turn L = 1 :=
  (Semiring.mul_one _).symm.trans (level a loop 1)

/-- **Zeros that fit.** Carry one place's zero to all the others. On a level it makes no difference by which way. -/
def zerosThatFit {L : P → P → K} (level : IsALevel near L) {base : P} (joined : JoinedThereAndBack near base) : LocalClocks K P where
  clock place := (joined.out place).turn L
  inv place := (joined.back place).turn L
  inv_mul place := by rw [← turn_andThen]; exact loop_turns_nothing_on_level level _

/-- From those zeros no link turns: to x, over the link, and back from y is a loop. -/
theorem no_link_turns_from_zeros_that_fit {L : P → P → K} (level : IsALevel near L) {base : P} (joined : JoinedThereAndBack near base) {x y : P} (linked : near x y) :
    relink (zerosThatFit level joined) L x y = 1 := by
  show (joined.out x).turn L * L x y * (joined.back y).turn L = 1
  rw [← turn_oneLink L linked, ← turn_andThen, ← turn_andThen]
  exact loop_turns_nothing_on_level level _

/-- **Zeros that fit are there exactly on a level.** Plain words: a zero can be chosen at every place so that no link turns an arrow, if and only if nothing is left over round any loop. *Known:* a connection is a pure gauge exactly when it has no holonomy. Page 9.2.5.9.2 has the same for one loop, `Moves.closed_places_exist_if_and_only_if_aggregate_is_identity`. -/
theorem zeros_that_fit_exist_if_and_only_if_level {L : P → P → K} {base : P} (joined : JoinedThereAndBack near base) :
    (∃ zeros : LocalClocks K P, ∀ x y, near x y → relink zeros L x y = 1) ↔ IsALevel near L := by
  refine ⟨fun ⟨zeros, no_link_turns⟩ place loop arrow => ?_, fun level => ⟨zerosThatFit level joined, fun _ _ => no_link_turns_from_zeros_that_fit level joined⟩⟩
  have same := (carried_arrow_turned_alike_from_any_zeros zeros L (fun _ => arrow) loop 1).1 (by rw [way_turns_nothing_if_no_link_does no_link_turns])
  exact same.trans (Semiring.one_mul _)

/-- From zeros that fit, carrying does nothing, so arrows are compared outright. -/
theorem carried_arrow_turned_if_and_only_if_turned_from_zeros_that_fit {L : P → P → K} {zeros : LocalClocks K P} (no_link_turns : ∀ x y, near x y → relink zeros L x y = 1)
    (arrow : P → K) (way : WayOfLinks near a b) (amount : K) : way.turn L * arrow b = amount * arrow a ↔ readAgainst zeros arrow b = amount * readAgainst zeros arrow a := by
  rw [← carried_arrow_turned_alike_from_any_zeros zeros, way_turns_nothing_if_no_link_does no_link_turns, Semiring.one_mul]

end Turns

/-! ## 4. The old wording, from zeros that fit -/

section Level
variable {K : Type} [CommRing K] {near : V → V → Prop}

/-- **One moment for whoever goes along** the leg: the step from a to b takes them no time. Formal: leg.x·Δx = q·leg.y·Δy, as in the old wording (page 4.1.7.8.2). -/
def OneMomentFor (q : Fraction) (leg a b : V) : Prop := leg.x * (b.x - a.x) = q * (leg.y * (b.y - a.y))

/-- The way keeps to the road that the thing goes: each of its places is some part of the leg on from the start. -/
def OnTheRoad {a b : V} (leg : V) (way : WayOfLinks near a b) : Prop :=
  ∀ i, i ≤ way.links → ∃ part : Fraction, way.place i = ⟨a.x + part * leg.x, a.y + part * leg.y⟩

/-- **Tick, along links.** Plain words: carried along the road that a thing goes, its arrow turns with its own ticks. It is a companion of the crowd rule and no part of it, and it is under review too. Formal: turn(road)·arrow(event + share·leg) = turn(share·mark(leg))·arrow(event) for each way of links that keeps to the road. It asks for no level. -/
def TurnsWithTheTicksAlongLinks (near : V → V → Prop) (L : V → V → K) (turn : Fraction → K) (mark : V → Fraction) (leg : V) (arrow : V → K) : Prop :=
  ∀ (event : V) (share : Fraction) (road : WayOfLinks near event ⟨event.x + share * leg.x, event.y + share * leg.y⟩), OnTheRoad leg road →
    road.turn L * arrow ⟨event.x + share * leg.x, event.y + share * leg.y⟩ = turn (share * mark leg) * arrow event

/-- **Tick, from any zeros.** -/
theorem tick_along_links_unchanged_by_new_zeros (zeros : LocalClocks K V) (L : V → V → K) (turn : Fraction → K) (mark : V → Fraction) (leg : V) (arrow : V → K) :
    TurnsWithTheTicksAlongLinks near (relink zeros L) turn mark leg (readAgainst zeros arrow) ↔ TurnsWithTheTicksAlongLinks near L turn mark leg arrow :=
  ⟨fun turned event share road on => (carried_arrow_turned_alike_from_any_zeros zeros L arrow road _).1 (turned event share road on),
    fun turned event share road on => (carried_arrow_turned_alike_from_any_zeros zeros L arrow road _).2 (turned event share road on)⟩

/-- **The old wording is lost by new zeros.** Plain words: arrows that all point one way, for a thing at rest. Turn the zero of half the places by half a turn, and they no longer do, though nothing has happened. So said without links the rule goes against each place having a zero of its own. -/
theorem alike_without_links_lost_by_new_zeros (q : Fraction) : ∃ (zeros : LocalClocks Int V) (arrow : V → Int),
    AllAlikeForWhoRunsAlong q tick arrow ∧ ¬ AllAlikeForWhoRunsAlong q tick (readAgainst zeros arrow) := by
  refine ⟨⟨fun event => if event.y = 0 then -1 else 1, fun event => if event.y = 0 then -1 else 1, fun event => ?_⟩, fun _ => 1, fun _ _ _ => rfl, fun alike => ?_⟩
  · by_cases here : event.y = 0
    · rw [ite_eq_left here]; rfl
    · rw [ite_eq_right here]; rfl
  · have same := alike ⟨0, 0⟩ ⟨0, 1⟩ (by show (1 : Fraction) * 0 = q * (0 * 1); constructive_ring)
    revert same; decide

/-- **Alike on a level is the old crowd rule, from zeros that fit.** So what is proved with `AllAlikeForWhoRunsAlong` holds for a thing that keeps Alike (both proposed, under review), once the zeros are set to fit. -/
theorem alike_along_links_if_and_only_if_alike_from_zeros_that_fit {L : V → V → K} {zeros : LocalClocks K V} (no_link_turns : ∀ x y, near x y → relink zeros L x y = 1)
    {base : V} (joined : JoinedThereAndBack near base) (q : Fraction) (leg : V) (arrow : V → K) :
    AlikeAlongLinks near L (OneMomentFor q leg) arrow ↔ AllAlikeForWhoRunsAlong q leg (readAgainst zeros arrow) := by
  have each {a b : V} (way : WayOfLinks near a b) := carried_arrow_turned_if_and_only_if_turned_from_zeros_that_fit no_link_turns arrow way 1
  simp only [Semiring.one_mul] at each
  constructor
  · intro alike event side together
    refine (each ((joined.back event).andThen (joined.out _))).1 (alike _ _ ?_ _)
    show leg.x * (event.x + side.x - event.x) = q * (leg.y * (event.y + side.y - event.y))
    rw [show event.x + side.x - event.x = side.x by constructive_ring, show event.y + side.y - event.y = side.y by constructive_ring]
    exact together
  · intro alike a b together way
    refine (each way).2 ?_
    have same := alike a ⟨b.x - a.x, b.y - a.y⟩ together
    rwa [show (⟨a.x + (b.x - a.x), a.y + (b.y - a.y)⟩ : V) = b from NumberJobs.Pl.ext (by show a.x + (b.x - a.x) = b.x; constructive_ring) (by show a.y + (b.y - a.y) = b.y; constructive_ring)] at same

/-- **Tick on a level is the old one, from zeros that fit.** The road has to be there: some way of links that keeps to it. -/
theorem turns_with_ticks_along_links_if_and_only_if_turns_from_zeros_that_fit {L : V → V → K} {zeros : LocalClocks K V} (no_link_turns : ∀ x y, near x y → relink zeros L x y = 1)
    (turn : Fraction → K) (mark : V → Fraction) (leg : V) (roads : ∀ (event : V) (share : Fraction), ∃ road : WayOfLinks near event ⟨event.x + share * leg.x, event.y + share * leg.y⟩, OnTheRoad leg road)
    (arrow : V → K) : TurnsWithTheTicksAlongLinks near L turn mark leg arrow ↔ TurnsWithTheTicks turn mark leg (readAgainst zeros arrow) :=
  ⟨fun turned event share => have ⟨road, on⟩ := roads event share; (carried_arrow_turned_if_and_only_if_turned_from_zeros_that_fit no_link_turns arrow road _).1 (turned event share road on),
    fun turned event share road _ => (carried_arrow_turned_if_and_only_if_turned_from_zeros_that_fit no_link_turns arrow road _).2 (turned event share)⟩

/-- **An electron's stripes, for any zeros.** Plain words: on a level, step aside at one moment of one's own and carry the arrow back. It is behind by q·y/n ticks for each step, by any way of links and from any zeros. So this is something that can be measured. It rests on Alike and on Tick, both proposed and under review, and is `LevelGroundTest.crowd_read_along_space` read from zeros that fit. -/
theorem stagger_along_links_on_a_level {L : V → V → K} (level : IsALevel near L) {base : V} (joined : JoinedThereAndBack near base)
    {q c : Fraction} (light : q * (c * c) = 1) {turn : Fraction → K} {mark : V → Fraction} {leg : V} {ticks : Nat} (whole : WholeTicks c leg ticks)
    (same : SameForEveryObserver q c mark) (adds : AddsAtRest (· + ·) 0 mark) (one : mark tick = 1)
    (roads : ∀ (event : V) (share : Fraction), ∃ road : WayOfLinks near event ⟨event.x + share * leg.x, event.y + share * leg.y⟩, OnTheRoad leg road)
    {arrow : V → K} (alike : AlikeAlongLinks near L (OneMomentFor q leg) arrow) (turned : TurnsWithTheTicksAlongLinks near L turn mark leg arrow)
    (moment place aside : Fraction) (way : WayOfLinks near ⟨moment, place⟩ ⟨moment, place + aside⟩) :
    way.turn L * arrow ⟨moment, place + aside⟩ = turn (-(aside * (q * (leg.y / ticks)))) * arrow ⟨moment, place⟩ :=
  have no_link_turns := fun _ _ linked => no_link_turns_from_zeros_that_fit level joined linked
  (carried_arrow_turned_if_and_only_if_turned_from_zeros_that_fit no_link_turns arrow way _).2
    (crowd_read_along_space light whole same adds one ((alike_along_links_if_and_only_if_alike_from_zeros_that_fit no_link_turns joined q leg arrow).1 alike)
      ((turns_with_ticks_along_links_if_and_only_if_turns_from_zeros_that_fit no_link_turns turn mark leg roads arrow).1 turned) moment place aside)

end Level
end ArrowsAlongLinks
