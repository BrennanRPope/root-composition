/-
  5.1.1.1 If links tick by the clocks' rules, their rule is forced
  ================================================================

  Companion: topics/5__fields/5_1_1__electromagnetism/5_1_1_1__links-that-tick/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  **An if-then.** That links tick by the clocks' rules is adopted nowhere. Here it is a hypothesis, `TicksByTheClocksRules`, in five parts.

  A grid with any finite number of directions. Places along a direction are numbers of a commutative ring C: the whole numbers for the endless grid, `Fin n` for one wrapped round after n steps. A link runs from a point to the next in one direction, and reads a number of a commutative ring R (an abelian lattice gauge field).
  1. `link_ticks_by_the_clocks_rules_if_and_only_if_pulled_toward_ways_round`: an update has the five exactly when next = 2·now − before + strength · (the pull toward the ways round). It needs three points round or more (1 + 1 ≠ 0 in C), and two conditions on R that whole numbers and fractions have (section 8). `strength_of_link_tick_is_unique`: with two directions the strength can be read off.
  2. Its pieces. `link_goes_on_as_it_went_and_adds_pull` (own motion). `pullOf_add` (no rest, and the hidden order makes the pull add; no condition on neighbors or on the grid's size). `unchanged_by_new_zeros_if_and_only_if_reads_only_what_is_left_over` (own zero; any R). `every_side_of_every_link_has_the_same_weight` (no special direction).
  3. `tick_with_rest_of_half_a_round_has_the_clocks_rules_and_is_no_link_tick`: where a turn forgets its rounds and half a round is a reading, a rest of half a round slips through.
     `link_tick_pulled_by_clocks_keeps_own_zero`, `even_turn_stays_for_links_alone_and_is_pulled_back_by_clocks`: that a link reads links alone is a condition too, in the form of the update. Let the clocks in, and own zero lets a weight through.
  4. What follows, for any C and R. `count_at_point_kept_by_link_tick` (Gauss), and `count_at_point_unchanged_by_pushes_of_squares`: bent pushes keep it too. `squares_kept_by_link_tick`. `left_over_round_square_ticks_as_a_clock` (the wave equation of the field strength).
  5. `links_in_time_leave_nothing_to_choose`, `count_through_time_kept`: with links in time, zeros may be chosen anew at every tick.
  6. `new_zeros_of_a_link_are_own_zeros_of_arrows_at_its_ends`: a link's new zeros are an arrow's own zeros, as on page 4.4.29.18.

  Known: the tick is the source-free lattice Maxwell equation in temporal gauge (Yee 1966), and 2, 4, 5 and 6 are standard. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_4_1_7_6__NetIsKept
import CausalComposition.Topics.Lean_3_3_3_4_21__HiddenOrderGivesThePull
import CausalComposition.Topics.Lean_4_4_29_18__ClockSync

namespace LinksThatTick

open CircleOp Lean.Grind
open EvenHere (Entries)
open NetIsKept (total total_cons total_congr total_add total_eq_zero total_perm)
open HiddenOrderGivesThePull (HidesItsOrder)

set_option linter.unusedSectionVars false

/-! ## Sums over a list, for any commutative ring -/

section Sums
variable {A B R : Type} [CommRing R]

theorem total_mul (c : R) (f : A → R) : ∀ list : List A, (total list fun a => c * f a) = c * total list f
  | [] => by show (0 : R) = c * 0; constructive_ring
  | a :: list => by rw [total_cons, total_cons, total_mul c f list]; constructive_ring

theorem total_comm (f : A → B → R) (second : List B) : ∀ first : List A, (total first fun a => total second (f a)) = total second fun b => total first fun a => f a b
  | [] => (total_eq_zero fun _ _ => rfl).symm
  | a :: first => by rw [total_cons, total_comm f second first, ← total_add]; rfl

/-- What is nought but at one entry adds up to what stands there. -/
theorem total_eq_of_forall_ne [Entries A] [DecidableEq A] {f : A → R} (place : A) (zero_elsewhere : ∀ a, a ≠ place → f a = 0) : total Entries.list f = f place := by
  have go : ∀ {list : List A}, list.Nodup → (place ∈ list → total list f = f place) ∧ (place ∉ list → total list f = 0) := fun {list} => by
    induction list with
    | nil => intro _; exact ⟨(fun h => by cases h), fun _ => rfl⟩
    | cons a list known =>
      intro once
      have ⟨new, once⟩ := List.nodup_cons.1 once
      refine ⟨fun member => ?_, fun away => ?_⟩
      · by_cases here : a = place
        · subst here; rw [total_cons, (known once).2 new]; constructive_ring
        · have member := (List.mem_cons.1 member).resolve_left fun e => here e.symm
          rw [total_cons, (known once).1 member, zero_elsewhere a here]; constructive_ring
      · have ⟨here, away⟩ := not_or.1 fun h => away (List.mem_cons.2 h)
        rw [total_cons, (known once).2 away, zero_elsewhere a fun e => here e.symm]; constructive_ring
  exact (go Entries.once).1 (Entries.all place)

/-- Going through the entries in another order gives the same sum. -/
theorem total_comp [Entries A] {rename back : A → A} (undone : ∀ a, back (rename a) = a) (moved_back : ∀ a, rename (back a) = a) (f : A → R) :
    (total Entries.list fun a => f (rename a)) = total Entries.list f := by
  have same : ((Entries.list : List A).map rename).Perm Entries.list := OutsideTheFuture.same_members_perm
    (List.pairwise_map.2 (List.Pairwise.imp (fun apart same => apart ((undone _).symm.trans ((congrArg back same).trans (undone _)))) Entries.once)) Entries.once
    fun a => ⟨fun _ => Entries.all a, fun _ => List.mem_map.2 ⟨back a, Entries.all _, moved_back a⟩⟩
  exact (show (total Entries.list fun a => f (rename a)) = total ((Entries.list : List A).map rename) f by unfold total; rw [List.map_map]; rfl).trans (total_perm same f)

/-- What changes sign when its two places trade adds up to nought over all pairs. -/
theorem total_total_eq_zero_of_antisymm {f : A → A → R} (turns_over : ∀ a b, f a b = -f b a) (zero_with_itself : ∀ a, f a a = 0) : ∀ list : List A, (total list fun a => total list (f a)) = 0
  | [] => rfl
  | a :: list => by
    have rest := total_total_eq_zero_of_antisymm turns_over zero_with_itself list
    have both : total list (f a) + (total list fun b => f b a) = 0 := by rw [← total_add]; exact total_eq_zero fun b _ => by rw [turns_over a b]; constructive_ring
    have split : (total list fun b => total (a :: list) (f b)) = (total list fun b => f b a) + total list fun b => total list (f b) := total_add ..
    rw [total_cons, total_cons, zero_with_itself, split, rest]
    calc _ = total list (f a) + total list fun b => f b a := by constructive_ring
      _ = 0 := both

end Sums

/-! ## 1. The grid, its links and their zeros -/

section Grid
variable {C D R : Type} [CommRing C] [CommRing R] [DecidableEq D]

/-- One step in one direction, and none in the others. -/
def unitStep (direction other : D) : C := if other = direction then 1 else 0

/-- The next point in a direction. -/
def forward (point : D → C) (direction : D) : D → C := fun other => point other + unitStep direction other

/-- The point before, in a direction. -/
def backward (point : D → C) (direction : D) : D → C := fun other => point other - unitStep direction other

/-- **A link,** by the point where it starts and its direction. It runs to the next point that way. -/
abbrev Link (D C : Type) := (D → C) × D

theorem backward_forward (point : D → C) (i : D) : backward (forward point i) i = point := funext fun k => by show point k + unitStep i k - unitStep i k = _; constructive_ring
theorem forward_backward (point : D → C) (i : D) : forward (backward point i) i = point := funext fun k => by show point k - unitStep i k + unitStep i k = _; constructive_ring
theorem forward_comm (point : D → C) (i j : D) : forward (forward point i) j = forward (forward point j) i := funext fun k => by show point k + unitStep i k + unitStep j k = point k + unitStep j k + unitStep i k; constructive_ring
theorem forward_backward_comm (point : D → C) (i j : D) : forward (backward point j) i = backward (forward point i) j := funext fun k => by show point k - unitStep j k + unitStep i k = point k + unitStep i k - unitStep j k; constructive_ring

/-- **New zeros, seen on a link.** Plain words: how far the zero where it ends is ahead of the zero where it starts. Formally: zero(x + i) − zero(x). *Standard:* a gauge transformation (a discrete gradient). -/
def zeroGap (zero : (D → C) → R) (link : Link D C) : R := zero (forward link.1 link.2) - zero link.1

/-- **The way round a link, by one side.** Plain words: step across, go along the far link, and step back. Formally, for the link from x to x + i and the direction j: A(x, j) + A(x + j, i) − A(x + i, j) by the one side, −A(x − j, j) + A(x − j, i) + A(x − j + i, j) by the other. *Standard:* a staple. -/
def wayRound (reading : Link D C → R) (link : Link D C) (across : D) : Bool → R
  | true => reading (link.1, across) + reading (forward link.1 across, link.2) - reading (forward link.1 link.2, across)
  | false => -reading (backward link.1 across, across) + reading (backward link.1 across, link.2) + reading (forward (backward link.1 across) link.2, across)

/-- **What is left over** round one small square: the way round it, less the link itself. Formally: wayRound − A(link). *Standard:* the plaquette's curvature. -/
def leftOver (reading : Link D C → R) (link : Link D C) (across : D) (side : Bool) : R := wayRound reading link across side - reading link

/-- **The pull toward the ways round.** Plain words: a clock is pulled toward what its neighbors show. A link is pulled toward what the ways round it read. Formally: Σⱼ, over both sides, wayRound − A(link); the link's own direction adds nothing. *Standard:* minus the curl of the curl. -/
def pullTowardWaysRound [Entries D] (reading : Link D C → R) (link : Link D C) : R :=
  total Entries.list fun across => leftOver reading link across true + leftOver reading link across false

theorem leftOver_self (reading : Link D C → R) (link : Link D C) : ∀ side, leftOver reading link link.2 side = 0
  | true => by show reading (link.1, link.2) + reading (forward link.1 link.2, link.2) - reading (forward link.1 link.2, link.2) - reading link = 0; constructive_ring
  | false => by
    show -reading (backward link.1 link.2, link.2) + reading (backward link.1 link.2, link.2) + reading (forward (backward link.1 link.2) link.2, link.2) - reading link = 0
    rw [forward_backward]; constructive_ring

/-- New zeros change nothing that is left over. -/
theorem leftOver_add_zeroGap (zero : (D → C) → R) (reading : Link D C → R) (link : Link D C) (across : D) : ∀ side, leftOver (fun other => reading other + zeroGap zero other) link across side = leftOver reading link across side
  | true => by
    simp only [leftOver, wayRound, zeroGap]; rw [forward_comm link.1 across link.2]; constructive_ring
  | false => by
    simp only [leftOver, wayRound, zeroGap]; rw [forward_comm (backward link.1 across) link.2 across, forward_backward]; constructive_ring

theorem pullTowardWaysRound_add_zeroGap [Entries D] (zero : (D → C) → R) (reading : Link D C → R) (link : Link D C) : pullTowardWaysRound (fun other => reading other + zeroGap zero other) link = pullTowardWaysRound reading link :=
  total_congr fun across _ => by rw [leftOver_add_zeroGap, leftOver_add_zeroGap]

/-! ## 2. The conditions -/

variable (update : R → (Link D C → R) → Link D C → R)

/-- **Own zero.** Plain words: let every point choose a new zero, once for all ticks, and the update says the same thing. Formally: U(b + gap z, A + gap z) = gap z + U(b, A), for every z. -/
def KeepsOwnZero : Prop := ∀ (zero : (D → C) → R) before now link, update (before + zeroGap zero link) (fun other => now other + zeroGap zero other) link = zeroGap zero link + update before now link

/-- **Own motion.** Plain words: if the zeros drift steadily, the update follows along. It is a second demand, no choice of zeros once for all. At one link the drift can be any number, so the value before enters only with a minus sign. Formally: U(b − gap v, A) = gap v + U(b, A), for every v. -/
def KeepsOwnMotion : Prop := ∀ (drift : (D → C) → R) before now link, update (before - zeroGap drift link) now link = zeroGap drift link + update before now link

/-- A link's update as a rule on what it reads: its own value before (`none`), and what each link shows now. -/
def readsOf (link : Link D C) (reads : Option (Link D C) → R) : R := update (reads none) (fun other => reads (some other)) link

/-- **A hidden order,** said of links. Plain words: use a link's update here and far away on one shared table, and nobody can tell which end ticked first. Formally: `HidesItsOrder` of 3.3.3.4.21, for each link. -/
def EachLinkHidesItsOrder : Prop := ∀ link, HidesItsOrder (readsOf update link)

/-- Two readings agree on a link and on every link that shares a small square with it. -/
def AgreeNear (first second : Link D C → R) (link : Link D C) : Prop :=
  first link = second link ∧ ∀ across, across ≠ link.2 →
    (first (link.1, across) = second (link.1, across) ∧ first (forward link.1 across, link.2) = second (forward link.1 across, link.2) ∧ first (forward link.1 link.2, across) = second (forward link.1 link.2, across)) ∧
    (first (backward link.1 across, across) = second (backward link.1 across, across) ∧ first (backward link.1 across, link.2) = second (backward link.1 across, link.2) ∧ first (forward (backward link.1 across) link.2, across) = second (forward (backward link.1 across) link.2, across))

/-- **Neighbors only.** Plain words: a link reads itself and the links that share a small square with it. This leaves out larger loops, and loops that go round the whole grid. Formally: readings that agree near the link give the same update. -/
def ReadsOnlyNearLinks : Prop := ∀ before first second link, AgreeNear first second link → update before first link = update before second link

/-- A point moved along with the grid. -/
def shiftPoint (shift point : D → C) : D → C := fun other => point other + shift other

/-- A link moved along with the grid. -/
def shiftLink (shift : D → C) (link : Link D C) : Link D C := (shiftPoint shift link.1, link.2)

/-- Two directions traded. -/
def swapDirection (first second direction : D) : D := if direction = first then second else if direction = second then first else direction

/-- A point with two directions of the grid traded. -/
def swapPoint (first second : D) (point : D → C) : D → C := fun other => point (swapDirection first second other)

/-- A link with two directions of the grid traded. -/
def swapLink (first second : D) (link : Link D C) : Link D C := (swapPoint first second link.1, swapDirection first second link.2)

/-- A point seen in a mirror across one direction. -/
def mirrorPoint (direction : D) (point : D → C) : D → C := fun other => if other = direction then -point other else point other

/-- A link seen in a mirror. One that runs in the mirror's own direction is turned round, so it starts where it ended. -/
def mirrorLink (direction : D) (link : Link D C) : Link D C := (if link.2 = direction then backward (mirrorPoint direction link.1) direction else mirrorPoint direction link.1, link.2)

/-- A value read on a link in the mirror: with the other sign if the link is turned round. -/
def mirrorValue (direction : D) (link : Link D C) (value : R) : R := if link.2 = direction then -value else value

theorem shiftPoint_forward (shift point : D → C) (i : D) : shiftPoint shift (forward point i) = forward (shiftPoint shift point) i := funext fun k => by
  show point k + unitStep i k + shift k = point k + shift k + unitStep i k; constructive_ring
theorem shiftPoint_backward (shift point : D → C) (i : D) : shiftPoint shift (backward point i) = backward (shiftPoint shift point) i := funext fun k => by
  show point k - unitStep i k + shift k = point k + shift k - unitStep i k; constructive_ring

theorem swapDirection_swapDirection (first second direction : D) : swapDirection first second (swapDirection first second direction) = direction := by
  unfold swapDirection
  by_cases one : direction = first
  · rw [ite_eq_left one]
    by_cases same : second = first
    · rw [ite_eq_left same, same, one]
    · rw [ite_eq_right same, ite_eq_left rfl, one]
  · rw [ite_eq_right one]
    by_cases two : direction = second
    · rw [ite_eq_left two, ite_eq_left rfl, two]
    · rw [ite_eq_right two, ite_eq_right one, ite_eq_right two]

theorem swapDirection_eq_iff {first second a b : D} : swapDirection first second a = b ↔ a = swapDirection first second b :=
  ⟨fun h => by rw [← h, swapDirection_swapDirection], fun h => by rw [h, swapDirection_swapDirection]⟩

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] (same : p ↔ q) (a b : R) : (if p then a else b) = if q then a else b := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left (same.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun holds => h (same.2 holds)]

theorem unitStep_swapDirection (first second i k : D) : (unitStep i (swapDirection first second k) : C) = unitStep (swapDirection first second i) k := ite_iff swapDirection_eq_iff 1 0
theorem swapPoint_forward (first second : D) (point : D → C) (i : D) : swapPoint first second (forward point i) = forward (swapPoint first second point) (swapDirection first second i) := funext fun k => by
  show point _ + unitStep i _ = point _ + unitStep _ k; rw [unitStep_swapDirection]
theorem swapPoint_backward (first second : D) (point : D → C) (i : D) : swapPoint first second (backward point i) = backward (swapPoint first second point) (swapDirection first second i) := funext fun k => by
  show point _ - unitStep i _ = point _ - unitStep _ k; rw [unitStep_swapDirection]

theorem mirrorPoint_forward_self (point : D → C) (i : D) : mirrorPoint i (forward point i) = backward (mirrorPoint i point) i := funext fun k => by
  show (if k = i then -(point k + if k = i then 1 else 0) else point k + if k = i then 1 else 0) = (if k = i then -point k else point k) - if k = i then 1 else 0
  by_cases h : k = i
  · simp only [ite_eq_left h]; constructive_ring
  · simp only [ite_eq_right h]; constructive_ring
theorem mirrorPoint_backward_self (point : D → C) (i : D) : mirrorPoint i (backward point i) = forward (mirrorPoint i point) i := funext fun k => by
  show (if k = i then -(point k - if k = i then 1 else 0) else point k - if k = i then 1 else 0) = (if k = i then -point k else point k) + if k = i then 1 else 0
  by_cases h : k = i
  · simp only [ite_eq_left h]; constructive_ring
  · simp only [ite_eq_right h]; constructive_ring
theorem mirrorPoint_forward (point : D → C) {i direction : D} (apart : i ≠ direction) : mirrorPoint direction (forward point i) = forward (mirrorPoint direction point) i := funext fun k => by
  show (if k = direction then -(point k + if k = i then 1 else 0) else point k + if k = i then 1 else 0) = (if k = direction then -point k else point k) + if k = i then 1 else 0
  by_cases h : k = direction
  · have off : ¬ k = i := fun same => apart (same.symm.trans h)
    simp only [ite_eq_left h, ite_eq_right off]; constructive_ring
  · simp only [ite_eq_right h]
theorem mirrorPoint_backward (point : D → C) {i direction : D} (apart : i ≠ direction) : mirrorPoint direction (backward point i) = backward (mirrorPoint direction point) i := funext fun k => by
  show (if k = direction then -(point k - if k = i then 1 else 0) else point k - if k = i then 1 else 0) = (if k = direction then -point k else point k) - if k = i then 1 else 0
  by_cases h : k = direction
  · have off : ¬ k = i := fun same => apart (same.symm.trans h)
    simp only [ite_eq_left h, ite_eq_right off]; constructive_ring
  · simp only [ite_eq_right h]

theorem leftOver_shiftLink (shift : D → C) (now : Link D C → R) (link : Link D C) (across : D) : ∀ side, leftOver (fun other => now (shiftLink shift other)) link across side = leftOver now (shiftLink shift link) across side
  | true => by simp only [leftOver, wayRound, shiftLink, shiftPoint_forward]
  | false => by simp only [leftOver, wayRound, shiftLink, shiftPoint_forward, shiftPoint_backward]

theorem leftOver_swapLink (first second : D) (now : Link D C → R) (link : Link D C) (across : D) : ∀ side, leftOver (fun other => now (swapLink first second other)) link across side = leftOver now (swapLink first second link) (swapDirection first second across) side
  | true => by simp only [leftOver, wayRound, swapLink, swapPoint_forward]
  | false => by simp only [leftOver, wayRound, swapLink, swapPoint_forward, swapPoint_backward]

/-- In a mirror, the two sides of a link together read what they read, with the other sign if the link is turned round. -/
theorem leftOver_mirrorLink (direction : D) (now : Link D C → R) (link : Link D C) (across : D) :
    leftOver (fun other => mirrorValue direction other (now (mirrorLink direction other))) link across true + leftOver (fun other => mirrorValue direction other (now (mirrorLink direction other))) link across false
      = mirrorValue direction link (leftOver now (mirrorLink direction link) across true + leftOver now (mirrorLink direction link) across false) := by
  obtain ⟨point, along⟩ := link
  by_cases itself : across = along
  · subst itself
    have one := leftOver_self (fun other => mirrorValue direction other (now (mirrorLink direction other))) (point, across)
    have two := leftOver_self now (mirrorLink direction (point, across))
    simp only [mirrorLink] at one two ⊢
    rw [one, one, two, two]; unfold mirrorValue
    by_cases h : across = direction
    · simp only [ite_eq_left h]; constructive_ring
    · simp only [ite_eq_right h]
  · by_cases turned : along = direction
    · subst turned
      simp only [leftOver, wayRound, mirrorLink, mirrorValue, ite_true, ite_eq_right itself, mirrorPoint_forward_self, mirrorPoint_forward _ itself, mirrorPoint_backward _ itself, forward_backward]
      rw [show backward (forward (mirrorPoint along point) across) along = forward (backward (mirrorPoint along point) along) across from (forward_backward_comm _ _ _).symm,
        show backward (backward (mirrorPoint along point) across) along = backward (backward (mirrorPoint along point) along) across from funext fun k => by show _ - _ - _ = _ - _ - _; constructive_ring,
        show forward (backward (backward (mirrorPoint along point) along) across) along = backward (mirrorPoint along point) across from by rw [forward_backward_comm, forward_backward]]
      constructive_ring
    · by_cases faced : across = direction
      · subst faced
        simp only [leftOver, wayRound, mirrorLink, mirrorValue, ite_true, ite_eq_right turned, mirrorPoint_forward_self, mirrorPoint_backward_self, mirrorPoint_forward _ turned, backward_forward]
        rw [show backward (forward (forward (mirrorPoint across point) across) along) across = forward (mirrorPoint across point) along from by rw [← forward_backward_comm, backward_forward], forward_backward_comm]
        constructive_ring
      · simp only [leftOver, wayRound, mirrorLink, mirrorValue, ite_eq_right turned, ite_eq_right faced, mirrorPoint_forward _ turned, mirrorPoint_forward _ faced, mirrorPoint_backward _ faced]

/-- **No special place or direction.** Plain words: move the grid along, trade two directions, or look in a mirror, and the update says the same thing. Formally: U commutes with shifts, swaps of two directions and reflections, where a link that a mirror turns round is read with the other sign. -/
structure LooksAlikeFromEverywhere : Prop where
  shift : ∀ shift before now link, update before (fun other => now (shiftLink shift other)) link = update before now (shiftLink shift link)
  trade : ∀ first second before now link, update before (fun other => now (swapLink first second other)) link = update before now (swapLink first second link)
  mirror : ∀ direction before now link, update (mirrorValue direction link before) (fun other => mirrorValue direction other (now (mirrorLink direction other))) link = mirrorValue direction link (update before now (mirrorLink direction link))

/-- **Links tick by the clocks' rules.** A hypothesis, adopted nowhere: the conditions of core result 2.11 said of links, and the grid looking alike from everywhere. -/
structure TicksByTheClocksRules : Prop where
  own_zero : KeepsOwnZero update
  own_motion : KeepsOwnMotion update
  hidden_order : EachLinkHidesItsOrder update
  near_links : ReadsOnlyNearLinks update
  alike : LooksAlikeFromEverywhere update

/-! ## 3. Goes on as it went, and a pull that new zeros don't change -/

/-- What an update does besides letting a link go on as it went. -/
def pullOf (now : Link D C → R) (link : Link D C) : R := update 0 now link - 2 * now link

variable {update}

/-- At one link, new zeros can make any gap. -/
theorem exists_zeroGap_eq [DecidableEq C] (one_ne_zero : (1 : C) ≠ 0) (link : Link D C) (value : R) : ∃ zero : (D → C) → R, zeroGap zero link = value := by
  refine ⟨fun point => if point link.2 = link.1 link.2 + 1 then value else 0, ?_⟩
  have ahead : forward link.1 link.2 link.2 = link.1 link.2 + 1 := congrArg (link.1 link.2 + ·) (ite_eq_left rfl)
  have here : ¬ link.1 link.2 = link.1 link.2 + 1 := fun same => one_ne_zero (by
    calc (1 : C) = (link.1 link.2 + 1) - link.1 link.2 := by constructive_ring
      _ = link.1 link.2 - link.1 link.2 := by rw [← same]
      _ = 0 := by constructive_ring)
  show (if _ then value else 0) - (if _ then value else 0) = value
  rw [ite_eq_left ahead, ite_eq_right here]; constructive_ring

/-- **Going on as it went is own motion.** Plain words: an update with its own motion lets the link go on as it went, and adds a pull read from what the links show now. Formally: U(b, A) = 2·A(link) − b + P(A). -/
theorem link_goes_on_as_it_went_and_adds_pull [DecidableEq C] (one_ne_zero : (1 : C) ≠ 0) (motion : KeepsOwnMotion update) (before : R) (now : Link D C → R) (link : Link D C) :
    update before now link = 2 * now link - before + pullOf update now link := by
  have ⟨drift, gap⟩ := exists_zeroGap_eq one_ne_zero link before
  have h := motion drift before now link
  rw [gap, show before - before = (0 : R) by constructive_ring] at h
  unfold pullOf; rw [h]; constructive_ring

/-- New zeros change no pull. -/
theorem pullOf_add_zeroGap [DecidableEq C] (one_ne_zero : (1 : C) ≠ 0) (motion : KeepsOwnMotion update) (own_zero : KeepsOwnZero update) (zero : (D → C) → R) (now : Link D C → R) (link : Link D C) :
    pullOf update (fun other => now other + zeroGap zero other) link = pullOf update now link := by
  have h := own_zero zero 0 now link
  rw [link_goes_on_as_it_went_and_adds_pull one_ne_zero motion, link_goes_on_as_it_went_and_adds_pull one_ne_zero motion 0 now] at h
  calc pullOf update (fun other => now other + zeroGap zero other) link
      = (2 * (now link + zeroGap zero link) - (0 + zeroGap zero link) + pullOf update (fun other => now other + zeroGap zero other) link) - 2 * now link - zeroGap zero link := by constructive_ring
    _ = (zeroGap zero link + (2 * now link - 0 + pullOf update now link)) - 2 * now link - zeroGap zero link := by rw [h]
    _ = _ := by constructive_ring

/-- **No half round.** Plain words: no reading but nought is its own reverse. Formally: a + a = 0 only for a = 0 (no element of order two). Turns that remember their rounds have it, and turns with an odd number of steps to the round. -/
def NoHalfRound (R : Type) [CommRing R] : Prop := ∀ value : R, value + value = 0 → value = 0

/-! ## 4. No rest, and the hidden order makes the pull add -/

variable (no_half_round : NoHalfRound R)

include no_half_round in
/-- **No rest.** Plain words: read from its other end a link turns over, and a rest wouldn't. Formally: P(0) = −P(0), so 2·P(0) = 0, and P(0) = 0. -/
theorem pullOf_zero (alike : LooksAlikeFromEverywhere update) (link : Link D C) : pullOf update (fun _ => 0) link = 0 := by
  have quiet : update 0 (fun _ => 0) link = 0 := by
    refine no_half_round _ ?_
    have back : shiftLink (fun other => (mirrorLink link.2 link).1 other - link.1 other) link = mirrorLink link.2 link :=
      Prod.ext (funext fun other => by show link.1 other + ((mirrorLink link.2 link).1 other - link.1 other) = _; constructive_ring) rfl
    have turned := alike.mirror link.2 0 (fun _ => 0) link
    have moved := alike.shift (fun other => (mirrorLink link.2 link).1 other - link.1 other) 0 (fun _ => 0) link
    have nought : ∀ other : Link D C, mirrorValue link.2 other (0 : R) = 0 := fun other => by
      unfold mirrorValue; by_cases h : other.2 = link.2
      · rw [ite_eq_left h]; constructive_ring
      · rw [ite_eq_right h]
    simp only [nought] at turned
    rw [back] at moved
    rw [← moved, show mirrorValue link.2 link (update 0 (fun _ => 0) link) = -update 0 (fun _ => 0) link from ite_eq_left rfl] at turned
    calc update 0 (fun _ => 0) link + update 0 (fun _ => 0) link = update 0 (fun _ => 0) link + -update 0 (fun _ => 0) link := congrArg _ turned
      _ = 0 := by constructive_ring
  show update 0 (fun _ => 0) link - 2 * 0 = 0; rw [quiet]; constructive_ring

include no_half_round in
/-- **The hidden order makes the pull add.** Plain words: tie what this link reads to far links that read the same thing alike, by a mere choice of zeros. Then the two orders of ticking agree only if doubling a reading and taking another off does the same to the pull. Shape: the flat sheet of 3.3.3.4.24, over all the links at once. Formally: P(A + B) = P(A) + P(B). It asks nothing of neighbors, and nothing of the grid's size but that a step leads elsewhere. -/
theorem pullOf_add [DecidableEq C] (one_ne_zero : (1 : C) ≠ 0) (own_zero : KeepsOwnZero update) (motion : KeepsOwnMotion update) (hidden : EachLinkHidesItsOrder update) (alike : LooksAlikeFromEverywhere update)
    (first second : Link D C → R) (link : Link D C) : pullOf update (fun other => first other + second other) link = pullOf update first link + pullOf update second link := by
  -- the whole rule on what is shown now, twice the link and the pull
  let whole (shown : Link D C → R) : R := 2 * shown link + pullOf update shown link
  have form (before : R) (shown : Link D C → R) : update before shown link = -before + whole shown := by rw [link_goes_on_as_it_went_and_adds_pull one_ne_zero motion]; show 2 * shown link - before + pullOf update shown link = -before + (2 * shown link + pullOf update shown link); constructive_ring
  have nothing : whole (fun _ => 0) = 0 := by show 2 * 0 + pullOf update (fun _ => 0) link = 0; rw [pullOf_zero no_half_round alike]; constructive_ring
  have ⟨step, gap⟩ := exists_zeroGap_eq one_ne_zero link (1 : R)
  have even (value : R) : whole (fun other => value * zeroGap step other) = 2 * value := by
    have h := pullOf_add_zeroGap one_ne_zero motion own_zero (fun point => value * step point) (fun _ => 0) link
    rw [pullOf_zero no_half_round alike, show (fun other : Link D C => 0 + zeroGap (fun point => value * step point) other) = fun other => value * zeroGap step other from
      funext fun other => by show 0 + (value * step _ - value * step _) = value * (step _ - step _); constructive_ring] at h
    show 2 * (value * zeroGap step link) + pullOf update _ link = _
    rw [h, gap]; constructive_ring
  -- the one table of the proof
  have carried (shown before : Link D C → R) : whole (fun other => 2 * shown other - before other) = whole (fun other => 2 * shown other) - whole before := by
    have table (before : Link D C → R) : whole (fun far => 2 * shown far - before far) = whole (fun near => whole fun far => shown far * zeroGap step near) - whole before := by
      have h := hidden link fun near far => match near, far with
        | none, none => 0
        | none, some far => before far
        | some near, none => whole fun far => shown far * zeroGap step near
        | some near, some far => shown far * zeroGap step near
      simp only [readsOf, form, even] at h
      rw [show (fun near : Link D C => -(whole fun far => shown far * zeroGap step near) + whole fun far => shown far * zeroGap step near) = fun _ => 0 from funext fun _ => by constructive_ring, nothing,
        show (fun far : Link D C => -before far + 2 * shown far) = fun far => 2 * shown far - before far from funext fun _ => by constructive_ring] at h
      generalize whole (fun far => 2 * shown far - before far) = p at *
      generalize whole (fun near => whole fun far => shown far * zeroGap step near) = q at *
      generalize whole before = r at *
      calc p = -(-0 + q) + p + q := by constructive_ring
        _ = -(-0 + r) + 0 + q := by rw [h]
        _ = q - r := by constructive_ring
    have still := table fun _ => 0
    rw [nothing, show (fun far : Link D C => 2 * shown far - 0) = fun far => 2 * shown far from funext fun _ => by constructive_ring] at still
    rw [table before, still]; constructive_ring
  have turned (shown : Link D C → R) : whole (fun other => -shown other) = -whole shown := by
    have h := carried (fun _ => 0) shown
    rw [show (fun other : Link D C => 2 * 0 - shown other) = fun other => -shown other from funext fun _ => by constructive_ring, show (fun _ : Link D C => 2 * (0 : R)) = fun _ => 0 from funext fun _ => by constructive_ring, nothing] at h
    rw [h]; constructive_ring
  have twice (shown : Link D C → R) : whole (fun other => 2 * shown other) = 2 * whole shown := by
    have h := carried shown shown
    rw [show (fun other : Link D C => 2 * shown other - shown other) = shown from funext fun _ => by constructive_ring] at h
    calc _ = (whole (fun other => 2 * shown other) - whole shown) + whole shown := by constructive_ring
      _ = whole shown + whole shown := by rw [← h]
      _ = _ := by constructive_ring
  have both : 2 * whole (fun other => first other + second other) = 2 * whole first + 2 * whole second := by
    have h := carried first fun other => -(2 * second other)
    rw [turned fun other => 2 * second other, twice, twice] at h
    rw [← twice fun other => first other + second other, show (fun other : Link D C => 2 * (first other + second other)) = fun other => 2 * first other - -(2 * second other) from funext fun _ => by constructive_ring, h]; constructive_ring
  have adds : whole (fun other => first other + second other) - (whole first + whole second) = 0 := no_half_round _ (by
    calc _ = 2 * whole (fun other => first other + second other) - (2 * whole first + 2 * whole second) := by constructive_ring
      _ = 0 := by rw [both]; constructive_ring)
  calc pullOf update (fun other => first other + second other) link
      = (whole (fun other => first other + second other) - (whole first + whole second)) + pullOf update first link + pullOf update second link := by
        show _ = ((2 * (first link + second link) + pullOf update (fun other => first other + second other) link) - ((2 * first link + pullOf update first link) + (2 * second link + pullOf update second link))) + _ + _; constructive_ring
    _ = _ := by rw [adds]; constructive_ring

/-! ## 5. What new zeros leave is what is left over -/

theorem forward_apply_self (point : D → C) (i : D) : forward point i i = point i + 1 := congrArg (point i + ·) (ite_eq_left rfl)
theorem forward_apply_of_ne (point : D → C) {i other : D} (apart : other ≠ i) : forward point i other = point other := by
  show point other + (if other = i then 1 else 0) = _; rw [ite_eq_right apart]; constructive_ring
theorem backward_apply_self (point : D → C) (i : D) : backward point i i = point i + -1 := by
  show point i - (if i = i then 1 else 0) = _; rw [ite_eq_left rfl]; constructive_ring
theorem backward_apply_of_ne (point : D → C) {i other : D} (apart : other ≠ i) : backward point i other = point other := by
  show point other - (if other = i then 1 else 0) = _; rw [ite_eq_right apart]; constructive_ring

section Apart
variable (two_ne_zero : (1 : C) + 1 ≠ 0)
include two_ne_zero

theorem ne_add_one (place : C) : place ≠ place + 1 := fun same => two_ne_zero (by
  have one : (1 : C) = 0 := by
    calc (1 : C) = (place + 1) - place := by constructive_ring
      _ = place - place := by rw [← same]
      _ = 0 := by constructive_ring
  rw [one]; constructive_ring)
theorem ne_add_neg_one (place : C) : place ≠ place + -1 := fun same => two_ne_zero (by
  have one : (1 : C) = 0 := by
    calc (1 : C) = place - (place + -1) := by constructive_ring
      _ = place - place := by rw [← same]
      _ = 0 := by constructive_ring
  rw [one]; constructive_ring)
theorem add_one_ne_add_neg_one (place : C) : place + 1 ≠ place + -1 := fun same => two_ne_zero (by
  calc (1 : C) + 1 = (place + 1) - (place + -1) := by constructive_ring
    _ = (place + 1) - (place + 1) := by rw [← same]
    _ = 0 := by constructive_ring)
end Apart

variable [DecidableEq C]

/-- The two sides of a link, as steps across it. -/
def sideStep : Bool → C
  | true => 1
  | false => -1

/-- **One reading on a far side and none elsewhere near.** A value on the links beside this one, one step to the one side, and nought on the other links. -/
def onFarSide (link : Link D C) (across : D) (side : Bool) (value : R) (other : Link D C) : R :=
  if other.2 = link.2 ∧ across ≠ link.2 ∧ other.1 across = link.1 across + sideStep side then value else 0

/-- Everything left over, put on the far sides. -/
def onFarSides [Entries D] (left : D → Bool → R) (link other : Link D C) : R :=
  total Entries.list fun across => onFarSide link across true (left across true) other + onFarSide link across false (left across false) other

section Eval
variable [Entries D] (two_ne_zero : (1 : C) + 1 ≠ 0)
include two_ne_zero

theorem onFarSide_eq_zero_of_level {link other : Link D C} {across : D} (level : other.1 across = link.1 across) (value : R) : ∀ side, onFarSide link across side value other = 0
  | true => ite_eq_right fun ⟨_, _, there⟩ => ne_add_one two_ne_zero _ (level.symm.trans there)
  | false => ite_eq_right fun ⟨_, _, there⟩ => ne_add_neg_one two_ne_zero _ (level.symm.trans there)

theorem onFarSides_self (left : D → Bool → R) (link : Link D C) : onFarSides left link link = 0 :=
  total_eq_zero fun across _ => by rw [onFarSide_eq_zero_of_level two_ne_zero rfl, onFarSide_eq_zero_of_level two_ne_zero rfl]; constructive_ring

omit two_ne_zero [DecidableEq C] in
theorem onFarSides_eq_zero_of_ne [DecidableEq C] (left : D → Bool → R) {link other : Link D C} (apart : other.2 ≠ link.2) : onFarSides left link other = 0 :=
  total_eq_zero fun across _ => by rw [show onFarSide link across true (left across true) other = 0 from ite_eq_right fun h => apart h.1, show onFarSide link across false (left across false) other = 0 from ite_eq_right fun h => apart h.1]; constructive_ring

theorem onFarSides_eq_onFarSide_add (left : D → Bool → R) (link : Link D C) {point : D → C} {across : D} (level : ∀ other, other ≠ across → point other = link.1 other) :
    onFarSides left link (point, link.2) = onFarSide link across true (left across true) (point, link.2) + onFarSide link across false (left across false) (point, link.2) :=
  total_eq_of_forall_ne across fun other apart => by rw [onFarSide_eq_zero_of_level two_ne_zero (level other apart), onFarSide_eq_zero_of_level two_ne_zero (level other apart)]; constructive_ring

theorem onFarSides_forward (left : D → Bool → R) (link : Link D C) {across : D} (apart : across ≠ link.2) : onFarSides left link (forward link.1 across, link.2) = left across true := by
  rw [onFarSides_eq_onFarSide_add two_ne_zero left link fun other away => forward_apply_of_ne link.1 away,
    show onFarSide link across true (left across true) (forward link.1 across, link.2) = left across true from ite_eq_left ⟨rfl, apart, forward_apply_self ..⟩,
    show onFarSide link across false (left across false) (forward link.1 across, link.2) = 0 from ite_eq_right fun ⟨_, _, there⟩ => add_one_ne_add_neg_one two_ne_zero _ ((forward_apply_self link.1 across).symm.trans there)]
  constructive_ring

theorem onFarSides_backward (left : D → Bool → R) (link : Link D C) {across : D} (apart : across ≠ link.2) : onFarSides left link (backward link.1 across, link.2) = left across false := by
  rw [onFarSides_eq_onFarSide_add two_ne_zero left link fun other away => backward_apply_of_ne link.1 away,
    show onFarSide link across true (left across true) (backward link.1 across, link.2) = 0 from ite_eq_right fun ⟨_, _, there⟩ => add_one_ne_add_neg_one two_ne_zero _ (there.symm.trans (backward_apply_self link.1 across)),
    show onFarSide link across false (left across false) (backward link.1 across, link.2) = left across false from ite_eq_left ⟨rfl, apart, backward_apply_self ..⟩]
  constructive_ring
end Eval

/-- Where a link's zeros are walked from: its start, or its end for points one step along. -/
def walkBase (link : Link D C) (point : D → C) : D → C := if point link.2 = link.1 link.2 + 1 then forward link.1 link.2 else link.1

/-- What one step across adds to the zero. -/
def walkStep (reading : Link D C → R) (link : Link D C) (point : D → C) (across : D) : R :=
  if across = link.2 then 0 else if point across = link.1 across + 1 then -reading (walkBase link point, across)
    else if point across = link.1 across + -1 then reading (backward (walkBase link point) across, across) else 0

/-- **Zeros that empty a link and its side links.** Walk out from where the link starts, first along it and then across, and take off what the links on the way read. -/
def walkZero [Entries D] (reading : Link D C → R) (link : Link D C) (point : D → C) : R :=
  (if point link.2 = link.1 link.2 + 1 then -reading link else 0) + total Entries.list (walkStep reading link point)

section Walk
variable [Entries D] (two_ne_zero : (1 : C) + 1 ≠ 0) (reading : Link D C → R) (link : Link D C)
include two_ne_zero

theorem walkStep_eq_zero_of_level {point : D → C} {across : D} (level : point across = link.1 across) : walkStep reading link point across = 0 := by
  unfold walkStep; rw [level, ite_eq_right (ne_add_one two_ne_zero _), ite_eq_right (ne_add_neg_one two_ne_zero _)]
  by_cases same : across = link.2
  · exact ite_eq_left same
  · exact ite_eq_right same

theorem walkZero_eq_add_walkStep {point : D → C} {across : D} (level : ∀ other, other ≠ link.2 → other ≠ across → point other = link.1 other) :
    walkZero reading link point = (if point link.2 = link.1 link.2 + 1 then -reading link else 0) + walkStep reading link point across :=
  congrArg _ (total_eq_of_forall_ne across fun other away => by
    by_cases same : other = link.2
    · exact ite_eq_left same
    · exact walkStep_eq_zero_of_level two_ne_zero reading link (level other same away))

theorem walkZero_eq_zero : walkZero reading link link.1 = 0 := by
  rw [walkZero_eq_add_walkStep two_ne_zero reading link (across := link.2) fun _ _ _ => rfl, walkStep_eq_zero_of_level two_ne_zero reading link rfl, ite_eq_right (ne_add_one two_ne_zero _)]; constructive_ring

theorem walkZero_forward_self : walkZero reading link (forward link.1 link.2) = -reading link := by
  rw [walkZero_eq_add_walkStep two_ne_zero reading link (across := link.2) fun _ away _ => forward_apply_of_ne link.1 away, show walkStep reading link (forward link.1 link.2) link.2 = 0 from ite_eq_left rfl, ite_eq_left (forward_apply_self ..)]; constructive_ring

variable {across : D} (apart : across ≠ link.2)
include apart

theorem walkZero_forward : walkZero reading link (forward link.1 across) = -reading (link.1, across) := by
  have level : ¬ forward link.1 across link.2 = link.1 link.2 + 1 := by rw [forward_apply_of_ne link.1 apart.symm]; exact ne_add_one two_ne_zero _
  rw [walkZero_eq_add_walkStep two_ne_zero reading link (across := across) fun _ _ away => forward_apply_of_ne link.1 away, ite_eq_right level]
  unfold walkStep walkBase; rw [ite_eq_right apart, ite_eq_left (forward_apply_self ..), ite_eq_right level]; constructive_ring

theorem walkZero_backward : walkZero reading link (backward link.1 across) = reading (backward link.1 across, across) := by
  have level : ¬ backward link.1 across link.2 = link.1 link.2 + 1 := by rw [backward_apply_of_ne link.1 apart.symm]; exact ne_add_one two_ne_zero _
  have side : ¬ backward link.1 across across = link.1 across + 1 := by rw [backward_apply_self]; exact fun same => add_one_ne_add_neg_one two_ne_zero _ same.symm
  rw [walkZero_eq_add_walkStep two_ne_zero reading link (across := across) fun _ _ away => backward_apply_of_ne link.1 away, ite_eq_right level]
  unfold walkStep walkBase; rw [ite_eq_right apart, ite_eq_right side, ite_eq_left (backward_apply_self ..), ite_eq_right level]; constructive_ring

theorem walkZero_forward_forward : walkZero reading link (forward (forward link.1 across) link.2) = -reading link - reading (forward link.1 link.2, across) := by
  have along : forward (forward link.1 across) link.2 link.2 = link.1 link.2 + 1 := by rw [forward_apply_self, forward_apply_of_ne link.1 apart.symm]
  have side : forward (forward link.1 across) link.2 across = link.1 across + 1 := by rw [forward_apply_of_ne _ apart, forward_apply_self]
  rw [walkZero_eq_add_walkStep two_ne_zero reading link (across := across) fun _ off away => (forward_apply_of_ne _ off).trans (forward_apply_of_ne _ away), ite_eq_left along]
  unfold walkStep walkBase; rw [ite_eq_right apart, ite_eq_left side, ite_eq_left along]; constructive_ring

theorem walkZero_backward_forward : walkZero reading link (forward (backward link.1 across) link.2) = -reading link + reading (forward (backward link.1 across) link.2, across) := by
  have along : forward (backward link.1 across) link.2 link.2 = link.1 link.2 + 1 := by rw [forward_apply_self, backward_apply_of_ne link.1 apart.symm]
  have side : forward (backward link.1 across) link.2 across = link.1 across + -1 := by rw [forward_apply_of_ne _ apart, backward_apply_self]
  have other_side : ¬ forward (backward link.1 across) link.2 across = link.1 across + 1 := by rw [side]; exact fun same => add_one_ne_add_neg_one two_ne_zero _ same.symm
  rw [walkZero_eq_add_walkStep two_ne_zero reading link (across := across) fun _ off away => (forward_apply_of_ne _ off).trans (backward_apply_of_ne _ away), ite_eq_left along]
  unfold walkStep walkBase; rw [ite_eq_right apart, ite_eq_right other_side, ite_eq_left side, ite_eq_left along, forward_backward_comm]
end Walk

/-- **Zeros can be chosen that leave only what is left over.** -/
theorem agreeNear_onFarSides [Entries D] (two_ne_zero : (1 : C) + 1 ≠ 0) (reading : Link D C → R) (link : Link D C) :
    AgreeNear (fun other => reading other + zeroGap (walkZero reading link) other) (onFarSides (leftOver reading link) link) link := by
  have start := walkZero_eq_zero two_ne_zero reading link
  have stop := walkZero_forward_self two_ne_zero reading link
  refine ⟨?_, fun across apart => ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · rw [onFarSides_self two_ne_zero]; show reading link + (walkZero reading link _ - walkZero reading link _) = 0
    rw [start, stop]; constructive_ring
  · rw [onFarSides_eq_zero_of_ne _ (by exact apart)]; show reading _ + (walkZero reading link _ - walkZero reading link _) = 0
    rw [start, walkZero_forward two_ne_zero reading link apart]; constructive_ring
  · rw [onFarSides_forward two_ne_zero _ link apart]; show reading _ + (walkZero reading link _ - walkZero reading link _) = reading _ + reading _ - reading _ - reading link
    rw [walkZero_forward_forward two_ne_zero reading link apart, walkZero_forward two_ne_zero reading link apart]; constructive_ring
  · rw [onFarSides_eq_zero_of_ne _ (by exact apart)]; show reading _ + (walkZero reading link (forward (forward link.1 link.2) across) - walkZero reading link _) = 0
    rw [forward_comm, walkZero_forward_forward two_ne_zero reading link apart, stop]; constructive_ring
  · rw [onFarSides_eq_zero_of_ne _ (by exact apart)]; show reading _ + (walkZero reading link (forward (backward link.1 across) across) - walkZero reading link _) = 0
    rw [forward_backward, start, walkZero_backward two_ne_zero reading link apart]; constructive_ring
  · rw [onFarSides_backward two_ne_zero _ link apart]; show reading _ + (walkZero reading link _ - walkZero reading link _) = -reading _ + reading _ + reading _ - reading link
    rw [walkZero_backward_forward two_ne_zero reading link apart, walkZero_backward two_ne_zero reading link apart]; constructive_ring
  · rw [onFarSides_eq_zero_of_ne _ (by exact apart)]; show reading _ + (walkZero reading link (forward (forward (backward link.1 across) link.2) across) - walkZero reading link _) = 0
    rw [forward_comm, forward_backward, stop, walkZero_backward_forward two_ne_zero reading link apart]; constructive_ring

/-- Leftovers can be anything, each by itself. -/
theorem leftOver_onFarSides [Entries D] (two_ne_zero : (1 : C) + 1 ≠ 0) (left : D → Bool → R) (link : Link D C) {across : D} (apart : across ≠ link.2) : ∀ side, leftOver (onFarSides left link) link across side = left across side
  | true => by
    show onFarSides left link _ + onFarSides left link _ - onFarSides left link _ - onFarSides left link link = _
    rw [onFarSides_forward two_ne_zero _ link apart, onFarSides_self two_ne_zero, onFarSides_eq_zero_of_ne (other := (link.1, across)) _ apart, onFarSides_eq_zero_of_ne (other := (forward link.1 link.2, across)) _ apart]; constructive_ring
  | false => by
    show -onFarSides left link _ + onFarSides left link _ + onFarSides left link _ - onFarSides left link link = _
    rw [onFarSides_backward two_ne_zero _ link apart, onFarSides_self two_ne_zero, onFarSides_eq_zero_of_ne (other := (backward link.1 across, across)) _ apart, onFarSides_eq_zero_of_ne (other := (forward (backward link.1 across) link.2, across)) _ apart]; constructive_ring

/-- **Only what is left over survives new zeros.** Plain words: anything read from a link and its neighbors stays the same under every choice of zeros exactly when it depends only on what is left over round the small squares at the link. Shape: walk out from the link, and set each zero so that the links walked on read nought. What can't be made nought is what is left over. Any number of directions, any commutative ring of readings, rule straight or bent. *Standard:* a gauge-invariant local function is a function of the field strength (a Poincaré lemma for the squares at one link). -/
theorem unchanged_by_new_zeros_if_and_only_if_reads_only_what_is_left_over [Entries D] (two_ne_zero : (1 : C) + 1 ≠ 0) {B : Type} (read : (Link D C → R) → B) (link : Link D C)
    (near : ∀ first second, AgreeNear first second link → read first = read second) :
    (∀ (zero : (D → C) → R) reading, read (fun other => reading other + zeroGap zero other) = read reading) ↔
      ∀ first second, (∀ across, across ≠ link.2 → ∀ side, leftOver first link across side = leftOver second link across side) → read first = read second := by
  constructor
  · intro unchanged first second same
    have all : leftOver first link = leftOver second link := funext fun across => funext fun side => by
      by_cases itself : across = link.2
      · rw [itself, leftOver_self, leftOver_self]
      · exact same across itself side
    rw [← unchanged (walkZero first link) first, near _ _ (agreeNear_onFarSides two_ne_zero first link), all, ← near _ _ (agreeNear_onFarSides two_ne_zero second link), unchanged]
  · exact fun only zero reading => only _ _ fun across _ side => leftOver_add_zeroGap zero reading link across side

/-! ## 6. One number -/

/-- **Adding is scaling.** Plain words: a map that adds is a multiplication by one number. Formally: h(a + b) = h(a) + h(b) for all a, b gives h(a) = h(1)·a. Whole numbers and fractions have it (section 8). Of the real numbers it can't be had without more, such as continuity. -/
def AddingScales (R : Type) [CommRing R] : Prop := ∀ map : R → R, (∀ a b, map (a + b) = map a + map b) → ∀ a, map a = map 1 * a

/-- How much one step left over, on one side, adds to the pull. -/
def sideWeight (update : R → (Link D C → R) → Link D C → R) (link : Link D C) (across : D) (side : Bool) : R := pullOf update (onFarSide link across side 1) link

theorem eq_of_add_right_eq {a b c : C} (same : a + c = b + c) : a = b := by
  calc a = (a + c) - c := by constructive_ring
    _ = (b + c) - c := by rw [same]
    _ = b := by constructive_ring

theorem eq_of_neg_eq {a b : C} (same : -a = -b) : a = b := by
  calc a = -(-a) := by constructive_ring
    _ = -(-b) := by rw [same]
    _ = b := by constructive_ring

section Alike
variable (alike : LooksAlikeFromEverywhere update)
include alike

theorem pullOf_shiftLink (shift : D → C) (now : Link D C → R) (link : Link D C) : pullOf update (fun other => now (shiftLink shift other)) link = pullOf update now (shiftLink shift link) := by
  unfold pullOf; rw [alike.shift]

theorem pullOf_swapLink (first second : D) (now : Link D C → R) (link : Link D C) : pullOf update (fun other => now (swapLink first second other)) link = pullOf update now (swapLink first second link) := by
  unfold pullOf; rw [alike.trade]

theorem pullOf_mirrorLink {direction : D} {link : Link D C} (not_turned : link.2 ≠ direction) (now : Link D C → R) :
    pullOf update (fun other => mirrorValue direction other (now (mirrorLink direction other))) link = pullOf update now (mirrorLink direction link) := by
  have keeps (value : R) : mirrorValue direction link value = value := ite_eq_right not_turned
  have h := alike.mirror direction 0 now link
  rw [keeps, keeps] at h
  unfold pullOf; rw [h]; exact congrArg (fun value => _ - 2 * value) (keeps _)

/-- Every weight is the weight at the grid's own zero point. -/
theorem sideWeight_eq_sideWeight_zero (link : Link D C) (across : D) (side : Bool) : sideWeight update link across side = sideWeight update ((fun _ => 0), link.2) across side := by
  have place : shiftLink link.1 ((fun _ => 0), link.2) = link := Prod.ext (funext fun other => by show (0 : C) + link.1 other = _; constructive_ring) rfl
  have h := pullOf_shiftLink alike link.1 (onFarSide link across side 1) ((fun _ => 0), link.2)
  rw [place] at h
  unfold sideWeight; rw [← h]
  refine congrArg (fun now => pullOf update now _) (funext fun other => ite_iff ?_ _ _)
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun there => ?_, fun there => ?_⟩
  · have there : other.1 across + link.1 across = link.1 across + sideStep side := there
    exact eq_of_add_right_eq (c := link.1 across) (there.trans (by show _ = (0 : C) + sideStep side + link.1 across; constructive_ring))
  · have there : other.1 across = 0 + sideStep side := there
    show other.1 across + link.1 across = _; rw [there]; constructive_ring

/-- Both sides weigh the same. -/
theorem sideWeight_false_eq_true {direction across : D} (apart : across ≠ direction) : sideWeight update ((fun _ => 0), direction) across false = sideWeight (C := C) update ((fun _ => 0), direction) across true := by
  have h := pullOf_mirrorLink alike (direction := across) (link := ((fun _ => (0 : C)), direction)) apart.symm (onFarSide ((fun _ => 0), direction) across true 1)
  have place : mirrorLink across ((fun _ => (0 : C)), direction) = ((fun _ => 0), direction) := Prod.ext (by
    show (if direction = across then _ else _) = _
    rw [ite_eq_right apart.symm]; exact funext fun other => by
      show (if other = across then -(0 : C) else 0) = 0
      by_cases here : other = across
      · rw [ite_eq_left here]; constructive_ring
      · exact ite_eq_right here) rfl
  rw [place] at h
  unfold sideWeight; rw [← h]
  refine congrArg (fun now => pullOf update now _) (funext fun other => ?_)
  by_cases along : other.2 = direction
  · have off : other.2 ≠ across := fun same => apart (same.symm.trans along)
    have keeps (value : R) : mirrorValue across other value = value := ite_eq_right off
    rw [keeps]
    refine ite_iff ?_ _ _
    have seen : (mirrorLink across other).1 across = -other.1 across := by
      show (if other.2 = across then _ else mirrorPoint across other.1) across = _
      rw [ite_eq_right off]; exact ite_eq_left rfl
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun there => ?_, fun there => ?_⟩
    · have there : other.1 across = 0 + -1 := there
      rw [seen, there]; show -((0 : C) + -1) = 0 + 1; constructive_ring
    · rw [seen] at there
      exact eq_of_neg_eq (there.trans (by show (0 : C) + 1 = -(0 + -1); constructive_ring))
  · rw [show onFarSide ((fun _ => 0), direction) across true (1 : R) (mirrorLink across other) = 0 from ite_eq_right fun h => along h.1, show onFarSide ((fun _ => 0), direction) across false (1 : R) other = 0 from ite_eq_right fun h => along h.1]
    unfold mirrorValue; by_cases h : other.2 = across
    · rw [ite_eq_left h]; constructive_ring
    · rw [ite_eq_right h]

/-- Trading two directions trades the weights. -/
theorem sideWeight_swapDirection (first second direction across : D) (side : Bool) : sideWeight update ((fun _ => 0), swapDirection first second direction) (swapDirection first second across) side = sideWeight (C := C) update ((fun _ => 0), direction) across side := by
  have h := pullOf_swapLink alike first second (onFarSide ((fun _ => (0 : C)), direction) across side 1) ((fun _ => 0), swapDirection first second direction)
  have place : swapLink first second ((fun _ => (0 : C)), swapDirection first second direction) = ((fun _ => 0), direction) := Prod.ext rfl (swapDirection_swapDirection ..)
  rw [place] at h
  unfold sideWeight; rw [← h]
  refine congrArg (fun now => pullOf update now _) (funext fun other => ite_iff ?_ _ _)
  refine and_congr swapDirection_eq_iff.symm (and_congr ?_ Iff.rfl)
  exact not_congr ⟨fun same => by rw [← swapDirection_swapDirection first second across, same, swapDirection_swapDirection], fun same => by rw [same]⟩

/-- **All weights are one.** -/
theorem every_side_of_every_link_has_the_same_weight {link other : Link D C} {across other_across : D} (apart : across ≠ link.2) (other_apart : other_across ≠ other.2) (side other_side : Bool) :
    sideWeight update link across side = sideWeight update other other_across other_side := by
  have to_true (i : D) {j : D} (apart : j ≠ i) : ∀ side, sideWeight update ((fun _ => 0), i) j side = sideWeight (C := C) update ((fun _ => 0), i) j true
    | true => rfl
    | false => sideWeight_false_eq_true alike apart
  rw [sideWeight_eq_sideWeight_zero alike, sideWeight_eq_sideWeight_zero alike other, to_true _ apart, to_true _ other_apart,
    ← sideWeight_swapDirection alike link.2 other.2 link.2 across, show swapDirection link.2 other.2 link.2 = other.2 from ite_eq_left rfl]
  have off : swapDirection link.2 other.2 across ≠ other.2 := fun same => apart ((swapDirection_eq_iff.1 same).trans (swapDirection_eq_iff.2 (ite_eq_left rfl).symm))
  rw [← sideWeight_swapDirection alike (swapDirection link.2 other.2 across) other_across other.2 (swapDirection link.2 other.2 across),
    show swapDirection (swapDirection link.2 other.2 across) other_across (swapDirection link.2 other.2 across) = other_across from ite_eq_left rfl,
    show swapDirection (swapDirection link.2 other.2 across) other_across other.2 = other.2 from (ite_eq_right off.symm).trans (ite_eq_right other_apart.symm)]
end Alike

/-- Either there are two directions, and here they are, or all directions are one. -/
theorem exists_ne_or_forall_eq [Entries D] : (∃ along across : D, across ≠ along) ∨ ∀ along across : D, across = along := by
  have once := Entries.once (A := D)
  have all := Entries.all (A := D)
  revert once all
  cases (Entries.list : List D) with
  | nil => exact fun _ all => .inr fun along => absurd (all along) List.not_mem_nil
  | cons a rest => cases rest with
    | nil => exact fun _ all => .inr fun along across => (List.mem_singleton.1 (all across)).trans (List.mem_singleton.1 (all along)).symm
    | cons b rest => exact fun once _ => .inl ⟨b, a, fun same => (List.nodup_cons.1 once).1 (same ▸ List.mem_cons_self ..)⟩

theorem total_eq_of_adds {A B : Type} {pull : (B → R) → R} (nothing : pull (fun _ => 0) = 0) (adds : ∀ first second, pull (fun other => first other + second other) = pull first + pull second) (part : A → B → R) :
    ∀ list : List A, pull (fun other => total list fun a => part a other) = total list fun a => pull (part a)
  | [] => nothing
  | a :: list => (adds (part a) fun other => total list fun a => part a other).trans (congrArg _ (total_eq_of_adds nothing adds part list))

/-- **The pull is one number times what is left over round the squares.** -/
theorem pull_is_one_number_times_what_is_left_over [Entries D] (two_ne_zero : (1 : C) + 1 ≠ 0) (no_half_round : NoHalfRound R) (adding_scales : AddingScales R) (rules : TicksByTheClocksRules update) :
    ∃ strength : R, ∀ now link, pullOf update now link = strength * pullTowardWaysRound now link := by
  have one_ne_zero : (1 : C) ≠ 0 := fun one => two_ne_zero (by rw [one]; constructive_ring)
  have nothing := pullOf_zero no_half_round rules.alike
  have adds := pullOf_add no_half_round one_ne_zero rules.own_zero rules.own_motion rules.hidden_order rules.alike
  have near (now : Link D C → R) (link : Link D C) : pullOf update now link = pullOf update (onFarSides (leftOver now link) link) link := by
    have same := agreeNear_onFarSides two_ne_zero now link
    rw [← pullOf_add_zeroGap one_ne_zero rules.own_motion rules.own_zero (walkZero now link)]
    unfold pullOf; rw [same.1, rules.near_links 0 _ _ link same]
  have scaled (link : Link D C) (across : D) (side : Bool) (value : R) : pullOf update (onFarSide link across side value) link = sideWeight update link across side * value :=
    adding_scales (fun value => pullOf update (onFarSide link across side value) link) (fun a b => by
      rw [← adds]; refine congrArg (fun now => pullOf update now link) (funext fun other => ?_)
      unfold onFarSide
      by_cases h : other.2 = link.2 ∧ across ≠ link.2 ∧ other.1 across = link.1 across + sideStep side
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; constructive_ring) value
  have weighed (now : Link D C → R) (link : Link D C) : pullOf update now link = total Entries.list fun across => sideWeight update link across true * leftOver now link across true + sideWeight update link across false * leftOver now link across false := by
    rw [near]
    refine (total_eq_of_adds (pull := fun now => pullOf update now link) (nothing link) (fun first second => adds first second link) _ _).trans (total_congr fun across _ => ?_)
    show pullOf update (fun other => onFarSide link across true _ other + onFarSide link across false _ other) link = _
    rw [adds, scaled, scaled]
  have one_number (strength : R) (weights : ∀ (link : Link D C) across side, across ≠ link.2 → sideWeight update link across side = strength) (now : Link D C → R) (link : Link D C) : pullOf update now link = strength * pullTowardWaysRound now link := by
    rw [weighed]; unfold pullTowardWaysRound; rw [← total_mul]
    refine total_congr fun across _ => ?_
    by_cases itself : across = link.2
    · rw [itself, leftOver_self, leftOver_self]; constructive_ring
    · rw [weights link across true itself, weights link across false itself]; constructive_ring
  cases exists_ne_or_forall_eq (D := D) with
  | inl two =>
    have ⟨along, across, apart⟩ := two
    exact ⟨sideWeight update ((fun _ => 0), along) across true, one_number _ fun link other side away => every_side_of_every_link_has_the_same_weight rules.alike away apart side true⟩
  | inr one => exact ⟨0, one_number _ fun link across _ away => absurd (one link.2 across) away⟩

/-! ## 7. The other way round: this tick has all five -/

/-- **The tick of the links.** Plain words: go on as you went, and be pulled toward the ways round. Formally: next = 2·now − before + strength · pull. *Standard:* the source-free lattice Maxwell equation in temporal gauge (leapfrog, Yee). -/
def linkTick [Entries D] (strength before : R) (now : Link D C → R) (link : Link D C) : R := 2 * now link - before + strength * pullTowardWaysRound now link

/-- A rule built from single reads by adding and scaling. -/
inductive BuiltFromReads {ι : Type} : ((ι → R) → R) → Prop
  | nothing : BuiltFromReads fun _ => 0
  | read (place : ι) : BuiltFromReads fun reads => reads place
  | add {first second : (ι → R) → R} : BuiltFromReads first → BuiltFromReads second → BuiltFromReads fun reads => first reads + second reads
  | times (factor : R) {rule : (ι → R) → R} : BuiltFromReads rule → BuiltFromReads fun reads => factor * rule reads

namespace BuiltFromReads
variable {ι : Type} {rule other : (ι → R) → R}

theorem map_add (built : BuiltFromReads rule) (first second : ι → R) : rule (fun place => first place + second place) = rule first + rule second := by
  induction built with
  | nothing => show (0 : R) = 0 + 0; constructive_ring
  | read => rfl
  | add _ _ one two => simp only [one, two]; constructive_ring
  | times factor _ known => simp only [known]; constructive_ring

theorem map_mul (built : BuiltFromReads rule) (factor : R) (reads : ι → R) : rule (fun place => factor * reads place) = factor * rule reads := by
  induction built with
  | nothing => show (0 : R) = factor * 0; constructive_ring
  | read => rfl
  | add _ _ one two => simp only [one, two]; constructive_ring
  | times _ _ known => simp only [known]; constructive_ring

theorem map_zero (built : BuiltFromReads rule) : rule (fun _ => 0) = 0 := by
  have h := built.map_mul 0 fun _ => 0
  rw [show (fun _ : ι => (0 : R) * 0) = fun _ => 0 from funext fun _ => by constructive_ring] at h
  rw [h]; constructive_ring

theorem comp_comm (built : BuiltFromReads rule) (other_built : BuiltFromReads other) (table : ι → ι → R) : rule (fun far => other fun near => table near far) = other fun near => rule fun far => table near far := by
  induction built with
  | nothing => exact other_built.map_zero.symm
  | read => rfl
  | add _ _ one two => simp only [one, two]; exact (other_built.map_add _ _).symm
  | times factor _ known => simp only [known]; exact (other_built.map_mul factor _).symm

theorem sub (one : BuiltFromReads rule) (two : BuiltFromReads other) : BuiltFromReads fun reads => rule reads - other reads := by
  rw [show (fun reads => rule reads - other reads) = fun reads => rule reads + -1 * other reads from funext fun _ => by constructive_ring]
  exact one.add (two.times _)

theorem total {A : Type} {part : A → (ι → R) → R} (each : ∀ a, BuiltFromReads (part a)) : ∀ list : List A, BuiltFromReads fun reads => NetIsKept.total list fun a => part a reads
  | [] => nothing
  | a :: list => (each a).add (total each list)
end BuiltFromReads

section TickHasThem
variable [Entries D] {strength rest : R}

theorem builtFromReads_linkTick (link : Link D C) : BuiltFromReads (readsOf (linkTick strength) link) := by
  have read (other : Link D C) : BuiltFromReads fun reads : Option (Link D C) → R => reads (some other) := .read (some other)
  have left (across : D) : ∀ side, BuiltFromReads fun reads : Option (Link D C) → R => leftOver (fun other => reads (some other)) link across side
    | true => (((read _).add (read _)).sub (read _)).sub (read _)
    | false => by
      have turned := (read (backward link.1 across, across)).times (-1)
      refine (show (fun reads : Option (Link D C) → R => leftOver (fun other => reads (some other)) link across false) = fun reads =>
        -1 * reads (some (backward link.1 across, across)) + reads (some (backward link.1 across, link.2)) + reads (some (forward (backward link.1 across) link.2, across)) - reads (some link) from
          funext fun _ => by simp only [leftOver, wayRound]; constructive_ring) ▸ ((turned.add (read _)).add (read _)).sub (read _)
  exact (((read link).times 2).sub (.read none)).add ((BuiltFromReads.total (fun across => (left across true).add (left across false)) _).times strength)

/-- A rest that is its own reverse may be added and no condition sees it. -/
theorem tick_with_rest_its_own_reverse_has_the_clocks_rules (strength : R) {rest : R} (own_reverse : -rest = rest) : TicksByTheClocksRules fun before (now : Link D C → R) link => linkTick strength before now link + rest where
  own_zero zero before now link := by
    simp only [linkTick, pullTowardWaysRound_add_zeroGap]; constructive_ring
  own_motion drift before now link := by simp only [linkTick]; constructive_ring
  hidden_order link table := by
    have built := builtFromReads_linkTick (strength := strength) link
    show readsOf (linkTick strength) link (fun far => readsOf (linkTick strength) link (fun near => table near far) + rest) + rest = readsOf (linkTick strength) link (fun near => readsOf (linkTick strength) link (table near) + rest) + rest
    rw [built.map_add (fun far => readsOf (linkTick strength) link fun near => table near far) fun _ => rest, built.map_add (fun near => readsOf (linkTick strength) link (table near)) fun _ => rest, built.comp_comm built]
  near_links before first second link := fun ⟨self, near⟩ => by
    have same : pullTowardWaysRound first link = pullTowardWaysRound second link := total_congr fun across _ => by
      by_cases itself : across = link.2
      · rw [itself]; simp only [leftOver_self]
      · have ⟨⟨a, b, c⟩, d, e, f⟩ := near across itself
        simp only [leftOver, wayRound, a, b, c, d, e, f, self]
    simp only [linkTick, self, same]
  alike := {
    shift := fun shift before now link => by simp only [linkTick, pullTowardWaysRound, leftOver_shiftLink]
    trade := fun first second before now link => by
      have same : pullTowardWaysRound (fun other => now (swapLink first second other)) link = pullTowardWaysRound now (swapLink first second link) := by
        simp only [pullTowardWaysRound, leftOver_swapLink]
        exact total_comp (swapDirection_swapDirection first second) (swapDirection_swapDirection first second) fun across => leftOver now (swapLink first second link) across true + leftOver now (swapLink first second link) across false
      simp only [linkTick, same]
    mirror := fun direction before now link => by
      have same : pullTowardWaysRound (fun other => mirrorValue direction other (now (mirrorLink direction other))) link = mirrorValue direction link (pullTowardWaysRound now (mirrorLink direction link)) := by
        simp only [pullTowardWaysRound, leftOver_mirrorLink]
        unfold mirrorValue; by_cases turned : link.2 = direction
        · simp only [ite_eq_left turned]
          rw [show (fun across => -(leftOver now (mirrorLink direction link) across true + leftOver now (mirrorLink direction link) across false)) = fun across => -1 * (leftOver now (mirrorLink direction link) across true + leftOver now (mirrorLink direction link) across false) from
            funext fun _ => by constructive_ring, total_mul]
          constructive_ring
        · simp only [ite_eq_right turned]
      simp only [linkTick, same]; unfold mirrorValue
      by_cases turned : link.2 = direction
      · simp only [ite_eq_left turned]
        calc 2 * -now (mirrorLink direction link) - -before + strength * -pullTowardWaysRound now (mirrorLink direction link) + rest
            = -(2 * now (mirrorLink direction link) - before + strength * pullTowardWaysRound now (mirrorLink direction link)) + rest := by constructive_ring
          _ = -(2 * now (mirrorLink direction link) - before + strength * pullTowardWaysRound now (mirrorLink direction link)) + -rest := by rw [own_reverse]
          _ = _ := by constructive_ring
      · simp only [ite_eq_right turned] }

/-- **If links tick by the clocks' rules, their rule is forced, up to one number.** Plain words: take a grid with any number of directions, endless or three or more points round. Let an update keep each point's own zero and own motion, hide which of two far ends ticked first, read only links that share a small square, and look alike from everywhere.
That is so exactly when each link goes on as it went and is pulled toward the ways round it, all with one strength. Shape: each square that a link is a side of is pulled closed.
Formally: with 1 + 1 ≠ 0 in C, and no number in R but 0 its own reverse and adding being scaling there, `TicksByTheClocksRules U` ↔ ∃ s, U(b, A) = 2·A(link) − b + s·Σ(wayRound − A(link)). -/
theorem link_ticks_by_the_clocks_rules_if_and_only_if_pulled_toward_ways_round (two_ne_zero : (1 : C) + 1 ≠ 0) (no_half_round : NoHalfRound R) (adding_scales : AddingScales R)
    (update : R → (Link D C → R) → Link D C → R) : TicksByTheClocksRules update ↔ ∃ strength : R, update = linkTick strength := by
  have one_ne_zero : (1 : C) ≠ 0 := fun one => two_ne_zero (by rw [one]; constructive_ring)
  constructor
  · intro rules
    have ⟨strength, pulled⟩ := pull_is_one_number_times_what_is_left_over two_ne_zero no_half_round adding_scales rules
    exact ⟨strength, funext fun before => funext fun now => funext fun link => by rw [link_goes_on_as_it_went_and_adds_pull one_ne_zero rules.own_motion, pulled]; rfl⟩
  · rintro ⟨strength, rfl⟩
    have rules := tick_with_rest_its_own_reverse_has_the_clocks_rules (C := C) (D := D) strength (rest := 0) (by constructive_ring)
    rwa [show (fun before (now : Link D C → R) link => linkTick strength before now link + 0) = linkTick strength from funext fun _ => funext fun _ => funext fun _ => by constructive_ring] at rules

/-- With two directions the strength can be read off. -/
theorem strength_of_link_tick_is_unique (two_ne_zero : (1 : C) + 1 ≠ 0) {along across : D} (apart : across ≠ along) {strength other_strength : R} (same : linkTick (C := C) (D := D) strength = linkTick other_strength) : strength = other_strength := by
  let link : Link D C := ((fun _ => 0), along)
  have pulls_one : pullTowardWaysRound (onFarSide link across true (1 : R)) link = 1 := by
    have as_left : onFarSide link across true (1 : R) = onFarSides (fun other side => if other = across then (if side then 1 else 0) else 0) link := funext fun place => by
      refine ((total_eq_of_forall_ne across fun other away => ?_).trans ?_).symm
      · simp only [ite_eq_right away]; unfold onFarSide; rw [ite_self, ite_self]; constructive_ring
      · simp only [ite_true]
        rw [show onFarSide link across false (if false = true then (1 : R) else 0) place = 0 from ite_self _]
        constructive_ring
    refine (total_eq_of_forall_ne across fun other away => ?_).trans ?_
    · by_cases itself : other = link.2
      · rw [itself, leftOver_self, leftOver_self]; constructive_ring
      · rw [as_left, leftOver_onFarSides two_ne_zero _ link itself, leftOver_onFarSides two_ne_zero _ link itself]; simp only [ite_eq_right away]; constructive_ring
    · rw [as_left, leftOver_onFarSides two_ne_zero _ link apart, leftOver_onFarSides two_ne_zero _ link apart]; simp only [ite_true]
      show (1 : R) + 0 = 1; constructive_ring
  have h := congrFun (congrFun (congrFun same 0) (onFarSide link across true 1)) link
  unfold linkTick at h; rw [pulls_one] at h
  calc strength = (2 * onFarSide link across true 1 link - 0 + strength * 1) - 2 * onFarSide link across true 1 link := by constructive_ring
    _ = (2 * onFarSide link across true 1 link - 0 + other_strength * 1) - 2 * onFarSide link across true 1 link := by rw [h]
    _ = other_strength := by constructive_ring

end TickHasThem
/-! ### Links alone

An update here reads links and nothing else: that is the form of `update`, and no one of the five conditions says it. -/

/-- A link that is pulled toward the ways round it, and besides toward the gap between the clocks at its two ends. Formally: linkTick + weight · (hands(x + i) − hands(x) − A(x, i)). *Standard:* a gauge field with a Stueckelberg mass term. -/
def linkTickPulledByClocks [Entries D] (strength weight : R) (hands : (D → C) → R) (before : R) (now : Link D C → R) (link : Link D C) : R :=
  linkTick strength before now link + weight * (zeroGap hands link - now link)

/-- **If the clocks are let in, own zero no longer keeps a weight out.** Plain words: let a clock's hand be read against the same zero as the links at its point, and let a link be pulled toward the gap between the two hands. New zeros move the hands and the links together, and the rule doesn't notice. Formally: U(hands + z, b + gap z, A + gap z) = gap z + U(hands, b, A). -/
theorem link_tick_pulled_by_clocks_keeps_own_zero [Entries D] (strength weight : R) (hands zero : (D → C) → R) (before : R) (now : Link D C → R) (link : Link D C) :
    linkTickPulledByClocks strength weight (fun point => hands point + zero point) (before + zeroGap zero link) (fun other => now other + zeroGap zero other) link = zeroGap zero link + linkTickPulledByClocks strength weight hands before now link := by
  show 2 * (now link + zeroGap zero link) - (before + zeroGap zero link) + strength * pullTowardWaysRound (fun other => now other + zeroGap zero other) link + weight * ((hands (forward link.1 link.2) + zero (forward link.1 link.2)) - (hands link.1 + zero link.1) - (now link + zeroGap zero link)) = zeroGap zero link + (2 * now link - before + strength * pullTowardWaysRound now link + weight * (hands (forward link.1 link.2) - hands link.1 - now link))
  rw [pullTowardWaysRound_add_zeroGap, zeroGap]; constructive_ring

/-- **An even turn stays, for links alone, and is pulled back once clocks are let in.** Plain words: let every link rest at one reading, with all hands alike. By the tick of links alone it rests there for ever. With the clocks' pull it moves back toward nought, by weight · reading. Formally: U(c, c) = c, and with the clocks c − weight · c. *Standard:* a photon with no mass, and one with. -/
theorem even_turn_stays_for_links_alone_and_is_pulled_back_by_clocks [Entries D] (strength weight hand reading : R) (link : Link D C) :
    linkTick strength reading (fun _ : Link D C => reading) link = reading ∧ linkTickPulledByClocks strength weight (fun _ => hand) reading (fun _ : Link D C => reading) link = reading - weight * reading := by
  have level : pullTowardWaysRound (fun _ : Link D C => reading) link = 0 := total_eq_zero fun across _ => show (reading + reading - reading - reading) + (-reading + reading + reading - reading) = 0 by constructive_ring
  constructor
  · show 2 * reading - reading + strength * pullTowardWaysRound (fun _ : Link D C => reading) link = reading; rw [level]; constructive_ring
  · show 2 * reading - reading + strength * pullTowardWaysRound (fun _ : Link D C => reading) link + weight * (hand - hand - reading) = _; rw [level]; constructive_ring

end Grid

/-! ## 8. The numbers: whole numbers and fractions have both conditions -/

theorem noHalfRound_int : NoHalfRound Int := fun value half => by constructive_linarith

theorem addingScales_int : AddingScales Int := fun map adds value => by
  have h := HiddenOrderForcesAdding.adding_trades_places (f := fun (w : Unit → Int) (_ : Unit) => map (w ())) (fun u v => funext fun _ => adds _ _) Unit Unit [()] (fun _ _ => value) fun _ _ => 1
  have h : map (value * 1 + 0) = value * map 1 + 0 := congrFun (congrFun h ()) ()
  rw [Int.mul_one, Int.add_zero, Int.add_zero] at h
  rw [h]; constructive_ring

theorem noHalfRound_fraction : NoHalfRound Moves.Fraction := fun value half => by constructive_linarith

theorem addingScales_fraction : AddingScales Moves.Fraction := fun map adds value => by
  have none : map 0 = 0 := by have h := adds 0 0; rw [show (0 : Moves.Fraction) + 0 = 0 by constructive_ring] at h; constructive_linarith
  have counted (part : Moves.Fraction) : ∀ count : Nat, map ((count : Moves.Fraction) * part) = count * map part := fun count => by
    induction count with
    | zero => rw [show ((0 : Nat) : Moves.Fraction) = 0 from rfl, show (0 : Moves.Fraction) * part = 0 by constructive_ring, none]; constructive_ring
    | succ count known => rw [Moves.Fraction.natCast_succ, show ((count : Moves.Fraction) + 1) * part = count * part + part by constructive_ring, adds, known]; constructive_ring
  have turned (part : Moves.Fraction) : map (-part) = -map part := by
    have h := adds part (-part); rw [show part + -part = 0 by constructive_ring, none] at h; constructive_linarith
  have whole (part : Moves.Fraction) : ∀ count : Int, map ((count : Moves.Fraction) * part) = count * map part
    | .ofNat count => counted part count
    | .negSucc count => by
      rw [show ((Int.negSucc count : Int) : Moves.Fraction) = -((count + 1 : Nat) : Moves.Fraction) from rfl, show -((count + 1 : Nat) : Moves.Fraction) * part = -(((count + 1 : Nat) : Moves.Fraction) * part) by constructive_ring, turned, counted]
      constructive_ring
  obtain ⟨⟨num, den, den_pos⟩, rfl⟩ := Moves.Fraction.exists_mk value
  have cleared := Moves.Fraction.mk_mul_den ⟨num, den, den_pos⟩
  have one := whole (Moves.Fraction.mk ⟨num, den, den_pos⟩) den
  have two := whole 1 num
  rw [show (den : Moves.Fraction) * Moves.Fraction.mk ⟨num, den, den_pos⟩ = Moves.Fraction.mk ⟨num, den, den_pos⟩ * (den : Moves.Fraction) from Moves.Fraction.mul_comm _ _, cleared] at one
  rw [Moves.Fraction.mul_one] at two
  have den_nonzero : (den : Moves.Fraction) ≠ 0 := fun h => absurd (Moves.Fraction.intCast_inj (b := 0) h) (fun h => by rw [h] at den_pos; exact absurd den_pos (by decide))
  have same : (den : Moves.Fraction) * (map (Moves.Fraction.mk ⟨num, den, den_pos⟩) - map 1 * Moves.Fraction.mk ⟨num, den, den_pos⟩) = 0 := by
    calc _ = den * map (Moves.Fraction.mk ⟨num, den, den_pos⟩) - map 1 * (Moves.Fraction.mk ⟨num, den, den_pos⟩ * den) := by constructive_ring
      _ = 0 := by rw [← one, two, cleared]; constructive_ring
  have same := (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero same).resolve_left den_nonzero
  constructive_linarith

/-- **Where a turn forgets its rounds.** Plain words: let a turn have four steps to the round. A rest of half a round is its own reverse, so added to the tick it has all five rules too, and it is no tick of the links. So the condition on half rounds is needed. Formally: in ℤ/4, U = linkTick + 2. -/
theorem tick_with_rest_of_half_a_round_has_the_clocks_rules_and_is_no_link_tick {C D : Type} [CommRing C] [DecidableEq C] [DecidableEq D] [Entries D] (link : Link D C) (strength : Fin 4) :
    TicksByTheClocksRules (fun before (now : Link D C → Fin 4) link => linkTick strength before now link + 2) ∧ ∀ other_strength, (fun before (now : Link D C → Fin 4) link => linkTick strength before now link + 2) ≠ linkTick other_strength := by
  refine ⟨tick_with_rest_its_own_reverse_has_the_clocks_rules strength (by decide), fun other_strength same => ?_⟩
  have still (strength : Fin 4) : linkTick strength 0 (fun _ : Link D C => (0 : Fin 4)) link = 0 := by
    have level : pullTowardWaysRound (fun _ : Link D C => (0 : Fin 4)) link = 0 := total_eq_zero fun across _ => show ((0 : Fin 4) + 0 - 0 - 0) + (-0 + 0 + 0 - 0) = 0 by decide
    show 2 * (0 : Fin 4) - 0 + strength * pullTowardWaysRound (fun _ : Link D C => (0 : Fin 4)) link = 0; rw [level]; constructive_ring
  have h := congrFun (congrFun (congrFun same 0) fun _ => 0) link
  simp only [still] at h
  exact absurd h (by decide)

/-! ## 9. The count at a point is kept -/

section Kept
variable {C D R : Type} [CommRing C] [CommRing R] [DecidableEq D] [Entries D]

/-- **The count at a point:** what the links out of it read, less what the links into it read. -/
def countAt (reading : Link D C → R) (point : D → C) : R := total Entries.list fun direction => reading (point, direction) - reading (backward point direction, direction)

/-- What is left over round the square that starts at a point, along one direction and then along another. -/
def roundSquare (reading : Link D C → R) (point : D → C) (along across : D) : R :=
  reading (point, along) + reading (forward point along, across) - reading (forward point across, along) - reading (point, across)

theorem roundSquare_eq_neg (reading : Link D C → R) (point : D → C) (along across : D) : roundSquare reading point across along = -roundSquare reading point along across := by unfold roundSquare; constructive_ring

/-- The pull, square by square: each square that a link is part of pushes it by what is left over round it. -/
theorem pullTowardWaysRound_eq_total_roundSquare (reading : Link D C → R) (link : Link D C) :
    pullTowardWaysRound reading link = total Entries.list fun across => roundSquare reading (backward link.1 across) link.2 across - roundSquare reading link.1 link.2 across :=
  total_congr fun across _ => by simp only [leftOver, wayRound, roundSquare, forward_backward]; constructive_ring

/-- **Whatever squares push, no count changes,** straight or bent. -/
theorem count_at_point_unchanged_by_pushes_of_squares {push : (D → C) → D → D → R} (turns_over : ∀ point along across, push point along across = -push point across along) (zero_with_itself : ∀ point along, push point along along = 0) (point : D → C) :
    countAt (fun link => total Entries.list fun across => push (backward link.1 across) link.2 across - push link.1 link.2 across) point = 0 := by
  unfold countAt
  have joined (along : D) : (total Entries.list fun across => push (backward point across) along across - push point along across) - (total Entries.list fun across => push (backward (backward point along) across) along across - push (backward point along) along across)
      = total Entries.list fun across => (push (backward point across) along across - push point along across) - (push (backward (backward point along) across) along across - push (backward point along) along across) := by
    have h := total_add Entries.list (fun across => push (backward point across) along across - push point along across) fun across => -1 * (push (backward (backward point along) across) along across - push (backward point along) along across)
    rw [total_mul] at h
    calc _ = _ := by constructive_ring
      _ = _ := h.symm
      _ = _ := total_congr fun _ _ => by constructive_ring
  simp only [joined]
  refine total_total_eq_zero_of_antisymm (fun along across => ?_) (fun along => ?_) _
  · rw [turns_over (backward point across) across along, turns_over point across along, turns_over (backward (backward point across) along) across along, turns_over (backward point along) across along,
      show backward (backward point across) along = backward (backward point along) across from funext fun k => by show _ - _ - _ = _ - _ - _; constructive_ring]
    constructive_ring
  · simp only [zero_with_itself]; constructive_ring

/-- **Gauss:** no pull toward the ways round changes the count at any point. -/
theorem countAt_pullTowardWaysRound_eq_zero (reading : Link D C → R) (point : D → C) : countAt (pullTowardWaysRound reading) point = 0 := by
  rw [show pullTowardWaysRound reading = fun link => total Entries.list fun across => roundSquare reading (backward link.1 across) link.2 across - roundSquare reading link.1 link.2 across from funext (pullTowardWaysRound_eq_total_roundSquare reading)]
  exact count_at_point_unchanged_by_pushes_of_squares (push := roundSquare reading) (fun point along across => by rw [roundSquare_eq_neg reading point across along]) (fun point along => by unfold roundSquare; constructive_ring) point

theorem countAt_add (first second : Link D C → R) (point : D → C) : countAt (fun link => first link + second link) point = countAt first point + countAt second point := by
  unfold countAt; rw [← total_add]; exact total_congr fun _ _ => by simp only []; constructive_ring

theorem countAt_mul (factor : R) (reading : Link D C → R) (point : D → C) : countAt (fun link => factor * reading link) point = factor * countAt reading point := by
  unfold countAt; rw [← total_mul]; exact total_congr fun _ _ => by simp only []; constructive_ring

/-- **The count at each point is kept,** after every tick. -/
theorem count_at_point_kept_by_link_tick (strength : R) (before now : Link D C → R) (point : D → C) :
    countAt (fun link => linkTick strength (before link) now link - now link) point = countAt (fun link => now link - before link) point := by
  rw [show (fun link => linkTick strength (before link) now link - now link) = fun link => (now link - before link) + strength * pullTowardWaysRound now link from funext fun _ => by unfold linkTick; constructive_ring,
    countAt_add, countAt_mul, countAt_pullTowardWaysRound_eq_zero]; constructive_ring

/-- Zeros that drift change the count, by the count of the drift. -/
theorem count_at_point_moved_by_drift_of_zeros (drift : (D → C) → R) (before now : Link D C → R) (point : D → C) :
    countAt (fun link => now link - (before link - zeroGap drift link)) point = countAt (fun link => now link - before link) point + countAt (zeroGap drift) point := by
  rw [← countAt_add]; exact congrArg (countAt · point) (funext fun _ => by constructive_ring)

/-! ## 10. What is left over ticks as a clock does -/

/-- **Each square's leftover ticks by the clocks' plain rule,** toward the same square one step over. -/
theorem left_over_round_square_ticks_as_a_clock (strength : R) (before now : Link D C → R) (point : D → C) (along across : D) :
    roundSquare (fun link => linkTick strength (before link) now link) point along across =
      2 * roundSquare now point along across - roundSquare before point along across +
        strength * total Entries.list fun direction => (roundSquare now (forward point direction) along across - roundSquare now point along across) + (roundSquare now (backward point direction) along across - roundSquare now point along across) := by
  have pulls : roundSquare (pullTowardWaysRound now) point along across =
      total Entries.list fun direction => (roundSquare now (forward point direction) along across - roundSquare now point along across) + (roundSquare now (backward point direction) along across - roundSquare now point along across) := by
    have minus (f : D → R) : -total Entries.list f = total Entries.list fun direction => -1 * f direction := by rw [total_mul]; constructive_ring
    rw [show roundSquare (pullTowardWaysRound now) point along across = pullTowardWaysRound now (point, along) + pullTowardWaysRound now (forward point along, across) + -pullTowardWaysRound now (forward point across, along) + -pullTowardWaysRound now (point, across) by unfold roundSquare; constructive_ring]
    simp only [pullTowardWaysRound_eq_total_roundSquare, minus, ← total_add]
    refine total_congr fun direction _ => ?_
    simp only [roundSquare, forward_backward]
    rw [forward_comm point direction along, forward_comm point direction across, ← forward_backward_comm point along direction, ← forward_backward_comm point across direction, forward_comm point across along, forward_comm (backward point direction) across along]
    constructive_ring
  rw [← pulls]; unfold roundSquare linkTick; simp only []; constructive_ring

/-! ## 11. Zeros chosen anew at every tick -/

/-- **Zeros chosen anew at every tick.** Plain words: put a link in time at each point, from the tick before to now and from now to the next. Let every point choose its zero anew at each of the three ticks, and nothing changes but the names. Formally: readings move by the gaps of z₋, z₀, z₊, the links in time by z₀ − z₋ and z₊ − z₀, and the answer by the gap of z₊. -/
def KeepsZerosOfEachTick (update : R → (Link D C → R) → ((D → C) → R) → ((D → C) → R) → Link D C → R) : Prop :=
  ∀ (zero_before zero_now zero_next : (D → C) → R) before now time_before time_now link,
    update (before + zeroGap zero_before link) (fun other => now other + zeroGap zero_now other) (fun point => time_before point + zero_now point - zero_before point) (fun point => time_now point + zero_next point - zero_now point) link
      = update before now time_before time_now link + zeroGap zero_next link

/-- The links in time can be chosen away, so they leave nothing more to choose. -/
theorem links_in_time_leave_nothing_to_choose {update : R → (Link D C → R) → ((D → C) → R) → ((D → C) → R) → Link D C → R} (keeps : KeepsZerosOfEachTick update)
    (before : R) (now : Link D C → R) (time_before time_now : (D → C) → R) (link : Link D C) :
    update before now time_before time_now link = update (before + zeroGap time_before link) now (fun _ => 0) (fun _ => 0) link + zeroGap time_now link := by
  have h := keeps time_before (fun _ => 0) (fun point => -time_now point) before now time_before time_now link
  rw [show (fun other : Link D C => now other + zeroGap (fun _ => 0) other) = now from funext fun _ => by unfold zeroGap; constructive_ring,
    show (fun point => time_before point + 0 - time_before point) = fun _ => 0 from funext fun _ => by constructive_ring,
    show (fun point => time_now point + -time_now point - 0) = fun _ => 0 from funext fun _ => by constructive_ring] at h
  rw [h]; unfold zeroGap; simp only []; constructive_ring

/-- The motion of a link, read through the links in time at its two ends. -/
def motionThroughTime (before now : Link D C → R) (time : (D → C) → R) (link : Link D C) : R := now link - before link - zeroGap time link

theorem motionThroughTime_unchanged_by_zeros_of_each_tick (zero_before zero_now : (D → C) → R) (before now : Link D C → R) (time : (D → C) → R) (link : Link D C) :
    motionThroughTime (fun other => before other + zeroGap zero_before other) (fun other => now other + zeroGap zero_now other) (fun point => time point + zero_now point - zero_before point) link = motionThroughTime before now time link := by
  unfold motionThroughTime zeroGap; simp only []; constructive_ring

theorem motion_through_time_moves_by_pull {strength : R} {update : R → (Link D C → R) → ((D → C) → R) → ((D → C) → R) → Link D C → R} (keeps : KeepsZerosOfEachTick update)
    (tick : (fun before now link => update before now (fun _ => 0) (fun _ => 0) link) = linkTick strength) (before now : Link D C → R) (time_before time_now : (D → C) → R) (link : Link D C) :
    motionThroughTime now (fun other => update (before other) now time_before time_now other) time_now link = motionThroughTime before now time_before link + strength * pullTowardWaysRound now link := by
  have h := congrFun (congrFun (congrFun tick (before link + zeroGap time_before link)) now) link
  unfold motionThroughTime; simp only []; rw [links_in_time_leave_nothing_to_choose keeps, h]; unfold linkTick; constructive_ring

/-- **A count that no choice of zeros changes, and that is kept.** -/
theorem count_through_time_kept {strength : R} {update : R → (Link D C → R) → ((D → C) → R) → ((D → C) → R) → Link D C → R} (keeps : KeepsZerosOfEachTick update)
    (tick : (fun before now link => update before now (fun _ => 0) (fun _ => 0) link) = linkTick strength) (before now : Link D C → R) (time_before time_now : (D → C) → R) (point : D → C) :
    countAt (motionThroughTime now (fun other => update (before other) now time_before time_now other) time_now) point = countAt (motionThroughTime before now time_before) point := by
  rw [show motionThroughTime now (fun other => update (before other) now time_before time_now other) time_now = fun link => motionThroughTime before now time_before link + strength * pullTowardWaysRound now link from
    funext (motion_through_time_moves_by_pull keeps tick before now time_before time_now), countAt_add, countAt_mul, countAt_pullTowardWaysRound_eq_zero]; constructive_ring

/-! ## 12. The squared amount that is kept -/

section Squares
variable [Entries (D → C)]

/-- Add up over all points and all pairs of directions. -/
def totalOverSquares (f : (D → C) → D → D → R) : R := total Entries.list fun point => total Entries.list fun along => total Entries.list (f point along)

/-- **Twice the motions squared, and the strength times what is left over now times what was left over before.** -/
def keptByLinks (strength : R) (now before : Link D C → R) : R :=
  2 * (total Entries.list fun point => total Entries.list fun direction => (now (point, direction) - before (point, direction)) * (now (point, direction) - before (point, direction)))
    + strength * totalOverSquares fun point along across => roundSquare now point along across * roundSquare before point along across

theorem totalOverSquares_congr {f g : (D → C) → D → D → R} (same : ∀ point along across, f point along across = g point along across) : totalOverSquares f = totalOverSquares g :=
  total_congr fun _ _ => total_congr fun _ _ => total_congr fun _ _ => same _ _ _

theorem totalOverSquares_add (f g : (D → C) → D → D → R) : totalOverSquares (fun point along across => f point along across + g point along across) = totalOverSquares f + totalOverSquares g := by
  unfold totalOverSquares; rw [← total_add]
  exact total_congr fun _ _ => by rw [← total_add]; exact total_congr fun _ _ => total_add ..

theorem totalOverSquares_mul (factor : R) (f : (D → C) → D → D → R) : totalOverSquares (fun point along across => factor * f point along across) = factor * totalOverSquares f := by
  unfold totalOverSquares; rw [← total_mul]
  exact total_congr fun _ _ => by rw [← total_mul]; exact total_congr fun _ _ => total_mul ..

theorem totalOverSquares_comm (f : (D → C) → D → D → R) : totalOverSquares (fun point along across => f point across along) = totalOverSquares f :=
  total_congr fun _ _ => total_comm _ _ _

theorem totalOverSquares_forward (f : (D → C) → D → D → R) : totalOverSquares (fun point along across => f (forward point across) along across) = totalOverSquares f := by
  have inward (g : (D → C) → D → D → R) : totalOverSquares g = total Entries.list fun along => total Entries.list fun across => total Entries.list fun point => g point along across :=
    (total_comm _ _ _).trans (total_congr fun _ _ => total_comm _ _ _)
  rw [inward, inward f]
  exact total_congr fun along _ => total_congr fun across _ => total_comp (rename := fun point => forward point across) (back := fun point => backward point across) (fun point => backward_forward point across) (fun point => forward_backward point across) fun point => f point along across

/-- **By parts:** twice what the pull does along a change is the leftovers of both, multiplied, with the other sign. -/
theorem two_mul_total_mul_pullTowardWaysRound (change reading : Link D C → R) :
    2 * (total Entries.list fun point => total Entries.list fun direction => change (point, direction) * pullTowardWaysRound reading (point, direction)) = -totalOverSquares fun point along across => roundSquare change point along across * roundSquare reading point along across := by
  have opened : (total Entries.list fun point => total Entries.list fun direction => change (point, direction) * pullTowardWaysRound reading (point, direction)) =
      totalOverSquares fun point along across => change (point, along) * roundSquare reading (backward point across) along across + -1 * (change (point, along) * roundSquare reading point along across) :=
    total_congr fun point _ => total_congr fun along _ => by rw [pullTowardWaysRound_eq_total_roundSquare, ← total_mul]; exact total_congr fun _ _ => by simp only []; constructive_ring
  have moved : (totalOverSquares fun point along across => change (point, along) * roundSquare reading (backward point across) along across) = totalOverSquares fun point along across => change (forward point across, along) * roundSquare reading point along across := by
    rw [← totalOverSquares_forward]; exact totalOverSquares_congr fun point along across => by rw [backward_forward]
  have once : (total Entries.list fun point => total Entries.list fun direction => change (point, direction) * pullTowardWaysRound reading (point, direction)) =
      totalOverSquares fun point along across => (change (forward point across, along) - change (point, along)) * roundSquare reading point along across := by
    rw [opened, totalOverSquares_add, moved, ← totalOverSquares_add]; exact totalOverSquares_congr fun _ _ _ => by constructive_ring
  have turned := totalOverSquares_comm fun point along across => (change (forward point across, along) - change (point, along)) * roundSquare reading point along across
  calc _ = (total Entries.list fun point => total Entries.list fun direction => change (point, direction) * pullTowardWaysRound reading (point, direction)) + total Entries.list fun point => total Entries.list fun direction => change (point, direction) * pullTowardWaysRound reading (point, direction) := by constructive_ring
    _ = -1 * totalOverSquares fun point along across => roundSquare change point along across * roundSquare reading point along across := by
      rw [once]; rw (occs := [1]) [← turned]; rw [← totalOverSquares_add, ← totalOverSquares_mul]
      exact totalOverSquares_congr fun point along across => by rw [roundSquare_eq_neg reading point along across]; unfold roundSquare; constructive_ring
    _ = _ := by constructive_ring

/-- **The squared amount is the same after every tick.** -/
theorem squares_kept_by_link_tick (strength : R) (before now : Link D C → R) : keptByLinks strength (fun link => linkTick strength (before link) now link) now = keptByLinks strength now before := by
  have byParts := two_mul_total_mul_pullTowardWaysRound (fun link => linkTick strength (before link) now link - before link) now
  have split : (totalOverSquares fun point along across => roundSquare (fun link => linkTick strength (before link) now link - before link) point along across * roundSquare now point along across) =
      (totalOverSquares fun point along across => roundSquare (fun link => linkTick strength (before link) now link) point along across * roundSquare now point along across) + -1 * totalOverSquares fun point along across => roundSquare now point along across * roundSquare before point along across := by
    rw [← totalOverSquares_mul, ← totalOverSquares_add]; exact totalOverSquares_congr fun _ _ _ => by unfold roundSquare; simp only []; constructive_ring
  have motions : (total Entries.list fun point => total Entries.list fun direction => (linkTick strength (before (point, direction)) now (point, direction) - now (point, direction)) * (linkTick strength (before (point, direction)) now (point, direction) - now (point, direction))) =
      (total Entries.list fun point => total Entries.list fun direction => (now (point, direction) - before (point, direction)) * (now (point, direction) - before (point, direction))) +
        strength * total Entries.list fun point => total Entries.list fun direction => (linkTick strength (before (point, direction)) now (point, direction) - before (point, direction)) * pullTowardWaysRound now (point, direction) := by
    rw [← total_mul, ← total_add]
    exact total_congr fun _ _ => by rw [← total_mul, ← total_add]; exact total_congr fun _ _ => by unfold linkTick; constructive_ring
  unfold keptByLinks; rw [motions]; rw [split] at byParts
  generalize (total Entries.list fun point => total Entries.list fun direction => (linkTick strength (before (point, direction)) now (point, direction) - before (point, direction)) * pullTowardWaysRound now (point, direction)) = worked at *
  generalize (totalOverSquares fun point along across => roundSquare (fun link => linkTick strength (before link) now link) point along across * roundSquare now point along across) = after at *
  generalize (totalOverSquares fun point along across => roundSquare now point along across * roundSquare before point along across) = earlier at *
  generalize (total Entries.list fun point => total Entries.list fun direction => (now (point, direction) - before (point, direction)) * (now (point, direction) - before (point, direction))) = moving at *
  calc 2 * (moving + strength * worked) + strength * after = 2 * moving + strength * (2 * worked) + strength * after := by constructive_ring
    _ = 2 * moving + strength * earlier := by rw [byParts]; constructive_ring
end Squares

/-! ## 13. The quantum side: a link's new zeros are an arrow's -/

/-- **An arrow's own zero and a link's new zeros are one change.** Plain words: choosing new zeros for the arrows at a link's ends is the change that new zeros make to what the link reads. Formally: turn(A + gap z) = turn(−z(x)) · turn(A) · turn(z(x + i)), at once from turn(a + b) = turn(a) · turn(b). -/
theorem new_zeros_of_a_link_are_own_zeros_of_arrows_at_its_ends {K : Type} [CommRing K] {turn : R → K} (turn_zero : turn 0 = 1) (turn_add : ∀ a b, turn (a + b) = turn a * turn b) (zero : (D → C) → R) (reading : R) (link : Link D C) :
    turn (reading + zeroGap zero link) = ClockSync.relink ⟨fun point => turn (-zero point), fun point => turn (zero point), fun point => by rw [← turn_add, show zero point + -zero point = 0 by constructive_ring, turn_zero]⟩ (fun _ _ => turn reading) link.1 (forward link.1 link.2) := by
  show _ = turn (-zero link.1) * turn reading * turn (zero (forward link.1 link.2))
  rw [← turn_add, ← turn_add]; exact congrArg turn (by unfold zeroGap; constructive_ring)

end Kept
end LinksThatTick
