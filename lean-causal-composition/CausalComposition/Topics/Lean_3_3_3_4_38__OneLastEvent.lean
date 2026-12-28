/-
  3.3.3.4.38 Every path has one last event
  ========================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_38__one-last-event/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  An arrow goes through a log from event to event. Each event has a weight, and so does the news from one event to another. A path's arrow is these weights, multiplied, and the
  arrows of all paths are added. That is quantum theory's own rule, and it is put in.
  1. The piece. `every_path_has_one_last_event`: in any finite log, sort the paths by their last event. The total is the arrow that came straight, and for each event the
     news of what it sends on. No path is counted twice.
  2. Any log in which news arrives whole. Then each event behind counts just once. `arrows_added_equal_straight_add_action_behind`: the total is one of 3.3.3.4.37's totals, with what an event sends on as its action. So
     `arrow_at_next_reading_on_every_page` is the theorem of that page.
  3. A line. `arrow_goes_round_little_square_of_events`: round a little square of light, what is left over is what the event inside sends on. On an even log these paths add up as the
     zigzags of 4.1.7.4 do: `zigzags_add_up_as_paths_through_little_squares`.
  4. Relativity. `straight_clock_has_heard_of_its_ticks_squared`: on an even log a straight clock has heard of as many events as its ticks, squared. That is a count of its own.
     `arrow_through_light_events_holds_ticks_squared`, from the piece: with events so light that two of them weigh nothing, the total arrow is one and the weight for each of these.

  Assumed: that arrows of different paths add; that a path's arrow is a product; in 2 to 4, that news arrives whole from every event behind; and how much an event weighs. Nothing here
  says that a clock's reading is such a total, and nothing is said of clocks that pull each other.
-/
import CausalComposition.Topics.Lean_3_3_3_4_37__CountedOnce
import CausalComposition.Topics.Lean_4_1_7_4__TurnsMakeTheTick

namespace OneLastEvent

open LogOfEvents CountedOnce CircleOp Moves

variable {E ι κ K : Type} [Lean.Grind.CommRing K]

/-! ## 1. Sorted by the last event -/

/-- **Every path through a log**: any choice of its events, in the order in which they were written. The latest is first in the log, and first in each path. -/
def pathsThrough : List E → List (List E)
  | [] => [[]]
  | last :: earlier => pathsThrough earlier ++ (pathsThrough earlier).map (last :: ·)

/-- **A path's arrow.** `straight` is the arrow that comes with no event on the way, and `news e` how strongly news of e arrives. A path through events has the news of its last event,
times that event's weight, times the arrow that came in there. `start e` is the arrow that comes straight to e, and `link d e` how strongly news of d arrives at e. -/
def arrowOfPath (start weight : E → K) (link : E → E → K) : K → (E → K) → List E → K
  | straight, _, [] => straight
  | _, news, last :: earlier => news last * (weight last * arrowOfPath start weight link (start last) (link · last) earlier)

/-- The arrows of all paths through a log, added. -/
def arrowsAdded (start weight : E → K) (link : E → E → K) (log : List E) (straight : K) (news : E → K) : K :=
  sumL ((pathsThrough log).map (arrowOfPath start weight link straight news))

/-- **What an event sends on**: its weight, times all the arrows that came in there. -/
def sentOn (start weight : E → K) (link : E → E → K) (log : List E) (e : E) : K := weight e * arrowsAdded start weight link log (start e) (link · e)

/-- One event more: the paths that don't go through it, and those for which it is the last. -/
theorem arrowsAdded_cons (start weight : E → K) (link : E → E → K) (last : E) (earlier : List E) (straight : K) (news : E → K) :
    arrowsAdded start weight link (last :: earlier) straight news
      = arrowsAdded start weight link earlier straight news + news last * (weight last * arrowsAdded start weight link earlier (start last) (link · last)) := by
  unfold arrowsAdded
  rw [pathsThrough, List.map_append, sumL_append, List.map_map]
  refine congrArg (_ + ·) ?_
  rw [← sumL_map_mul, ← sumL_map_mul]; rfl

/-- **Every path has one last event.** Plain words: let an arrow go through a log from event to event, in every way it can. Sort the paths by the last event on them. Some paths have none:
that is the arrow that came straight. Every other path has just one. So the total is the arrow that came straight, and for each event, once, the news of what it sends on. No path is counted
twice, and nobody has to say so. How much of an event's news arrives is left open: that each counts just once takes news that arrives whole. Shape: a river's water at the mouth, sorted by the last bridge it went under. Formally: with ψ(news) the sum over all paths,
ψ(news) = straight + Σₑ news(e)·weight(e)·ψ(link(·, e)), for any finite log in whose order no event has news of itself or of a later one. *Known:* a sum over paths taken apart at its
last step. -/
theorem every_path_has_one_last_event (start weight : E → K) (link : E → E → K) {log : List E} (no_news_of_later : log.Pairwise fun later earlier => link later earlier = 0) (no_news_of_itself : ∀ e ∈ log, link e e = 0)
    (straight : K) (news : E → K) : arrowsAdded start weight link log straight news = straight + sumL (log.map fun e => news e * sentOn start weight link log e) := by
  induction log generalizing straight news with
  | nil => show straight + 0 = straight + 0; rfl
  | cons last earlier known =>
    have later := List.pairwise_cons.1 no_news_of_later
    have unheard (e : E) (nought : link last e = 0) : sentOn start weight link (last :: earlier) e = weight e * arrowsAdded start weight link earlier (start e) (link · e) := by
      rw [sentOn, arrowsAdded_cons, nought]; constructive_ring
    rw [arrowsAdded_cons, known later.2 fun e among => no_news_of_itself e (List.mem_cons_of_mem last among)]
    show _ = straight + (news last * _ + sumL (earlier.map _))
    rw [unheard last (no_news_of_itself last List.mem_cons_self), List.map_congr_left (l := earlier) fun e among => congrArg (news e * ·) (unheard e (later.1 e among))]
    show straight + sumL (earlier.map fun e => news e * (weight e * _)) + _ = _
    constructive_ring

/-! ## 2. Where news arrives whole -/

/-- **Where news arrives whole, arrows count each event behind once.** Plain words: let the news of every event behind a reading arrive in full, and none of the others. Then the total arrow
at the reading is the one that came straight and the total of what the events behind it send on, each once. That is 3.3.3.4.37's total, and here it isn't assumed. The same holds for
what lies behind either of two readings. Formally: ψ(i, j) = straight + `jointAction` of `sentOn`. -/
theorem arrows_added_equal_straight_add_action_behind (start weight : E → K) (link : E → E → K) {log : List E} (no_news_of_later : log.Pairwise fun later earlier => link later earlier = 0)
    (no_news_of_itself : ∀ e ∈ log, link e e = 0) (straight : K) (here : E → ι → Bool) (there : E → κ → Bool) (i : ι) (j : κ) :
    arrowsAdded start weight link log straight (fun e => countIf (here e i || there e j)) = straight + jointAction log (sentOn start weight link log) here there i j := by
  rw [every_path_has_one_last_event start weight link no_news_of_later no_news_of_itself, jointAction, sum_eq_sumL]
  refine congrArg (fun rest => straight + sumL rest) (List.map_congr_left fun e _ => ?_)
  rw [behind_either_equal_circK_minus_one]; exact Lean.Grind.CommSemiring.mul_comm _ _

/-- **The next arrow, on every page, in any log.** Plain words: a new event has two parents. Add the arrows of all paths that end behind the next reading or behind a far one. It is left plus right
less before, plus what the new event sends on, less what those events send on that stand behind both neighbours and not behind the reading before. So the page of 3.3.3.4.37
holds for arrows as it stands, and the counting it assumes there comes out here. -/
theorem arrow_at_next_reading_on_every_page [DecidableEq E] (start weight : E → K) (link : E → E → K) {log : List E} (no_news_of_later : log.Pairwise fun later earlier => link later earlier = 0)
    (no_news_of_itself : ∀ e ∈ log, link e e = 0) {here : E → ι → Bool} {new : E} {before left right next : ι} (grown : ∀ e, here e next = (decide (e = new) || (here e left || here e right)))
    (fresh_left : here new left = false) (fresh_right : here new right = false) (past_of_before_in_left : ∀ e, here e before = true → here e left = true)
    (past_of_before_in_right : ∀ e, here e before = true → here e right = true) (straight : K) (there : E → κ → Bool) (j : κ) :
    let arrow := fun reading => arrowsAdded start weight link log straight fun e => countIf (here e reading || there e j)
    let sent := sentOn start weight link log
    arrow next = arrow left + arrow right - arrow before + actionOf log sent (fun e => decide (e = new) && !there e j)
      - actionOf log sent (fun e => here e left && here e right && !here e before && !there e j) := by
  intro arrow sent
  simp only [arrow, arrows_added_equal_straight_add_action_behind start weight link no_news_of_later no_news_of_itself]
  rw [action_behind_next_reading_on_every_page grown fresh_left fresh_right past_of_before_in_left past_of_before_in_right log sent there j]
  constructive_ring

/-! ## 3. On a line -/

/-- An event sits inside a little square of light, named by the square's near corner. It is behind a corner if the whole square is. -/
def squareBehind (e corner : Int × Int) : Bool := behindOnLine e (corner.1 - 1, corner.2 - 1)

/-- The arrows of all paths to a corner, through events on a line. News of an event arrives whole wherever it can, and so does the arrow from the start. -/
def arrowAtCorner (weight : Int × Int → K) (log : List (Int × Int)) (corner : Int × Int) : K :=
  arrowsAdded (fun _ => 1) weight (fun d e => countIf (squareBehind d e)) log 1 fun e => countIf (squareBehind e corner)

/-- A log on a line in an order in which nothing has news of what is written later. -/
def WrittenInOrder (log : List (Int × Int)) : Prop := log.Pairwise fun later earlier => squareBehind later earlier = false

theorem squareBehind_self (e : Int × Int) : squareBehind e e = false := by
  have not_below (a : Int) : ¬ a ≤ a - 1 := fun le => Int.lt_irrefl a (Int.lt_of_le_of_lt le (Int.sub_one_lt_of_le (Int.le_refl a)))
  simp only [squareBehind, behindOnLine, not_below, decide_false, Bool.false_and]

/-- The arrow at a corner, sorted by the last event. -/
theorem arrowAtCorner_eq_one_add_actionOf (weight : Int × Int → K) {log : List (Int × Int)} (in_order : WrittenInOrder log) (corner : Int × Int) :
    arrowAtCorner weight log corner = 1 + actionOf log (fun e => weight e * arrowAtCorner weight log e) (squareBehind · corner) := by
  rw [arrowAtCorner, every_path_has_one_last_event _ _ _ (in_order.imp fun none => by rw [none]; rfl) (fun e _ => by rw [squareBehind_self]; rfl), actionOf, sum_eq_sumL]
  exact congrArg (fun rest => 1 + sumL rest) (List.map_congr_left fun e _ => Lean.Grind.CommSemiring.mul_comm _ _)

/-- Round one little square, for the total of any action: 3.3.3.4.37's line, read at corners. -/
theorem actionOf_round_little_square (action : Int × Int → K) (log : List (Int × Int)) (u v : Int) :
    actionOf log action (squareBehind · (u + 1, v + 1)) + actionOf log action (squareBehind · (u, v))
      = actionOf log action (squareBehind · (u, v + 1)) + actionOf log action (squareBehind · (u + 1, v)) + actionOf log action (fun e => decide (e = (u, v))) := by
  have alone (reading : Int × Int) : jointAction log action behindOnLine (fun _ (_ : Unit) => false) reading () = actionOf log action (behindOnLine · reading) := by
    rw [jointAction, actionOf]
    exact congrArg List.sum (List.map_congr_left fun e _ => by rw [← behind_either_equal_circK_minus_one, Bool.or_false])
  have line := action_behind_next_reading_on_a_line (u - 1) (v - 1) log action (fun _ (_ : Unit) => false) ()
  simp only [alone, Bool.not_false, Bool.and_true, Int.sub_add_cancel] at line
  simp only [squareBehind, Int.add_sub_cancel]
  rw [line]; constructive_ring

/-- **Round a little square of light, what is left over is what the event inside sends on.** Plain words: take the four corners of a little square on a line, and add the arrows of all paths to each. Next
and before are left and right together, and one thing more: the weight of the event in that square times the arrow at its near corner. If there is no event inside, nothing is left over.
So the corner term of the wave with mass on 4.1.7.4 and the new event's own part on 3.3.3.4.37 are one. It holds for any log on a line, even or not. -/
theorem arrow_goes_round_little_square_of_events (weight : Int × Int → K) {log : List (Int × Int)} (in_order : WrittenInOrder log) (u v : Int) :
    arrowAtCorner weight log (u + 1, v + 1) + arrowAtCorner weight log (u, v)
      = arrowAtCorner weight log (u, v + 1) + arrowAtCorner weight log (u + 1, v) + actionOf log (fun e => weight e * arrowAtCorner weight log e) (fun e => decide (e = (u, v))) := by
  rw [arrowAtCorner_eq_one_add_actionOf weight in_order (u + 1, v + 1), arrowAtCorner_eq_one_add_actionOf weight in_order (u, v), arrowAtCorner_eq_one_add_actionOf weight in_order (u, v + 1),
    arrowAtCorner_eq_one_add_actionOf weight in_order (u + 1, v)]
  have round := actionOf_round_little_square (fun e => weight e * arrowAtCorner weight log e) log u v
  calc _ = 2 + (actionOf log (fun e => weight e * arrowAtCorner weight log e) (squareBehind · (u + 1, v + 1)) + actionOf log (fun e => weight e * arrowAtCorner weight log e) (squareBehind · (u, v))) := by constructive_ring
    _ = _ := by rw [round]; constructive_ring

/-- An event that is written once is counted once. -/
theorem actionOf_eq_of_mem {log : List E} [DecidableEq E] (once : log.Nodup) (action : E → K) {one : E} (among : one ∈ log) : actionOf log action (fun e => decide (e = one)) = action one := by
  have none : ∀ rest : List E, one ∉ rest → actionOf rest action (fun e => decide (e = one)) = 0 := fun rest missing => by
    rw [actionOf, sum_eq_sumL, ← sumL_map_zero rest]
    refine congrArg sumL (List.map_congr_left fun e there => ?_)
    rw [decide_eq_false (show ¬ e = one from fun same => missing (same ▸ there))]; exact Lean.Grind.Semiring.mul_zero _
  induction log with
  | nil => cases among
  | cons first rest known =>
    have apart := List.nodup_cons.1 once
    show action first * countIf (decide (first = one)) + actionOf rest action (fun e => decide (e = one)) = _
    by_cases same : first = one
    · subst same
      rw [none rest apart.1, decide_eq_true rfl]; show action first * 1 + 0 = _; constructive_ring
    · rw [known apart.2 ((List.mem_cons.1 among).resolve_left fun h => same h.symm), decide_eq_false same]; show action first * 0 + _ = _; constructive_ring

/-- **An even log**: one event in every little square between the start and a corner so many steps to the right and so many to the left, none before the start, and all in order. -/
structure EvenLog (log : List (Int × Int)) (right left : Nat) : Prop where
  in_order : WrittenInOrder log
  once : log.Nodup
  every_square : ∀ r < right, ∀ l < left, ((r : Int), (l : Int)) ∈ log
  after_start : ∀ e ∈ log, 0 ≤ e.1 ∧ 0 ≤ e.2

/-- One row of little squares, all as many steps to the right, the latest first. -/
def squaresInRow (right : Nat) : Nat → List (Int × Int)
  | 0 => []
  | left + 1 => ((right : Int), (left : Int)) :: squaresInRow right left

/-- **The little squares of a grid, row after row**, the latest first: an even log of any size. -/
def squaresInRows : Nat → Nat → List (Int × Int)
  | 0, _ => []
  | right + 1, left => squaresInRow right left ++ squaresInRows right left

theorem mem_squaresInRow {r left : Nat} {e : Int × Int} : e ∈ squaresInRow r left ↔ ∃ l < left, e = ((r : Int), (l : Int)) := by
  induction left with
  | zero => exact ⟨fun h => (List.not_mem_nil h).elim, fun ⟨_, h, _⟩ => (Nat.not_lt_zero _ h).elim⟩
  | succ left known =>
    rw [squaresInRow, List.mem_cons, known]
    constructor
    · rintro (h | ⟨l, inside, h⟩)
      · exact ⟨left, Nat.lt_succ_self left, h⟩
      · exact ⟨l, Nat.lt_succ_of_lt inside, h⟩
    · rintro ⟨l, inside, h⟩
      by_cases last : l = left
      · subst last; exact .inl h
      · exact .inr ⟨l, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ inside) last, h⟩

theorem mem_squaresInRows {right left : Nat} {e : Int × Int} : e ∈ squaresInRows right left ↔ ∃ r < right, ∃ l < left, e = ((r : Int), (l : Int)) := by
  induction right with
  | zero => exact ⟨fun h => (List.not_mem_nil h).elim, fun ⟨_, h, _⟩ => (Nat.not_lt_zero _ h).elim⟩
  | succ right known =>
    rw [squaresInRows, List.mem_append, mem_squaresInRow, known]
    constructor
    · rintro (h | ⟨r, inside, h⟩)
      · exact ⟨right, Nat.lt_succ_self right, h⟩
      · exact ⟨r, Nat.lt_succ_of_lt inside, h⟩
    · rintro ⟨r, inside, h⟩
      by_cases last : r = right
      · subst last; exact .inl h
      · exact .inr ⟨r, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ inside) last, h⟩

/-- **There is an even log of every size**: the little squares written row after row. -/
theorem squaresInRows_evenLog (right left : Nat) : EvenLog (squaresInRows right left) right left where
  in_order := by
    have never {later earlier : Int × Int} (le : earlier.1 ≤ later.1) : squareBehind later earlier = false := by
      have not_below : ¬ later.1 ≤ earlier.1 - 1 := fun below => Int.lt_irrefl _ (Int.lt_of_le_of_lt (Int.le_trans le below) (Int.sub_one_lt_of_le (Int.le_refl _)))
      simp only [squareBehind, behindOnLine, not_below, decide_false, Bool.false_and]
    have row (r left : Nat) : WrittenInOrder (squaresInRow r left) := by
      induction left with
      | zero => exact List.Pairwise.nil
      | succ left known => exact List.pairwise_cons.2 ⟨fun e among => by obtain ⟨_, _, same⟩ := mem_squaresInRow.1 among; exact never (same ▸ Int.le_refl _), known⟩
    induction right with
    | zero => exact List.Pairwise.nil
    | succ right known =>
      refine List.pairwise_append.2 ⟨row right left, known, fun later one earlier other => ?_⟩
      obtain ⟨_, _, rfl⟩ := mem_squaresInRow.1 one
      obtain ⟨r, inside, _, _, rfl⟩ := mem_squaresInRows.1 other
      exact never (Int.ofNat_le.2 (Nat.le_of_lt inside))
  once := by
    have row (r left : Nat) : (squaresInRow r left).Nodup := by
      induction left with
      | zero => exact List.nodup_nil
      | succ left known =>
        refine List.nodup_cons.2 ⟨fun among => ?_, known⟩
        obtain ⟨l, inside, same⟩ := mem_squaresInRow.1 among
        exact Nat.lt_irrefl l ((Int.ofNat.inj (Prod.mk.inj same).2) ▸ inside)
    induction right with
    | zero => exact List.nodup_nil
    | succ right known =>
      refine List.nodup_append.2 ⟨row right left, known, fun one first other second same => ?_⟩
      obtain ⟨_, _, rfl⟩ := mem_squaresInRow.1 first
      obtain ⟨r, inside, _, _, again⟩ := mem_squaresInRows.1 second
      exact Nat.lt_irrefl r ((Int.ofNat.inj (Prod.mk.inj (same.trans again)).1) ▸ inside)
  every_square := fun r inside l within => mem_squaresInRows.2 ⟨r, inside, l, within, rfl⟩
  after_start := fun _ among => by obtain ⟨r, _, l, _, rfl⟩ := mem_squaresInRows.1 among; exact ⟨Int.natCast_nonneg r, Int.natCast_nonneg l⟩

/-- Two tables on the grid of light are one if they agree along both edges and go round every little square alike. -/
theorem tables_with_same_edges_and_little_squares_are_equal {right left : Nat} {F G : Nat → Nat → K} (left_edge : ∀ l, F 0 l = G 0 l) (right_edge : ∀ r, F r 0 = G r 0)
    (square : ∀ r < right, ∀ l < left, F r l = G r l → F (r + 1) (l + 1) + F r l - F r (l + 1) - F (r + 1) l = G (r + 1) (l + 1) + G r l - G r (l + 1) - G (r + 1) l) :
    ∀ r ≤ right, ∀ l ≤ left, F r l = G r l := by
  intro r
  induction r with
  | zero => exact fun _ l _ => left_edge l
  | succ r known =>
    intro inside l
    induction l with
    | zero => exact fun _ => right_edge _
    | succ l before =>
      intro within
      have near := known (Nat.le_of_succ_le inside) l (Nat.le_of_succ_le within)
      have beside := known (Nat.le_of_succ_le inside) (l + 1) within
      have below := before (Nat.le_of_succ_le within)
      have round := square r inside l within near
      rw [near, beside, below] at round
      calc F (r + 1) (l + 1) = (F (r + 1) (l + 1) + G r l - G r (l + 1) - G (r + 1) l) - G r l + G r (l + 1) + G (r + 1) l := by constructive_ring
        _ = _ := by rw [round]; constructive_ring

/-- Nothing lies behind the edges of the grid. -/
theorem actionOf_edge {log : List (Int × Int)} (after_start : ∀ e ∈ log, 0 ≤ e.1 ∧ 0 ≤ e.2) (action : Int × Int → K) {corner : Int × Int} (edge : corner.1 = 0 ∨ corner.2 = 0) :
    actionOf log action (squareBehind · corner) = 0 := by
  have below {a : Int} (nonneg : 0 ≤ a) : ¬ a ≤ 0 - 1 := fun le => absurd (Int.le_trans nonneg le) (by decide)
  rw [actionOf, sum_eq_sumL, ← sumL_map_zero log]
  refine congrArg sumL (List.map_congr_left fun e among => ?_)
  have none : squareBehind e corner = false := by
    rcases edge with nought | nought
    · simp only [squareBehind, behindOnLine, nought, below (after_start e among).1, decide_false, Bool.false_and]
    · simp only [squareBehind, behindOnLine, nought, below (after_start e among).2, decide_false, Bool.and_false]
  rw [none]; exact Lean.Grind.Semiring.mul_zero _

/-- **On an even log these paths add up as the zigzags of 4.1.7.4.** Plain words: a zigzag at light speed turns back inside little squares, one after the other. Give each turn back a weight. Then the zigzags to
a corner add up to the same as the paths through the events in those squares. So the wave with mass is a total over the events behind, each once. Formally: Σ over zigzags of weight ^ (turns back) is
`arrowAtCorner` on an `EvenLog`. That zigzags go round a little square is 4.1.7.4's own count. -/
theorem zigzags_add_up_as_paths_through_little_squares {log : List (Int × Int)} {right left : Nat} (even : EvenLog log right left) (weight : K) :
    TurnsMakeTheTick.overZigzags right left (fun turns => weight ^ turns) = arrowAtCorner (fun _ => weight) log (right, left) := by
  refine (tables_with_same_edges_and_little_squares_are_equal (right := right) (left := left) (F := fun r l => arrowAtCorner (fun _ => weight) log ((r : Int), (l : Int))) (G := fun r l => TurnsMakeTheTick.overZigzags r l fun turns => weight ^ turns)
    (fun l => ?_) (fun r => ?_) (fun r inside l within near => ?_) right (Nat.le_refl _) left (Nat.le_refl _)).symm
  · show arrowAtCorner _ log _ = _
    rw [arrowAtCorner_eq_one_add_actionOf _ even.in_order, actionOf_edge even.after_start _ (.inl rfl), TurnsMakeTheTick.overZigzags_zero_left, Lean.Grind.Semiring.pow_zero]; constructive_ring
  · show arrowAtCorner _ log _ = _
    rw [arrowAtCorner_eq_one_add_actionOf _ even.in_order, actionOf_edge even.after_start _ (.inr rfl), TurnsMakeTheTick.overZigzags_right_zero, Lean.Grind.Semiring.pow_zero]; constructive_ring
  · have events := arrow_goes_round_little_square_of_events (fun _ => weight) even.in_order (r : Int) (l : Int)
    rw [actionOf_eq_of_mem even.once _ (even.every_square r inside l within)] at events
    have zigzags := TurnsMakeTheTick.total_of_arrows_goes_round_little_square_of_zigzags weight r l
    show arrowAtCorner _ log ((r : Int) + 1, (l : Int) + 1) + arrowAtCorner _ log ((r : Int), (l : Int)) - arrowAtCorner _ log ((r : Int), (l : Int) + 1) - arrowAtCorner _ log ((r : Int) + 1, (l : Int)) = _
    calc _ = weight * arrowAtCorner (fun _ => weight) log ((r : Int), (l : Int)) := by rw [events]; constructive_ring
      _ = weight * TurnsMakeTheTick.overZigzags r l (fun turns => weight ^ turns) := congrArg (weight * ·) near
      _ = _ := by rw [← zigzags]; constructive_ring

/-! ## 4. Relativity: the events a clock has heard of -/

attribute [local instance] Lean.Grind.Semiring.natCast

/-- How many events an even log has behind a corner: the steps to the right times the steps to the left. -/
theorem number_heard_of_in_even_log {log : List (Int × Int)} {right left : Nat} (even : EvenLog log right left) : actionOf log (fun _ => (1 : K)) (squareBehind · (right, left)) = right * left := by
  refine tables_with_same_edges_and_little_squares_are_equal (right := right) (left := left) (F := fun r l => actionOf log (fun _ => (1 : K)) (squareBehind · ((r : Int), (l : Int)))) (G := fun r l => (r : K) * l)
    (fun l => ?_) (fun r => ?_) (fun r inside l within _ => ?_) right (Nat.le_refl _) left (Nat.le_refl _)
  · show actionOf _ _ _ = _
    rw [actionOf_edge even.after_start _ (.inl rfl), Lean.Grind.Semiring.natCast_zero]; constructive_ring
  · show actionOf _ _ _ = _
    rw [actionOf_edge even.after_start _ (.inr rfl), Lean.Grind.Semiring.natCast_zero]; constructive_ring
  · have round := actionOf_round_little_square (fun _ => (1 : K)) log (r : Int) (l : Int)
    rw [actionOf_eq_of_mem even.once _ (even.every_square r inside l within)] at round
    show actionOf log _ (squareBehind · ((r : Int) + 1, (l : Int) + 1)) + actionOf log _ (squareBehind · ((r : Int), (l : Int))) - actionOf log _ (squareBehind · ((r : Int), (l : Int) + 1)) - actionOf log _ (squareBehind · ((r : Int) + 1, (l : Int))) = _
    rw [round, Lean.Grind.Semiring.natCast_succ, Lean.Grind.Semiring.natCast_succ]; constructive_ring

/-- **Light events are only counted.** Plain words: let an event weigh so little that two of them together weigh nothing. Then a path through two events adds nothing, and the total arrow is one, and the
weight for each event behind. Formally: if w·w = 0, as on the dial of dual numbers, ψ = 1 + w·(number of events behind). -/
theorem arrow_through_light_events_counts_them {weight : K} (light : weight * weight = 0) {log : List (Int × Int)} (in_order : WrittenInOrder log) (corner : Int × Int) :
    arrowAtCorner (fun _ => weight) log corner = 1 + weight * actionOf log (fun _ => 1) (squareBehind · corner) := by
  have sent (e : Int × Int) : weight * arrowAtCorner (fun _ => weight) log e = weight := by
    rw [arrowAtCorner_eq_one_add_actionOf _ in_order, actionOf, sum_eq_sumL,
      show (fun d => weight * arrowAtCorner (fun _ => weight) log d * countIf (squareBehind d e)) = fun d => weight * (arrowAtCorner (fun _ => weight) log d * countIf (squareBehind d e)) from funext fun d => Lean.Grind.Semiring.mul_assoc _ _ _,
      sumL_map_mul]
    calc _ = weight + weight * weight * sumL (log.map fun d => arrowAtCorner (fun _ => weight) log d * countIf (squareBehind d e)) := by constructive_ring
      _ = weight := by rw [light]; constructive_ring
  rw [arrowAtCorner_eq_one_add_actionOf _ in_order]
  simp only [sent]
  rw [actionOf, actionOf, sum_eq_sumL, sum_eq_sumL, ← sumL_map_mul]
  exact congrArg (fun rest => 1 + sumL rest) (List.map_congr_left fun e _ => by constructive_ring)

/-- **A straight clock has heard of its ticks squared.** For relativity. Plain words: take a straight clock of whole ticks whose two light readings are whole numbers of steps, on a log that is even on the grid
of those readings. The events it has heard of since its start are as many as its ticks, squared. So the count is not the clock's time, and it is tied to it. Shape: the rectangle of 4.1.7.2, with an event in
each of its little squares, the places where 4.1.7.4's zigzags can turn back once. The even log is put in by hand, and one log isn't even on the grid of every observer. -/
theorem straight_clock_has_heard_of_its_ticks_squared {c : Fraction} {step : SpeedRuler.V} {ticks right left : Nat} (whole : TicksAlongAPath.WholeTicks c step ticks) (forward : SpeedRuler.plus c step = right)
    (backward : SpeedRuler.minus c step = left) {log : List (Int × Int)} (even : EvenLog log right left) : actionOf log (fun _ => (1 : Fraction)) (squareBehind · (right, left)) = (ticks : Fraction) * ticks := by
  rw [number_heard_of_in_even_log even, ← whole.2.2, forward, backward]

/-- **With light events, the arrow at a straight clock's end holds its ticks squared.** For relativity, and from the last event. Plain words: give each event so little weight that two of them together weigh
nothing. Then the total arrow at the clock's end is one, and the weight for each event it has heard of. Formally: ψ = 1 + w·ticks², for w·w = 0. -/
theorem arrow_through_light_events_holds_ticks_squared {c : Fraction} {step : SpeedRuler.V} {ticks right left : Nat} (whole : TicksAlongAPath.WholeTicks c step ticks) (forward : SpeedRuler.plus c step = right)
    (backward : SpeedRuler.minus c step = left) {log : List (Int × Int)} (even : EvenLog log right left) {weight : K} (light : weight * weight = 0) :
    arrowAtCorner (fun _ => weight) log (right, left) = 1 + weight * (ticks * ticks) := by
  have squared : right * left = ticks * ticks := (OrderedFieldFacts.natCast_inj (α := Fraction)).1 (by rw [OrderedFieldFacts.natCast_mul, OrderedFieldFacts.natCast_mul, ← whole.2.2, forward, backward])
  rw [arrow_through_light_events_counts_them light even.in_order, number_heard_of_in_even_log even, ← Lean.Grind.Semiring.natCast_mul, squared, Lean.Grind.Semiring.natCast_mul]

end OneLastEvent
