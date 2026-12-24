/-
  4.1.6 Causal order: special relativity from which event happened before which
  =============================================================================

  Companion: topics/4__gravity/4_1_6__causal-order/README.md and its checks.py, which checks the same statements in
  exact fractions. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom: it
  uses the plane, the speed and the two light readings of page 4.1.5.

  The picture. An event is a tick and a place. A message can go no faster than c, so from an event the places a
  message can still reach open up like a V: the forward light cone. Event e happened before event f when f lies in e's
  V. Read each event by the two sides of the V, the light readings t + x/c and t − x/c: then e happened before f
  exactly when both readings rise (or stay). That is a vector clock with two entries. A change of frame stretches one
  side and shrinks the other: a squeeze. Everything below is that one picture.

  A. `happened_before_iff_both_readings_rise`; the order is a partial order (`happened_before_refl`, `_trans`,
     `_antisymm`).
  B. What every observer agrees on. `every_frame_keeps_happened_before`: a frame slower than c keeps the order, both
     ways. `not_happened_before_iff_some_clock_disagrees` and `every_clock_agrees_iff_happened_before`: the orders that
     every observer's clock agrees on are exactly happened-before. `concurrent_iff_clocks_disagree` and
     `concurrent_events_share_a_moment`: concurrent events come in either order, or at one moment, depending on the
     frame.
  C. The converse. Take any change of readings L that treats every place and moment alike (`SameEverywhere`) and keeps
     happened-before both ways. `order_keeping_change_is_frame_change`: it is a change of frame slower than c, up to a
     plain stretch and possibly a left-right mirror. Straightness is not assumed: on fractions, treating every place
     alike already makes the map straight (`additive_fraction_map_is_scaling`). Speeds then compose by Einstein's rule
     and the frames' names by the operation (`order_keeping_changes_compose`).
  D. The edges, kept. `kinked_change_keeps_happened_before`: order alone, without "every place alike", lets a kinked
     map through. `plain_stretch_keeps_happened_before`: order can't see the scale. `instant_messages_break_the_order`
     and `instant_order_keeps_one_clock`: with no limit on speed the order is not a partial order, and what keeps it
     has one shared clock (Galileo).
  E. Logs. `logged_before_implies_happened_before`: the order of a log, built only from messages that were sent, sits
     inside the order of signals that could be sent, and can be strictly smaller (`log_can_miss_an_order`).
     `now_is_consistent_cut`: every observer's "everything up to now" is a consistent cut.

  Known mathematics and physics: happened-before is Lamport's (1978), after special relativity; causal order forcing
  the Lorentz group is Alexandrov's and Zeeman's (1964), in more than one space direction and without assuming
  straightness; vector clocks are Fidge's and Mattern's (1988); consistent cuts are Chandy and Lamport's and Mattern's.
  See the page's Known vs new. One line of space only.
-/
import FusedAlgebra.Topics.Lean_4_1_5__SpeedRuler
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers

namespace CausalOrder

open NumberJobs SpeedRuler Moves

/-- **Event**: something that happens at one place at one moment, read by one observer as a clock tick `x` and a ruler
place `y` (page 4.1.5's reading of a step, taken from the observer's own zero).
Distributed systems: an event. Relativity: a point of spacetime. -/
abbrev Event := V

/-- The step from event e to event f: ticks between them and places between them. -/
def gap (e f : Event) : V := ⟨f.x - e.x, f.y - e.y⟩

/-- An event with the zero of clock and ruler moved by a. -/
def move (a e : Event) : Event := ⟨a.x + e.x, a.y + e.y⟩

/-! ## A. Happened before, and the two light readings -/

/-- **Happened before**: a message from e could reach f.
Plain words: the places are no further apart, either way, than a message at speed c covers in the ticks between them.
Formal: f.y − e.y ≤ c·(f.x − e.x) and e.y − f.y ≤ c·(f.x − e.x). An event counts as before itself.
Distributed systems: Lamport's "happened before", for every message that could be sent; causal order.
Relativity: f is in or on the forward light cone of e (the step is timelike or lightlike, to the future). -/
def HappenedBefore (c : Fraction) (e f : Event) : Prop :=
  f.y - e.y ≤ c * (f.x - e.x) ∧ e.y - f.y ≤ c * (f.x - e.x)

instance (c : Fraction) (e f : Event) : Decidable (HappenedBefore c e f) :=
  inferInstanceAs (Decidable (f.y - e.y ≤ c * (f.x - e.x) ∧ e.y - f.y ≤ c * (f.x - e.x)))

/-- **Concurrent**: neither event could have sent the other a message.
Relativity: the step between them is spacelike (each is outside the other's light cone). -/
def Concurrent (c : Fraction) (e f : Event) : Prop := ¬ HappenedBefore c e f ∧ ¬ HappenedBefore c f e

/-- The forward light reading in units of the ruler. -/
theorem plus_times (c : Fraction) (hc : c ≠ 0) (v : V) : plus c v * c = c * v.x + v.y := by
  unfold plus; constructive_arith

/-- The backward light reading in units of the ruler. -/
theorem minus_times (c : Fraction) (hc : c ≠ 0) (v : V) : minus c v * c = c * v.x - v.y := by
  unfold minus; constructive_arith

/-- The two light readings add up to twice the clock. -/
theorem plus_add_minus (c : Fraction) (v : V) : plus c v + minus c v = 2 * v.x := by
  unfold plus minus; constructive_ring

/-- The light readings of a step are the differences of the two events' readings. -/
theorem plus_gap (c : Fraction) (e f : Event) : plus c (gap e f) = plus c f - plus c e := by
  unfold plus gap; simp only; constructive_arith

theorem minus_gap (c : Fraction) (e f : Event) : minus c (gap e f) = minus c f - minus c e := by
  unfold minus gap; simp only; constructive_arith

/-- Scaling both sides of a comparison by a positive number changes nothing. -/
theorem scaled_le_iff {a b k : Fraction} (hk : 0 < k) : a * k ≤ b * k ↔ a ≤ b :=
  ⟨fun h => OrderedFieldFacts.le_of_mul_le_mul_right h hk,
   fun h => yield_product_monotone_in_one_input .weak .first h (OrderedFieldFacts.le_of_lt hk)⟩

/-- **Two readings decide the order.** e happened before f exactly when both light readings rise or stay.
Plain words: stamp each event with two numbers, one for each side of the V. Then "could a message get there?" is
answered by comparing stamps, entry by entry.
Formal: for c > 0, `HappenedBefore c e f` iff plus c e ≤ plus c f and minus c e ≤ minus c f, the product order.
Distributed systems: a vector clock with two entries. Relativity: the causal order in light-cone (null) coordinates. -/
theorem happened_before_iff_both_readings_rise (c : Fraction) (hc : 0 < c) (e f : Event) :
    HappenedBefore c e f ↔ plus c e ≤ plus c f ∧ minus c e ≤ minus c f := by
  have hc0 : c ≠ 0 := OrderedFieldFacts.ne_of_gt hc
  rw [← scaled_le_iff (a := plus c e) hc, ← scaled_le_iff (a := minus c e) hc, plus_times c hc0 e, plus_times c hc0 f,
    minus_times c hc0 e, minus_times c hc0 f]
  unfold HappenedBefore
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by constructive_linarith, by constructive_linarith⟩
  · intro ⟨h1, h2⟩; exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- The same, read on the step: both light readings of the step are at least 0. -/
theorem happened_before_iff_step_in_cone (c : Fraction) (hc : 0 < c) (e f : Event) :
    HappenedBefore c e f ↔ 0 ≤ plus c (gap e f) ∧ 0 ≤ minus c (gap e f) := by
  rw [happened_before_iff_both_readings_rise c hc, plus_gap, minus_gap]
  constructor
  · intro ⟨h1, h2⟩; exact ⟨by constructive_linarith, by constructive_linarith⟩
  · intro ⟨h1, h2⟩; exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- Every event counts as before itself. -/
theorem happened_before_refl (c : Fraction) (e : Event) : HappenedBefore c e e := by
  unfold HappenedBefore; exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- Messages can be passed on: if e could reach f and f could reach g, e could reach g. The two V's stack. -/
theorem happened_before_trans (c : Fraction) {e f g : Event} (h1 : HappenedBefore c e f) (h2 : HappenedBefore c f g) :
    HappenedBefore c e g := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- Two events are one event when both their light readings agree. -/
theorem event_eq_of_equal_readings (c : Fraction) (hc : c ≠ 0) {u v : V} (h1 : plus c u = plus c v)
    (h2 : minus c u = minus c v) : u = v := by
  have a := plus_add_minus c u
  have b := plus_add_minus c v
  rw [h1, h2] at a
  have hx : u.x = v.x := by constructive_linarith
  have d := plus_times c hc u
  have e := plus_times c hc v
  rw [h1, hx] at d
  have hy : u.y = v.y := by constructive_linarith
  exact Pl.ext hx hy

/-- No loops: two events that could each reach the other are one event. With the two facts above, happened-before is
a partial order. This is where a finite c is needed (see `instant_messages_break_the_order`). -/
theorem happened_before_antisymm (c : Fraction) (hc : 0 < c) {e f : Event} (h1 : HappenedBefore c e f)
    (h2 : HappenedBefore c f e) : e = f := by
  rw [happened_before_iff_both_readings_rise c hc] at h1 h2
  exact event_eq_of_equal_readings c (OrderedFieldFacts.ne_of_gt hc) (Fraction.le_antisymm h1.1 h2.1)
    (Fraction.le_antisymm h1.2 h2.2)

/-- What happened before has the earlier clock reading (Lamport's clock condition for the observer's own clock). -/
theorem clock_respects_happened_before (c : Fraction) (hc : 0 < c) {e f : Event} (h : HappenedBefore c e f) :
    e.x ≤ f.x := by
  rw [happened_before_iff_both_readings_rise c hc] at h
  obtain ⟨h1, h2⟩ := h
  have a := plus_add_minus c e
  have b := plus_add_minus c f
  constructive_linarith

/-! ## B. What every observer agrees on -/

/-- **A frame**, given by the value w its tick lands on (page 4.1.5): it stretches both light readings by a positive
amount. `isFrame_iff_slower_than_light` says the same in speeds: its clock runs forward and it is slower than c.
Distributed systems: an observer, or node, with its own clock and ruler. Relativity: an inertial frame reached by an
orthochronous boost, up to a plain stretch. -/
structure IsFrame (c : Fraction) (w : V) : Prop where
  forward : 0 < plus c w
  backward : 0 < minus c w

/-- The frame that stretches the forward light reading by a and the backward one by b. Its speed is
c·(a − b)/(a + b). -/
def frameOfStretches (c a b : Fraction) : V := ⟨(a + b) / 2, c * ((a - b) / 2)⟩

theorem plus_frameOfStretches (c : Fraction) (hc : c ≠ 0) (a b : Fraction) : plus c (frameOfStretches c a b) = a := by
  unfold plus frameOfStretches; simp only; constructive_arith

theorem minus_frameOfStretches (c : Fraction) (hc : c ≠ 0) (a b : Fraction) : minus c (frameOfStretches c a b) = b := by
  unfold minus frameOfStretches; simp only; constructive_arith

theorem isFrame_frameOfStretches (c : Fraction) (hc : c ≠ 0) {a b : Fraction} (ha : 0 < a) (hb : 0 < b) :
    IsFrame c (frameOfStretches c a b) :=
  ⟨by rw [plus_frameOfStretches c hc]; exact ha, by rw [minus_frameOfStretches c hc]; exact hb⟩

/-- A frame's own clock runs forward. -/
theorem IsFrame.clock_pos {c : Fraction} {w : V} (hw : IsFrame c w) : 0 < w.x := by
  have h1 := hw.forward
  have h2 := hw.backward
  have a := plus_add_minus c w
  constructive_linarith

/-- **A frame is exactly an observer slower than light whose clock runs forward.** -/
theorem isFrame_iff_slower_than_light (q c : Fraction) (hq : q * (c * c) = 1) (w : V) :
    IsFrame c w ↔ 0 < w.x ∧ speed w * speed w < c * c := by
  constructor
  · intro hw
    have hx := hw.clock_pos
    refine ⟨hx, (below_light_iff q c hq w (OrderedFieldFacts.ne_of_gt hx)).mpr ?_⟩
    rw [size_is_walls q c hq]
    exact yield_product_keeps_sign_above_zero .strict hw.forward hw.backward
  · intro ⟨hx, hs⟩
    have hp := (below_light_iff q c hq w (OrderedFieldFacts.ne_of_gt hx)).mp hs
    rw [size_is_walls q c hq] at hp
    have a := plus_add_minus c w
    -- the product and the sum of the two stretches are positive, so neither can be at most 0
    have key : ∀ P M : Fraction, 0 < P * M → 0 < P + M → 0 < P := by
      intro P M h1 h2
      refine OrderedFieldFacts.lt_of_le_imp_false fun hP => ?_
      have hM : 0 ≤ M := by constructive_linarith
      have h3 : 0 ≤ -P * M := yield_product_keeps_sign_above_zero .weak (show 0 ≤ -P by constructive_linarith) hM
      have h4 : -P * M = -(P * M) := by constructive_ring
      rw [h4] at h3
      constructive_linarith
    have hsum : 0 < plus c w + minus c w := by constructive_linarith
    refine ⟨key _ _ hp hsum, key (minus c w) (plus c w) ?_ ?_⟩
    · have e : minus c w * plus c w = plus c w * minus c w := by constructive_ring
      rw [e]; exact hp
    · constructive_linarith

/-- **Every frame keeps happened-before, both ways.**
Plain words: if a message could get from one event to the other, every observer slower than light says so too, and if
it could not, every observer says that. The squeeze stretches one side of the V and shrinks the other, and neither
changes a sign.
Formal: for a frame w, `HappenedBefore c (e·w) (f·w)` iff `HappenedBefore c e f`, with e·w the plane's product.
Distributed systems: causal order does not depend on the node that reads it. Relativity: orthochronous boosts keep the
causal order; light cones are the same for all inertial observers. -/
theorem every_frame_keeps_happened_before (q c : Fraction) (hq : q * (c * c) = 1) (hc : 0 < c) {w : V}
    (hw : IsFrame c w) (e f : Event) :
    HappenedBefore c (pmul 0 q e w) (pmul 0 q f w) ↔ HappenedBefore c e f := by
  rw [happened_before_iff_both_readings_rise c hc, happened_before_iff_both_readings_rise c hc,
    plus_mul q c hq e w, plus_mul q c hq f w, minus_mul q c hq e w, minus_mul q c hq f w]
  exact and_congr (scaled_le_iff hw.forward) (scaled_le_iff hw.backward)

/-- **A frame's clock weighs the two light readings**: twice the new clock reading is the forward reading times the
forward stretch plus the backward reading times the backward stretch. Every positive pair of weights is some frame. -/
theorem clock_weighs_light_readings (q c : Fraction) (hq : q * (c * c) = 1) (e w : V) :
    plus c e * plus c w + minus c e * minus c w = 2 * (pmul 0 q e w).x := by
  rw [← plus_mul q c hq e w, ← minus_mul q c hq e w]
  exact plus_add_minus c _

/-- If one number is below 0, some positive weights bring the weighted sum below 0, whatever the other number is.
The weights are written down: M² + 1 on the first and −P on the second; the sum is then P·(M² − M + 1), and
M² − M + 1 is above 0 because four times it is (2M − 1)² + 3. -/
theorem weighted_sum_negative_witness {P : Fraction} (hP : P < 0) (M : Fraction) :
    ∃ a b : Fraction, 0 < a ∧ 0 < b ∧ P * a + M * b < 0 := by
  have hsq := Moves.Missing.sq_nonneg M
  refine ⟨M * M + 1, -P, by constructive_linarith, by constructive_linarith, ?_⟩
  have h1 : 0 < M * M - M + 1 := by
    have h := Moves.Missing.sq_nonneg (2 * M - 1)
    have e : (2 * M - 1) * (2 * M - 1) = 4 * (M * M) - 4 * M + 1 := by constructive_ring
    rw [e] at h
    constructive_linarith
  have h2 : 0 < -P * (M * M - M + 1) :=
    yield_product_keeps_sign_above_zero .strict (show 0 < -P by constructive_linarith) h1
  have e2 : P * (M * M + 1) + M * -P = -(-P * (M * M - M + 1)) := by constructive_ring
  rw [e2]
  generalize -P * (M * M - M + 1) = X at h2 ⊢
  constructive_linarith

/-- Weights that bring the weighted step below 0 are a frame whose clock puts f before e. -/
theorem clock_disagrees_of_weights (q c : Fraction) (hq : q * (c * c) = 1) (hc : 0 < c) {e f : Event} {a b : Fraction}
    (ha : 0 < a) (hb : 0 < b) (h : (plus c f - plus c e) * a + (minus c f - minus c e) * b < 0) :
    ∃ w, IsFrame c w ∧ (pmul 0 q f w).x < (pmul 0 q e w).x := by
  have hc0 : c ≠ 0 := OrderedFieldFacts.ne_of_gt hc
  refine ⟨frameOfStretches c a b, isFrame_frameOfStretches c hc0 ha hb, ?_⟩
  have h1 := clock_weighs_light_readings q c hq e (frameOfStretches c a b)
  have h2 := clock_weighs_light_readings q c hq f (frameOfStretches c a b)
  rw [plus_frameOfStretches c hc0, minus_frameOfStretches c hc0] at h1 h2
  have e1 : (plus c f - plus c e) * a + (minus c f - minus c e) * b
      = (plus c f * a + minus c f * b) - (plus c e * a + minus c e * b) := by constructive_ring
  rw [e1, h1, h2] at h
  constructive_linarith

/-- **Not happened-before means some observer disagrees.** No message could get from e to f exactly when some frame
slower than light sees f strictly earlier than e.
Plain words: outside the V, tilt the frame far enough and the order on the clock turns round. The frame is written
down, not just shown to exist.
Relativity: the relativity of simultaneity, made exact. -/
theorem not_happened_before_iff_some_clock_disagrees (q c : Fraction) (hq : q * (c * c) = 1) (hc : 0 < c)
    (e f : Event) :
    ¬ HappenedBefore c e f ↔ ∃ w, IsFrame c w ∧ (pmul 0 q f w).x < (pmul 0 q e w).x := by
  constructor
  · intro h
    rw [happened_before_iff_both_readings_rise c hc] at h
    -- one of the two light readings falls; that side gets the weight
    have side : plus c f - plus c e < 0 ∨ minus c f - minus c e < 0 := by
      rcases Decidable.em (plus c e ≤ plus c f) with hp | hp
      · right
        have hm := OrderedFieldFacts.lt_of_not_le (fun hm => h ⟨hp, hm⟩)
        constructive_linarith
      · left
        have hp' := OrderedFieldFacts.lt_of_not_le hp
        constructive_linarith
    rcases side with hP | hM
    · obtain ⟨a, b, ha, hb, hab⟩ := weighted_sum_negative_witness hP (minus c f - minus c e)
      exact clock_disagrees_of_weights q c hq hc ha hb hab
    · obtain ⟨a, b, ha, hb, hab⟩ := weighted_sum_negative_witness hM (plus c f - plus c e)
      have e1 : (minus c f - minus c e) * a + (plus c f - plus c e) * b
          = (plus c f - plus c e) * b + (minus c f - minus c e) * a := by constructive_ring
      rw [e1] at hab
      exact clock_disagrees_of_weights q c hq hc hb ha hab
  · intro ⟨w, hw, hlt⟩ h
    have h' := clock_respects_happened_before c hc ((every_frame_keeps_happened_before q c hq hc hw e f).mpr h)
    exact OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le hlt h')

/-- **The order everyone shares is happened-before, and nothing more.** Every observer's clock puts e no later than f
exactly when a message from e could reach f.
Plain words: ask every possible observer which came first. If they all agree, a message could have made the trip; if a
message could make the trip, they all agree.
Distributed systems: causal order is the most that nodes with no shared clock can agree on. Relativity: the causal
order is the intersection of all inertial time orders. -/
theorem every_clock_agrees_iff_happened_before (q c : Fraction) (hq : q * (c * c) = 1) (hc : 0 < c) (e f : Event) :
    (∀ w, IsFrame c w → (pmul 0 q e w).x ≤ (pmul 0 q f w).x) ↔ HappenedBefore c e f := by
  constructor
  · intro h
    refine Decidable.byContradiction fun hn => ?_
    obtain ⟨w, hw, hlt⟩ := (not_happened_before_iff_some_clock_disagrees q c hq hc e f).mp hn
    exact OrderedFieldFacts.lt_irrefl _ (OrderedFieldFacts.lt_of_lt_of_le hlt (h w hw))
  · intro h w hw
    exact clock_respects_happened_before c hc ((every_frame_keeps_happened_before q c hq hc hw e f).mpr h)

/-- **Concurrent events have no order of their own**: e and f are concurrent exactly when one frame sees f first and
another sees e first.
Relativity: for spacelike separation the time order depends on the frame. -/
theorem concurrent_iff_clocks_disagree (q c : Fraction) (hq : q * (c * c) = 1) (hc : 0 < c) (e f : Event) :
    Concurrent c e f ↔ (∃ w, IsFrame c w ∧ (pmul 0 q f w).x < (pmul 0 q e w).x) ∧
      (∃ w, IsFrame c w ∧ (pmul 0 q e w).x < (pmul 0 q f w).x) :=
  and_congr (not_happened_before_iff_some_clock_disagrees q c hq hc e f)
    (not_happened_before_iff_some_clock_disagrees q c hq hc f e)

/-- Two frames mixed with weights s and t. -/
def mixFrames (s t : Fraction) (u v : V) : V := ⟨s * u.x + t * v.x, s * u.y + t * v.y⟩

/-- Frames mix: a positive mix of two frames is a frame. The frames fill a cone. -/
theorem isFrame_mixFrames {c s t : Fraction} {u v : V} (hs : 0 < s) (ht : 0 < t) (hu : IsFrame c u)
    (hv : IsFrame c v) : IsFrame c (mixFrames s t u v) := by
  have e1 : plus c (mixFrames s t u v) = s * plus c u + t * plus c v := by
    unfold plus mixFrames; simp only; constructive_arith
  have e2 : minus c (mixFrames s t u v) = s * minus c u + t * minus c v := by
    unfold minus mixFrames; simp only; constructive_arith
  constructor
  · rw [e1]
    have h1 := yield_product_keeps_sign_above_zero .strict hs hu.forward
    have h2 := yield_product_keeps_sign_above_zero .strict ht hv.forward
    exact OrderedFieldFacts.add_pos_of_pos_of_nonneg h1 (OrderedFieldFacts.le_of_lt h2)
  · rw [e2]
    have h1 := yield_product_keeps_sign_above_zero .strict hs hu.backward
    have h2 := yield_product_keeps_sign_above_zero .strict ht hv.backward
    exact OrderedFieldFacts.add_pos_of_pos_of_nonneg h1 (OrderedFieldFacts.le_of_lt h2)

/-- **Some observer sees concurrent events at the same moment.** One frame sees f first and another sees e first;
slide from the one to the other and the clock difference passes through 0, at a mix that is written down.
Relativity: spacelike separated events are simultaneous in some frame. -/
theorem concurrent_events_share_a_moment (q c : Fraction) (hq : q * (c * c) = 1) (hc : 0 < c) {e f : Event}
    (h : Concurrent c e f) : ∃ w, IsFrame c w ∧ (pmul 0 q e w).x = (pmul 0 q f w).x := by
  obtain ⟨⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩ := (concurrent_iff_clocks_disagree q c hq hc e f).mp h
  have hs : 0 < (pmul 0 q f v).x - (pmul 0 q e v).x := by constructive_linarith
  have ht : 0 < (pmul 0 q e u).x - (pmul 0 q f u).x := by constructive_linarith
  refine ⟨mixFrames _ _ u v, isFrame_mixFrames hs ht hu hv, ?_⟩
  simp only [pmul, mixFrames]
  constructive_ring

/-! ## C. The converse: keeping the order forces the speed rule -/

/-- **The same everywhere**: the change L turns equal steps into equal steps, wherever and whenever they start. No
place and no moment is special.
Physics: homogeneity of space and time; axiom 2's own zero, for the zero of the clock and the ruler. -/
def SameEverywhere (L : Event → Event) : Prop :=
  ∀ a e f : Event, gap (L (move a e)) (L (move a f)) = gap (L e) (L f)

/-- **An adding map of fractions is a scaling**: if g(a + b) = g(a) + g(b) always, then g(x) = x·g(1).
Plain words: if equal steps go to equal steps, then half a step goes to half, a third to a third, and so every fraction
follows from where 1 goes.
Formal: Cauchy's functional equation on the fractions, where no continuity is needed (over the real numbers some
regularity is). The same on whole numbers is `LeaningHelix.additive_is_scaling`. -/
theorem additive_fraction_map_is_scaling (g : Fraction → Fraction) (h : ∀ a b, g (a + b) = g a + g b) (x : Fraction) :
    g x = x * g 1 := by
  have h0 : g 0 = 0 := by
    have h' := h 0 0
    rw [Fraction.add_zero] at h'
    constructive_linarith
  have hneg : ∀ a, g (-a) = -g a := by
    intro a
    have h' := h (-a) a
    rw [Fraction.neg_add_cancel, h0] at h'
    constructive_linarith
  have hnat : ∀ (n : Nat) (a : Fraction), g ((n : Fraction) * a) = (n : Fraction) * g a := by
    intro n a
    induction n with
    | zero =>
      have e : ((0 : Nat) : Fraction) = 0 := rfl
      rw [e, Fraction.zero_mul, Fraction.zero_mul, h0]
    | succ n ih =>
      rw [Fraction.natCast_succ, Fraction.right_distrib, Fraction.right_distrib, h, ih, Fraction.one_mul,
        Fraction.one_mul]
  have hint : ∀ (z : Int) (a : Fraction), g ((z : Fraction) * a) = (z : Fraction) * g a := by
    intro z a
    cases z with
    | ofNat n => exact hnat n a
    | negSucc n =>
      have e : ((Int.negSucc n : Int) : Fraction) = -((n + 1 : Nat) : Fraction) := rfl
      rw [e, OrderedFieldFacts.neg_mul, OrderedFieldFacts.neg_mul, hneg, hnat]
  obtain ⟨p, hp⟩ := Fraction.exists_mk x
  have hd : (p.den : Fraction) ≠ 0 := fun h' =>
    absurd (Fraction.intCast_inj (b := 0) h') (Int.ne_of_gt p.den_pos)
  have h3 : (p.den : Fraction) * x = (p.num : Fraction) := by
    rw [← hp, Fraction.mul_comm]; exact Fraction.mk_mul_den p
  have h1 := hint p.den x
  have h2 := hint p.num 1
  rw [Fraction.mul_one] at h2
  rw [h3, h2] at h1
  apply OrderedFieldFacts.mul_left_cancel_of_ne_zero hd
  rw [← h1, ← Fraction.mul_assoc, h3]

/-- The event with light readings a and b is its forward part moved by its backward part. -/
theorem event_of_readings (c : Fraction) (hc : c ≠ 0) (v : V) :
    v = move (frameOfStretches c (plus c v) 0) (frameOfStretches c 0 (minus c v)) := by
  have m1 : ∀ u w : V, plus c (move u w) = plus c u + plus c w := by
    intro u w; unfold plus move; simp only; constructive_arith
  have m2 : ∀ u w : V, minus c (move u w) = minus c u + minus c w := by
    intro u w; unfold minus move; simp only; constructive_arith
  apply event_eq_of_equal_readings c hc
  · rw [m1, plus_frameOfStretches c hc, plus_frameOfStretches c hc, Fraction.add_zero]
  · rw [m2, minus_frameOfStretches c hc, minus_frameOfStretches c hc, Fraction.add_comm, Fraction.add_zero]

/-- **An adding number weighs the two light readings**: a number φ read off events, with φ(u moved by v) = φ(u) + φ(v),
is the forward reading times φ of the forward unit plus the backward reading times φ of the backward unit. -/
theorem adding_reading_weighs_light_readings (c : Fraction) (hc : c ≠ 0) (φ : V → Fraction)
    (h : ∀ u v, φ (move u v) = φ u + φ v) (v : V) :
    φ v = plus c v * φ (frameOfStretches c 1 0) + minus c v * φ (frameOfStretches c 0 1) := by
  have fwd : ∀ a b, φ (frameOfStretches c (a + b) 0) = φ (frameOfStretches c a 0) + φ (frameOfStretches c b 0) := by
    intro a b
    rw [← h]
    congr 1
    unfold move frameOfStretches
    apply Pl.ext <;> simp only <;> constructive_arith
  have bwd : ∀ a b, φ (frameOfStretches c 0 (a + b)) = φ (frameOfStretches c 0 a) + φ (frameOfStretches c 0 b) := by
    intro a b
    rw [← h]
    congr 1
    unfold move frameOfStretches
    apply Pl.ext <;> simp only <;> constructive_arith
  have h1 := additive_fraction_map_is_scaling (fun a => φ (frameOfStretches c a 0)) fwd (plus c v)
  have h2 := additive_fraction_map_is_scaling (fun a => φ (frameOfStretches c 0 a)) bwd (minus c v)
  simp only at h1 h2
  have h3 := congrArg φ (event_of_readings c hc v)
  rw [h, h1, h2] at h3
  exact h3

/-- **A straight map that keeps the corner keeps its two sides.** Take a map of pairs, (P, M) to
(P·α + M·β, P·γ + M·δ), with the corner "both at least 0" going exactly onto itself, and with its area not turned over
(α·δ − β·γ ≥ 0). Then β = γ = 0 and α, δ > 0: each side of the corner is only stretched.
Plain words: a V that lands exactly on itself can only be stretched along its two sides. If a side leaned inward, some
step from outside the V would land inside.
Formal: a 2 × 2 matrix whose cone of nonnegative vectors is mapped onto itself and that keeps orientation is a positive
diagonal matrix (in general, positive monomial). The proof looks at the two steps (δ, −γ) and (−β, α), which land on
the sides. -/
theorem corner_keeping_map_stretches_the_sides {α β γ δ : Fraction}
    (h : ∀ P M : Fraction, (0 ≤ P * α + M * β ∧ 0 ≤ P * γ + M * δ) ↔ (0 ≤ P ∧ 0 ≤ M))
    (hD : 0 ≤ α * δ - β * γ) : β = 0 ∧ γ = 0 ∧ 0 < α ∧ 0 < δ := by
  have zero_le_one : (0 : Fraction) ≤ 1 := OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one
  have zero_le_zero : (0 : Fraction) ≤ 0 := Fraction.le_refl 0
  -- the two sides land in the corner, so no entry is below 0
  have sideP := (h 1 0).mpr ⟨zero_le_one, zero_le_zero⟩
  have sideM := (h 0 1).mpr ⟨zero_le_zero, zero_le_one⟩
  have hγ : 0 ≤ γ := by have := sideP.2; constructive_linarith
  have hβ : 0 ≤ β := by have := sideM.1; constructive_linarith
  -- (δ, −γ) lands on the first side, so it started in the corner
  have stepP := (h δ (-γ)).mp ⟨by
      have e : δ * α + -γ * β = α * δ - β * γ := by constructive_ring
      rw [e]; exact hD, by
      have e : δ * γ + -γ * δ = 0 := by constructive_ring
      rw [e]; exact zero_le_zero⟩
  -- (−β, α) lands on the second side
  have stepM := (h (-β) α).mp ⟨by
      have e : -β * α + α * β = 0 := by constructive_ring
      rw [e]; exact zero_le_zero, by
      have e : -β * γ + α * δ = α * δ - β * γ := by constructive_ring
      rw [e]; exact hD⟩
  have hγ0 : γ = 0 := by have := stepP.2; constructive_linarith
  have hβ0 : β = 0 := by have := stepM.1; constructive_linarith
  subst hγ0
  subst hβ0
  refine ⟨rfl, rfl, ?_, ?_⟩
  · refine OrderedFieldFacts.lt_of_le_imp_false fun hle => ?_
    have k := ((h (-1) 0).mp ⟨by constructive_linarith, by constructive_linarith⟩).1
    constructive_linarith
  · refine OrderedFieldFacts.lt_of_le_imp_false fun hle => ?_
    have k := ((h 0 (-1)).mp ⟨by constructive_linarith, by constructive_linarith⟩).2
    constructive_linarith

/-- The mirror swaps the two light readings. -/
theorem plus_mirror (c : Fraction) (z : V) : plus c (mirror 0 z) = minus c z := by
  unfold plus minus mirror; simp only; constructive_arith

theorem minus_mirror (c : Fraction) (z : V) : minus c (mirror 0 z) = plus c z := by
  unfold plus minus mirror; simp only; constructive_arith

/-- **Keeping the order forces the squeeze.** Let L be any change of readings that is the same everywhere and keeps
happened-before both ways. Then L is a change of frame slower than light (a squeeze of the two light readings, times a
plain stretch), or such a change seen in a left-right mirror.
Plain words: start from nothing but "which event could have caused which" and "no place or moment is special". The
only changes of view left are the ones special relativity allows.
Formal: for c > 0, there is a frame w with gap (L e) (L f) = (gap e f)·w for all events, or the same followed by
y ↦ −y. The two alternatives are the two orientations; no other split is made.
Not assumed: that L is straight (it follows from "the same everywhere" on fractions), that L can be undone, or any speed
rule. Not settled by order: the plain stretch (`plain_stretch_keeps_happened_before`).
Relativity: the Alexandrov–Zeeman theorem that causality implies the Lorentz group, on one line of space with
homogeneity assumed. -/
theorem order_keeping_change_is_frame_change (q c : Fraction) (hq : q * (c * c) = 1) (hc : 0 < c)
    (L : Event → Event) (same : SameEverywhere L)
    (keeps : ∀ e f, HappenedBefore c (L e) (L f) ↔ HappenedBefore c e f) :
    (∃ w, IsFrame c w ∧ ∀ e f, gap (L e) (L f) = pmul 0 q (gap e f) w) ∨
      (∃ w, IsFrame c w ∧ ∀ e f, gap (L e) (L f) = mirror 0 (pmul 0 q (gap e f) w)) := by
  have hc0 : c ≠ 0 := OrderedFieldFacts.ne_of_gt hc
  let o : Event := ⟨0, 0⟩
  -- the step that a step v becomes, wherever it starts
  let G : V → V := fun v => gap (L o) (L v)
  have move_o : ∀ e : Event, move e o = e := by
    intro e; exact Pl.ext (Fraction.add_zero e.x) (Fraction.add_zero e.y)
  have move_gap : ∀ e f : Event, move e (gap e f) = f := by
    intro e f
    apply Pl.ext
    · show e.x + (f.x - e.x) = f.x; constructive_ring
    · show e.y + (f.y - e.y) = f.y; constructive_ring
  have gap_o : ∀ v : V, gap o v = v := by
    intro v
    apply Pl.ext
    · show v.x - 0 = v.x; constructive_ring
    · show v.y - 0 = v.y; constructive_ring
  have step : ∀ e f : Event, gap (L e) (L f) = G (gap e f) := by
    intro e f
    have s := same e o (gap e f)
    rw [move_o, move_gap] at s
    exact s
  have adds : ∀ u v : V, G (move u v) = move (G u) (G v) := by
    intro u v
    have s := same u o v
    rw [move_o] at s
    have sx : (L (move u v)).x - (L u).x = (L v).x - (L o).x := congrArg Pl.x s
    have sy : (L (move u v)).y - (L u).y = (L v).y - (L o).y := congrArg Pl.y s
    apply Pl.ext
    · show (L (move u v)).x - (L o).x = ((L u).x - (L o).x) + ((L v).x - (L o).x); constructive_linarith
    · show (L (move u v)).y - (L o).y = ((L u).y - (L o).y) + ((L v).y - (L o).y); constructive_linarith
  have addP : ∀ u v, plus c (G (move u v)) = plus c (G u) + plus c (G v) := by
    intro u v; rw [adds]; unfold plus move; simp only; constructive_arith
  have addM : ∀ u v, minus c (G (move u v)) = minus c (G u) + minus c (G v) := by
    intro u v; rw [adds]; unfold minus move; simp only; constructive_arith
  -- so the new light readings weigh the old ones
  have readP := adding_reading_weighs_light_readings c hc0 (fun v => plus c (G v)) addP
  have readM := adding_reading_weighs_light_readings c hc0 (fun v => minus c (G v)) addM
  simp only at readP readM
  generalize plus c (G (frameOfStretches c 1 0)) = α at readP
  generalize plus c (G (frameOfStretches c 0 1)) = β at readP
  generalize minus c (G (frameOfStretches c 1 0)) = γ at readM
  generalize minus c (G (frameOfStretches c 0 1)) = δ at readM
  -- and the corner "both readings at least 0" lands exactly on itself
  have corner : ∀ P M : Fraction, (0 ≤ P * α + M * β ∧ 0 ≤ P * γ + M * δ) ↔ (0 ≤ P ∧ 0 ≤ M) := by
    intro P M
    have k := keeps o (frameOfStretches c P M)
    rw [happened_before_iff_step_in_cone c hc (L o), happened_before_iff_step_in_cone c hc o, gap_o] at k
    have rP := readP (frameOfStretches c P M)
    have rM := readM (frameOfStretches c P M)
    rw [plus_frameOfStretches c hc0, minus_frameOfStretches c hc0] at rP rM k
    rw [← rP, ← rM]
    exact k
  rcases Fraction.le_total 0 (α * δ - β * γ) with hD | hD
  · -- the sides are kept: a squeeze
    left
    obtain ⟨hβ, hγ, hα, hδ⟩ := corner_keeping_map_stretches_the_sides corner hD
    refine ⟨frameOfStretches c α δ, isFrame_frameOfStretches c hc0 hα hδ, fun e f => ?_⟩
    rw [step]
    apply event_eq_of_equal_readings c hc0
    · rw [readP, plus_mul q c hq, plus_frameOfStretches c hc0, hβ]; constructive_ring
    · rw [readM, minus_mul q c hq, minus_frameOfStretches c hc0, hγ]; constructive_ring
  · -- the sides are swapped: the same argument with the two new readings exchanged
    right
    obtain ⟨hδ, hα, hγ, hβ⟩ := corner_keeping_map_stretches_the_sides (α := γ) (β := δ) (γ := α) (δ := β)
      (fun P M => Iff.trans and_comm (corner P M)) (by
        have e : γ * β - δ * α = -(α * δ - β * γ) := by constructive_ring
        rw [e]
        generalize α * δ - β * γ = D at hD ⊢
        constructive_linarith)
    refine ⟨frameOfStretches c γ β, isFrame_frameOfStretches c hc0 hγ hβ, fun e f => ?_⟩
    rw [step]
    apply event_eq_of_equal_readings c hc0
    · rw [readP, plus_mirror, minus_mul q c hq, minus_frameOfStretches c hc0, hα]; constructive_ring
    · rw [readM, minus_mirror, plus_mul q c hq, plus_frameOfStretches c hc0, hδ]; constructive_ring

/-- Two frames in a row are a frame: positive stretches multiply to positive stretches. -/
theorem isFrame_chain (q c : Fraction) (hq : q * (c * c) = 1) {w₁ w₂ : V} (h₁ : IsFrame c w₁) (h₂ : IsFrame c w₂) :
    IsFrame c (pmul 0 q w₁ w₂) :=
  ⟨by rw [plus_mul q c hq]; exact yield_product_keeps_sign_above_zero .strict h₁.forward h₂.forward,
   by rw [minus_mul q c hq]; exact yield_product_keeps_sign_above_zero .strict h₁.backward h₂.backward⟩

/-- **So speeds compose by Einstein's rule, and the frames' names by the operation.** Two order-keeping changes in a
row, with frames w₁ and w₂ from `order_keeping_change_is_frame_change`, are one change with frame w₁·w₂. Its speed is
(v₁ + v₂)/(1 + v₁·v₂/c²) (stated without division), it is again slower than light, and the one-number names
(lift − 1)/k compose by a ∘ₖ b = a + b + k·a·b.
Plain words: "which came first", kept by every observer, is enough to get the speed limit and the rule for adding
speeds. -/
theorem order_keeping_changes_compose (q c k : Fraction) (hq : q * (c * c) = 1) (hk : k ≠ 0)
    (L₁ L₂ : Event → Event) {w₁ w₂ : V} (h₁ : IsFrame c w₁) (h₂ : IsFrame c w₂)
    (e₁ : ∀ e f, gap (L₁ e) (L₁ f) = pmul 0 q (gap e f) w₁)
    (e₂ : ∀ e f, gap (L₂ e) (L₂ f) = pmul 0 q (gap e f) w₂) :
    (∀ e f, gap (L₂ (L₁ e)) (L₂ (L₁ f)) = pmul 0 q (gap e f) (pmul 0 q w₁ w₂)) ∧
      speed (pmul 0 q w₁ w₂) * (1 + q * speed w₁ * speed w₂) = speed w₁ + speed w₂ ∧
      speed (pmul 0 q w₁ w₂) * speed (pmul 0 q w₁ w₂) < c * c ∧
      (lift c (pmul 0 q w₁ w₂) - 1) / k = CircleOp.circK k ((lift c w₁ - 1) / k) ((lift c w₂ - 1) / k) := by
  have hx₁ : w₁.x ≠ 0 := OrderedFieldFacts.ne_of_gt h₁.clock_pos
  have hx₂ : w₂.x ≠ 0 := OrderedFieldFacts.ne_of_gt h₂.clock_pos
  have h₁₂ := isFrame_chain q c hq h₁ h₂
  refine ⟨?_, ?_, ((isFrame_iff_slower_than_light q c hq _).mp h₁₂).2, ?_⟩
  · intro e f
    rw [e₂, e₁, turns_chain]
  · apply einstein q w₁ w₂ hx₁ hx₂
    intro h0
    have hx : (pmul 0 q w₁ w₂).x = w₁.x * w₂.x * (1 + q * speed w₁ * speed w₂) := by
      unfold speed; simp only [pmul]; constructive_arith
    rw [h0, Fraction.mul_zero] at hx
    exact OrderedFieldFacts.ne_of_gt h₁₂.clock_pos hx
  · exact ruler_is_operation q c k hq hk w₁ w₂ (OrderedFieldFacts.ne_of_gt h₁.backward)
      (OrderedFieldFacts.ne_of_gt h₂.backward)

/-! ## D. The edges -/

/-- **Order can't see the scale.** A plain stretch by s > 0, which makes every clock and ruler count s times as much,
is a frame at rest, so it keeps happened-before. What fixes the scale is page 4.1.5's `size_one_of_no_time_direction`,
not order. Relativity: causal structure fixes the metric only up to a scale. -/
theorem plain_stretch_keeps_happened_before (q c : Fraction) (hq : q * (c * c) = 1) (hc : 0 < c) {s : Fraction}
    (hs : 0 < s) (e f : Event) :
    speed ⟨s, 0⟩ = 0 ∧ (HappenedBefore c (pmul 0 q e ⟨s, 0⟩) (pmul 0 q f ⟨s, 0⟩) ↔ HappenedBefore c e f) := by
  have hs0 : s ≠ 0 := OrderedFieldFacts.ne_of_gt hs
  refine ⟨by unfold speed; simp only; constructive_arith, every_frame_keeps_happened_before q c hq hc ⟨?_, ?_⟩ e f⟩
  · have e1 : plus c ⟨s, 0⟩ = s := by unfold plus; simp only; constructive_arith
    rw [e1]; exact hs
  · have e1 : minus c ⟨s, 0⟩ = s := by unfold minus; simp only; constructive_arith
    rw [e1]; exact hs

/-- A line with a kink at 0: twice as steep above 0 as below. -/
def kink (x : Fraction) : Fraction := if 0 ≤ x then 2 * x else x

/-- The kinked line still only goes up. -/
theorem kink_le_iff (x y : Fraction) : kink x ≤ kink y ↔ x ≤ y := by
  unfold kink
  rcases Decidable.em (0 ≤ x) with hx | hx <;> rcases Decidable.em (0 ≤ y) with hy | hy
  · rw [if_pos hx, if_pos hy]; constructor <;> intro h <;> constructive_linarith
  · rw [if_pos hx, if_neg hy]
    have hy' := OrderedFieldFacts.lt_of_not_le hy
    constructor <;> intro h <;> constructive_linarith
  · rw [if_neg hx, if_pos hy]
    have hx' := OrderedFieldFacts.lt_of_not_le hx
    constructor <;> intro h <;> constructive_linarith
  · rw [if_neg hx, if_neg hy]

/-- Kink each light reading on its own. -/
def kinkedChange (c : Fraction) (e : Event) : Event := frameOfStretches c (kink (plus c e)) (kink (minus c e))

/-- **Order alone is not enough on one line.** Kinking each light reading keeps happened-before both ways, yet it is
no change of frame: it doesn't treat every place and moment alike.
Plain words: along one line of space, any two rising rulers for the two sides of the V keep the order, straight or not.
So `SameEverywhere` can't be dropped here. With more than one direction of space it can (Zeeman 1964); that is not
proved here. -/
theorem kinked_change_keeps_happened_before (c : Fraction) (hc : 0 < c) :
    (∀ e f, HappenedBefore c (kinkedChange c e) (kinkedChange c f) ↔ HappenedBefore c e f) ∧
      ¬ SameEverywhere (kinkedChange c) := by
  have hc0 : c ≠ 0 := OrderedFieldFacts.ne_of_gt hc
  constructor
  · intro e f
    rw [happened_before_iff_both_readings_rise c hc, happened_before_iff_both_readings_rise c hc]
    unfold kinkedChange
    rw [plus_frameOfStretches c hc0, plus_frameOfStretches c hc0, minus_frameOfStretches c hc0,
      minus_frameOfStretches c hc0]
    exact and_congr (kink_le_iff _ _) (kink_le_iff _ _)
  · intro same
    have s := congrArg (plus c) (same ⟨1, 0⟩ ⟨-1, 0⟩ ⟨0, 0⟩)
    rw [plus_gap, plus_gap] at s
    unfold kinkedChange at s
    rw [plus_frameOfStretches c hc0, plus_frameOfStretches c hc0, plus_frameOfStretches c hc0,
      plus_frameOfStretches c hc0] at s
    have r1 : plus c (move ⟨1, 0⟩ ⟨0, 0⟩) = 1 := by unfold plus move; simp only; constructive_arith
    have r2 : plus c (move ⟨1, 0⟩ ⟨-1, 0⟩) = 0 := by unfold plus move; simp only; constructive_arith
    have r3 : plus c (⟨0, 0⟩ : V) = 0 := by unfold plus; simp only; constructive_arith
    have r4 : plus c (⟨-1, 0⟩ : V) = -1 := by unfold plus; simp only; constructive_arith
    rw [r1, r2, r3, r4] at s
    exact absurd s (by decide_closed)

/-- **With instant messages there is no order between places.** If a message may take no time at all, two different
events at one tick could each reach the other: the order has a loop. A finite speed of messages is what makes
happened-before a partial order. -/
theorem instant_messages_break_the_order :
    ∃ e f : Event, e ≠ f ∧ e.x ≤ f.x ∧ f.x ≤ e.x :=
  ⟨⟨0, 0⟩, ⟨0, 1⟩, fun h => absurd (congrArg Pl.y h) (by decide_closed), Fraction.le_refl 0, Fraction.le_refl 0⟩

/-- **Instant messages give one shared clock.** A straight clock rule t' = t·a + x·b that keeps "not earlier" both ways
has b = 0 and a > 0: every observer's clock agrees up to units. That is Galileo's and Newton's shared time, the case
with no speed limit. -/
theorem instant_order_keeps_one_clock {a b : Fraction} (h : ∀ t x : Fraction, 0 ≤ t * a + x * b ↔ 0 ≤ t) :
    b = 0 ∧ 0 < a := by
  have h1 := (h 0 1).mpr (Fraction.le_refl 0)
  have h2 := (h 0 (-1)).mpr (Fraction.le_refl 0)
  have hb : b = 0 := by constructive_linarith
  refine ⟨hb, OrderedFieldFacts.lt_of_le_imp_false fun ha => ?_⟩
  have k := (h (-1) 0).mp (by constructive_linarith)
  constructive_linarith

/-! ## E. Logs: messages that were sent -/

/-- **Logged before**: there is a chain of recorded links from e to f. A link is a next step on one node, or a
message sent and received.
Distributed systems: happened-before of an actual run, the reflexive and transitive closure of its links; what a log
can show. Relativity: a causal chain that really occurred. -/
inductive LoggedBefore (link : Event → Event → Prop) (e : Event) : Event → Prop
  | refl : LoggedBefore link e e
  | step {f g : Event} : LoggedBefore link e f → link f g → LoggedBefore link e g

/-- **A log's order sits inside the order of signals.** If every recorded link is one a signal could have made, then
whatever the log puts before is before for every observer. -/
theorem logged_before_implies_happened_before (c : Fraction) {link : Event → Event → Prop}
    (possible : ∀ e f, link e f → HappenedBefore c e f) {e f : Event} (h : LoggedBefore link e f) :
    HappenedBefore c e f := by
  induction h with
  | refl => exact happened_before_refl c e
  | step _ hl ih => exact happened_before_trans c ih (possible _ _ hl)

/-- **The log's order can be smaller.** With nothing sent, two ticks at one place are ordered by signals that could be
sent but not by the log. "Could have caused" is wider than "is recorded as having caused". -/
theorem log_can_miss_an_order (c : Fraction) (hc : 0 < c) :
    ∃ e f : Event, HappenedBefore c e f ∧ ¬ LoggedBefore (fun _ _ => False) e f := by
  refine ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨?_, ?_⟩, ?_⟩
  · show (0 : Fraction) - 0 ≤ c * (1 - 0); constructive_linarith
  · show (0 : Fraction) - 0 ≤ c * (1 - 0); constructive_linarith
  · have only_self : ∀ {e f : Event}, LoggedBefore (fun _ _ => False) e f → f = e := by
      intro e f h
      cases h with
      | refl => rfl
      | step _ hl => exact hl.elim
    intro h
    exact absurd (congrArg Pl.x (only_self h)) (by decide_closed)

/-- **Consistent cut**: a set of events that holds the past of each of its members.
Distributed systems: a consistent global state, what a correct snapshot records. Relativity: a past set. Order theory:
a down-set (page 4.4.24). -/
def IsConsistentCut (before : Event → Event → Prop) (S : Event → Prop) : Prop :=
  ∀ e f, before e f → S f → S e

/-- **Every observer's now is a consistent cut.** All the events up to tick τ on a frame's clock hold the past of each
of their members. Different frames cut differently, and every one of the cuts is consistent. -/
theorem now_is_consistent_cut (q c : Fraction) (hq : q * (c * c) = 1) (hc : 0 < c) {w : V} (hw : IsFrame c w)
    (τ : Fraction) : IsConsistentCut (HappenedBefore c) (fun e => (pmul 0 q e w).x ≤ τ) := by
  intro e f h hf
  exact Fraction.le_trans (clock_respects_happened_before c hc
    ((every_frame_keeps_happened_before q c hq hc hw e f).mpr h)) hf

/-- A cut that is consistent for signals is consistent for every log: fewer links ask for less. -/
theorem consistent_cut_for_signals_is_for_log (c : Fraction) {link : Event → Event → Prop}
    (possible : ∀ e f, link e f → HappenedBefore c e f) {S : Event → Prop}
    (h : IsConsistentCut (HappenedBefore c) S) : IsConsistentCut (LoggedBefore link) S :=
  fun e f he hf => h e f (logged_before_implies_happened_before c possible he) hf

end CausalOrder
