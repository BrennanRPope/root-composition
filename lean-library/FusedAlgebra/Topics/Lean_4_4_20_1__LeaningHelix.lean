/-
  4.4.20.1 A leaning helix: is a particle's speed the tilt of its clock?
  =====================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_20__grown-helix/4_4_20_1__leaning-helix/README.md.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`; its numbers are the repo's own fractions
  (`Moves.Fraction`) with the choice-free provers, and besides those it imports only the shared `sq_nonneg` lemma (one
  proof per fact, Dec 17, 2026).

  A lean of a clock's time direction is a pair (a, b): the new time direction is a·(time) + b·(space), and its speed
  is b / a. Two ways to lean: circular (a² + b² = r², the way axiom 6's turns turn) or hyperbolic (a² − b² = 1).

  A. `circ_speed_unbounded`, `circ_clock_fast`: a circular lean has no speed limit (b / a passes any N, at whole-number
     points) and makes a moving clock run fast.
  B. `hyper_speed_below_one`, `hyper_clock_slow`, `hyper_compose`: a hyperbolic lean keeps every speed below 1, makes a
     moving clock run slow, and leans compose by multiplying, staying hyperbolic (speeds add as (u + v)/(1 + uv)).
  C. `tilted_phase`, `mass_shell`: a clock that turns at rate w along its own leaning time τ = a·t − b·x has, read in
     the frame, frequency w·a and a wave across space with wavenumber w·b, and (w·a)² − (w·b)² = w²: de Broglie's
     matter wave and the mass shell.
  D. `Wall`: is the operation's own wall the hyperbolic lean? With lift s (s = 1 + d, d an element of the circle
     operation; s = (1 + v)/(1 − v), Doppler factor squared, Relativity.dop_lift), the speed is v = (s − 1)/(s + 1).
     `light_iff_wall`: v = −1 exactly at the wall s = 0. `below_light_iff`: |v| < 1 exactly when s > 0;
     `past_wall`: |v| > 1 across it. `lean_hyperbola`: the lean (a, b) with a² = (s + 1)²/(4s), b² = (s − 1)²/(4s)
     is hyperbolic, a² − b² = 1. `clock_stops_near_wall`: the clock rate 1/a² = 4s/(s + 1)² goes below any ε
     near the wall. `undo_flips`: the undo s ↦ 1/s turns v into −v, so the other light speed sits at s = ∞, which no
     element reaches. `forced_hyperbola`: a real lean that stretches one light-cone axis by s and shrinks the other
     by 1/s (as the operation multiplies lifts) keeps no circle, only the hyperbola P·M (s² ≠ 1).
     Composition is velocity addition: Relativity.dop_vel.
  E. `Spin`: a spinning particle that moves, with its spin axis at any angle. `boost_keeps`,
     `turn_keeps`: one form, t² − x² − y² − z², is kept by the hyperbolic lean (time with space) and by a circular
     turn (space with space): one minus sign holds both. `propeller_commutes`: a turn about the direction of motion
     and the lean commute (a clean helix). `wheel_fails`: a turn across the motion and the lean don't commute; order
     matters. `loops_iff`: the path loops backward exactly when the rim speed's share along the motion, c = R·w·sin
     (tilt), reaches the travel speed v. `lift_sizes_multiply`, `turns_stay_turns`: a complex lift's size multiplies
     (the lean, C114) while its unit part stays a turn: one complex value carries a lean and a turn about one axis.
     `centre_writer_ignores_turn`: a writer at the centre can't show the turn in its path; only an offset can.
     `light_writer_stays_light`, `light_rim_always_loops`: a writer circling at light speed (zitterbewegung's rim)
     moves at light in every frame and, with a crosswise axis, always loops.
     `moller_shift`, `moller_inside`: a spinning body's centre of energy, seen leaning across its spin at speed v, sits
     v·S/M off its centre, inside Møller's disc of radius S/M (Møller 1949); for spin ħ/2 that radius is ħ/(2mc),
     zitterbewegung's offset.
  F. In `Spin`, at the wall. `rest_any_axis`: at rest any turn keeps the
     motion. `light_keeps_along`, `light_moved_across`: at light speed only a turn about the motion keeps it.
     `wall_writer_centred`: a writer turning off the centre of something moving at light would pass light, whatever
     the axis, so at the wall the offset is zero. `turning_share_is_clock`: a light-speed writer's turning share is
     the clock rate 1/γ.
  G. `Shape`: does a particle's shape set the writer's offset?. `disc_inside`: a body turning with
     no part past light has spin at most M·R·c, so its spin disc S/(M c) fits inside it (Møller's minimum size).
     `edge_iff`: the writer sits on the edge only for a ring, all its mass at the rim, rim at light speed.
     `mass_times_size`: a knot held by a stretch cost A·L and a twist cost B/L has mass times size 2B, set by the
     twist strength alone. `twist_floor`: so the spin disc fitting inside puts a floor S·c ≤ 2B on the twist strength.
  H. `Front`: why would the writer always move at light speed?. Step 1, `cone_and_edge`: in the
     operation's self-writing log (in logarithms, with or without a mass term μ) a one-cell change is zero beyond n
     cells after n rows and exactly its full size at both edges: the front moves exactly one cell per row.
     `mass_stays_behind`: with mass the change also leaves content at its centre, behind the front. Step 2,
     `same_units`, `front_is_wall`: reading a lift as the ratio of the log's two signal coordinates, the wall's speed
     formula gives cells per row, and the wall is the log's front. `swap_is_neg`, `swap_fixes_only_wall`: swapping
     space and time is s ↦ −s on lifts, and only the wall is left alone. Step 3 as a zigzag, `zigzag_speed`,
     `zigzag_clock`: a writer moving only at light speed, R rows right and L left, has lift R/L, mean speed
     (R − L)/(R + L) and clock rate squared 4RL/(R + L)².
  I. `Zigzag`: closing the gap. `channel_rule`, `channel_rule_left`: each channel of a light-speed zigzag (keep weight
     a, turn weight b, values in the Gaussian rationals) obeys next + two-back = a·(both neighbours) exactly when
     a² − b² = 1, with no same-cell term. `circle_turn_fits`: the circle's turn (a = cos, b = i·sin) meets it.
     `real_turn_grows`: a real turn weight forces a² > 1, so a uniform field grows instead of turning (no ordinary
     mass). `parity`: any rule of that shape keeps a change on the light-speed lattice. `log_mass_not_zigzag`: the
     log's mass rule breaks that parity, so it is not a light-speed zigzag in any form.
  J. In `Zigzag`, whole-number powers only. `whole_circle_turns`: with whole-number weights the circle's turn has
     cos θ = ±1 (never turn) or 0 (always turn). `always_turning_still`: always turning, a piece never travels.
     `channel_rule_any`: next + (a² − b²)·(two back) = a·(neighbours) for any weights. `pythagorean_rule`: keep 3,
     turn 4i gives next + 25·(two back) = 3·(neighbours), whole numbers. `divide_growth`: dividing out the steady
     growth 5 per tick leaves the time-symmetric zigzag with cos θ = 3/5. `back_needs_roots`: run back, it divides by 25.
  K. In `Zigzag`, is the growth only a change of units? `additive_is_scaling`: in the log, where the operation is
     adding, the only change of units is scaling. `selfPow_lift`, `selfPow_hom`: scaling by a whole n is composing every
     value with itself n times, and that respects the operation. `same_tick_ratio`: a factor shared by every cell drops
     out of every comparison within one tick. `no_fifth_root`: in whole numbers the ×5 can't be undone (no y with
     y⁵ = 2). So the growth is a change of units, one tick to the next, that the operation builds forward only.
  L. In `Zigzag`, no grid. The speed along a direction (c, s) of the plane
     is c·σx + s·σy. `speed_one_every_way`: along every direction, not only the grid's axes, it squares to 1, so a
     measured speed is always ±1. `every_way_forces`: asking that along two axes and one diagonal already forces the
     two speeds to anticommute (`expand_sq`). `mass_shell_plane`: with a mass term σz, H² = p² + q² + m².
     `hyper_mass_no_gap`: a mass term squaring to −1 gives p² + q² − m², no gap. `mass_turns_speed`: mass turns the
     speed along x into the y direction, which a line doesn't have, so on a line the turn shows as a flip.
     `mass_turn_is_circle`: the turn carries the x speed to the speed along the direction turned by the double angle,
     still light speed: a circle. `plane_is_full`: with three space directions and a mass, two components can't hold
     it (anything anticommuting with σx, σy, σz is zero), so space needs four (Dirac).
  M. In `Zigzag`, the turning arrays built from turns and their undo. A value
     is a point of the plane z; a turn multiplies by a unit w; its undo is `undo` (the inverse on the circle,
     `undo_is_inverse`). `flip w` = turn by w after undo. `flip_twice`: along every direction the flip done twice is
     nothing (light speed every way). `flips_anticommute`: perpendicular flips anticommute. `two_flips_turn`: two flips
     make the quarter turn. `quarter_flip`, `quarter_twice`: the quarter turn anticommutes with every flip and squares
     to −1. `built_wave`: G = a·flip_x + b·flip_y + m·quarter done twice is a² + b² − m², the wave rule with mass m.
     `speed_is_flip`: the speed along (c, s) is the flip along c + i·s.
  N. In `Zigzag`, full space from two copies of the plane. A value is a pair of
     plane values. `s1`, `s2`, `s3`: three speed flips, each a plane flip inside the copies joined with a sign, a swap or
     nothing across them; `mt`: the mass turn. `space_flip_twice`: along every direction of the sphere the speed flip
     done twice is nothing. The mass turn done twice is −1 (proved as `NumberJobs.complex_in_join`). `space_wave` (now in
     `Lean_4_4_20_1__MassReading.lean`, built on 0.4.4.1's complex slice): the rule done twice is
     a² + b² + c² − m², the wave rule with mass in full space. `one_plane_too_small`: no map on one plane anticommutes
     with both flips and the quarter turn, so the second copy is needed.
  O. In `Zigzag`, is the join forced?. `no_turn_one`, `no_turn_three`: on one or three
     real parts nothing squares to −1 (`det_sq`: a 3 × 3 determinant of a square is a square), so no mass turn fits an
     odd count. With `one_plane_too_small`, four real parts, two planes, is the smallest that works.
  P. In `Zigzag`, the join is the only one. `Works`: four maps of pairs that
     respect sums and scaling, three flips squaring to 1, a mass turn squaring to −1, every two anticommuting.
     `works_has_seed`: every working system has a nonzero w with E1 w = w and E4 w = E2 w. `emb_intertwines`: from
     that seed, coordinates map to values so that each Eᵢ acts as the standard Sᵢ, a fixed signed swap of four
     coordinates. `emb_injective`: that map loses nothing. `holds_standard` puts the three together; `built_works`:
     finding 16's join is a working system. That the faithful copy fills all four parts (an injective linear map of
     four numbers is onto) is rank–nullity, cited, not in core Lean.
  Q. `Doppler`: a velocity named by its Doppler factor D ≥ 0 (Bondi's k), lift D², so every quantity stays rational.
     `speed D` is the size of `Wall.speed (D²)`. `below_iff`: speed < 1 exactly when D > 0; `light_iff_wall`: speed = 1
     exactly at the wall D = 0; `speed_pos`: off rest the speed is positive. `rate D = 2D/(D² + 1)` is the clock rate:
     `rate_pos`, and `rate_sq`: rate² = 1 − speed². `compose_is_operation`: multiplying Doppler factors is the
     operation on the elements (D² − 1)/k. These answer Reality Check's L1 (light speed) and L5 (clock rate) in
     lean-library/RootCompositionRealityCheck.lean.
  R. In `Zigzag`, the off-centre writer in the built rule (finding 21: the off-centre spin tied into
     quantum, through the grainy average). `off1`–`off3`: the offset directions mt∘sᵢ; `off_twice`: each done twice
     is nothing, so `offset_size`: the offset R = off/(2m) has R² = 1/(4m²), the radius ħ/(2mc). `speed_turns` and
     `offset_turns_back`: under the rest rule G = m·mt the speed and the offset turn into each other at rate 2m, in
     every direction: a circle gone round at light speed. `spinZ` = ½·mt∘s1∘s2: `spin_half` (readings ±½),
     `spin_kept` (kept at rest), `spin_turns_flips`. `loop_twice_spin`: m·(R_x s_y − R_y s_x) = 2·spinZ, which read
     as a current loop is g = 2 (reading borrowed). `dot`, `flips_mirror`, `mass_skew`, `mass_keeps_size`: the
     flips are mirrors and the mass turn is skew, so the rest rule keeps the sum of squares.
  S. `Walker`: the massive writer lasts and moves (finding 22; Reality Check's M1, "something that lasts and moves").
     Each cell holds a right part and a left part; one tick turns them (keep c, turn s, c² + s² = 1) and steps them
     apart. `coin_keeps`: the turn keeps each cell's weight; `step_keeps`: one tick keeps the total weight on a ring of
     any size (it lasts). `tick_square`: a plane wave's tick obeys U² = 2·c·cos k·U − 1, so cos ω = c·cos k.
     `speed_below`: with a turn weight (c² < 1) no wave's squared group speed c²(1 − p²)/(1 − c²p²) passes c² < 1;
     `speed_top`: it reaches c at cos k = 0; `speed_rest`: 0 at cos k = 1; `massless_light`: with no turn weight every
     moving wave goes at light speed. Known: Feynman checkerboard, quantum walks. Rests on axiom 6's tick and axiom 7 (flagged).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Topics.Lean_1_4_3__CornerWeights
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
namespace LeaningHelix

/-! ## A. A circular lean: no speed limit, and moving clocks run fast -/

/-- On the circle a² + b² = r² (whole numbers) the speed b / a passes any N. -/
theorem circ_speed_unbounded (N : Int) (hN : 0 ≤ N) :
    ∃ a b r : Int, a * a + b * b = r * r ∧ 0 < a ∧ N * a < b := by
  refine ⟨2 * (2 * N + 2), (2 * N + 2) * (2 * N + 2) - 1, (2 * N + 2) * (2 * N + 2) + 1, by constructive_arith, by constructive_linarith_cases, ?_⟩
  have e : (2 * N + 2) * (2 * N + 2) - 1 - N * (2 * (2 * N + 2)) = 4 * N + 3 := by constructive_arith
  constructive_linarith_cases

/-- A circular lean shortens the frame's time per tick of the moving clock: a < r, so it runs fast. -/
theorem circ_clock_fast (a b r : Int) (h : a * a + b * b = r * r) (hb : b ≠ 0) : a * a < r * r := by
  have : 0 < b * b := by
    rcases Int.lt_or_gt_of_ne hb with hb | hb
    · have := Int.mul_pos (Int.neg_pos_of_neg hb) (Int.neg_pos_of_neg hb); rw [Int.neg_mul_neg] at this; exact this
    · exact Int.mul_pos hb hb
  constructive_linarith_cases

/-! ## B. A hyperbolic lean: every speed below 1, moving clocks run slow -/

/-- On the hyperbola a² − b² = 1 the speed b / a stays below 1: b² < a². -/
theorem hyper_speed_below_one (a b : Moves.Fraction) (h : a * a - b * b = 1) : b * b < a * a := by constructive_arith

/-- A hyperbolic lean (a > 0) stretches the frame's time per tick of the moving clock: a ≥ 1, so it runs slow. -/
theorem hyper_clock_slow (a b : Moves.Fraction) (h : a * a - b * b = 1) (ha : 0 < a) : 1 ≤ a := by
  have hb : 0 ≤ b * b := by
    rcases OrderedFieldFacts.le_total (a := 0) (b := b) with hb | hb
    · exact OrderedFieldFacts.mul_nonneg hb hb
    · have := OrderedFieldFacts.mul_nonneg (show 0 ≤ -b by constructive_arith) (show 0 ≤ -b by constructive_arith)
      constructive_arith
  rcases OrderedFieldFacts.le_total (a := 1) (b := a) with h1 | h1
  · exact h1
  · have m : a * a ≤ a * 1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left h1 (OrderedFieldFacts.le_of_lt ha)
    constructive_arith

/-- Two hyperbolic leans compose by multiplying and stay on the hyperbola. -/
theorem hyper_compose (a₁ b₁ a₂ b₂ : Moves.Fraction) (h₁ : a₁ * a₁ - b₁ * b₁ = 1) (h₂ : a₂ * a₂ - b₂ * b₂ = 1) :
    (a₁ * a₂ + b₁ * b₂) * (a₁ * a₂ + b₁ * b₂) - (a₁ * b₂ + b₁ * a₂) * (a₁ * b₂ + b₁ * a₂) = 1 := by
  have e : (a₁ * a₂ + b₁ * b₂) * (a₁ * a₂ + b₁ * b₂) - (a₁ * b₂ + b₁ * a₂) * (a₁ * b₂ + b₁ * a₂)
      = (a₁ * a₁ - b₁ * b₁) * (a₂ * a₂ - b₂ * b₂) := by constructive_arith
  rw [e, h₁, h₂]; constructive_arith

/-! ## C. The leaning clock's phase: a matter wave on the mass shell -/

/-- The moving clock's own time, read at frame time t and place x. -/
def ownTime (a b t x : Moves.Fraction) : Moves.Fraction := a * t - b * x

/-- Read in the frame, the clock's phase w·τ climbs at rate w·a in time and falls at rate w·b across space. -/
theorem tilted_phase (w a b t x d : Moves.Fraction) :
    w * ownTime a b (t + d) x - w * ownTime a b t x = (w * a) * d ∧
    w * ownTime a b t (x + d) - w * ownTime a b t x = -((w * b) * d) := by
  simp only [ownTime]; constructor <;> constructive_arith

/-- Frequency w·a and wavenumber w·b sit on the mass shell: (w·a)² − (w·b)² = w². -/
theorem mass_shell (w a b : Moves.Fraction) (h : a * a - b * b = 1) :
    (w * a) * (w * a) - (w * b) * (w * b) = w * w := by
  have e : (w * a) * (w * a) - (w * b) * (w * b) = w * w * (a * a - b * b) := by constructive_arith
  rw [e, h]; constructive_arith

/-! ## D. The operation's wall is the hyperbolic lean's light speed -/

namespace Wall

/-- The speed of the lean with lift s: v = (s − 1)/(s + 1). -/
def speed (s : Moves.Fraction) : Moves.Fraction := (s - 1) / (s + 1)

/-- The speed is light (−1) exactly at the operation's wall s = 0. -/
theorem light_iff_wall (s : Moves.Fraction) (h : s + 1 ≠ 0) : speed s = -1 ↔ s = 0 := by
  unfold speed
  constructor
  · intro e
    have : (s - 1) / (s + 1) * (s + 1) = -1 * (s + 1) := by rw [e]
    rw [OrderedFieldFacts.div_mul_cancel h] at this; constructive_arith
  · intro e; subst e; constructive_arith

/-- Below light exactly on the wall's near side: (s − 1)² < (s + 1)² iff s > 0. -/
theorem below_light_iff (s : Moves.Fraction) : (s - 1) * (s - 1) < (s + 1) * (s + 1) ↔ 0 < s := by
  constructor <;> intro h <;> constructive_arith

/-- Across the wall (s < 0) the speed passes light. -/
theorem past_wall (s : Moves.Fraction) (h : s < 0) : (s + 1) * (s + 1) < (s - 1) * (s - 1) := by constructive_arith

/-- The lean is hyperbolic: (s + 1)²/(4s) − (s − 1)²/(4s) = 1. -/
theorem lean_hyperbola (s : Moves.Fraction) (h : s ≠ 0) :
    (s + 1) * (s + 1) / (4 * s) - (s - 1) * (s - 1) / (4 * s) = 1 := by
  have h4 : 4 * s ≠ 0 := by constructive_arith
  constructive_arith

/-- Near the wall the moving clock's rate squared, 4s/(s + 1)², falls below any ε: the clock stops at light. -/
theorem clock_stops_near_wall (ε : Moves.Fraction) (hε : 0 < ε) :
    ∃ s : Moves.Fraction, 0 < s ∧ 4 * s < ε * ((s + 1) * (s + 1)) := by
  refine ⟨ε / 8, by constructive_arith, ?_⟩
  have h1 : 0 ≤ ε / 8 := by constructive_arith
  have h2 : 1 ≤ (ε / 8 + 1) * (ε / 8 + 1) := by
    have := OrderedFieldFacts.mul_nonneg h1 h1; constructive_arith
  have h3 : ε * 1 ≤ ε * ((ε / 8 + 1) * (ε / 8 + 1)) := OrderedFieldFacts.mul_le_mul_of_nonneg_left h2 (by constructive_arith)
  constructive_arith

/-- The undo 1/s reverses the speed: the other light speed sits at s = ∞. -/
theorem undo_flips (s : Moves.Fraction) (h : s ≠ 0) (h1 : s + 1 ≠ 0) : speed (1 / s) = -speed s := by
  unfold speed
  have e1 : 1 / s - 1 = (1 - s) / s := by constructive_arith
  have e2 : 1 / s + 1 = (1 + s) / s := by constructive_arith
  rw [e1, e2]; constructive_arith

/-- A real squeeze (P, M) ↦ (sP, M/s) with s² ≠ 1 keeps a quadratic form only if it is β·P·M: no circle, only the hyperbola. -/
theorem forced_hyperbola (s α β γ : Moves.Fraction) (hs : s ≠ 0) (h1 : s * s ≠ 1)
    (keep : ∀ P M : Moves.Fraction, α * (s * P) * (s * P) + β * (s * P) * (M / s) + γ * (M / s) * (M / s)
                          = α * P * P + β * P * M + γ * M * M) :
    α = 0 ∧ γ = 0 := by
  have hα := keep 1 0
  have hγ := keep 0 1
  simp only [OrderedFieldFacts.mul_zero, OrderedFieldFacts.zero_mul, OrderedFieldFacts.add_zero, OrderedFieldFacts.zero_add, OrderedFieldFacts.mul_one] at hα hγ
  constructor
  · have : α * (s * s - 1) = 0 := by constructive_arith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
    · exact h
    · exact absurd (by constructive_arith) h1
  · have e : γ * (1 / s) * (1 / s) * (s * s) = γ := by
      have : (1 / s) * s = 1 := by rw [OrderedFieldFacts.div_mul_cancel hs]
      constructive_arith
    have : γ * (1 - s * s) = 0 := by
      have h2 : s * s * (γ * (1 / s) * (1 / s)) = s * s * γ := by rw [hγ]
      constructive_arith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
    · exact h
    · exact absurd (by constructive_arith) h1

end Wall

/-! ## E. The spin axis at any angle: one form holds the circle and the hyperbola -/

namespace Spin

/-- An event: time and three space directions (light = 1). -/
structure Ev where
  t : Moves.Fraction
  x : Moves.Fraction
  y : Moves.Fraction
  z : Moves.Fraction

/-- The hyperbolic lean along x, (a, b) with a² − b² = 1 for a real lean. -/
def boost (a b : Moves.Fraction) (p : Ev) : Ev := ⟨a * p.t + b * p.x, b * p.t + a * p.x, p.y, p.z⟩
/-- A turn about the direction of motion x (a propeller), (c, s) with c² + s² = 1. -/
def turnAlong (c s : Moves.Fraction) (p : Ev) : Ev := ⟨p.t, p.x, c * p.y - s * p.z, s * p.y + c * p.z⟩
/-- A turn about z, across the motion (a wheel rolling along x). -/
def turnAcross (c s : Moves.Fraction) (p : Ev) : Ev := ⟨p.t, c * p.x - s * p.y, s * p.x + c * p.y, p.z⟩
/-- The one form both keep: t² − x² − y² − z². -/
def interval (p : Ev) : Moves.Fraction := p.t * p.t - p.x * p.x - p.y * p.y - p.z * p.z

/-- A turn about the direction of motion commutes with the lean: the path is a clean helix. -/
theorem propeller_commutes (a b c s : Moves.Fraction) (p : Ev) :
    boost a b (turnAlong c s p) = turnAlong c s (boost a b p) := by
  simp only [boost, turnAlong]

/-- A turn across the motion does not commute with the lean (b ≠ 0, s ≠ 0): order matters. -/
theorem wheel_fails (a b c s : Moves.Fraction) (hb : b ≠ 0) (hs : s ≠ 0) :
    boost a b (turnAcross c s ⟨0, 0, 1, 0⟩) ≠ turnAcross c s (boost a b ⟨0, 0, 1, 0⟩) := by
  intro h
  have := congrArg Ev.t h
  simp only [boost, turnAcross] at this
  have : b * s = 0 := by constructive_arith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with h | h
  · exact hb h
  · exact hs h

/-- The lean keeps the form (time with space: a hyperbola). -/
theorem boost_keeps (a b : Moves.Fraction) (h : a * a - b * b = 1) (p : Ev) : interval (boost a b p) = interval p := by
  simp only [interval, boost]
  have e : (a * p.t + b * p.x) * (a * p.t + b * p.x) - (b * p.t + a * p.x) * (b * p.t + a * p.x)
      = (a * a - b * b) * (p.t * p.t - p.x * p.x) := by constructive_arith
  rw [h] at e; constructive_arith

/-- The turn keeps the same form (space with space: a circle). -/
theorem turn_keeps (c s : Moves.Fraction) (h : c * c + s * s = 1) (p : Ev) : interval (turnAcross c s p) = interval p := by
  simp only [interval, turnAcross]
  have e : (c * p.x - s * p.y) * (c * p.x - s * p.y) + (s * p.x + c * p.y) * (s * p.x + c * p.y)
      = (c * c + s * s) * (p.x * p.x + p.y * p.y) := by constructive_arith
  rw [h] at e; constructive_arith

/-- The path runs backward somewhere (a loop) exactly when the rim's share along the motion reaches the travel speed: some u in [−1, 1] gives v − c·u ≤ 0 iff v ≤ c. -/
theorem loops_iff (v c : Moves.Fraction) (hc : 0 ≤ c) :
    (∃ u : Moves.Fraction, -1 ≤ u ∧ u ≤ 1 ∧ v - c * u ≤ 0) ↔ v ≤ c := by
  constructor
  · rintro ⟨u, -, hu, h⟩
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left hu hc
    constructive_arith
  · intro h; exact ⟨1, by decide, by decide, by constructive_arith⟩

/-- A complex lift's size squared multiplies: the size part composes as the lean does. -/
theorem lift_sizes_multiply (p q r w : Moves.Fraction) :
    (p * r - q * w) * (p * r - q * w) + (p * w + q * r) * (p * w + q * r)
      = (p * p + q * q) * (r * r + w * w) := by constructive_arith

/-- Unit complex lifts compose to unit lifts: the angle part stays a turn. -/
theorem turns_stay_turns (p q r w : Moves.Fraction) (h₁ : p * p + q * q = 1) (h₂ : r * r + w * w = 1) :
    (p * r - q * w) * (p * r - q * w) + (p * w + q * r) * (p * w + q * r) = 1 := by
  rw [lift_sizes_multiply, h₁, h₂]; constructive_arith

/-- The writer's place at one moment: the centre has moved vt along x, the writer sits R off it on the turn (c, s). -/
def writer (vt R c s : Moves.Fraction) : Ev := ⟨0, vt + R * c, R * s, 0⟩

/-- A writer at the centre (R = 0) is where it is whatever the turn: the turn can't show in the path. -/
theorem centre_writer_ignores_turn (vt c s c' s' : Moves.Fraction) : writer vt 0 c s = writer vt 0 c' s' := by
  simp only [writer, OrderedFieldFacts.zero_mul, OrderedFieldFacts.add_zero]

/-- A writer circling at light speed in the particle's own frame (rim velocity (1, −s, c, 0) with c² + s² = 1) moves at
light speed in every frame: its path is a light-speed helix around the centre's slower path. -/
theorem light_writer_stays_light (a b c s : Moves.Fraction) (h : a * a - b * b = 1) (hcs : c * c + s * s = 1) :
    interval (boost a b ⟨1, -s, c, 0⟩) = 0 := by
  rw [boost_keeps a b h]; simp only [interval]; constructive_arith

/-- With the rim at light speed (c = 1) and any travel speed below light, a crosswise axis always loops. -/
theorem light_rim_always_loops (v : Moves.Fraction) (hv : v < 1) : ∃ u : Moves.Fraction, -1 ≤ u ∧ u ≤ 1 ∧ v - 1 * u ≤ 0 :=
  (loops_iff v 1 (by decide)).mpr (by constructive_arith)

/-- A body's energy E, momentum p along x, and angular momentum in 1 + 2 dimensions: J⁰ˣ, J⁰ʸ (minus energy times the
centre of energy, at t = 0) and Jˣʸ (the spin). -/
structure Body where
  E : Moves.Fraction
  p : Moves.Fraction
  j0x : Moves.Fraction
  j0y : Moves.Fraction
  jxy : Moves.Fraction

/-- The hyperbolic lean along x acting on a body (the tensor rule J'^{μν} = Λ^μ_α Λ^ν_β J^{αβ}, with a² − b² = 1). -/
def leanBody (a b : Moves.Fraction) (B : Body) : Body :=
  ⟨a * B.E + b * B.p, b * B.E + a * B.p, (a * a - b * b) * B.j0x, a * B.j0y + b * B.jxy, b * B.j0y + a * B.jxy⟩

/-- **The centre of mass moves off centre (Møller's shift).** A body at rest with its centre of energy at the origin and
spin S, seen leaning at speed v = b / a across its spin, has its centre of energy at y = −v·S/M: the offset that the
writer of finding 7 carries. -/
theorem moller_shift (a b M S : Moves.Fraction) (ha : a ≠ 0) (hM : M ≠ 0) :
    -(leanBody a b ⟨M, 0, 0, 0, S⟩).j0y / (leanBody a b ⟨M, 0, 0, 0, S⟩).E = -(b / a) * (S / M) := by
  simp only [leanBody]
  have : a * M ≠ 0 := by intro h; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h with h | h <;> contradiction
  constructive_arith

/-- A nonzero square is positive. -/
theorem sq_pos' {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
    [Lean.Grind.OrderedRing α] [DecidableLE α] (x : α) (h : x ≠ 0) : 0 < x * x := by
  rcases OrderedFieldFacts.le_total (a := 0) (b := x) with h' | h'
  · have hx : 0 < x := by constructive_arith
    exact OrderedFieldFacts.mul_pos hx hx
  · have hx : 0 < -x := by constructive_arith
    have := OrderedFieldFacts.mul_pos hx hx; constructive_arith

/-- The shift stays inside the disc of radius S / M (Møller's radius, S/(Mc)): at speeds below light it is smaller. -/
theorem moller_inside (a b M S : Moves.Fraction) (h : b * b < a * a) (ha : a ≠ 0) :
    (b / a) * (S / M) * ((b / a) * (S / M)) < (S / M) * (S / M) ∨ S / M = 0 := by
  by_cases hS : S / M = 0
  · exact Or.inr hS
  · left
    have hq : (b / a) * (b / a) < 1 := by
      have e : (b / a) * (b / a) = (b * b) / (a * a) := by constructive_arith
      have ha2 : 0 < a * a := sq_pos' a ha
      rw [e]
      have hm : b * b / (a * a) * (a * a) = b * b := OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.ne_of_gt ha2)
      apply OrderedFieldFacts.lt_of_le_imp_false; intro h1
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 (OrderedFieldFacts.le_of_lt ha2)
      constructive_arith
    have hs2 : 0 < (S / M) * (S / M) := sq_pos' _ hS
    have := OrderedFieldFacts.mul_lt_mul_of_pos_right hq hs2
    constructive_arith

/-- At rest (momentum (1, 0, 0, 0)) every turn keeps the motion as it is: the spin axis can point any way. -/
theorem rest_any_axis (c s c' s' : Moves.Fraction) :
    turnAlong c s ⟨1, 0, 0, 0⟩ = ⟨1, 0, 0, 0⟩ ∧ turnAcross c' s' ⟨1, 0, 0, 0⟩ = ⟨1, 0, 0, 0⟩ := by
  simp only [turnAlong, turnAcross, OrderedFieldFacts.mul_zero, OrderedFieldFacts.add_zero]
  constructor <;> congr 1 <;> constructive_arith

/-- At light speed (momentum (1, 1, 0, 0)) a turn about the direction of motion keeps the motion: a propeller. -/
theorem light_keeps_along (c s : Moves.Fraction) : turnAlong c s ⟨1, 1, 0, 0⟩ = ⟨1, 1, 0, 0⟩ := by
  simp only [turnAlong, OrderedFieldFacts.mul_zero, OrderedFieldFacts.add_zero]
  congr 1 <;> constructive_arith

/-- At light speed a turn across the motion swings the motion itself: no wheel or Frisbee. -/
theorem light_moved_across (c s : Moves.Fraction) (hs : s ≠ 0) : turnAcross c s ⟨1, 1, 0, 0⟩ ≠ ⟨1, 1, 0, 0⟩ := by
  intro h
  have := congrArg Ev.y h
  simp only [turnAcross] at this
  exact hs (by constructive_arith)

-- `sqn` (A square is never negative): same statement as `Moves.Missing.sq_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- **At the wall the writer has to sit at the centre.** If the centre moves at light speed (1 along x) and the writer adds a turning velocity u, then u and its half-turn opposite −u can't both keep the writer at or below light unless u = 0, for every axis, propeller included. -/
theorem wall_writer_centred (ux uy uz : Moves.Fraction)
    (h₁ : (1 + ux) * (1 + ux) + uy * uy + uz * uz ≤ 1)
    (h₂ : (1 - ux) * (1 - ux) + uy * uy + uz * uz ≤ 1) :
    ux = 0 ∧ uy = 0 ∧ uz = 0 := by
  have a := Moves.Missing.sq_nonneg ux
  have b := Moves.Missing.sq_nonneg uy
  have c := Moves.Missing.sq_nonneg uz
  have hx : ux * ux = 0 := by constructive_arith
  have hy : uy * uy = 0 := by constructive_arith
  have hz : uz * uz = 0 := by constructive_arith
  refine ⟨?_, ?_, ?_⟩
  · rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero hx with h | h <;> exact h
  · rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero hy with h | h <;> exact h
  · rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero hz with h | h <;> exact h

/-- A writer at light speed splits its speed between travel v and turning: the turning share squared, 1 − v², is the moving clock's rate squared, 1/a² (a = γ). At rest it all turns (the rim at light speed); at the wall nothing is left to turn. -/
theorem turning_share_is_clock (a b : Moves.Fraction) (h : a * a - b * b = 1) (ha : a ≠ 0) :
    1 - (b / a) * (b / a) = 1 / (a * a) := by
  have : a * a ≠ 0 := by intro h'; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h' with h' | h' <;> contradiction
  constructive_arith

end Spin

/-! ## G. The shape holds the spin disc -/

namespace Shape

/-- Møller's minimum size: a body of mass `M`, outer radius `R`, turning at rate `w` with no part
past light (`R * w ≤ c`) and moment `I ≤ M R²`, has spin `S = I w` with `S ≤ M R c`, so its spin
disc `S / (M c)` fits inside it. -/
theorem disc_inside (I M R w c : Moves.Fraction) (hR : 0 ≤ R) (hM : 0 ≤ M) (hw : 0 ≤ w)
    (hI : I ≤ M * R * R) (hRw : R * w ≤ c) : I * w ≤ M * R * c := by
  have h1 : I * w ≤ (M * R * R) * w := OrderedFieldFacts.mul_le_mul_of_nonneg_right hI hw
  have hMR : 0 ≤ M * R := OrderedFieldFacts.mul_nonneg hM hR
  have h2 : (M * R) * (R * w) ≤ (M * R) * c := OrderedFieldFacts.mul_le_mul_of_nonneg_left hRw hMR
  have e : (M * R * R) * w = (M * R) * (R * w) := by constructive_arith
  constructive_arith

/-- The writer sits on the body's edge (spin disc as wide as the body) only for a ring, all of
its mass at the rim (`I = M R²`), turning with its rim at light speed (`R w = c`). -/
theorem edge_iff (I M R w c : Moves.Fraction) (hR : 0 < R) (hM : 0 < M) (hc : 0 < c) (hw : 0 ≤ w)
    (hI : I ≤ M * R * R) (hRw : R * w ≤ c) :
    I * w = M * R * c ↔ (I = M * R * R ∧ R * w = c) := by
  constructor
  · intro h
    have hMR : 0 < M * R := OrderedFieldFacts.mul_pos hM hR
    have h1 : I * w ≤ (M * R * R) * w := OrderedFieldFacts.mul_le_mul_of_nonneg_right hI hw
    have h2 : (M * R) * (R * w) ≤ (M * R) * c := OrderedFieldFacts.mul_le_mul_of_nonneg_left hRw (by constructive_arith)
    have e : (M * R * R) * w = (M * R) * (R * w) := by constructive_arith
    have tight2 : (M * R) * (R * w) = (M * R) * c := by constructive_arith
    have hrw : R * w = c := by
      have z : (M * R) * (R * w - c) = 0 := by constructive_arith
      rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with h' | h' <;> constructive_arith
    have wpos : 0 < w := by
      rcases OrderedFieldFacts.lt_or_eq_of_le hw with h' | h'
      · exact h'
      · subst h'; constructive_arith
    have tight1 : I * w = (M * R * R) * w := by constructive_arith
    have hi : I = M * R * R := by
      have z : (I - M * R * R) * w = 0 := by constructive_arith
      rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with h' | h' <;> constructive_arith
    exact ⟨hi, hrw⟩
  · rintro ⟨hi, hrw⟩
    subst hi
    have e : (M * R * R) * w = (M * R) * (R * w) := by constructive_arith
    rw [e, hrw]

/-- A knot whose size `L` is held by a stretch cost `A L` and a twist cost `B / L` (Derrick's
balance, `A L = B / L`) has mass times size `E L = 2 B`: the twist strength alone sets it. -/
theorem mass_times_size (A B L E : Moves.Fraction) (hL : L ≠ 0) (bal : A * L = B / L)
    (hE : E = A * L + B / L) : E * L = 2 * B := by
  subst hE
  have : B / L * L = B := OrderedFieldFacts.div_mul_cancel hL
  constructive_arith

/-- So the spin disc fitting inside the knot (`S ≤ E L / c`, units with mass `E / c²`) puts a
floor on the twist strength: `S c ≤ 2 B`. -/
theorem twist_floor (A B L E S c : Moves.Fraction) (hL : L ≠ 0) (bal : A * L = B / L)
    (hE : E = A * L + B / L) (inside : S * c ≤ E * L) : S * c ≤ 2 * B := by
  rw [mass_times_size A B L E hL bal hE] at inside
  exact inside

end Shape

/-! ## H. The writer and the log's front -/

namespace Front

/-- The operation's self-writing log in logarithms of the lifts (4.4.20, H11, H12): a cell's next entry is its two
neighbours' entries minus its own entry one row back, minus `μ` times its own current entry (the mass term; `μ = 0`
is the massless log). Rows 0 and 1 are given. -/
def lg (μ : Int) (r0 r1 : Int → Int) : Nat → Int → Int
  | 0, i => r0 i
  | 1, i => r1 i
  | n + 2, i => lg μ r0 r1 (n + 1) (i - 1) + lg μ r0 r1 (n + 1) (i + 1) - μ * lg μ r0 r1 (n + 1) i - lg μ r0 r1 n i

/-- The rule is additive, so the difference of two runs is the run of the differences. -/
theorem lg_add (μ : Int) (a0 a1 b0 b1 : Int → Int) :
    ∀ n i, lg μ (fun j => a0 j + b0 j) (fun j => a1 j + b1 j) n i = lg μ a0 a1 n i + lg μ b0 b1 n i
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, i => by
    simp only [lg]
    rw [lg_add μ a0 a1 b0 b1 (n + 1) (i - 1), lg_add μ a0 a1 b0 b1 (n + 1) (i + 1),
      lg_add μ a0 a1 b0 b1 (n + 1) i, lg_add μ a0 a1 b0 b1 n i]
    constructive_arith

/-- A change of size `d` at cell 0 in row 1, nothing else. -/
def bump (d : Int) (j : Int) : Int := if j = 0 then d else 0

/-- Massless, a change leaves nothing at its centre two rows on; with mass it leaves `−μ d` there: content at rest,
inside the cone, behind the front. -/
theorem mass_stays_behind (μ d : Int) : lg μ (fun _ => 0) (bump d) 2 0 = -(μ * d) := by
  simp [lg, bump]

/-- Inside the cone and outside it: at row n + 1 the change is zero beyond n cells, and it is exactly `d` at
both edges, n cells left and right. So the front moves exactly one cell per row and carries the change whole. -/
theorem cone_and_edge (μ d : Int) :
    ∀ n : Nat, (∀ i : Int, (n : Int) < i ∨ i < -(n : Int) → lg μ (fun _ => 0) (bump d) (n + 1) i = 0) ∧
      lg μ (fun _ => 0) (bump d) (n + 1) n = d ∧ lg μ (fun _ => 0) (bump d) (n + 1) (-(n : Int)) = d
  | 0 => by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi; simp only [lg, bump]; split <;> constructive_linarith_cases
    · simp [lg, bump]
    · simp [lg, bump]
  | n + 1 => by
    obtain ⟨out, eR, eL⟩ := cone_and_edge μ d n
    have out2 : ∀ i : Int, (n : Int) < i ∨ i < -(n : Int) → lg μ (fun _ => 0) (bump d) (n + 1) i = 0 := out
    -- row n: zero beyond n - 1 cells (for n ≥ 1), all of row 0 is zero
    have prev : ∀ i : Int, (n : Int) - 1 < i ∨ i < -((n : Int) - 1) → lg μ (fun _ => 0) (bump d) n i = 0 := by
      intro i hi
      cases n with
      | zero => simp [lg]
      | succ m =>
        obtain ⟨outm, _, _⟩ := cone_and_edge μ d m
        exact outm i (by push_cast at hi ⊢; constructive_linarith_cases)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      show lg μ (fun _ => 0) (bump d) (n + 1) (i - 1) + lg μ (fun _ => 0) (bump d) (n + 1) (i + 1)
          - μ * lg μ (fun _ => 0) (bump d) (n + 1) i - lg μ (fun _ => 0) (bump d) n i = 0
      rw [out2 (i - 1) (by push_cast at hi; constructive_linarith_cases), out2 (i + 1) (by push_cast at hi; constructive_linarith_cases),
        out2 i (by push_cast at hi; constructive_linarith_cases), prev i (by push_cast at hi; constructive_linarith_cases)]
      simp
    · show lg μ (fun _ => 0) (bump d) (n + 1) ((n + 1 : Nat) - 1) + lg μ (fun _ => 0) (bump d) (n + 1) ((n + 1 : Nat) + 1)
          - μ * lg μ (fun _ => 0) (bump d) (n + 1) ((n + 1 : Nat) : Int)
          - lg μ (fun _ => 0) (bump d) n ((n + 1 : Nat) : Int) = d
      have a : (((n + 1 : Nat) : Int) - 1) = (n : Int) := by push_cast; constructive_linarith_cases
      rw [a, eR, out2 (((n + 1 : Nat) : Int) + 1) (by push_cast; constructive_linarith_cases),
        out2 ((n + 1 : Nat) : Int) (by push_cast; constructive_linarith_cases), prev _ (by push_cast; constructive_linarith_cases)]
      simp
    · show lg μ (fun _ => 0) (bump d) (n + 1) (-((n + 1 : Nat) : Int) - 1)
          + lg μ (fun _ => 0) (bump d) (n + 1) (-((n + 1 : Nat) : Int) + 1)
          - μ * lg μ (fun _ => 0) (bump d) (n + 1) (-((n + 1 : Nat) : Int))
          - lg μ (fun _ => 0) (bump d) n (-((n + 1 : Nat) : Int)) = d
      have a : -((n + 1 : Nat) : Int) + 1 = -(n : Int) := by push_cast; constructive_linarith_cases
      rw [a, eL, out2 (-((n + 1 : Nat) : Int) - 1) (by push_cast; constructive_linarith_cases),
        out2 (-((n + 1 : Nat) : Int)) (by push_cast; constructive_linarith_cases), prev _ (by push_cast; constructive_linarith_cases)]
      simp
termination_by n => n
decreasing_by all_goals (simp_wf <;> constructive_linarith)

theorem div_eq' (a b c : Moves.Fraction) (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  exact OrderedFieldFacts.div_eq_of_eq_mul hb h

theorem cancel' (x y d : Moves.Fraction) (hd : d ≠ 0) (h : x * d = y * d) : x = y := by
  have z : (x - y) * d = 0 := by constructive_arith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z
  · constructive_arith
  · exact absurd z hd

/-- Step 2, same units: read a lift as the ratio of the log's two signal coordinates, s = (t + i)/(t − i) for a
path reaching cell i at row t; then the wall's speed formula gives exactly i / t, cells per row. -/
theorem same_units (t i : Moves.Fraction) (ht : t ≠ 0) (hti : t - i ≠ 0) : Wall.speed ((t + i) / (t - i)) = i / t := by
  unfold Wall.speed
  have hs : (t + i) / (t - i) * (t - i) = t + i := OrderedFieldFacts.div_mul_cancel hti
  have hq : i / t * t = i := OrderedFieldFacts.div_mul_cancel ht
  have hp : (t + i) / (t - i) + 1 ≠ 0 := by
    intro z
    have : ((t + i) / (t - i) + 1) * (t - i) = 2 * t := by constructive_arith
    rw [z, OrderedFieldFacts.zero_mul] at this; constructive_arith
  apply div_eq' _ _ _ hp
  apply cancel' _ _ (t - i) hti
  apply cancel' _ _ t ht
  constructive_arith

/-- The wall s = 0 is the log's left front, i = −t. -/
theorem front_is_wall (t i : Moves.Fraction) (hti : t - i ≠ 0) : (t + i) / (t - i) = 0 ↔ i = -t := by
  constructor
  · intro h
    have := OrderedFieldFacts.div_mul_cancel (a := t + i) hti
    rw [h, OrderedFieldFacts.zero_mul] at this; constructive_arith
  · intro h; subst h
    have : -t + t = 0 := by constructive_arith
    rw [OrderedFieldFacts.add_comm, this, OrderedFieldFacts.div_def, OrderedFieldFacts.zero_mul]

/-- Swapping space and time turns a speed v into 1/v; on lifts it is s ↦ −s. -/
theorem swap_is_neg (s : Moves.Fraction) (h1 : s - 1 ≠ 0) (h2 : s + 1 ≠ 0) : Wall.speed (-s) * Wall.speed s = 1 := by
  unfold Wall.speed
  have a : (-s - 1) / (-s + 1) * (-s + 1) = -s - 1 := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  have b : (s - 1) / (s + 1) * (s + 1) = s - 1 := OrderedFieldFacts.div_mul_cancel h2
  apply cancel' _ _ ((-s + 1) * (s + 1)) (by
    intro z; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z <;> constructive_arith)
  constructive_arith

/-- The only lift the swap leaves alone is the wall. -/
theorem swap_fixes_only_wall (s : Moves.Fraction) : -s = s ↔ s = 0 := by constructive_arith

/-- Step 3 read as a zigzag: a writer that only ever moves at light speed, R rows to the right and L to the left,
has lift R / L and mean speed (R − L)/(R + L) by the wall's own formula. -/
theorem zigzag_speed (R L : Moves.Fraction) (hL : L ≠ 0) (hRL : R + L ≠ 0) :
    Wall.speed (R / L) = (R - L) / (R + L) := by
  have := same_units (R + L) (R - L) hRL (by constructive_arith)
  have e1 : (R + L + (R - L)) / (R + L - (R - L)) = R / L := by
    have hL2 : R + L - (R - L) ≠ 0 := by constructive_arith
    apply div_eq' _ _ _ hL2
    have : R / L * L = R := OrderedFieldFacts.div_mul_cancel hL
    constructive_arith
  rw [e1] at this; exact this

/-- Its clock rate squared, 1 − v², is 4RL/(R + L)²: the product of the shares it spends in the two light channels. -/
theorem zigzag_clock (R L : Moves.Fraction) (h : R + L ≠ 0) :
    1 - ((R - L) / (R + L)) * ((R - L) / (R + L)) = 4 * R * L / ((R + L) * (R + L)) := by
  have hh : (R + L) * (R + L) ≠ 0 := by
    intro z; rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z <;> exact h z
  have a : (R - L) / (R + L) * (R + L) = R - L := OrderedFieldFacts.div_mul_cancel h
  have b : 4 * R * L / ((R + L) * (R + L)) * ((R + L) * (R + L)) = 4 * R * L := OrderedFieldFacts.div_mul_cancel hh
  apply cancel' _ _ ((R + L) * (R + L)) hh
  constructive_arith

end Front

/-! ## I. A mass rule that is exactly a light-speed zigzag -/

namespace Zigzag

/-- Gaussian rationals, enough for a complex turn weight. -/
@[ext] structure GQ where
  re : Moves.Fraction
  im : Moves.Fraction
  deriving DecidableEq

instance : Add GQ := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub GQ := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul GQ := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Zero GQ := ⟨⟨0, 0⟩⟩
instance : One GQ := ⟨⟨1, 0⟩⟩

@[simp] theorem add_re (x y : GQ) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : GQ) : (x + y).im = x.im + y.im := rfl
@[simp] theorem sub_re (x y : GQ) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : GQ) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re (x y : GQ) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : GQ) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem zero_re : (0 : GQ).re = 0 := rfl
@[simp] theorem zero_im : (0 : GQ).im = 0 := rfl
@[simp] theorem one_re : (1 : GQ).re = 1 := rfl
@[simp] theorem one_im : (1 : GQ).im = 0 := rfl

/-- A light-speed zigzag: every tick each piece hops one cell, right-movers from the left, left-movers from the right,
keeping their direction with weight `a` or turning with weight `b`. -/
def Walks (a b : GQ) (R L : Nat → Int → GQ) : Prop :=
  ∀ n i, R (n + 1) i = a * R n (i - 1) + b * L n (i - 1) ∧ L (n + 1) i = b * R n (i + 1) + a * L n (i + 1)

/-- Each channel of the zigzag obeys one second-order rule: the next entry plus the one two rows back is `a` times the
two neighbours, exactly when a² − b² = 1 (no same-cell term: nothing stays put). -/
theorem channel_rule (a b : GQ) (R L : Nat → Int → GQ) (hw : Walks a b R L) (h : a * a - b * b = 1) (n : Nat) (i : Int) :
    R (n + 2) i + R n i = a * (R (n + 1) (i - 1) + R (n + 1) (i + 1)) := by
  obtain ⟨r2, _⟩ := hw (n + 1) i
  obtain ⟨_, l1⟩ := hw n (i - 1)
  obtain ⟨r1, _⟩ := hw n (i + 1)
  have e1 : i - 1 + 1 = i := by constructive_linarith_cases
  have e2 : i + 1 - 1 = i := by constructive_linarith_cases
  rw [e1] at l1; rw [e2] at r1
  rw [r2, l1, r1]
  have hr := congrArg GQ.re h; have hi := congrArg GQ.im h
  simp at hr hi
  ext <;> simp <;> constructive_arith

/-- And the same for the left-movers. -/
theorem channel_rule_left (a b : GQ) (R L : Nat → Int → GQ) (hw : Walks a b R L) (h : a * a - b * b = 1) (n : Nat) (i : Int) :
    L (n + 2) i + L n i = a * (L (n + 1) (i - 1) + L (n + 1) (i + 1)) := by
  obtain ⟨_, l2⟩ := hw (n + 1) i
  obtain ⟨_, l1⟩ := hw n (i - 1)
  obtain ⟨r1, _⟩ := hw n (i + 1)
  have e1 : i - 1 + 1 = i := by constructive_linarith_cases
  have e2 : i + 1 - 1 = i := by constructive_linarith_cases
  rw [e1] at l1; rw [e2] at r1
  rw [l2, l1, r1]
  have hr := congrArg GQ.re h; have hi := congrArg GQ.im h
  simp at hr hi
  ext <;> simp <;> constructive_arith

/-- With the circle's turn, a = cos, b = i·sin, the condition a² − b² = 1 is cos² + sin² = 1. -/
theorem circle_turn_fits (c s : Moves.Fraction) (h : c * c + s * s = 1) :
    (⟨c, 0⟩ : GQ) * ⟨c, 0⟩ - (⟨0, s⟩ : GQ) * ⟨0, s⟩ = 1 := by
  ext <;> simp <;> constructive_arith

/-- With a real turn weight the keep weight is at least 1 (a² = 1 + b²): a field the same everywhere grows instead
of turning, so a real zigzag gives no ordinary mass. -/
theorem real_turn_grows (a b : Moves.Fraction) (h : a * a - b * b = 1) (hb : b ≠ 0) : 1 < a * a := by
  have : 0 < b * b := by
    rcases OrderedFieldFacts.le_total (a := 0) (b := b) with h' | h'
    · have hp : 0 < b := by constructive_arith
      exact OrderedFieldFacts.mul_pos hp hp
    · have hp : 0 < -b := by constructive_arith
      have := OrderedFieldFacts.mul_pos hp hp; constructive_arith
  constructive_arith

/-- Parity: in any rule that builds a cell from its two neighbours one row back and itself two rows back (the shape of
the zigzag's channel rule), a change started at row 1, cell 0, never reaches a cell an odd step away from the
light-speed lattice: at row n + 1 it is zero wherever n + i is odd. -/
def run {α : Type} (F : α → α → α → α) (r0 r1 : Int → α) : Nat → Int → α
  | 0, i => r0 i
  | 1, i => r1 i
  | n + 2, i => F (run F r0 r1 (n + 1) (i - 1)) (run F r0 r1 (n + 1) (i + 1)) (run F r0 r1 n i)

theorem parity {α : Type} (F : α → α → α → α) (z : α) (hF : F z z z = z) (r1 : Int → α)
    (hr1 : ∀ i, i ≠ 0 → r1 i = z) :
    ∀ n : Nat, ∀ i : Int, (n + i) % 2 = 1 → run F (fun _ => z) r1 (n + 1) i = z ∧ run F (fun _ => z) r1 n (i + 1) = z
  | 0, i, h => by
    refine ⟨hr1 i (fun hi => absurd (hi ▸ h) (by decide)), rfl⟩
  | n + 1, i, h => by
    have hm : ((n : Int) + (i - 1)) % 2 = 1 := by
      rw [show ((n + 1 : Nat) : Int) + i = ((n : Int) + (i - 1)) + 2 * 1 by push_cast; constructive_ring,
        Int.add_mul_emod_self_left] at h
      exact h
    have hp : ((n : Int) + (i + 1)) % 2 = 1 := by
      rw [show ((n + 1 : Nat) : Int) + i = (n : Int) + (i + 1) by push_cast; constructive_ring] at h
      exact h
    have a := (parity F z hF r1 hr1 n (i - 1) hm).1
    have b := (parity F z hF r1 hr1 n (i + 1) hp).1
    have c := (parity F z hF r1 hr1 n (i - 1) hm).2
    have e : i - 1 + 1 = i := by constructive_linarith_cases
    rw [e] at c
    refine ⟨?_, ?_⟩
    · show F (run F (fun _ => z) r1 (n + 1) (i - 1)) (run F (fun _ => z) r1 (n + 1) (i + 1)) (run F (fun _ => z) r1 n i) = z
      rw [a, b, c, hF]
    · show run F (fun _ => z) r1 (n + 1) (i + 1) = z
      exact b

/-- The log's mass rule is no rule of the zigzag's shape: any such rule leaves row 2, cell 0 empty after a change at
row 1, cell 0, while the log with mass puts −μ d there. Its mass term is a step that stays put. -/
theorem log_mass_not_zigzag (μ d : Int) (h : μ * d ≠ 0) (F : Int → Int → Int → Int) (hF : F 0 0 0 = 0) :
    run F (fun _ => 0) (Front.bump d) 2 0 ≠ Front.lg μ (fun _ => 0) (Front.bump d) 2 0 := by
  have p := (parity F 0 hF (Front.bump d) (fun i hi => by simp [Front.bump, hi]) 1 0 (by decide)).1
  rw [p, Front.mass_stays_behind]
  intro e; apply h; constructive_linarith_cases

/-! ### J. Whole-number powers only -/

/-- With whole-number weights the circle's turn has only cos θ = ±1 (never turn) or 0 (turn every tick). -/
theorem whole_circle_turns (a s : Int) (h : a * a + s * s = 1) :
    (s = 0 ∧ (a = 1 ∨ a = -1)) ∨ (a = 0 ∧ (s = 1 ∨ s = -1)) := by
  have sqn' : ∀ x : Int, 0 ≤ x * x := by
    intro x
    rcases Int.le_total 0 x with h | h
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -x := by constructive_linarith_cases
      have := Int.mul_nonneg h' h'
      have e : -x * -x = x * x := by constructive_arith
      constructive_linarith_cases
  have ha : 0 ≤ a * a := sqn' a
  have hs : 0 ≤ s * s := sqn' s
  have sq_big : ∀ x : Int, (x ≤ -2 ∨ 2 ≤ x) → 4 ≤ x * x := by
    intro x hx
    rcases hx with hx | hx
    · have : 2 ≤ -x := by constructive_linarith_cases
      have := Int.mul_le_mul this this (by constructive_linarith_cases) (by constructive_linarith_cases)
      have e : -x * -x = x * x := by constructive_arith
      constructive_linarith_cases
    · have := Int.mul_le_mul hx hx (by constructive_linarith_cases) (by constructive_linarith_cases)
      constructive_linarith_cases
  have ab : -1 ≤ a ∧ a ≤ 1 := by
    rcases (show a ≤ -2 ∨ 2 ≤ a ∨ (-1 ≤ a ∧ a ≤ 1) by constructive_linarith_cases) with h' | h' | h'
    · have := sq_big a (Or.inl h'); constructive_linarith_cases
    · have := sq_big a (Or.inr h'); constructive_linarith_cases
    · exact h'
  have sb : -1 ≤ s ∧ s ≤ 1 := by
    rcases (show s ≤ -2 ∨ 2 ≤ s ∨ (-1 ≤ s ∧ s ≤ 1) by constructive_linarith_cases) with h' | h' | h'
    · have := sq_big s (Or.inl h'); constructive_linarith_cases
    · have := sq_big s (Or.inr h'); constructive_linarith_cases
    · exact h'
  have : a = -1 ∨ a = 0 ∨ a = 1 := by constructive_linarith_cases
  have : s = -1 ∨ s = 0 ∨ s = 1 := by constructive_linarith_cases
  rcases ‹a = -1 ∨ a = 0 ∨ a = 1› with rfl | rfl | rfl <;>
    rcases ‹s = -1 ∨ s = 0 ∨ s = 1› with rfl | rfl | rfl <;> simp_all

/-- Turning every tick (a = 0), each channel comes back to its own cell every two ticks, R(n + 2) = b²·R(n) (for
the circle's turn b = i, a sign flip). It never travels: a particle that only turns sits still. -/
theorem always_turning_still (b : GQ) (R L : Nat → Int → GQ) (hw : Walks 0 b R L) (n : Nat) (i : Int) :
    R (n + 2) i = (b * b) * R n i := by
  obtain ⟨r2, _⟩ := hw (n + 1) i
  obtain ⟨_, l1⟩ := hw n (i - 1)
  have e1 : i - 1 + 1 = i := by constructive_linarith_cases
  rw [e1] at l1
  rw [r2, l1]
  ext <;> simp <;> constructive_arith

/-- The channel rule for any keep and turn weights: next + (a² − b²)·(two back) = a·(both neighbours). -/
theorem channel_rule_any (a b : GQ) (R L : Nat → Int → GQ) (hw : Walks a b R L) (n : Nat) (i : Int) :
    R (n + 2) i + (a * a - b * b) * R n i = a * (R (n + 1) (i - 1) + R (n + 1) (i + 1)) := by
  obtain ⟨r2, _⟩ := hw (n + 1) i
  obtain ⟨_, l1⟩ := hw n (i - 1)
  obtain ⟨r1, _⟩ := hw n (i + 1)
  have e1 : i - 1 + 1 = i := by constructive_linarith_cases
  have e2 : i + 1 - 1 = i := by constructive_linarith_cases
  rw [e1] at l1; rw [e2] at r1
  rw [r2, l1, r1]
  ext <;> simp <;> constructive_arith

/-- A Pythagorean zigzag: keep weight 3, turn weight 4i, whole numbers. Its channel rule has whole-number powers,
next + 25·(two back) = 3·(both neighbours). -/
theorem pythagorean_rule (R L : Nat → Int → GQ) (hw : Walks ⟨3, 0⟩ ⟨0, 4⟩ R L) (n : Nat) (i : Int) :
    R (n + 2) i + ⟨25, 0⟩ * R n i = ⟨3, 0⟩ * (R (n + 1) (i - 1) + R (n + 1) (i + 1)) := by
  have := channel_rule_any ⟨3, 0⟩ ⟨0, 4⟩ R L hw n i
  have e : (⟨3, 0⟩ * ⟨3, 0⟩ - ⟨0, 4⟩ * ⟨0, 4⟩ : GQ) = ⟨25, 0⟩ := by ext <;> simp <;> constructive_arith
  rw [e] at this; exact this

/-- Divide out the steady growth: if ψ = H·φ with H = hⁿ obeys next + h²·(two back) = a·(neighbours), then φ obeys the
time-symmetric zigzag rule with keep weight a / h (for 3, 4, 5: cos θ = 3/5). -/
theorem divide_growth (a h H p0 p1l p1r p2 : Moves.Fraction) (hh : h ≠ 0) (hH : H ≠ 0)
    (hψ : (H * h * h) * p2 + h * h * (H * p0) = a * ((H * h) * p1l + (H * h) * p1r)) :
    p2 + p0 = (a / h) * (p1l + p1r) := by
  have hq : a / h * h = a := OrderedFieldFacts.div_mul_cancel hh
  have z : (H * h) * ((p2 + p0) * h - a * (p1l + p1r)) = 0 := by constructive_arith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z
  · rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero z with z | z
    · exact absurd z hH
    · exact absurd z hh
  · rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero (show ((p2 + p0) - (a / h) * (p1l + p1r)) * h = 0 by constructive_arith) with w | w
    · constructive_arith
    · exact absurd w hh

/-- The arrow: run forward, the whole-number rule stays in whole numbers; run back it divides by 25. From rows
"1 at cell 0" and "all zero", the row before needs 25·x = 3 at cells ±1, which no whole number solves. -/
theorem back_needs_roots : ∀ m : Int, 25 * m ≠ 3 * (1 + 0) - 0 := by
  intro m h
  have h5 : (25 * m) % 5 = (3 * (1 + 0) - 0) % 5 := by rw [h]
  rw [show (25 : Int) * m = 5 * (5 * m) by constructive_ring, Int.mul_emod_right] at h5
  exact absurd h5 (by decide)

/-! ### K. Is the growth only a change of units? -/

/-- The operation on dial k. -/
def compK (k a b : Moves.Fraction) : Moves.Fraction := a + b + k * a * b

/-- n-fold self-composition: a ∘ a ∘ … ∘ a (n copies), 0 for n = 0. -/
def selfPow (k : Moves.Fraction) : Nat → Moves.Fraction → Moves.Fraction
  | 0, _ => 0
  | n + 1, a => compK k (selfPow k n a) a


/-- n copies composed: the power on dial k of page 0.1. -/
theorem selfPow_eq_wpow (k a : Moves.Fraction) (n : Nat) : selfPow k n a = CircleOp.wpow k a n :=
  (Moves.running_fold_eq_aggregate (fun n => selfPow k n a) _ rfl (fun _ => rfl) n).trans
    (Moves.running_fold_eq_aggregate (CircleOp.wpow k a) _ rfl (fun _ => rfl) n).symm

theorem selfPow_hom (k a b : Moves.Fraction) : ∀ n : Nat,
    selfPow k n (compK k a b) = compK k (selfPow k n a) (selfPow k n b) := by
  intro n; rw [selfPow_eq_wpow, selfPow_eq_wpow, selfPow_eq_wpow]; exact Moves.wpow_of_composition k a b n

theorem selfPow_lift (k a : Moves.Fraction) : ∀ n : Nat,
    1 + k * selfPow k (n + 1) a = (1 + k * selfPow k n a) * (1 + k * a) :=
  fun n => CircleOp.circK_lift k (selfPow k n a) a

/-- The only units change of adding (in whole numbers) is scaling: an adding-respecting map is f n = n · f 1. -/
theorem additive_is_scaling (f : Int → Int) (hf : ∀ a b, f (a + b) = f a + f b) :
    ∀ n : Int, f n = n * f 1 := by
  have h0 : f 0 = 0 := by have := hf 0 0; simp at this; constructive_linarith_cases
  have hnat : ∀ m : Nat, f m = m * f 1 := by
    intro m; induction m with
    | zero => simp [h0]
    | succ m ih =>
      have := hf m 1; push_cast; rw [this, ih]; constructive_arith
  intro n
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hnat m
  · have := hf m (-m); rw [Int.add_right_neg, h0, hnat m] at this; constructive_arith

/-- With dial 1 and whole numbers, composing a value with itself five times can't be undone at lift 2: no whole y has
y⁵ = 2, so there is no fifth root. -/
theorem no_fifth_root (y : Int) : y * (y * y * y * y) ≠ 2 := by
  intro h
  have hd : y ∣ 2 := ⟨_, h.symm⟩
  have h1 : y ≤ 2 := Int.le_of_dvd (by decide) hd
  have h2 : -y ≤ 2 := Int.le_of_dvd (by decide) (Int.neg_dvd.mpr hd)
  by_cases a : y < -1
  · have : y = -2 := by constructive_linarith
    subst this; exact absurd h (by decide)
  by_cases b : y < 0
  · have : y = -1 := by constructive_linarith
    subst this; exact absurd h (by decide)
  by_cases c : y < 1
  · have : y = 0 := by constructive_linarith
    subst this; exact absurd h (by decide)
  by_cases d : y < 2
  · have : y = 1 := by constructive_linarith
    subst this; exact absurd h (by decide)
  · have : y = 2 := by constructive_linarith
    subst this; exact absurd h (by decide)

theorem same_tick_ratio (H x y : Moves.Fraction) (hH : H ≠ 0) (hy : y ≠ 0) : (H * x) / (H * y) = x / y := by
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]
  have : (H * y)⁻¹ = H⁻¹ * y⁻¹ := by constructive_arith
  rw [this]; have := OrderedFieldFacts.mul_inv_cancel H hH; constructive_arith


/-! ### L. No grid: open space, any direction -/

/-- A 2 × 2 matrix with Gaussian-rational entries. -/
@[ext] structure M2 where
  a : GQ
  b : GQ
  c : GQ
  d : GQ

instance : Mul M2 := ⟨fun x y => ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩⟩
instance : Add M2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Sub M2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩

@[simp] theorem m_a (x y : M2) : (x * y).a = x.a * y.a + x.b * y.c := rfl
@[simp] theorem m_b (x y : M2) : (x * y).b = x.a * y.b + x.b * y.d := rfl
@[simp] theorem m_c (x y : M2) : (x * y).c = x.c * y.a + x.d * y.c := rfl
@[simp] theorem m_d (x y : M2) : (x * y).d = x.c * y.b + x.d * y.d := rfl
@[simp] theorem s_a (x y : M2) : (x - y).a = x.a - y.a := rfl
@[simp] theorem s_b (x y : M2) : (x - y).b = x.b - y.b := rfl
@[simp] theorem s_c (x y : M2) : (x - y).c = x.c - y.c := rfl
@[simp] theorem s_d (x y : M2) : (x - y).d = x.d - y.d := rfl
@[simp] theorem p_a (x y : M2) : (x + y).a = x.a + y.a := rfl
@[simp] theorem p_b (x y : M2) : (x + y).b = x.b + y.b := rfl
@[simp] theorem p_c (x y : M2) : (x + y).c = x.c + y.c := rfl
@[simp] theorem p_d (x y : M2) : (x + y).d = x.d + y.d := rfl

/-- Scale a matrix by a rational. -/
def sc (r : Moves.Fraction) (x : M2) : M2 := ⟨⟨r, 0⟩ * x.a, ⟨r, 0⟩ * x.b, ⟨r, 0⟩ * x.c, ⟨r, 0⟩ * x.d⟩

/-- Identity and the three Pauli matrices. -/
def eye : M2 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
def sx : M2 := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
def sy : M2 := ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 0⟩⟩
def sz : M2 := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩
def zero2 : M2 := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

/-- The speed along direction (c, s) of the plane. -/
def dirv (c s : Moves.Fraction) : M2 := sc c sx + sc s sy

/-- No grid: along every direction of the plane (any point of the circle c² + s² = 1, not only the grid's axes), the
speed squares to 1: a measured speed is always ±1, light speed. -/
theorem speed_one_every_way (c s : Moves.Fraction) (h : c * c + s * s = 1) : dirv c s * dirv c s = eye := by
  simp only [dirv, sc, sx, sy, eye]; ext <;> simp <;> constructive_arith

/-- And light speed in every direction forces it: if speeds A, B along two axes and along the 3-4-5 diagonal all
square to 1, then A and B anticommute, so the speed along every direction squares to 1 (the Clifford relation). -/
theorem expand_sq (c s : Moves.Fraction) (A B : M2) :
    (sc c A + sc s B) * (sc c A + sc s B) = sc (c * c) (A * A) + sc (s * s) (B * B) + sc (c * s) (A * B + B * A) := by
  simp only [sc]; ext <;> simp <;> constructive_arith

theorem every_way_forces (A B : M2) (hA : A * A = eye) (hB : B * B = eye)
    (hd : (sc (3/5) A + sc (4/5) B) * (sc (3/5) A + sc (4/5) B) = eye) : A * B + B * A = zero2 := by
  rw [expand_sq, hA, hB] at hd
  generalize A * B + B * A = S at hd ⊢
  have e1 := congrArg (fun x => x.a.re) hd; have e2 := congrArg (fun x => x.a.im) hd
  have e3 := congrArg (fun x => x.b.re) hd; have e4 := congrArg (fun x => x.b.im) hd
  have e5 := congrArg (fun x => x.c.re) hd; have e6 := congrArg (fun x => x.c.im) hd
  have e7 := congrArg (fun x => x.d.re) hd; have e8 := congrArg (fun x => x.d.im) hd
  simp [sc, eye] at e1 e2 e3 e4 e5 e6 e7 e8
  ext <;> simp [zero2] <;> constructive_arith

/-- The mass shell with no grid: speed parts p, q in the plane and mass m, H = p·σx + q·σy + m·σz squares to
(p² + q² + m²)·1. -/
theorem mass_shell_plane (p q m : Moves.Fraction) :
    (sc p sx + sc q sy + sc m sz) * (sc p sx + sc q sy + sc m sz) = sc (p * p + q * q + m * m) eye := by
  simp only [sc, sx, sy, sz, eye]; ext <;> simp <;> constructive_arith

/-- A mass that turns hyperbolically (a mass term squaring to −1) gives p² + q² − m² instead: no mass gap, the real
turn's miss again. -/
theorem hyper_mass_no_gap (p q m : Moves.Fraction) :
    let T : M2 := ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩⟩
    (sc p sx + sc q sy + sc m T) * (sc p sx + sc q sy + sc m T) = sc (p * p + q * q - m * m) eye := by
  intro T; simp only [T, sc, sx, sy, eye]; ext <;> simp <;> constructive_arith

/-- Mass turns the speed off the line: σz·σx − σx·σz = 2i·σy. On a line only σx exists, so the turn into σy shows as
the speed flipping: the zigzag is the line's shadow of a turn in the plane. -/
theorem mass_turns_speed : sz * sx - sx * sz = ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩ := by
  simp only [sz, sx]; ext <;> simp <;> constructive_arith

/-- A turn by mass: U = c − i·s·σz and its undo V = c + i·s·σz (c² + s² = 1). -/
def turnU (c s : Moves.Fraction) : M2 := ⟨⟨c, -s⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨c, s⟩⟩
def turnV (c s : Moves.Fraction) : M2 := ⟨⟨c, s⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨c, -s⟩⟩

/-- The turn mass makes is a circle in the plane: U carries the speed along x to (c² − s²)·σx + 2cs·σy, the speed
along the direction turned by the double angle, still light speed (that direction is on the circle). -/
theorem mass_turn_is_circle (c s : Moves.Fraction) (h : c * c + s * s = 1) :
    turnU c s * turnV c s = eye ∧ turnU c s * sx * turnV c s = dirv (c * c - s * s) (2 * c * s) ∧
      (c * c - s * s) * (c * c - s * s) + (2 * c * s) * (2 * c * s) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [turnU, turnV, eye]; ext <;> simp <;> constructive_arith
  · simp only [turnU, turnV, sx, dirv, sc, sy]; ext <;> simp <;> constructive_arith
  · have : (c * c - s * s) * (c * c - s * s) + (2 * c * s) * (2 * c * s) = (c * c + s * s) * (c * c + s * s) := by
      constructive_arith
    rw [this, h] <;> constructive_arith

/-- In three directions of space with a mass, two components are not enough: anything that anticommutes with all
three of σx, σy, σz is zero, so a mass term needs a bigger matrix (Dirac's four components). -/
theorem plane_is_full (B : M2) (hx : B * sx + sx * B = zero2) (hy : B * sy + sy * B = zero2)
    (hz : B * sz + sz * B = zero2) : B = zero2 := by
  have hxare := congrArg (fun x => x.a.re) hx
  have hxaim := congrArg (fun x => x.a.im) hx
  have hxbre := congrArg (fun x => x.b.re) hx
  have hxbim := congrArg (fun x => x.b.im) hx
  have hxcre := congrArg (fun x => x.c.re) hx
  have hxcim := congrArg (fun x => x.c.im) hx
  have hxdre := congrArg (fun x => x.d.re) hx
  have hxdim := congrArg (fun x => x.d.im) hx
  have hyare := congrArg (fun x => x.a.re) hy
  have hyaim := congrArg (fun x => x.a.im) hy
  have hybre := congrArg (fun x => x.b.re) hy
  have hybim := congrArg (fun x => x.b.im) hy
  have hycre := congrArg (fun x => x.c.re) hy
  have hycim := congrArg (fun x => x.c.im) hy
  have hydre := congrArg (fun x => x.d.re) hy
  have hydim := congrArg (fun x => x.d.im) hy
  have hzare := congrArg (fun x => x.a.re) hz
  have hzaim := congrArg (fun x => x.a.im) hz
  have hzbre := congrArg (fun x => x.b.re) hz
  have hzbim := congrArg (fun x => x.b.im) hz
  have hzcre := congrArg (fun x => x.c.re) hz
  have hzcim := congrArg (fun x => x.c.im) hz
  have hzdre := congrArg (fun x => x.d.re) hz
  have hzdim := congrArg (fun x => x.d.im) hz
  simp [sx, sy, sz, zero2] at hxare hxaim hxbre hxbim hxcre hxcim hxdre hxdim hyare hyaim hybre hybim hycre hycim hydre hydim hzare hzaim hzbre hzbim hzcre hzcim hzdre hzdim
  ext <;> simp [zero2] <;> constructive_arith

/-! ### M. The turning arrays built from turns and their undo -/

/-- The undo of a turn: on the circle it is the inverse (`undo_is_inverse`); here it is applied to any value. -/
def undo (z : GQ) : GQ := ⟨z.re, -z.im⟩

/-- Turn by the unit w, then undo: the speed flip along direction w. -/
def flip (w z : GQ) : GQ := w * undo z

/-- The quarter turn, multiplying by i. -/
def quarter (z : GQ) : GQ := ⟨0, 1⟩ * z

/-- On the circle the undo is the inverse turn: w · undo w = 1. -/
theorem undo_is_inverse (w : GQ) (h : w.re * w.re + w.im * w.im = 1) : w * undo w = 1 := by
  simp only [undo]; ext <;> simp <;> constructive_arith

/-- Light speed every way, built: along every direction w of the circle, the flip done twice is nothing. -/
theorem flip_twice (w z : GQ) (h : w.re * w.re + w.im * w.im = 1) : flip w (flip w z) = z := by
  simp only [flip, undo]; ext <;> simp <;> constructive_arith

/-- Two flips along directions w and u sum to twice their alignment: flips along perpendicular directions
anticommute. -/
theorem flips_anticommute (w u z : GQ) :
    flip w (flip u z) + flip u (flip w z) = ⟨2 * (w.re * u.re + w.im * u.im), 0⟩ * z := by
  simp only [flip, undo]; ext <;> simp <;> constructive_arith

/-- Two flips compose to a turn: flip along x then along y is the quarter turn back, z ↦ −i·z. So the mass turn is
the product of the two speed flips. -/
theorem two_flips_turn (z : GQ) : flip 1 (flip ⟨0, 1⟩ z) = ⟨0, -1⟩ * z := by
  simp only [flip, undo]; ext <;> simp <;> constructive_arith

/-- The quarter turn anticommutes with every flip. -/
theorem quarter_flip (w z : GQ) : flip w (quarter z) + quarter (flip w z) = 0 := by
  simp only [flip, undo, quarter]; ext <;> simp <;> constructive_arith

/-- The quarter turn done twice is −1: a mass that turns. -/
theorem quarter_twice (z : GQ) : quarter (quarter z) = ⟨-1, 0⟩ * z := by
  simp only [quarter]; ext <;> simp <;> constructive_arith

/-- The first-order rule in the plane with mass m, built from flips and the quarter turn: G = a·flip_x + b·flip_y +
m·quarter, where a, b stand for the rates of change along x and y. Done twice it is (a² + b² − m²): the wave rule
∂ₜ² = ∂ₓ² + ∂ᵧ² − m², Klein–Gordon with mass m, a mass gap. -/
theorem built_wave (a b m : Moves.Fraction) (z : GQ) :
    let G : GQ → GQ := fun v => ⟨a, 0⟩ * flip 1 v + ⟨b, 0⟩ * flip ⟨0, 1⟩ v + ⟨m, 0⟩ * quarter v
    G (G z) = ⟨a * a + b * b - m * m, 0⟩ * z := by
  intro G; simp only [G, flip, undo, quarter]; ext <;> simp <;> constructive_arith

/-- The speed part along any direction (c, s) is the flip along c + i·s: built, with no grid. -/
theorem speed_is_flip (c s : Moves.Fraction) (z : GQ) :
    ⟨c, 0⟩ * flip 1 z + ⟨s, 0⟩ * flip ⟨0, 1⟩ z = flip ⟨c, s⟩ z := by
  simp only [flip, undo]; ext <;> simp <;> constructive_arith

/-! ### N. Full space from two copies of the plane -/

/-- Two copies of the plane joined: a pair of values. -/
@[ext] structure Pair where
  p : GQ
  q : GQ
  deriving DecidableEq

instance : Add Pair := ⟨fun x y => ⟨x.p + y.p, x.q + y.q⟩⟩
@[simp] theorem pair_add_p (x y : Pair) : (x + y).p = x.p + y.p := rfl
@[simp] theorem pair_add_q (x y : Pair) : (x + y).q = x.q + y.q := rfl

/-- Scale a pair by a rational. -/
def psc (r : Moves.Fraction) (x : Pair) : Pair := ⟨⟨r, 0⟩ * x.p, ⟨r, 0⟩ * x.q⟩

/-- The three speed flips of space and the mass turn, each a plane flip or turn inside the copies joined with a plane
flip or turn across them: s1 = undo in both; s2 = flip along i, with the second copy negated; s3 = flip along i and
swap the copies; mass = flip along i and turn the copies a quarter. -/
def s1 (x : Pair) : Pair := ⟨undo x.p, undo x.q⟩
def s2 (x : Pair) : Pair := ⟨flip ⟨0, 1⟩ x.p, flip ⟨0, -1⟩ x.q⟩
def s3 (x : Pair) : Pair := ⟨flip ⟨0, 1⟩ x.q, flip ⟨0, 1⟩ x.p⟩
def mt (x : Pair) : Pair := ⟨flip ⟨0, -1⟩ x.q, flip ⟨0, 1⟩ x.p⟩

/-- The speed along a direction (a, b, c) of space. -/
def sp (a b c : Moves.Fraction) (x : Pair) : Pair := psc a (s1 x) + psc b (s2 x) + psc c (s3 x)

/-- Light speed every way in space, built: along every direction of the sphere a² + b² + c² = 1 the speed flip done
twice is nothing. -/
theorem space_flip_twice (a b c : Moves.Fraction) (h : a * a + b * b + c * c = 1) (x : Pair) : sp a b c (sp a b c x) = x := by
  simp only [sp, psc, s1, s2, s3, flip, undo]; ext <;> simp <;> constructive_arith

-- `space_mass_twice` (The mass turn done twice is −1): same statement as `NumberJobs.complex_in_join`, kept there (one proof per fact, Dec 17, 2026).

-- `space_wave` (the wave rule with mass in full space) is proved in `Lean_4_4_20_1__MassReading.lean`, from the math
-- result's complex slice (`NumberJobs.complex_in_join`), so the physics reading depends on the math side (Dec 17, 2026).

/-- One plane is too small: a real map z ↦ α·z + β·undo z that anticommutes with both plane flips and the quarter turn
is zero. So a mass in full space can't fit in one copy. -/
theorem one_plane_too_small (α β : GQ)
    (h1 : ∀ z, α * undo z + β * z + undo (α * z + β * undo z) = 0)
    (h2 : ∀ z, α * flip ⟨0, 1⟩ z + β * undo (flip ⟨0, 1⟩ z) + flip ⟨0, 1⟩ (α * z + β * undo z) = 0)
    (h3 : ∀ z, α * quarter z + β * undo (quarter z) + quarter (α * z + β * undo z) = 0) :
    α = 0 ∧ β = 0 := by
  have a1 := h1 1; have a2 := h1 ⟨0, 1⟩; have b1 := h2 1; have b2 := h2 ⟨0, 1⟩
  have c1 := h3 1; have c2 := h3 ⟨0, 1⟩
  have e : ∀ w : GQ, w = 0 → w.re = 0 ∧ w.im = 0 := fun w hw => ⟨congrArg GQ.re hw, congrArg GQ.im hw⟩
  obtain ⟨a1r, a1i⟩ := e _ a1; obtain ⟨a2r, a2i⟩ := e _ a2; obtain ⟨b1r, b1i⟩ := e _ b1
  obtain ⟨b2r, b2i⟩ := e _ b2; obtain ⟨c1r, c1i⟩ := e _ c1; obtain ⟨c2r, c2i⟩ := e _ c2
  simp [undo, flip, quarter] at a1r a1i a2r a2i b1r b1i b2r b2i c1r c1i c2r c2i
  constructor <;> ext <;> simp <;> constructive_arith

/-! ### O. Is the join forced? -/

/-- A 3 × 3 rational matrix. -/
@[ext] structure M3 where
  a : Moves.Fraction
  b : Moves.Fraction
  c : Moves.Fraction
  d : Moves.Fraction
  e : Moves.Fraction
  f : Moves.Fraction
  g : Moves.Fraction
  h : Moves.Fraction
  i : Moves.Fraction

instance : Mul M3 := ⟨fun x y => ⟨x.a*y.a + x.b*y.d + x.c*y.g, x.a*y.b + x.b*y.e + x.c*y.h, x.a*y.c + x.b*y.f + x.c*y.i,
  x.d*y.a + x.e*y.d + x.f*y.g, x.d*y.b + x.e*y.e + x.f*y.h, x.d*y.c + x.e*y.f + x.f*y.i,
  x.g*y.a + x.h*y.d + x.i*y.g, x.g*y.b + x.h*y.e + x.i*y.h, x.g*y.c + x.h*y.f + x.i*y.i⟩⟩

/-- The determinant of a 3×3 table: page 1.4.3's `det3` read on its nine entries. -/
def det3 (x : M3) : Moves.Fraction := CornerWeights.det3 x.a x.b x.c x.d x.e x.f x.g x.h x.i

def negI : M3 := ⟨-1, 0, 0, 0, -1, 0, 0, 0, -1⟩

theorem det_sq (x : M3) : det3 (x * x) = det3 x * det3 x := by
  obtain ⟨a, b, c, d, e, f, g, h, i⟩ := x
  show det3 ⟨a*a + b*d + c*g, a*b + b*e + c*h, a*c + b*f + c*i, d*a + e*d + f*g, d*b + e*e + f*h, d*c + e*f + f*i,
    g*a + h*d + i*g, g*b + h*e + i*h, g*c + h*f + i*i⟩ = det3 ⟨a, b, c, d, e, f, g, h, i⟩ * det3 ⟨a, b, c, d, e, f, g, h, i⟩
  simp only [det3, CornerWeights.det3]; constructive_arith

-- `sq_nn3`: same statement as `Moves.Missing.sq_nonneg`, kept there (one proof per fact, Dec 17, 2026).

/-- No mass turn on three real parts: nothing squares to −1. -/
theorem no_turn_three (B : M3) : B * B ≠ negI := by
  intro hB
  have h1 := det_sq B
  rw [hB] at h1
  have : det3 negI = -1 := by simp [det3, CornerWeights.det3, negI]; constructive_arith
  have := Moves.Missing.sq_nonneg (det3 B)
  constructive_arith

-- `no_turn_one` (Nor on one real part): no plain number squares to −1; proved once, now for the constructive reals, as `WhyComplex.real_no_turn` (one proof per fact, Dec 17, 2026; moved to constructive reals Dec 20, 2026).

/-! ### P. Every working four-part system holds the built one -/

@[simp] theorem psc_p (r : Moves.Fraction) (x : Pair) : (psc r x).p = ⟨r, 0⟩ * x.p := rfl
@[simp] theorem psc_q (r : Moves.Fraction) (x : Pair) : (psc r x).q = ⟨r, 0⟩ * x.q := rfl
theorem psc_psc (r s : Moves.Fraction) (x : Pair) : psc r (psc s x) = psc (r * s) x := by
  ext <;> simp <;> constructive_arith
theorem psc_add (r : Moves.Fraction) (x y : Pair) : psc r (x + y) = psc r x + psc r y := by
  ext <;> simp <;> constructive_arith
theorem psc_one (x : Pair) : psc 1 x = x := by
  ext <;> simp <;> constructive_arith
theorem psc_neg_neg (x : Pair) : psc (-1) (psc (-1) x) = x := by
  ext <;> simp <;> constructive_arith

/-- A map of pairs that respects sums and rational scaling. -/
def Lin (E : Pair → Pair) : Prop := (∀ x y, E (x + y) = E x + E y) ∧ ∀ r x, E (psc r x) = psc r (E x)

/-- Four maps that work as three light-speed flips and a mass turn: each flip done twice is nothing, the mass turn
done twice is −1, and every two of them anticommute. -/
structure Works (E1 E2 E3 E4 : Pair → Pair) : Prop where
  l1 : Lin E1
  l2 : Lin E2
  l3 : Lin E3
  l4 : Lin E4
  q1 : ∀ x, E1 (E1 x) = x
  q2 : ∀ x, E2 (E2 x) = x
  q3 : ∀ x, E3 (E3 x) = x
  q4 : ∀ x, E4 (E4 x) = psc (-1) x
  a12 : ∀ x, E1 (E2 x) = psc (-1) (E2 (E1 x))
  a13 : ∀ x, E1 (E3 x) = psc (-1) (E3 (E1 x))
  a14 : ∀ x, E1 (E4 x) = psc (-1) (E4 (E1 x))
  a23 : ∀ x, E2 (E3 x) = psc (-1) (E3 (E2 x))
  a24 : ∀ x, E2 (E4 x) = psc (-1) (E4 (E2 x))
  a34 : ∀ x, E3 (E4 x) = psc (-1) (E4 (E3 x))

/-- The one standard system, on the four coordinates (p.re, p.im, q.re, q.im): signed swaps of coordinates. -/
def S1 (c : Pair) : Pair := ⟨⟨c.p.re, -c.p.im⟩, ⟨-c.q.re, c.q.im⟩⟩
def S2 (c : Pair) : Pair := ⟨⟨c.p.im, c.p.re⟩, ⟨c.q.im, c.q.re⟩⟩
def S3 (c : Pair) : Pair := ⟨⟨c.q.re, -c.q.im⟩, ⟨c.p.re, -c.p.im⟩⟩
def S4 (c : Pair) : Pair := ⟨⟨-c.p.im, c.p.re⟩, ⟨-c.q.im, c.q.re⟩⟩

/-- Coordinates to values: c goes to c₀·w + c₁·E2 w + c₂·E3 w + c₃·E2 E3 w. -/
def emb (E2 E3 : Pair → Pair) (w c : Pair) : Pair :=
  psc c.p.re w + psc c.p.im (E2 w) + psc c.q.re (E3 w) + psc c.q.im (E2 (E3 w))

theorem works_sorted {E1 E2 E3 E4 : Pair → Pair} (h : Works E1 E2 E3 E4) (x : Pair) :
    E2 (E1 x) = psc (-1) (E1 (E2 x)) ∧ E3 (E1 x) = psc (-1) (E1 (E3 x)) ∧ E3 (E2 x) = psc (-1) (E2 (E3 x)) ∧
    E4 (E1 x) = psc (-1) (E1 (E4 x)) ∧ E4 (E2 x) = psc (-1) (E2 (E4 x)) ∧ E4 (E3 x) = psc (-1) (E3 (E4 x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | rw [h.a12, psc_neg_neg] | rw [h.a13, psc_neg_neg] | rw [h.a23, psc_neg_neg]
  | rw [h.a14, psc_neg_neg] | rw [h.a24, psc_neg_neg] | rw [h.a34, psc_neg_neg]

set_option linter.unusedSimpArgs false in
/-- Every working system, on its piece where E1 w = w and E4 w = E2 w, acts on coordinates exactly as the standard
system does. -/
theorem emb_intertwines {E1 E2 E3 E4 : Pair → Pair} (h : Works E1 E2 E3 E4) (w : Pair)
    (hw1 : E1 w = w) (hw4 : E4 w = E2 w) (c : Pair) :
    E1 (emb E2 E3 w c) = emb E2 E3 w (S1 c) ∧ E2 (emb E2 E3 w c) = emb E2 E3 w (S2 c) ∧
    E3 (emb E2 E3 w c) = emb E2 E3 w (S3 c) ∧ E4 (emb E2 E3 w c) = emb E2 E3 w (S4 c) := by
  have m1 := psc_neg_neg
  have f11 : E1 (E2 w) = psc (-1) (E2 w) := by rw [h.a12, hw1]
  have f12 : E1 (E3 w) = psc (-1) (E3 w) := by rw [h.a13, hw1]
  have f13 : E1 (E2 (E3 w)) = E2 (E3 w) := by rw [h.a12, f12, h.l2.2, m1]
  have f32 : E3 (E2 w) = psc (-1) (E2 (E3 w)) := (works_sorted h w).2.2.1
  have f33 : E3 (E2 (E3 w)) = psc (-1) (E2 w) := by rw [(works_sorted h _).2.2.1, h.q3]
  have f41 : E4 (E2 w) = psc (-1) w := by rw [(works_sorted h _).2.2.2.2.1, hw4, h.q2]
  have f42 : E4 (E3 w) = E2 (E3 w) := by
    rw [(works_sorted h _).2.2.2.2.2, hw4, f32, m1]
  have f43 : E4 (E2 (E3 w)) = psc (-1) (E3 w) := by
    rw [(works_sorted h _).2.2.2.2.1, f42, h.q2]
  obtain ⟨a1, s1'⟩ := h.l1
  obtain ⟨a2, s2'⟩ := h.l2
  obtain ⟨a3, s3'⟩ := h.l3
  obtain ⟨a4, s4'⟩ := h.l4
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [emb, a1, a2, a3, a4, s1', s2', s3', s4', hw1, hw4, h.q2, h.q3, f11, f12, f13, f32, f33, f41, f42, f43,
    psc_psc] <;>
  ext <;> simp [S1, S2, S3, S4] <;> constructive_arith

theorem lin_zero {E : Pair → Pair} (hl : Lin E) : E ⟨0, 0⟩ = ⟨0, 0⟩ := by
  have e : (⟨0, 0⟩ : Pair) = psc 0 ⟨0, 0⟩ := by ext <;> simp <;> constructive_arith
  rw [e, hl.2]; ext <;> simp <;> constructive_arith

theorem emb_add (E2 E3 : Pair → Pair) (w c d : Pair) :
    emb E2 E3 w (c + d) = emb E2 E3 w c + emb E2 E3 w d := by
  ext <;> simp [emb] <;> constructive_arith

theorem emb_unit (E2 E3 : Pair → Pair) (w : Pair) (r : Moves.Fraction) :
    emb E2 E3 w ⟨⟨r, 0⟩, ⟨0, 0⟩⟩ = psc r w := by
  ext <;> simp [emb] <;> constructive_arith

theorem psc_eq_zero (r : Moves.Fraction) (w : Pair) (h : psc r w = ⟨0, 0⟩) (hw : w ≠ ⟨0, 0⟩) : r = 0 := by
  have h1 := congrArg (fun x => x.p.re) h
  have h2 := congrArg (fun x => x.p.im) h
  have h3 := congrArg (fun x => x.q.re) h
  have h4 := congrArg (fun x => x.q.im) h
  simp at h1 h2 h3 h4
  apply Decidable.byContradiction
  intro hr
  apply hw
  have zp : ∀ x : Moves.Fraction, r * x = 0 → x = 0 := fun x hx =>
    (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero hx).resolve_left hr
  ext <;> simp <;> apply zp <;> constructive_arith

/-- The built piece sits faithfully: different coordinates give different values. -/
theorem emb_injective {E1 E2 E3 E4 : Pair → Pair} (h : Works E1 E2 E3 E4) (w : Pair)
    (hw1 : E1 w = w) (hw4 : E4 w = E2 w) (hw : w ≠ ⟨0, 0⟩) (c : Pair)
    (hc : emb E2 E3 w c = ⟨0, 0⟩) : c = ⟨0, 0⟩ := by
  have I := emb_intertwines h w hw1 hw4
  have z1 : ∀ c, emb E2 E3 w c = ⟨0, 0⟩ → emb E2 E3 w (S1 c) = ⟨0, 0⟩ := fun c hc => by
    rw [← (I c).1, hc, lin_zero h.l1]
  have z2 : ∀ c, emb E2 E3 w c = ⟨0, 0⟩ → emb E2 E3 w (S2 c) = ⟨0, 0⟩ := fun c hc => by
    rw [← (I c).2.1, hc, lin_zero h.l2]
  have z3 : ∀ c, emb E2 E3 w c = ⟨0, 0⟩ → emb E2 E3 w (S3 c) = ⟨0, 0⟩ := fun c hc => by
    rw [← (I c).2.2.1, hc, lin_zero h.l3]
  have z4 : ∀ c, emb E2 E3 w c = ⟨0, 0⟩ → emb E2 E3 w (S4 c) = ⟨0, 0⟩ := fun c hc => by
    rw [← (I c).2.2.2, hc, lin_zero h.l4]
  have za : ∀ c d, emb E2 E3 w c = ⟨0, 0⟩ → emb E2 E3 w d = ⟨0, 0⟩ → emb E2 E3 w (c + d) = ⟨0, 0⟩ :=
    fun c d hc hd => by rw [emb_add, hc, hd]; ext <;> simp <;> constructive_arith
  have key : ∀ c, emb E2 E3 w c = ⟨0, 0⟩ → c.p.re = 0 := by
    intro c hc
    have h4 := za _ _ (za _ _ hc (z1 _ hc)) (z2 _ (z4 _ (za _ _ hc (z1 _ hc))))
    have e : c + S1 c + S2 (S4 (c + S1 c)) = ⟨⟨4 * c.p.re, 0⟩, ⟨0, 0⟩⟩ := by
      ext <;> simp [S1, S2, S4] <;> constructive_arith
    rw [e, emb_unit] at h4
    have := psc_eq_zero _ _ h4 hw
    constructive_arith
  have k0 := key c hc
  have k1 := key _ (z2 _ hc)
  have k2 := key _ (z3 _ hc)
  have k3 := key _ (z2 _ (z3 _ hc))
  simp [S2, S3] at k1 k2 k3
  ext <;> simp <;> constructive_arith

set_option linter.unusedSimpArgs false in
/-- Every working system has a nonzero value with E1 w = w and E4 w = E2 w: the seed of its built piece. -/
theorem works_has_seed {E1 E2 E3 E4 : Pair → Pair} (h : Works E1 E2 E3 E4) :
    ∃ w : Pair, w ≠ ⟨0, 0⟩ ∧ E1 w = w ∧ E4 w = E2 w := by
  obtain ⟨a1, s1'⟩ := h.l1
  obtain ⟨a2, s2'⟩ := h.l2
  obtain ⟨a3, s3'⟩ := h.l3
  obtain ⟨a4, s4'⟩ := h.l4
  let v : Pair := ⟨1, 0⟩
  let y := v + E1 v
  let y' := v + psc (-1) (E1 v)
  let A := y + E2 (E4 y)
  let B := E2 (y' + psc (-1) (E2 (E4 y')))
  let C := E3 (y' + E2 (E4 y'))
  let D := E2 (E3 (y + psc (-1) (E2 (E4 y))))
  have sum : psc 4 v = A + E2 B + E3 C + E3 (E2 D) := by
    simp only [A, B, C, D, y, y', a1, a2, a3, a4, s1', s2', s3', s4', h.q1, h.q2, h.q3, h.q4, h.a12, h.a13, h.a14,
      h.a23, h.a24, h.a34, psc_psc, psc_add]
    ext <;> simp <;> constructive_arith
  have good : ∀ X : Pair, X = A ∨ X = B ∨ X = C ∨ X = D → E1 X = X ∧ E4 X = E2 X := by
    intro X hX
    rcases hX with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;>
    simp only [A, B, C, D, y, y', a1, a2, a3, a4, s1', s2', s3', s4', h.q1, h.q2, h.q3, h.q4, h.a12, h.a13, h.a14,
      h.a23, h.a24, h.a34, psc_psc, psc_add] <;>
    ext <;> simp <;> constructive_arith
  by_cases hA : A = ⟨0, 0⟩
  · by_cases hB : B = ⟨0, 0⟩
    · by_cases hC : C = ⟨0, 0⟩
      · by_cases hD : D = ⟨0, 0⟩
        · exfalso
          rw [hA, hB, hC, hD, lin_zero h.l2, lin_zero h.l3] at sum
          have := congrArg (fun x => x.p.re) sum
          simp [v] at this
          constructive_arith
        · exact ⟨D, hD, good D (by simp)⟩
      · exact ⟨C, hC, good C (by simp)⟩
    · exact ⟨B, hB, good B (by simp)⟩
  · exact ⟨A, hA, good A (by simp)⟩

/-- Finding 16's built join is a working system. -/
theorem built_works : Works s1 s2 s3 mt := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  intros <;> ext <;> simp [s1, s2, s3, mt, flip, undo] <;> constructive_arith

/-- **Every working system holds the standard one.** Any four maps of pairs that work as three light-speed flips and
a mass turn carry a copy of the one standard system S1, S2, S3, S4 (signed swaps of four coordinates), placed
faithfully: a nonzero seed w, and the map from coordinates to values turns each Sᵢ into Eᵢ and loses nothing. The
built join is one such system, so it too is the standard one on its copy. -/
theorem holds_standard {E1 E2 E3 E4 : Pair → Pair} (h : Works E1 E2 E3 E4) :
    ∃ w : Pair, w ≠ ⟨0, 0⟩ ∧
      (∀ c, E1 (emb E2 E3 w c) = emb E2 E3 w (S1 c) ∧ E2 (emb E2 E3 w c) = emb E2 E3 w (S2 c) ∧
        E3 (emb E2 E3 w c) = emb E2 E3 w (S3 c) ∧ E4 (emb E2 E3 w c) = emb E2 E3 w (S4 c)) ∧
      (∀ c, emb E2 E3 w c = ⟨0, 0⟩ → c = ⟨0, 0⟩) := by
  obtain ⟨w, hw, hw1, hw4⟩ := works_has_seed h
  exact ⟨w, hw, emb_intertwines h w hw1 hw4, emb_injective h w hw1 hw4 hw⟩

end Zigzag

/-! ## Q. Doppler: speeds named by the Doppler factor, for Reality Check (Dec 4) -/

namespace Doppler

/-- Size of a number. -/
def mag (x : Moves.Fraction) : Moves.Fraction := if x < 0 then -x else x

/-- A velocity named by its Doppler factor D ≥ 0 (Bondi's k): its lift is D², and its speed, in units of light, is
the size of the wall speed `Wall.speed (D²)`. -/
def speed (D : Moves.Fraction) : Moves.Fraction := mag (Wall.speed (D * D))

/-- The moving clock's rate against a resting one: 2D/(D² + 1), the 1/a of the lean (a² = (s + 1)²/(4s), s = D²). -/
def rate (D : Moves.Fraction) : Moves.Fraction := 2 * D / (D * D + 1)

-- `sq_nn`: same statement as `Moves.Missing.sq_nonneg`, kept there (one proof per fact, Dec 17, 2026).

theorem den_pos (D : Moves.Fraction) : 0 < D * D + 1 := by have := Moves.Missing.sq_nonneg D; constructive_arith

theorem mag_sq (x : Moves.Fraction) : mag x * mag x = x * x := by unfold mag; split <;> constructive_arith

theorem speed_eq (D : Moves.Fraction) : speed D = mag ((D * D - 1) / (D * D + 1)) := by
  unfold speed Wall.speed; rfl

-- `cancel`: same statement as `LeaningHelix.Front.cancel'`, kept there (one proof per fact, Dec 17, 2026).

/-- The speed squared, times (D² + 1)², is (D² − 1)². -/
theorem speed_sq (D : Moves.Fraction) :
    speed D * speed D * ((D * D + 1) * (D * D + 1)) = (D * D - 1) * (D * D - 1) := by
  rw [speed_eq, mag_sq]
  have := den_pos D
  have hm : (D * D - 1) / (D * D + 1) * (D * D + 1) = D * D - 1 := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  generalize (D * D - 1) / (D * D + 1) = q at hm ⊢
  calc q * q * ((D * D + 1) * (D * D + 1)) = (q * (D * D + 1)) * (q * (D * D + 1)) := by constructive_arith
    _ = (D * D - 1) * (D * D - 1) := by rw [hm]

theorem lt_one_iff (n p q : Moves.Fraction) (hp : 0 < p) (h : q * p = n) : q < 1 ↔ n < p := by
  constructor
  · intro hq; have := OrderedFieldFacts.mul_lt_mul_of_pos_right hq hp; constructive_arith
  · intro hn
    by_cases hq1 : q = 1
    · subst hq1; constructive_arith
    · rcases (OrderedFieldFacts.le_total (a := q) (b := 1)) with h1 | h1
      · constructive_arith
      · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 (OrderedFieldFacts.le_of_lt hp); constructive_arith

theorem neg_one_lt_iff (n p q : Moves.Fraction) (hp : 0 < p) (h : q * p = n) : -1 < q ↔ -p < n := by
  have := lt_one_iff (-n) p (-q) hp (by constructive_arith)
  constructor
  · intro hq; have := this.mp (by constructive_arith); constructive_arith
  · intro hn; have := this.mpr (by constructive_arith); constructive_arith

theorem frac_mul (D : Moves.Fraction) : (D * D - 1) / (D * D + 1) * (D * D + 1) = D * D - 1 := by
  have := den_pos D
  exact OrderedFieldFacts.div_mul_cancel (by constructive_arith)

theorem sq_pos_iff (D : Moves.Fraction) (h : 0 ≤ D) : 0 < D * D ↔ 0 < D := by
  constructor
  · intro h2
    rcases (OrderedFieldFacts.le_total (a := D) (b := 0)) with h3 | h3
    · have : D = 0 := by constructive_arith
      subst this; constructive_arith
    · rcases (OrderedFieldFacts.le_total (a := D) (b := 0)) with h4 | h4
      · have : D = 0 := by constructive_arith
        subst this; constructive_arith
      · have : D ≠ 0 := by intro e; subst e; constructive_arith
        constructive_arith
  · intro h2; exact OrderedFieldFacts.mul_pos h2 h2

/-- Below light exactly on the wall's near side (core result C114, `Wall.below_light_iff`). -/
theorem below_iff (D : Moves.Fraction) (h : 0 ≤ D) : speed D < 1 ↔ 0 < D := by
  have hp := den_pos D
  have hm := frac_mul D
  have a := lt_one_iff _ _ _ hp hm
  have b := neg_one_lt_iff _ _ _ hp hm
  have c := sq_pos_iff D h
  rw [speed_eq]; unfold mag
  split
  · constructor
    · intro e; have := b.mp (by constructive_arith); exact c.mp (by constructive_arith)
    · intro e; have := b.mpr (by have := c.mpr e; constructive_arith); constructive_arith
  · constructor
    · intro e; have := a.mp e; rename_i hx
      have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_not_lt hx) (OrderedFieldFacts.le_of_lt hp)
      exact c.mp (by constructive_arith)
    · intro e; exact a.mpr (by constructive_arith)

/-- Light speed exactly at the wall D = 0 (core result C114, `Wall.light_iff_wall`). -/
theorem light_iff_wall (D : Moves.Fraction) (h : 0 ≤ D) : speed D = 1 ↔ D = 0 := by
  have hp := den_pos D
  have hm := frac_mul D
  have bl := below_iff D h
  constructor
  · intro e
    rcases (OrderedFieldFacts.le_total (a := D) (b := 0)) with h1 | h1
    · constructive_arith
    · rcases (OrderedFieldFacts.le_total (a := 0) (b := D)) with h2 | h2
      · by_cases hz : D = 0
        · exact hz
        · have : 0 < D := by constructive_arith
          have := bl.mpr this; constructive_arith
      · constructive_arith
  · intro e; subst e
    rw [speed_eq]; unfold mag
    have : ((0:Moves.Fraction) * 0 - 1) / (0 * 0 + 1) = -1 := by
      have := frac_mul 0; constructive_arith
    rw [this]; constructive_arith

/-- A moving clock below light runs at a positive rate. -/
theorem rate_pos (D : Moves.Fraction) (h : 0 < D) : 0 < rate D := by
  unfold rate
  have hp := den_pos D
  have hm : 2 * D / (D * D + 1) * (D * D + 1) = 2 * D := OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  rcases (OrderedFieldFacts.le_total (a := 2 * D / (D * D + 1)) (b := 0)) with h1 | h1
  · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 (OrderedFieldFacts.le_of_lt hp); constructive_arith
  · rcases (OrderedFieldFacts.le_total (a := 2 * D / (D * D + 1)) (b := 0)) with h2 | h2
    · have : 2 * D / (D * D + 1) = 0 := by constructive_arith
      rw [this] at hm; constructive_arith
    · by_cases hz : 2 * D / (D * D + 1) = 0
      · rw [hz] at hm; constructive_arith
      · constructive_arith

/-- The rate is slowed by γ: rate² = 1 − speed² (core result C114, `Wall.lean_hyperbola`). -/
theorem rate_sq (D : Moves.Fraction) : rate D * rate D = 1 - speed D * speed D := by
  have hp := den_pos D
  have hne : (D * D + 1) * (D * D + 1) ≠ 0 := by have := OrderedFieldFacts.mul_pos hp hp; constructive_arith
  apply LeaningHelix.Front.cancel' _ _ _ hne
  have hs := speed_sq D
  have hr : rate D * (D * D + 1) = 2 * D := by unfold rate; exact OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  constructive_arith

/-- Composing two velocities multiplies their Doppler factors, which is the operation on dial k: the elements
(D² − 1)/k and (E² − 1)/k compose by a + b + k·ab to ((DE)² − 1)/k (the lift, `CircleOp.circK_lift`; written out here, `a + b + k·ab` is `CircleOp.circK k a b`). -/
theorem compose_is_operation (k D E : Moves.Fraction) (hk : k ≠ 0) :
    let a := (D * D - 1) / k
    let b := (E * E - 1) / k
    a + b + k * a * b = ((D * E) * (D * E) - 1) / k := by
  constructive_arith

theorem mag_nn (x : Moves.Fraction) : 0 ≤ mag x := by unfold mag; split <;> constructive_arith

/-- Every speed off rest is positive: D² ≠ 1 gives speed D > 0. -/
theorem speed_pos (D : Moves.Fraction) (h : D * D ≠ 1) : 0 < speed D := by
  have hs := speed_sq D
  have hn : 0 ≤ speed D := by unfold speed; exact mag_nn _
  cases Decidable.em (speed D = 0) with
  | inl h0 =>
    rw [h0] at hs
    have : (D * D - 1) * (D * D - 1) = 0 := by constructive_arith
    cases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero this with
    | inl a => exact absurd (by constructive_arith) h
    | inr a => exact absurd (by constructive_arith) h
  | inr h0 => constructive_arith

end Doppler

/-! ## R. The off-centre writer in the built rule: offset, spin and the loop (Dec 4) -/

namespace Zigzag

/-- The writer's offset directions: the mass turn after a speed flip (finding 21). The offset itself is
`psc (1 / (2 * m))` of these: ħ/(2mc) in units where the light speed and ħ are 1. -/
def off1 (x : Pair) : Pair := mt (s1 x)
def off2 (x : Pair) : Pair := mt (s2 x)
def off3 (x : Pair) : Pair := mt (s3 x)

set_option linter.unusedSimpArgs false in
/-- Each offset direction done twice is nothing: the offset has one fixed size every way. -/
theorem off_twice (x : Pair) : off1 (off1 x) = x ∧ off2 (off2 x) = x ∧ off3 (off3 x) = x := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [off1, off2, off3, mt, s1, s2, s3, flip, undo] <;> ext <;> simp <;> constructive_arith

set_option linter.unusedSimpArgs false in
theorem off1_psc (r : Moves.Fraction) (x : Pair) : off1 (psc r x) = psc r (off1 x) := by
  simp only [off1, mt, s1, flip, undo, psc]; ext <;> simp <;> constructive_arith

/-- **The offset's size.** With the offset R = off1 / (2m), R done twice is 1/(4m²): the writer sits ħ/(2mc) off
its centre, in every state. -/
theorem offset_size (m : Moves.Fraction) (hm : m ≠ 0) (x : Pair) :
    psc (1 / (2 * m)) (off1 (psc (1 / (2 * m)) (off1 x))) = psc (1 / (4 * (m * m))) x := by
  rw [off1_psc, psc_psc, (off_twice x).1]
  have : 1 / (2 * m) * (1 / (2 * m)) = 1 / (4 * (m * m)) := by constructive_arith
  rw [this]

set_option linter.unusedSimpArgs false in
/-- **The speed turns into the offset at rate 2m**, along every direction (a, b, c): the speed flip's change under
the rest rule G = m·mt is G-commutator [sp, G] = 2m·(sp after mt). -/
theorem speed_turns (a b c m : Moves.Fraction) (x : Pair) :
    sp a b c (psc m (mt x)) + psc (-1) (psc m (mt (sp a b c x))) = psc (2 * m) (sp a b c (mt x)) := by
  simp only [sp, psc, mt, s1, s2, s3, flip, undo]; ext <;> simp <;> constructive_arith

set_option linter.unusedSimpArgs false in
/-- **And the offset turns back into the speed**, with the sign that closes the circle: [sp∘mt, G] = −2m·sp. With
`speed_turns`, the speed and the offset turn into each other at rate 2m: a circle of radius 1/(2m) gone round at
light speed. -/
theorem offset_turns_back (a b c m : Moves.Fraction) (x : Pair) :
    sp a b c (mt (psc m (mt x))) + psc (-1) (psc m (mt (sp a b c (mt x)))) = psc (-2 * m) (sp a b c x) := by
  simp only [sp, psc, mt, s1, s2, s3, flip, undo]; ext <;> simp <;> constructive_arith

/-- The spin along z: half the mass turn after the x and y flips. -/
def spinZ (x : Pair) : Pair := psc (1 / 2) (mt (s1 (s2 x)))

set_option linter.unusedSimpArgs false in
/-- **Spin ½.** The spin done twice is 1/4: its readings are ±1/2. -/
theorem spin_half (x : Pair) : spinZ (spinZ x) = psc (1 / 4) x := by
  simp only [spinZ, psc, mt, s1, s2, flip, undo]; ext <;> simp <;> constructive_arith

set_option linter.unusedSimpArgs false in
/-- The spin is kept at rest: it commutes with the mass turn. -/
theorem spin_kept (x : Pair) : mt (spinZ x) = spinZ (mt x) := by
  simp only [spinZ, psc, mt, s1, s2, flip, undo]; ext <;> simp <;> constructive_arith

set_option linter.unusedSimpArgs false in
/-- The spin's turn s1∘s2 turns the x flip into the y flip: [s1∘s2, s1] = −2·s2. -/
theorem spin_turns_flips (x : Pair) : s1 (s2 (s1 x)) + psc (-1) (s1 (s1 (s2 x))) = psc (-2) (s2 x) := by
  simp only [psc, s1, s2, flip, undo]; ext <;> simp <;> constructive_arith

set_option linter.unusedSimpArgs false in
/-- **The loop is twice the spin.** The offset crossed with the momentum, m·(R_x·s_y − R_y·s_x) with R = off/(2m),
is exactly 2·spinZ. Read as a current loop, its moment is twice what the spin alone would give: Dirac's g = 2
(the loop-current reading is borrowed; known, Huang 1952). -/
theorem loop_twice_spin (m : Moves.Fraction) (hm : m ≠ 0) (x : Pair) :
    psc m (psc (1 / (2 * m)) (off1 (s2 x)) + psc (-1) (psc (1 / (2 * m)) (off2 (s1 x)))) = psc 2 (spinZ x) := by
  have h : m * (1 / (2 * m)) = 1 / 2 := by constructive_arith
  simp only [spinZ, off1, off2, psc, mt, s1, s2, flip, undo]; ext <;> simp <;> constructive_arith

/-- The size squared of a four-part value. -/
def dot (x y : Pair) : Moves.Fraction := x.p.re * y.p.re + x.p.im * y.p.im + x.q.re * y.q.re + x.q.im * y.q.im

set_option linter.unusedSimpArgs false in
/-- The speed flips are mirrors: dot (sp x) y = dot x (sp y). -/
theorem flips_mirror (a b c : Moves.Fraction) (x y : Pair) : dot (sp a b c x) y = dot x (sp a b c y) := by
  simp only [dot, sp, psc, s1, s2, s3, flip, undo]; simp; constructive_arith

set_option linter.unusedSimpArgs false in
/-- **The mass turn keeps the size squared.** It is skew, dot (mt x) y = −dot x (mt y), so dot (mt x) x = 0: under
the rest rule the sum of squares never changes. A plain reversal walk (rule m·(F − 1)) keeps the plain sum instead;
that is the line between quantum and classical averages (finding 21). -/
theorem mass_skew (x y : Pair) : dot (mt x) y = -dot x (mt y) := by
  simp only [dot, mt, flip, undo]; simp; constructive_arith

theorem mass_keeps_size (x : Pair) : dot (mt x) x = 0 := by
  have := mass_skew x x
  have e : dot x (mt x) = dot (mt x) x := by simp only [dot]; constructive_arith
  constructive_arith

end Zigzag

/-! ## S. The massive writer lasts and moves (finding 22, for Reality Check's "something that lasts and moves")

The light-speed writer with a turn weight, on a line: each cell holds a right-moving and a left-moving part (Gaussian
rationals); one tick turns them (keep weight c, turn weight s, c² + s² = 1, the circle's turn of `Zigzag`) and steps the
right part right, the left part left. Known math: the Feynman checkerboard and the one-dimensional quantum walk (Meyer
1996; Bialynicki-Birula 1994). Its turn follows from axiom 2's own zero (C119); it rests on axiom 6's tick and axiom 7's complex values, both
flagged, so it is partly derived. -/
namespace Walker

/-- One cell of the writer: the right-moving part a and the left-moving part b, each a complex value written out
(re, im). -/
structure Cell where
  aR : Moves.Fraction
  aI : Moves.Fraction
  bR : Moves.Fraction
  bI : Moves.Fraction

def norm (z : Cell) : Moves.Fraction := z.aR * z.aR + z.aI * z.aI + z.bR * z.bR + z.bI * z.bI

/-- The turn at a cell: keep weight c, turn weight s (a' = c·a − i·s·b, b' = −i·s·a + c·b). -/
def coin (c s : Moves.Fraction) (z : Cell) : Cell :=
  { aR := c * z.aR + s * z.bI, aI := c * z.aI - s * z.bR,
    bR := s * z.aI + c * z.bR, bI := c * z.bI - s * z.aR }

def normA (z : Cell) : Moves.Fraction := z.aR * z.aR + z.aI * z.aI
def normB (z : Cell) : Moves.Fraction := z.bR * z.bR + z.bI * z.bI

theorem coin_keeps (c s : Moves.Fraction) (h : c * c + s * s = 1) (z : Cell) : norm (coin c s z) = norm z := by
  unfold norm coin; simp only
  have : (c * z.aR + s * z.bI) * (c * z.aR + s * z.bI) + (c * z.aI - s * z.bR) * (c * z.aI - s * z.bR) +
      (s * z.aI + c * z.bR) * (s * z.aI + c * z.bR) + (c * z.bI - s * z.aR) * (c * z.bI - s * z.aR) =
      (c * c + s * s) * (z.aR * z.aR + z.aI * z.aI + z.bR * z.bR + z.bI * z.bI) := by constructive_arith
  rw [this, h]; constructive_arith

/-- Total over the first n sites. -/
def tot (n : Nat) (f : Nat → Moves.Fraction) : Moves.Fraction := ((List.range n).map f).sum

/-- `tot` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem tot_eq_aggregate (n : Nat) (f : Nat → Moves.Fraction) : tot n f = (CircleOp.chain 0 ((List.range n).map f)).aggregate :=
  (Moves.list_sum_eq_aggregate List.sum (fun x => x) rfl (fun _ _ => List.sum_cons) _).trans (by rw [List.map_id'])

theorem tot_succ (n : Nat) (f : Nat → Moves.Fraction) : tot (n + 1) f = tot n f + f n := by
  unfold tot; rw [List.range_succ, List.map_append, List.sum_append]; simp; constructive_arith

theorem tot_shift (n : Nat) (f : Nat → Moves.Fraction) : tot (n + 1) f = f 0 + tot n (fun x => f (x + 1)) := by
  rw [tot_eq_aggregate, tot_eq_aggregate, List.range_succ_eq_map, List.map_cons, List.map_map, CircleOp.aggregate_cons,
    CircleOp.circK_weight_zero]; rfl

theorem tot_congr (n : Nat) (f g : Nat → Moves.Fraction) (h : ∀ x, x < n → f x = g x) : tot n f = tot n g := by
  rw [tot_eq_aggregate, tot_eq_aggregate]; exact Moves.aggregate_map_congr 0 fun x hx => h x (List.mem_range.mp hx)

/-- Rolling a ring by one site keeps the total. -/
theorem tot_roll (m : Nat) (f : Nat → Moves.Fraction) : tot (m + 1) (fun x => f ((x + 1) % (m + 1))) = tot (m + 1) f := by
  rw [tot_succ, Nat.mod_self, tot_shift m f]
  have : tot m (fun x => f ((x + 1) % (m + 1))) = tot m (fun x => f (x + 1)) :=
    tot_congr m _ _ (fun x hx => by rw [Nat.mod_eq_of_lt (by constructive_linarith_cases)])
  rw [this]; constructive_arith

theorem tot_roll_back (m : Nat) (f : Nat → Moves.Fraction) : tot (m + 1) (fun x => f ((x + m) % (m + 1))) = tot (m + 1) f := by
  have h := tot_roll m (fun y => f ((y + m) % (m + 1)))
  rw [← h]
  apply tot_congr; intro x hx
  congr 1
  rcases Nat.lt_or_ge (x + 1) (m + 1) with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    have : x + 1 + m = x + (m + 1) := by constructive_linarith_cases
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have hx' : x = m := by constructive_linarith_cases
    subst hx'
    rw [Nat.mod_self]; simp [Nat.mod_eq_of_lt (show x < x + 1 by constructive_linarith_cases)]

theorem tot_add (n : Nat) (f g : Nat → Moves.Fraction) : tot n (fun x => f x + g x) = tot n f + tot n g := by
  simp only [tot_eq_aggregate]; exact Moves.aggregate_zero_map_add _ f g

/-- One tick on a ring of m + 1 sites: turn at every cell, then the right part moves one site right and the left
part one site left. -/
def step (m : Nat) (c s : Moves.Fraction) (ψ : Nat → Cell) (x : Nat) : Cell :=
  let r := coin c s (ψ ((x + m) % (m + 1)))
  let l := coin c s (ψ ((x + 1) % (m + 1)))
  { aR := r.aR, aI := r.aI, bR := l.bR, bI := l.bI }

/-- The writer lasts: one tick keeps the total weight on the ring. -/
theorem step_keeps (m : Nat) (c s : Moves.Fraction) (h : c * c + s * s = 1) (ψ : Nat → Cell) :
    tot (m + 1) (fun x => norm (step m c s ψ x)) = tot (m + 1) (fun x => norm (ψ x)) := by
  have e : ∀ x, norm (step m c s ψ x) =
      normA (coin c s (ψ ((x + m) % (m + 1)))) + normB (coin c s (ψ ((x + 1) % (m + 1)))) := by
    intro x; unfold norm normA normB step; simp only; constructive_arith
  rw [show (fun x => norm (step m c s ψ x)) = fun x =>
      normA (coin c s (ψ ((x + m) % (m + 1)))) + normB (coin c s (ψ ((x + 1) % (m + 1)))) from funext e]
  rw [tot_add, tot_roll_back m (fun y => normA (coin c s (ψ y))), tot_roll m (fun y => normB (coin c s (ψ y))),
    ← tot_add]
  apply tot_congr; intro x _
  have := coin_keeps c s h (ψ x)
  unfold norm normA normB at *; constructive_arith

/-- Complex values written out. -/
structure G where
  re : Moves.Fraction
  im : Moves.Fraction

def G.mul (x y : G) : G := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def G.add (x y : G) : G := ⟨x.re + y.re, x.im + y.im⟩

/-- A 2 × 2 array of complex values. -/
structure M2 where
  a : G
  b : G
  c : G
  d : G

def M2.mul (x y : M2) : M2 :=
  ⟨(x.a.mul y.a).add (x.b.mul y.c), (x.a.mul y.b).add (x.b.mul y.d),
   (x.c.mul y.a).add (x.d.mul y.c), (x.c.mul y.b).add (x.d.mul y.d)⟩

/-- One tick on a plane wave with wave factor e^{ik} = p + iq: the turn (keep c, turn s), then the right part picks
up e^{−ik} and the left part e^{ik}. -/
def tick (c s p q : Moves.Fraction) : M2 :=
  ⟨⟨c * p, -(c * q)⟩, ⟨-(s * q), -(s * p)⟩, ⟨s * q, -(s * p)⟩, ⟨c * p, c * q⟩⟩

/-- The wave's tick obeys U² = 2·c·cos k·U − 1, so its two frequencies ω have cos ω = c·cos k. -/
theorem tick_square (c s p q : Moves.Fraction) (hcs : c * c + s * s = 1) (hpq : p * p + q * q = 1) :
    let U := tick c s p q
    let W := U.mul U
    W.a = ⟨2 * c * p * U.a.re - 1, 2 * c * p * U.a.im⟩ ∧ W.b = ⟨2 * c * p * U.b.re, 2 * c * p * U.b.im⟩ ∧
    W.c = ⟨2 * c * p * U.c.re, 2 * c * p * U.c.im⟩ ∧ W.d = ⟨2 * c * p * U.d.re - 1, 2 * c * p * U.d.im⟩ := by
  simp only [tick, M2.mul, G.mul, G.add, G.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> constructive_arith

/-- Squared group speed of the wave with cos k = p: c²(1 − p²)/(1 − c²p²). -/
def speedSq (c p : Moves.Fraction) : Moves.Fraction := c * c * (1 - p * p) / (1 - c * c * p * p)

/-- With a turn weight (s ≠ 0, so c² < 1), no wave outruns c: speed² ≤ c² < 1. -/
theorem speed_below (c p : Moves.Fraction) (hc : c * c < 1) (hp : p * p ≤ 1) : speedSq c p ≤ c * c := by
  have h0 := Moves.Missing.sq_nonneg c
  have hd : 0 < 1 - c * c * p * p := by
    have : c * c * (p * p) ≤ c * c * 1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hp h0
    constructive_arith
  have hm : speedSq c p * (1 - c * c * p * p) = c * c * (1 - p * p) := by
    unfold speedSq; exact OrderedFieldFacts.div_mul_cancel (by constructive_arith)
  have key : c * c * (1 - p * p) ≤ c * c * (1 - c * c * p * p) := by
    have h1 : 0 ≤ c * c * (p * p) := OrderedFieldFacts.mul_nonneg h0 (Moves.Missing.sq_nonneg p)
    have h2 : c * c * (p * p) * (c * c) ≤ c * c * (p * p) * 1 :=
      OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_of_lt hc) h1
    constructive_arith
  have ht : speedSq c p ≤ c * c ∨ c * c ≤ speedSq c p := OrderedFieldFacts.le_total
  cases ht with
  | inl h => exact h
  | inr h =>
    cases Decidable.em (speedSq c p = c * c) with
    | inl e => rw [e]; exact OrderedFieldFacts.le_refl
    | inr ne =>
      have hlt : c * c < speedSq c p := by constructive_arith
      have := OrderedFieldFacts.mul_lt_mul_of_pos_right hlt hd
      constructive_arith

/-- The fastest wave (cos k = 0) moves at exactly c. -/
theorem speed_top (c : Moves.Fraction) : speedSq c 0 = c * c := by unfold speedSq; constructive_arith

/-- The wave that doesn't vary along the line (cos k = 1) stands still. -/
theorem speed_rest (c : Moves.Fraction) (_hc : c * c < 1) : speedSq c 1 = 0 := by unfold speedSq; constructive_arith

/-- With no turn weight (s = 0, c² = 1) every wave that moves at all moves at light speed. -/
theorem massless_light (p : Moves.Fraction) (hp : p * p < 1) : speedSq 1 p = 1 := by
  unfold speedSq
  have hd : (1:Moves.Fraction) - 1 * 1 * p * p = 1 * 1 * (1 - p * p) := by constructive_arith
  rw [hd, OrderedFieldFacts.div_def]; exact OrderedFieldFacts.mul_inv_cancel _ (by constructive_arith)

end Walker

end LeaningHelix
