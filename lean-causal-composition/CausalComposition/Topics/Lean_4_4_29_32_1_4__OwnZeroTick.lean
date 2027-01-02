/-
  4.4.29.32.1.4 Own-zero tick: does axiom 2 give axiom 6's tick part?
  ===================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/
  4_4_29_32_1_4__own-zero-tick/README.md and its checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`.

  Axiom 6's one flag is its tick part: a frame's tick, which writes the next entry from the last two, counts as one of
  axiom 6's turns only if the last two entries are read as one two-part value. Round 6 (4.4.29.32.1.2) drew the rest of
  axiom 6 from axiom 2's own zero. Here the same reading is put on a frame's history.

  A. `tick_from_zero`: if moving the frame's zero by c moves both entries by c and the next entry by c, the tick sees
     only the step between the entries (built by the operation): next = now ∘ h(step).
  B. `NoSharedZero.rezero_is_mult` (round 6's theorem, read on the step): if, besides, moving the frame's zero of rate (its rest) by c moves the step by c, then
     h(step) = step ∘ w with one fixed w: next = now ∘ step ∘ w, the steady clock plus a constant pull.
  C. `dial0_tick`, `dual_tick`: on dial 0 over the integers that is next = 2·now − before + w, and on the pair
     (step, now) it is multiplication by the dual value 1 + ε after a shift by w: the last two entries are one two-part
     value, and the tick turns it.
  D. Misses kept. `meeting_loses`: reading the two entries as a meeting record (round 3 of 4.4.29.32.1.3) gives their
     product, which loses them. `spring_moves_zero`: a pull with a centre (a spring at a fixed place) depends on where
     the zero sits, so a pull has to come from relative places. `ring3_zero`: a pull toward neighbours keeps the own
     zero. `cubic2_zero`, `cubic2_not_linear`: so does a cubic pull, which isn't linear, so own zero alone doesn't make
     a pull linear.
  E. Round 2. `any_pull_undone`: keeping information doesn't force linearity, since a two-entry tick with any pull is
     undone. `built_linear`, `cubic_not_built`: a pull built from the neighbour displacements by the operation (a
     meeting) is a whole-number mix of them, so it is linear, and the cubic isn't built. `magic_step`: at strength 1
     a wave moves exactly one cell per tick.
  F. Round 3. `lone_rezero_const`: a pull that can't see a neighbour's lone zero shift is constant, so neighbours'
     zeros are synced (axiom 3) before a pull exists. `cring3_zero`, `cring3_mirror`, `cring3_back`: a cubic pull
     toward both neighbours keeps the own zero, the mirror and the undo, yet isn't a meeting, so "a pull is a
     meeting" isn't derived from them.
  G. Round 4. `phase_pull_not_linear`, `built_phase`: a pull added to a phase can't be linear unless zero, while a
     meeting of phases is a whole-number turn round the clock.
  H. Round 5. `noSignal_iff`: a pull that sends no signal (two collections with the same mix stay alike after a
     tick, Gisin's argument with steering assumed) is exactly a straight line; `noSignal_linear` with no pull at rest;
     `cubic_pull_signals`; `built_noSignal`. No signalling does axiom 6's linearity job, given steering.
  I. Round 6. Steering built on two cells: `far_reading_keeps_mix` (any far frame leaves the near mix c·ΦΦᵀ);
     `steer_two_frames`, `readings_flat`, `readings_turned` (one shared record leaves {c, c} or {c + 1, c − 1}, the same
     mix); `steeredNoSignal_iff_noSignal` (no signal through that record is all of round 5's assumption);
     `cubic_steered_signals`; miss kept: `tally_reads_flat` (a tally can't be steered).
  J. Round 7. The three reading rules round 6 assumed, derived, every proof free of choice: `far_update_is_contraction`
     (a far reading that adds over records and leaves unlinked pairs alone is the contraction Φ w);
     `keeps_mix_forces_frame` (outcomes that keep every near mix form a frame); `sidePicks_member_by_member` (a reading
     that adds over side picks is the sum over members, axiom 1b); `reading_is_quadratic`,
     `readingNoSignal_iff_expectedValue` (a reading that can't signal is an expected value, from the parallelogram rule
     and `secondDiff_quadratic`); `displacement_weighted_noSignal`; miss kept: `quartic_reading_signals`.
  K. Round 8. Why a pull is built from meetings with the neighbours, free of choice: `ownZero_reads_differences`
     (own zero makes a pull read l − x and r − x); `pairNoSignal_affine` (no signal on the pair makes it a straight
     line in both at once); `Built.mix_eval` (every whole-number mix is a meeting); `pull_is_meeting` (the pull is the
     frame's rest plus a meeting); `mirror_equal_strength` (favouring neither neighbour, n times the sum); misses
     kept: `crossPull_signals` (the cross term passes every other rule), `onSite_spring_breaks_ownZero`.
  L. Round 9. No signal on the pair built from one shared record of the two neighbours and a far cell, free of
     choice: `pairReadings_flat`, `pairReadings_joined` (the flat far frame and a frame that ties the two neighbours
     together leave the same near mix); `steeredPair_midpoint`; `steeredPairNoSignal_iff_pairNoSignal` (no signal
     through that record is all of round 8's assumption); `pull_is_meeting_steered`; miss kept:
     `crossPull_passes_separate_steering` (steering each neighbour on its own lets the cross term through) beside
     `crossPull_steered_signals`.
  M. Round 10. No signal from locality, free of choice: a tick that is worked out from this cell's own record (axiom
     3a: the far reading writes nothing here, so the far frame is not one of its inputs) and is a sum over members in
     whatever frame the far cell was read (axiom 1b) sends no signal. `localTick_iff_noSignal` (one cell) and
     `localPairTick_iff_steeredPairNoSignal`, `pull_is_meeting_local` (the pair: the pull is a meeting from own zero
     and locality alone). Miss kept: `steer_two_frames` already shows the members differ from frame to frame, so the
     members are not this cell's record; a tick that reads them reads the far frame and breaks 3a.
  N. Round 11. The form of a reading from locality: one shared record of this cell and a far cell with four values,
     read in two far frames with the same mix (`pairFrames4_same_mix`, `steer4_uv00`), gives the parallelogram rule
     for a reading worked out from the record alone (`steeredReading_parallelogram`), and with an empty slot reading
     nothing that is all of rule 2 (`localReading_iff_readingNoSignal`). Miss kept: a constant reading passes every
     steering and still fails rule 2 (`constant_reading_passes_steering`, `constant_reading_signals`); a candidate for
     the empty slot is that the far cell's unlinked values are not an input either
     (`unlinked_far_values_read_nothing`, `readingNoSignal_of_local_padded`). `reading_on_line` and
     `reading_is_quadratic` now take the parallelogram rule (`ParallelogramReading`) instead of rule 2 (refactor).
  O. Round 12. Axiom 6 on every dial: the multiples of a step g under a + b + k·a·b add their counts for every k
     (`dialMultiple_meet`; dial 0 is n·g, `dialMultiple_zero`), so the derivation moves over unchanged to any values
     counted in steps (`StepCoords`, `pull_is_meeting_on`; from locality itself, `pull_is_meeting_local_on`); `valuesWithCountsOnDial` builds such values on any dial from one step with an undo, each value kept with its count. Values along a step are evenly spaced only when k·g² = 0
     (`dialMultiple_evenly_spaced_iff`), so round 6's reading counts steps. Miss kept: with totals in values the dial-k
     meeting signals exactly when k ≠ 0 (`dialMeet_noSignal_iff`); its pair-pick term is the cross term.
  P. Round 16. Which way a pull points (axiom 3b): on the checkerboard pattern the tick with round 8's pull moves the
     gap by gap' = (2 − 4n)·gap − gap_before, the rest dropping out (`checker_gap_of_pull`); that keeps one quantity
     (`keptQ_kept`), which has a floor exactly when 0 ≤ n ≤ 1 (`keptQ_floor_iff`, `floor_iff_strength`); a push or
     an overshoot has none (`keptQ_no_floor`) and its gap grows without bound (`off_strength_runs_away`). On whole
     numbers a pull with a floor has strength 0 or 1 (`floor_whole_strength`). Miss kept: at strength 1 the floor is
     reached by a growing gap (`keptQ_magic`, `magic_gap_grows`).
  Q. Round 17. What could hold a pair at rest: a spring to a fixed place breaks own zero, but a spring between two
     kinds at one place keeps it (`kindSpring_keepsOwnZero`), and it gives their relative motion a clock in place, a
     rest frequency (`kind_uniform_gap`, `kind_checker_gap`). The floor allows it exactly in a window
     (`kind_floor_iff`); at strength 1 the window is shut, so on whole numbers no mass fits (`no_mass_at_strength_one`).
  R. Round 18. Two ways to make room for a mass. A turn at the corner: the strength-1 wave is two parts, one moving
     each way (`magic_step`); turning them into each other each tick keeps a sum of squares for every turn
     (`cornerTurn_keeps`), so light stays at one cell per tick and the floor needs no window; the uniform part is a
     clock in place (`corner_uniform_turn`). On whole numbers the turn is none or a quarter (`whole_turn_cases`), and
     a quarter turn freezes everything (`quarter_turn_frozen`). A finer tick: the floor's window with a tick q times
     finer (`scaledKept_floor_iff`, `finer_tick_window`) gives a mass only if light is slower than one cell per tick
     (`light_speed_one_no_mass`). Miss kept: the corner turn needs the parts' zero to be a common turn, not a common
     shift (`cornerTurn_breaks_shift`).
  S. Round 19. Three space directions: with 2d neighbours the checkerboard gap has c = 2 − 4dn (`checker_gap_dims`),
     so the floor asks 0 ≤ d·n ≤ 1 (`dims_floor_iff`, with a tick q times finer). In three directions no whole-number
     pull passes (`three_dims_whole_no_pull`); a fraction at most 1/3 does, and below the edge round 17's mass window
     opens (`dims_mass_window`, `three_dims_room_for_mass`).
  T. Round 20. What could fix the strength: the floor's edge, d·n = 1, is the one strength where the tick stops reading
     the cell's own value (`edge_reads_no_self`) and becomes "reflect the value before through the neighbours' average",
     the same rule in every dimension (`edge_is_reflection`), exact for any profile along the diagonal
     (`diagonal_exact_three_dims`). Below the edge nothing tried picks a value; the edge itself leaves no mass.
  U. Round 21. The corner turn in three directions, on four parts per place (a quaternion, the number system that
     non-commuting turns pick): a turn keeps the size for every unit (`quaternion_turn_keeps`, from
     `GainLose.norm_mul`); beyond none, a quarter and a half, the whole quaternions (Hurwitz's) hold the unit
     (1 + i + j + k)/2, a sixth of a turn (`sixth_turn_unit_size`, `sixth_turn_unit_cube`, `sixth_turn_flips_in_three`), a clock at
     rest that is not frozen. Miss kept: its rest rate is of the grid's own size.
  V. Round 22. Small masses. Composites of whole turns stay whole turns (`whole_turns_closed`), and a whole turn is none
     or at least a sixth (`whole_turn_least_angle`): miss kept, no small mass from composing turns. Spread over a box
     of N cells the tick's own waves, with nothing added (`box_tick`, `box_left_wall`, `box_right_wall`), make a rest
     clock that flips every N ticks (`box_flips_in_N`, `box_three_moves`): a rest rate that falls as 1/N. Open: what
     holds the walls and sets N.
  W. Round 23. The walls: a cell with the quarter corner turn is a mirror (`quarter_turn_mirrors`); two such cells hold
     everything between them whatever the cells between carry (`walls_hold`), and with no turn between they carry a
     bouncing shape exactly (`wall_box_step`, `wall_box_inside`) that flips every 2N ticks (`wall_box_flips`): a
     rest clock with rate 1/(4N), its walls from the theory's own whole turns. Open: what sets N.
  X. Round 25. Can walls hold themselves: under the tick the theory gives, a profile at rest is a straight ramp
     (`rest_is_ramp`), so no wall between flat stretches can rest (`no_wall_at_rest`). Miss kept: a wall needs a term
     that favours some turns, which own zero rules out.
  Y. Round 27. Tetrahedra rederived: a cube splits into one regular tetrahedron and four octahedron corners
     (`cube_splits`), so tetrahedra and octahedra fill space; the 24 whole turns keep the tetrahedron
     (`whole_turns_keep_tetrahedron`), so they are its 12 turns, and the sixth turn is its threefold turn
     (`sixth_turn_cycles_axes`). Miss kept: the cells' held modes come in equal triplets, not three masses.
  Z. Round 28. Turning between cells: a turn at every hop is one common turn of the whole state (`hopTurn_repeat`),
     and every whole turn has order two or three (`whole_turns_order_two_or_three`), so its phases on a triplet give
     at most two rest rates. Miss kept: whole turns between cells can't split a triplet three ways.
  AA. Round 29. The gap around an edge of tetrahedra: no number of tetrahedra ever closes around an edge
     (`tetrahedra_never_close`), so the leftover turn is never whole. Miss kept: as a turn of space it still gives a
     triplet at most two masses, and phases taken from it don't reach the lepton ratios.
  AB. Round 30. Colour's eight: whole turns of a three-part value are only reorderings (`whole_three_part_turn`),
     while a fraction turn never repeats (`fraction_turn_never_repeats`), so small turns, and with them a continuous
     group like colour's, need a grain finer than whole numbers.
  AC. Round 31. The first fraction grains: two parts get no new turns before fifths
     (`two_part_grains_below_five_whole`); four parts get thirds first, and the first such turn, (1 + 2i + 2j)/3, is
     the tetrahedron's dihedral turn (`third_grain_turn_is_dihedral`, `third_grain_turn_size`). Miss kept: their
     angles, read as phases, don't give the lepton ratios.
  AD. Round 32. The octonion fabric: with whole-number octonions as cells, one imaginary unit squares every unit to
     its negative (`one_unit_makes_complex`) and pairs the other six into three complex parts
     (`one_unit_pairs_the_rest`), and the leftover of regrouping points along that unit and flips sign when two inputs
     swap (`octonion_leftover_flips`). Miss kept: the leftover is a handedness, but nothing in it tells the three
     parts apart, so the triplet stays equal.
  AE. Round 33. Triality: the octonion product gives a three-slot form Re((xy)z) that is unchanged when the slots are
     cycled (`triple_form_cycles`) and doesn't see regrouping (`regrouping_leftover_has_no_real_part`), so its three
     slots are three copies colour can't tell apart. Miss kept: a mass map that colour and the cycling leave alone
     has exactly Koide's form, but its three numbers are free, so any three masses fit.
  AF. Round 34. The hop between generations as a meeting: Koide's relation holds exactly when the stay's square is twice
     the hop's (`koide_iff_hop_size`); a meeting with two neighbours at strength 1 has stay 2 and hop 1, so it fixes the
     ratio at Q = 1/2 for every phase (`neighbour_meeting_gives_half`), and its rest rates keep the heaviest within
     three times the middle (`rest_rate_ratio_at_most_three`). Miss kept: the meeting fixes the ratio, at the wrong
     value.
  AG. Round 35. The right angle: two tetrahedral turns about different axes, taken in both orders and added, always
     give a hop of size √2 (`tetrahedral_turns_meet_at_right_angles`), and a turn with its own inverse stays 2
     (`tetrahedral_turn_stays_two`), so Koide's c² = 2n holds with no number tuned. Forced fit kept: adding both
     orders is a reading picked with the target in view; the phase it gives, 15°, misses the leptons' 12.73°.
  AH. Round 36. The sedenion level: one more doubling pairs each octonion unit with a new partner
     (`sedenion_doubles_each_unit`), and the three-fold symmetry this brings turns each pair's plane by a third of a
     turn, which no whole-number turn of a plane does (`no_whole_three_fold_turn_of_a_plane`). Miss kept: its three
     copies span only two directions, and with the symmetry in force they share one mass.
  AI. Round 37. Both orders from axiom 1: a pair term that adds over collections, has no first, and gives a value's
     own square when it meets itself must be half of both orders added (`pair_term_is_both_orders`), so round 35's
     reading is axiom 1c's pair pick for values that don't commute. Kept as readings: which values the generations
     carry, and that the mass table is built from pair terms.
  AJ. Round 38. A different centre around the sedenion zeros: at dial 1 a sedenion meeting can lose its second
     value (`dial_one_loses`) while at dial −1 the same pair keeps it (`dial_minus_one_keeps`); two dials together
     give the side picks a + b (`two_dials_give_side_picks`), and two neighbouring dials give the second value back
     exactly, for every pair of sedenions (`neighbour_dials_undo`).
  AK. Round 39. Generations related by a whole third-turn: turning a third-turn about one axis by a third-turn about
     another gives a third-turn about a third axis, and three such steps come back (`third_turn_cycles_the_other_axes`),
     so three different axes follow with no choice; but these tables all have the third invariant 96
     (`cycle_orbit_trace_cube`), not round 35's 108 (`mixed_triple_trace_cube`). Miss kept: the derived tables are the
     kind with a negative level, not the 15° kind.
  AL. Round 40. The mirror: a mirror of the tetrahedron reverses every generation's turn at once, so no motion with a
     mirror keeps any three-generation table (`no_mirror_keeps_a_table`), and round 35's 15° tables are kept by no
     motion at all (`mixed_tables_have_no_symmetry`). Miss kept: the mirrors don't pick the 15° tables; they are the
     tables with no symmetry, reached only by mirroring one generation alone.
  AM. Round 41. A tick difference between generations: a third-turn ticked twice is its reverse and three times is no
     turn (`third_turn_ticked_twice_reverses`), so round 30's tick difference between three generations reverses one
     but stops another (`tick_difference_stops_one`), and every such table has Koide's quotient 8/9
     (`tick_difference_gives_eight_ninths`). Miss kept: the tick never gives the 15° tables.
  AN. Round 44. A tripling ladder: triples with a third-turn twist in place of pairs with a half-turn twist. Three-part
     numbers a + bj + cj² (j³ = 1) multiply as circulant tables, commute and group (`three_part_assoc`), have a
     third-turn (`three_part_third_turn`) and a zero divisor (`three_part_zero_divisor`), and land on the Eisenstein
     numbers, the hexagon (`three_part_to_eisenstein_keeps_product`). Nine-part numbers: clock and shift over the
     Eisenstein numbers, each a third-turn (`shift_cubed`, `clock_cubed`), meet up to a third-turn
     (`clock_shift_third_turn`); their symmetry table SL(2,3) has the tetrahedron's double cover's order count
     (`tripled_symmetry_is_the_tetrahedron`). The operation at the Eisenstein dial 1 − ω keeps exactly a three-cycle
     (`eisenstein_dial_whole_turns`, `eisenstein_dial_cycle`); dial 3 on whole numbers is a single clock
     (`three_adic_clock_mod_81`); the heptagon cubic has no root mod 2 (`heptagon_cubic_no_root_mod_two`), the input to
     the cited norm test that makes a nine-part division algebra over the fractions. Misses kept: no division over the
     reals, and the masses are still not fixed.
  AO. Round 45. The three generations as the three slots of the nine-part numbers: the Fourier turn swaps the shift
     and the clock (`fourier_turns_shift_to_clock`, `fourier_turns_clock_to_shift`), so the table built from the
     generators and their undos, X + X² + Z + Z², is kept by it (`slot_table_kept_by_fourier`) only at equal weight
     (`fourier_gap_entry`, `only_equal_weight_kept`). It is a whole-number table (`slot_table_whole`) with Koide's phase
     15° (`slot_table_phase_fifteen`); Koide's 2/3 needs a stay of ±2 (`slot_stay_koide`), and stay 2 is the least
     that keeps every mass at or above zero, with the lightest at zero (`slot_stay_det`, `slot_stay_two_massless`).
     Round 35's 15° table, derived with no orientation chosen. Miss kept: still 15°, not the leptons' 12.73°.
  AP. Round 46. The weights of the clock and the shift: with weight q on the shift and p on the clock the table's
     levels add to 0, their squares to 6(p² + q²) and their product to 2(p³ + q³) (`slot_weighted_levels`), so
     108·det² − (squares)³ = 216(p − q)²(p⁴ + 2p³q + 2pq³ + q⁴) (`phase_gap_polynomial`, `slot_phase_gap`): for weights of
     the same sign the phase is at most 15°, reached only at equal weights (`slot_phase_at_most_fifteen`). Miss kept:
     the leptons' 12.73° needs the weights in the ratio 0.547, which no number the theory has produced gives.
  AQ. Round 47. A clock that counts in radians: three generations meeting round a ring read the hop b three times,
     since the product of their levels a + bω^k + b̄ω^(2k) is a³ + b³ + b̄³ − 3abb̄ (`ring_reads_hop_three_times`), so
     Koide's phase is a third of the turn round the ring, the hop's own angle. A radian clock makes that angle a
     number of radians per tick; at 2/9 the turn round the ring is 2/3 of a radian, and the expression language's cosine
     gives cos(2/3) to six places inside the leptons' band (`Moves.Limits.cos_two_thirds_six_places`, after the
     namespace). Miss kept: nothing in the theory sets the tick at 2/9 of a radian.
  AR. Round 48. Turns of one ninth of a radian: of 50 unit steps 1/N and hop counts h from the theory's counts, only
     two steps of 1/9 (and six of 1/27) land in the leptons' band, in exact fractions (`only_two_ninths_in_band`).
     The two steps read as round 37's two orders of a meeting. Miss kept: the nine is a reading, not derived.
  AS. Round 49. Deriving the ninth: the clock and shift translations move any of the nine points of the 3 × 3 torus
     to any other in exactly one way (`translations_act_regularly`), so a share of a tick's turn that they keep is
     the same at every point, a ninth of the whole (`translation_kept_share_is_a_ninth`). Miss kept: that the whole
     is one radian per tick is the radian clock, still assumed.
  AT. Round 51 (proposed axiom 8, withdrawn). A tick that turns as much as it walks: 64 small meetings at the
     quarter-turn, each moving the hand's tip across by 1/64 of the arm, walk exactly the arm's length and land on a
     direction whose cosine is inside cos 1's bracket, 0.5403 to 0.5404, with the arm stretched by under 0.8%
     (`tangent_walk_lands_on_cos_one`). The radian comes out of the rule rather than being put in.
  AU. Round 52. The generations on a sphere: with levels a + cₖ, the c's adding to zero, 3Σe² − 2(Σe)² =
     3(Σc² − 3a²) (`koide_cone_is_equal_parts`), so Koide's 2/3, the 45° cone round the diagonal, is exactly where the
     moving part of the three square-root masses is as large as their staying part.
  AV. Round 53 (rests on proposed axiom 8, withdrawn). One principle, moving as much as staying, read by adding
     and by compounding: one straight step as long as the arm turns the hand exactly an eighth of a turn
     (`straight_step_is_eighth_turn`), the cone's 45°, while many small steps close in on one radian (section AT).
  AW. Round 54 (its one-radian reading rests on proposed axiom 8, withdrawn). Deriving the split: two meetings of x land where one of 2x
     does, for every x, exactly on dial 0 (`chunk_free_iff_dial_zero`), and on the parabolic turn, the dial-0 turn
     (ε² = 0), n small steps of 1/n end at exactly an eighth of a turn at every grain n (`parabolic_walk_slope`),
     while on the elliptic turn they close in on one radian (section AT). So the one reading, a walk as long as the
     arm, gives 45° wherever the order of the parts carries nothing and one radian where it does.
  AX. Round 55. Testing the quarks: one common factor on a family's
     square-root masses scales the cone test by its square and never moves the family on or off the cone
     (`cone_test_scale_free`), so masses at one common scale give one answer at every common scale.
  AY. Round 57. Deriving the charges: the eight fillings of three colour
     slots come 1, 3, 3, 1 by how many are filled (`slot_fillings_by_size`); the shift leaves a filling alone exactly
     when it is empty or full (`shift_fixes_iff_empty_or_full`), and moves each other filling round three distinct
     ones (`coloured_fillings_come_in_threes`); a charge the shift keeps, totalling −1 on the full cell, is −1/3 per
     slot (`slot_charge_is_a_third`). So charges 0, −1/3, −2/3, −1 come with no colour, three colours, three, none.
  AZ. Round 59 (rests on proposed axiom 8, withdrawn). Do the quarks set the leptons' phase? The full cell's two
     complementary pieces, shares j/3 and (3 − j)/3, meet on the quarter-turn dial to the whole charge with a pair
     pick of j(3 − j)/9 across (`complementary_pieces_meet`), which is 2/9 for both quark splits and 0 for the empty
     and full one (`complementary_pair_picks`). Read as the electron's tick, that walks 2/9 of the arm; the reading is
     new, so it is flagged as a forced fit.
  BA. Round 62 (rests on proposed axiom 8, withdrawn). Two gears: a quarter-turn gear and a third-turn gear turning
     together reach twelve positions, each from exactly one pair of gear positions (`two_gears_reach_twelve`), and
     their clicks differ by one twelfth of a turn (`gear_clicks_differ_by_a_twelfth`).
  BB. Round 63 (rests on proposed axiom 8, withdrawn). Free and bound: a filling of the three colour slots is left
     as it is by the colour shift exactly when its charge is a whole number of the electron's
     (`shift_fixed_iff_whole_charge`): the states that can be read alone are the whole-charge ones.
-/
import CausalComposition.Topics.Lean_4_4_29_32_1_2__NoSharedZero
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Topics.Lean_0_1_7__JetFields
import FusedAlgebra.Foundations.Lean_7_1_2__TwoByTwoMatrix
import FusedAlgebra.Foundations.Lean_0_1_8__Undo
import FusedAlgebra.Topics.Lean_0_4_4_5__GainLose
import FusedAlgebra.Topics.Lean_0_4_4_2__Doubling
import FusedAlgebra.Foundations.Lean_9_2_5_4_1__ExpLogCos
import FusedAlgebra.Topics.Lean_2_2_7__ShapeDirections
namespace OwnZeroTick

/-! ## A–B. A tick that can't tell where the frame's zero, or its rest, sits -/
section General
variable {X : Type} (op : X → X → X) (e : X) (inv : X → X)

/-- A tick that moves with the frame's zero sees only the step `inv x ∘ y` between the entries. -/
theorem tick_from_zero (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (op_e : ∀ a, op a e = a)
    (op_inv : ∀ a, op a (inv a) = e) (inv_op : ∀ a, op (inv a) a = e)
    (T : X → X → X) (h : ∀ c x y, T (op c x) (op c y) = op c (T x y)) :
    ∀ x y, T x y = op x (T e (op (inv x) y)) := by
  intro x y
  have hx := h x e (op (inv x) y)
  rw [op_e, ← assoc, op_inv] at hx
  have ey : op e y = y := by rw [← op_inv y, assoc, inv_op, op_e]
  rw [ey] at hx
  exact hx

-- `tick_from_rest` (if moving the frame's rest by c moves the step by c, the step rule is one fixed multiplication):
-- same statement as `NoSharedZero.rezero_is_mult`, kept there; round 6's theorem one level up, read on the step
-- (one proof per fact, Dec 17, 2026).
end General

/-! ## C. Dial 0: the steady clock, and the dual turn -/
/-- On dial 0 the tick is next = now + step + w, with step = now − before. -/
def tick0 (w now before : Int) : Int := now + (now - before) + w

theorem dial0_tick (w now before : Int) : tick0 w now before = 2 * now - before + w := by
  simp only [tick0]; constructive_ring

/-- Both readings of A–B hold for `tick0`: moving the zero moves everything; moving the rest moves the step. -/
theorem tick0_zero (w c now before : Int) : tick0 w (c + now) (c + before) = c + tick0 w now before := by
  simp only [tick0]; constructive_ring
theorem tick0_rest (w c s now : Int) :
    tick0 w now (now - (c + s)) - now = c + (tick0 w now (now - s) - now) := by
  simp only [tick0]; constructive_ring

/-- Dual values (step, now): (a, b)·(c, d) = (a·c, a·d + b·c), with ε = (0, 1). -/
def dmul (x y : Int × Int) : Int × Int := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- The tick on (step, now) is multiplication by 1 + ε after the step is shifted by the pull w. -/
theorem dual_tick (w s now : Int) :
    (s + w, tick0 w now (now - s)) = dmul (s + w, now) (1, 1) := by
  simp only [tick0, dmul, Prod.mk.injEq]
  constructor <;> constructive_ring

/-! ## D. Misses -/
/-- A meeting record of two numbers is their product, which can't tell (1, 6) from (2, 3). -/
theorem meeting_loses : (1 : Int) * 6 = 2 * 3 ∧ ((1 : Int), (6 : Int)) ≠ (2, 3) := by decide

/-- A spring with a centre at 0: next = 2·now − before − w·now. Moving the zero by 1 doesn't move it by 1. -/
def spring (w now before : Int) : Int := 2 * now - before - w * now
theorem spring_moves_zero : spring 1 (1 + 0) (1 + 0) ≠ 1 + spring 1 0 0 := by decide

/-- Three cells in a ring, each pulled toward its neighbours: the pull sees only differences. -/
def ring3 (w : Int) (x y : Int × Int × Int) : Int × Int × Int :=
  (2 * x.1 - y.1 + w * (x.2.1 - 2 * x.1 + x.2.2),
   2 * x.2.1 - y.2.1 + w * (x.2.2 - 2 * x.2.1 + x.1),
   2 * x.2.2 - y.2.2 + w * (x.1 - 2 * x.2.2 + x.2.1))
def shift3 (c : Int) (x : Int × Int × Int) : Int × Int × Int := (c + x.1, c + x.2.1, c + x.2.2)

/-- A pull toward neighbours keeps the frame's own zero. -/
theorem ring3_zero (w c : Int) (x y : Int × Int × Int) :
    ring3 w (shift3 c x) (shift3 c y) = shift3 c (ring3 w x y) := by
  simp only [ring3, shift3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> constructive_ring

/-- A cubic pull toward one neighbour keeps the own zero too, and isn't linear: own zero doesn't force linearity. -/
def cubic2 (w : Int) (x y : Int × Int) : Int × Int :=
  (2 * x.1 - y.1 + w * (x.2 - x.1) ^ 3, 2 * x.2 - y.2 + w * (x.1 - x.2) ^ 3)
theorem cubic2_zero (w c : Int) (x y : Int × Int) :
    cubic2 w (c + x.1, c + x.2) (c + y.1, c + y.2) = (c + (cubic2 w x y).1, c + (cubic2 w x y).2) := by
  simp only [cubic2, Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;> constructive_ring
theorem cubic2_not_linear :
    cubic2 1 (2, 0) (0, 0) ≠ ((cubic2 1 (1, 0) (0, 0)).1 * 2, (cubic2 1 (1, 0) (0, 0)).2 * 2) := by decide

/-! ## E. Round 2: a pull that is a meeting is linear -/
/-- Keeping information doesn't help: a two-entry tick with any pull F is undone by the same tick run backwards. -/
theorem any_pull_undone (F : Int → Int) (now before : Int) :
    2 * now - (2 * now - before + F now) + F now = before := by constructive_ring

/-- Values built from a cell's two neighbour displacements by the operation, its undo and its zero. -/
inductive Built where
  | left | right | zero
  | meet (a b : Built)
  | undo (a : Built)

/-- On dial 0 the operation is +, the undo is −, the zero is 0. -/
def Built.eval (d1 d2 : Int) : Built → Int
  | .left => d1
  | .right => d2
  | .zero => 0
  | .meet a b => a.eval d1 d2 + b.eval d1 d2
  | .undo a => -(a.eval d1 d2)

/-- How many times each displacement is used, counting undos as −1. -/
def Built.count : Built → Int × Int
  | .left => (1, 0)
  | .right => (0, 1)
  | .zero => (0, 0)
  | .meet a b => (a.count.1 + b.count.1, a.count.2 + b.count.2)
  | .undo a => (-a.count.1, -a.count.2)

/-- Every built pull is a whole-number mix of the two displacements: linear. -/
theorem built_linear (d1 d2 : Int) (t : Built) : t.eval d1 d2 = t.count.1 * d1 + t.count.2 * d2 := by
  induction t with
  | left => simp [Built.eval, Built.count]
  | right => simp [Built.eval, Built.count]
  | zero => simp [Built.eval, Built.count]
  | meet a b ha hb => simp only [Built.eval, Built.count, ha, hb]; constructive_ring
  | undo a ha => simp only [Built.eval, Built.count, ha]; constructive_ring

/-- The cubic pull is not built: no meeting of the displacements gives d1³. -/
theorem cubic_not_built : ¬ ∃ t : Built, ∀ d1 d2, t.eval d1 d2 = d1 ^ 3 := by
  intro ⟨t, ht⟩
  have h1 := ht 1 0
  have h2 := ht 2 0
  rw [built_linear] at h1 h2
  simp at h1 h2
  constructive_linarith

/-- With pull strength 1 (one meeting of the two displacements) a wave moves exactly one cell per tick: any shape
    f moving right plus any shape g moving left solves the tick exactly (the magic step). -/
theorem magic_step (f g : Int → Int) (i t : Int) :
    let x := fun (j s : Int) => f (j - s) + g (j + s)
    2 * x i t - x i (t - 1) + ((x (i + 1) t - x i t) + (x (i - 1) t - x i t)) = x i (t + 1) := by
  simp only
  have a1 : i + 1 - t = i - (t - 1) := by constructive_linarith
  have a2 : i - 1 + t = i + (t - 1) := by constructive_linarith
  have a3 : i - 1 - t = i - (t + 1) := by constructive_linarith
  have a4 : i + 1 + t = i + (t + 1) := by constructive_linarith
  rw [a1, a2, a3, a4]
  constructive_linarith
/-! ## F. Round 3: can "a pull is a meeting" be derived? -/
/-- If a neighbour's zero could move alone and the cell's tick couldn't see it, the pull couldn't use the neighbour's
    place at all: it would be constant. So neighbours' zeros have to be synced (axiom 3) before a pull exists. -/
theorem lone_rezero_const (P : Int → Int) (h : ∀ c d, P (c + d) = P d) : ∀ d, P d = P 0 := by
  intro d
  have := h d 0
  rw [Int.add_zero] at this
  exact this

/-- A cubic pull toward both neighbours on a ring of three: keeps the frame's own zero ... -/
def cring3 (x y : Int × Int × Int) : Int × Int × Int :=
  (2 * x.1 - y.1 + ((x.2.1 - x.1) ^ 3 + (x.2.2 - x.1) ^ 3),
   2 * x.2.1 - y.2.1 + ((x.2.2 - x.2.1) ^ 3 + (x.1 - x.2.1) ^ 3),
   2 * x.2.2 - y.2.2 + ((x.1 - x.2.2) ^ 3 + (x.2.1 - x.2.2) ^ 3))
theorem cring3_zero (c : Int) (x y : Int × Int × Int) :
    cring3 (shift3 c x) (shift3 c y) = shift3 c (cring3 x y) := by
  simp only [cring3, shift3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> constructive_ring

/-- ... favours neither neighbour (mirror the ring and the tick mirrors) ... -/
def mirror3 (x : Int × Int × Int) : Int × Int × Int := (x.1, x.2.2, x.2.1)
theorem cring3_mirror (x y : Int × Int × Int) : cring3 (mirror3 x) (mirror3 y) = mirror3 (cring3 x y) := by
  simp only [cring3, mirror3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> constructive_ring

/-- ... and is undone by running it backwards (shown for the first cell; the others are the same), yet isn't a meeting
    (`cubic_not_built`). -/
theorem cring3_back (x y : Int × Int × Int) :
    2 * x.1 - (cring3 x y).1 + ((x.2.1 - x.1) ^ 3 + (x.2.2 - x.1) ^ 3) = y.1 := by
  simp only [cring3]; constructive_ring
/-! ## G. Round 4: rates or phases? -/
/-- A pull added to a phase difference must push the same for differences a whole turn n apart. A pull linear in the
    difference can't, unless it is zero: so a phase sync that adds to the phase is never linear. -/
theorem phase_pull_not_linear (n c : Int) (hn : n ≠ 0) (f : Int → Int) (hper : ∀ d, f (d + n) = f d)
    (hlin : ∀ d, f d = c * d) : c = 0 := by
  have h := hper 0
  rw [hlin, hlin, Int.zero_add, Int.mul_zero] at h
  rcases Int.mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd h hn

/-- On a clock of n grains, a meeting of phases is a whole number of turns of each difference, counted round the
    clock: it gives the same answer for differences a whole turn apart, so it is a pull on phases that is linear
    round the circle (a whole-number turn), not a sine. -/
theorem built_phase (n d1 d2 : Int) (t : Built) : (t.eval (d1 + n) d2) % n = (t.eval d1 d2) % n := by
  rw [built_linear, built_linear]
  have : t.count.1 * (d1 + n) + t.count.2 * d2 = (t.count.1 * d1 + t.count.2 * d2) + n * t.count.1 := by
    rw [Int.mul_add, Int.mul_comm t.count.1 n]; constructive_linarith
  rw [this, Int.add_mul_emod_self_left]
/-! ## H. Round 5: no signalling makes a pull linear (Dec 17, 2026)

Gisin's argument (1990), with whole-number weights. A far reading can leave a cell in either of two collections of
values with the same count and the same sum, the same mix (steering, Hughston–Jozsa–Wootters 1993, assumed here). If
one tick of the pull F told the two collections apart, the far reading would have sent a signal. So a pull that sends
no signal gives the same total over any two collections of the same size and sum (`NoSignal`), and that holds exactly
when F is a straight line (`noSignal_iff`). With no pull at rest it is linear (`noSignal_linear`). The cubic pull
signals (`cubic_pull_signals`), and every pull built by meetings sends none (`built_noSignal`). -/

/-- **A pull that sends no signal.** Plain words: any two collections of values with the same count and the same
sum, the same mix seen from afar, give the same total after one tick of the pull, so a far reading that picks one
collection or the other can't be told from here. Formally: for all lists l, l' of whole numbers with equal length and
equal sum, Σ F(l) = Σ F(l'). -/
def NoSignal (F : Int → Int) : Prop :=
  ∀ l l' : List Int, l.length = l'.length → l.sum = l'.sum → (l.map F).sum = (l'.map F).sum

theorem sum_map_line (a b : Int) (l : List Int) :
    (l.map (fun d => a + d * b)).sum = l.length * a + l.sum * b :=
  ((Moves.list_sum_eq_aggregate (fun l => (l.map fun d => a + d * b).sum) (fun d => a + d * b) rfl
    (fun _ _ => by rw [List.map_cons, List.sum_cons]) l).trans
    (Moves.list_sum_eq_aggregate (fun l : List Int => (l.length : Int) * a + l.sum * b) (fun d => a + d * b) (by simp)
      (fun d l => by simp only [List.sum_cons, List.length_cons]; push_cast; constructive_ring) l).symm)

/-- A straight-line pull sends no signal: its total over a collection depends only on the count and the sum. -/
theorem line_noSignal (a b : Int) : NoSignal (fun d => a + d * b) := by
  intro l l' hl hs
  rw [sum_map_line, sum_map_line, hl, hs]

/-- **A constant second difference makes a parabola, on the whole numbers ahead.** -/
theorem secondDiff_nat (F : Int → Int) (w : Int) (h : ∀ c, F (c + 1) + F (c - 1) = F c + F c + 2 * w) :
    ∀ n : Nat, F n = F 0 + n * (F 1 - F 0) + n * (n - 1) * w ∧
      F ((n : Int) + 1) = F 0 + ((n : Int) + 1) * (F 1 - F 0) + ((n : Int) + 1) * ((n : Int) + 1 - 1) * w := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · show F 0 = F 0 + 0 * (F 1 - F 0) + 0 * (0 - 1) * w
      constructive_ring
    · show F (0 + 1) = F 0 + (0 + 1) * (F 1 - F 0) + (0 + 1) * (0 + 1 - 1) * w
      have e : (0 : Int) + 1 = 1 := rfl
      rw [e]
      constructive_ring
  | succ m ih =>
    obtain ⟨a, b⟩ := ih
    have hm := h ((m : Int) + 1)
    rw [Int.add_sub_cancel] at hm
    have cast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := rfl
    rw [cast]
    refine ⟨b, ?_⟩
    have hx : F ((m : Int) + 1 + 1) = (F ((m : Int) + 1) + F ((m : Int) + 1) + 2 * w) - F (m : Int) :=
      by constructive_linarith
    rw [hx, a, b]
    constructive_ring

/-- **A constant second difference makes a parabola.** Plain words: if every step's change grows by the same amount
2w, the values lie on one parabola through the first two. Formally: F(c + 1) + F(c − 1) = 2F(c) + 2w for all c gives
F(d) = F(0) + d·(F(1) − F(0)) + d·(d − 1)·w, for every whole number d at once. -/
theorem secondDiff_quadratic (F : Int → Int) (w : Int)
    (h : ∀ c, F (c + 1) + F (c - 1) = F c + F c + 2 * w) (d : Int) :
    F d = F 0 + d * (F 1 - F 0) + d * (d - 1) * w := by
  cases d with
  | ofNat n => exact (secondDiff_nat F w h n).1
  | negSucc n =>
    -- read the line backwards: G(x) = F(−x) has the same second difference
    have hG : ∀ c, F (-(c + 1)) + F (-(c - 1)) = F (-c) + F (-c) + 2 * w := by
      intro c
      have hc := h (-(c + 1))
      have e1 : -(c + 1) + 1 = -c := by constructive_ring
      have e2 : -(c + 1) - 1 = -(c + 1 + 1) := by constructive_ring
      have e3 : -(c - 1) = -(c + 1) + 1 + 1 := by constructive_ring
      have e4 : -c = -(c + 1) + 1 := by constructive_ring
      have hc1 := h (-(c + 1) + 1)
      rw [e3]
      rw [e4]
      have e5 : -(c + 1) + 1 - 1 = -(c + 1) := by constructive_ring
      rw [e5] at hc1
      constructive_linarith
    have r := (secondDiff_nat (fun x => F (-x)) w hG (n + 1)).1
    have h0 := h 0
    have z1 : (0 : Int) + 1 = 1 := rfl
    have z2 : (0 : Int) - 1 = -1 := rfl
    rw [z1, z2] at h0
    have neg0 : -(0 : Int) = 0 := rfl
    have neg1 : -(1 : Int) = -1 := rfl
    simp only [neg0] at r
    have cast : (Int.negSucc n) = -(((n + 1 : Nat) : Int)) := rfl
    rw [cast, r]
    have cast2 : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := rfl
    rw [cast2]
    have hF1 : F (-1) = F 0 + F 0 - F 1 + 2 * w := by constructive_linarith
    rw [hF1]
    constructive_ring

/-- A pull whose second difference vanishes everywhere is a straight line (the zero-growth case of
`secondDiff_quadratic`). -/
theorem secondDiff_line (F : Int → Int) (h : ∀ c, F (c + 1) + F (c - 1) = F c + F c) (d : Int) :
    F d = F 0 + d * (F 1 - F 0) := by
  have h' : ∀ c, F (c + 1) + F (c - 1) = F c + F c + 2 * 0 := by
    intro c; rw [h c]; constructive_ring
  rw [secondDiff_quadratic F 0 h' d]
  constructive_ring

/-- **No signal, exactly when the pull is a straight line.** One comparison, {c + 1, c − 1} beside {c, c}, at every
c makes the second difference vanish, and that makes F a straight line (`secondDiff_line`). -/
theorem noSignal_iff (F : Int → Int) : NoSignal F ↔ ∀ d, F d = F 0 + d * (F 1 - F 0) := by
  constructor
  · intro h
    apply secondDiff_line
    intro c
    have p := h [c + 1, c - 1] [c, c] rfl (by simp only [List.sum_cons, List.sum_nil]; constructive_ring)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at p
    constructive_linarith
  · intro hF
    have : F = fun d => F 0 + d * (F 1 - F 0) := funext hF
    rw [this]; exact line_noSignal _ _

/-- **With no pull at rest, linear.** A pull that sends no signal and is zero at zero displacement is F(d) = d·F(1). -/
theorem noSignal_linear (F : Int → Int) (h : NoSignal F) (h0 : F 0 = 0) (d : Int) : F d = d * F 1 := by
  rw [(noSignal_iff F).mp h d, h0]; constructive_ring

/-- **The cubic pull signals.** The collections {2, 0} and {1, 1} have the same mix, but one tick of w·d³ gives 8w
against 2w: a far reading could choose which, and be seen. -/
theorem cubic_pull_signals (w : Int) (hw : w ≠ 0) : ¬ NoSignal (fun d => w * d ^ 3) := by
  intro h
  have p := h [2, 0] [1, 1] (by simp) (by simp)
  simp at p
  constructive_linarith_cases

/-- **A pull built by meetings sends no signal**, in each displacement (`built_linear` makes it a straight line). -/
theorem built_noSignal (t : Built) (d2 : Int) : NoSignal (fun d1 => t.eval d1 d2) := by
  have : (fun d1 => t.eval d1 d2) = fun d => t.count.2 * d2 + d * t.count.1 := by
    funext d; rw [built_linear]; constructive_ring
  rw [this]; exact line_noSignal _ _

/-! ## I. Round 6: steering built on two cells (Dec 17, 2026)

Round 5 assumed steering. Here it is built on the joint record of two cells (the product, C120), with whole-number
amplitudes. A joint record Φ holds an entry for each pair (near value, far value). Reading the far cell along a far
vector u leaves the near cell holding Φ u. Whatever far frame is read, the near cell's mix is the same, c·ΦΦᵀ
(`far_reading_keeps_mix`): nothing here changes, the linear theory's own no-signalling. On the plain shared record
Φ = [[1, 0], [0, 1]], the flat far frame leaves the near cell in {(1, 0), (0, 1)} and the turned frame leaves it in
{(1, 1), (1, −1)}, the same mix (`steer_two_frames`). Read the near cell's displacement as the expected value of
D = c·I + σₓ: the flat collection reads {c, c} and the turned one {c + 1, c − 1} (`readings_flat`,
`readings_turned`). So a pull that can't be used to signal through this one record gives
F(c + 1) + F(c − 1) = F(c) + F(c) at every c, and that is already the whole of round 5's assumption
(`steeredNoSignal_iff_noSignal`): the pull is a straight line. At c = 1 the two collections are {2, 0} and {1, 1}.
Miss kept: a tally, a record whose vectors have one nonzero entry, always reads c (`tally_reads_flat`), so a plain
tally can't be steered; it takes the superposed vector (1, 1). -/

/-- **A two-cell joint record.** Plain words: the shared record of a near cell and a far cell, with a whole-number
entry for each pair (near value, far value), the product of two two-entry records. Formally: a 2×2 integer matrix
Φ = [[e00, e01], [e10, e11]], rows near, columns far. -/
structure JointRecord2 where
  e00 : Int
  e01 : Int
  e10 : Int
  e11 : Int

/-- **Steer: read the far cell along u.** Plain words: reading the far cell along the far vector u leaves the near
cell holding the column mix Φ u. Formally: Φ u = (e00·u₁ + e01·u₂, e10·u₁ + e11·u₂), the partial contraction. -/
def JointRecord2.steer (Φ : JointRecord2) (u : Int × Int) : Int × Int :=
  (Φ.e00 * u.1 + Φ.e01 * u.2, Φ.e10 * u.1 + Φ.e11 * u.2)

/-- **A collection's mix.** Plain words: what every local reading of the near cell can see of a collection of
two-entry records. Formally: Σ v vᵀ, given by its entries (1,1), (1,2), (2,2) (the unnormalised density matrix). -/
def nearMix (l : List (Int × Int)) : Int × Int × Int :=
  ((l.map fun v => v.1 * v.1).sum, (l.map fun v => v.1 * v.2).sum, (l.map fun v => v.2 * v.2).sum)

/-- **A far reading keeps the near mix.** For any joint record and any far frame u, u' (orthogonal, each entry
squared summing to c), the near cell's mix is c·ΦΦᵀ, whatever the frame: the linear theory sends no signal. -/
theorem far_reading_keeps_mix (Φ : JointRecord2) (u u' : Int × Int) (c : Int)
    (h1 : u.1 * u.1 + u'.1 * u'.1 = c) (h2 : u.2 * u.2 + u'.2 * u'.2 = c) (h3 : u.1 * u.2 + u'.1 * u'.2 = 0) :
    nearMix [Φ.steer u, Φ.steer u'] =
      (c * (Φ.e00 * Φ.e00 + Φ.e01 * Φ.e01), c * (Φ.e00 * Φ.e10 + Φ.e01 * Φ.e11),
       c * (Φ.e10 * Φ.e10 + Φ.e11 * Φ.e11)) := by
  obtain ⟨a, b, p, q⟩ := Φ
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := u'
  simp only [nearMix, JointRecord2.steer, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2 h3 ⊢
  subst h1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> constructive_arith

/-- The plain shared record [[1, 0], [0, 1]]. -/
def sharedRecord : JointRecord2 := ⟨1, 0, 0, 1⟩
/-- The flat far frame {(1, 0), (0, 1)} and the turned far frame {(1, 1), (1, −1)}. -/
def frameFlat : List (Int × Int) := [(1, 0), (0, 1)]
def frameTurned : List (Int × Int) := [(1, 1), (1, -1)]

/-- **Two far readings, one mix here.** The flat frame leaves the near cell in {(1, 0), (0, 1)}, the turned frame in
{(1, 1), (1, −1)}; per unit of the frame's length (1 and 2) both mixes are the identity. -/
theorem steer_two_frames :
    frameFlat.map sharedRecord.steer = [(1, 0), (0, 1)] ∧ frameTurned.map sharedRecord.steer = [(1, 1), (1, -1)] ∧
    nearMix (frameFlat.map sharedRecord.steer) = (1, 0, 1) ∧
    nearMix (frameTurned.map sharedRecord.steer) = (2 * 1, 2 * 0, 2 * 1) := by decide

/-- **The displacement reading.** Plain words: the near cell's displacement, read as the expected value of
D = c·I + σₓ (c at rest, one step either way along the superposed axis). Formally:
(c·|v|² + 2·v₁·v₂) / |v|². -/
def dispReading (c : Int) (v : Int × Int) : Int :=
  (c * (v.1 * v.1 + v.2 * v.2) + 2 * v.1 * v.2) / (v.1 * v.1 + v.2 * v.2)

theorem readings_flat (c : Int) : (frameFlat.map sharedRecord.steer).map (dispReading c) = [c, c] := by
  simp [frameFlat, sharedRecord, JointRecord2.steer, dispReading]

theorem readings_turned (c : Int) :
    (frameTurned.map sharedRecord.steer).map (dispReading c) = [c + 1, c - 1] := by
  simp [frameTurned, sharedRecord, JointRecord2.steer, dispReading]
  have e1 : c * 2 + 2 = (c + 1) * 2 := by constructive_ring
  have e2 : c * 2 + -2 = (c - 1) * 2 := by constructive_ring
  rw [e1, e2, Int.mul_ediv_cancel _ (by decide), Int.mul_ediv_cancel _ (by decide)]
  exact ⟨rfl, rfl⟩

/-- **A tally can't be steered.** A record with one nonzero entry always reads its rest value c, so a far reading
over tallies leaves only {c, c, …}: steering needs a superposed vector such as (1, 1). -/
theorem tally_reads_flat (c : Int) (v : Int × Int) (h : v.1 * v.2 = 0) (hn : v.1 * v.1 + v.2 * v.2 ≠ 0) :
    dispReading c v = c := by
  have z : 2 * v.1 * v.2 = 0 := by rw [Int.mul_assoc, h, Int.mul_zero]
  simp only [dispReading]
  rw [z, Int.add_zero, Int.mul_ediv_cancel _ hn]

/-- **No signal through the shared record.** Plain words: whichever far frame is read, one tick of the pull F gives
the same total here. Formally: for every rest value c, Σ F over the flat readings equals Σ F over the turned ones. -/
def SteeredNoSignal (F : Int → Int) : Prop :=
  ∀ c : Int, (((frameFlat.map sharedRecord.steer).map (dispReading c)).map F).sum =
    (((frameTurned.map sharedRecord.steer).map (dispReading c)).map F).sum

/-- **Steering does round 5's whole job.** No signal through this one shared record is exactly no signal for every
pair of collections with the same mix: both say the pull is a straight line. -/
theorem steeredNoSignal_iff_noSignal (F : Int → Int) : SteeredNoSignal F ↔ NoSignal F := by
  constructor
  · intro h
    apply (noSignal_iff F).2
    apply secondDiff_line
    intro c
    have p := h c
    rw [readings_flat, readings_turned] at p
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at p
    constructive_linarith
  · intro h c
    rw [readings_flat, readings_turned]
    have l := (noSignal_iff F).1 h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    rw [l c, l (c + 1), l (c - 1)]
    constructive_ring

/-- **The cubic pull signals through the shared record**: at rest value 1 the two far frames leave {1, 1} and
{2, 0} here, and one tick of w·d³ tells them apart (2w against 8w). -/
theorem cubic_steered_signals (w : Int) (hw : w ≠ 0) : ¬ SteeredNoSignal (fun d => w * d ^ 3) :=
  fun h => cubic_pull_signals w hw ((steeredNoSignal_iff_noSignal _).1 h)
/-! ## J. Round 7: the three reading rules, from side picks and no signalling -/

/-! ### Rule 3: a collection is pulled member by member (axiom 1b) -/

/-- **Sum of a reading over a collection.** -/
def sumOver (f : Int × Int → Int) : List (Int × Int) → Int
  | [] => 0
  | v :: l => f v + sumOver f l

/-- `sumOver` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem sumOver_eq_aggregate (f : Int × Int → Int) (l : List (Int × Int)) : sumOver f l = (CircleOp.chain 0 (l.map f)).aggregate :=
  Moves.list_sum_eq_aggregate (sumOver f) _ rfl (fun _ _ => rfl) l

/-- **Adds over side picks.** Plain words: reading two collections put together (axiom 1b's side picks) gives the two
readings added. Formally: T (l ++ l') = T l + T l'. -/
def AddsOverSidePicks (T : List (Int × Int) → Int) : Prop :=
  ∀ l l', T (l ++ l') = T l + T l'

/-- **Each member is read by itself.** Plain words: a reading that adds over side picks is the sum of what it gives
each member alone, so a collection is pulled member by member. Formally: T l = Σ_{v ∈ l} T [v]. -/
theorem sidePicks_member_by_member (T : List (Int × Int) → Int) (h : AddsOverSidePicks T) :
    ∀ l, T l = sumOver (fun v => T [v]) l := by
  have h0 : T [] = 0 := by
    have e := h [] []
    have n : ([] : List (Int × Int)) ++ [] = [] := rfl
    rw [n] at e
    constructive_linarith
  exact fun l => (Moves.list_sum_eq_aggregate T (fun v => T [v]) h0 (fun v l => h [v] l) l).trans (sumOver_eq_aggregate _ l).symm

/-! ### Rule 1: the update after a far reading is the contraction (axiom 1b and locality, axiom 3a) -/

/-- Records of two cells add entry by entry (side picks of records). -/
def JointRecord2.add (Φ Ψ : JointRecord2) : JointRecord2 :=
  ⟨Φ.e00 + Ψ.e00, Φ.e01 + Ψ.e01, Φ.e10 + Ψ.e10, Φ.e11 + Ψ.e11⟩

/-- **The record of two unlinked cells**, near value a and far value b: the product a ⊗ b (C120). -/
def JointRecord2.unlinked (a b : Int × Int) : JointRecord2 :=
  ⟨a.1 * b.1, a.1 * b.2, a.2 * b.1, a.2 * b.2⟩

/-- **The update after a far reading is forced.** Plain words: suppose a far reading (1) adds over records put
together, and (2) on two unlinked cells leaves the near value as it was, weighted only by what the far cell held.
Then it is reading the record along one far vector w: the near cell is left holding Φ w. Formally: if
R (Φ + Ψ) = R Φ + R Ψ and R (a ⊗ b) = λ(b)·a, then R Φ = Φ w with w = (λ(1, 0), λ(0, 1)). -/
theorem far_update_is_contraction (R : JointRecord2 → Int × Int) (wt : Int × Int → Int)
    (hadd : ∀ Φ Ψ, R (Φ.add Ψ) = ((R Φ).1 + (R Ψ).1, (R Φ).2 + (R Ψ).2))
    (hloc : ∀ a b, R (JointRecord2.unlinked a b) = (wt b * a.1, wt b * a.2)) (Φ : JointRecord2) :
    R Φ = Φ.steer (wt (1, 0), wt (0, 1)) := by
  obtain ⟨p, r, q, s⟩ := Φ
  have split : (⟨p, r, q, s⟩ : JointRecord2) =
      (JointRecord2.unlinked (p, q) (1, 0)).add (JointRecord2.unlinked (r, s) (0, 1)) := by
    simp only [JointRecord2.add, JointRecord2.unlinked]
    congr 1 <;> constructive_ring
  conv => lhs; rw [split]
  rw [hadd, hloc, hloc]
  simp only [JointRecord2.steer]
  congr 1 <;> constructive_ring

/-- **Which far readings are complete is forced too.** Plain words: if a pair of far outcomes leaves every near mix as
it was (scaled by c), it is a frame: two orthogonal far vectors of the same length. Formally: if nearMix [Φ u, Φ u'] =
c·ΦΦᵀ for every Φ, then u₁² + u'₁² = c, u₂² + u'₂² = c and u₁u₂ + u'₁u'₂ = 0 (the converse is
`far_reading_keeps_mix`). -/
theorem keeps_mix_forces_frame (u u' : Int × Int) (c : Int)
    (h : ∀ Φ : JointRecord2, nearMix [Φ.steer u, Φ.steer u'] =
      (c * (Φ.e00 * Φ.e00 + Φ.e01 * Φ.e01), c * (Φ.e00 * Φ.e10 + Φ.e01 * Φ.e11),
       c * (Φ.e10 * Φ.e10 + Φ.e11 * Φ.e11))) :
    u.1 * u.1 + u'.1 * u'.1 = c ∧ u.2 * u.2 + u'.2 * u'.2 = c ∧ u.1 * u.2 + u'.1 * u'.2 = 0 := by
  have e := h sharedRecord
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := u'
  simp only [nearMix, sharedRecord, JointRecord2.steer, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun t => t.2.1) e
  have e3 := congrArg (fun t => t.2.2) e
  simp only at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · have l : (1 * x + 0 * y) * (1 * x + 0 * y) + ((1 * x' + 0 * y') * (1 * x' + 0 * y') + 0) = x * x + x' * x' := by
      constructive_ring
    have rr : c * (1 * 1 + 0 * 0) = c := by constructive_ring
    rw [← l, e1, rr]
  · have l : (0 * x + 1 * y) * (0 * x + 1 * y) + ((0 * x' + 1 * y') * (0 * x' + 1 * y') + 0) = y * y + y' * y' := by
      constructive_ring
    have rr : c * (0 * 0 + 1 * 1) = c := by constructive_ring
    rw [← l, e3, rr]
  · have l : (1 * x + 0 * y) * (0 * x + 1 * y) + ((1 * x' + 0 * y') * (0 * x' + 1 * y') + 0) = x * y + x' * y' := by
      constructive_ring
    have rr : c * (1 * 0 + 0 * 1) = 0 := by constructive_ring
    rw [← l, e2, rr]

/-! ### Rule 2: a reading that can't signal is an expected value -/

/-- **A weighted reading that sends no signal.** Plain words: G gives each two-entry record a weighted reading (its
reading times its weight); two collections this cell can't tell apart (the same mix) must read the same total.
Formally: nearMix l = nearMix l' → Σ_l G = Σ_l' G. -/
def ReadingNoSignal (G : Int × Int → Int) : Prop :=
  ∀ l l' : List (Int × Int), nearMix l = nearMix l' → sumOver G l = sumOver G l'

/-- **An expected value.** Plain words: the weighted reading of a record v under the matrix [[a, b], [b, d]].
Formally: vᵀ M v = a·v₁² + 2b·v₁v₂ + d·v₂². -/
def expectedValue (a b d : Int) (v : Int × Int) : Int :=
  a * (v.1 * v.1) + 2 * b * (v.1 * v.2) + d * (v.2 * v.2)

theorem sumOver_expectedValue (a b d : Int) (l : List (Int × Int)) :
    sumOver (expectedValue a b d) l = a * (nearMix l).1 + 2 * b * (nearMix l).2.1 + d * (nearMix l).2.2 :=
  (sumOver_eq_aggregate _ l).trans (Moves.list_sum_eq_aggregate
    (fun l => a * (nearMix l).1 + 2 * b * (nearMix l).2.1 + d * (nearMix l).2.2) _ (by simp only [nearMix, List.map_nil, List.sum_nil]; constructive_ring)
    (fun v l => by simp only [nearMix, List.map_cons, List.sum_cons, expectedValue]; constructive_ring) l).symm

/-- **Every expected value reads without signalling** (the linear theory's own rule). -/
theorem expectedValue_noSignal (a b d : Int) : ReadingNoSignal (expectedValue a b d) := by
  intro l l' h
  rw [sumOver_expectedValue, sumOver_expectedValue, h]

theorem reading_zero (G : Int × Int → Int) (h : ReadingNoSignal G) : G (0, 0) = 0 := by
  have e := h [(0, 0)] [] (by simp only [nearMix, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rfl)
  simp only [sumOver] at e
  constructive_linarith

/-- **A reading that keeps the parallelogram rule.** Plain words: the reading of u + v and u − v together is the
reading of u twice and v twice. Formally: G(u + v) + G(u − v) = 2G(u) + 2G(v) for all u, v. -/
def ParallelogramReading (G : Int × Int → Int) : Prop :=
  ∀ u v : Int × Int, G (u.1 + v.1, u.2 + v.2) + G (u.1 - v.1, u.2 - v.2) = G u + G u + 2 * G v

/-- **The parallelogram rule.** Plain words: the pair {u + v, u − v} and the doubled pair {u, u, v, v} hold the same
mix, so a reading that can't signal reads them alike. Formally: G(u + v) + G(u − v) = 2G(u) + 2G(v). -/
theorem reading_parallelogram (G : Int × Int → Int) (h : ReadingNoSignal G) : ParallelogramReading G := by
  intro u v
  have mix : nearMix [(u.1 + v.1, u.2 + v.2), (u.1 - v.1, u.2 - v.2)] = nearMix [u, u, v, v] := by
    simp only [nearMix, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    congr 1
    · constructive_ring
    · congr 1 <;> constructive_ring
  have e := h _ _ mix
  simp only [sumOver] at e
  constructive_linarith

/-- The point u + c·v on the line through u along v. -/
def linePoint (u v : Int × Int) (c : Int) : Int × Int := (u.1 + c * v.1, u.2 + c * v.2)

theorem reading_on_line (G : Int × Int → Int) (h : ParallelogramReading G) (u v : Int × Int) (d : Int) :
    G (linePoint u v d) = G u + d * (G (u.1 + v.1, u.2 + v.2) - G u) + d * (d - 1) * G v := by
  have step : ∀ c, G (linePoint u v (c + 1)) + G (linePoint u v (c - 1)) =
      G (linePoint u v c) + G (linePoint u v c) + 2 * G v := by
    intro c
    have p := h (linePoint u v c) v
    have e1 : linePoint u v (c + 1) = ((linePoint u v c).1 + v.1, (linePoint u v c).2 + v.2) := by
      simp only [linePoint]; congr 1 <;> constructive_ring
    have e2 : linePoint u v (c - 1) = ((linePoint u v c).1 - v.1, (linePoint u v c).2 - v.2) := by
      simp only [linePoint]; congr 1 <;> constructive_ring
    rw [e1, e2]
    exact p
  have q := secondDiff_quadratic (fun c => G (linePoint u v c)) (G v) step d
  have z0 : linePoint u v 0 = u := by
    simp only [linePoint]; congr 1 <;> constructive_ring
  have z1 : linePoint u v 1 = (u.1 + v.1, u.2 + v.2) := by
    simp only [linePoint]; congr 1 <;> constructive_ring
  simp only [z0, z1] at q
  exact q

/-- **Rule 2: a reading that can't signal is an expected value.** Plain words: if no far reading may change the total
this cell reads, then its weighted reading is a quadratic form in the record's two entries, the expected value of
one matrix, fixed by three readings: (1, 0), (0, 1) and (1, 1). Formally: G(x, y) = x²·G(1, 0) +
x·y·(G(1, 1) − G(1, 0) − G(0, 1)) + y²·G(0, 1). Known as the solution of the quadratic functional equation (Jordan and
von Neumann 1935); here on whole numbers, from mixes. -/
theorem reading_is_quadratic (G : Int × Int → Int) (g0 : G (0, 0) = 0) (h : ParallelogramReading G)
    (x y : Int) :
    G (x, y) = x * x * G (1, 0) + x * y * (G (1, 1) - G (1, 0) - G (0, 1)) + y * y * G (0, 1) := by
  -- along the y-direction from (x, 0)
  have a := reading_on_line G h (x, 0) (0, 1) y
  have ea : linePoint (x, 0) (0, 1) y = (x, y) := by
    simp only [linePoint]; congr 1 <;> constructive_ring
  rw [ea] at a
  -- G(x, 0) along the x-direction from 0
  have b := reading_on_line G h (0, 0) (1, 0) x
  have eb : linePoint (0, 0) (1, 0) x = (x, 0) := by
    simp only [linePoint]; congr 1 <;> constructive_ring
  have eb1 : ((0 : Int) + 1, (0 : Int) + 0) = (1, 0) := rfl
  rw [eb, eb1, g0] at b
  -- G(x, 1) along the x-direction from (0, 1)
  have c := reading_on_line G h (0, 1) (1, 0) x
  have ec : linePoint (0, 1) (1, 0) x = (x, 1) := by
    simp only [linePoint]; congr 1 <;> constructive_ring
  have ec1 : ((0 : Int) + 1, (1 : Int) + 0) = (1, 1) := rfl
  rw [ec, ec1] at c
  have ea1 : (x + 0, (0 : Int) + 1) = (x, 1) := by congr 1 <;> constructive_ring
  simp only at a
  rw [ea1, c, b] at a
  rw [a]
  constructive_ring

/-- **No signal and expected value are the same rule.** -/
theorem readingNoSignal_iff_expectedValue (G : Int × Int → Int) :
    ReadingNoSignal G ↔ ∀ v : Int × Int, 2 * G v = expectedValue (2 * G (1, 0))
      (G (1, 1) - G (1, 0) - G (0, 1)) (2 * G (0, 1)) v := by
  constructor
  · intro h v
    obtain ⟨x, y⟩ := v
    rw [reading_is_quadratic G (reading_zero G h) (reading_parallelogram G h) x y]
    simp only [expectedValue]
    constructive_ring
  · intro hv l l' hm
    have two : ∀ m : List (Int × Int), 2 * sumOver G m = sumOver (expectedValue (2 * G (1, 0))
        (G (1, 1) - G (1, 0) - G (0, 1)) (2 * G (0, 1))) m := by
      intro m
      induction m with
      | nil => simp only [sumOver]; constructive_ring
      | cons v m ih =>
        simp only [sumOver]
        rw [← ih, ← hv v]
        constructive_ring
    have e : 2 * sumOver G l = 2 * sumOver G l' := by
      rw [two, two, expectedValue_noSignal _ _ _ l l' hm]
    constructive_linarith

/-- **The displacement reading is one.** The round-6 displacement, weighted by |v|², is the expected value of
D = c·I + σₓ, so it reads without signalling. -/
theorem displacement_weighted_noSignal (c : Int) :
    ReadingNoSignal (fun v => c * (v.1 * v.1 + v.2 * v.2) + 2 * v.1 * v.2) := by
  intro l l' hm
  have e : ∀ m : List (Int × Int), sumOver (fun v => c * (v.1 * v.1 + v.2 * v.2) + 2 * v.1 * v.2) m =
      sumOver (expectedValue c 1 c) m := by
    intro m
    induction m with
    | nil => rfl
    | cons v m ih =>
      simp only [sumOver]
      rw [ih]
      simp only [expectedValue]
      congr 1
      constructive_ring
  rw [e, e, expectedValue_noSignal c 1 c l l' hm]

/-- **A miss kept: a quartic reading signals.** {(1, 1), (1, −1)} and {(1, 0), (1, 0), (0, 1), (0, 1)} hold the same
mix, yet v₁⁴ reads 2 against 2 and (v₁ + v₂)⁴ reads 16 against 4. -/
theorem quartic_reading_signals : ¬ ReadingNoSignal (fun v => (v.1 + v.2) * (v.1 + v.2) * ((v.1 + v.2) * (v.1 + v.2))) := by
  intro h
  have e := h [(1, 1), (1, -1)] [(1, 0), (1, 0), (0, 1), (0, 1)] (by decide)
  revert e
  decide


/-! ## K. Round 8: why a pull is built from meetings with the neighbours (Dec 18, 2026)

Three principles, each doing one job. Locality (axiom 3a: a cell reads only itself and its two neighbours) fixes what
the pull may read. Own zero (axiom 2: moving the frame's zero moves every place alike) makes it read only the two
differences, so an on-site spring is out (`onSite_spring_breaks_ownZero`). No signalling, now for the pair of
differences a cell reads, makes it a straight line in both at once (`pairNoSignal_affine`), which rules out the cross
term (l − x)(r − x): that keeps the own zero, favours neither neighbour and is a straight line in each difference on
its own, and still signals (`crossPull_signals`). A straight line with whole-number slopes is a meeting of the two
differences (`Built.mix_eval`), so the pull is the frame's rest plus a meeting (`pull_is_meeting`); favouring neither
neighbour makes it n times the sum (`mirror_equal_strength`). -/

/-- **A pull on a pair that sends no signal.** Plain words: two collections of neighbour-difference pairs with the
same count and the same sums, each coordinate apart, give the same total pull, so a far reading that picked one
collection or the other can't be seen here. Formally: equal length, equal Σ first, equal Σ second ⇒ equal Σ Q. -/
def PairNoSignal (Q : Int × Int → Int) : Prop :=
  ∀ l l' : List (Int × Int), l.length = l'.length → sumOver Prod.fst l = sumOver Prod.fst l' →
    sumOver Prod.snd l = sumOver Prod.snd l' → sumOver Q l = sumOver Q l'

/-- **A pull that keeps the frame's own zero.** Plain words: moving the frame's zero moves the cell and both neighbours
alike, and the pull doesn't change. Formally: P (c + x) (c + l) (c + r) = P x l r for every c. -/
def KeepsOwnZero (P : Int → Int → Int → Int) : Prop :=
  ∀ c x l r, P (c + x) (c + l) (c + r) = P x l r

/-- **Own zero makes a pull read differences.** A pull that keeps the frame's own zero is a function of l − x and
r − x alone (put c = −x). -/
theorem ownZero_reads_differences (P : Int → Int → Int → Int) (h : KeepsOwnZero P) (x l r : Int) :
    P x l r = P 0 (l - x) (r - x) := by
  have e := h (-x) x l r
  have a : -x + x = 0 := by constructive_ring
  have b : -x + l = l - x := by constructive_ring
  have c : -x + r = r - x := by constructive_ring
  rw [a, b, c] at e
  exact e.symm

/-- **Midpoints one step away make a straight line in both differences.** Plain words: about every point, one step to either side in the first difference adds
to twice the middle, and so does one step in the second. Then every row and every column is evenly spaced, and one diagonal midpoint, at the origin, rules out a
twist. Shape: a sheet ruled both ways and level on one diagonal is flat. Formally: Q(c₁ + 1, c₂) + Q(c₁ − 1, c₂) = 2Q(c₁, c₂), the same in c₂, and
Q(1, 1) + Q(−1, −1) = 2Q(0, 0) give Q affine. Rows and columns are lines (`secondDiff_line`), and the diagonal kills the cross term. -/
theorem one_step_midpoints_affine (Q : Int × Int → Int) (across : ∀ c1 c2, Q (c1 + 1, c2) + Q (c1 - 1, c2) = Q (c1, c2) + Q (c1, c2))
    (along : ∀ c1 c2, Q (c1, c2 + 1) + Q (c1, c2 - 1) = Q (c1, c2) + Q (c1, c2)) (diagonal : Q (1, 1) + Q (-1, -1) = Q (0, 0) + Q (0, 0)) (d1 d2 : Int) :
    Q (d1, d2) = Q (0, 0) + d1 * (Q (1, 0) - Q (0, 0)) + d2 * (Q (0, 1) - Q (0, 0)) := by
  have row : ∀ y d, Q (d, y) = Q (0, y) + d * (Q (1, y) - Q (0, y)) := fun y => secondDiff_line (fun d => Q (d, y)) fun c => across c y
  have col : ∀ x d, Q (x, d) = Q (x, 0) + d * (Q (x, 1) - Q (x, 0)) := fun x => secondDiff_line (fun d => Q (x, d)) fun c => along x c
  rw [row (-1) (-1), col 0 (-1), col 1 (-1)] at diagonal
  have cross : Q (1, 1) = Q (1, 0) + Q (0, 1) - Q (0, 0) := by constructive_linarith
  rw [row d2 d1, col 0 d2, col 1 d2, cross]
  constructive_ring

/-- **Midpoints make a straight line in both differences.** Plain words: if, about every point and in every
whole-number direction, the pull's two ends add to twice its middle, the pull is a straight line in both differences
at once. Formally: Q(c + v) + Q(c − v) = 2Q(c) for all c, v ∈ ℤ² gives Q affine. Midpoints one step away are enough
(`one_step_midpoints_affine`). Shared by the plain and the steered routes (`pairNoSignal_affine`, `steeredPair_affine`). -/
theorem midpoint_affine (Q : Int × Int → Int)
    (hm : ∀ c1 c2 a b : Int, Q (c1 + a, c2 + b) + Q (c1 - a, c2 - b) = Q (c1, c2) + Q (c1, c2)) (d1 d2 : Int) :
    Q (d1, d2) = Q (0, 0) + d1 * (Q (1, 0) - Q (0, 0)) + d2 * (Q (0, 1) - Q (0, 0)) :=
  one_step_midpoints_affine Q (fun c1 c2 => by have m := hm c1 c2 1 0; rwa [Int.add_zero, Int.sub_zero] at m)
    (fun c1 c2 => by have m := hm c1 c2 0 1; rwa [Int.add_zero, Int.sub_zero] at m) (hm 0 0 1 1) d1 d2

/-- **No signal on a pair makes the pull a straight line in both differences at once.** The collections
{c + v, c − v} and {c, c} share a count and both sums, so every midpoint holds (`midpoint_affine`). -/
theorem pairNoSignal_affine (Q : Int × Int → Int) (h : PairNoSignal Q) (d1 d2 : Int) :
    Q (d1, d2) = Q (0, 0) + d1 * (Q (1, 0) - Q (0, 0)) + d2 * (Q (0, 1) - Q (0, 0)) :=
  midpoint_affine Q (fun c1 c2 a b => by
    have p := h [(c1 + a, c2 + b), (c1 - a, c2 - b)] [(c1, c2), (c1, c2)] rfl
      (by simp only [sumOver] <;> constructive_ring) (by simp only [sumOver] <;> constructive_ring)
    simp only [sumOver] at p
    constructive_linarith) d1 d2

/-- n meetings of a built value with itself (zero for n = 0). -/
def Built.times : Nat → Built → Built
  | 0, _ => .zero
  | n + 1, t => .meet t (Built.times n t)

/-- n meetings of a value read as n times the value. -/
theorem Built.times_eval (d1 d2 : Int) (t : Built) : ∀ n : Nat, (Built.times n t).eval d1 d2 = n * t.eval d1 d2
  | 0 => by
    simp only [Built.times, Built.eval]
    have : ((0 : Nat) : Int) = 0 := rfl
    rw [this]; constructive_ring
  | n + 1 => by
    simp only [Built.times, Built.eval, Built.times_eval d1 d2 t n]
    have : ((n + 1 : Nat) : Int) = (n : Int) + 1 := rfl
    rw [this]; constructive_ring

/-- A whole number of meetings of a built value, undone for a negative count. -/
def Built.scale (a : Int) (t : Built) : Built :=
  match a with
  | .ofNat n => Built.times n t
  | .negSucc n => .undo (Built.times (n + 1) t)

/-- A whole number a of meetings reads as a times the value. -/
theorem Built.scale_eval (d1 d2 : Int) (a : Int) (t : Built) : (Built.scale a t).eval d1 d2 = a * t.eval d1 d2 := by
  cases a with
  | ofNat n => simp only [Built.scale, Built.times_eval]; rfl
  | negSucc n =>
    simp only [Built.scale, Built.eval, Built.times_eval]
    have : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    rw [this]; constructive_ring

/-- The meeting of a copies of the left difference with b copies of the right. -/
def Built.mix (a b : Int) : Built := .meet (Built.scale a .left) (Built.scale b .right)

/-- **Every whole-number mix is a meeting**, the converse of `built_linear`: a·d₁ + b·d₂ is built by the operation,
its undo and its zero. -/
theorem Built.mix_eval (a b d1 d2 : Int) : (Built.mix a b).eval d1 d2 = a * d1 + b * d2 := by
  simp only [Built.mix, Built.eval, Built.scale_eval]

/-- **A pull is a meeting with the neighbours.** A pull that keeps the frame's own zero and sends no signal on the
pair of differences is the frame's rest P 0 0 0 (round 1's w) plus a value built from l − x and r − x by meetings. -/
theorem pull_is_meeting (P : Int → Int → Int → Int) (hz : KeepsOwnZero P)
    (hn : PairNoSignal (fun v => P 0 v.1 v.2)) :
    ∃ t : Built, ∀ x l r, P x l r = P 0 0 0 + t.eval (l - x) (r - x) := by
  refine ⟨Built.mix (P 0 1 0 - P 0 0 0) (P 0 0 1 - P 0 0 0), fun x l r => ?_⟩
  rw [ownZero_reads_differences P hz x l r, Built.mix_eval]
  have := pairNoSignal_affine (fun v => P 0 v.1 v.2) hn (l - x) (r - x)
  simp only at this
  rw [this] <;> constructive_ring

/-- **Favouring neither neighbour: n times the sum.** With the mirror P x l r = P x r l as well, the pull is the
rest plus one whole-number strength times (l − x) + (r − x), round 2's built pull. -/
theorem mirror_equal_strength (P : Int → Int → Int → Int) (hz : KeepsOwnZero P)
    (hn : PairNoSignal (fun v => P 0 v.1 v.2)) (hm : ∀ x l r, P x l r = P x r l) (x l r : Int) :
    P x l r = P 0 0 0 + (P 0 1 0 - P 0 0 0) * ((l - x) + (r - x)) := by
  rw [ownZero_reads_differences P hz x l r]
  have := pairNoSignal_affine (fun v => P 0 v.1 v.2) hn (l - x) (r - x)
  simp only at this
  rw [this, hm 0 0 1]; constructive_ring

/-- The cross term (l − x)(r − x): the rival that only no signal on the pair rules out. -/
def crossPull (x l r : Int) : Int := (l - x) * (r - x)

/-- The cross term keeps the frame's own zero. -/
theorem crossPull_keepsOwnZero : KeepsOwnZero crossPull := by
  intro c x l r; simp only [crossPull]; constructive_ring

/-- The cross term favours neither neighbour. -/
theorem crossPull_mirror (x l r : Int) : crossPull x l r = crossPull x r l := by
  simp only [crossPull]; constructive_ring

/-- The cross term is a straight line in each difference on its own, so no signal one difference at a time passes it. -/
theorem crossPull_line_in_each (x r d : Int) : crossPull x d r = crossPull x 0 r + d * (crossPull x 1 r - crossPull x 0 r) := by
  simp only [crossPull]; constructive_ring

/-- **Miss kept: the cross term signals.** {(1, 1), (0, 0)} and {(1, 0), (0, 1)} share a mix; the cross term reads 1
against 0. -/
theorem crossPull_signals : ¬ PairNoSignal (fun v => crossPull 0 v.1 v.2) := by
  intro h
  have p := h [(1, 1), (0, 0)] [(1, 0), (0, 1)] rfl rfl rfl
  exact absurd p (by decide)

/-- **Miss kept: an on-site spring breaks the own zero**, though it sends no signal (`onSite_spring_noSignal`): own
zero, not no signal, is what makes the pull read its neighbours. -/
theorem onSite_spring_breaks_ownZero (w : Int) (hw : w ≠ 0) : ¬ KeepsOwnZero (fun x _ _ => -(w * x)) := by
  intro h
  have p := h 1 0 0 0
  have q : -(w * (1 + 0)) = -(w * 0) := p
  have : w = 0 := calc
    w = -(-(w * (1 + 0))) := by constructive_ring
    _ = -(-(w * 0)) := by rw [q]
    _ = 0 := by constructive_ring
  exact hw this

/-- The on-site spring −w·x is a straight line, so no signal can't rule it out. -/
theorem onSite_spring_noSignal (w : Int) : PairNoSignal (fun v => -(w * v.1)) := by
  intro l l' _ h1 _
  have g : ∀ m : List (Int × Int), sumOver (fun v => -(w * v.1)) m = -(w * sumOver Prod.fst m) := by
    intro m; induction m with
    | nil => simp only [sumOver]; constructive_ring
    | cons v t ih => simp only [sumOver, ih]; constructive_ring
  rw [g, g, h1]

/-! ## L. Round 9: no signal on the pair, built from one shared record (Dec 18, 2026)

Round 8 assumed no signal on the pair of differences a cell reads. Here it is built, as round 6 built it for one
displacement, on a shared record: the near pair (the two neighbours, each read one step up or down, four joint
values ++, +−, −+, −−) and a far cell with four values, on the plain shared record, so a far reading along u leaves
the near pair holding u. Each neighbour's displacement is read as an expected value: c₁ + a·(the left one's step) and
c₂ + b·(the right one's step), with whole-number c₁, c₂, a, b. The flat far frame leaves the four corners
{(c₁ ± a, c₂ ± b)}; a far frame that joins ++ with −− leaves {(c₁, c₂), (c₁, c₂), (c₁ + a, c₂ − b), (c₁ − a, c₂ + b)}
(`pairReadings_flat`, `pairReadings_joined`). Both frames are orthogonal (`pairFrames_orthogonal`), so the near mix
is the same and nothing here changes. A pull that can't signal through this record gives, after cancelling,
Q(c + v) + Q(c − v) = 2Q(c) in every whole-number direction v (`steeredPair_midpoint`), which is a straight line in
both differences (`midpoint_affine`): all of round 8's assumption (`steeredPairNoSignal_iff_pairNoSignal`).
Miss kept: far frames that steer one neighbour at a time (join ++ with +−, or ++ with −+) let the cross term
(l − x)(r − x) through (`crossPull_passes_separate_steering`); only the frame that ties the two neighbours together
catches it (`crossPull_steered_signals`). -/

/-- **A four-entry record of the near pair.** Plain words: one whole-number entry for each joint value of the two
neighbours, each one step up (p) or down (m). Formally: a vector in ℤ⁴ on the basis ++, +−, −+, −−. -/
structure PairRecord where
  pp : Int
  pm : Int
  mp : Int
  mm : Int
deriving DecidableEq

/-- **A diagonal reading of the near pair.** Plain words: the average of the weights w over the four joint values,
each counted by how much of the record sits there. Formally: the expected value of the diagonal observable w in the
state v, Σ wᵢ vᵢ² / Σ vᵢ². -/
def pairReading (w v : PairRecord) : Int :=
  (w.pp * (v.pp * v.pp) + w.pm * (v.pm * v.pm) + w.mp * (v.mp * v.mp) + w.mm * (v.mm * v.mm)) /
    (v.pp * v.pp + v.pm * v.pm + v.mp * v.mp + v.mm * v.mm)

/-- The left neighbour's displacement, c₁ at rest and a per step: c₁ + a on ++ and +−, c₁ − a on −+ and −−. -/
def leftDisp (c1 a : Int) : PairRecord := ⟨c1 + a, c1 + a, c1 - a, c1 - a⟩
/-- The right neighbour's displacement, c₂ at rest and b per step: c₂ + b on ++ and −+, c₂ − b on +− and −−. -/
def rightDisp (c2 b : Int) : PairRecord := ⟨c2 + b, c2 - b, c2 + b, c2 - b⟩

/-- The pair of displacements read in each state a far frame leaves here. -/
def pairReadings (c1 c2 a b : Int) (frame : List PairRecord) : List (Int × Int) :=
  frame.map fun v => (pairReading (leftDisp c1 a) v, pairReading (rightDisp c2 b) v)

/-- The flat far frame, one far value for each joint value here. -/
def pairFrameFlat : List PairRecord := [⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
/-- A far frame that ties the two neighbours together: ++ joined with −−, both ways. -/
def pairFrameJoined : List PairRecord := [⟨1, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩]
/-- A far frame that steers the right neighbour alone: ++ with +−, and −+ with −−. -/
def pairFrameSteerRight : List PairRecord := [⟨1, 1, 0, 0⟩, ⟨1, -1, 0, 0⟩, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, -1⟩]
/-- A far frame that steers the left neighbour alone: ++ with −+, and +− with −−. -/
def pairFrameSteerLeft : List PairRecord := [⟨1, 0, 1, 0⟩, ⟨1, 0, -1, 0⟩, ⟨0, 1, 0, 1⟩, ⟨0, 1, 0, -1⟩]

/-- The dot product of two four-entry records. -/
def pairDot (u v : PairRecord) : Int := u.pp * v.pp + u.pm * v.pm + u.mp * v.mp + u.mm * v.mm

/-- **All four far frames are frames**: distinct members are orthogonal, so each leaves the same near mix
(`far_reading_keeps_mix`, read on four values). -/
theorem pairFrames_orthogonal :
    ∀ F ∈ [pairFrameFlat, pairFrameJoined, pairFrameSteerRight, pairFrameSteerLeft],
      ∀ u ∈ F, ∀ v ∈ F, u ≠ v → pairDot u v = 0 := by decide

/-- Halving a doubled whole number. -/
theorem half_of (x m : Int) (h : x = m + m) : x / 2 = m := by
  have e : x = 2 * m := by rw [h]; constructive_ring
  rw [e]; exact Int.mul_ediv_cancel_left m (by decide)

/-- **The flat frame leaves the four corners** (c₁ ± a, c₂ ± b). -/
theorem pairReadings_flat (c1 c2 a b : Int) : pairReadings c1 c2 a b pairFrameFlat =
    [(c1 + a, c2 + b), (c1 + a, c2 - b), (c1 - a, c2 + b), (c1 - a, c2 - b)] := by
  simp [pairReadings, pairFrameFlat, pairReading, leftDisp, rightDisp]

/-- **The joined frame leaves the rest twice and the two cross corners.** -/
theorem pairReadings_joined (c1 c2 a b : Int) : pairReadings c1 c2 a b pairFrameJoined =
    [(c1, c2), (c1, c2), (c1 + a, c2 - b), (c1 - a, c2 + b)] := by
  simp [pairReadings, pairFrameJoined, pairReading, leftDisp, rightDisp]
  repeat' apply And.intro
  all_goals exact half_of _ _ (by constructive_ring)

/-- Steering the right neighbour alone: the right displacement reads its rest c₂ in every state. -/
theorem pairReadings_steerRight (c1 c2 a b : Int) : pairReadings c1 c2 a b pairFrameSteerRight =
    [(c1 + a, c2), (c1 + a, c2), (c1 - a, c2), (c1 - a, c2)] := by
  simp [pairReadings, pairFrameSteerRight, pairReading, leftDisp, rightDisp]
  repeat' apply And.intro
  all_goals exact half_of _ _ (by constructive_ring)

/-- Steering the left neighbour alone: the left displacement reads its rest c₁ in every state. -/
theorem pairReadings_steerLeft (c1 c2 a b : Int) : pairReadings c1 c2 a b pairFrameSteerLeft =
    [(c1, c2 + b), (c1, c2 + b), (c1, c2 - b), (c1, c2 - b)] := by
  simp [pairReadings, pairFrameSteerLeft, pairReading, leftDisp, rightDisp]
  repeat' apply And.intro
  all_goals exact half_of _ _ (by constructive_ring)

/-- **No signal on the pair through the shared record.** Plain words: whichever of the two far frames is read, one
tick of the pull Q gives the same total here. Formally: for every rest (c₁, c₂) and steps a, b, Σ Q over the flat
readings equals Σ Q over the joined ones. -/
def SteeredPairNoSignal (Q : Int × Int → Int) : Prop :=
  ∀ c1 c2 a b : Int,
    sumOver Q (pairReadings c1 c2 a b pairFrameFlat) = sumOver Q (pairReadings c1 c2 a b pairFrameJoined)

/-- **The comparison is a midpoint.** The two frames share the corners (c₁ + a, c₂ − b) and (c₁ − a, c₂ + b);
cancelling them leaves Q(c + v) + Q(c − v) = 2Q(c). -/
theorem steeredPair_midpoint (Q : Int × Int → Int) (h : SteeredPairNoSignal Q) (c1 c2 a b : Int) :
    Q (c1 + a, c2 + b) + Q (c1 - a, c2 - b) = Q (c1, c2) + Q (c1, c2) := by
  have p := h c1 c2 a b
  rw [pairReadings_flat, pairReadings_joined] at p
  simp only [sumOver] at p
  constructive_linarith

/-- **Steering makes the pull a straight line in both differences** (`midpoint_affine`). -/
theorem steeredPair_affine (Q : Int × Int → Int) (h : SteeredPairNoSignal Q) (d1 d2 : Int) :
    Q (d1, d2) = Q (0, 0) + d1 * (Q (1, 0) - Q (0, 0)) + d2 * (Q (0, 1) - Q (0, 0)) :=
  midpoint_affine Q (steeredPair_midpoint Q h) d1 d2

/-- **A straight line in both differences sends no signal on the pair**: its total over a collection is fixed by
the count and the two sums. -/
theorem affine_pairNoSignal (q0 q1 q2 : Int) : PairNoSignal (fun v => q0 + q1 * v.1 + q2 * v.2) := by
  have g : ∀ m : List (Int × Int), sumOver (fun v => q0 + q1 * v.1 + q2 * v.2) m =
      q0 * (m.length : Int) + q1 * sumOver Prod.fst m + q2 * sumOver Prod.snd m := by
    intro m; induction m with
    | nil => simp only [sumOver, List.length_nil]; have : ((0 : Nat) : Int) = 0 := rfl; rw [this]; constructive_ring
    | cons v t ih =>
      simp only [sumOver, ih, List.length_cons]
      have : ((t.length + 1 : Nat) : Int) = (t.length : Int) + 1 := rfl
      rw [this]; constructive_ring
  intro l l' hl h1 h2
  rw [g, g, hl, h1, h2]

/-- **Steering does round 8's whole job.** No signal on the pair through this one shared record is exactly no
signal for every pair of collections with the same count and sums. -/
theorem steeredPairNoSignal_iff_pairNoSignal (Q : Int × Int → Int) : SteeredPairNoSignal Q ↔ PairNoSignal Q := by
  constructor
  · intro h
    have e : Q = fun v => Q (0, 0) + (Q (1, 0) - Q (0, 0)) * v.1 + (Q (0, 1) - Q (0, 0)) * v.2 := by
      funext v; rw [steeredPair_affine Q h v.1 v.2]; constructive_ring
    rw [e]; exact affine_pairNoSignal _ _ _
  · intro h c1 c2 a b
    rw [pairReadings_flat, pairReadings_joined]
    exact h _ _ rfl (by simp only [sumOver] <;> constructive_ring) (by simp only [sumOver] <;> constructive_ring)

/-- **A pull is a meeting with the neighbours, from a shared record.** Own zero and no signal through one shared
record of the two neighbours and a far cell make the pull the frame's rest plus a meeting of l − x and r − x. -/
theorem pull_is_meeting_steered (P : Int → Int → Int → Int) (hz : KeepsOwnZero P)
    (hs : SteeredPairNoSignal (fun v => P 0 v.1 v.2)) :
    ∃ t : Built, ∀ x l r, P x l r = P 0 0 0 + t.eval (l - x) (r - x) :=
  pull_is_meeting P hz ((steeredPairNoSignal_iff_pairNoSignal _).1 hs)

/-- **Miss kept: steering one neighbour at a time lets the cross term through.** Against the flat frame, a far
frame that steers only the right neighbour, or only the left, gives the cross term the same total. -/
theorem crossPull_passes_separate_steering (c1 c2 a b : Int) :
    sumOver (fun v => crossPull 0 v.1 v.2) (pairReadings c1 c2 a b pairFrameFlat) =
      sumOver (fun v => crossPull 0 v.1 v.2) (pairReadings c1 c2 a b pairFrameSteerRight) ∧
    sumOver (fun v => crossPull 0 v.1 v.2) (pairReadings c1 c2 a b pairFrameFlat) =
      sumOver (fun v => crossPull 0 v.1 v.2) (pairReadings c1 c2 a b pairFrameSteerLeft) := by
  rw [pairReadings_flat, pairReadings_steerRight, pairReadings_steerLeft]
  simp only [sumOver, crossPull]
  exact ⟨by constructive_ring, by constructive_ring⟩

/-- **The joined frame catches the cross term**: at rest (0, 0) with unit steps the flat frame reads 0 and the
joined frame −2. -/
theorem crossPull_steered_signals : ¬ SteeredPairNoSignal (fun v => crossPull 0 v.1 v.2) := by
  intro h
  have p := h 0 0 1 1
  rw [pairReadings_flat, pairReadings_joined] at p
  exact absurd p (by decide)

/-! ### Round 10: no signal from locality (axiom 3a) and member-by-member ticks (axiom 1b) -/

/-- **A local tick on one cell.** Plain words: the tick here is worked out from this cell's own record, `near Φ`, and
the rest c only. The far reading writes nothing here (axiom 3a), so which far frame was read is not one of its
inputs. The same tick, counted member by member (axiom 1b, `sidePicks_member_by_member`), is the sum of F over the
readings the far frame left, in whichever frame that was. Formally: some T on records gives, for every c, both the
flat-frame sum and the turned-frame sum. `near` can be any map of the joint record: what this cell keeps is left
open. -/
def LocalTick {α : Type} (near : JointRecord2 → α) (F : Int → Int) : Prop :=
  ∃ T : α → Int → Int, ∀ c : Int,
    (((frameFlat.map sharedRecord.steer).map (dispReading c)).map F).sum = T (near sharedRecord) c ∧
    (((frameTurned.map sharedRecord.steer).map (dispReading c)).map F).sum = T (near sharedRecord) c

/-- **Locality makes a tick send no signal.** A local tick gives the same total whichever far frame was read. -/
theorem localTick_steeredNoSignal {α : Type} (near : JointRecord2 → α) (F : Int → Int) (h : LocalTick near F) :
    SteeredNoSignal F := by
  obtain ⟨T, hT⟩ := h
  intro c
  rw [(hT c).1, (hT c).2]

/-- **No signal is locality, on one cell.** A pull's tick is local (axiom 3a, counted member by member by axiom 1b)
exactly when it sends no signal, so exactly when it is a straight line (`noSignal_iff`). -/
theorem localTick_iff_noSignal {α : Type} (near : JointRecord2 → α) (F : Int → Int) :
    LocalTick near F ↔ NoSignal F :=
  ⟨fun h => (steeredNoSignal_iff_noSignal F).1 (localTick_steeredNoSignal near F h),
   fun h => ⟨fun _ c => (((frameFlat.map sharedRecord.steer).map (dispReading c)).map F).sum,
     fun c => ⟨rfl, ((steeredNoSignal_iff_noSignal F).2 h c).symm⟩⟩⟩

/-- **A local tick on the pair.** Plain words: the tick of the two neighbours is worked out from the shared record
(fixed by the rests c₁, c₂ and the steps a, b) and not from which far frame was read (axiom 3a), and counted member
by member over the readings that frame left (axiom 1b). -/
def LocalPairTick (Q : Int × Int → Int) : Prop :=
  ∃ T : Int → Int → Int → Int → Int, ∀ c1 c2 a b : Int,
    sumOver Q (pairReadings c1 c2 a b pairFrameFlat) = T c1 c2 a b ∧
    sumOver Q (pairReadings c1 c2 a b pairFrameJoined) = T c1 c2 a b

/-- **No signal on the pair is locality.** -/
theorem localPairTick_iff_steeredPairNoSignal (Q : Int × Int → Int) : LocalPairTick Q ↔ SteeredPairNoSignal Q :=
  ⟨fun ⟨T, hT⟩ c1 c2 a b => by rw [(hT c1 c2 a b).1, (hT c1 c2 a b).2],
   fun h => ⟨fun c1 c2 a b => sumOver Q (pairReadings c1 c2 a b pairFrameFlat),
     fun c1 c2 a b => ⟨rfl, (h c1 c2 a b).symm⟩⟩⟩

/-- **A pull is a meeting with the neighbours, from own zero and locality.** Own zero (axiom 2b) and a local tick
(axiom 3a, counted member by member by axiom 1b) make the pull the frame's rest plus a meeting of l − x and r − x.
The local tick is the same statement as no signalling on the pair (`localPairTick_iff_steeredPairNoSignal`), so
what this rests on is ensemble additivity: a tick adds member by member over whichever readings a far frame left. -/
theorem pull_is_meeting_local (P : Int → Int → Int → Int) (hz : KeepsOwnZero P)
    (hl : LocalPairTick (fun v => P 0 v.1 v.2)) :
    ∃ t : Built, ∀ x l r, P x l r = P 0 0 0 + t.eval (l - x) (r - x) :=
  pull_is_meeting_steered P hz ((localPairTick_iff_steeredPairNoSignal _).1 hl)

/-! ## N. Round 11: the form of a reading from locality (Dec 18, 2026)

Rule 2 (section J) assumed a reading sends no signal over every pair of collections with one mix. Here it is built the
way rounds 6, 9 and 10 built the pull's: one shared record, now of the near cell and a far cell with four values, read
in two far frames. Frame A joins far values 1 with 3 and 2 with 4; frame B joins 1 with 2 and 3 with 4. Both are
orthogonal with every vector of squared length 2, so for every record they leave the same near mix
(`pairFrames4_same_mix`). With the record's columns u, v, 0, 0, frame A leaves {u, u, v, v} and frame B leaves
{u + v, u − v, 0, 0} (`steer4_uv00`), so a reading worked out from the record alone (locality, axiom 3a), counted member
by member (axiom 1b), gives the parallelogram rule up to the reading of the empty record. That is all of rule 2 once an
empty slot reads nothing (`localReading_iff_readingNoSignal`). Miss kept: equal-size frames can't see a constant
reading, which passes every steering and still fails rule 2 (`constant_reading_passes_steering`,
`constant_reading_signals`), so "an empty slot reads nothing" has to come from somewhere else. -/

/-- **A four-value joint record.** Plain words: the shared record of a near cell (two values) and a far cell (four
values), given by its four columns. Formally: a 2×4 integer matrix with columns p₁, …, p₄. -/
structure JointRecord24 where
  p1 : Int × Int
  p2 : Int × Int
  p3 : Int × Int
  p4 : Int × Int

/-- **Steer: read the far cell along w.** Plain words: reading the far cell along a four-entry far vector w leaves the
near cell holding the column mix Φ w. Formally: Σᵢ wᵢ·pᵢ. -/
def JointRecord24.steer (Φ : JointRecord24) (w : Int × Int × Int × Int) : Int × Int :=
  (w.1 * Φ.p1.1 + w.2.1 * Φ.p2.1 + w.2.2.1 * Φ.p3.1 + w.2.2.2 * Φ.p4.1,
   w.1 * Φ.p1.2 + w.2.1 * Φ.p2.2 + w.2.2.1 * Φ.p3.2 + w.2.2.2 * Φ.p4.2)

/-- Frame A joins far values 1 with 3 and 2 with 4; frame B joins 1 with 2 and 3 with 4. Both are orthogonal, every
vector of squared length 2. -/
def frameA4 : List (Int × Int × Int × Int) := [(1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1)]
def frameB4 : List (Int × Int × Int × Int) := [(1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1)]

/-- **Two far frames, one mix here.** For every four-value record, frames A and B leave this cell the same mix, the
linear theory's own no signalling (twice Σ pᵢpᵢᵀ). -/
theorem pairFrames4_same_mix (Φ : JointRecord24) :
    nearMix (frameA4.map Φ.steer) = nearMix (frameB4.map Φ.steer) := by
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩ := Φ
  simp only [nearMix, frameA4, frameB4, JointRecord24.steer, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  congr 1
  · constructive_ring
  · congr 1 <;> constructive_ring

/-- The record with columns u, v, 0, 0. -/
def record_uv00 (u v : Int × Int) : JointRecord24 := ⟨u, v, (0, 0), (0, 0)⟩

/-- **What each frame leaves.** On the record u, v, 0, 0, frame A leaves {u, u, v, v} and frame B leaves
{u + v, u − v, 0, 0}. -/
theorem steer4_uv00 (u v : Int × Int) :
    frameA4.map (record_uv00 u v).steer = [u, u, v, v] ∧
    frameB4.map (record_uv00 u v).steer = [(u.1 + v.1, u.2 + v.2), (u.1 - v.1, u.2 - v.2), (0, 0), (0, 0)] := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [frameA4, frameB4, record_uv00, JointRecord24.steer, List.map_cons, List.map_nil]
  refine ⟨?_, ?_⟩
  · congr 1
    · congr 1 <;> constructive_ring
    congr 1
    · congr 1 <;> constructive_ring
    congr 1
    · congr 1 <;> constructive_ring
    congr 1
    congr 1 <;> constructive_ring
  · congr 1
    · congr 1 <;> constructive_ring
    congr 1
    · congr 1 <;> constructive_ring
    congr 1
    · congr 1 <;> constructive_ring
    congr 1
    congr 1 <;> constructive_ring

/-- **A reading that sends no signal through the four-value record.** Plain words: whichever of the two far frames
is read, the total reading here is the same, for every record. Formally: Σ_A G = Σ_B G for every Φ. -/
def SteeredReadingNoSignal (G : Int × Int → Int) : Prop :=
  ∀ Φ : JointRecord24, sumOver G (frameA4.map Φ.steer) = sumOver G (frameB4.map Φ.steer)

/-- **A local reading.** Plain words: the total read here is worked out from this cell's record alone; the far frame
is not an input, since a far reading writes nothing here (locality, axiom 3a), and the total adds member by member
over whichever frame was read (axiom 1b). Formally: one T with Σ_A G = T Φ and Σ_B G = T Φ for every Φ. -/
def LocalReading (G : Int × Int → Int) : Prop :=
  ∃ T : JointRecord24 → Int, ∀ Φ : JointRecord24,
    sumOver G (frameA4.map Φ.steer) = T Φ ∧ sumOver G (frameB4.map Φ.steer) = T Φ

theorem localReading_iff_steered (G : Int × Int → Int) : LocalReading G ↔ SteeredReadingNoSignal G := by
  constructor
  · intro ⟨T, hT⟩ Φ
    rw [(hT Φ).1, (hT Φ).2]
  · intro h
    exact ⟨fun Φ => sumOver G (frameA4.map Φ.steer), fun Φ => ⟨rfl, (h Φ).symm⟩⟩

/-- **Steering gives the parallelogram rule** once an empty slot reads nothing. -/
theorem steeredReading_parallelogram (G : Int × Int → Int) (h : SteeredReadingNoSignal G) (g0 : G (0, 0) = 0) :
    ParallelogramReading G := by
  intro u v
  have e := h (record_uv00 u v)
  rw [(steer4_uv00 u v).1, (steer4_uv00 u v).2] at e
  simp only [sumOver] at e
  rw [g0] at e
  constructive_linarith

/-- **Rule 2 from locality.** Plain words: a reading worked out from this cell's record alone, with an empty slot
reading nothing, is an expected value, and so sends no signal over any two collections with one mix; and the
converse. Formally: LocalReading G ∧ G 0 = 0 ↔ ReadingNoSignal G. -/
theorem localReading_iff_readingNoSignal (G : Int × Int → Int) :
    (LocalReading G ∧ G (0, 0) = 0) ↔ ReadingNoSignal G := by
  constructor
  · intro ⟨hl, g0⟩
    have hp := steeredReading_parallelogram G ((localReading_iff_steered G).1 hl) g0
    apply (readingNoSignal_iff_expectedValue G).2
    intro v
    obtain ⟨x, y⟩ := v
    rw [reading_is_quadratic G g0 hp x y]
    simp only [expectedValue]
    constructive_ring
  · intro h
    refine ⟨(localReading_iff_steered G).2 (fun Φ => h _ _ (pairFrames4_same_mix Φ)), reading_zero G h⟩

/-- **A miss kept: a constant reading passes every steering.** Both frames leave four members, so a reading that
gives every record 1 totals 4 either way. -/
theorem constant_reading_passes_steering : SteeredReadingNoSignal (fun _ => 1) := by
  intro Φ
  simp only [frameA4, frameB4, List.map_cons, List.map_nil, sumOver]

/-- **…and still signals:** the empty collection and one empty record hold the same mix, yet read 0 against 1. -/
theorem constant_reading_signals : ¬ ReadingNoSignal (fun _ => 1) := by
  intro h
  have e := h [(0, 0)] [] (by decide)
  revert e
  decide

/-- **A candidate for the empty slot.** Plain words: if the far cell's values that share nothing with this cell are
not an input either (a far cell of two linked values reads here the same as one padded with two unlinked values), an
empty slot reads nothing. Formally: Σ G over [u, v] = Σ G over [u, v, 0, 0] for all u, v gives G 0 = 0. -/
theorem unlinked_far_values_read_nothing (G : Int × Int → Int)
    (h : ∀ u v : Int × Int, sumOver G [u, v] = sumOver G [u, v, (0, 0), (0, 0)]) : G (0, 0) = 0 := by
  have e := h (0, 0) (0, 0)
  simp only [sumOver] at e
  constructive_linarith

/-- **Rule 2 from locality, with that reading of the empty slot.** -/
theorem readingNoSignal_of_local_padded (G : Int × Int → Int) (hl : LocalReading G)
    (h : ∀ u v : Int × Int, sumOver G [u, v] = sumOver G [u, v, (0, 0), (0, 0)]) : ReadingNoSignal G :=
  (localReading_iff_readingNoSignal G).1 ⟨hl, unlinked_far_values_read_nothing G h⟩

/-! ## O. Round 12: axiom 6 on every dial (Dec 18, 2026)

Everything above is on dial 0, where meeting is plain adding. On dial k a meeting is a ∘ₖ b = a + b + k·a·b, so one
argument for every k has to say what the dial's whole numbers are. They are the multiples of one step g under the
dial's own operation, aₙ = g ∘ₖ g ∘ₖ … (n times), and those add their counts: aₙ ∘ₖ aₘ = aₙ₊ₘ for every k
(`dialMultiple_meet`); on dial 0, aₙ = n·g. So the dial's values are counted in steps, and the whole derivation moves
over unchanged to any values counted in steps (`StepCoords`, `pull_is_meeting_on`): own zero through the dial's
operation, differences through its undo, no signalling with totals counted in steps, and the pull is the rest met with
a meeting of the two differences, all on the dial's own operation. Miss kept: if the totals add the dial's values
instead of its steps, the dial-k meeting of the two differences carries axiom 1c's pair-pick term k·d₁·d₂, which is
exactly the cross term, and it signals for every k ≠ 0 and only then (`dialMeet_noSignal_iff`). -/

/-- **The dial's whole numbers along a step.** Plain words: the step g met with itself n times on dial k. Formally:
a₀ = 0 and aₙ₊₁ = aₙ ∘ₖ g = aₙ + g + k·aₙ·g; on dial 0 it is n·g, and 1 + k·aₙ = (1 + k·g)ⁿ. -/
def dialMultiple (k g : Int) : Nat → Int
  | 0 => 0
  | n + 1 => dialMultiple k g n + g + k * dialMultiple k g n * g

/-- **Multiples add their counts, on every dial.** aₙ ∘ₖ aₘ = aₙ₊ₘ for all k, g, n, m: the dial's operation on its
own whole numbers is adding steps. -/
theorem dialMultiple_meet (k g : Int) (n m : Nat) :
    dialMultiple k g n + dialMultiple k g m + k * dialMultiple k g n * dialMultiple k g m =
      dialMultiple k g (n + m) := by
  induction m with
  | zero => simp only [dialMultiple, Nat.add_zero]; constructive_ring
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [dialMultiple]
    rw [← ih]
    constructive_ring

/-- On dial 0 the multiples are plain: aₙ = n·g. -/
theorem dialMultiple_zero (g : Int) (n : Nat) : dialMultiple 0 g n = (n : Int) * g := by
  induction n with
  | zero => simp only [dialMultiple]; rw [Int.natCast_zero, Int.zero_mul]
  | succ n ih =>
    simp only [dialMultiple, ih]
    rw [Int.natCast_succ]
    constructive_ring

/-- **Values counted in steps.** Plain words: a set of values with an operation, where every value is a whole number
of steps and meeting two values adds their steps; the dial's whole numbers along a step are one (`dialMultiple_meet`),
plain whole numbers on dial 0 another. Formally: an operation op with a bijection to ℤ carrying op to +. -/
structure StepCoords (X : Type) where
  op : X → X → X
  toSteps : X → Int
  ofSteps : Int → X
  to_of : ∀ n, toSteps (ofSteps n) = n
  of_to : ∀ a, ofSteps (toSteps a) = a
  to_op : ∀ a b, toSteps (op a b) = toSteps a + toSteps b

/-- The zero and the undo of values counted in steps. -/
def StepCoords.zero {X : Type} (D : StepCoords X) : X := D.ofSteps 0
def StepCoords.undo {X : Type} (D : StepCoords X) (a : X) : X := D.ofSteps (-(D.toSteps a))

theorem StepCoords.ext {X : Type} (D : StepCoords X) {a b : X} (h : D.toSteps a = D.toSteps b) : a = b := by
  rw [← D.of_to a, ← D.of_to b, h]

theorem StepCoords.ofSteps_add {X : Type} (D : StepCoords X) (m n : Int) :
    D.ofSteps (m + n) = D.op (D.ofSteps m) (D.ofSteps n) := by
  apply D.ext
  rw [D.to_op, D.to_of, D.to_of, D.to_of]

/-- **Own zero, on values counted in steps** (axiom 2b): moving the frame's zero by c moves the cell and both neighbours alike, and the pull doesn't change. On plain whole numbers (`intSteps`) this is `KeepsOwnZero`. -/
def KeepsZero {X : Type} (D : StepCoords X) (P : X → X → X → X) : Prop := ∀ c x l r, P (D.op c x) (D.op c l) (D.op c r) = P x l r

/-- A pull's own numbers: the steps it pulls by, for each pair of gaps counted in steps. -/
def pullInSteps {X : Type} (D : StepCoords X) (P : X → X → X → X) (gaps : Int × Int) : Int := D.toSteps (P D.zero (D.ofSteps gaps.1) (D.ofSteps gaps.2))

/-- A built value evaluated with the values' own operation, undo and zero. -/
def Built.evalOn {X : Type} (D : StepCoords X) (d1 d2 : X) : Built → X
  | .left => d1
  | .right => d2
  | .zero => D.zero
  | .meet a b => D.op (a.evalOn D d1 d2) (b.evalOn D d1 d2)
  | .undo a => D.undo (a.evalOn D d1 d2)

theorem Built.evalOn_steps {X : Type} (D : StepCoords X) (d1 d2 : X) (t : Built) :
    D.toSteps (t.evalOn D d1 d2) = t.eval (D.toSteps d1) (D.toSteps d2) := by
  induction t with
  | left => rfl
  | right => rfl
  | zero => simp only [Built.evalOn, Built.eval, StepCoords.zero, D.to_of]
  | meet a b ha hb => simp only [Built.evalOn, Built.eval, D.to_op, ha, hb]
  | undo a ha => simp only [Built.evalOn, Built.eval, StepCoords.undo, D.to_of, ha]

/-- **Axiom 6 on any values counted in steps.** A pull that keeps the frame's own zero through the values' operation
and sends no signal, with totals counted in steps, is the rest met with a value built by meetings from the two
differences (each the undo of the cell met with a neighbour). One argument for every dial. -/
theorem pull_is_meeting_on {X : Type} (D : StepCoords X) (P : X → X → X → X)
    (hz : KeepsZero D P) (hn : PairNoSignal (pullInSteps D P)) :
    ∃ t : Built, ∀ x l r, P x l r =
      D.op (P D.zero D.zero D.zero) (t.evalOn D (D.op (D.undo x) l) (D.op (D.undo x) r)) := by
  let P' : Int → Int → Int → Int := fun x l r => D.toSteps (P (D.ofSteps x) (D.ofSteps l) (D.ofSteps r))
  have hz' : KeepsOwnZero P' := by
    intro c x l r
    show D.toSteps (P (D.ofSteps (c + x)) (D.ofSteps (c + l)) (D.ofSteps (c + r))) = _
    rw [D.ofSteps_add, D.ofSteps_add, D.ofSteps_add, hz]
  obtain ⟨t, ht⟩ := pull_is_meeting P' hz' hn
  refine ⟨t, fun x l r => D.ext ?_⟩
  have e := ht (D.toSteps x) (D.toSteps l) (D.toSteps r)
  simp only [P', D.of_to] at e
  rw [e, D.to_op, Built.evalOn_steps, D.to_op, D.to_op]
  simp only [StepCoords.undo, StepCoords.zero, D.to_of]
  have a : -D.toSteps x + D.toSteps l = D.toSteps l - D.toSteps x := by constructive_ring
  have b : -D.toSteps x + D.toSteps r = D.toSteps r - D.toSteps x := by constructive_ring
  rw [a, b]

/-- **A pull is a meeting with the neighbours, on every dial (core result 2.11 as it stood until Dec 29, 2026; it rests on a hidden order now, `FarStepAndRest.step_hides_order_if_and_only_if_tick_of_rest_and_gaps`).** Here the pull acts on each run's average. Plain words: on any values
counted in steps, a dial's whole numbers along a step among them, a pull that keeps the frame's own zero (axiom 2b)
and whose tick, in steps, is local (axiom 3a) and counted member by member (axiom 1b) is the rest met with a meeting of
the two differences. Formally: for D : StepCoords X and P : X → X → X → X with
P (c ∘ x) (c ∘ l) (c ∘ r) = P x l r and LocalPairTick (s ∘ P e ∘ s⁻¹), there is t : Built with
P x l r = P e e e ∘ t(⊖x ∘ l, ⊖x ∘ r) for all x, l, r. -/
theorem pull_is_meeting_local_on {X : Type} (D : StepCoords X) (P : X → X → X → X)
    (hz : KeepsZero D P) (hl : LocalPairTick (pullInSteps D P)) :
    ∃ t : Built, ∀ x l r, P x l r =
      D.op (P D.zero D.zero D.zero) (t.evalOn D (D.op (D.undo x) l) (D.op (D.undo x) r)) :=
  pull_is_meeting_on D P hz
    ((steeredPairNoSignal_iff_pairNoSignal _).1 ((localPairTick_iff_steeredPairNoSignal _).1 hl))

/-- **Steps are the evenly spaced count.** On dial k the values 0, a₁, a₂ along a step are evenly spaced only when
k·g² = 0: a step up and a step down are the same size in steps, not in values (for k ≠ 0, aₙ₊₁ − aₙ = g·(1 + k·g)ⁿ).
So the reading c ± 1 of round 6, one step either way with c the middle, counts in steps. -/
theorem dialMultiple_evenly_spaced_iff (k g : Int) :
    dialMultiple k g 2 + dialMultiple k g 0 = 2 * dialMultiple k g 1 ↔ k * g * g = 0 := by
  have e : dialMultiple k g 2 + dialMultiple k g 0 = 2 * dialMultiple k g 1 + k * g * g := by
    simp only [dialMultiple]; constructive_ring
  rw [e]
  constructor
  · intro h; exact Int.add_left_cancel (h.trans (Int.add_zero _).symm)
  · intro h; rw [h, Int.add_zero]

/-- Plain whole numbers are values counted in steps (dial 0, step 1). -/
def intSteps : StepCoords Int where
  op := fun a b => a + b
  toSteps := id
  ofSteps := id
  to_of := fun _ => rfl
  of_to := fun _ => rfl
  to_op := fun _ _ => rfl

/-! ### Every dial has values counted in steps

`StepCoords` asks for a count that runs both ways, so the step must have an undo. On any dial and over any commutative
numbers, the values one such step leads to, each kept with its count of steps, are counted in steps
(`valuesWithCountsOnDial`): the setting of core result 2.11 is there on every dial, not on dial 0 alone. Where the values
never repeat, these are the values themselves. -/

section OnADial

open CircleOp

variable {K : Type} [Lean.Grind.CommRing K] {k step : K}

/-- **The value after n steps on dial k,** forward or back: the step composed with itself n times (`wpow`), or its undo. -/
def valueAfterSteps (back : InvertibleOnDial k step) : Int → K
  | .ofNat n => wpow k step n
  | .negSucc n => wpow k back.inverse (n + 1)

/-- One more step forward is one more composition with the step, also on the way back to 0. -/
theorem value_after_one_more_step (back : InvertibleOnDial k step) (n : Int) : valueAfterSteps back (n + 1) = circK k (valueAfterSteps back n) step := by
  match n with
  | .ofNat n => rfl
  | .negSucc 0 =>
    show (0 : K) = circK k (circK k 0 back.inverse) step
    rw [circK_comm k 0, circK_zero, back.inverse_comp]
  | .negSucc (n + 1) =>
    show wpow k back.inverse (n + 1) = circK k (circK k (wpow k back.inverse (n + 1)) back.inverse) step
    rw [circK_assoc, back.inverse_comp, circK_zero]

/-- **Composing on the dial adds the counts,** forward and back, on every dial. -/
theorem value_after_sum_of_steps_equal_composition_of_values (back : InvertibleOnDial k step) (m n : Int) : valueAfterSteps back (m + n) = circK k (valueAfterSteps back m) (valueAfterSteps back n) := by
  have undone (n : Int) : valueAfterSteps back (n - 1) = circK k (valueAfterSteps back n) back.inverse := by
    have h := value_after_one_more_step back (n - 1)
    rw [Int.sub_add_cancel] at h
    rw [h, circK_assoc, back.comp_inverse, circK_zero]
  match n with
  | .ofNat n =>
    induction n with
    | zero => show valueAfterSteps back (m + 0) = circK k _ 0; rw [Int.add_zero, circK_zero]
    | succ n ih =>
      show valueAfterSteps back (m + (Int.ofNat n + 1)) = circK k _ (valueAfterSteps back (Int.ofNat n + 1))
      rw [← Int.add_assoc, value_after_one_more_step, ih, value_after_one_more_step, circK_assoc]
  | .negSucc n =>
    induction n with
    | zero =>
      show valueAfterSteps back (m - 1) = circK k _ (circK k 0 back.inverse)
      rw [undone, circK_comm k 0, circK_zero]
    | succ n ih =>
      show valueAfterSteps back (m + (Int.negSucc n - 1)) = circK k _ (valueAfterSteps back (Int.negSucc n - 1))
      rw [← Int.add_sub_assoc, undone, ih, undone, circK_assoc]

/-- A value on dial k, kept with the count of steps that leads to it. -/
structure ValueWithCount (back : InvertibleOnDial k step) where
  value : K
  count : Int
  valueAfterCount : value = valueAfterSteps back count

/-- **Every dial has values counted in steps.** On any dial k, over any commutative numbers, take a step that can be undone. The values it leads to, forward and back, each kept with its count of steps and composed on that dial, are counted in steps. Where the values never repeat, these are the values themselves. Where they do, as for the step 0, or the step 1 on dial −2, only the count tells them apart. -/
def valuesWithCountsOnDial (back : InvertibleOnDial k step) : StepCoords (ValueWithCount back) where
  op a b := ⟨circK k a.value b.value, a.count + b.count, by rw [a.valueAfterCount, b.valueAfterCount, value_after_sum_of_steps_equal_composition_of_values]⟩
  toSteps a := a.count
  ofSteps n := ⟨valueAfterSteps back n, n, rfl⟩
  to_of _ := rfl
  of_to a := by obtain ⟨value, count, same⟩ := a; subst same; rfl
  to_op _ _ := rfl

end OnADial

theorem sumOver_pair_parts (k : Int) (l : List (Int × Int)) :
    sumOver (fun v => v.1 + v.2 + k * v.1 * v.2) l =
      sumOver Prod.fst l + sumOver Prod.snd l + k * sumOver (fun v => v.1 * v.2) l :=
  (sumOver_eq_aggregate _ l).trans (Moves.list_sum_eq_aggregate
    (fun l => sumOver Prod.fst l + sumOver Prod.snd l + k * sumOver (fun v => v.1 * v.2) l) _ (by simp only [sumOver]; constructive_ring)
    (fun v l => by simp only [sumOver]; constructive_ring) l).symm

/-- **A miss kept: counting the dial's values instead of its steps.** The dial-k meeting of the two differences,
d₁ + d₂ + k·d₁·d₂, sends no signal with totals that add values exactly when k = 0: its pair-pick term (axiom 1c) is
the cross term. Witness: {(1, 1), (0, 0)} against {(1, 0), (0, 1)}, same count and sums, totals 2 + k against 2. -/
theorem dialMeet_noSignal_iff (k : Int) : PairNoSignal (fun v => v.1 + v.2 + k * v.1 * v.2) ↔ k = 0 := by
  constructor
  · intro h
    have e := h [(1, 1), (0, 0)] [(1, 0), (0, 1)] rfl rfl rfl
    simp only [sumOver] at e
    constructive_linarith
  · intro hk l l' _ h1 h2
    rw [sumOver_pair_parts, sumOver_pair_parts, h1, h2, hk]
    constructive_ring

/-! ## P. Round 16: which way a pull points (axiom 3b, Dec 18, 2026)

Axiom 3b says an update moves a point's zero toward its neighbours', not away. Round 8 settled the pull's form,
rest plus n times (l − x) + (r − x), but not the sign of n. Here the sign comes from a floor. On the checkerboard
pattern (two values X and Y alternating along a line or round any even ring, so each cell's two neighbours hold the
other value) the tick next = 2·now − before + pull keeps the pattern, and the gap X − Y follows one recurrence. The
recurrence keeps a quantity; that quantity has a least value exactly when 0 ≤ n ≤ 1, so a pull toward the neighbours
and not past them. A push (n < 0) or an overshoot (n ≥ 2) has no least value, and a gap one apart doubles every tick.
On whole numbers the only strengths with a floor are 0 (no pull) and 1 (round 2's magic step). -/

section WhichWay

/-- **The checkerboard gap.** Plain words: with round 8's pull (rest w, strength n, favouring neither neighbour), two
values alternating along the line keep alternating, the rest moves both alike and drops out of their gap, and the gap
follows gap' = (2 − 4n)·gap − gap_before. Formally: for P as in `mirror_equal_strength`, n = P 0 1 0 − P 0 0 0,
(2X − X_b + P X Y Y) − (2Y − Y_b + P Y X X) = (2 − 4n)(X − Y) − (X_b − Y_b). -/
theorem checker_gap_of_pull (P : Int → Int → Int → Int) (hz : KeepsOwnZero P)
    (hn : PairNoSignal (fun v => P 0 v.1 v.2)) (hm : ∀ x l r, P x l r = P x r l) (X Xb Y Yb : Int) :
    (2 * X - Xb + P X Y Y) - (2 * Y - Yb + P Y X X) =
      (2 - 4 * (P 0 1 0 - P 0 0 0)) * (X - Y) - (Xb - Yb) := by
  rw [mirror_equal_strength P hz hn hm X Y Y, mirror_equal_strength P hz hn hm Y X X]
  constructive_ring

/-- **A gap that follows the checkerboard recurrence.** Plain words: each tick's gap is c times the last gap less the
one before. Formally: g (t + 2) = c · g (t + 1) − g t for every t. -/
def GapRec (c : Int) (g : Nat → Int) : Prop := ∀ t, g (t + 2) = c * g (t + 1) - g t

/-- **The quantity the gap keeps.** Plain words: from this gap a and the last gap b, a² + b² − c·a·b; for c = 2 − 4n
it is twice the tick's kept quantity on the pattern (motion squared plus n times the stretch at two ticks).
Formally: keptQ c a b = a·a + b·b − c·a·b. -/
def keptQ (c a b : Int) : Int := a * a + b * b - c * a * b

/-- **The gap keeps it.** keptQ c (g (t + 2)) (g (t + 1)) = keptQ c (g (t + 1)) (g t) along any gap that follows the
recurrence: the same quantity every tick. -/
theorem keptQ_kept (c : Int) (g : Nat → Int) (h : GapRec c g) (t : Nat) :
    keptQ c (g (t + 2)) (g (t + 1)) = keptQ c (g (t + 1)) (g t) := by
  simp only [keptQ]; rw [h t]; constructive_ring

/-- **A floor exactly for −2 ≤ c ≤ 2.** Plain words: the kept quantity never goes below zero for any pair of gaps
exactly when c lies between −2 and 2; the two test pairs (1, 1) and (1, −1) find the edges, and inside them the
quantity is a sum of two squares with weights 2 − c and 2 + c. Formally: (∀ a b, 0 ≤ keptQ c a b) ↔ −2 ≤ c ≤ 2, with
4·keptQ c a b = (2 − c)(a + b)² + (2 + c)(a − b)². -/
theorem keptQ_floor_iff (c : Int) : (∀ a b, 0 ≤ keptQ c a b) ↔ (-2 ≤ c ∧ c ≤ 2) := by
  constructor
  · intro h
    have h1 := h 1 1
    have h2 := h 1 (-1)
    simp only [keptQ] at h1 h2
    constructor <;> constructive_linarith
  · rintro ⟨lo, hi⟩ a b
    have s1 := OrderedFieldFacts.mul_self_nonneg (a + b)
    have s2 := OrderedFieldFacts.mul_self_nonneg (a - b)
    have p1 := Int.mul_nonneg (show 0 ≤ 2 - c by constructive_linarith) s1
    have p2 := Int.mul_nonneg (show 0 ≤ 2 + c by constructive_linarith) s2
    have e : 4 * keptQ c a b = (2 - c) * ((a + b) * (a + b)) + (2 + c) * ((a - b) * (a - b)) := by
      simp only [keptQ]; constructive_ring
    constructive_linarith

/-- **A floor exactly when the pull points toward the neighbours and not past them.** With c = 2 − 4n: the kept
quantity has a floor exactly when 0 ≤ n ≤ 1. -/
theorem floor_iff_strength (n : Int) : (∀ a b, 0 ≤ keptQ (2 - 4 * n) a b) ↔ (0 ≤ n ∧ n ≤ 1) := by
  rw [keptQ_floor_iff]
  constructor
  · rintro ⟨lo, hi⟩; constructor <;> constructive_linarith
  · rintro ⟨lo, hi⟩; constructor <;> constructive_linarith

/-- **On whole numbers: strength 0 or 1.** A whole-number strength with a floor is 0 (no pull) or 1. -/
theorem floor_whole_strength (n : Int) (h : ∀ a b, 0 ≤ keptQ (2 - 4 * n) a b) : n = 0 ∨ n = 1 := by
  have ⟨lo, hi⟩ := (floor_iff_strength n).1 h
  match n, lo, hi with
  | 0, _, _ => exact Or.inl rfl
  | 1, _, _ => exact Or.inr rfl
  | .ofNat (k + 2), _, hi =>
    rw [Int.ofNat_eq_coe, Int.natCast_add] at hi
    exact absurd hi (by intro h'; constructive_linarith)
  | .negSucc k, lo, _ =>
    rw [Int.negSucc_eq] at lo
    exact absurd lo (by intro h'; constructive_linarith)

/-- Equal gaps m, m with m ≥ 1 sit at or below −m when c ≥ 3. -/
theorem keptQ_diag_le (c m : Int) (hc : 3 ≤ c) (hm : 1 ≤ m) : keptQ c m m ≤ -m := by
  have p := Int.mul_nonneg (show 0 ≤ c - 3 by constructive_linarith)
    (OrderedFieldFacts.mul_self_nonneg m)
  have q := Int.mul_nonneg (show 0 ≤ m by constructive_linarith) (show 0 ≤ m - 1 by constructive_linarith)
  rw [show (c - 3) * (m * m) = c * m * m - 3 * (m * m) by constructive_ring] at p
  rw [show m * (m - 1) = m * m - m by constructive_ring] at q
  simp only [keptQ]
  constructive_linarith

/-- **No floor for a push or an overshoot.** Plain words: when c ≥ 3 or c ≤ −3 (n < 0 or n ≥ 2), every bound has a
pair of gaps whose kept quantity is below it: there is no cheapest state. Formally: for |c| ≥ 3 and every F there
are a, b with keptQ c a b < F (a = F² + 1, b = ±a). -/
theorem keptQ_no_floor (c : Int) (hc : 3 ≤ c ∨ c ≤ -3) (F : Int) : ∃ a b, keptQ c a b < F := by
  have s := OrderedFieldFacts.mul_self_nonneg (2 * F + 1)
  rw [show (2 * F + 1) * (2 * F + 1) = 4 * (F * F) + 4 * F + 1 by constructive_ring] at s
  have m1 : 1 ≤ F * F + 1 := by
    have := OrderedFieldFacts.mul_self_nonneg F; constructive_linarith
  rcases hc with hc | hc
  · have k := keptQ_diag_le c (F * F + 1) hc m1
    exact ⟨F * F + 1, F * F + 1, by constructive_linarith⟩
  · have k := keptQ_diag_le (-c) (F * F + 1) (by constructive_linarith) m1
    have e : keptQ c (F * F + 1) (-(F * F + 1)) = keptQ (-c) (F * F + 1) (F * F + 1) := by
      simp only [keptQ]; constructive_ring
    exact ⟨F * F + 1, -(F * F + 1), by rw [e]; constructive_linarith⟩

/-- **A gap that grows when c ≥ 3.** Plain words: from a gap that starts at or above zero and doesn't shrink on the
first tick, every tick at least doubles it. Formally: GapRec c g, c ≥ 3, 0 ≤ g 0 ≤ g 1 give 0 ≤ g t ≤ g (t + 1) and
2 · g (t + 1) ≤ g (t + 2) for every t. -/
theorem gap_doubles (c : Int) (hc : 3 ≤ c) (g : Nat → Int) (h : GapRec c g) (h0 : 0 ≤ g 0) (h1 : g 0 ≤ g 1) :
    ∀ t, 0 ≤ g t ∧ g t ≤ g (t + 1) ∧ 2 * g (t + 1) ≤ g (t + 2) := by
  have key : ∀ a b : Int, 0 ≤ a → a ≤ b → 2 * b ≤ c * b - a := fun a b ha hab => by
    have p := Int.mul_nonneg (show 0 ≤ c - 3 by constructive_linarith) (show 0 ≤ b by constructive_linarith)
    rw [show (c - 3) * b = c * b - 3 * b by constructive_ring] at p
    constructive_linarith
  have inv : ∀ t, 0 ≤ g t ∧ g t ≤ g (t + 1) := by
    intro t
    induction t with
    | zero => exact ⟨h0, h1⟩
    | succ t ih =>
      have ⟨i1, i2⟩ := ih
      have k := key _ _ i1 i2
      have e := h t
      refine ⟨by constructive_linarith, ?_⟩
      show g (t + 1) ≤ g (t + 2)
      rw [e]; constructive_linarith
  intro t
  refine ⟨(inv t).1, (inv t).2, ?_⟩
  rw [h t]; exact key _ _ (inv t).1 (inv t).2

/-- The gap from 0 then 1: g 0 = 0, g 1 = 1, g (t + 2) = c · g (t + 1) − g t. -/
def gapSeq (c : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | t + 2 => c * gapSeq c (t + 1) - gapSeq c t

theorem gapSeq_rec (c : Int) : GapRec c (gapSeq c) := fun _ => rfl

/-- A sign that flips every tick: 1, −1, 1, … -/
def altSign : Nat → Int
  | 0 => 1
  | t + 1 => -altSign t

theorem altSign_cases (t : Nat) : altSign t = 1 ∨ altSign t = -1 := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    simp only [altSign]
    rcases ih with h | h
    · rw [h]; exact Or.inr rfl
    · rw [h]; exact Or.inl rfl

/-- **Flipping every other sign turns c into −c.** Plain words: a gap that overshoots, read with its sign flipped
every other tick, is a gap that runs the other way. Formally: GapRec c g ⇒ GapRec (−c) (t ↦ ±g t). -/
theorem gapRec_flip (c : Int) (g : Nat → Int) (h : GapRec c g) : GapRec (-c) (fun t => -(altSign t * g t)) := by
  intro t
  simp only [altSign]
  rw [h t]; constructive_ring

/-- The gap of a start one apart, when c ≥ 3, is at least t at tick t. -/
theorem gap_at_least (c : Int) (hc : 3 ≤ c) (g : Nat → Int) (h : GapRec c g) (h0 : g 0 = 0) (h1 : g 1 = 1) :
    ∀ t : Nat, (t : Int) ≤ g t := by
  have d := gap_doubles c hc g h (by rw [h0]; decide) (by rw [h0, h1]; decide)
  intro t
  induction t with
  | zero => exact (d 0).1
  | succ t ih =>
    have a := (d t).2.1
    cases t with
    | zero => rw [h1]; decide
    | succ t =>
      have b := (d t).2.2
      have c' := (d t).1
      rw [Int.natCast_succ]
      have : ((t + 1 : Nat) : Int) = (t : Int) + 1 := Int.natCast_succ t
      rw [this] at ih ⊢
      constructive_linarith

/-- **A push or an overshoot runs away.** Plain words: for whole strength n < 0 (a push) or n ≥ 2 (a pull past the
neighbours), the checkerboard gap from a start one apart grows past every bound. Formally: for every N there is a
tick t with N ≤ g t or g t ≤ −N, where g = gapSeq (2 − 4n). -/
theorem off_strength_runs_away (n : Int) (hn : n < 0 ∨ 2 ≤ n) (N : Nat) :
    ∃ t : Nat, (N : Int) ≤ gapSeq (2 - 4 * n) t ∨ gapSeq (2 - 4 * n) t ≤ -(N : Int) := by
  rcases hn with hn | hn
  · exact ⟨N, Or.inl (gap_at_least _ (by constructive_linarith) _ (gapSeq_rec _) rfl rfl N)⟩
  · have hc : 3 ≤ -(2 - 4 * n) := by constructive_linarith
    have l := gap_at_least _ hc _ (gapRec_flip _ _ (gapSeq_rec _))
      (by simp only [gapSeq]; constructive_ring) (by simp only [gapSeq, altSign]; constructive_ring) N
    refine ⟨N, ?_⟩
    rcases altSign_cases N with s | s
    · rw [s] at l; right; constructive_linarith
    · rw [s] at l; left; constructive_linarith

/-- **Miss kept: at strength 1 the floor is reached by a growing gap.** For n = 1 (c = −2) the kept quantity is
(a + b)², zero whenever the gap just flips sign, so a gap can grow (1, −2, 3, −4, …) at no cost: the floor holds,
but it isn't strict on the checkerboard. -/
theorem keptQ_magic (a b : Int) : keptQ (-2) a b = (a + b) * (a + b) := by
  simp only [keptQ]; constructive_ring

theorem magic_gap_grows : gapSeq (-2) 4 = -4 ∧ keptQ (-2) (gapSeq (-2) 4) (gapSeq (-2) 3) = 1 := by
  constructor <;> decide

end WhichWay

/-! ## Q. Round 17: what could hold a pair at rest (Dec 19, 2026)

The field's own pairs are waves (4.4.29.18, `OneSignMass.bump_moves`). To rest, something must pull a value back
toward a place, and a spring to a fixed place breaks the frame's own zero (`onSite_spring_breaks_ownZero`). But own
zero moves every value at a place alike, so a spring between two values at the same place (two kinds, or the two parts
of a two-part value) keeps it. That spring makes their relative motion a clock in place: the uniform relative mode
ticks with c = 2 − 2μ, a rest frequency, which is what a mass is. The floor (axiom 3c) then decides how strong it may
be. -/

section KindSpring

/-- **The two-kind pull.** Plain words: the value x of one kind at a place is pulled toward its two neighbours of the
same kind with strength n, and toward the other kind's value y at the same place with strength μ. Formally:
n·((l − x) + (r − x)) + μ·(y − x). -/
def kindPull (n μ x l r y : Int) : Int := n * ((l - x) + (r - x)) + μ * (y - x)

/-- **A spring between kinds keeps the own zero.** Moving the frame's zero moves every value at every place alike,
both kinds included, and the pull is unchanged; the fixed-place spring −w·x does not survive this
(`onSite_spring_breaks_ownZero`). -/
theorem kindSpring_keepsOwnZero (n μ c x l r y : Int) :
    kindPull n μ (c + x) (c + l) (c + r) (c + y) = kindPull n μ x l r y := by
  simp only [kindPull]; constructive_ring

/-- **The relative motion, uniform along the line.** Plain words: if every place holds the same pair (x, y), the gap
u = x − y between the kinds follows u' = (2 − 2μ)·u − u_before: a clock that ticks in place, with no neighbour
needed. Formally: the tick next = 2·now − before + pull on both kinds, subtracted. -/
theorem kind_uniform_gap (n μ X Xb Y Yb : Int) :
    (2 * X - Xb + kindPull n μ X X X Y) - (2 * Y - Yb + kindPull n μ Y Y Y X) =
      (2 - 2 * μ) * (X - Y) - (Xb - Yb) := by
  simp only [kindPull]; constructive_ring

/-- **The relative motion on the checkerboard.** Plain words: if the gap between kinds alternates in sign from place
to place, it follows u' = (2 − 4n − 2μ)·u − u_before. Formally: at a place holding (x, y), whose neighbours hold
(y, x) in the other order, the tick on x minus the tick on y. -/
theorem kind_checker_gap (n μ X Xb Y Yb : Int) :
    (2 * X - Xb + kindPull n μ X Y Y Y) - (2 * Y - Yb + kindPull n μ Y X X X) =
      (2 - 4 * n - 2 * μ) * (X - Y) - (Xb - Yb) := by
  simp only [kindPull]; constructive_ring

/-- **The window the floor leaves.** Plain words: the relative motion keeps a quantity with a floor, both uniform and
on the checkerboard, exactly when 0 ≤ μ ≤ 2 and 0 ≤ 2n + μ ≤ 2. Formally: from `keptQ_floor_iff` at c = 2 − 2μ and
c = 2 − 4n − 2μ. -/
theorem kind_floor_iff (n μ : Int) :
    ((∀ a b, 0 ≤ keptQ (2 - 2 * μ) a b) ∧ (∀ a b, 0 ≤ keptQ (2 - 4 * n - 2 * μ) a b)) ↔
      (0 ≤ μ ∧ μ ≤ 2 ∧ 0 ≤ 2 * n + μ ∧ 2 * n + μ ≤ 2) := by
  rw [keptQ_floor_iff, keptQ_floor_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith, by constructive_linarith⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨by constructive_linarith, by constructive_linarith⟩, ⟨by constructive_linarith, by constructive_linarith⟩⟩

/-- **At strength 1 the window is shut: no mass on whole numbers.** With the pull's strength at 1 (round 16), the
floor forces the spring between kinds to 0: light already uses the whole window. -/
theorem no_mass_at_strength_one (μ : Int)
    (h : (∀ a b, 0 ≤ keptQ (2 - 2 * μ) a b) ∧ (∀ a b, 0 ≤ keptQ (2 - 4 * 1 - 2 * μ) a b)) : μ = 0 := by
  have ⟨a, _, _, d⟩ := (kind_floor_iff 1 μ).1 h
  have hle : μ ≤ 0 := by constructive_linarith
  exact Int.le_antisymm hle a

/-- **With no pull along the line, a spring between kinds is a clock in place.** At μ = 1 the uniform gap from 1
runs 1, 0, −1, 0, 1: a turn every four ticks, at rest. -/
theorem kind_clock_in_place : gapSeq (2 - 2 * 1) 1 = 1 ∧ gapSeq (2 - 2 * 1) 2 = 0 ∧ gapSeq (2 - 2 * 1) 3 = -1 ∧
    gapSeq (2 - 2 * 1) 5 = 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide

end KindSpring

/-! ## R. Round 18: two ways to make room for a mass (Dec 19, 2026)

Round 17 found the floor's window shut at strength 1. Two ways to open it, each changing one assumption. First, a
turn at the corner: at strength 1 the wave is exactly two parts, one moving left and one moving right, a cell per
tick (`magic_step`); a mass is a turn that mixes the two parts each tick, so a part sometimes turns the corner. Second,
a finer tick: steps in time q times finer than in space. -/

section CornerTurn

/-- **One tick of the two parts with a turn at the corner.** Plain words: the left-moving part arrives from the right
neighbour and the right-moving part from the left neighbour, and at each place the pair is turned by (a, b): a
quarter of a turn is (0, 1), no turn is (1, 0). Formally: L'(i) = a·L(i+1) − b·R(i+1), R'(i) = b·L(i−1) + a·R(i−1),
the checkerboard step. -/
def cornerStep (a b : Int) (L R : Int → Int) : (Int → Int) × (Int → Int) :=
  (fun i => a * L (i + 1) - b * R (i + 1), fun i => b * L (i - 1) + a * R (i - 1))

/-- **A turn keeps the sum of squares.** Plain words: turning a pair (L, R) by (a, b) multiplies L² + R² by a² + b²,
so for a turn (a² + b² = 1) it is kept, and it can't go below zero: a floor for every turn, with no window. Formally:
(aL − bR)² + (bL + aR)² = (a² + b²)(L² + R²). -/
theorem cornerTurn_keeps (a b L R : Int) :
    (a * L - b * R) * (a * L - b * R) + (b * L + a * R) * (b * L + a * R) = (a * a + b * b) * (L * L + R * R) := by
  constructive_ring

/-- **The uniform part is a clock in place.** If both parts are the same all along the line, a tick only turns the
pair (L, R) by (a, b), wherever it is: a rate at rest, which is a rest energy. -/
theorem corner_uniform_turn (a b L R : Int) :
    (cornerStep a b (fun _ => L) (fun _ => R)).1 0 = a * L - b * R ∧
      (cornerStep a b (fun _ => L) (fun _ => R)).2 0 = b * L + a * R := ⟨rfl, rfl⟩

/-- **With no turn, the two parts are the strength-1 wave.** L moves left and R moves right, one cell per tick, and
their sum x = L + R obeys the strength-1 tick x' = l + r − x_before (`magic_step` in the other direction). -/
theorem noTurn_is_magic (L0 R0 : Int → Int) (i : Int) :
    let L1 := (cornerStep 1 0 L0 R0).1
    let R1 := (cornerStep 1 0 L0 R0).2
    let L2 := (cornerStep 1 0 L1 R1).1
    let R2 := (cornerStep 1 0 L1 R1).2
    L2 i + R2 i = (L1 (i + 1) + R1 (i + 1)) + (L1 (i - 1) + R1 (i - 1)) - (L0 i + R0 i) := by
  simp only [cornerStep]
  have e1 : i + 1 - 1 = i := by constructive_ring
  have e2 : i - 1 + 1 = i := by constructive_ring
  rw [e1, e2]
  constructive_ring

/-- A whole number other than 0 has square at least 1. -/
theorem one_le_sq_of_ne (a : Int) (h : a ≠ 0) : 1 ≤ a * a := by
  have key : ∀ c : Int, 1 ≤ c → 1 ≤ c * c := fun c hc => by
    have p := Int.mul_nonneg (show 0 ≤ c - 1 by constructive_linarith) (show 0 ≤ c by constructive_linarith)
    rw [show (c - 1) * c = c * c - c by constructive_ring] at p
    constructive_linarith
  match a, h with
  | 0, h => exact absurd rfl h
  | .ofNat (k + 1), _ =>
    have e : Int.ofNat (k + 1) = (k : Int) + 1 := Int.natCast_succ k
    rw [e]
    have := Int.natCast_nonneg k
    exact key _ (by constructive_linarith)
  | .negSucc k, _ =>
    rw [Int.negSucc_eq, show (-((k : Int) + 1)) * (-((k : Int) + 1)) = ((k : Int) + 1) * ((k : Int) + 1) by
      constructive_ring]
    have := Int.natCast_nonneg k
    exact key _ (by constructive_linarith)

/-- **On whole numbers a turn is none or a quarter.** a² + b² = 1 forces a = 0 or b = 0: no turn, a half turn, or a
quarter turn either way. -/
theorem whole_turn_cases (a b : Int) (h : a * a + b * b = 1) : a = 0 ∨ b = 0 :=
  match Int.decEq a 0, Int.decEq b 0 with
  | isTrue ha, _ => Or.inl ha
  | _, isTrue hb => Or.inr hb
  | isFalse ha, isFalse hb => by
    have p := one_le_sq_of_ne a ha
    have q := one_le_sq_of_ne b hb
    have r : 2 ≤ a * a + b * b := by constructive_linarith
    rw [h] at r
    exact absurd r (by decide)

/-- **A quarter turn freezes everything.** At (a, b) = (0, 1), two ticks bring every part back to its own place with
its sign flipped: nothing moves, so the mass is unbounded. -/
theorem quarter_turn_frozen (L0 R0 : Int → Int) (i : Int) :
    (cornerStep 0 1 (cornerStep 0 1 L0 R0).1 (cornerStep 0 1 L0 R0).2).1 i = -L0 i ∧
      (cornerStep 0 1 (cornerStep 0 1 L0 R0).1 (cornerStep 0 1 L0 R0).2).2 i = -R0 i := by
  simp only [cornerStep]
  have e1 : i + 1 - 1 = i := by constructive_ring
  have e2 : i - 1 + 1 = i := by constructive_ring
  rw [e1, e2]
  constructor <;> constructive_ring

/-- **Miss kept: a turn at the corner doesn't keep a shared shift.** Moving both parts' zero up by 1 and then taking a
quarter-turn tick gives −1 where the shifted tick gives +1: the turn needs the parts' zero to be a common turn, not a
common shift. -/
theorem cornerTurn_breaks_shift :
    (cornerStep 0 1 (fun _ => 0 + 1) (fun _ => 0 + 1)).1 0 ≠ (cornerStep 0 1 (fun _ => 0) (fun _ => 0)).1 0 + 1 := by
  decide

end CornerTurn

section FinerTick

/-- **The kept quantity with a finer tick.** With a tick q times finer, the gap's step is q²·(u' + u_before) = C·u;
the quantity D·(a² + b²) − C·a·b, with D = q², is the same every tick. -/
def scaledKept (D C a b : Int) : Int := D * (a * a + b * b) - C * a * b

theorem scaledKept_kept (D C u0 u1 u2 : Int) (h : D * (u2 + u0) = C * u1) :
    scaledKept D C u2 u1 = scaledKept D C u1 u0 := by
  simp only [scaledKept]
  have e1 : C * u2 * u1 = u2 * (C * u1) := by constructive_ring
  have e2 : C * u1 * u0 = u0 * (C * u1) := by constructive_ring
  rw [e1, e2, ← h]
  constructive_ring

/-- **Its floor: a window of width 4D.** The kept quantity never goes below zero exactly when −2D ≤ C ≤ 2D; the
pairs (1, 1) and (1, −1) find the edges, and 4·scaledKept = (2D − C)(a + b)² + (2D + C)(a − b)². -/
theorem scaledKept_floor_iff (D C : Int) : (∀ a b, 0 ≤ scaledKept D C a b) ↔ (-2 * D ≤ C ∧ C ≤ 2 * D) := by
  constructor
  · intro h
    have h1 := h 1 1
    have h2 := h 1 (-1)
    simp only [scaledKept] at h1 h2
    rw [show D * (1 * 1 + 1 * 1) - C * 1 * 1 = 2 * D - C by constructive_ring] at h1
    rw [show D * (1 * 1 + -1 * -1) - C * 1 * -1 = 2 * D + C by constructive_ring] at h2
    constructor <;> constructive_linarith
  · rintro ⟨lo, hi⟩ a b
    have s1 := OrderedFieldFacts.mul_self_nonneg (a + b)
    have s2 := OrderedFieldFacts.mul_self_nonneg (a - b)
    have p1 := Int.mul_nonneg (show 0 ≤ 2 * D - C by constructive_linarith) s1
    have p2 := Int.mul_nonneg (show 0 ≤ 2 * D + C by constructive_linarith) s2
    have e : 4 * scaledKept D C a b = (2 * D - C) * ((a + b) * (a + b)) + (2 * D + C) * ((a - b) * (a - b)) := by
      simp only [scaledKept]; constructive_ring
    constructive_linarith

/-- **The finer tick's window.** With a tick q times finer (D = q²), a pull of strength p/q² along the line and a kind
spring m/q², the uniform gap has C = 2q² − m and the checkerboard gap C = 2q² − 4p − m; both keep a floor exactly when
0 ≤ m ≤ 4q² and 0 ≤ 4p + m ≤ 4q². -/
theorem finer_tick_window (q2 p m : Int) :
    ((∀ a b, 0 ≤ scaledKept q2 (2 * q2 - m) a b) ∧ (∀ a b, 0 ≤ scaledKept q2 (2 * q2 - 4 * p - m) a b)) ↔
      (0 ≤ m ∧ m ≤ 4 * q2 ∧ 0 ≤ 4 * p + m ∧ 4 * p + m ≤ 4 * q2) := by
  rw [scaledKept_floor_iff, scaledKept_floor_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith, by constructive_linarith⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨by constructive_linarith, by constructive_linarith⟩, ⟨by constructive_linarith, by constructive_linarith⟩⟩

/-- **With light at one cell per tick, still no mass.** If the pull keeps light at one cell per tick at the finer
tick (p = q²), the floor forces the kind spring to 0 however fine the tick: a mass needs light slower than the grid. -/
theorem light_speed_one_no_mass (q2 m : Int)
    (h : (∀ a b, 0 ≤ scaledKept q2 (2 * q2 - m) a b) ∧ (∀ a b, 0 ≤ scaledKept q2 (2 * q2 - 4 * q2 - m) a b)) :
    m = 0 := by
  have ⟨a, _, _, d⟩ := (finer_tick_window q2 q2 m).1 h
  have hle : m ≤ 0 := by constructive_linarith
  exact Int.le_antisymm hle a

end FinerTick

/-! ## S. Round 19: three space directions (Dec 19, 2026)

Rounds 16 to 18 are on a line, where a cell has two neighbours. With d space directions a cell has 2d neighbours, and
on the checkerboard (cells alternating by the parity of their coordinates' sum) every neighbour holds the other value.
The pull of 2.11, n times the sum of the 2d differences, then moves the gap by c = 2 − 4dn, so the floor (axiom 3c)
asks 0 ≤ d·n ≤ 1: the leapfrog stability bound (the CFL condition) in d directions. -/

section Dims

/-- **The checkerboard gap with 2d neighbours.** Plain words: every one of a cell's 2d neighbours holds the other
value, so the pull is n·2d times the difference, and the gap follows gap' = (2 − 4dn)·gap − gap_before. -/
theorem checker_gap_dims (d n X Xb Y Yb : Int) :
    (2 * X - Xb + n * (2 * d) * (Y - X)) - (2 * Y - Yb + n * (2 * d) * (X - Y)) =
      (2 - 4 * (d * n)) * (X - Y) - (Xb - Yb) := by
  constructive_ring

/-- **The floor in d directions.** With a tick q times finer (D = q²) and a pull of strength p/q² per link, the
checkerboard gap has C = 2q² − 4·d·p, and the kept quantity has a floor exactly when 0 ≤ d·p ≤ q². On a line (d = 1,
q = 1) this is round 16's 0 ≤ n ≤ 1. -/
theorem dims_floor_iff (q2 d p : Int) :
    (∀ a b, 0 ≤ scaledKept q2 (2 * q2 - 4 * (d * p)) a b) ↔ (0 ≤ d * p ∧ d * p ≤ q2) := by
  rw [scaledKept_floor_iff]
  constructor
  · rintro ⟨lo, hi⟩; constructor <;> constructive_linarith
  · rintro ⟨lo, hi⟩; constructor <;> constructive_linarith

/-- **In three directions no whole-number pull passes.** With whole-number strengths (q = 1) and d = 3, the floor
forces the pull to 0: 0 ≤ 3p ≤ 1 leaves only p = 0. So axiom 3b (a pull that is not zero) and axiom 3c (the floor)
need fraction strengths in three directions. -/
theorem three_dims_whole_no_pull (p : Int) (h : ∀ a b, 0 ≤ scaledKept 1 (2 * 1 - 4 * (3 * p)) a b) : p = 0 := by
  have ⟨lo, hi⟩ := (dims_floor_iff 1 3 p).1 h
  have p0 : 0 ≤ p := by constructive_linarith
  match Int.decLe p 0 with
  | isTrue hp => exact Int.le_antisymm hp p0
  | isFalse hp =>
    have h0 : 0 < p := Int.lt_of_not_ge hp
    have h1 : (0 : Int) + 1 ≤ p := h0
    rw [Int.zero_add] at h1
    clear hp h0
    exact absurd hi (by intro h'; constructive_linarith)

/-- **The mass window in d directions.** With a kind spring m/q² (round 17) as well, the uniform gap has
C = 2q² − m and the checkerboard gap C = 2q² − 4·d·p − m; both keep a floor exactly when 0 ≤ m ≤ 4q² and
0 ≤ 4·d·p + m ≤ 4q². -/
theorem dims_mass_window (q2 d p m : Int) :
    ((∀ a b, 0 ≤ scaledKept q2 (2 * q2 - m) a b) ∧ (∀ a b, 0 ≤ scaledKept q2 (2 * q2 - 4 * (d * p) - m) a b)) ↔
      (0 ≤ m ∧ m ≤ 4 * q2 ∧ 0 ≤ 4 * (d * p) + m ∧ 4 * (d * p) + m ≤ 4 * q2) := by
  rw [scaledKept_floor_iff, scaledKept_floor_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith, by constructive_linarith⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨by constructive_linarith, by constructive_linarith⟩, ⟨by constructive_linarith, by constructive_linarith⟩⟩

/-- **Below the edge there is room for a mass.** In three directions with the pull at 1/4 per link (q = 2, p = 1,
under the edge 1/3), a kind spring of 4/4 = 1 keeps the floor: 12 + 4 ≤ 16. -/
theorem three_dims_room_for_mass :
    (∀ a b, 0 ≤ scaledKept 4 (2 * 4 - 4) a b) ∧ (∀ a b, 0 ≤ scaledKept 4 (2 * 4 - 4 * (3 * 1) - 4) a b) :=
  (dims_mass_window 4 3 1 4).2 (by decide)

end Dims

/-! ## T. Round 20: what could fix the strength (Dec 20, 2026)

The floor caps the pull's strength at 1/d per link (round 19) but doesn't pick it. Looking for a value the theory
already singles out: the edge d·n = 1 is special three ways, proved here, and it is the only one found. -/

section Edge

/-- **The edge is where the tick stops reading the cell itself.** With 2d neighbours and strength p/q² per link (a tick
q times finer), q²·next = (2q² − 2d·p)·now − q²·before + p·(sum of the neighbours); the coefficient of the cell's own
current value is zero exactly when d·p = q², the floor's edge. -/
theorem edge_reads_no_self (q2 d p : Int) : 2 * q2 - 2 * (d * p) = 0 ↔ d * p = q2 := by
  constructor
  · intro h; constructive_linarith
  · intro h; rw [h]; constructive_ring

/-- **At the edge the tick is a reflection through the neighbours' average.** With d·n = 1 the next value is twice the
neighbours' average less the value before: in d directions, d·next = (sum of the 2d neighbours) − d·before. On a line
(d = 1) this is round 2's magic step, next = l + r − before; the rule is the same in every dimension. -/
theorem edge_is_reflection (d X Xb S : Int) :
    d * (2 * X - Xb) + (S - 2 * d * X) = S - d * Xb := by
  constructive_ring

/-- **At the three-direction edge, waves along the diagonal are exact.** Any profile f of i + j + k − t solves the edge
tick 3·next = (sum of the six neighbours) − 3·before: the wave keeps its shape and moves one step of i + j + k per tick,
as round 2's magic step does on a line. -/
theorem diagonal_exact_three_dims (f : Int → Int) (i j k t : Int) :
    let x := fun (a b c s : Int) => f (a + b + c - s)
    3 * x i j k (t + 1) =
      (x (i + 1) j k t + x (i - 1) j k t + x i (j + 1) k t + x i (j - 1) k t + x i j (k + 1) t + x i j (k - 1) t) -
        3 * x i j k (t - 1) := by
  simp only
  have e1 : i + 1 + j + k - t = i + j + k - (t - 1) := by constructive_ring
  have e2 : i - 1 + j + k - t = i + j + k - (t + 1) := by constructive_ring
  have e3 : i + (j + 1) + k - t = i + j + k - (t - 1) := by constructive_ring
  have e4 : i + (j - 1) + k - t = i + j + k - (t + 1) := by constructive_ring
  have e5 : i + j + (k + 1) - t = i + j + k - (t - 1) := by constructive_ring
  have e6 : i + j + (k - 1) - t = i + j + k - (t + 1) := by constructive_ring
  rw [e1, e2, e3, e4, e5, e6]
  constructive_ring

/-- **Miss kept: the edge leaves no mass.** At d·p = q² the kind spring must be zero (`dims_mass_window` with the edge
put in): the one strength the theory singles out is the one with no room for a mass. -/
theorem edge_no_mass (q2 d p m : Int) (he : d * p = q2)
    (h : (∀ a b, 0 ≤ scaledKept q2 (2 * q2 - m) a b) ∧ (∀ a b, 0 ≤ scaledKept q2 (2 * q2 - 4 * (d * p) - m) a b)) :
    m = 0 := by
  have ⟨a, _, _, d'⟩ := (dims_mass_window q2 d p m).1 h
  rw [he] at d'
  have hle : m ≤ 0 := by constructive_linarith
  exact Int.le_antisymm hle a

end Edge

/-! ## U. Round 21: the corner turn in three directions (Dec 20, 2026)

On a line the corner turn mixes two parts (round 18), and the whole-number turns are none, a quarter or a half; a
quarter freezes everything. In three directions turns don't commute, and the number system that non-commuting,
grouped moves pick is the quaternions (core result C115): four parts per place. Their whole numbers, Hurwitz's
quaternions (coordinates all whole or all halves), hold one more kind of unit: (±1 ± i ± j ± k)/2, a sixth of a turn.
Written here with coordinates doubled, so everything stays whole: 2h = (1, 1, 1, 1). -/

section SixthTurn

/-- A quaternion with whole coordinates, as the repo's doubling builds it (`GainLose.dmul` at s = −1). -/
abbrev Quat := (Int × Int) × (Int × Int)

/-- Doubled Hurwitz unit: 2h = 1 + i + j + k. -/
def twoH : Quat := ((1, 1), (1, 1))

/-- **A quaternion turn keeps the size.** Plain words: multiplying the four parts at a place by a quaternion of size 1
keeps their sum of squares, so the floor holds for every such turn (no window), as in round 18. Formally:
|u·v|² = |u|²·|v|² (Euler's four-square identity, `GainLose.norm_mul` at s = −1). -/
theorem quaternion_turn_keeps (u v : Quat) :
    GainLose.dnorm (-1) (GainLose.dmul (-1) u v) = GainLose.dnorm (-1) u * GainLose.dnorm (-1) v :=
  GainLose.norm_mul (-1) u v

/-- **The Hurwitz unit has size 1.** |2h|² = 4, so |h| = 1. -/
theorem sixth_turn_unit_size : GainLose.dnorm (-1) twoH = 4 := by decide

/-- **Its cube is −1: a sixth of a turn.** (2h)³ = −8, so h³ = −1 and h⁶ = 1: h turns by 60°. Its real part is 1/2. -/
theorem sixth_turn_unit_cube :
    GainLose.dmul (-1) twoH (GainLose.dmul (-1) twoH twoH) = ((-8, 0), (0, 0)) := by decide

/-- **As a corner turn it is a clock at rest with period six.** Turning any four parts by h three times flips them:
(2h)·((2h)·((2h)·v)) = −8·v, so six ticks bring every value back. Unlike the quarter turn on a line
(`quarter_turn_frozen`), h² is not ±1, so the turn does not freeze the parts. -/
theorem sixth_turn_flips_in_three (v : Quat) :
    GainLose.dmul (-1) twoH (GainLose.dmul (-1) twoH (GainLose.dmul (-1) twoH v)) =
      ((-8 * v.1.1, -8 * v.1.2), (-8 * v.2.1, -8 * v.2.2)) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
  simp only [GainLose.dmul, GainLose.cmul, GainLose.cconj, twoH]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only <;> constructive_ring

/-- **Its square is not ±1.** (2h)² = −2 + 2i + 2j + 2k, so h² = (−1 + i + j + k)/2: not a sign, which is what lets
the parts move. -/
theorem sixth_turn_square_not_sign : GainLose.dmul (-1) twoH twoH ≠ ((4, 0), (0, 0)) ∧
    GainLose.dmul (-1) twoH twoH ≠ ((-4, 0), (0, 0)) := by decide

end SixthTurn

/-! ## V. Round 22: can a composite be much lighter than the grid? (Dec 20, 2026)

Round 21's sixth turn rests at the grid's own rate. Two ways a composite built from meetings could rest far slower:
compose whole turns (a near-cancellation of large rates), or spread the composite over many cells (confinement). -/

section SmallMass

/-- **A whole turn is no turn or at least a sixth.** Plain words: with whole coordinates (doubled, size 2), a turn
that moves anything has real part at most 1, so its angle is at least 60°: there is no small whole turn. Formally: if
a² + b² + c² + d² = 4 and (b, c, d) ≠ 0 then a ≤ 1, for every whole a, b, c, d (one argument, no cases on values). -/
theorem whole_turn_least_angle (a b c d : Int) (h : a * a + b * b + c * c + d * d = 4)
    (hmove : ¬ (b = 0 ∧ c = 0 ∧ d = 0)) : a ≤ 1 :=
  match Int.decLe a 1 with
  | isTrue ha => ha
  | isFalse ha => by
    have a2 : 2 ≤ a := Int.not_le.mp ha
    have p := Int.mul_le_mul_of_nonneg_left (show (4 : Int) ≤ a + 2 by clear h hmove ha; constructive_linarith)
      (show (0 : Int) ≤ a - 2 by clear h hmove ha; constructive_linarith)
    rw [show (a - 2) * 4 = 4 * a - 8 by constructive_ring,
      show (a - 2) * (a + 2) = a * a - 4 by constructive_ring] at p
    have zb := OrderedFieldFacts.mul_self_nonneg b
    have zc := OrderedFieldFacts.mul_self_nonneg c
    have zd := OrderedFieldFacts.mul_self_nonneg d
    have sq0 : ∀ x : Int, x * x ≤ 0 → x = 0 := fun x hx =>
      match Int.decEq x 0 with
      | isTrue hx0 => hx0
      | isFalse hx0 => by
        have q := one_le_sq_of_ne x hx0
        generalize x * x = X at q hx
        constructive_linarith
    generalize a * a = A at h p
    generalize hB : b * b = B at h zb
    generalize hC : c * c = C at h zc
    generalize hD : d * d = D at h zd
    have eb : B ≤ 0 := by clear hmove ha hB hC hD sq0; constructive_linarith
    have ec : C ≤ 0 := by clear hmove ha hB hC hD sq0; constructive_linarith
    have ed : D ≤ 0 := by clear hmove ha hB hC hD sq0; constructive_linarith
    rw [← hB] at eb; rw [← hC] at ec; rw [← hD] at ed
    exact absurd ⟨sq0 b eb, sq0 c ec, sq0 d ed⟩ hmove

/-- The 24 whole turns, doubled: the eight (±2, 0, 0, 0) in each place and the sixteen (±1, ±1, ±1, ±1). They are all
the whole points of size 2 (4 = 4 + 0 + 0 + 0 = 1 + 1 + 1 + 1). -/
def doubledWholeTurns : List Quat :=
  [((2, 0), (0, 0)), ((-2, 0), (0, 0)), ((0, 2), (0, 0)), ((0, -2), (0, 0)),
   ((0, 0), (2, 0)), ((0, 0), (-2, 0)), ((0, 0), (0, 2)), ((0, 0), (0, -2)),
   ((1, 1), (1, 1)), ((1, 1), (1, -1)), ((1, 1), (-1, 1)), ((1, 1), (-1, -1)),
   ((1, -1), (1, 1)), ((1, -1), (1, -1)), ((1, -1), (-1, 1)), ((1, -1), (-1, -1)),
   ((-1, 1), (1, 1)), ((-1, 1), (1, -1)), ((-1, 1), (-1, 1)), ((-1, 1), (-1, -1)),
   ((-1, -1), (1, 1)), ((-1, -1), (1, -1)), ((-1, -1), (-1, 1)), ((-1, -1), (-1, -1))]

/-- Halve each coordinate (used on a product of two doubled turns, which is doubled twice). -/
def halveQuat (v : Quat) : Quat := ((v.1.1 / 2, v.1.2 / 2), (v.2.1 / 2, v.2.2 / 2))

/-- Double each coordinate. -/
def doubleQuat (v : Quat) : Quat := ((2 * v.1.1, 2 * v.1.2), (2 * v.2.1, 2 * v.2.2))

/-- Is v in the list? (Written out with `decide` on equality, so the check stays free of choice.) -/
def quatIn (v : Quat) : List Quat → Bool
  | [] => false
  | x :: l => decide (x = v) || quatIn v l

/-- **Composites of whole turns stay whole turns.** Plain words: composing any two of the 24 whole turns gives one of
the 24 again (they form a group of 24, the binary tetrahedral group), so no chain of whole turns, however long, ever
makes a small one: by `whole_turn_least_angle` its rest rate is none or at least a sixth of a turn per tick. Formally:
for all p, q in the list, p·q is twice a member (checked over all 24 × 24 pairs). -/
theorem whole_turns_closed :
    doubledWholeTurns.all (fun p => doubledWholeTurns.all (fun q =>
      quatIn (halveQuat (GainLose.dmul (-1) p q)) doubledWholeTurns &&
        decide (doubleQuat (halveQuat (GainLose.dmul (-1) p q)) = GainLose.dmul (-1) p q))) = true := by decide

/-- A composite held between two walls at cells 0 and N: one shape moving right, its mirror moving left, flipped in
sign, so the two cancel at cell 0. -/
def boxWave (f : Int → Int) (i t : Int) : Int := f (i - t) - f (-i - t)

/-- **The box wave solves the tick at strength 1.** It is round 2's magic step with the left mover the mirror of the
right one (`magic_step` with g(s) = −f(−s)); nothing new is assumed about the tick. -/
theorem box_tick (f : Int → Int) (i t : Int) :
    2 * boxWave f i t - boxWave f i (t - 1) +
      ((boxWave f (i + 1) t - boxWave f i t) + (boxWave f (i - 1) t - boxWave f i t)) = boxWave f i (t + 1) := by
  have h := magic_step f (fun s => -f (-s)) i t
  simp only at h
  simp only [boxWave]
  rw [show -(i + 1 + t) = -(i + 1) - t by constructive_ring, show -(i + t) = -i - t by constructive_ring,
    show -(i + (t - 1)) = -i - (t - 1) by constructive_ring, show -(i - 1 + t) = -(i - 1) - t by constructive_ring,
    show -(i + (t + 1)) = -i - (t + 1) by constructive_ring] at h
  constructive_linarith

/-- **The left wall holds by itself.** Cell 0 is zero at every tick. -/
theorem box_left_wall (f : Int → Int) (t : Int) : boxWave f 0 t = 0 := by
  simp only [boxWave]
  rw [show -0 - t = 0 - t by constructive_ring]
  constructive_ring

/-- **The right wall holds when the shape flips every N cells.** If f(s + N) = −f(s), cell N is zero at every tick. -/
theorem box_right_wall (f : Int → Int) (N : Int) (hf : ∀ s, f (s + N) = -f s) (t : Int) : boxWave f N t = 0 := by
  simp only [boxWave]
  have h := hf (-N - t)
  rw [show -N - t + N = N - t - N - N + N + N - N by constructive_ring] at h
  have h2 := hf (N - t - N - N)
  have h3 := hf (N - t - N)
  rw [show N - t - N - N + N = N - t - N by constructive_ring] at h2
  rw [show N - t - N + N = N - t by constructive_ring] at h3
  rw [show -N - t = N - t - N - N by constructive_ring]
  constructive_linarith

/-- **A box of N cells is a clock at rest that flips every N ticks.** Plain words: the composite has no net motion
(equal shapes moving each way), and after N ticks every cell holds minus its value, so after 2N ticks it is back:
rest rate one turn per 2N ticks, falling as 1/N with the box's size. Its rest rate is set by its size, not by any
tuned number. Formally: boxWave f i (t + N) = −boxWave f i t whenever f(s + N) = −f(s). -/
theorem box_flips_in_N (f : Int → Int) (N : Int) (hf : ∀ s, f (s + N) = -f s) (i t : Int) :
    boxWave f i (t + N) = -boxWave f i t := by
  simp only [boxWave]
  have h1 := hf (i - (t + N))
  have h2 := hf (-i - (t + N))
  rw [show i - (t + N) + N = i - t by constructive_ring] at h1
  rw [show -i - (t + N) + N = -i - t by constructive_ring] at h2
  constructive_linarith

/-- **A box of three cells rests at the sixth turn's rate.** The two ways to make a rest clock meet at N = 3: the box
flips in 3 ticks (`box_flips_in_N`), as the sixth turn does (`sixth_turn_flips_in_three`). Here the 3-flipping shape
f(s) = (−1)^⌊s/3⌋ shows the box clock is not stopped: cell 1 moves. -/
theorem box_three_moves :
    boxWave (fun s => if (s / 3) % 2 = 0 then 1 else -1) 1 0 ≠ 0 := by decide

end SmallMass

/-! ## W. Round 23: what could hold the walls (Dec 20, 2026)

Round 22's box put its walls in by hand. Round 18 found that whole-number corner turns are none, a quarter or a half,
and set the quarter turn aside because it freezes a cell. Here the quarter turn is what holds a composite: a cell
with it is a mirror. -/

section Walls

/-- The corner-turn walk with a turn that can differ from cell to cell: each cell turns its own two parts, then the
left part moves one cell left and the right part one cell right. With the same turn everywhere it is round 18's
`cornerStep` (`wallStep_same`). -/
def wallStep (turn : Int → Int × Int) (L R : Int → Int) : (Int → Int) × (Int → Int) :=
  (fun i => (turn (i + 1)).1 * L (i + 1) - (turn (i + 1)).2 * R (i + 1),
   fun i => (turn (i - 1)).2 * L (i - 1) + (turn (i - 1)).1 * R (i - 1))

/-- With one turn everywhere the walk is round 18's corner turn. -/
theorem wallStep_same (a b : Int) (L R : Int → Int) : wallStep (fun _ => (a, b)) L R = cornerStep a b L R := rfl

/-- **A quarter turn is a mirror.** Plain words: a cell with the quarter turn sends what arrived moving right back to
the left (sign flipped) and what arrived moving left back to the right, so nothing passes it. Round 18's other whole
turns, none and a half, pass everything on (`whole_turn_cases`: a whole turn is one or the other). Formally: if
turn j = (0, 1), the left part leaving j is −R j and the right part leaving j is L j. -/
theorem quarter_turn_mirrors (turn : Int → Int × Int) (L R : Int → Int) (j : Int) (hj : turn j = (0, 1)) :
    (wallStep turn L R).1 (j - 1) = -R j ∧ (wallStep turn L R).2 (j + 1) = L j := by
  simp only [wallStep]
  rw [show j - 1 + 1 = j by constructive_ring, show j + 1 - 1 = j by constructive_ring, hj]
  dsimp only
  constructor <;> constructive_ring

/-- Everything lies in cells 0 to N, and nothing is arriving at the walls from outside (R 0 = L N = 0). -/
def Inside (N : Int) (L R : Int → Int) : Prop :=
  (∀ i, i < 0 → L i = 0 ∧ R i = 0) ∧ (∀ i, N < i → L i = 0 ∧ R i = 0) ∧ R 0 = 0 ∧ L N = 0

/-- **Two quarter-turn cells hold everything between them.** Plain words: put the quarter turn at cells 0 and N; whatever
turns the cells between them carry, a state inside stays inside, tick after tick. Formally: if turn 0 = turn N =
(0, 1) then `Inside N` is kept by `wallStep`. -/
theorem walls_hold (turn : Int → Int × Int) (N : Int) (h0 : turn 0 = (0, 1)) (hN : turn N = (0, 1))
    (L R : Int → Int) (h : Inside N L R) : Inside N (wallStep turn L R).1 (wallStep turn L R).2 := by
  obtain ⟨hlo, hhi, hR0, hLN⟩ := h
  simp only [Inside, wallStep]
  refine ⟨fun i hi => ⟨?_, ?_⟩, fun i hi => ⟨?_, ?_⟩, ?_, ?_⟩
  · rcases Int.lt_trichotomy (i + 1) 0 with h | h | h
    · rw [(hlo _ h).1, (hlo _ h).2]; constructive_ring
    · rw [h, h0, hR0]; dsimp only; constructive_ring
    · exact absurd h (by constructive_linarith)
  · have := hlo (i - 1) (by constructive_linarith); rw [this.1, this.2]; constructive_ring
  · have := hhi (i + 1) (by constructive_linarith); rw [this.1, this.2]; constructive_ring
  · rcases Int.lt_trichotomy N (i - 1) with h | h | h
    · rw [(hhi _ h).1, (hhi _ h).2]; constructive_ring
    · rw [← h, hN, hLN]; dsimp only; constructive_ring
    · exact absurd h (by constructive_linarith)
  · have := hlo (0 - 1) (by decide); rw [this.1, this.2]; constructive_ring
  · have := hhi (N + 1) (by constructive_linarith); rw [this.1, this.2]; constructive_ring

/-- The box's left movers: a shape f read along i + t on cells 0 to N − 1. -/
def wallBoxL (f : Int → Int) (N t i : Int) : Int := if 0 ≤ i ∧ i < N then f (i + t) else 0
/-- The box's right movers: the same shape read along t − i on cells 1 to N (the mirror image of the left movers). -/
def wallBoxR (f : Int → Int) (N t i : Int) : Int := if 0 < i ∧ i ≤ N then f (t - i) else 0

/-- Inside the box the left movers read f(i + t). -/
theorem wallBoxL_in (f : Int → Int) (N t i : Int) (h1 : 0 ≤ i) (h2 : i < N) : wallBoxL f N t i = f (i + t) := by
  simp only [wallBoxL]; rw [ite_eq_left ⟨h1, h2⟩]
/-- Outside cells 0 to N − 1 there are no left movers. -/
theorem wallBoxL_out (f : Int → Int) (N t i : Int) (h : i < 0 ∨ N ≤ i) : wallBoxL f N t i = 0 := by
  simp only [wallBoxL]
  rw [ite_eq_right (fun ⟨a, b⟩ => by rcases h with h | h <;> constructive_linarith)]
/-- Inside the box the right movers read f(t − i). -/
theorem wallBoxR_in (f : Int → Int) (N t i : Int) (h1 : 0 < i) (h2 : i ≤ N) : wallBoxR f N t i = f (t - i) := by
  simp only [wallBoxR]; rw [ite_eq_left ⟨h1, h2⟩]
/-- Outside cells 1 to N there are no right movers. -/
theorem wallBoxR_out (f : Int → Int) (N t i : Int) (h : i ≤ 0 ∨ N < i) : wallBoxR f N t i = 0 := by
  simp only [wallBoxR]
  rw [ite_eq_right (fun ⟨a, b⟩ => by rcases h with h | h <;> constructive_linarith)]

/-- **The box solves the walk.** Plain words: with quarter turns at cells 0 and N and no turn between, a shape that
flips every 2N steps, moving left and mirrored moving right, is carried exactly by the walk: the left movers bounce
off cell 0 into right movers and the right movers bounce off cell N into left movers. Formally: `wallStep` takes the
box state at tick t to the box state at tick t + 1, for every N ≥ 1. -/
theorem wall_box_step (turn : Int → Int × Int) (N : Int) (hN1 : 1 ≤ N) (h0 : turn 0 = (0, 1))
    (hN : turn N = (0, 1)) (hfree : ∀ i, 0 < i → i < N → turn i = (1, 0)) (f : Int → Int)
    (hf : ∀ s, f (s + 2 * N) = -f s) (t : Int) :
    wallStep turn (wallBoxL f N t) (wallBoxR f N t) = (wallBoxL f N (t + 1), wallBoxR f N (t + 1)) := by
  simp only [wallStep]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> dsimp only
  · rcases Int.lt_trichotomy (i + 1) 0 with h | h | h
    · rw [wallBoxL_out f N t _ (Or.inl h), wallBoxR_out f N t _ (Or.inl (by constructive_linarith)),
        wallBoxL_out f N (t + 1) _ (Or.inl (by constructive_linarith))]; constructive_ring
    · rw [h, h0, wallBoxR_out f N t 0 (Or.inl (by decide)),
        wallBoxL_out f N (t + 1) _ (Or.inl (by constructive_linarith))]; dsimp only; constructive_ring
    · rcases Int.lt_trichotomy (i + 1) N with g | g | g
      · rw [hfree _ h g, wallBoxL_in f N t _ (by constructive_linarith) g,
          wallBoxL_in f N (t + 1) _ (by constructive_linarith) (by constructive_linarith),
          show i + 1 + t = i + (t + 1) by constructive_ring]; dsimp only; constructive_ring
      · have e := hf (t - N)
        rw [show t - N + 2 * N = i + (t + 1) by rw [← g]; constructive_ring] at e
        rw [g, hN, wallBoxR_in f N t N (by constructive_linarith) (Int.le_refl N),
          wallBoxL_in f N (t + 1) i (by constructive_linarith) (by constructive_linarith), e]
        dsimp only; constructive_ring
      · rw [wallBoxL_out f N t _ (Or.inr (by constructive_linarith)), wallBoxR_out f N t _ (Or.inr g),
          wallBoxL_out f N (t + 1) _ (Or.inr (by constructive_linarith))]; constructive_ring
  · rcases Int.lt_trichotomy (i - 1) 0 with h | h | h
    · rw [wallBoxL_out f N t _ (Or.inl h), wallBoxR_out f N t _ (Or.inl (by constructive_linarith)),
        wallBoxR_out f N (t + 1) _ (Or.inl (by constructive_linarith))]; constructive_ring
    · rw [h, h0, wallBoxL_in f N t 0 (by decide) (by constructive_linarith),
        wallBoxR_in f N (t + 1) i (by constructive_linarith) (by constructive_linarith),
        show t + 1 - i = 0 + t by constructive_linarith]; dsimp only; constructive_ring
    · rcases Int.lt_trichotomy (i - 1) N with g | g | g
      · rw [hfree _ h g, wallBoxR_in f N t _ h (by constructive_linarith),
          wallBoxR_in f N (t + 1) _ (by constructive_linarith) (by constructive_linarith),
          show t - (i - 1) = t + 1 - i by constructive_ring]; dsimp only; constructive_ring
      · rw [g, hN, wallBoxL_out f N t N (Or.inr (Int.le_refl N)),
          wallBoxR_out f N (t + 1) i (Or.inr (by constructive_linarith))]; dsimp only; constructive_ring
      · rw [wallBoxL_out f N t _ (Or.inr (by constructive_linarith)), wallBoxR_out f N t _ (Or.inr g),
          wallBoxR_out f N (t + 1) _ (Or.inr (by constructive_linarith))]; constructive_ring

/-- **The box is a clock at rest that flips every 2N ticks.** Plain words: after 2N ticks every part holds minus its
value, so after 4N it is back: a rest rate of one turn per 4N ticks, falling as 1/N. Formally: the box state at
t + 2N is minus the state at t. -/
theorem wall_box_flips (f : Int → Int) (N : Int) (hf : ∀ s, f (s + 2 * N) = -f s) (t i : Int) :
    wallBoxL f N (t + 2 * N) i = -wallBoxL f N t i ∧ wallBoxR f N (t + 2 * N) i = -wallBoxR f N t i := by
  simp only [wallBoxL, wallBoxR]
  rw [show i + (t + 2 * N) = i + t + 2 * N by constructive_ring, hf,
    show t + 2 * N - i = t - i + 2 * N by constructive_ring, hf]
  constructor
  · split <;> constructive_ring
  · split <;> constructive_ring

/-- The box state lies inside its walls (so `walls_hold` applies to it). -/
theorem wall_box_inside (f : Int → Int) (N t : Int) : Inside N (wallBoxL f N t) (wallBoxR f N t) :=
  ⟨fun i h => ⟨wallBoxL_out f N t i (Or.inl h), wallBoxR_out f N t i (Or.inl (by constructive_linarith))⟩,
   fun i h => ⟨wallBoxL_out f N t i (Or.inr (by constructive_linarith)), wallBoxR_out f N t i (Or.inr h)⟩,
   wallBoxR_out f N t 0 (Or.inl (by decide)), wallBoxL_out f N t N (Or.inr (Int.le_refl N))⟩

end Walls

/-! ## X. Round 25: can walls hold themselves? (Dec 20, 2026)

Round 24 let each cell's turn follow the tick and the walls ran apart. Here: is there any wall the tick lets rest? -/

section SelfWalls

/-- A profile at rest under the tick with strength n: next = 2·now − before + n·(pull), with before = now = next. -/
def RestsUnder (n : Int) (x : Int → Int) : Prop :=
  ∀ i, 2 * x i - x i + n * ((x (i + 1) - x i) + (x (i - 1) - x i)) = x i

/-- **At rest means a straight ramp.** Plain words: under the tick the theory gives (a pull that is a meeting with the
neighbours, keeping own zero), a profile can stay still only if each cell is the average of its two neighbours, so the
profile is a straight line in the cell number. Formally: for strength n ≠ 0, a rest profile has
x(d) = x(0) + d·(x(1) − x(0)) for every d (from `secondDiff_line`). -/
theorem rest_is_ramp (n : Int) (hn : n ≠ 0) (x : Int → Int) (h : RestsUnder n x) (d : Int) :
    x d = x 0 + d * (x 1 - x 0) := by
  apply secondDiff_line x _ d
  intro c
  have hc := h c
  have z : n * ((x (c + 1) - x c) + (x (c - 1) - x c)) = 0 := by constructive_linarith
  match Int.mul_eq_zero.mp z with
  | Or.inl h0 => exact absurd h0 hn
  | Or.inr h1 => constructive_linarith

/-- **No wall can rest.** Plain words: a wall is a place where the turn changes between two flat stretches; a straight
line that is flat somewhere is flat everywhere, so no wall stays still under the tick: it has to move (round 24 saw
it split and run). Formally: a rest profile with x(−1) = x(0) has x(N) = x(0) for every N. A rest needs a term that
favours some values over others, and own zero (axiom 2) rules out such a term at a cell
(`onSite_spring_breaks_ownZero`); on whole numbers a term that repeats every whole turn count is a constant anyway
(`lone_rezero_const`). -/
theorem no_wall_at_rest (n : Int) (hn : n ≠ 0) (x : Int → Int) (h : RestsUnder n x)
    (hflat : x (-1) = x 0) (N : Int) (hN : x N ≠ x 0) : False := by
  have a := rest_is_ramp n hn x h (-1)
  have b := rest_is_ramp n hn x h N
  have s : x 1 - x 0 = 0 := by constructive_linarith
  rw [s] at b
  exact hN (by rw [b]; constructive_ring)

end SelfWalls

/-! ## Y. Round 27: tetrahedra, rederived (Dec 20, 2026)

Tetrahedra and octahedra fill space, and the tetrahedron's 12 turns are a known group (A4), used by hand in models
of the three particle families. Here both are rederived from the theory's own pieces: the cube split by linear
inequalities, and the turns from round 22's whole quaternions. -/

section Tetrahedra

/-- A quaternion's conjugate: the real part kept, the three turning parts negated. -/
def quatConj (v : Quat) : Quat := ((v.1.1, -v.1.2), (-v.2.1, -v.2.2))
/-- Four times each coordinate. -/
def quadQuat (v : Quat) : Quat := ((4 * v.1.1, 4 * v.1.2), (4 * v.2.1, 4 * v.2.2))
/-- A quarter of each coordinate (used on a turn by a doubled unit, which is four times the turned value). -/
def quarterQuat (v : Quat) : Quat := ((v.1.1 / 4, v.1.2 / 4), (v.2.1 / 4, v.2.2 / 4))
/-- Turning a pure quaternion v (a direction in space) by u: u·v·ū. With u a doubled unit this is four times the
turned direction. -/
def turnBy (u v : Quat) : Quat := GainLose.dmul (-1) (GainLose.dmul (-1) u v) (quatConj u)

/-- The four corners of a regular tetrahedron, as directions: (1, 1, 1), (1, −1, −1), (−1, 1, −1), (−1, −1, 1). They are
alternate corners of a cube. -/
def tetraCorners : List Quat := [((0, 1), (1, 1)), ((0, 1), (-1, -1)), ((0, -1), (1, -1)), ((0, -1), (-1, 1))]

/-- **The whole turns are the tetrahedron's turns.** Plain words: turning space by any of the 24 whole quaternion turns
(round 22) sends the corners of the tetrahedron to corners of the same tetrahedron. Since u and −u turn space alike,
the 24 give the 12 turns of a tetrahedron (the group called A4), with nothing chosen: whole numbers can't hold the
cube's quarter turns about an axis, which would need √2 (`whole_turn_least_angle`). Formally: for each doubled whole
turn u and each corner t, u·t·ū is four times a corner (checked over all 24 × 4 pairs). -/
theorem whole_turns_keep_tetrahedron :
    doubledWholeTurns.all (fun u => tetraCorners.all (fun t =>
      quatIn (quarterQuat (turnBy u t)) tetraCorners &&
        decide (quadQuat (quarterQuat (turnBy u t)) = turnBy u t))) = true := by decide

/-- **The sixth turn of round 21 is the tetrahedron's threefold turn.** Turning space by h = (1 + i + j + k)/2 sends
i to j, j to k and k to i: a third of a turn of space about the (1, 1, 1) axis, through a corner of the tetrahedron. -/
theorem sixth_turn_cycles_axes :
    turnBy twoH ((0, 1), (0, 0)) = ((0, 0), (4, 0)) ∧ turnBy twoH ((0, 0), (1, 0)) = ((0, 0), (0, 4)) ∧
      turnBy twoH ((0, 0), (0, 1)) = ((0, 4), (0, 0)) := by decide

/-- **A cube splits into one regular tetrahedron and four corners of octahedra.** Plain words: in a cube of side m with
corners at whole points, the region nearer than m (counting steps along the axes) to one of its four odd corners is
an eighth of an octahedron centred there; no point is strictly inside two of these, and what is left is the regular
tetrahedron on the four even corners (y₂ + y₃ ≥ y₁, y₁ + y₃ ≥ y₂, y₁ + y₂ ≥ y₃, y₁ + y₂ + y₃ ≤ 2m). Eight cubes
around an odd corner give a whole octahedron, so tetrahedra and octahedra fill space, two tetrahedra to each
octahedron. Formally: the four corner regions, written as their linear inequalities inside the cube, are pairwise
disjoint, for every m and every whole point. -/
theorem cube_splits (m y1 y2 y3 : Int) (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (h3 : 0 ≤ y3) (k1 : y1 ≤ m) (k2 : y2 ≤ m) (k3 : y3 ≤ m) :
    ¬ (y2 + y3 < y1 ∧ y1 + y3 < y2) ∧ ¬ (y2 + y3 < y1 ∧ y1 + y2 < y3) ∧ ¬ (y1 + y3 < y2 ∧ y1 + y2 < y3) ∧
    ¬ (y2 + y3 < y1 ∧ 2 * m < y1 + y2 + y3) ∧ ¬ (y1 + y3 < y2 ∧ 2 * m < y1 + y2 + y3) ∧
    ¬ (y1 + y2 < y3 ∧ 2 * m < y1 + y2 + y3) := by
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩ <;>
    constructive_linarith

end Tetrahedra

/-! ## Z. Round 28: turning between cells (Dec 20, 2026)

Round 27 left the triplets equal. Here the walk turns the value by a whole turn each time it passes into the next
cell: does that give the three members different masses? -/

section TurnBetween

/-- A walk that turns as it passes: every value moves one cell along and is turned by g on the way. -/
def hopTurn {α : Type} (g : α → α) (v : Int → α) : Int → α := fun n => g (v (n - 1))

/-- Apply a tick t times. -/
def repeatTick {β : Type} (f : β → β) : Nat → β → β
  | 0, x => x
  | k + 1, x => f (repeatTick f k x)

/-- **A turn at every hop is a common turn, not a mass.** Plain words: if every hop turns the value by the same g,
then after t ticks every cell holds its old value from t cells back turned by g^t, the same turn for every cell. That
is one turn of the whole state at once, which relabels the three members of a triplet alike in every cell; it can't
make one member heavier than another. Formally: repeating `hopTurn g` t times gives v(n − t) turned t times by g, for
any values and any turn. -/
theorem hopTurn_repeat {α : Type} (g : α → α) (v : Int → α) (t : Nat) (n : Int) :
    repeatTick (hopTurn g) t v n = repeatTick g t (v (n - t)) := by
  induction t generalizing n with
  | zero => simp only [repeatTick]; rw [show ((0 : Nat) : Int) = 0 from rfl, show n - 0 = n by constructive_ring]
  | succ t ih =>
    simp only [repeatTick, hopTurn]
    rw [ih (n - 1), show n - 1 - (t : Int) = n - ((t + 1 : Nat) : Int) by rw [Int.natCast_succ]; constructive_ring]

/-- c times each coordinate. -/
def scaleQuat (c : Int) (v : Quat) : Quat := ((c * v.1.1, c * v.1.2), (c * v.2.1, c * v.2.2))

/-- The three directions i, j and k. -/
def axesQuat : List Quat := [((0, 1), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1))]

/-- **Every whole turn has order two or three.** Plain words: as a turn of space, each of the 24 whole turns comes back
to where it started after two turns or after three (it is a half turn or a third of a turn, or none). Its phases on a
triplet are then 1 and a pair ω, ω̄ or −1, −1, a value and its mirror: at most two different rest rates, never three.
Formally: for each doubled whole turn u, turning the three axes by u twice gives 16 times each, or three times gives
64 times each (checked over all 24). -/
theorem whole_turns_order_two_or_three :
    doubledWholeTurns.all (fun u =>
      axesQuat.all (fun x => decide (turnBy u (turnBy u x) = scaleQuat 16 x)) ||
      axesQuat.all (fun x => decide (turnBy u (turnBy u (turnBy u x)) = scaleQuat 64 x))) = true := by decide

end TurnBetween

/-! ## AA. Round 29: the gap around an edge of tetrahedra (Dec 20, 2026)

Round 28 found that three different masses need a phase whole turns don't have. Regular tetrahedra alone don't fill
space: around an edge they always leave a gap. Here: that the gap never closes, proved in whole numbers. -/

section EdgeGap

/-- One more tetrahedron around an edge: multiply by the turn of its dihedral angle, written as 1 + 2√2·i (three
times the turn, whose cosine is 1/3). A pair (a, b) stands for a + b√2·i, so everything stays whole. -/
def dihedralStep (v : Int × Int) : Int × Int := (v.1 - 4 * v.2, 2 * v.1 + v.2)

/-- n tetrahedra around an edge: the dihedral turn taken n times, times 3ⁿ. -/
def dihedralPow : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => dihedralStep (dihedralPow n)

/-- After one or more tetrahedra, a + b is a multiple of 3 and b is not. Taking one more keeps both: the new sum is
3a − 3b, and the new b is 2(a + b) − b. -/
theorem dihedral_invariant (n : Nat) :
    3 ∣ (dihedralPow (n + 1)).1 + (dihedralPow (n + 1)).2 ∧ ¬ 3 ∣ (dihedralPow (n + 1)).2 := by
  induction n with
  | zero => exact ⟨⟨1, by decide⟩, by decide⟩
  | succ n ih =>
    obtain ⟨⟨c, hc⟩, hb⟩ := ih
    show 3 ∣ (dihedralStep (dihedralPow (n + 1))).1 + (dihedralStep (dihedralPow (n + 1))).2 ∧
      ¬ 3 ∣ (dihedralStep (dihedralPow (n + 1))).2
    generalize dihedralPow (n + 1) = v at hc hb ⊢
    simp only [dihedralStep]
    refine ⟨⟨v.1 - v.2, by constructive_linarith⟩, fun ⟨d, hd⟩ => hb ⟨2 * c - d, by constructive_linarith⟩⟩

/-- **No number of tetrahedra closes around an edge.** Plain words: put regular tetrahedra face to face around one
edge, as many as you like; their angles never add up to a whole number of half turns, so a gap or an overlap is always
left (five leave a gap of about 7.36°), and the leftover turn is never a whole turn. Formally: the dihedral turn taken
n + 1 times has a nonzero √2·i part, so it is never real, for every n. -/
theorem tetrahedra_never_close (n : Nat) : (dihedralPow (n + 1)).2 ≠ 0 := by
  intro h
  have := (dihedral_invariant n).2
  rw [h] at this
  exact this ⟨0, rfl⟩

end EdgeGap

/-! ## AB. Round 30: colour's eight and a finer grain (Dec 20, 2026)

Colour's group, SU(3), has eight small turns (one per gluon); it is continuous. Here: whole turns of a three-part
value are finite, while a single fraction turn never repeats, so small turns need a grain finer than the whole
numbers. The count of eight is checked exactly in `gluons.py` on the page. -/

section ColourGrain

/-- **Whole turns of a three-part value are only reorderings.** Plain words: a turn of three parts with whole numbers
has rows of size 1, and a whole row of size 1 has a single ±1 in it; so every whole turn just swaps the three parts and
flips signs (finitely many), and none is a small turn. Formally: a² + b² + c² = 1 on whole numbers leaves two of the
three zero. -/
theorem whole_three_part_turn (a b c : Int) (h : a * a + b * b + c * c = 1) :
    (b = 0 ∧ c = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0) :=
  match Int.decEq a 0, Int.decEq b 0, Int.decEq c 0 with
  | _, isTrue hb, isTrue hc => Or.inl ⟨hb, hc⟩
  | isTrue ha, _, isTrue hc => Or.inr (Or.inl ⟨ha, hc⟩)
  | isTrue ha, isTrue hb, _ => Or.inr (Or.inr ⟨ha, hb⟩)
  | isFalse ha, isFalse hb, _ => by
    have p := one_le_sq_of_ne a ha; have q := one_le_sq_of_ne b hb
    have r := OrderedFieldFacts.mul_self_nonneg c
    generalize a * a = A at h p; generalize b * b = B at h q; generalize c * c = C at h r
    exact absurd h (by intro e; constructive_linarith)
  | isFalse ha, _, isFalse hc => by
    have p := one_le_sq_of_ne a ha; have q := one_le_sq_of_ne c hc
    have r := OrderedFieldFacts.mul_self_nonneg b
    generalize a * a = A at h p; generalize c * c = C at h q; generalize b * b = B at h r
    exact absurd h (by intro e; constructive_linarith)
  | _, isFalse hb, isFalse hc => by
    have p := one_le_sq_of_ne b hb; have q := one_le_sq_of_ne c hc
    have r := OrderedFieldFacts.mul_self_nonneg a
    generalize b * b = B at h p; generalize c * c = C at h q; generalize a * a = A at h r
    exact absurd h (by intro e; constructive_linarith)

/-- The fraction turn (3 + 4i)/5, a turn whose cosine is 3/5, kept whole by working with 5ⁿ times it: (a, b) for
a + bi goes to (3a − 4b, 4a + 3b). -/
def fifthStep (v : Int × Int) : Int × Int := (3 * v.1 - 4 * v.2, 4 * v.1 + 3 * v.2)

/-- The fraction turn taken n times, times 5ⁿ. -/
def fifthPow : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => fifthStep (fifthPow n)

/-- After one or more steps, a − 2b is a multiple of 5 and b is 4 more than a multiple of 5; one more step keeps both. -/
theorem fifth_invariant (n : Nat) :
    5 ∣ (fifthPow (n + 1)).1 - 2 * (fifthPow (n + 1)).2 ∧ 5 ∣ (fifthPow (n + 1)).2 - 4 := by
  induction n with
  | zero => exact ⟨⟨-1, by decide⟩, ⟨0, by decide⟩⟩
  | succ n ih =>
    obtain ⟨⟨c, hc⟩, ⟨e, he⟩⟩ := ih
    show 5 ∣ (fifthStep (fifthPow (n + 1))).1 - 2 * (fifthStep (fifthPow (n + 1))).2 ∧
      5 ∣ (fifthStep (fifthPow (n + 1))).2 - 4
    generalize fifthPow (n + 1) = v at hc he ⊢
    simp only [fifthStep]
    exact ⟨⟨-v.1 - 2 * v.2, by constructive_linarith⟩, ⟨4 * c + 11 * e + 8, by constructive_linarith⟩⟩

/-- **A fraction turn never comes back.** Plain words: turning by (3 + 4i)/5 again and again never lands on a whole
half turn, so it never repeats, and its steps keep reaching new angles: one fraction turn gives turns as fine as you
like, which whole turns never do. Formally: its n + 1 powers always have a nonzero turning part. -/
theorem fraction_turn_never_repeats (n : Nat) : (fifthPow (n + 1)).2 ≠ 0 := by
  intro h
  obtain ⟨e, he⟩ := (fifth_invariant n).2
  rw [h] at he
  have : (5 : Int) ∣ -4 := ⟨e, by constructive_linarith⟩
  exact absurd this (by decide)

end ColourGrain

/-! ## AC. Round 31: the first fraction grains (Dec 20, 2026)

Round 30 found that colour's eight need a grain finer than whole turns. Here the grain is not chosen: allowing
denominators 2, 3, 4, 5 in turn, the first new turns appear with thirds for four parts and with fifths for two. -/

section FirstGrains

/-- a + b·(i + j): the pairs of round 29, placed in the quaternions. (i + j)² = −2, so i + j plays the part of √2·i. -/
def embedW (v : Int × Int) : Quat := ((v.1, v.2), (v.2, 0))

/-- The first quaternion turn with thirds: 1 + 2i + 2j, of size 3 (`third_grain_turn_size`), so (1 + 2i + 2j)/3 is a
turn of size 1 that is not a whole turn. -/
def thirdGrainTurn : Quat := ((1, 2), (2, 0))

/-- **The first fraction grain of four parts is the tetrahedron's dihedral turn.** Plain words: the first new turn
when quaternions may have thirds, (1 + 2i + 2j)/3, multiplies like round 29's turn by the tetrahedron's dihedral
angle (cosine 1/3). So, by `tetrahedra_never_close`, its powers never repeat: the finer grain brings in, by itself,
the same angle that tetrahedra leave as a gap. Formally: multiplying a + b(i + j) by 1 + 2i + 2j gives
(a − 4b) + (2a + b)(i + j), round 29's `dihedralStep`. -/
theorem third_grain_turn_is_dihedral (v : Int × Int) :
    GainLose.dmul (-1) (embedW v) thirdGrainTurn = embedW (dihedralStep v) := by
  obtain ⟨a, b⟩ := v
  simp only [GainLose.dmul, GainLose.cmul, GainLose.cconj, embedW, thirdGrainTurn, dihedralStep]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only <;> constructive_ring

/-- 1 + 2i + 2j has size 3: 1 + 4 + 4 = 9. -/
theorem third_grain_turn_size : GainLose.dnorm (-1) thirdGrainTurn = 9 := by decide

/-- Whole numbers from −4 to 4. -/
def smallTwoPartRange : List Int := [-4, -3, -2, -1, 0, 1, 2, 3, 4]

/-- **Two parts: no new turns before fifths.** With halves, thirds or quarters, every turn of two parts of size 1 is
still a whole one (a·b = 0); the first new turns come with fifths, (3 + 4i)/5 (round 30). Formally: a² + b² = n² for
n = 2, 3, 4 and whole a, b leaves a·b = 0 (checked over every a, b from −4 to 4). -/
theorem two_part_grains_below_five_whole :
    [2, 3, 4].all (fun n => smallTwoPartRange.all (fun a => smallTwoPartRange.all (fun b =>
      !(decide (a * a + b * b = n * n)) || decide (a * b = 0)))) = true := by decide

end FirstGrains

/-! ## AD. Round 32: the octonion fabric (Dec 20, 2026)

Cells are whole-number octonions, built by the repo's own doubling (`Doubling.oc`). One imaginary unit, e7, is picked;
the three results below are what that pick gives. Counting the symmetries (14 in all, 8 fixing e7) is exact linear
algebra and lives in the page's `octonions.py`. -/

section OctonionFabric

/-- Whole-number octonions, as the repo's doubling builds them. -/
abbrev WholeOctonion := ((Int × Int) × (Int × Int)) × ((Int × Int) × (Int × Int))

/-- The unit e_k (k = 0 is 1, k = 1..7 the imaginary units, in the doubling's order). -/
def octUnit (k : Nat) : WholeOctonion :=
  (((if k = 0 then 1 else 0, if k = 1 then 1 else 0), (if k = 2 then 1 else 0, if k = 3 then 1 else 0)),
   ((if k = 4 then 1 else 0, if k = 5 then 1 else 0), (if k = 6 then 1 else 0, if k = 7 then 1 else 0)))

/-- Minus an octonion, part by part. -/
def octNeg (x : WholeOctonion) : WholeOctonion :=
  (((-x.1.1.1, -x.1.1.2), (-x.1.2.1, -x.1.2.2)), ((-x.2.1.1, -x.2.1.2), (-x.2.2.1, -x.2.2.2)))

/-- Octonion product. -/
def octMul (x y : WholeOctonion) : WholeOctonion := (Doubling.oc Int).mul x y

/-- **One unit makes every cell complex.** Plain words: multiplying twice by e7 turns every unit to its negative, so
e7 acts on the whole octonion as i acts on the complex plane. Formally: e7(e7 e_k) = −e_k for k = 0..7. -/
theorem one_unit_makes_complex :
    [0, 1, 2, 3, 4, 5, 6, 7].all (fun k =>
      decide (octMul (octUnit 7) (octMul (octUnit 7) (octUnit k)) = octNeg (octUnit k))) = true := by
  decide

/-- **One unit splits the rest into three complex parts.** Plain words: e7 sends e1 to ±e6, e2 to ±e5, e3 to ±e4, so the
six other units fall into three pairs, each a copy of the complex plane: a triplet. Formally: e7·e_k = ±e_(7−k)
for k = 1..6. -/
theorem one_unit_pairs_the_rest :
    [1, 2, 3, 4, 5, 6].all (fun k =>
      decide (octMul (octUnit 7) (octUnit k) = octUnit (7 - k)) ||
      decide (octMul (octUnit 7) (octUnit k) = octNeg (octUnit (7 - k)))) = true := by
  decide

/-- **The leftover of regrouping is a handedness along the picked unit.** Plain words: (e1 e2) e4 and e1 (e2 e4)
differ by 2·e7, and swapping e1 and e2 flips the difference, so regrouping leaves a signed leftover pointing along
the one unit. Formally: (e1e2)e4 = e7 and e1(e2e4) = −e7; with e1, e2 swapped the two signs swap. -/
theorem octonion_leftover_flips :
    octMul (octMul (octUnit 1) (octUnit 2)) (octUnit 4) = octUnit 7 ∧
    octMul (octUnit 1) (octMul (octUnit 2) (octUnit 4)) = octNeg (octUnit 7) ∧
    octMul (octMul (octUnit 2) (octUnit 1)) (octUnit 4) = octNeg (octUnit 7) ∧
    octMul (octUnit 2) (octMul (octUnit 1) (octUnit 4)) = octUnit 7 := by decide

end OctonionFabric

/-! ## AE. Round 33: triality (Dec 20, 2026)

The octonion product gives one number from three octonions, Re((xy)z). The two results below are what make its three
slots interchangeable: cycling them changes nothing, and regrouping changes nothing. The counts that follow from this
(28 turns of the three slots, 14 left alone by cycling, 8 keeping e7, and 3 mass maps) live in the page's
`triality.py`. -/

section Triality

/-- The real part of a whole-number octonion. -/
def octRe (x : WholeOctonion) : Int := x.1.1.1

/-- The three-slot form on units: Re((e_i e_j) e_k). -/
def tripleForm (i j k : Nat) : Int := octRe (octMul (octMul (octUnit i) (octUnit j)) (octUnit k))

/-- **The three slots can be cycled.** Plain words: reading one number from three octonions, Re((xy)z), gives the same
answer when the three are passed round in a circle, so no slot is first. Formally: Re((e_i e_j) e_k) =
Re((e_j e_k) e_i) for all units. -/
theorem triple_form_cycles :
    (List.range 8).all (fun i => (List.range 8).all (fun j => (List.range 8).all (fun k =>
      decide (tripleForm i j k = tripleForm j k i)))) = true := by decide

/-- **Regrouping leaves no real part.** Plain words: the leftover of regrouping (round 32) points along an imaginary
unit, never along 1, so the three-slot form doesn't depend on grouping. Formally: Re((e_i e_j) e_k) =
Re(e_i (e_j e_k)) for all units. -/
theorem regrouping_leftover_has_no_real_part :
    (List.range 8).all (fun i => (List.range 8).all (fun j => (List.range 8).all (fun k =>
      decide (tripleForm i j k = octRe (octMul (octUnit i) (octMul (octUnit j) (octUnit k))))))) = true := by decide

end Triality

/-! ## AF. Round 34: the hop between generations as a meeting (Dec 20, 2026)

The three generations of round 33 as a ring of three cells, pulled as the theory reads a pull: a meeting of each cell
with its two neighbours at strength 1, the table L = 2 − e^(iφ)P − e^(−iφ)P². Its trace is 3·2 and the sum of its
entries' squares is 3·2² + 6·1², so Koide's quotient, (sum of squares of the levels) over (sum of the levels)², is fixed
without the levels themselves. The levels and rest rates are in the page's `generation_ring.py`. -/

section GenerationRing

/-- **Koide's relation is a size rule on the hop.** Plain words: for a table that stays c on each generation and hops
with size² n to each other one, Koide's 2/3 holds exactly when c² = 2n. Formally: with trace 3c and sum of squares
3c² + 6n, (3c² + 6n)/(3c)² = 2/3 if and only if c² = 2n. -/
theorem koide_iff_hop_size (c n : Int) :
    3 * (3 * (c * c) + 6 * n) = 2 * (9 * (c * c)) ↔ c * c = 2 * n := by
  generalize c * c = C
  constructor
  · intro h; constructive_linarith
  · intro h; subst h; constructive_ring

/-- **The neighbour meeting fixes Koide's quotient at 1/2.** Plain words: a meeting with two neighbours at strength 1
stays 2 and hops 1, so the quotient is 18/36 at every phase, not 2/3. Formally: 2·(3·2² + 6·1) = 9·2², and 2² ≠ 2·1. -/
theorem neighbour_meeting_gives_half :
    2 * (3 * (2 * 2) + 6 * 1) = (9 * (2 * 2) : Int) ∧ ¬ ((2 : Int) * 2 = 2 * 1) := by decide

/-- **Rest rates keep the heaviest within three times the middle.** Plain words: under the tick the ring's three rest
rates are the angles φ, 120° − φ and 120° + φ (φ between 0° and 60°), so the heaviest is at most three times the
middle; the tau is 16.8 times the muon. Formally: 0 ≤ φ ≤ 60 gives 120 + φ ≤ 3(120 − φ). -/
theorem rest_rate_ratio_at_most_three (φ : Int) (h0 : 0 ≤ φ) (h1 : φ ≤ 60) :
    120 + φ ≤ 3 * (120 - φ) := by
  constructive_linarith

end GenerationRing

/-! ## AG. Round 35: the right angle (Dec 20, 2026)

Generations carry tetrahedral turns (round 27's whole turns of order three), one axis each. The hop from one
generation to another is read as both orders of the two turns added, ab̄ + b̄a, which is twice their symmetric (Jordan)
product; the stay is the same rule with a turn and itself. Coordinates are doubled, as in round 22, so every turn is
whole: a doubled turn has size² 4 and a product of two has size² 16. -/

section RightAngle

/-- The eight tetrahedral turns of order three, (−1 ± i ± j ± k)/2, doubled. -/
def doubledThirdTurns : List Quat :=
  [((-1, 1), (1, 1)), ((-1, 1), (1, -1)), ((-1, 1), (-1, 1)), ((-1, 1), (-1, -1)),
   ((-1, -1), (1, 1)), ((-1, -1), (1, -1)), ((-1, -1), (-1, 1)), ((-1, -1), (-1, -1))]

/-- Quaternion sum. -/
def quatAdd (x y : Quat) : Quat := ((x.1.1 + y.1.1, x.1.2 + y.1.2), (x.2.1 + y.2.1, x.2.2 + y.2.2))

/-- Two turns about the same axis (the same three-part direction, up to sign). -/
def sameAxis (x y : Quat) : Bool :=
  decide ((x.1.2, x.2.1, x.2.2) = (y.1.2, y.2.1, y.2.2)) ||
  decide ((x.1.2, x.2.1, x.2.2) = (-y.1.2, -y.2.1, -y.2.2))

/-- Both orders added: xy + yx, twice the symmetric (Jordan) product. -/
def bothOrders (x y : Quat) : Quat := quatAdd (GainLose.dmul (-1) x y) (GainLose.dmul (-1) y x)

/-- **Different tetrahedral turns meet at right angles.** Plain words: take two tetrahedral turns about different axes;
going by one then the other, and the other way round, gives two routes at right angles, so their sum has size √2,
never 0 or 2. Formally: on the doubled turns, |ab̄ + b̄a|² = 32 = 16·2 whenever a and b have different axes. -/
theorem tetrahedral_turns_meet_at_right_angles :
    doubledThirdTurns.all (fun a => doubledThirdTurns.all (fun b =>
      sameAxis a b || decide (GainLose.dnorm (-1) (bothOrders a (quatConj b)) = 32))) = true := by decide

/-- **A turn with itself stays 2.** Plain words: the same rule applied to a turn and itself gives aā + āa = 2: the stay.
Formally: on the doubled turns, aā + āa = 8 = 4·2. -/
theorem tetrahedral_turn_stays_two :
    doubledThirdTurns.all (fun a => decide (bothOrders a (quatConj a) = ((8, 0), (0, 0)))) = true := by decide

/-- **So Koide's quotient is 2/3.** With stay 2 and hops of size² 2, `koide_iff_hop_size` holds: 2² = 2·2. -/
theorem tetrahedral_hop_gives_koide : 3 * (3 * (2 * 2) + 6 * 2) = (2 * (9 * (2 * 2)) : Int) := by decide

end RightAngle

/-! ## AH. Round 36: the sedenion level (Dec 20, 2026)

Sedenions are the next doubling of the octonions, (Doubling.se), read here as a possible deeper level, not a
replacement. Their symmetries are counted in the page's `sedenions.py`: the same 14 small ones as the octonions, plus
six whole symmetries (a three-fold turn and three mirrors) that turn the plane of each unit and its new partner. -/

section SedenionLevel

/-- The zero octonion. -/
def octZero : WholeOctonion := (((0, 0), (0, 0)), ((0, 0), (0, 0)))

/-- The sedenion unit e_k: e_0..e_7 are the octonions', e_8..e_15 their doubled partners. -/
def sedUnit (k : Nat) : WholeOctonion × WholeOctonion :=
  if k < 8 then (octUnit k, octZero) else (octZero, octUnit (k - 8))

/-- Sedenion product. -/
def sedMul (x y : WholeOctonion × WholeOctonion) : WholeOctonion × WholeOctonion := (Doubling.se Int).mul x y

/-- **Doubling gives each octonion unit a partner.** Plain words: multiplying an imaginary octonion unit by the new unit
e8 gives its partner, so each of the seven directions becomes a plane, (e_i, e_(i+8)). Formally: e_i e8 = e_(i+8) for
i = 1..7. -/
theorem sedenion_doubles_each_unit :
    [1, 2, 3, 4, 5, 6, 7].all (fun i => decide (sedMul (sedUnit i) (sedUnit 8) = sedUnit (i + 8))) = true := by
  decide

/-- Two-part turns of a plane with entries −1, 0, 1 that keep sizes (rows of size 1 at right angles); a whole-number
turn that keeps sizes has no other entries, since p² + q² = 1. -/
def smallTurns : List (CircleOp.TwoByTwoMatrix Int) :=
  (([-1, 0, 1].flatMap fun p => [-1, 0, 1].flatMap fun q => [-1, 0, 1].flatMap fun r =>
    [-1, 0, 1].map fun s => ⟨p, q, r, s⟩)).filter fun m =>
      decide (m.topLeft * m.topLeft + m.topRight * m.topRight = 1) &&
      decide (m.bottomLeft * m.bottomLeft + m.bottomRight * m.bottomRight = 1) &&
      decide (m.topLeft * m.bottomLeft + m.topRight * m.bottomRight = 0)

/-- **No whole-number three-fold turn of a plane.** Plain words: the sedenions' three-fold symmetry turns each plane
(e_i, e_(i+8)) by a third of a turn; on square whole-number coordinates the only size-keeping turn whose cube is
nothing is nothing itself, so that symmetry needs √3 (the hexagon's grain of round 26). Formally: among the
size-keeping 2 × 2 whole tables, m³ = 1 only for m = 1. -/
theorem no_whole_three_fold_turn_of_a_plane :
    smallTurns.all (fun m => !(decide (m.mul (m.mul m) = .one)) || decide (m = .one)) = true := by
  decide

end SedenionLevel

/-! ## AI. Round 37: both orders from axiom 1 (Dec 20, 2026)

Axiom 1c's pair pick takes one item from each collection. For values that don't commute, the product ab depends on
order, but a one-from-each pick has no first. Three things the pair term keeps from axiom 1 force it to be half of both
orders added, the symmetric (Jordan) product. -/

section BothOrdersFromAxiomOne

/-- Squaring a sum of quaternions: (a + b)² = a² + (ab + ba) + b². -/
theorem quat_square_of_sum (a b : Quat) :
    GainLose.dmul (-1) (quatAdd a b) (quatAdd a b) =
      quatAdd (quatAdd (GainLose.dmul (-1) a a) (bothOrders a b)) (GainLose.dmul (-1) b b) := by
  obtain ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ := a
  obtain ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩ := b
  simp only [GainLose.dmul, GainLose.cmul, GainLose.cconj, quatAdd, bothOrders]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only <;> constructive_ring

/-- **The pair term is both orders added.** Plain words: suppose the pair part of a meeting (a) adds up when a
collection is split in two, as picks from a union do (axiom 1b's side picks inside a collection), (b) has no first,
since a one-from-each pick is one item from each (axiom 1c), and (c) gives a value's own square when the value meets
itself, where order can't matter. Then twice the pair term is ab + ba: the reading round 35 picked is forced.
Formally: for f additive in its first input, symmetric, with f(a, a) = a², f(a, b) + f(a, b) = ab + ba. -/
theorem pair_term_is_both_orders (f : Quat → Quat → Quat)
    (hadd : ∀ a a' b, f (quatAdd a a') b = quatAdd (f a b) (f a' b))
    (hsym : ∀ a b, f a b = f b a)
    (hself : ∀ a, f a a = GainLose.dmul (-1) a a) (a b : Quat) :
    quatAdd (f a b) (f a b) = bothOrders a b := by
  have h := hself (quatAdd a b)
  rw [hadd, hsym a (quatAdd a b), hsym b (quatAdd a b), hadd, hadd, hself a, hself b, hsym b a,
    quat_square_of_sum] at h
  revert h
  generalize f a b = x
  generalize GainLose.dmul (-1) a a = p
  generalize GainLose.dmul (-1) b b = q
  generalize bothOrders a b = r
  obtain ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩ := x
  obtain ⟨⟨p0, p1⟩, ⟨p2, p3⟩⟩ := p
  obtain ⟨⟨q0, q1⟩, ⟨q2, q3⟩⟩ := q
  obtain ⟨⟨r0, r1⟩, ⟨r2, r3⟩⟩ := r
  simp only [quatAdd, Prod.mk.injEq]
  intro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> constructive_linarith

end BothOrdersFromAxiomOne

/-! ## AJ. Round 38: a different centre around the sedenion zeros (Dec 20, 2026)

In the lift, a meeting at dial k is (1 + ka)(1 + kb), so the dial sets where the product's zero sits: at the wall
−1/k. A sedenion meeting at dial k loses information only when 1 + ka is a zero divisor, and zero divisors are pure
imaginary (`Doubling.se_zero_divisor_imaginary`), so only values with real part −1/k are caught. Changing the dial
moves the centre; two dials read together lose nothing. -/

section DifferentCentre

open Doubling in
/-- −1 + e1 + e10: real part −1, imaginary part the repo's zero divisor e1 + e10 (`Doubling.se_zero_divisor`). -/
def zeroViewA : Sed Int := (((((-1, 1), (0, 0)), ((0, 0), (0, 0)))), oe2)

open Doubling in
/-- e4 − e15, the partner of e1 + e10. -/
def zeroViewY : Sed Int := (oe4, oe15)

open Doubling in
/-- **At dial 1 the meeting loses its second value.** Plain words: meeting −1 + e1 + e10 with nothing, or with
e4 − e15, gives the same result at dial 1, so the second value can't be read back. Formally: a ∘₁ 0 = a ∘₁ y. -/
theorem dial_one_loses : circ (se Int) 1 zeroViewA (se Int).zero = circ (se Int) 1 zeroViewA zeroViewY := by decide

open Doubling in
/-- **At dial −1 the same pair keeps it.** Plain words: moving the centre to the other side, the same two meetings
differ, so the second value can be read back. Formally: a ∘₋₁ 0 ≠ a ∘₋₁ y. -/
theorem dial_minus_one_keeps : circ (se Int) (-1) zeroViewA (se Int).zero ≠ circ (se Int) (-1) zeroViewA zeroViewY := by
  decide

open Doubling in
/-- **Two dials give the side picks.** Plain words: the same two sedenions met at two dials k₁ and k₂ give, by whole-
number arithmetic, (k₂ − k₁) times a + b, so the pair term, the only part that can lose anything, drops out.
Formally: k₂(a ∘_k₁ b) − k₁(a ∘_k₂ b) = (k₂ − k₁)(a + b). -/
theorem two_dials_give_side_picks (k₁ k₂ : Int) (a b : Sed Int) :
    (se Int).sub ((se Int).smul k₂ (circ (se Int) k₁ a b)) ((se Int).smul k₁ (circ (se Int) k₂ a b)) =
      (se Int).smul (k₂ - k₁) ((se Int).add a b) := by
  cparts

open Doubling in
/-- **Two neighbouring dials give the undo back, for every pair.** Plain words: meet a and b at dial k and at dial
k + 1; then (k + 1) times the first minus k times the second, minus a, is b, with no division and no exception, zero
divisors included. Formally: (k + 1)(a ∘_k b) − k(a ∘_(k+1) b) − a = b. -/
theorem neighbour_dials_undo (k : Int) (a b : Sed Int) :
    (se Int).sub ((se Int).sub ((se Int).smul (k + 1) (circ (se Int) k a b))
      ((se Int).smul k (circ (se Int) (k + 1) a b))) a = b := by
  obtain ⟨⟨⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩, ⟨⟨a4, a5⟩, ⟨a6, a7⟩⟩⟩, ⟨⟨⟨a8, a9⟩, ⟨a10, a11⟩⟩, ⟨⟨a12, a13⟩, ⟨a14, a15⟩⟩⟩⟩ := a
  obtain ⟨⟨⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩, ⟨⟨b4, b5⟩, ⟨b6, b7⟩⟩⟩, ⟨⟨⟨b8, b9⟩, ⟨b10, b11⟩⟩, ⟨⟨b12, b13⟩, ⟨b14, b15⟩⟩⟩⟩ := b
  cparts

end DifferentCentre

/-! ## AK. Round 39: generations related by a whole turn (Dec 20, 2026)

Round 35 read each generation as carrying one tetrahedral third-turn about its own axis. Here that is replaced by a
rule with no choice in it beyond one: the three generations are related by the cycle of round 33, and the cycle is a
whole turn (round 27), a third-turn σ, so generation g + 1 carries σ A_g σ̄. Doubled coordinates as in round 35. -/

section TurnsFromTheCycle

/-- σ a σ̄ for doubled turns, brought back to doubled size (a product of three doubled turns is four times one). -/
def conjugateBy (s a : Quat) : Quat :=
  quarterQuat (GainLose.dmul (-1) (GainLose.dmul (-1) s a) (quatConj s))

/-- **A third-turn cycles the other three axes.** Plain words: turning a tetrahedral third-turn about one vertex by a
third-turn about another vertex gives a third-turn about a third vertex, and three such steps come back to the start.
So if the three generations are related by a whole third-turn, they carry third-turns about three different axes,
with nothing chosen. Formally: for doubled third-turns s, a on different axes, sas̄ is a doubled third-turn on neither
axis, and s³ acting on a gives a back. -/
theorem third_turn_cycles_the_other_axes :
    doubledThirdTurns.all (fun s => doubledThirdTurns.all (fun a =>
      sameAxis s a || (quatIn (conjugateBy s a) doubledThirdTurns && !sameAxis (conjugateBy s a) s &&
        !sameAxis (conjugateBy s a) a &&
        decide (conjugateBy s (conjugateBy s (conjugateBy s a)) = a)))) = true := by decide

/-- An entry of the mass table: both orders of x and ȳ added (round 37). -/
def massEntry (x y : Quat) : Quat := bothOrders x (quatConj y)

/-- The real part of a triple product. -/
def realOfTriple (x y z : Quat) : Int := (GainLose.dmul (-1) (GainLose.dmul (-1) x y) z).1.1

/-- The real part of the trace of the cube of the three-generation table. -/
def traceCube (a b c : Quat) : Int :=
  let t := [a, b, c]
  (t.flatMap fun x => t.flatMap fun y => t.map fun z =>
    realOfTriple (massEntry x y) (massEntry y z) (massEntry z x)).foldr (· + ·) 0

/-- **The cycle picks the tables with third invariant 96.** Plain words: the sum of the cubes of the three levels
tells the two kinds of round 35 apart: (2 − √6)³ + 2³ + (2 + √6)³ = 96 for the kind with a negative level, and
0³ + (3 − √3)³ + (3 + √3)³ = 108 for the 15° kind. Every table the cycle makes has 96. Formally: on doubled turns
(entries four times the true ones), the trace of the cube is 64 · 96 = 6144 for every cycle orbit. -/
theorem cycle_orbit_trace_cube :
    doubledThirdTurns.all (fun s => doubledThirdTurns.all (fun a =>
      sameAxis s a || decide (traceCube a (conjugateBy s a) (conjugateBy s (conjugateBy s a)) = 6144))) = true := by
  decide

/-- **Round 35's 15° kind has 108.** One of its tables: the trace of the cube is 64 · 108 = 6912. -/
theorem mixed_triple_trace_cube :
    traceCube ((-1, 1), (1, 1)) ((-1, 1), (1, -1)) ((-1, 1), (-1, 1)) = 6912 := by decide

end TurnsFromTheCycle


/-! ## AL. Round 40: adding the mirror (Dec 20, 2026)

The tetrahedron's full set of motions adds six mirrors to its twelve turns. A mirror reverses the sense of a turn.
Here every motion, with or without a mirror, is applied to all three generations' turns at once, and the question is
which three-generation tables any of them keeps. -/

section AddingTheMirror

/-- The tetrahedron's six mirror planes, by their normals (an edge's direction): each mirror swaps two vertices. -/
def mirrorNormals : List Quat :=
  [((0, 1), (-1, 0)), ((0, 1), (1, 0)), ((0, 1), (0, -1)), ((0, 1), (0, 1)), ((0, 0), (1, -1)), ((0, 0), (1, 1))]
/-- Minus a quaternion. -/
def negQuat (v : Quat) : Quat := ((-v.1.1, -v.1.2), (-v.2.1, -v.2.2))
/-- A doubled turn seen in the mirror with normal n: −n a n / |n|², with |n|² = 2. A mirror reverses a turn's sense. -/
def mirrorBy (n a : Quat) : Quat := halveQuat (negQuat (GainLose.dmul (-1) (GainLose.dmul (-1) n a) n))
/-- The 32 three-generation choices of round 35: doubled third-turns about three different axes. -/
def distinctAxisTriples : List (Quat × Quat × Quat) :=
  [(((-1, 1), (1, 1)), ((-1, 1), (1, -1)), ((-1, 1), (-1, 1))),
   (((-1, 1), (1, 1)), ((-1, 1), (1, -1)), ((-1, 1), (-1, -1))),
   (((-1, 1), (1, 1)), ((-1, 1), (1, -1)), ((-1, -1), (1, 1))),
   (((-1, 1), (1, 1)), ((-1, 1), (1, -1)), ((-1, -1), (1, -1))),
   (((-1, 1), (1, 1)), ((-1, 1), (-1, 1)), ((-1, 1), (-1, -1))),
   (((-1, 1), (1, 1)), ((-1, 1), (-1, 1)), ((-1, -1), (1, 1))),
   (((-1, 1), (1, 1)), ((-1, 1), (-1, 1)), ((-1, -1), (-1, 1))),
   (((-1, 1), (1, 1)), ((-1, 1), (-1, -1)), ((-1, -1), (1, -1))),
   (((-1, 1), (1, 1)), ((-1, 1), (-1, -1)), ((-1, -1), (-1, 1))),
   (((-1, 1), (1, 1)), ((-1, -1), (1, 1)), ((-1, -1), (1, -1))),
   (((-1, 1), (1, 1)), ((-1, -1), (1, 1)), ((-1, -1), (-1, 1))),
   (((-1, 1), (1, 1)), ((-1, -1), (1, -1)), ((-1, -1), (-1, 1))),
   (((-1, 1), (1, -1)), ((-1, 1), (-1, 1)), ((-1, 1), (-1, -1))),
   (((-1, 1), (1, -1)), ((-1, 1), (-1, 1)), ((-1, -1), (1, 1))),
   (((-1, 1), (1, -1)), ((-1, 1), (-1, 1)), ((-1, -1), (-1, -1))),
   (((-1, 1), (1, -1)), ((-1, 1), (-1, -1)), ((-1, -1), (1, -1))),
   (((-1, 1), (1, -1)), ((-1, 1), (-1, -1)), ((-1, -1), (-1, -1))),
   (((-1, 1), (1, -1)), ((-1, -1), (1, 1)), ((-1, -1), (1, -1))),
   (((-1, 1), (1, -1)), ((-1, -1), (1, 1)), ((-1, -1), (-1, -1))),
   (((-1, 1), (1, -1)), ((-1, -1), (1, -1)), ((-1, -1), (-1, -1))),
   (((-1, 1), (-1, 1)), ((-1, 1), (-1, -1)), ((-1, -1), (-1, 1))),
   (((-1, 1), (-1, 1)), ((-1, 1), (-1, -1)), ((-1, -1), (-1, -1))),
   (((-1, 1), (-1, 1)), ((-1, -1), (1, 1)), ((-1, -1), (-1, 1))),
   (((-1, 1), (-1, 1)), ((-1, -1), (1, 1)), ((-1, -1), (-1, -1))),
   (((-1, 1), (-1, 1)), ((-1, -1), (-1, 1)), ((-1, -1), (-1, -1))),
   (((-1, 1), (-1, -1)), ((-1, -1), (1, -1)), ((-1, -1), (-1, 1))),
   (((-1, 1), (-1, -1)), ((-1, -1), (1, -1)), ((-1, -1), (-1, -1))),
   (((-1, 1), (-1, -1)), ((-1, -1), (-1, 1)), ((-1, -1), (-1, -1))),
   (((-1, -1), (1, 1)), ((-1, -1), (1, -1)), ((-1, -1), (-1, 1))),
   (((-1, -1), (1, 1)), ((-1, -1), (1, -1)), ((-1, -1), (-1, -1))),
   (((-1, -1), (1, 1)), ((-1, -1), (-1, 1)), ((-1, -1), (-1, -1))),
   (((-1, -1), (1, -1)), ((-1, -1), (-1, 1)), ((-1, -1), (-1, -1)))]
/-- The tetrahedron's 12 turns, one doubled representative each. -/
def rotationTurns : List Quat := [((2, 0), (0, 0)), ((0, 2), (0, 0)), ((0, 0), (2, 0)), ((0, 0), (0, 2)), ((1, 1), (1, 1)), ((1, 1), (1, -1)), ((1, 1), (-1, 1)), ((1, 1), (-1, -1)), ((1, -1), (1, 1)), ((1, -1), (1, -1)), ((1, -1), (-1, 1)), ((1, -1), (-1, -1))]
/-- A motion carries a three-generation choice onto itself. -/
def keepsTriple (g : Quat → Quat) (t : Quat × Quat × Quat) : Bool :=
  let l := [t.1, t.2.1, t.2.2]
  quatIn (g t.1) l && quatIn (g t.2.1) l && quatIn (g t.2.2) l
/-- **No mirror keeps a three-generation table.** Plain words: a mirror of the tetrahedron, with or without a turn,
reverses the sense of every generation's turn at once, so it never carries a choice of three turns onto itself:
neither round 35's 15° kind nor round 39's 30° kind. Formally: for every mirror n and turn u, a ↦ mirror_n(u a ū)
maps no distinct-axis triple into itself. -/
theorem no_mirror_keeps_a_table :
    mirrorNormals.all (fun n => rotationTurns.all (fun u => distinctAxisTriples.all (fun t =>
      !keepsTriple (fun a => mirrorBy n (conjugateBy u a)) t))) = true := by decide +kernel
/-- **The 15° tables have no symmetry at all.** Plain words: every motion of the tetrahedron that carries one of round
35's 15° tables onto itself is the motion that does nothing; the 30° tables (trace of the cube 6144) are the ones
the cycle keeps. With `no_mirror_keeps_a_table`, the 15° kind is exactly the kind no motion of the tetrahedron, with
or without mirrors, singles out. Formally: for a distinct-axis triple with trace of the cube other than 6144, a turn
carrying it into itself fixes its turns. -/
theorem mixed_tables_have_no_symmetry :
    rotationTurns.all (fun u => distinctAxisTriples.all (fun t =>
      decide (traceCube t.1 t.2.1 t.2.2 = 6144) || !keepsTriple (conjugateBy u) t ||
        (decide (conjugateBy u t.1 = t.1) && decide (conjugateBy u t.2.1 = t.2.1)))) = true := by decide +kernel
end AddingTheMirror

/-! ## AM. Round 41: a tick difference between generations (Dec 20, 2026)

Rounds 30 and 31 found that one tick difference between a triplet's members completes colour's eight: member g is
ticked g·d more times than member 0. Here the same tick difference is put between generations: generation g carries
its cycle turn (round 39) ticked n + g·d times. Doubled coordinates as in round 35. -/

section TickBetweenGenerations

/-- A doubled third-turn ticked n times: no turn, the turn, or the turn twice. -/
def tickTurn (a : Quat) (n : Nat) : Quat :=
  if n % 3 = 0 then ((2, 0), (0, 0)) else if n % 3 = 1 then a else halveQuat (GainLose.dmul (-1) a a)

/-- **Ticked twice, a third-turn reverses; three times, it stops.** Plain words: a third of a turn done twice is the
same axis turned the other way, and done three times is no turn at all. Formally: on the doubled third-turns,
a·a / 2 = ā and a·a·a = 8 (eight times no turn). -/
theorem third_turn_ticked_twice_reverses :
    doubledThirdTurns.all (fun a => decide (halveQuat (GainLose.dmul (-1) a a) = quatConj a) &&
      decide (GainLose.dmul (-1) (GainLose.dmul (-1) a a) a = ((8, 0), (0, 0)))) = true := by decide

/-- **A tick difference stops one generation.** Plain words: with three generations ticked n, n + d and n + 2d times
and d not a multiple of three, one of the three tick counts is a multiple of three, so that generation carries no
turn. Formally: for n in 0..2 and d in 1..2, one of n, n + d, n + 2d is divisible by 3. -/
theorem tick_difference_stops_one :
    [0, 1, 2].all (fun n => [1, 2].all fun d =>
      decide (n % 3 = 0) || decide ((n + d) % 3 = 0) || decide ((n + 2 * d) % 3 = 0)) = true := by decide

/-- The trace of a three-generation table (sum of the stays' real parts). -/
def tableTrace (a b c : Quat) : Int := (massEntry a a).1.1 + (massEntry b b).1.1 + (massEntry c c).1.1

/-- The sum of the sizes² of a three-generation table's entries. -/
def tableSquares (a b c : Quat) : Int :=
  let t := [a, b, c]
  (t.flatMap fun x => t.map fun y => GainLose.dnorm (-1) (massEntry x y)).foldr (· + ·) 0

/-- **Every tick-difference table has Koide's quotient 8/9.** Plain words: with one generation stopped, its hops to
the others have size² 4, not 2, and the quotient is 8/9, never Koide's 2/3. Formally: for every cycle orbit and every
tick difference d in 1..2, 9 · (sum of sizes²) = 8 · trace². -/
theorem tick_difference_gives_eight_ninths :
    doubledThirdTurns.all (fun s => doubledThirdTurns.all (fun a => sameAxis s a ||
      ([0, 1, 2].all fun n => [1, 2].all fun d =>
        let t0 := tickTurn a n
        let t1 := tickTurn (conjugateBy s a) (n + d)
        let t2 := tickTurn (conjugateBy s (conjugateBy s a)) (n + 2 * d)
        decide (9 * tableSquares t0 t1 t2 = 8 * (tableTrace t0 t1 t2 * tableTrace t0 t1 t2))))) = true := by
  decide +kernel

end TickBetweenGenerations

/-! ## AN. Round 44: a tripling ladder (Dec 20, 2026)
Every number system so far on this page is made by doubling (pairs with a half-turn twist). This section builds the
other ladder: triples with a third-turn twist. The first rung is the three-part numbers a + b·j + c·j² with j³ = 1; the
second is the nine-part numbers made by a clock Z and a shift X over the Eisenstein numbers, which meet up to the
third-turn ω. The section also asks which dial of the operation keeps a three-cycle. -/

section TriplingLadder

/-- Three-part numbers a + b·j + c·j², stored as (a, b, c). -/
abbrev ThreePart := Int × Int × Int

/-- The three-part product, with j³ = 1: the circulant table. Plain words: each part of the product collects the pairs
whose turns add to that part's turn, counting turns in thirds. Formally: (a, b, c)(a', b', c') = (aa' + bc' + cb',
ab' + ba' + cc', ac' + bb' + ca'). -/
def threeMul (a b : ThreePart) : ThreePart :=
  (a.1 * b.1 + a.2.1 * b.2.2 + a.2.2 * b.2.1,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.2 * b.2.2,
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)

/-- **Three-part numbers commute.** Plain words: the order of the two factors doesn't change the product. Formally:
threeMul a b = threeMul b a. -/
theorem three_part_comm (a b : ThreePart) : threeMul a b = threeMul b a := by
  obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b
  simp only [threeMul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> constructive_ring

/-- **Three-part numbers group.** Plain words: unlike the octonions, the tripled level keeps grouping. Formally:
threeMul (threeMul a b) c = threeMul a (threeMul b c). -/
theorem three_part_assoc (a b c : ThreePart) : threeMul (threeMul a b) c = threeMul a (threeMul b c) := by
  obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b; obtain ⟨c0, c1, c2⟩ := c
  simp only [threeMul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> constructive_ring

/-- **j is a third-turn.** Plain words: three steps of j come back to the start, where i on the doubled level needs
four. Formally: j·j·j = 1. -/
theorem three_part_third_turn : threeMul (0, 1, 0) (threeMul (0, 1, 0) (0, 1, 0)) = (1, 0, 0) := by decide

/-- **The three-part numbers have a zero divisor.** Plain words: one minus a third-turn, times the sum of all three
turns, is nothing, so this rung can't divide. Formally: (1 − j)(1 + j + j²) = 0. -/
theorem three_part_zero_divisor : threeMul (1, -1, 0) (1, 1, 1) = (0, 0, 0) := by decide

/-- Eisenstein whole numbers x + y·ω with ω² = −1 − ω, stored as (x, y). -/
abbrev EisWhole := Int × Int

/-- The Eisenstein product. Plain words: multiply as polynomials in ω, then trade ω² for −1 − ω. Formally:
(x, y)(x', y') = (xx' − yy', xy' + yx' − yy'). -/
def eisMul (a b : EisWhole) : EisWhole := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)

/-- The Eisenstein sum, part by part. -/
def eisAdd (a b : EisWhole) : EisWhole := (a.1 + b.1, a.2 + b.2)

/-- The squared size of x + yω: x² − xy + y². -/
def eisNorm (a : EisWhole) : Int := a.1 * a.1 - a.1 * a.2 + a.2 * a.2

/-- Send j to ω: a + bj + cj² ↦ (a − c) + (b − c)ω. -/
def threeToEis (a : ThreePart) : EisWhole := (a.1 - a.2.2, a.2.1 - a.2.2)

/-- **The three-part numbers land on the hexagon's numbers.** Plain words: reading j as the third-turn ω of the plane
keeps every product, so the first tripled rung lands on the Eisenstein numbers, whose six units are the hexagon.
Formally: threeToEis (threeMul a b) = eisMul (threeToEis a) (threeToEis b). -/
theorem three_part_to_eisenstein_keeps_product (a b : ThreePart) :
    threeToEis (threeMul a b) = eisMul (threeToEis a) (threeToEis b) := by
  obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b
  simp only [threeToEis, threeMul, eisMul, Prod.mk.injEq]; refine ⟨?_, ?_⟩ <;> constructive_ring

/-- A row of three Eisenstein numbers. -/
abbrev NonionRow := EisWhole × EisWhole × EisWhole

/-- Nine-part numbers: 3 × 3 tables of Eisenstein numbers, stored as three rows. -/
abbrev Nonion := NonionRow × NonionRow × NonionRow

/-- Column j (0, 1 or 2) of a nine-part number. -/
def nonionColumn (m : Nonion) (j : Nat) : NonionRow :=
  let pick (r : NonionRow) : EisWhole := if j = 0 then r.1 else if j = 1 then r.2.1 else r.2.2
  (pick m.1, pick m.2.1, pick m.2.2)

/-- The row-times-column sum. -/
def nonionRowDot (r c : NonionRow) : EisWhole :=
  eisAdd (eisAdd (eisMul r.1 c.1) (eisMul r.2.1 c.2.1)) (eisMul r.2.2 c.2.2)

/-- A row times a nine-part number. -/
def nonionRowTimes (r : NonionRow) (m : Nonion) : NonionRow :=
  (nonionRowDot r (nonionColumn m 0), nonionRowDot r (nonionColumn m 1), nonionRowDot r (nonionColumn m 2))

/-- The nine-part product: the table product. -/
def nonMul (a b : Nonion) : Nonion := (nonionRowTimes a.1 b, nonionRowTimes a.2.1 b, nonionRowTimes a.2.2 b)

/-- Every entry times one Eisenstein number. -/
def nonScale (s : EisWhole) (m : Nonion) : Nonion :=
  let sr (r : NonionRow) : NonionRow := (eisMul s r.1, eisMul s r.2.1, eisMul s r.2.2)
  (sr m.1, sr m.2.1, sr m.2.2)

/-- The Eisenstein zero, one, ω and ω². -/
def eisZero : EisWhole := (0, 0)
/-- The Eisenstein one. -/
def eisOne : EisWhole := (1, 0)
/-- ω, the third-turn. -/
def eisOmega : EisWhole := (0, 1)
/-- ω² = −1 − ω. -/
def eisOmegaSq : EisWhole := (-1, -1)

/-- The nine-part one. -/
def nonOne : Nonion := ((eisOne, eisZero, eisZero), (eisZero, eisOne, eisZero), (eisZero, eisZero, eisOne))

/-- The shift X: moves each slot to the next, round a ring of three. -/
def shiftX : Nonion := ((eisZero, eisZero, eisOne), (eisOne, eisZero, eisZero), (eisZero, eisOne, eisZero))

/-- The clock Z: turns slot n by n third-turns. -/
def clockZ : Nonion := ((eisOne, eisZero, eisZero), (eisZero, eisOmega, eisZero), (eisZero, eisZero, eisOmegaSq))

/-- **The shift is a third-turn of the ring.** Plain words: three shifts come back. Formally: X³ = 1. -/
theorem shift_cubed : nonMul shiftX (nonMul shiftX shiftX) = nonOne := by decide

/-- **The clock is a third-turn of each slot.** Plain words: three clock steps come back. Formally: Z³ = 1. -/
theorem clock_cubed : nonMul clockZ (nonMul clockZ clockZ) = nonOne := by decide

/-- **Clock and shift meet up to a third-turn.** Plain words: taking them in the two orders differs by ω, where the
doubled level's i and j differ by a half-turn (a sign). Formally: Z·X = ω·(X·Z). -/
theorem clock_shift_third_turn : nonMul clockZ shiftX = nonScale eisOmega (nonMul shiftX clockZ) := by decide

/-- The 2 × 2 tables mod 3 with determinant 1: the symmetries of the clock-and-shift exponents that keep ω. -/
def sl23 : List (Nat × Nat × Nat × Nat) :=
  ((List.range 3).flatMap fun a => (List.range 3).flatMap fun b => (List.range 3).flatMap fun c =>
    (List.range 3).map fun d => (a, b, c, d)).filter fun m => decide ((m.1 * m.2.2.2 + 2 * m.2.1 * m.2.2.1) % 3 = 1)

/-- The table product mod 3. -/
def m3mul (x y : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  ((x.1 * y.1 + x.2.1 * y.2.2.1) % 3, (x.1 * y.2.1 + x.2.1 * y.2.2.2) % 3,
   (x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1) % 3, (x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2) % 3)

/-- The order of a table mod 3 (how many steps bring it back), searched up to 6. -/
def m3order (x : Nat × Nat × Nat × Nat) : Nat :=
  ([1, 2, 3, 4, 5, 6].find? fun n => decide ((List.replicate n x).foldl m3mul (1, 0, 0, 1) = (1, 0, 0, 1))).getD 0

/-- The order of a doubled Hurwitz unit (how many steps bring it back), searched up to 6. -/
def quatOrder (x : Quat) : Nat :=
  ([1, 2, 3, 4, 5, 6].find? fun n => decide ((List.replicate n x).foldl
    (fun a b => halveQuat (GainLose.dmul (-1) a b)) ((2, 0), (0, 0)) = ((2, 0), (0, 0)))).getD 0

/-- How many elements have order 1, 2, 3, 4 and 6. -/
def orderProfile (l : List Nat) : List Nat := [1, 2, 3, 4, 6].map fun n => l.count n

/-- **The tripled level's symmetry is the tetrahedron's.** Plain words: the 24 symmetries of the nine-part numbers'
clock and shift have exactly the same count of orders as the 24 whole quaternion turns of round 27, the double cover
of the tetrahedron's turns: one of order 1, one of order 2, eight of order 3, six of order 4, eight of order 6.
Formally: |SL(2, 3)| = 24 and its order profile equals the Hurwitz units', [1, 1, 8, 6, 8]. -/
theorem tripled_symmetry_is_the_tetrahedron :
    sl23.length = 24 ∧ orderProfile (sl23.map m3order) = orderProfile (doubledWholeTurns.map quatOrder) ∧
      orderProfile (sl23.map m3order) = [1, 1, 8, 6, 8] := by decide +kernel

/-- The operation a ∘ₖ b = a + b + k·ab on Eisenstein numbers. -/
def eisCirc (k : EisWhole) : EisWhole → EisWhole → EisWhole :=
  @CircleOp.composeWithCrossTerm _ ⟨eisAdd⟩ fun a b => eisMul k (eisMul a b)

/-- The dial λ = 1 − ω, the prime over 3. -/
def lambdaDial : EisWhole := (1, -1)

/-- The three whole values whose lift at dial λ is a unit: 0, −1 and ω² = −1 − ω. -/
def dialThree : List EisWhole := [(0, 0), (-1, 0), (-1, -1)]

/-- **At the dial 1 − ω, exactly three values keep a whole undo.** Plain words: on the Eisenstein numbers, the dial
that is the prime over 3 leaves exactly three values whose lift 1 + λa is a unit, so their undo is whole too, where
dial 2 on whole numbers leaves two and dial 1 − i on Gaussian numbers four. Formally: on the box [−5, 5]², the size of
1 + λa is 1 exactly when a is 0, −1 or −1 − ω. -/
theorem eisenstein_dial_whole_turns :
    ((List.range 11).flatMap fun i => (List.range 11).map fun j => (((i : Nat) : Int) - 5, ((j : Nat) : Int) - 5)).all
      (fun a => decide (eisNorm (eisAdd (1, 0) (eisMul lambdaDial a)) = 1) == dialThree.any (fun v => decide (v = a)))
      = true := by decide +kernel

/-- **The three values make a three-cycle.** Plain words: at dial 1 − ω, −1 composed with itself gives ω², the third
value, and ω² composed with −1 gives the zero back. Formally: (−1) ∘ (−1) = −1 − ω and (−1) ∘ (−1 − ω) = 0. -/
theorem eisenstein_dial_cycle :
    eisCirc lambdaDial (-1, 0) (-1, 0) = (-1, -1) ∧ eisCirc lambdaDial (-1, 0) (-1, -1) = (0, 0) := by decide

/-- **The heptagon cubic has no root mod 2.** Plain words: θ³ + θ² − 2θ − 1 (the cubic of 2cos(2π/7)) is odd for
every whole θ, the input to Wedderburn's norm test (cited) that makes the cyclic algebra with twist 2 a division
algebra over the fractions. Formally: t³ + t² − 2t − 1 ≢ 0 (mod 2) for t = 0, 1. -/
theorem heptagon_cubic_no_root_mod_two :
    [0, 1].all (fun t : Int => decide ((t * t * t + t * t - 2 * t - 1) % 2 ≠ 0)) = true := by decide

/-- **Dial 3 on whole numbers is one clock.** Plain words: the lifts 1 + 3a mod 81 are all powers of 4, so every value
is a number of ticks of one step. Formally: the powers 4⁰, …, 4²⁶ mod 81 are 27 different values. -/
theorem three_adic_clock_mod_81 :
    ((List.range 27).map fun n => (4 ^ n : Nat) % 81).eraseDups.length = 27 := by decide +kernel

end TriplingLadder

/-! ## AO. Round 45: the three generations as the three slots (Dec 20, 2026)
Round 44's nine-part numbers act on three slots: the shift X moves each slot to the next and the clock Z turns slot n
by n third-turns. Reading the three generations as those slots, this section builds the mass table from the
generators and their undos, finds the one weighting that the slots' own symmetry keeps, and reads its phase, its
quotient and its stay. -/

section GenerationSlots

/-- The sum of two nine-part numbers, entry by entry. -/
def nonAdd (a b : Nonion) : Nonion :=
  let ra (r s : NonionRow) : NonionRow := (eisAdd r.1 s.1, eisAdd r.2.1 s.2.1, eisAdd r.2.2 s.2.2)
  (ra a.1 b.1, ra a.2.1 b.2.1, ra a.2.2 b.2.2)

/-- The Fourier turn of the three slots, entry (j, k) = ω^(jk), left unscaled so that it stays whole. -/
def fourierTurn : Nonion :=
  ((eisOne, eisOne, eisOne), (eisOne, eisOmega, eisOmegaSq), (eisOne, eisOmegaSq, eisOmega))

/-- The slot table with weight t on the clock: X + X² + t·(Z + Z²). -/
def slotTable (t : Int) : Nonion :=
  nonAdd (nonAdd shiftX (nonMul shiftX shiftX)) (nonScale (t, 0) (nonAdd clockZ (nonMul clockZ clockZ)))

/-- **The Fourier turn makes the shift a clock.** Plain words: seen through the Fourier turn, moving each generation
to the next becomes turning generation n by n thirds. Formally: F·X = Z·F. -/
theorem fourier_turns_shift_to_clock : nonMul fourierTurn shiftX = nonMul clockZ fourierTurn := by decide

/-- **The Fourier turn makes the clock a shift back.** Plain words: and the clock becomes the shift run backwards, so
the Fourier turn swaps the two generators (and their undos). Formally: F·Z = X²·F. -/
theorem fourier_turns_clock_to_shift :
    nonMul fourierTurn clockZ = nonMul (nonMul shiftX shiftX) fourierTurn := by decide

/-- **The slot table is whole.** Plain words: the generators and their undos add to a table of whole numbers: 2, −1, −1
on the diagonal and 1 everywhere else. Formally: X + X² + Z + Z² = ((2, 1, 1), (1, −1, 1), (1, 1, −1)). -/
theorem slot_table_whole :
    slotTable 1 = (((2, 0), (1, 0), (1, 0)), ((1, 0), (-1, 0), (1, 0)), ((1, 0), (1, 0), (-1, 0))) := by decide

/-- **The Fourier turn keeps the slot table.** Plain words: swapping clock and shift leaves the table as it was.
Formally: F·T = T·F for T = X + X² + Z + Z². -/
theorem slot_table_kept_by_fourier : nonMul fourierTurn (slotTable 1) = nonMul (slotTable 1) fourierTurn := by decide

/-- **How far a weight is from being kept.** Plain words: with weight t on the clock, one entry of F·T − T·F is
3·(1 − t), so the gap grows with the distance from equal weight. Formally: entry (0, 1), first part, of
F·T(t) − T(t)·F is 3·(1 − t). -/
theorem fourier_gap_entry (t : Int) :
    (nonMul fourierTurn (slotTable t)).1.2.1.1 - (nonMul (slotTable t) fourierTurn).1.2.1.1 = 3 * (1 - t) := by
  simp only [nonMul, slotTable, nonAdd, nonScale, nonionRowTimes, nonionRowDot, nonionColumn, fourierTurn, shiftX,
    clockZ, eisMul, eisAdd, eisOne, eisZero, eisOmega, eisOmegaSq,
    show ((1 : Nat) = 0) = False from by decide, show ((2 : Nat) = 0) = False from by decide,
    show ((2 : Nat) = 1) = False from by decide, ite_true, ite_false]
  constructive_ring

/-- **Only equal weight is kept.** Plain words: the Fourier turn keeps the table only when clock and shift weigh the
same, so the slots' own symmetry, not a choice, sets the weighting. Formally: F·T(t) = T(t)·F implies t = 1. -/
theorem only_equal_weight_kept (t : Int)
    (h : nonMul fourierTurn (slotTable t) = nonMul (slotTable t) fourierTurn) : t = 1 := by
  have h3 := fourier_gap_entry t
  rw [h, Int.sub_self] at h3
  have h4 : 1 - t = 0 := by
    rcases Int.mul_eq_zero.mp h3.symm with h5 | h5
    · exact absurd h5 (by decide)
    · exact h5
  have := congrArg (· + t) h4
  simp only [Int.sub_add_cancel, Int.zero_add] at this
  exact this.symm

/-- A 3 × 3 table of whole numbers, stored as three rows. -/
abbrev WholeTable := (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)

/-- The slot table X + X² + Z + Z² read as whole numbers. -/
def slotWhole : WholeTable := ((2, 1, 1), (1, -1, 1), (1, 1, -1))

/-- Add the stay s along the diagonal. -/
def withStay (s : Int) (m : WholeTable) : WholeTable :=
  ((m.1.1 + s, m.1.2.1, m.1.2.2), (m.2.1.1, m.2.1.2.1 + s, m.2.1.2.2), (m.2.2.1, m.2.2.2.1, m.2.2.2.2 + s))

/-- The trace: the sum of the levels. -/
def tableTraceW (m : WholeTable) : Int := m.1.1 + m.2.1.2.1 + m.2.2.2.2

/-- The sum of the squares of the entries: the sum of the squared levels, for a symmetric table. -/
def tableSquaresW (m : WholeTable) : Int :=
  m.1.1 * m.1.1 + m.1.2.1 * m.1.2.1 + m.1.2.2 * m.1.2.2 + m.2.1.1 * m.2.1.1 + m.2.1.2.1 * m.2.1.2.1 +
    m.2.1.2.2 * m.2.1.2.2 + m.2.2.1 * m.2.2.1 + m.2.2.2.1 * m.2.2.2.1 + m.2.2.2.2 * m.2.2.2.2

/-- The determinant: the product of the levels. -/
def tableDetW (m : WholeTable) : Int :=
  m.1.1 * (m.2.1.2.1 * m.2.2.2.2 - m.2.1.2.2 * m.2.2.2.1) - m.1.2.1 * (m.2.1.1 * m.2.2.2.2 - m.2.1.2.2 * m.2.2.1) +
    m.1.2.2 * (m.2.1.1 * m.2.2.2.1 - m.2.1.2.1 * m.2.2.1)

/-- **The slot table has Koide's phase 15°.** Plain words: the levels add to 0, their squares to 12 and their product
to 4; written as 2|b|cos(φ + 120°k), that fixes cos²3φ = 54·4²/12³ = 1/2, so 3φ = 45° and φ = 15°, round 35's
phase. Formally: trace 0, sum of squares 12, determinant 4, and 108·det² = (sum of squares)³. -/
theorem slot_table_phase_fifteen :
    tableTraceW slotWhole = 0 ∧ tableSquaresW slotWhole = 12 ∧ tableDetW slotWhole = 4 ∧
      108 * (tableDetW slotWhole * tableDetW slotWhole) =
        tableSquaresW slotWhole * tableSquaresW slotWhole * tableSquaresW slotWhole := by decide

/-- **Koide's 2/3 needs a stay of ±2.** Plain words: adding a stay s to every generation, three times the sum of the
squared levels equals twice the square of their sum exactly when s² = 4. Formally: for every s,
3·Σe² − 2·(Σe)² = 9·(4 − s²) for the table T + s. -/
theorem slot_stay_koide (s : Int) :
    3 * tableSquaresW (withStay s slotWhole) -
        2 * (tableTraceW (withStay s slotWhole) * tableTraceW (withStay s slotWhole)) = 9 * (4 - s * s) := by
  simp only [withStay, slotWhole, tableSquaresW, tableTraceW]; constructive_ring

/-- **The product of the levels with a stay.** Plain words: with stay s the product of the three levels is
(s − 2)(s² + 2s − 2), so the lowest level, −2 + s, reaches zero at s = 2: the least stay that keeps every level at or
above zero. Formally: det(T + s) = (s − 2)(s² + 2s − 2) for every s. -/
theorem slot_stay_det (s : Int) : tableDetW (withStay s slotWhole) = (s - 2) * (s * s + 2 * s - 2) := by
  simp only [withStay, slotWhole, tableDetW]; constructive_ring

/-- **At stay 2 the lightest generation is massless.** Plain words: the floor stay and Koide's stay agree, and they
put the lightest mass at zero, as round 35's 15° table does. Formally: det(T + 2) = 0. -/
theorem slot_stay_two_massless : tableDetW (withStay 2 slotWhole) = 0 := by decide

end GenerationSlots

/-! ## AP. Round 46: the weights of the clock and the shift (Dec 20, 2026)
Round 45's slot table puts equal weights on the clock and the shift. Here the weights are left open, p on the clock
and q on the shift, and the phase is worked out exactly for all of them. -/

section SlotWeights

/-- The slot table with weight p on the clock and q on the shift: p·(Z + Z²) + q·(X + X²), whole numbers. -/
def slotWeighted (p q : Int) : WholeTable := ((2 * p, q, q), (q, -p, q), (q, q, -p))

/-- **The weighted table's levels.** Plain words: whatever the weights, the levels add to zero, their squares to
6(p² + q²) and their product to 2(p³ + q³). Formally: trace 0, sum of squares 6(p² + q²), determinant 2(p³ + q³). -/
theorem slot_weighted_levels (p q : Int) :
    tableTraceW (slotWeighted p q) = 0 ∧ tableSquaresW (slotWeighted p q) = 6 * (p * p + q * q) ∧
      tableDetW (slotWeighted p q) = 2 * (p * p * p + q * q * q) := by
  simp only [slotWeighted, tableTraceW, tableSquaresW, tableDetW]
  exact ⟨by constructive_ring, by constructive_ring, by constructive_ring⟩

/-- **The gap from 15° is a square.** Plain words: twice the square of p³ + q³, less the cube of p² + q², is the square
of p − q times a quartic. Formally: 2(p³ + q³)² − (p² + q²)³ = (p − q)²(p⁴ + 2p³q + 2pq³ + q⁴). -/
theorem phase_gap_polynomial (p q : Int) :
    2 * ((p * p * p + q * q * q) * (p * p * p + q * q * q)) - (p * p + q * q) * (p * p + q * q) * (p * p + q * q) =
      (p - q) * (p - q) * (p * p * p * p + 2 * p * p * p * q + 2 * p * q * q * q + q * q * q * q) := by
  constructive_ring

/-- **The weighted table's distance from 15°.** Plain words: Koide's phase φ has cos²3φ = 54·det²/(squares)³, which
is 1/2 (15°) exactly when 108·det² = (squares)³; the difference is 216 times the square of the weights' gap times a
quartic. Formally: 108·det² − (squares)³ = 216(p − q)²(p⁴ + 2p³q + 2pq³ + q⁴). -/
theorem slot_phase_gap (p q : Int) :
    108 * (tableDetW (slotWeighted p q) * tableDetW (slotWeighted p q)) -
        tableSquaresW (slotWeighted p q) * tableSquaresW (slotWeighted p q) * tableSquaresW (slotWeighted p q) =
      216 * ((p - q) * (p - q) * (p * p * p * p + 2 * p * p * p * q + 2 * p * q * q * q + q * q * q * q)) := by
  obtain ⟨_, hs, hd⟩ := slot_weighted_levels p q
  rw [hs, hd, ← phase_gap_polynomial]
  generalize p * p * p + q * q * q = A
  generalize p * p + q * q = B
  constructive_ring

/-- **15° is the largest phase.** Plain words: for clock and shift weights of the same sign, cos²3φ is at least 1/2,
so Koide's phase is at most 15°, reached only when the weights are equal; the leptons' 12.73° therefore needs the
clock and the shift to weigh differently. Formally: for p, q ≥ 0, (squares)³ ≤ 108·det². -/
theorem slot_phase_at_most_fifteen (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    tableSquaresW (slotWeighted p q) * tableSquaresW (slotWeighted p q) * tableSquaresW (slotWeighted p q) ≤
      108 * (tableDetW (slotWeighted p q) * tableDetW (slotWeighted p q)) := by
  apply Int.le_of_sub_nonneg
  rw [slot_phase_gap]
  have h4 : 0 ≤ p * p * p * p + 2 * p * p * p * q + 2 * p * q * q * q + q * q * q * q := by
    have a := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hp hp) hp) hp
    have b := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 2) hp) hp) hp) hq
    have c := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int) ≤ 2) hp) hq) hq) hq
    have d := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hq hq) hq) hq
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg a b) c) d
  have hsq : 0 ≤ (p - q) * (p - q) := by
    rcases Int.le_total 0 (p - q) with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  exact Int.mul_nonneg (by decide) (Int.mul_nonneg hsq h4)

end SlotWeights

/-! ## AQ. Round 47: a clock that counts in radians (Dec 20, 2026)
Three generations meeting round a ring, each hop carrying a turn b: what the ring reads of b, and what a tick
counted in radians would set. -/

section RadianClock

/-- The conjugate of x + yω: x + yω² = (x − y) − yω. -/
def eisConj (b : EisWhole) : EisWhole := (b.1 - b.2, -b.2)

/-- The k-th reading of the ring of three with stay a and hop b: a + b·ω^k + b̄·ω^(2k), for k = 0, 1, 2. -/
def ringReading (a : Int) (b : EisWhole) (k : Nat) : EisWhole :=
  let wk : EisWhole := if k = 0 then eisOne else if k = 1 then eisOmega else eisOmegaSq
  eisAdd (eisAdd (a, 0) (eisMul b wk)) (eisMul (eisConj b) (eisMul wk wk))

/-- **The ring of three reads its hop three times.** Plain words: the product of the three generations' readings
depends on the hop b only through b³ and its conjugate and the hop's size, so the angle that sets the masses is the
turn picked up going once round the ring, three hops: Koide's phase is a third of that turn. Formally:
∏ₖ (a + bωᵏ + b̄ω²ᵏ) = a³ + b³ + b̄³ − 3a·b·b̄. -/
theorem ring_reads_hop_three_times (a : Int) (b : EisWhole) :
    eisMul (eisMul (ringReading a b 0) (ringReading a b 1)) (ringReading a b 2) =
      eisAdd (eisAdd (eisAdd (a * a * a, 0) (eisMul b (eisMul b b))) (eisMul (eisConj b) (eisMul (eisConj b) (eisConj b))))
        (eisMul (-3 * a, 0) (eisMul b (eisConj b))) := by
  obtain ⟨x, y⟩ := b
  simp only [ringReading, eisConj, eisMul, eisAdd, eisOne, eisOmega, eisOmegaSq,
    show ((1 : Nat) = 0) = False from by decide, show ((2 : Nat) = 0) = False from by decide,
    show ((2 : Nat) = 1) = False from by decide, ite_true, ite_false, Prod.mk.injEq]
  exact ⟨by constructive_ring, by constructive_ring⟩

end RadianClock

/-! ## AR. Round 48: turns of one ninth of a radian (Dec 20, 2026)
Round 47's 2/9 of a radian read as a unit step of 1/9 with two steps per hop. -/

section NinthRadian

/-- Unit steps 1/N of a radian, N from the theory's counts (generations, slots, turns, units, symmetries). -/
def unitSteps : List Nat := [1, 2, 3, 4, 6, 8, 9, 12, 24, 27]

/-- Steps per hop, from the theory's counts. -/
def hopCounts : List Nat := [1, 2, 3, 4, 6]

/-- Whether h steps of 1/N of a radian lie in the leptons' band, 555553/2500000 to 111119/500000 of a radian (the
measured masses' band widened outward to seven places). -/
def inLeptonBand (h N : Nat) : Bool :=
  decide (555553 * N ≤ 2500000 * h) && decide (500000 * h ≤ 111119 * N)

/-- **Only two ninths land in the band.** Plain words: of the 50 ways to make a hop from a whole number of equal
steps, each step a whole fraction of a radian taken from the theory's counts, only two steps of a ninth (and six of a
twenty-seventh, the same angle) give the leptons' phase. Formally: filtering hop counts × unit steps by the band
leaves exactly (2, 9) and (6, 27). -/
theorem only_two_ninths_in_band :
    (hopCounts.flatMap fun h => unitSteps.filterMap fun N => if inLeptonBand h N then some (h, N) else none) =
      [(2, 9), (6, 27)] := by decide

end NinthRadian

/-! ## AS. Round 49: deriving the ninth (Dec 20, 2026)
A tick's turn shared among the nine points of round 44's nine-part numbers, as the clock and the shift move them. -/

section DerivingTheNinth

/-- The nine points (a, b) of the 3 × 3 torus: the exponents of the nine parts Zᵃ·Xᵇ. -/
def torusPoints : List (Fin 3 × Fin 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- **The clock and the shift reach every point once.** Plain words: from any of the nine points, exactly one
combination of clock and shift steps leads to any other, so the clock and the shift treat all nine points alike.
Formally: for all points p, q of Z₃ × Z₃ exactly one translation t has p + t = q. -/
theorem translations_act_regularly :
    torusPoints.all (fun p => torusPoints.all fun q =>
      decide ((torusPoints.filter fun t => decide ((p.1 + t.1, p.2 + t.2) = q)).length = 1)) = true := by decide

/-- **A share the clock and the shift keep is a ninth.** Plain words: if moving by clock and shift steps never changes
how much of a tick's turn a point carries, every point carries the same amount, a ninth of the total. Formally: if
s(a + c, b + d) = s(a, b) for all a, b, c, d in Z₃, then 9·s(a, b) = Σ s over the nine points. -/
theorem translation_kept_share_is_a_ninth (s : Fin 3 → Fin 3 → Int)
    (h : ∀ a b c d : Fin 3, s (a + c) (b + d) = s a b) (a b : Fin 3) :
    9 * s a b = (torusPoints.map fun p => s p.1 p.2).foldr (· + ·) 0 := by
  have hc : ∀ x y : Fin 3, s x y = s 0 0 := by
    intro x y
    have := h 0 0 x y
    simp only [Fin.zero_add] at this
    exact this
  simp only [torusPoints, List.map, List.foldr, hc]
  constructive_ring

end DerivingTheNinth

/-! ## AT. Round 51: a tick that turns as much as it walks (Dec 20, 2026; proposed axiom 8, withdrawn)
The proposed axiom 8, reworded with no number in it: in one tick the tip of a cell's hand walks a distance equal to
the hand's length. Made of n small meetings at the quarter-turn, each moving the tip across by 1/n of the arm. -/

section TurnAsMuchAsItWalks

/-- The hand after k of n small meetings at the quarter-turn, each moving its tip across by 1/n of the arm: the
whole-number point (n + i)ᵏ, which is nᵏ·(1 + i/n)ᵏ. -/
def tangentWalk (n : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 => let p := tangentWalk n k; (n * p.1 - p.2, p.1 + n * p.2)

/-- **Walking the arm's length lands on the radian.** Plain words: 64 small meetings, each moving the hand's tip
across by 1/64 of the arm, walk exactly one arm's length in all; the hand then points in a direction whose cosine is
between 0.5403 and 0.5404, the bracket of cos 1 (`Moves.Limits.cos_one_four_places`), and the arm has stretched by
less than 0.8% (the squared length grows by under 1.6%). Finer meetings close in further; the radian is the turn they close in on, not a number put in.
Formally: with (x, y) = (64 + i)⁶⁴ and r² = x² + y², x and y are positive, 0.5403² · r² ≤ x² ≤ 0.5404² · r², and
64¹²⁸ ≤ r² ≤ 1.016 · 64¹²⁸. -/
theorem tangent_walk_lands_on_cos_one :
    let p := tangentWalk 64 64
    let r2 := p.1 * p.1 + p.2 * p.2
    0 < p.1 ∧ 0 < p.2 ∧ 5403 * 5403 * r2 ≤ 100000000 * (p.1 * p.1) ∧
      100000000 * (p.1 * p.1) ≤ 5404 * 5404 * r2 ∧
      (64 : Int) ^ 128 ≤ r2 ∧ 1000 * r2 ≤ 1016 * (64 : Int) ^ 128 := by decide +kernel

end TurnAsMuchAsItWalks
/-! ## AU. Round 52: the generations on a sphere (Dec 20, 2026)
The three square-root masses read as one arrow: its staying part along the diagonal and its moving part across it. -/

section GenerationSphere

/-- **Koide's 2/3 is the cone of equal parts.** Plain words: split three levels into a staying part a, the same for
all three, and moving parts c₀, c₁, c₂ that add to zero; then three times the sum of the squared levels, less twice
the square of their sum, is three times (the moving part's squared size less the staying part's). So Koide's quotient
is 2/3 exactly when the moving part is as large as the staying part: the arrow of square-root masses sits at 45° to
the diagonal, on one circle of the sphere. Formally: with c₂ = −c₀ − c₁ and eₖ = a + cₖ,
3(e₀² + e₁² + e₂²) − 2(e₀ + e₁ + e₂)² = 3((c₀² + c₁² + c₂²) − 3a²). -/
theorem koide_cone_is_equal_parts (a c0 c1 : Int) :
    let c2 := -c0 - c1
    let e0 := a + c0
    let e1 := a + c1
    let e2 := a + c2
    3 * (e0 * e0 + e1 * e1 + e2 * e2) - 2 * ((e0 + e1 + e2) * (e0 + e1 + e2)) =
      3 * ((c0 * c0 + c1 * c1 + c2 * c2) - 3 * (a * a)) := by
  simp only []; constructive_ring

end GenerationSphere

/-! ## AV. Round 53: one principle, moving as much as staying (Dec 20, 2026; rests on proposed axiom 8, withdrawn)
Moving as much as staying, read by adding (one straight step) and by compounding (many small meetings). -/

section OnePrinciple

/-- **One straight step as long as the arm is an eighth of a turn.** Plain words: if the hand's tip moves across by
one arm's length in a single straight step, the moving part and the staying part are equal, and the hand points
exactly halfway between across and along: 45°, the angle of Koide's cone. Done instead in many small steps whose
lengths add to the arm, the same rule turns the hand by one radian (`tangent_walk_lands_on_cos_one`). Formally: the
one-step walk with step 1 is (1, 1), equal parts. -/
theorem straight_step_is_eighth_turn : tangentWalk 1 1 = (1, 1) := by decide

end OnePrinciple

/-! ## AW. Round 54: deriving the split (Dec 20, 2026; its one-radian reading rests on proposed axiom 8, withdrawn)
Where the order of the parts carries nothing, the dial is 0 and a walk is straight; where it carries something, the
walk curls. -/

section DerivingTheSplit

/-- **Grouping a reading into steps changes nothing exactly on dial 0.** Plain words: meet x, then meet x again, and
compare with meeting 2x once. The two agree for every x when the dial is 0 and for no dial else: the second meeting
picks up the pair-pick term k·x·x, the share that remembers the first. So a reading whose parts carry no order (the
parts of one state, alternatives of which only one is there) can only be dial 0, adding. Formally: on the whole
numbers, x ◯[k] x = 2x for every x (the two-fold power `wpow k x 2`, which is 2x + k·x·x by page 2.2.7's
`pseries_two`) if and only if k = 0. -/
theorem chunk_free_iff_dial_zero (k : Int) : (∀ x : Int, CircleOp.wpow k x 2 = 2 * x) ↔ k = 0 := by
  constructor
  · intro H
    have h := H 1
    rw [ShapeDirections.pseries_two] at h
    have h2 : (2 : Int) + k = 2 + 0 := by
      have e : 2 * (1 : Int) + k * 1 * 1 = 2 + k := by constructive_ring
      rw [← e, h]; constructive_ring
    exact Int.add_left_cancel h2
  · intro hk x
    subst hk
    rw [ShapeDirections.pseries_two]; constructive_ring

/-- The walk on the parabolic turn, the dial-0 turn (ε² = 0): each step multiplies the hand (a + bε) by (n + ε),
staying part n and moving part one, a step of 1/n of the arm across. -/
def parabolicWalk (n : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 => let p := parabolicWalk n k; (n * p.1, p.1 + n * p.2)

/-- **On the dial-0 turn the walk is straight at every grain.** Plain words: walk the hand's tip across in k steps,
each a 1/n share of the arm, on the parabolic turn, where the moving part's square is zero. The tip's slope is k/n
exactly, whatever the grain: k steps of 1/n are one step of k/n, so after n steps the slope is one and the hand sits
an eighth of a turn from where it started, the cone's 45°, whether walked in one step or in a thousand. On the
elliptic turn (i² = −1) the same walk curls and closes in on one radian (`tangent_walk_lands_on_cos_one`). Formally:
with (a, b) the k-step walk, n·b = k·a. -/
theorem parabolic_walk_slope (n : Int) (k : Nat) :
    n * (parabolicWalk n k).2 = (k : Int) * (parabolicWalk n k).1 := by
  induction k with
  | zero => show n * 0 = ((0 : Nat) : Int) * 1; rw [Int.natCast_zero]; constructive_ring
  | succ k ih =>
    show n * ((parabolicWalk n k).1 + n * (parabolicWalk n k).2) =
      ((k + 1 : Nat) : Int) * (n * (parabolicWalk n k).1)
    have e : n * ((parabolicWalk n k).1 + n * (parabolicWalk n k).2) =
        n * (parabolicWalk n k).1 + n * (n * (parabolicWalk n k).2) := by constructive_ring
    rw [e, ih, Int.natCast_succ]; constructive_ring

end DerivingTheSplit

/-! ## AX. Round 55: testing the quarks (Dec 20, 2026)
The cone test reads only how the square-root masses lean against the diagonal, not their common size. -/

section QuarkTest

/-- **A common factor never moves a family on or off the cone.** Plain words: Koide's test asks whether three times
the sum of the squared square-root masses less twice the square of their sum is zero (on the cone), positive (outside
it) or negative (inside). Multiply all three square-root masses by one number c and that quantity is multiplied by
c², which is never negative, so the answer is the same. Moving the scale at which quark masses are quoted multiplies
every mass of a family by one common factor in the MS-bar scheme, so a family's place against the cone does not depend
on which common scale is used. Formally: 3Σ(c·eₖ)² − 2(Σ c·eₖ)² = c²·(3Σeₖ² − 2(Σeₖ)²). -/
theorem cone_test_scale_free (c e0 e1 e2 : Int) :
    3 * ((c * e0) * (c * e0) + (c * e1) * (c * e1) + (c * e2) * (c * e2)) -
        2 * ((c * e0 + c * e1 + c * e2) * (c * e0 + c * e1 + c * e2)) =
      c * c * (3 * (e0 * e0 + e1 * e1 + e2 * e2) - 2 * ((e0 + e1 + e2) * (e0 + e1 + e2))) := by
  constructive_ring

end QuarkTest

/-! ## AY. Round 57: deriving the charges (Dec 20, 2026)
A state fills some of the three colour slots; charge adds over the filled slots and is the same in each. -/

section DerivingTheCharges

/-- The eight fillings of three colour slots, each filled (true) or empty (false). -/
def slotFillings : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)

/-- How many of the three slots a filling fills. -/
def filledCount (f : Bool × Bool × Bool) : Nat :=
  (if f.1 then 1 else 0) + (if f.2.1 then 1 else 0) + (if f.2.2 then 1 else 0)

/-- The shift on fillings: each slot's content moves to the next slot, round 44's X. -/
def shiftFilling (f : Bool × Bool × Bool) : Bool × Bool × Bool := (f.2.2, f.1, f.2.1)

/-- **The fillings come one, three, three, one.** Plain words: of the eight ways to fill three slots, one fills none,
three fill one, three fill two and one fills all three: the counts of one generation's states by charge. Formally:
the number of fillings with j slots filled is 1, 3, 3, 1 for j = 0, 1, 2, 3. -/
theorem slot_fillings_by_size :
    [0, 1, 2, 3].map (fun j => (slotFillings.filter fun f => decide (filledCount f = j)).length) = [1, 3, 3, 1] := by
  decide

/-- **Colourless exactly when empty or full.** Plain words: the shift, which colour's turns use to move one slot to
the next, leaves a filling unchanged only when no slot or every slot is filled; every other filling it moves. So the
fillings colour cannot tell apart are the empty one and the full one, the leptons' places. Formally: for each of the
eight fillings, shiftFilling f = f exactly when filledCount f is 0 or 3. -/
theorem shift_fixes_iff_empty_or_full :
    slotFillings.all (fun f => decide (shiftFilling f = f) == (filledCount f == 0 || filledCount f == 3)) = true := by
  decide

/-- **A coloured filling comes in three.** Plain words: shift a filling with one or two slots filled and it visits
three different fillings before it comes back, all with the same number filled: three colours of one state. Formally:
for each filling with 1 or 2 slots filled, f, shift f and shift² f are distinct, shift³ f = f, and all three have the
same count. -/
theorem coloured_fillings_come_in_threes :
    slotFillings.all (fun f => (filledCount f == 0 || filledCount f == 3) ||
      (shiftFilling f != f && shiftFilling (shiftFilling f) != f &&
        shiftFilling (shiftFilling f) != shiftFilling f &&
        shiftFilling (shiftFilling (shiftFilling f)) == f &&
        filledCount (shiftFilling f) == filledCount f &&
        filledCount (shiftFilling (shiftFilling f)) == filledCount f)) = true := by
  decide

/-- **Each slot carries a third.** Plain words: if a charge, counted in thirds of the electron's, is the same in every
slot (the shift keeps it) and the three slots together carry the electron's −3 thirds, then each slot carries −1
third. A filling with j slots filled then carries −j thirds: 0, −1/3, −2/3, −1. Formally: for q : Fin 3 → Int with
q (i + 1) = q i for all i and q 0 + q 1 + q 2 = −3, q i = −1 for every i. -/
theorem slot_charge_is_a_third (q : Fin 3 → Int) (hshift : ∀ i : Fin 3, q (i + 1) = q i)
    (htotal : q 0 + q 1 + q 2 = -3) (i : Fin 3) : q i = -1 := by
  have h1 : q 1 = q 0 := hshift 0
  have h2 : q 2 = q 0 := by
    have := hshift 1
    have e : (1 : Fin 3) + 1 = 2 := by decide
    rw [e] at this; rw [this, h1]
  have h3 : (3 : Int) * q 0 = 3 * (-1) := by
    rw [h1, h2] at htotal
    have e : (3 : Int) * q 0 = q 0 + q 0 + q 0 := by constructive_ring
    rw [e, htotal]; decide
  have h0 : q 0 = -1 := Int.eq_of_mul_eq_mul_left (by decide) h3
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, h1, h0]
  | ⟨2, _⟩ => rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, h2, h0]

end DerivingTheCharges

/-! ## AZ. Round 59: do the quarks set the leptons' phase? (Dec 21, 2026; rests on proposed axiom 8, withdrawn)
The electron's full cell split into its two quark-shaped pieces, and the meeting of those pieces on the quarter-turn
dial. -/

section QuarkPhase

/-- **Two complementary pieces meet to the whole, moved across by their pair pick.** Plain words: split the three
colour slots into j filled and 3 − j filled, charge shares j/3 and (3 − j)/3. On the quarter-turn dial a meeting is
a + b + i·a·b: the side picks add to the whole charge, one, and the pair pick a·b is the part moved across. Counted in
ninths, the meeting is 9 along and j(3 − j) across; its lift, (3 + j·i)(3 + (3 − j)·i), is 9 − j(3 − j) along and
9 across, the pair pick showing as the shortfall along. Formally: with a = 3j and b = 3(3 − j) (shares in ninths),
(a + b, a·b/9) = (9, j(3 − j)) and (3·3 − j(3 − j), 3(3 − j) + 3j) = (9 − j(3 − j), 9). -/
theorem complementary_pieces_meet (j : Int) :
    (3 * j + 3 * (3 - j), j * (3 - j)) = (9, j * (3 - j)) ∧
      (3 * 3 - j * (3 - j), 3 * (3 - j) + j * 3) = (9 - j * (3 - j), 9) := by
  constructor
  · have e : 3 * j + 3 * (3 - j) = 9 := by constructive_ring
    rw [e]
  · have e : 3 * (3 - j) + j * 3 = 9 := by constructive_ring
    have e2 : (3 : Int) * 3 = 9 := by decide
    rw [e, e2]

/-- **The pair pick is two ninths for both quark splits.** Plain words: the full cell splits as empty with full, one
with two, or two with one; the pair pick, in ninths, is 0, 2, 2, 0. Both quark-shaped splits give 2/9, the leptons'
phase in radians if the electron's tick walks it; the empty-with-full split gives nothing. Formally: j(3 − j) for
j = 0, 1, 2, 3 is 0, 2, 2, 0. -/
theorem complementary_pair_picks : [0, 1, 2, 3].map (fun j : Nat => j * (3 - j)) = [0, 2, 2, 0] := by decide

end QuarkPhase

/-! ## BA. Round 62: two gears (Dec 21, 2026; rests on proposed axiom 8, withdrawn)
A gear that clicks a quarter turn and a gear that clicks a third, turning together. -/

section TwoGears

/-- **Two gears reach twelve places.** Plain words: let one gear click a quarter of a turn and the other a third, and
count n clicks of each; the pair of places (n mod 4, n mod 3) runs through all twelve pairs before it repeats, each
once, because 4 and 3 share no factor. So the two gears together mark twelve places 30° apart. Formally: the map
n ↦ (n mod 4, n mod 3) on 0, …, 11 hits each of the twelve pairs exactly once. -/
theorem two_gears_reach_twelve :
    ((List.range 4).flatMap fun a => (List.range 3).map fun b => (a, b)).all
      (fun p => decide (((List.range 12).filter fun n => decide ((n % 4, n % 3) = p)).length = 1)) = true := by
  decide

/-- **The two clicks differ by a twelfth.** Plain words: a quarter turn less a third of a turn is minus a twelfth, so
one click forward on the quarter gear and one back on the third gear moves by one twelfth of a turn, 30°: the two
gears' clicks make the twelve-place clock's click. Formally, in twelfths of a turn: 3 − 4 = −1. -/
theorem gear_clicks_differ_by_a_twelfth : (3 : Int) - 4 = -1 := by decide

end TwoGears

/-! ## BB. Round 63: free and bound (Dec 21, 2026; rests on proposed axiom 8, withdrawn)
Which fillings of the colour slots the colour shift leaves alone. -/

section FreeAndBound

/-- **Left alone by colour exactly when the charge is whole.** Plain words: the colour shift leaves a filling of the
three slots as it is exactly when the number of filled slots is a multiple of three, that is, exactly when its charge,
a third per filled slot, is a whole number of the electron's: 0 or −1. Those are the states whose reading does not
depend on which colour they are in, the ones that can be read alone; every state with a fraction of a charge is moved
by colour. Formally: for each of the eight fillings, shiftFilling f = f exactly when filledCount f % 3 = 0. -/
theorem shift_fixed_iff_whole_charge :
    slotFillings.all (fun f => decide (shiftFilling f = f) == (filledCount f % 3 == 0)) = true := by decide

end FreeAndBound

/-! ## BC. Round 65: triality from the clock and the shift (Dec 21, 2026)
The centre of round 44's clock-and-shift group acting on the fillings of the three colour slots. -/

section Triality

/-- The shift undone: slot s takes what slot s + 1 held, so `unshiftFilling (shiftFilling f) = f`. -/
def unshiftFilling (f : Bool × Bool × Bool) : Bool × Bool × Bool := (f.2.1, f.2.2, f.1)

/-- The clock's turn on a filling, in third-turns: round 44's clock turns slot n by n third-turns
(`clockZ` = diag(1, ω, ω²)), and the turns of a filling's filled slots multiply, so their counts add. -/
def clockThirds (f : Bool × Bool × Bool) : Nat :=
  (if f.2.1 then 1 else 0) + (if f.2.2 then 2 else 0)

/-- **The centre turns a filling by its count of filled slots.** Plain words: clock-then-shift and shift-then-clock
differ by a turn that is the same for every slot, a whole third-turn (`clock_shift_third_turn`); on a filling of the
three colour slots this turn is as many third-turns as the filling has filled slots. That count, taken in thirds, is
triality: the empty and full fillings are left alone, one filled slot is turned a third, two are turned two thirds.
So the centre leaves a filling alone exactly when its charge, a third per filled slot, is whole. Formally: for each of
the eight fillings, unshiftFilling undoes shiftFilling, and the clock's turn on the filling less its turn on the
filling shifted back is filledCount f third-turns, counted mod 3. -/
theorem centre_turns_by_filled_count :
    slotFillings.all (fun f => unshiftFilling (shiftFilling f) == f &&
      ((clockThirds f + 6 - clockThirds (unshiftFilling f)) % 3 == filledCount f % 3)) = true := by decide

end Triality

/-! ## BD. Round 66: charge as the centre's turn (Dec 21, 2026)
Charge read as the colour centre's turn: on the circle it adds up to whole units; on the helix it adds outright. -/

section ChargeAsTurn

/-- The colour centre's turn on a filling, in thirds of a turn round the circle (round 65). -/
def centreThirds (f : Bool × Bool × Bool) : Nat := (clockThirds f + 6 - clockThirds (unshiftFilling f)) % 3

/-- Two fillings put together, slot by slot. -/
def fillUnion (f g : Bool × Bool × Bool) : Bool × Bool × Bool := (f.1 || g.1, f.2.1 || g.2.1, f.2.2 || g.2.2)

/-- Two fillings with no slot in common. -/
def fillDisjoint (f g : Bool × Bool × Bool) : Bool := !(f.1 && g.1) && !(f.2.1 && g.2.1) && !(f.2.2 && g.2.2)

/-- **The centre's turns add round the circle.** Plain words: put two fillings with no slot in common together, and
the colour centre turns the result by the sum of their two turns, counted round the circle in thirds. So charge,
read as minus that turn, adds over the slots up to whole units, from the clock and the shift alone, with no adding
assumed. Formally: for every two disjoint fillings f and g of the three slots,
centreThirds (fillUnion f g) = (centreThirds f + centreThirds g) mod 3. -/
theorem centre_turn_adds :
    slotFillings.all (fun f => slotFillings.all (fun g =>
      !fillDisjoint f g || centreThirds (fillUnion f g) == (centreThirds f + centreThirds g) % 3)) = true := by
  decide

/-- **On the helix the turn adds outright, and the full filling is one whole turn.** Plain words: built one slot at
a time, each step is one meeting of the centre with one slot, a third of a turn read as its smallest turn; counted up
the helix instead of round the circle, a filling's turn is its number of filled slots in thirds. That count adds for
fillings with no slot in common, wraps round the circle to the centre's turn, and the full filling is exactly three
thirds, one whole turn: the electron's charge is the turn's own unit, up to its sign. Formally: for every filling f,
centreThirds f = filledCount f mod 3; for disjoint f and g, filledCount (fillUnion f g) = filledCount f + filledCount
g; and filledCount of the full filling is 3. -/
theorem helix_turn_adds_and_wraps_to_centre :
    slotFillings.all (fun f => centreThirds f == filledCount f % 3 && slotFillings.all (fun g =>
      !fillDisjoint f g || filledCount (fillUnion f g) == filledCount f + filledCount g)) = true ∧
    filledCount (true, true, true) = 3 := by
  decide

end ChargeAsTurn

end OwnZeroTick

namespace Moves.Limits
open Bracket Moves.ProofGolf.Alternating

/-- **The radian clock's turn round the ring, to six places.** Plain words: a tick of 2/9 of a radian per hop turns the
ring of three by 2/3 of a radian, and the expression language's own cosine, a bracket of fractions, puts cos(2/3) between
0.785887 and 0.785888, inside the band 0.785858 to 0.785889 that the charged leptons' measured masses give for
cos 3φ (round 47 of page 4.4.29.32.1.4). Formally: 0.785887 ≤ cos(2/3) ≤ 0.785888. -/
theorem cos_two_thirds_six_places : ofRat (785887 / 1000000 : Fraction) ≤ cos (2 / 3 : Fraction) ∧
    cos (2 / 3 : Fraction) ≤ ofRat (785888 / 1000000 : Fraction) := by
  constructor
  · apply yield_lower_bound_of_limit_by_every_upper_bracket_end
    intro m
    have hs : (785887 / 1000000 : Fraction) ≤
        altSum (cosTerm (2 / 3 : Fraction)) (2 * cosStart (2 / 3 : Fraction) + 2 * 3) := by decide +kernel
    have := (cos (2 / 3 : Fraction)).lo_le_hi_any 3 m
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_lo] at this
    exact OrderedFieldFacts.le_trans hs this
  · apply yield_upper_bound_of_limit_by_every_lower_bracket_end
    intro m
    have hu : altSum (cosTerm (2 / 3 : Fraction)) (2 * cosStart (2 / 3 : Fraction) + (2 * 3 + 1)) ≤
        (785888 / 1000000 : Fraction) := by decide +kernel
    have := (cos (2 / 3 : Fraction)).lo_le_hi_any m 3
    simp only [cos] at this ⊢; rw [ofAlternatingFrom_hi] at this
    exact OrderedFieldFacts.le_trans this hu

end Moves.Limits
