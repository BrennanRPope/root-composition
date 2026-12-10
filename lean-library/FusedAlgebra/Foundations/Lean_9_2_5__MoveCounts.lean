/-
  FusedAlgebra.Foundations.Lean_9_2_5__MoveCounts: the order try_moves follows (tree 9.2.5)
  ========================================================================================

  Written by `tools/move_counts.py` from the register in `Lean_9_2_5__MoveExamples`; do not edit by hand. Each row is
  a move's name, the tactic `try_moves` runs for it, and its use count across the proof language's files. Most used
  first; ties keep the register's order (the measured order for the tactics, then the rest). Every move is listed,
  including candidates with no uses yet (Brennan, Dec 10, 2026: "I'd rather just have it on the in the tactic as a
  try now, even if it's 0 uses so far").
-/

namespace Moves.TryMoves

/-- (move, the tactic tried for it, uses), most used first. -/
def moveTable : List (String × String × Nat) := [
  ("lift [camera]", "first | (apply Moves.lift_compose <;> first | assumption | grind) | (rw [Moves.lift_compose] <;> grind)", 17),
  ("fold [camera]", "first | (apply Moves.Veneer.fold_is_chain <;> first | assumption | grind) | (rw [Moves.Veneer.fold_is_chain] <;> grind) | (apply Moves.Borrowed.fold_append <;> first | assumption | grind) | (rw [Moves.Borrowed.fold_append] <;> grind)", 17),
  ("stretch [query]", "first | (apply Moves.stretch_lift <;> first | assumption | grind) | (rw [Moves.stretch_lift] <;> grind) | (apply Moves.stretch_comp <;> first | assumption | grind) | (rw [Moves.stretch_comp] <;> grind)", 15),
  ("compose rules [camera]", "first | (apply Moves.compose_assoc <;> first | assumption | grind) | (rw [Moves.compose_assoc] <;> grind) | (apply Moves.compose_comm <;> first | assumption | grind) | (rw [Moves.compose_comm] <;> grind) | (apply Moves.compose_zero <;> first | assumption | grind) | (rw [Moves.compose_zero] <;> grind)", 15),
  ("regroup [camera]", "first | (apply Moves.regroup <;> first | assumption | grind) | (rw [Moves.regroup] <;> grind)", 9),
  ("stretch_compose [query]", "first | (apply Moves.stretch_compose <;> first | assumption | grind) | (rw [Moves.stretch_compose] <;> grind)", 9),
  ("set the stretch aside [camera]", "(set_stretch_aside <;> grind)", 8),
  ("by_lines [camera]", "(by_lines <;> grind)", 7),
  ("by_lift [camera]", "first | (apply Moves.by_lift <;> first | assumption | grind) | (rw [Moves.by_lift] <;> grind)", 7),
  ("read [query]", "first | (apply Moves.read_lift <;> first | assumption | grind) | (rw [Moves.read_lift] <;> grind) | (apply Moves.read_comp <;> first | assumption | grind) | (rw [Moves.read_comp] <;> grind)", 6),
  ("turn [camera]", "first | (apply Moves.turn_turn <;> first | assumption | grind) | (rw [Moves.turn_turn] <;> grind) | (apply Moves.lift_turn <;> first | assumption | grind) | (rw [Moves.lift_turn] <;> grind)", 5),
  ("swap [camera]", "first | (apply Moves.swap <;> first | assumption | grind) | (rw [Moves.swap] <;> grind)", 4),
  ("split [both]", "first | (apply Moves.Shortcuts.size2_cmul <;> first | assumption | grind) | (rw [Moves.Shortcuts.size2_cmul] <;> grind) | (apply Moves.Shortcuts.turn_cmul <;> first | assumption | grind) | (rw [Moves.Shortcuts.turn_cmul] <;> grind) | (apply Moves.Shortcuts.relative_turn <;> first | assumption | grind) | (rw [Moves.Shortcuts.relative_turn] <;> grind)", 4),
  ("morph [query]", "first | (apply Moves.Animate.morph <;> first | assumption | grind) | (rw [Moves.Animate.morph] <;> grind) | (apply Moves.Animate.morph_frames <;> first | assumption | grind) | (rw [Moves.Animate.morph_frames] <;> grind)", 4),
  ("circ_ac [camera]", "circ_ac", 3),
  ("carry [both]", "(carry <;> grind)", 3),
  ("climb [camera]", "first | (apply Moves.lift_climb <;> first | assumption | grind) | (rw [Moves.lift_climb] <;> grind)", 3),
  ("test after [rule]", "first | (apply Moves.CameraQuery.test_after <;> first | assumption | grind) | (rw [Moves.CameraQuery.test_after] <;> grind) | (apply Moves.CameraQuery.test_after_eq <;> first | assumption | grind) | (rw [Moves.CameraQuery.test_after_eq] <;> grind) | (apply Moves.CameraQuery.lift_keeps_eq <;> first | assumption | grind) | (rw [Moves.CameraQuery.lift_keeps_eq] <;> grind) | (apply Moves.CameraQuery.turn_keeps_eq <;> first | assumption | grind) | (rw [Moves.CameraQuery.turn_keeps_eq] <;> grind)", 3),
  ("swap across [camera]", "first | (apply Moves.Borrowed.swap_across <;> first | assumption | grind) | (rw [Moves.Borrowed.swap_across] <;> grind) | (apply Moves.Borrowed.comm_iff_cross <;> first | assumption | grind) | (rw [Moves.Borrowed.comm_iff_cross] <;> grind)", 3),
  ("by_slopes [both]", "(by_slopes <;> grind)", 2),
  ("collapse [camera]", "first | (apply Moves.collapse_left <;> first | assumption | grind) | (rw [Moves.collapse_left] <;> grind) | (apply Moves.collapse_right <;> first | assumption | grind) | (rw [Moves.collapse_right] <;> grind)", 2),
  ("apply [query]", "first | (apply Moves.compose_apply <;> first | assumption | grind) | (rw [Moves.compose_apply] <;> grind)", 2),
  ("solve [query]", "first | (apply Moves.solve <;> first | assumption | grind) | (rw [Moves.solve] <;> grind)", 2),
  ("unnest [camera]", "first | (apply Moves.Veneer.unnest_fold <;> first | assumption | grind) | (rw [Moves.Veneer.unnest_fold] <;> grind) | (apply Moves.Veneer.unnest_blocks <;> first | assumption | grind) | (rw [Moves.Veneer.unnest_blocks] <;> grind)", 2),
  ("probe [query]", "first | (apply Moves.Veneer.probe <;> first | assumption | grind) | (rw [Moves.Veneer.probe] <;> grind) | (apply Moves.Veneer.probe_wall <;> first | assumption | grind) | (rw [Moves.Veneer.probe_wall] <;> grind)", 2),
  ("drop [query]", "first | (apply Moves.Missing.drop <;> first | assumption | grind) | (rw [Moves.Missing.drop] <;> grind) | (apply Moves.Missing.drop_size <;> first | assumption | grind) | (rw [Moves.Missing.drop_size] <;> grind)", 2),
  ("discriminate [query]", "first | (apply Moves.Missing.discriminate <;> first | assumption | grind) | (rw [Moves.Missing.discriminate] <;> grind) | (apply Moves.Missing.discriminate_above <;> first | assumption | grind) | (rw [Moves.Missing.discriminate_above] <;> grind) | (apply Moves.Missing.discriminate_stretch <;> first | assumption | grind) | (rw [Moves.Missing.discriminate_stretch] <;> grind)", 2),
  ("descent [rule]", "first | (apply Moves.Missing.descent <;> first | assumption | grind) | (rw [Moves.Missing.descent] <;> grind) | (apply Moves.Missing.descent_pos <;> first | assumption | grind) | (rw [Moves.Missing.descent_pos] <;> grind)", 2),
  ("hull [query]", "first | (apply Moves.Curves.hull_above <;> first | assumption | grind) | (rw [Moves.Curves.hull_above] <;> grind) | (apply Moves.Curves.hull_below <;> first | assumption | grind) | (rw [Moves.Curves.hull_below] <;> grind) | (apply Moves.Curves.hull_bezier_below <;> first | assumption | grind) | (rw [Moves.Curves.hull_bezier_below] <;> grind) | (apply Moves.Curves.hull_bezier_above <;> first | assumption | grind) | (rw [Moves.Curves.hull_bezier_above] <;> grind)", 2),
  ("moves_normalize [camera]", "(moves_normalize <;> first | circ_ac | grind)", 1),
  ("absorb [query]", "first | (apply Moves.absorb <;> first | assumption | grind) | (rw [Moves.absorb] <;> grind)", 1),
  ("flatten [camera]", "first | (apply Moves.flatten <;> first | assumption | grind) | (rw [Moves.flatten] <;> grind) | (apply Moves.iter_add <;> first | assumption | grind) | (rw [Moves.iter_add] <;> grind)", 1),
  ("join [query]", "first | (apply Moves.Shortcuts.chain_bound <;> first | assumption | grind) | (rw [Moves.Shortcuts.chain_bound] <;> grind) | (apply Moves.Shortcuts.join_above <;> first | assumption | grind) | (rw [Moves.Shortcuts.join_above] <;> grind) | (apply Moves.Shortcuts.join_below <;> first | assumption | grind) | (rw [Moves.Shortcuts.join_below] <;> grind)", 1),
  ("is unimodal [query]", "first | (apply Moves.Shortcuts.is_unimodal <;> first | assumption | grind) | (rw [Moves.Shortcuts.is_unimodal] <;> grind)", 1),
  ("yield bound by peak [query]", "first | (apply Moves.Shortcuts.yield_bound_by_peak <;> first | assumption | grind) | (rw [Moves.Shortcuts.yield_bound_by_peak] <;> grind)", 1),
  ("GROUP BY [query]", "first | (apply Moves.Borrowed.chain_groupBy <;> first | assumption | grind) | (rw [Moves.Borrowed.chain_groupBy] <;> grind)", 1),
  ("zip [camera]", "first | (apply Moves.Veneer.zip_fold' <;> first | assumption | grind) | (rw [Moves.Veneer.zip_fold'] <;> grind) | (apply Moves.Borrowed.zip_fold <;> first | assumption | grind) | (rw [Moves.Borrowed.zip_fold] <;> grind)", 1),
  ("guard [query]", "first | (apply Moves.Borrowed.guard_fold <;> first | assumption | grind) | (rw [Moves.Borrowed.guard_fold] <;> grind) | (apply Moves.Borrowed.guard_off_wall <;> first | assumption | grind) | (rw [Moves.Borrowed.guard_off_wall] <;> grind) | (apply Moves.Borrowed.guard_pos_slope <;> first | assumption | grind) | (rw [Moves.Borrowed.guard_pos_slope] <;> grind)", 1),
  ("scan [query]", "first | (apply Moves.Veneer.scan_guard <;> first | assumption | grind) | (rw [Moves.Veneer.scan_guard] <;> grind) | (apply Moves.Veneer.scan_guard' <;> first | assumption | grind) | (rw [Moves.Veneer.scan_guard'] <;> grind)", 1),
  ("unwrap [camera]", "first | (apply Moves.Animate.unwrap <;> first | assumption | grind) | (rw [Moves.Animate.unwrap] <;> grind) | (apply Moves.Animate.unwrap_walk <;> first | assumption | grind) | (rw [Moves.Animate.unwrap_walk] <;> grind)", 1),
  ("push [camera]", "first | (apply Moves.Curves.push <;> first | assumption | grind) | (rw [Moves.Curves.push] <;> grind)", 1),
  ("by_numbers [camera]", "(by_numbers <;> grind)", 0),
  ("swap_middle [camera]", "first | (apply Moves.swap_middle <;> first | assumption | grind) | (rw [Moves.swap_middle] <;> grind)", 0),
  ("undo test [query]", "first | (apply Moves.undoes_iff <;> first | assumption | grind) | (rw [Moves.undoes_iff] <;> grind)", 0),
  ("stretch_climb [query]", "first | (apply Moves.stretch_climb <;> first | assumption | grind) | (rw [Moves.stretch_climb] <;> grind)", 0),
  ("shrink [query]", "first | (apply Moves.shrink_undo <;> first | assumption | grind) | (rw [Moves.shrink_undo] <;> grind)", 0),
  ("no_twist [camera]", "first | (apply Moves.no_twist <;> first | assumption | grind) | (rw [Moves.no_twist] <;> grind)", 0),
  ("bend [query]", "first | (apply Moves.Shortcuts.bend_double <;> first | assumption | grind) | (rw [Moves.Shortcuts.bend_double] <;> grind) | (apply Moves.Shortcuts.bend_relative <;> first | assumption | grind) | (rw [Moves.Shortcuts.bend_relative] <;> grind) | (apply Moves.Shortcuts.bend_from_turn <;> first | assumption | grind) | (rw [Moves.Shortcuts.bend_from_turn] <;> grind)", 0),
  ("is end peaked [query]", "first | (apply Moves.Shortcuts.is_end_peaked <;> first | assumption | grind) | (rw [Moves.Shortcuts.is_end_peaked] <;> grind)", 0),
  ("yield bound by end [query]", "first | (apply Moves.Shortcuts.yield_bound_by_end <;> first | assumption | grind) | (rw [Moves.Shortcuts.yield_bound_by_end] <;> grind)", 0),
  ("map [camera]", "first | (apply Moves.Veneer.map_fold <;> first | assumption | grind) | (rw [Moves.Veneer.map_fold] <;> grind)", 0),
  ("filter [query]", "first | (apply Moves.Veneer.filter_guard <;> first | assumption | grind) | (rw [Moves.Veneer.filter_guard] <;> grind)", 0),
  ("fuse [camera]", "first | (apply Moves.Borrowed.fuse <;> first | assumption | grind) | (rw [Moves.Borrowed.fuse] <;> grind)", 0),
  ("clamp [query]", "first | (apply Moves.Borrowed.guard_chance <;> first | assumption | grind) | (rw [Moves.Borrowed.guard_chance] <;> grind)", 0),
  ("cut [camera]", "first | (apply Moves.Veneer.cut <;> first | assumption | grind) | (rw [Moves.Veneer.cut] <;> grind) | (apply Moves.Veneer.cut_while <;> first | assumption | grind) | (rw [Moves.Veneer.cut_while] <;> grind)", 0),
  ("pin [query]", "first | (apply Moves.Borrowed.pin <;> first | assumption | grind) | (rw [Moves.Borrowed.pin] <;> grind)", 0),
  ("defer [camera]", "first | (apply Moves.Borrowed.defer_solve <;> first | assumption | grind) | (rw [Moves.Borrowed.defer_solve] <;> grind) | (apply Moves.Borrowed.defer_compose <;> first | assumption | grind) | (rw [Moves.Borrowed.defer_compose] <;> grind) | (apply Moves.Borrowed.defer_reads <;> first | assumption | grind) | (rw [Moves.Borrowed.defer_reads] <;> grind)", 0),
  ("bracket [query]", "first | (apply Moves.Borrowed.bracket <;> first | assumption | grind) | (rw [Moves.Borrowed.bracket] <;> grind)", 0),
  ("halve [camera]", "first | (apply Moves.Borrowed.halve <;> first | assumption | grind) | (rw [Moves.Borrowed.halve] <;> grind)", 0),
  ("decline [query]", "first | (apply Moves.Borrowed.decline_some <;> first | assumption | grind) | (rw [Moves.Borrowed.decline_some] <;> grind) | (apply Moves.Borrowed.decline_none <;> first | assumption | grind) | (rw [Moves.Borrowed.decline_none] <;> grind)", 0),
  ("unroll [query]", "first | (apply Moves.Borrowed.unroll_add <;> first | assumption | grind) | (rw [Moves.Borrowed.unroll_add] <;> grind) | (apply Moves.Borrowed.unroll_stretch <;> first | assumption | grind) | (rw [Moves.Borrowed.unroll_stretch] <;> grind) | (apply Moves.Borrowed.guard_unroll <;> first | assumption | grind) | (rw [Moves.Borrowed.guard_unroll] <;> grind)", 0),
  ("swizzle [camera]", "first | (apply Moves.Borrowed.swizzle_twice <;> first | assumption | grind) | (rw [Moves.Borrowed.swizzle_twice] <;> grind) | (apply Moves.Borrowed.swizzle_size <;> first | assumption | grind) | (rw [Moves.Borrowed.swizzle_size] <;> grind) | (apply Moves.Borrowed.swizzle_cmul <;> first | assumption | grind) | (rw [Moves.Borrowed.swizzle_cmul] <;> grind)", 0),
  ("slide [camera]", "first | (apply Moves.Animate.slide_by_stretch <;> first | assumption | grind) | (rw [Moves.Animate.slide_by_stretch] <;> grind) | (apply Moves.Animate.slide_to_wall <;> first | assumption | grind) | (rw [Moves.Animate.slide_to_wall] <;> grind)", 0),
  ("zoom [camera]", "first | (apply Moves.Animate.zoom <;> first | assumption | grind) | (rw [Moves.Animate.zoom] <;> grind)", 0),
  ("bisect [query]", "first | (apply Moves.Curves.bisect <;> first | assumption | grind) | (rw [Moves.Curves.bisect] <;> grind) | (apply Moves.Curves.bisect_find <;> first | assumption | grind) | (rw [Moves.Curves.bisect_find] <;> grind)", 0)]

end Moves.TryMoves
