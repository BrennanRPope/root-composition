/-
  3.3.3.4.36 One shared action, and the straight pull
  ===================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_36__one-shared-action/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Two things share one action S, a whole number for each place here with each place there. An action by the gap, S(x, y) = φ(x − y), is one of these.
  1. The piece. `sharedAction_equal_own_parts_add_sharedStep`: let each side stand at one of two places. The action is then a part for each side, and one step that both
     share only if both have moved. `opposite_push_on_each_side_of_gap_action`: by the gap, the two sides' pushes are equal and opposite.
  2. Clocks. `pull_straight_in_steps_of_sharedStep`: if two clocks' ticks hide their order on the table that S gives, for all places and own amounts, each pull is
     straight in strides of any step they share. `pull_has_no_signal_when_order_hidden_on_sharedAction`: straight all the way down where two shared steps have no common
     measure but one. `order_hidden_on_sharedAction_if_and_only_if_pair_tick_local`: and there the demand is ensemble additivity again.
  3. The miss. `periodic_pull_hides_order_when_sharedSteps_are_multiples`, `odd_or_even_pull_hides_order_on_squared_gap`: if all shared steps are even, a pull that
     asks only "odd or even?" passes, and it is bent.
  4. The full list, for a pull that reads one gap. `one_gap_pull_hides_order_if_and_only_if_straight_in_strides_and_in_amounts`: with every shared step a multiple of g, and g made from two of them,
     the pull hides the order exactly when it is straight in strides of g and in strides of whatever it adds for one of them.
  5. Arrows. `tie_of_shared_action`: turn a pair's arrow by S, and the same shared step is what ties it.

  Assumed in 2 to 4, and not derived: that both clocks tick on the table page by page. Not used: that a pull sends no signal, ensemble additivity, core result 2.11.
-/
import CausalComposition.Topics.Lean_3_3_3_4_35__LogOfEvents

namespace OneSharedAction

open HiddenOrderGivesThePull OwnZeroTick

variable {A B X : Type}

/-! ## 1. What two things share in one action -/

/-- **The step that two sides share.** Plain words: how much the push on this side changes when the other side moves. Shape: how far a little square of four values
fails to close. Formally: S(a′, b′) − S(a, b′) − (S(a′, b) − S(a, b)). -/
def sharedStep (S : A → B → Int) (a a' : A) (b b' : B) : Int := S a' b' - S a b' - (S a' b - S a b)

/-- Standing at the one place or, once moved, at the other. -/
def placeOnceMoved (a a' : A) (moved : Bool) : A := if moved then a' else a

/-- **One action is a part for each side and one shared step.** Plain words: let each side stand at one of two places. What the action gains when this side moves is this
side's part, what it gains when the other moves is the other's. If both move there is one thing more, and it belongs to neither alone. Shape: three corners of a square
lay a flat sheet, and the shared step is the height of the fourth corner over it. Formally: S = S(a, b) + own part here + own part there + `sharedStep` if both moved. -/
theorem sharedAction_equal_own_parts_add_sharedStep (S : A → B → Int) (a a' : A) (b b' : B) (here there : Bool) :
    S (placeOnceMoved a a' here) (placeOnceMoved b b' there) = S a b + (if here then S a' b - S a b else 0) + (if there then S a b' - S a b else 0) + if here && there then sharedStep S a a' b b' else 0 := by
  cases here <;> cases there <;> (simp only [placeOnceMoved, sharedStep, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]; constructive_ring)

/-- An action that goes by the gap between the two and by nothing else. -/
def byGap (φ : Int → Int) (x y : Int) : Int := φ (x - y)

/-- **By the gap, the two pushes are equal and opposite.** Plain words: move this side by s, then the other side by s. The gap is what it was, so the action is too: what the
one step gave, the other takes back. Shape: up a slope and down the same slope. Formally: (S(x + s, y) − S(x, y)) + (S(x + s, y + s) − S(x + s, y)) = 0. -/
theorem opposite_push_on_each_side_of_gap_action (φ : Int → Int) (x y s : Int) : (byGap φ (x + s) y - byGap φ x y) + (byGap φ (x + s) (y + s) - byGap φ (x + s) y) = 0 := by
  unfold byGap; rw [show x + s - (y + s) = x - y by constructive_ring]; constructive_ring

/-- By the gap, the shared step is how the push changes: minus the bend of φ. -/
theorem sharedStep_byGap_equal_minus_bend (φ : Int → Int) (x y : Int) : sharedStep (byGap φ) x (x + 1) y (y + 1) = -(φ (x - y + 1) - 2 * φ (x - y) + φ (x - y - 1)) := by
  unfold sharedStep byGap
  rw [show x + 1 - (y + 1) = x - y by constructive_ring, show x - (y + 1) = x - y - 1 by constructive_ring, show x + 1 - y = x - y + 1 by constructive_ring]; constructive_ring

/-! ## 2. What a shared action asks of a clock's pull -/

/-- **The table of a shared action.** What a reading here and a reading there hold together: an own amount for each, and the action of the two places where they were taken. -/
def actionTable {ι κ : Type} (D : StepCoords X) (S : A → B → Int) (x : ι → X) (y : κ → X) (a : ι → A) (b : κ → B) (near : ι) (far : κ) : X :=
  D.op (D.op (x near) (y far)) (D.ofSteps (S (a near) (b far)))

/-- **The ticks hide their order on what the action gives:** by the pull P here and the pull P′ there, page by page, for every own amount and wherever the readings were taken. -/
def OrderHiddenOnSharedAction (D : StepCoords X) (P P' : X → X → X → X) (S : A → B → Int) : Prop := ∀ (x y : Read → X) (a : Read → A) (b : Read → B),
  (tick D P' fun far => tick D P fun near => actionTable D S x y a b near far) = tick D P fun near => tick D P' (actionTable D S x y a b near)

/-- **A shared step moves a pull as much up as down.** Plain words: the far clock stood elsewhere at its reading before. A clock that goes on as it went counts "before"
backwards. So with one order the shared step is added to the readings here, with the other order it is taken away, and the pull has to come out the same distance from the middle.
Formally: with c the shared step and n, l, r nought or one for "taken after the move", Q(u + c(l − n), v + c(r − n)) + Q(u − c(l − n), v − c(r − n)) = 2Q(u, v). -/
theorem pull_changes_equal_up_and_down_by_sharedStep {D : StepCoords X} {P P' : X → X → X → X} (zero : KeepsZero D P) (zero_there : KeepsZero D P') {S : A → B → Int}
    (hidden : OrderHiddenOnSharedAction D P P' S) (a a' : A) (b b' : B) (now left right : Bool) (u v : Int) :
    let c (moved : Bool) := if moved then sharedStep S a a' b b' else 0
    pullInSteps D P (u + (c left - c now), v + (c right - c now)) + pullInSteps D P (u - (c left - c now), v - (c right - c now)) = pullInSteps D P (u, v) + pullInSteps D P (u, v) := by
  intro c
  let moved : Read → Bool := fun near => match near with | .before => false | .now => now | .left => left | .right => right
  let farMoved : Read → Bool := fun far => match far with | .before => true | .now => false | .left => false | .right => false
  let level : Read → Int := fun near => match near with | .before => 0 | .now => 0 | .left => u | .right => v
  let T := actionTable D S (fun near => D.ofSteps (level near - if moved near then S a' b - S a b else 0)) (fun far => D.ofSteps (-(S a b) - if farMoved far then S a b' - S a b else 0))
    (fun near => placeOnceMoved a a' (moved near)) (fun far => placeOnceMoved b b' (farMoved far))
  have entry (near far : Read) : D.toSteps (T near far) = level near + if moved near && farMoved far then sharedStep S a a' b b' else 0 := by
    show D.toSteps (actionTable ..) = _
    simp only [actionTable, D.to_op, D.to_of, sharedAction_equal_own_parts_add_sharedStep]
    constructive_ring
  have h : (tick D P' fun far => tick D P fun near => T near far) = tick D P fun near => tick D P' (T near) := hidden ..
  replace h := congrArg D.toSteps h
  simp only [toSteps_tick zero, toSteps_tick zero_there, entry, moved, farMoved, level, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_false, Int.add_zero, Int.sub_self, Int.mul_zero, Int.zero_add, Int.sub_zero] at h
  generalize pullInSteps D P' (0, 0) = rest at h
  show pullInSteps D P (u + ((if left then _ else 0) - if now then _ else 0), v + ((if right then _ else 0) - if now then _ else 0)) + pullInSteps D P (u - ((if left then _ else 0) - if now then _ else 0), v - ((if right then _ else 0) - if now then _ else 0)) = _
  generalize (if now then sharedStep S a a' b b' else 0) = n at h ⊢
  generalize (if left then sharedStep S a a' b b' else 0) = l at h ⊢
  generalize (if right then sharedStep S a a' b b' else 0) = r at h ⊢
  rw [show u + l - n = u + (l - n) by constructive_ring, show v + r - n = v + (r - n) by constructive_ring, show 2 * u - (u + l) + rest - (0 - n + rest) = u - (l - n) by constructive_ring,
    show 2 * v - (v + r) + rest - (0 - n + rest) = v - (r - n) by constructive_ring] at h
  constructive_linarith

/-- **A pull is straight in steps as long as any step the two share.** Plain words: start the pull anywhere and walk in strides of one shared step. Each stride left adds the same,
each stride right adds the same, wherever the walk is. Between the strides the action says nothing. Shape: a sheet that is ruled both ways and level along one diagonal is flat
(`one_step_midpoints_affine`). It is one argument for every action, by the gap or not. Formally: with c a shared step of S, Q(u + m·c, v + n·c) = Q(u, v) + m·(Q(u + c, v) − Q(u, v)) + n·(Q(u, v + c) − Q(u, v)). -/
theorem pull_straight_in_steps_of_sharedStep {D : StepCoords X} {P P' : X → X → X → X} (zero : KeepsZero D P) (zero_there : KeepsZero D P') {S : A → B → Int}
    (hidden : OrderHiddenOnSharedAction D P P' S) (a a' : A) (b b' : B) (u v m n : Int) :
    let c := sharedStep S a a' b b'
    pullInSteps D P (u + m * c, v + n * c) = pullInSteps D P (u, v) + m * (pullInSteps D P (u + c, v) - pullInSteps D P (u, v)) + n * (pullInSteps D P (u, v + c) - pullInSteps D P (u, v)) := by
  intro c
  have level := pull_changes_equal_up_and_down_by_sharedStep zero zero_there hidden a a' b b' false
  have line := one_step_midpoints_affine (fun w => pullInSteps D P (u + w.1 * c, v + w.2 * c))
    (fun m n => by
      have h := level true false (u + m * c) (v + n * c)
      simp only [Bool.false_eq_true, ite_true, ite_false, Int.sub_zero, Int.add_zero] at h
      rw [show u + (m + 1) * c = u + m * c + c by constructive_ring, show u + (m - 1) * c = u + m * c - c by constructive_ring]; exact h)
    (fun m n => by
      have h := level false true (u + m * c) (v + n * c)
      simp only [Bool.false_eq_true, ite_true, ite_false, Int.sub_zero, Int.add_zero] at h
      rw [show v + (n + 1) * c = v + n * c + c by constructive_ring, show v + (n - 1) * c = v + n * c - c by constructive_ring]; exact h)
    (by
      have h := level true true u v
      simp only [Bool.false_eq_true, ite_true, ite_false, Int.sub_zero] at h
      simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.neg_one_mul, ← Int.sub_eq_add_neg]; exact h) m n
  simpa only [Int.one_mul, Int.zero_mul, Int.add_zero] using line

/-- Up by c adds as much as down by c takes away, wherever one starts. -/
def EvenInStepsOf (f : Int → Int) (c : Int) : Prop := ∀ u, f (u + c) + f (u - c) = f u + f u

/-- Many strides on from u: where each stride of c adds the same, k of them add k times as much. Formally: f(u + k·c) = f(u) + k·(f(u + c) − f(u)). -/
theorem eq_add_mul_of_evenInStepsOf {f : Int → Int} {c : Int} (even : EvenInStepsOf f c) (u k : Int) : f (u + k * c) = f u + k * (f (u + c) - f u) := by
  have line := secondDiff_line (fun k => f (u + k * c)) (fun k => by
    have h := even (u + k * c)
    rw [show u + (k + 1) * c = u + k * c + c by constructive_ring, show u + (k - 1) * c = u + k * c - c by constructive_ring]; exact h) k
  simpa only [Int.one_mul, Int.zero_mul, Int.add_zero] using line

/-- **A walk in two kinds of stride adds up.** Plain words: if a rule rises evenly in strides of c, and evenly in strides of c′, then m strides of the one and n of the other add
m times what the one adds and n times what the other adds. Shape: from any point both strides lie on one line, since c′ strides of c and c strides of c′ end in the same place.
Formally: f(u + m·c + n·c′) = f(u) + m·(f(u + c) − f(u)) + n·(f(u + c′) − f(u)). -/
theorem eq_add_mul_add_mul_of_evenInStepsOf {f : Int → Int} {c c' : Int} (even : EvenInStepsOf f c) (even_in_other : EvenInStepsOf f c') (m n u : Int) :
    f (u + (m * c + n * c')) = f u + m * (f (u + c) - f u) + n * (f (u + c') - f u) := by
  by_cases still : c = 0
  · rw [still, Int.mul_zero, Int.zero_add, eq_add_mul_of_evenInStepsOf even_in_other, Int.add_zero, Int.sub_self, Int.mul_zero, Int.add_zero]
  · have shared (u : Int) : c' * (f (u + c) - f u) = c * (f (u + c') - f u) := by
      have one := eq_add_mul_of_evenInStepsOf even u c'; have other := eq_add_mul_of_evenInStepsOf even_in_other u c
      rw [Int.mul_comm c' c] at one
      constructive_linarith
    have rise : f (u + m * c + c) - f (u + m * c) = f (u + c) - f u := by
      rw [show u + m * c + c = u + (m + 1) * c by constructive_ring, eq_add_mul_of_evenInStepsOf even, eq_add_mul_of_evenInStepsOf even]; constructive_ring
    have rise' : f (u + m * c + c') - f (u + m * c) = f (u + c') - f u := Int.eq_of_mul_eq_mul_left still (by rw [← shared, rise, shared])
    rw [← Int.add_assoc, eq_add_mul_of_evenInStepsOf even_in_other, rise', eq_add_mul_of_evenInStepsOf even]

/-- **Two strides make every stride that can be walked with them.** Plain words: what rises evenly in strides of c and of c′ rises evenly in any stride made of some of each,
forward or back. Formally: `EvenInStepsOf f c` and `EvenInStepsOf f c′` give `EvenInStepsOf f (m·c + n·c′)`. -/
theorem evenInStepsOf_combination {f : Int → Int} {c c' : Int} (even : EvenInStepsOf f c) (even_in_other : EvenInStepsOf f c') (m n : Int) : EvenInStepsOf f (m * c + n * c') := by
  intro u
  have down := eq_add_mul_add_mul_of_evenInStepsOf even even_in_other (-m) (-n) u
  rw [show u + (-m * c + -n * c') = u - (m * c + n * c') by constructive_ring] at down
  rw [eq_add_mul_add_mul_of_evenInStepsOf even even_in_other, down]; constructive_ring

/-- **Where the shared steps have no common measure but one, only a straight pull hides the order.** Plain words: take two steps that the clocks share, at any places, and let some
of the one and some of the other, forward or back, make a single step. (If the clocks share a single step, that is enough by itself: take one of it and none of the other.) Then the pull is
straight all the way down. Formally: m·c + n·c′ = 1 for two shared steps of S gives `PairNoSignal (pullInSteps D P)`. -/
theorem pull_has_no_signal_when_order_hidden_on_sharedAction {D : StepCoords X} {P P' : X → X → X → X} (zero : KeepsZero D P) (zero_there : KeepsZero D P') {S : A → B → Int}
    (hidden : OrderHiddenOnSharedAction D P P' S) {a a' d d' : A} {b b' e e' : B} {m n : Int} (one : m * sharedStep S a a' b b' + n * sharedStep S d d' e e' = 1) :
    PairNoSignal (pullInSteps D P) := by
  have level (left right : Bool) (u v : Int) (a a' : A) (b b' : B) := pull_changes_equal_up_and_down_by_sharedStep zero zero_there hidden a a' b b' false left right u v
  simp only [Bool.false_eq_true, ite_false, Int.sub_zero] at level
  have unit {f : Int → Int} (even : ∀ (a a' : A) (b b' : B), EvenInStepsOf f (sharedStep S a a' b b')) : EvenInStepsOf f 1 := one ▸ evenInStepsOf_combination (even a a' b b') (even d d' e e') m n
  have line := one_step_midpoints_affine (pullInSteps D P)
    (fun u v => unit (f := fun u => pullInSteps D P (u, v)) (fun a a' b b' u => by simpa using level true false u v a a' b b') u)
    (fun u v => unit (f := fun v => pullInSteps D P (u, v)) (fun a a' b b' v => by simpa using level false true u v a a' b b') v)
    (unit (f := fun u => pullInSteps D P (u, u)) (fun a a' b b' u => by simpa using level true true u u a a' b b') 0)
  have flat : pullInSteps D P = fun w => pullInSteps D P (0, 0) + (pullInSteps D P (1, 0) - pullInSteps D P (0, 0)) * w.1 + (pullInSteps D P (0, 1) - pullInSteps D P (0, 0)) * w.2 := funext fun w => by
    have h : pullInSteps D P w = _ := line w.1 w.2
    rw [h]; constructive_ring
  rw [flat]; exact affine_pairNoSignal _ _ _

/-- **It is ensemble additivity again, seen from the action.** Plain words: take any action with two shared steps that have no common measure but one. Two clocks that tick page by page on what
it gives hide their order exactly when their pull adds up member by member, which is what core result 2.11 assumed until Dec 29, 2026. So the shared action takes out what was placed by hand, and asks no
less of the pull. Formally: `OrderHiddenOnSharedAction D P P S` exactly when `LocalPairTick (pullInSteps D P)`. -/
theorem order_hidden_on_sharedAction_if_and_only_if_pair_tick_local {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) {S : A → B → Int} {a a' d d' : A} {b b' e e' : B} {m n : Int}
    (one : m * sharedStep S a a' b b' + n * sharedStep S d d' e e' = 1) : OrderHiddenOnSharedAction D P P S ↔ LocalPairTick (pullInSteps D P) :=
  Iff.trans ⟨fun hidden => pull_has_no_signal_when_order_hidden_on_sharedAction zero zero hidden one, fun quiet _ _ _ _ => (tick_hides_order_if_and_only_if_pull_has_no_signal zero).2 quiet _⟩
    ((tick_hides_order_if_and_only_if_pull_has_no_signal zero).symm.trans (HiddenOrderAndAverages.tick_hides_order_if_and_only_if_pair_tick_local zero))

/-! ## 3. The miss: what lies between the shared steps -/

/-- **A habit finer than every shared step stays hidden.** Plain words: let every step that two sides share be a multiple of g, and let a pull come out the same whenever its gaps
change by multiples of g. Then no order ever shows, however bent the pull is within one g. Shape: a pattern that repeats like wallpaper, moved by whole repeats. Formally: if
S shares only multiples of g and Q(u + g·m, v + g·n) = Q(u, v), the two routes agree on every table of S. -/
theorem periodic_pull_hides_order_when_sharedSteps_are_multiples {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) {g : Int}
    (repeats : ∀ u v m n, pullInSteps D P (u + g * m, v + g * n) = pullInSteps D P (u, v)) {S : A → B → Int} (k : A → A → B → B → Int)
    (multiples : ∀ a a' b b', sharedStep S a a' b b' = g * k a a' b b') : OrderHiddenOnSharedAction D P P S := fun x y a b => by
  let t (near far : Read) : Int := D.toSteps (actionTable D S x y a b near far)
  let apart (near far : Read) : Int := k (a .now) (a near) (b .now) (b far)
  have square (near far : Read) : t near far = t near .now + t .now far - t .now .now + g * apart near far := by
    simp only [t, apart, actionTable, D.to_op, D.to_of]; rw [← multiples]; unfold sharedStep; constructive_ring
  have same {u v u' v' : Int} (m n : Int) (left : u' = u + g * m) (right : v' = v + g * n) : pullInSteps D P (u', v') = pullInSteps D P (u, v) := by rw [left, right, repeats]
  have page (far : Read) : pullInSteps D P (t .left far - t .now far, t .right far - t .now far) = pullInSteps D P (t .left .now - t .now .now, t .right .now - t .now .now) := by
    rw [square .left far, square .right far]
    exact same (apart .left far) (apart .right far) (by constructive_ring) (by constructive_ring)
  have row (near : Read) : pullInSteps D P (t near .left - t near .now, t near .right - t near .now) = pullInSteps D P (t .now .left - t .now .now, t .now .right - t .now .now) := by
    rw [square near .left, square near .right]
    exact same (apart near .left) (apart near .right) (by constructive_ring) (by constructive_ring)
  have here (far : Read) : D.toSteps (tick D P fun near => actionTable D S x y a b near far) = 2 * t .now far - t .before far + pullInSteps D P (t .left .now - t .now .now, t .right .now - t .now .now) :=
    (toSteps_tick zero _).trans (congrArg _ (page far))
  have there (near : Read) : D.toSteps (tick D P (actionTable D S x y a b near)) = 2 * t near .now - t near .before + pullInSteps D P (t .now .left - t .now .now, t .now .right - t .now .now) :=
    (toSteps_tick zero _).trans (congrArg _ (row near))
  refine D.ext ((toSteps_tick zero _).trans (Eq.trans ?_ (toSteps_tick zero _).symm))
  simp only [here, there]
  generalize pullInSteps D P (t .left .now - t .now .now, t .right .now - t .now .now) = q at page ⊢
  generalize pullInSteps D P (t .now .left - t .now .now, t .now .right - t .now .now) = q' at row ⊢
  have far_last : pullInSteps D P (2 * t .now .left - t .before .left + q - (2 * t .now .now - t .before .now + q), 2 * t .now .right - t .before .right + q - (2 * t .now .now - t .before .now + q)) = q' := by
    rw [square .before .left, square .before .right, ← row .now]
    exact same (-apart .before .left) (-apart .before .right) (by constructive_ring) (by constructive_ring)
  have near_last : pullInSteps D P (2 * t .left .now - t .left .before + q' - (2 * t .now .now - t .now .before + q'), 2 * t .right .now - t .right .before + q' - (2 * t .now .now - t .now .before + q')) = q := by
    rw [square .left .before, square .right .before, ← page .now]
    exact same (-apart .left .before) (-apart .right .before) (by constructive_ring) (by constructive_ring)
  rw [far_last, near_last]; constructive_ring

/-- **The square of the gap shares even steps only.** Plain words: move the one side and the other, and what the squares share is twice the product of the two moves, taken away.
Formally: for S(x, y) = (x − y)², the shared step is −2(a′ − a)(b′ − b). -/
theorem sharedStep_of_squared_gap (a a' b b' : Int) : sharedStep (byGap fun d => d * d) a a' b b' = 2 * -((a' - a) * (b' - b)) := by
  show (a' - b') * (a' - b') - (a - b') * (a - b') - ((a' - b) * (a' - b) - (a - b) * (a - b)) = _; constructive_ring

/-- **The miss, by example.** Plain words: let the action be the square of the gap. Its bend is two everywhere, so all shared steps are even. A pull that asks only whether the gap to
the left is odd or even hides its order there, and it is not straight. So "bent action, straight pull" is false for whole numbers as it stands. -/
theorem odd_or_even_pull_hides_order_on_squared_gap : OrderHiddenOnSharedAction intSteps oddOrEven oddOrEven (byGap fun d => d * d) ∧ ¬ PairNoSignal (pullInSteps intSteps oddOrEven) :=
  ⟨periodic_pull_hides_order_when_sharedSteps_are_multiples (g := 2) hidesItsOrder_oddOrEven_and_not_pairNoSignal.1
      (fun u v m n => by show (u + 2 * m - 0) % 2 = (u - 0) % 2; rw [show u + 2 * m - 0 = u - 0 + 2 * m by constructive_ring, Int.add_mul_emod_self_left])
      (fun a a' b b' => -((a' - a) * (b' - b))) sharedStep_of_squared_gap, hidesItsOrder_oddOrEven_and_not_pairNoSignal.2.2⟩

/-! ## 4. The full list, for a pull that reads one gap -/

/-- **What a shared step makes one pull add, the other order makes the other gap add.** Plain words: let both clocks have moved at their left reading and nowhere else. With one order
the gap there is changed by what the pull here gained from the shared step, with the other order it is the other way round. Hidden, the two come out the same. Formally: with c a
shared step, Q(v + (Q(u + c) − Q(u))) − Q(v) = Q(u + (Q(v + c) − Q(v))) − Q(u). -/
theorem amounts_added_by_sharedStep_swap {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) {Q : Int → Int} (one_gap : ∀ u v, pullInSteps D P (u, v) = Q u) {S : A → B → Int}
    (hidden : OrderHiddenOnSharedAction D P P S) (a a' : A) (b b' : B) (u v : Int) :
    let c := sharedStep S a a' b b'
    Q (v + (Q (u + c) - Q u)) - Q v = Q (u + (Q (v + c) - Q v)) - Q u := by
  intro c
  let moved : Read → Bool := fun r => match r with | .before => false | .now => false | .left => true | .right => false
  let level (w : Int) : Read → Int := fun r => match r with | .before => 0 | .now => 0 | .left => w | .right => 0
  let T := actionTable D S (fun near => D.ofSteps (level u near - if moved near then S a' b - S a b else 0)) (fun far => D.ofSteps (level v far - S a b - if moved far then S a b' - S a b else 0))
    (fun near => placeOnceMoved a a' (moved near)) (fun far => placeOnceMoved b b' (moved far))
  have entry (near far : Read) : D.toSteps (T near far) = level u near + level v far + if moved near && moved far then c else 0 := by
    show D.toSteps (actionTable ..) = _
    simp only [actionTable, D.to_op, D.to_of, sharedAction_equal_own_parts_add_sharedStep]
    constructive_ring
  have h : (tick D P fun far => tick D P fun near => T near far) = tick D P fun near => tick D P (T near) := hidden ..
  replace h := congrArg D.toSteps h
  simp only [toSteps_tick zero, one_gap, entry, moved, level, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, Int.add_zero, Int.sub_self, Int.mul_zero, Int.zero_add, Int.sub_zero] at h
  rw [show 2 * v - v + Q (u + v + c - v) - Q u = v + (Q (u + c) - Q u) by rw [show u + v + c - v = u + c by constructive_ring]; constructive_ring,
    show 2 * u - u + Q (u + v + c - u) - Q v = u + (Q (v + c) - Q v) by rw [show u + v + c - u = v + c by constructive_ring]; constructive_ring] at h
  constructive_linarith

/-- **What a pull adds for a shared step is a stride in which it is straight.** Formally: if Q is even in strides of c, and what c adds swaps between any two gaps, then Q is even in
strides of Q(u + c) − Q(u), for every u. -/
theorem evenInStepsOf_sub_of_eq {Q : Int → Int} {c : Int} (even : EvenInStepsOf Q c) (swap : ∀ u v, Q (v + (Q (u + c) - Q u)) - Q v = Q (u + (Q (v + c) - Q v)) - Q u) (u : Int) :
    EvenInStepsOf Q (Q (u + c) - Q u) := fun w => by
  have next (v : Int) : Q (v + c + c) - Q (v + c) = Q (v + c) - Q v := by have h := even (v + c); rw [show v + c - c = v by constructive_ring] at h; constructive_linarith
  -- What c adds is the same one such amount further on.
  have repeats (v : Int) : Q (v + (Q (u + c) - Q u) + c) - Q (v + (Q (u + c) - Q u)) = Q (v + c) - Q v := by
    have here := swap u v; have on := swap u (v + c)
    rw [next, show v + c + (Q (u + c) - Q u) = v + (Q (u + c) - Q u) + c by constructive_ring] at on
    constructive_linarith
  have up := swap u w; have down := swap u (w - (Q (u + c) - Q u))
  have same := repeats (w - (Q (u + c) - Q u))
  rw [show w - (Q (u + c) - Q u) + (Q (u + c) - Q u) = w by constructive_ring] at down same
  rw [← same] at down
  constructive_linarith

/-- **The full list of one-gap pulls that hide the order.** Plain words: let every step that two sides share be a multiple of g, and let some of two shared steps make g itself. A pull
that reads one gap hides the order exactly when it is straight in strides of g and what it adds for such a stride is again a stride in which it is straight. Shape: a staircase, each
of whose risers is itself a stride in which the stairs are straight. One argument for every g, nought and one included: for g nought every pull is on the list, for g one only the straight ones. Formally: with
Q(u) the pull in steps, `OrderHiddenOnSharedAction D P P S` exactly when `EvenInStepsOf Q g` and, for every u, `EvenInStepsOf Q (Q(u + g) − Q(u))`. -/
theorem one_gap_pull_hides_order_if_and_only_if_straight_in_strides_and_in_amounts {D : StepCoords X} {P : X → X → X → X} (zero : KeepsZero D P) {Q : Int → Int}
    (one_gap : ∀ u v, pullInSteps D P (u, v) = Q u) {S : A → B → Int} {g : Int} (k : A → A → B → B → Int) (multiples : ∀ a a' b b', sharedStep S a a' b b' = g * k a a' b b')
    {a a' d d' : A} {b b' e e' : B} {m n : Int} (measure : m * sharedStep S a a' b b' + n * sharedStep S d d' e e' = g) :
    OrderHiddenOnSharedAction D P P S ↔ EvenInStepsOf Q g ∧ ∀ u, EvenInStepsOf Q (Q (u + g) - Q u) := by
  constructor
  · intro hidden
    have even (a a' : A) (b b' : B) : EvenInStepsOf Q (sharedStep S a a' b b') := fun u => by
      simpa [one_gap] using pull_changes_equal_up_and_down_by_sharedStep zero zero hidden a a' b b' false true false u 0
    have amount (a a' : A) (b b' : B) := evenInStepsOf_sub_of_eq (even a a' b b') (amounts_added_by_sharedStep_swap zero one_gap hidden a a' b b')
    refine ⟨measure ▸ evenInStepsOf_combination (even a a' b b') (even d d' e e') m n, fun u => ?_⟩
    rw [← measure, eq_add_mul_add_mul_of_evenInStepsOf (even a a' b b') (even d d' e e'),
      show ∀ q x y : Int, q + m * x + n * y - q = m * x + n * y from fun q x y => by constructive_ring]
    exact evenInStepsOf_combination (amount a a' b b' u) (amount d d' e e' u) m n
  · intro ⟨even, amounts⟩ x y a b
    -- g times what one gap's amount adds at the other is the product of the two amounts, so it doesn't matter which is which.
    have swap (u v : Int) : Q (v + (Q (u + g) - Q u)) - Q v = Q (u + (Q (v + g) - Q v)) - Q u := by
      by_cases still : g = 0
      · simp only [still, Int.add_zero, Int.sub_self]
      · have product (u v : Int) : g * (Q (v + (Q (u + g) - Q u)) - Q v) = (Q (u + g) - Q u) * (Q (v + g) - Q v) := by
          have one := eq_add_mul_of_evenInStepsOf (amounts u) v g; have other := eq_add_mul_of_evenInStepsOf even v (Q (u + g) - Q u)
          rw [Int.mul_comm g] at one
          constructive_linarith
        exact Int.eq_of_mul_eq_mul_left still (by rw [product, product]; constructive_ring)
    have next (v : Int) : Q (v + g + g) - Q (v + g) = Q (v + g) - Q v := by have h := even (v + g); rw [show v + g - g = v by constructive_ring] at h; constructive_linarith
    have repeats (u v j : Int) : Q (v + j * (Q (u + g) - Q u) + g) - Q (v + j * (Q (u + g) - Q u)) = Q (v + g) - Q v := by
      have here := swap u v; have on := swap u (v + g)
      rw [next] at on
      rw [show v + j * (Q (u + g) - Q u) + g = v + g + j * (Q (u + g) - Q u) by constructive_ring, eq_add_mul_of_evenInStepsOf (amounts u), eq_add_mul_of_evenInStepsOf (amounts u), on, ← here]
      constructive_ring
    -- One route, for any table whose shared steps are multiples of g.
    have route (t j : Read → Read → Int) (u v : Int) (near_gap : t .left .now = t .now .now + u) (far_gap : t .now .left = t .now .now + v)
        (square : ∀ near far, t near far = t near .now + t .now far - t .now .now + g * j near far) :
        let here far := 2 * t .now far - t .before far + Q (t .left far - t .now far)
        2 * here .now - here .before + Q (here .left - here .now) = 3 * t .now .now - t .before .now - t .now .before + g * j .before .before + Q u + Q v
          - j .left .before * (Q (u + g) - Q u) - j .before .left * (Q (v + g) - Q v) + j .left .left * (Q (v + (Q (u + g) - Q u)) - Q v) := by
      have gap (far : Read) : Q (t .left far - t .now far) = Q u + j .left far * (Q (u + g) - Q u) := by
        rw [show t .left far - t .now far = u + j .left far * g by rw [square .left far, near_gap]; constructive_ring, eq_add_mul_of_evenInStepsOf even]
      have still : Q (t .left .now - t .now .now) = Q u := congrArg Q (by rw [near_gap]; constructive_ring)
      have last : 2 * t .now .left - t .before .left + (Q u + j .left .left * (Q (u + g) - Q u)) - (2 * t .now .now - t .before .now + Q u) = v + j .left .left * (Q (u + g) - Q u) + -j .before .left * g := by
        rw [square .before .left, far_gap]; constructive_ring
      simp only [still, gap .left, gap .before, last]
      rw [eq_add_mul_of_evenInStepsOf even, repeats, eq_add_mul_of_evenInStepsOf (amounts u), square .before .before]; constructive_ring
    let t (near far : Read) : Int := D.toSteps (actionTable D S x y a b near far)
    have square (near far : Read) : t near far = t near .now + t .now far - t .now .now + g * k (a .now) (a near) (b .now) (b far) := by
      simp only [t, actionTable, D.to_op, D.to_of]; rw [← multiples]; unfold sharedStep; constructive_ring
    refine D.ext ?_
    simp only [toSteps_tick zero, one_gap]
    have side {p q : Int} : p = q + (p - q) := by constructive_ring
    refine (route t _ _ _ side side square).trans (Eq.trans ?_ (route (fun far near => t near far) (fun far near => k (a .now) (a near) (b .now) (b far)) _ _ side side (fun far near => by rw [square]; constructive_ring)).symm)
    simp only [swap (t .left .now - t .now .now)]; constructive_ring

/-! ## 5. What the same action gives to arrows -/

/-- **The shared step ties a pair's arrow.** Plain words: two paths, each at one of two places, with arrows of their own. Turn the pair's arrow by the action the two share. What the
action gives each side alone is a turn of that side's own arrow and ties nothing. What is left is the shared step, and the pair is tied unless that is a whole turn. Shape: the
fourth corner is turned against the other three. Formally: for a turn e with e(0) = 1 and e(m + n) = e(m)·e(n), the tie of f(p)·g(q)·e(S) is f(no)·f(yes)·g(no)·g(yes)·e(S(a′, b))·e(S(a, b′))·(e(c) − 1), c the shared step. -/
theorem tie_of_shared_action {K : Type} [Lean.Grind.CommRing K] (f g : Bool → K) (e : Int → K) (still : e 0 = 1) (together : ∀ m n, e (m + n) = e m * e n) (S : A → B → Int) (a a' : A) (b b' : B) :
    OneTickForTwo.tie (fun p q => f p * g q * e (S (placeOnceMoved a a' p) (placeOnceMoved b b' q))) =
      f false * f true * (g false * g true) * (e (S a' b) * e (S a b')) * (e (sharedStep S a a' b b') - 1) := by
  have h := LogOfEvents.tie_of_shared_turn (fun p => f p * e (S a b + if p then S a' b - S a b else 0)) (fun q => g q * e (if q then S a b' - S a b else 0)) (e (sharedStep S a a' b b'))
  have split (p q : Bool) : f p * g q * e (S (placeOnceMoved a a' p) (placeOnceMoved b b' q)) =
      f p * e (S a b + if p then S a' b - S a b else 0) * (g q * e (if q then S a b' - S a b else 0)) * if p && q then e (sharedStep S a a' b b') else 1 := by
    rw [sharedAction_equal_own_parts_add_sharedStep S, together, together]
    cases p <;> cases q <;> (simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, still]; constructive_ring)
  rw [show (fun p q => f p * g q * e (S (placeOnceMoved a a' p) (placeOnceMoved b b' q))) = _ from funext fun p => funext fun q => split p q, h]
  have there : e (S a b') = e (S a b) * e (S a b' - S a b) := by rw [← together]; exact congrArg e (by constructive_ring)
  have here : e (S a' b) = e (S a b + (S a' b - S a b)) := congrArg e (by constructive_ring)
  simp only [Bool.false_eq_true, ite_true, ite_false, still, Int.add_zero, there, here]; constructive_ring

end OneSharedAction
