/-
  3.3.3.4.18 One tick for two paths
  ===================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_18__one-tick-for-two/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Two paths, each thing on them here (false) or there (true): four cells, one for each way both can stand. A birth that both share is one tick of the four cells, by the pulls of both paths, with strengths a/N and a'/N.

  A. `SharedTick`, `wave_ticks`, `shared_tick_turns`: the four cells swing in four ways, each a hand that turns; so the tick turns the four arrows.
  B. `apart_never_ties`, `tie_size`, `no_tie_only_at_the_edges`, `every_shared_tick_ties`: when the pair ends up tied.
  C. `no_list_fits`: a tie whose two rows are not square to each other beats every list of answers fixed beforehand.
  D. `meeting_turns`, `meeting_record`, `a_shared_tick_beats_every_list`: the shared tick as a turn of the log's record, for whole numbers with k² = m² + 2r².

  Known: Hardy (1993), Goldstein (1994). See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_17__TheTickMixesArrows
import FusedAlgebra.Foundations.Lean_7_2_2__ComplexNumber

namespace OneTickForTwo

open AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts

variable {K : Type} [Lean.Grind.CommRing K]

/-! ## A. One tick of the pair -/

/-- **A birth that two paths share is one tick of the pair's record.** The cell (p, q), first path at p and second at q, has two neighbours by the first path's moves and two by the second's. Multiplied through by N. -/
def SharedTick (N a a' : K) (before now next : Bool → Bool → K) : Prop := ∀ p q,
  N * next p q = N * (2 * now p q - before p q) + a * ((now (!p) q - now p q) + (now (!p) q - now p q)) + a' * ((now p (!q) - now p q) + (now p (!q) - now p q))

/-- Plus or minus: minus when both are true. -/
def sign : Bool → Bool → K
  | false, false => 1
  | false, true => 1
  | true, false => 1
  | true, true => -1

/-- The part of the four values that swings in the way (c, d): c says whether the first path's two places swing against each other, d the same for the second. The same sum turns four hands back into four arrows. -/
def wave (f : Bool → Bool → K) (c d : Bool) : K :=
  (sign c false * sign d false * f false false + sign c false * sign d true * f false true) + (sign c true * sign d false * f true false + sign c true * sign d true * f true true)

/-- The strength that pulls on the way (c, d). -/
def pull (a a' : K) : Bool → Bool → K
  | false, false => 0
  | false, true => a'
  | true, false => a
  | true, true => a + a'

/-- **Each way of swinging ticks by itself,** pulled by the paths that take part in it. -/
theorem wave_ticks {N a a' : K} {before now next : Bool → Bool → K} (tick : SharedTick N a a' before now next) (c d : Bool) :
    N * wave next c d = (2 * N - 4 * pull a a' c d) * wave now c d - N * wave before c d := by
  have gather : N * wave next c d = (sign c false * sign d false * (N * next false false) + sign c false * sign d true * (N * next false true)) + (sign c true * sign d false * (N * next true false) + sign c true * sign d true * (N * next true true)) := by
    unfold wave; constructive_ring
  rw [gather, tick, tick, tick, tick]
  cases c <;> cases d <;> (simp only [wave, sign, pull, Bool.not_true, Bool.not_false]; constructive_ring)

/-- **A value that swings is a hand that turns.** If u and its undo u' add up to what the swing keeps, now − u'·before is turned by u at each tick. -/
theorem hand_turns {N s u u' before now next : K} (undo : u * u' = 1) (size : N * (u + u') = 2 * N - s) (tick : N * next = (2 * N - s) * now - N * before) :
    N * (next - u' * now) = N * (u * (now - u' * before)) := by
  rw [show N * (next - u' * now) = N * next - N * (u' * now) by constructive_ring, tick, ← size,
    show N * (u * (now - u' * before)) = N * (u * now) - N * ((u * u') * before) by constructive_ring, undo]
  constructive_ring

/-- The hands' turns for the four ways: none, one for each path alone, one for both. -/
def turnOf (u v w : K) : Bool → Bool → K
  | false, false => 1
  | false, true => v
  | true, false => u
  | true, true => w

/-- **One shared tick turns the four arrows among themselves.**
Plain words: each way of swinging is a hand turning at its own pace. The arrow of a cell adds the four hands up, with plus and minus. So one tick turns the arrows into each other, and how much goes from one cell to another hangs only on which of the two things moved.
Formal: with arrows ψ = wave (hands), 4·ψ'(p, q) = Σ T(p, q; r, s)·ψ(r, s), where T is `wave turnOf` read at the places that differ. -/
theorem shared_tick_turns (u v w : K) (hands : Bool → Bool → K) (p q : Bool) :
    4 * wave (fun c d => turnOf u v w c d * hands c d) p q =
      (wave (turnOf u v w) (p ^^ false) (q ^^ false) * wave hands false false + wave (turnOf u v w) (p ^^ false) (q ^^ true) * wave hands false true) +
      (wave (turnOf u v w) (p ^^ true) (q ^^ false) * wave hands true false + wave (turnOf u v w) (p ^^ true) (q ^^ true) * wave hands true true) := by
  cases p <;> cases q <;> (simp only [wave, sign, turnOf, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]; constructive_ring)

/-! ## B. When the pair is tied -/

/-- How far four arrows are from one path's arrows times the other's. -/
def tie (M : Bool → Bool → K) : K := M false false * M true true - M false true * M true false

/-- Two births apart, one on each path, never tie: each arrow is one path's times the other's. -/
theorem apart_never_ties (f g : Bool → K) : tie (fun p q => f p * g q) = 0 := by
  show f false * g false * (f true * g true) - f false * g true * (f true * g false) = 0; constructive_ring

/-- **The size of the tie.** Two things that stood here, after one shared tick: the tie is the turn of both together, less the two turns one after the other. -/
theorem tie_size (u v w : K) : tie (wave (turnOf u v w)) = 4 * (w - u * v) := by
  simp only [tie, wave, sign, turnOf]; constructive_ring

/-- **No tie only at the edges.**
Plain words: suppose the shared tick leaves no tie. Then one of the paths isn't pulled, or the two strengths together are exactly 1, the edge of the floor.
Formal: if w = u·v, with u, v, w turning by the strengths a/N, a'/N and their sum, then 64·a·a'·(N − a − a') = 0. -/
theorem no_tie_only_at_the_edges {N a a' u u' v v' w w' : K} (hu : u * u' = 1) (hv : v * v' = 1) (hw : w * w' = 1)
    (su : N * (u + u') = 2 * N - 4 * a) (sv : N * (v + v') = 2 * N - 4 * a') (sw : N * (w + w') = 2 * N - 4 * (a + a')) (none : w = u * v) :
    64 * (a * a' * (N - a - a')) = 0 := by
  have back : w' = u' * v' := by
    rw [show u' * v' = (w * w') * (u' * v') by rw [hw]; constructive_ring, none, show u * v * w' * (u' * v') = (u * u') * (v * v') * w' by constructive_ring, hu, hv]; constructive_ring
  rw [none, back] at sw
  have both : (u * v + u' * v') * (u * v' + u' * v) = (u + u') * (u + u') + (v + v') * (v + v') - 4 := by
    rw [show (u * v + u' * v') * (u * v' + u' * v) = (u * u + u' * u') * (v * v') + (u * u') * (v * v + v' * v') by constructive_ring,
      show (u + u') * (u + u') + (v + v') * (v + v') - 4 = (u * u + u' * u') + (v * v + v' * v') + 2 * (u * u') + 2 * (v * v') - 4 by constructive_ring, hu, hv]; constructive_ring
  have cube : N * ((N * (u * v + u' * v')) * (N * (u * v' + u' * v))) = N * ((N * (u + u')) * (N * (u + u')) + (N * (v + v')) * (N * (v + v')) - 4 * (N * N)) := by
    rw [show N * ((N * (u * v + u' * v')) * (N * (u * v' + u' * v))) = N * (N * N) * ((u * v + u' * v') * (u * v' + u' * v)) by constructive_ring, both]; constructive_ring
  have cross : N * (N * (u * v' + u' * v)) = (N * (u + u')) * (N * (v + v')) - N * (N * (u * v + u' * v')) := by constructive_ring
  have e : N * ((N * (u * v + u' * v')) * (N * (u * v' + u' * v))) = (N * (u * v + u' * v')) * (N * (N * (u * v' + u' * v))) := by constructive_ring
  rw [e, cross, su, sv, sw] at cube
  rw [show 64 * (a * a' * (N - a - a')) = (2 * N - 4 * (a + a')) * ((2 * N - 4 * a) * (2 * N - 4 * a') - N * (2 * N - 4 * (a + a'))) - N * ((2 * N - 4 * a) * (2 * N - 4 * a) + (2 * N - 4 * a') * (2 * N - 4 * a') - 4 * (N * N)) by constructive_ring, cube]
  constructive_ring

section Whole
attribute [local instance] Lean.Grind.Ring.intCast

/-- **In space of two directions or more, every shared tick ties.**
Plain words: both paths are pulled, and the pulls of every direction share the floor of axiom 3c. So along any one direction the two strengths together stay under the edge, and there is always a tie.
Formal: for whole a, a' > 0 and d ≥ 2 under the floor, and arrows with values where only the whole number 0 is 0: the tie is not zero. -/
theorem every_shared_tick_ties (faithful : ∀ z : Int, (z : K) = 0 → z = 0) {N a a' d : Int} (more : 2 ≤ d) (ha : 0 < a) (ha' : 0 < a')
    (floor : ∀ x y, 0 ≤ OwnZeroTick.scaledKept N (2 * N - 4 * (d * (a + a'))) x y) {u u' v v' w w' : K} (hu : u * u' = 1) (hv : v * v' = 1) (hw : w * w' = 1)
    (su : (N : K) * (u + u') = 2 * (N : K) - 4 * a) (sv : (N : K) * (v + v') = 2 * (N : K) - 4 * a') (sw : (N : K) * (w + w') = 2 * (N : K) - 4 * ((a : K) + a')) : w ≠ u * v := by
  intro none
  have zero := no_tie_only_at_the_edges hu hv hw su sv sw none
  have whole : ((64 * (a * a' * (N - a - a')) : Int) : K) = 64 * ((a : K) * a' * (N - a - a')) := by
    rw [show 64 * (a * a' * (N - a - a')) = 64 * (a * a' * (N + -a + -a')) by constructive_ring]
    simp only [OrderedFieldFacts.intCast_mul, OrderedFieldFacts.intCast_add, Lean.Grind.Ring.intCast_neg]
    rw [show ((64 : Int) : K) = 64 from Lean.Grind.Ring.intCast_ofNat 64]; constructive_ring
  have := faithful _ (whole.trans zero)
  obtain ⟨_, hi⟩ := (OwnZeroTick.dims_floor_iff N d (a + a')).1 floor
  have pos : 0 < a + a' := by constructive_linarith
  have := Int.mul_le_mul_of_nonneg_right more (Int.le_of_lt pos)
  have room : 0 < N - a - a' := by constructive_linarith
  have := Int.mul_pos (Int.mul_pos ha ha') room
  constructive_linarith

end Whole

/-! ## C. No list fits -/

section List
open CircleOp (ComplexNumber)

variable {R : Type} [Lean.Grind.CommRing R]

/-- The arrow left when the two ends find x and y: each answer is a pair of weights for here and there. -/
def found (M : Bool → Bool → ComplexNumber R) (x y : ComplexNumber R × ComplexNumber R) : ComplexNumber R := x.1 * (M false false * y.1 + M false true * y.2) + x.2 * (M true false * y.1 + M true true * y.2)

/-- The other answer to the same question: the pair square to x. -/
def other (x : ComplexNumber R × ComplexNumber R) : ComplexNumber R × ComplexNumber R := (-ComplexNumber.conjugate x.2, ComplexNumber.conjugate x.1)

/-- The answer that an end writes: x for yes, the other one for no. -/
def answer (x : ComplexNumber R × ComplexNumber R) (yes : Bool) : ComplexNumber R × ComplexNumber R := if yes then x else other x

/-- How far the two rows of a record are from being square to each other. -/
def overlap (M : Bool → Bool → ComplexNumber R) : ComplexNumber R := M false false * ComplexNumber.conjugate (M true false) + M false true * ComplexNumber.conjugate (M true true)

/-- **No list fits a tie.**
Plain words: take any record of two ends that is tied, and whose rows are not square to each other. Then each end has two questions such that no answers fixed beforehand, one for each end and question, fit what the record allows and what it forbids.
Shape: three doors are shut one after the other, by aiming each question square to what the last one left. The fourth stays open, and the list would need it shut.
Formal: some A, B with: answers live at all four pairs of questions are not both yes at the second ones, though yes and yes is live there. -/
theorem no_list_fits (M : Bool → Bool → ComplexNumber R) (real : overlap M * tie M ≠ 0) : ∃ A B : Bool → ComplexNumber R × ComplexNumber R,
    found M (A true) (B true) ≠ 0 ∧ ∀ a b : Bool → Bool, (∀ s t, found M (answer (A s) (a s)) (answer (B t) (b t)) ≠ 0) → ¬ (a true = true ∧ b true = true) := by
  let n : ComplexNumber R × ComplexNumber R := (ComplexNumber.conjugate (M true false), ComplexNumber.conjugate (M true true))
  let A : Bool → ComplexNumber R × ComplexNumber R := fun s => if s then (M true false * n.1 + M true true * n.2, -(M false false * n.1 + M false true * n.2)) else (0, 1)
  let B : Bool → ComplexNumber R × ComplexNumber R := fun s => if s then (M false true, -M false false) else (-M true true, M true false)
  have shut0 : found M (A false) (B false) = 0 := by
    show 0 * (M false false * -M true true + M false true * M true false) + 1 * (M true false * -M true true + M true true * M true false) = 0; constructive_ring
  have shut1 : found M (A true) (other (B false)) = 0 := by
    have e : other (B false) = (-n.1, -n.2) := by
      show (-ComplexNumber.conjugate (M true false), ComplexNumber.conjugate (-M true true)) = _
      rfl
    rw [e]; show (M true false * n.1 + M true true * n.2) * (M false false * -n.1 + M false true * -n.2) + -(M false false * n.1 + M false true * n.2) * (M true false * -n.1 + M true true * -n.2) = 0; constructive_ring
  have shut2 : found M (other (A false)) (B true) = 0 := by
    have e : other (A false) = (-1, 0) := Prod.ext (ComplexNumber.ext rfl (by show -(-(0 : R)) = -0; constructive_ring)) (ComplexNumber.ext rfl (by show -(0 : R) = 0; constructive_ring))
    rw [e]; show -1 * (M false false * M false true + M false true * -M false false) + 0 * (M true false * M false true + M true true * -M false false) = 0; constructive_ring
  have opened : found M (A true) (B true) = overlap M * tie M := by
    show (M true false * n.1 + M true true * n.2) * (M false false * M false true + M false true * -M false false) + -(M false false * n.1 + M false true * n.2) * (M true false * M false true + M true true * -M false false) = (M false false * n.1 + M false true * n.2) * (M false false * M true true - M false true * M true false); constructive_ring
  refine ⟨A, B, opened ▸ real, fun a b live ⟨ha, hb⟩ => ?_⟩
  have h1 := live true false; have h2 := live false true; have h3 := live false false
  rw [ha] at h1; rw [hb] at h2
  revert h1 h2 h3
  cases a false <;> cases b false <;> intro h1 h2 h3
  · exact h1 shut1
  · exact h2 shut2
  · exact h1 shut1
  · exact h3 shut0

/-- A number that points across, times one that isn't zero, isn't zero. -/
theorem across_times {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] {z t : ComplexNumber R} (up : 0 < z.im) (live : t ≠ 0) : z * t ≠ 0 := fun h => by
  have e : ∀ x : R, (z.re * z.re + z.im * z.im) * x = 0 → x = 0 := fun x hx => by
    have a := OrderedFieldFacts.mul_self_nonneg z.re; have b := OrderedFieldFacts.mul_pos up up
    have : 0 < z.re * z.re + z.im * z.im := by constructive_linarith
    exact OrderedFieldFacts.mul_left_cancel_of_ne_zero (a := z.re * z.re + z.im * z.im) (fun n => by rw [n] at this; constructive_linarith) (hx.trans (Lean.Grind.Semiring.mul_zero _).symm)
  have r : z.re * t.re - z.im * t.im = 0 := congrArg ComplexNumber.re h
  have i : z.re * t.im + z.im * t.re = 0 := congrArg ComplexNumber.im h
  refine live (ComplexNumber.ext (e _ ?_) (e _ ?_))
  · rw [show (z.re * z.re + z.im * z.im) * t.re = z.re * (z.re * t.re - z.im * t.im) + z.im * (z.re * t.im + z.im * t.re) by constructive_ring, r, i]; constructive_ring
  · rw [show (z.re * z.re + z.im * z.im) * t.im = z.re * (z.re * t.im + z.im * t.re) - z.im * (z.re * t.re - z.im * t.im) by constructive_ring, r, i]; constructive_ring

/-- **Every shared tick beats every list.**
Plain words: two things stood here, both are pulled, and the two strengths together stay under the floor's edge. Let the pair tick once. Then turned questions exist at which no answers fixed beforehand fit.
Shape: the three hands all turn the same way round, the one for both paths furthest. That keeps the rows of the record from standing square to each other.
Formal: hands (c, s) on the circle with s > 0; both strengths' hand sits at c₁ + c₂ − 1, since each c is 1 − 2·strength; under the edge means c₁ + c₂ > 0. -/
theorem every_shared_tick_beats_every_list {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] {u v w : ComplexNumber R}
    (hu : u.re * u.re + u.im * u.im = 1) (hv : v.re * v.re + v.im * v.im = 1) (hw : w.re * w.re + w.im * w.im = 1)
    (su : 0 < u.im) (sv : 0 < v.im) (sw : 0 < w.im) (both : w.re = u.re + v.re - 1) (under : 0 < u.re + v.re) :
    ∃ A B : Bool → ComplexNumber R × ComplexNumber R, found (wave (turnOf u v w)) (A true) (B true) ≠ 0 ∧
      ∀ a b : Bool → Bool, (∀ s t, found (wave (turnOf u v w)) (answer (A s) (a s)) (answer (B t) (b t)) ≠ 0) → ¬ (a true = true ∧ b true = true) := by
  have short : ∀ {c s : R}, c * c + s * s = 1 → 0 < s → c < 1 := fun {c s} h hs => by
    have p := OrderedFieldFacts.mul_pos hs hs; have q := OrderedFieldFacts.mul_self_nonneg (c - 1)
    rw [show (c - 1) * (c - 1) = c * c - 2 * c + 1 by constructive_ring] at q
    constructive_linarith
  have u1 := short hu su; have v1 := short hv sv; have w1 := short hw sw
  refine no_list_fits _ (across_times ?_ ?_)
  · have pos : 0 < v.re * w.im - w.re * v.im := by
      have turned : 0 < (v.re * w.im - w.re * v.im) * (w.im + v.im) := by
        have p := OrderedFieldFacts.mul_self_nonneg (v.re + w.re); have q := OrderedFieldFacts.mul_pos sv sw; have r := OrderedFieldFacts.mul_pos sv sv; have t := OrderedFieldFacts.mul_pos sw sw
        rw [show (v.re + w.re) * (v.re + w.re) = v.re * v.re + w.re * w.re + 2 * (v.re * w.re) by constructive_ring] at p
        have := OrderedFieldFacts.mul_pos (show 0 < v.re - w.re by constructive_linarith) (show 0 < 1 + v.re * w.re + v.im * w.im by constructive_linarith)
        rw [show (v.re * w.im - w.re * v.im) * (w.im + v.im) = v.re * (w.im * w.im) - w.re * (v.im * v.im) + (v.re - w.re) * (v.im * w.im) by constructive_ring,
          show w.im * w.im = 1 - w.re * w.re by constructive_linarith, show v.im * v.im = 1 - v.re * v.re by constructive_linarith]
        rw [show v.re * (1 - w.re * w.re) - w.re * (1 - v.re * v.re) + (v.re - w.re) * (v.im * w.im) = (v.re - w.re) * (1 + v.re * w.re + v.im * w.im) by constructive_ring]; exact this
      by_cases down : v.re * w.im - w.re * v.im ≤ 0
      · have := OrderedFieldFacts.mul_nonneg (show 0 ≤ -(v.re * w.im - w.re * v.im) by constructive_linarith) (show 0 ≤ w.im + v.im by constructive_linarith)
        rw [show -(v.re * w.im - w.re * v.im) * (w.im + v.im) = -((v.re * w.im - w.re * v.im) * (w.im + v.im)) by constructive_ring] at this
        constructive_linarith
      · exact Std.not_le.1 down
    have : (overlap (wave (turnOf u v w))).im = 4 * (u.im + (v.re * w.im - w.re * v.im)) := by
      have ff : wave (turnOf u v w) false false = (1 + v) + (u + w) := by simp only [wave, sign, turnOf]; constructive_ring
      have ft : wave (turnOf u v w) false true = (1 + -v) + (u + -w) := by simp only [wave, sign, turnOf]; constructive_ring
      have tf : wave (turnOf u v w) true false = (1 + v) + (-u + -w) := by simp only [wave, sign, turnOf]; constructive_ring
      have tt : wave (turnOf u v w) true true = (1 + -v) + (-u + w) := by simp only [wave, sign, turnOf]; constructive_ring
      unfold overlap; rw [ff, ft, tf, tt]
      show (((1 + v.re) + (u.re + w.re)) * -((0 + v.im) + (-u.im + -w.im)) + ((0 + v.im) + (u.im + w.im)) * ((1 + v.re) + (-u.re + -w.re))) +
        (((1 + -v.re) + (u.re + -w.re)) * -((0 + -v.im) + (-u.im + w.im)) + ((0 + -v.im) + (u.im + -w.im)) * ((1 + -v.re) + (-u.re + w.re))) = _
      constructive_ring
    rw [this]; constructive_linarith
  · intro flat
    rw [tie_size] at flat
    have r : 4 * (w.re - (u.re * v.re - u.im * v.im)) - 0 * (w.im - (u.re * v.im + u.im * v.re)) = 0 := congrArg ComplexNumber.re flat
    have e : u.im * v.im = (1 - u.re) * (1 - v.re) := by rw [both] at r; constructive_linarith
    have p := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (show 0 < 1 - u.re by constructive_linarith) (show 0 < 1 - v.re by constructive_linarith)) under
    have sq : (u.im * v.im) * (u.im * v.im) = ((1 - u.re) * (1 - v.re)) * ((1 - u.re) * (1 - v.re)) := by rw [e]
    rw [show (u.im * v.im) * (u.im * v.im) = (u.im * u.im) * (v.im * v.im) by constructive_ring, show u.im * u.im = 1 - u.re * u.re by constructive_linarith, show v.im * v.im = 1 - v.re * v.re by constructive_linarith] at sq
    rw [show (1 - u.re) * (1 - v.re) * (u.re + v.re) = ((1 - u.re * u.re) * (1 - v.re * v.re) - (1 - u.re) * (1 - v.re) * ((1 - u.re) * (1 - v.re))) * (1 / 2) by constructive_field, sq] at p
    constructive_linarith

end List

/-! ## D. The shared tick as a step of the log -/

section Whole
open CircleOp (ComplexNumber)

/-- Two paths, with one arrow in two parts for each way the things on them can stand. -/
abbrev Pair : World := ⟨(Bool × Bool) × Bool⟩

/-- Plus and minus, written as a table: the four ways of swinging against the four cells. -/
def signs : Tab Pair.Ways Pair.Ways := fun x y => (sign x.1.1 y.1.1 * sign x.1.2 y.1.2) * unit y.2 x.2

theorem signs_turn : Turn signs 4 := by
  refine ⟨by decide, funext fun x => funext fun z => ?_, funext fun x => funext fun z => ?_⟩ <;>
  · obtain ⟨⟨a, b⟩, c⟩ := x; obtain ⟨⟨p, q⟩, r⟩ := z
    revert a b c p q r; decide

/-- Many hands, one for each a, each turned by its own amount. Here: one for each way of swinging. -/
def spun {A : Type} [DecidableEq A] (hand : A → Int × Int) : Tab (A × Bool) (A × Bool) := fun x y => unit x.1 y.1 * TheTickMixesArrows.byHand (hand x.1).1 (hand x.1).2 x.2 y.2

/-- Hands of one length make a turn. -/
theorem spun_turns {A : Type} [Entries A] [DecidableEq A] {hand : A → Int × Int} {q : Int} (pos : 0 < q) (long : ∀ c, (hand c).1 * (hand c).1 + (hand c).2 * (hand c).2 = q) : Turn (spun hand) q := by
  have half : ∀ {hand : A → Int × Int}, (∀ c, (hand c).1 * (hand c).1 + (hand c).2 * (hand c).2 = q) → times (spun hand) (transpose (spun hand)) = scaled q still := fun {hand} long => funext fun x => funext fun z => by
    refine (total_pair _).trans ((total_congr fun p => show _ = (unit z.1 p * total fun c => TheTickMixesArrows.byHand (hand x.1).1 (hand x.1).2 x.2 c * TheTickMixesArrows.byHand (hand z.1).1 (hand z.1).2 z.2 c) * unit x.1 p from ?_).trans ((total_unit _ _).trans ?_))
    · rw [show ∀ s t r : Int, (s * t) * r = (r * s) * t from fun _ _ _ => by constructive_ring, ← total_times]
      exact total_congr fun c => by show (unit x.1 p * _) * (unit z.1 p * _) = _; constructive_ring
    · show unit z.1 x.1 * _ = q * unit z x
      rw [← unit_pair z.1 z.2 x]
      by_cases e : x.1 = z.1
      · rw [← long x.1, ← e]
        show unit x.1 x.1 * _ = _ * (unit x.1 x.1 * _)
        cases x.2 <;> cases z.2 <;> simp only [TheTickMixesArrows.byHand, total, Entries.list, List.map, List.sum_cons, List.sum_nil, unit, reduceCtorEq, ite_true, ite_false]
        · constructive_ring
        · constructive_ring
        · constructive_ring
        · constructive_ring
      · rw [show unit z.1 x.1 = 0 from ite_eq_right e]; constructive_ring
  have flip : transpose (spun hand) = spun fun c => ((hand c).1, -(hand c).2) := funext fun x => funext fun y => by
    show unit y.1 x.1 * _ = unit x.1 y.1 * _
    by_cases e : x.1 = y.1
    · rw [← e]; show _ * TheTickMixesArrows.byHand (hand x.1).1 (hand x.1).2 y.2 x.2 = _ * TheTickMixesArrows.byHand (hand x.1).1 (-(hand x.1).2) x.2 y.2
      cases x.2 <;> cases y.2 <;> simp only [TheTickMixesArrows.byHand]
      constructive_ring
    · rw [show unit y.1 x.1 = 0 from ite_eq_right e, show unit x.1 y.1 = 0 from ite_eq_right fun k => e k.symm, Int.zero_mul, Int.zero_mul]
  refine ⟨pos, half long, ?_⟩
  have := half (hand := fun c => ((hand c).1, -(hand c).2)) fun c => by rw [← long c]; show _ + -(hand c).2 * -(hand c).2 = _; constructive_ring
  rw [← flip] at this; exact this

/-- The hands of one shared tick at equal strengths m²/(k² + m²) for both paths, all of length m² + r². -/
def meetingHands (k m r : Int) : Bool × Bool → Int × Int
  | (false, false) => (m * m + r * r, 0)
  | (false, true) => (r * r, k * m)
  | (true, false) => (r * r, k * m)
  | (true, true) => (r * r - m * m, 2 * (m * r))

/-- **The meeting: one shared tick, as a step of the log.** For whole numbers with k² = m² + 2r², such as 3, 1, 2, it is a turn; and nobody said what the thing on one path does to the thing on the other. -/
theorem meeting_turns {k m r : Int} (size : k * k = m * m + 2 * (r * r)) (some : 0 < m * m + r * r) :
    Turn (times signs (times (spun (meetingHands k m r)) signs)) (4 * ((m * m + r * r) * (m * m + r * r)) * 4) := by
  refine signs_turn.times ((spun_turns (Int.mul_pos some some) fun c => ?_).times signs_turn)
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;> simp only [meetingHands]
  · constructive_ring
  · rw [show r * r * (r * r) + k * m * (k * m) = r * r * (r * r) + k * k * (m * m) by constructive_ring, size]; constructive_ring
  · rw [show r * r * (r * r) + k * m * (k * m) = r * r * (r * r) + k * k * (m * m) by constructive_ring, size]; constructive_ring
  · constructive_ring

/-- The hands turn by the tick: each one's double, over its length, is 2 less four times the strength that pulls on it. -/
theorem meeting_hands_fit {k m r : Int} (size : k * k = m * m + 2 * (r * r)) (c d : Bool) :
    (m * m + k * k) * (2 * (meetingHands k m r (c, d)).1) = (2 * (m * m + k * k) - 4 * pull (m * m) (m * m) c d) * (m * m + r * r) := by
  rw [size]; cases c <;> cases d <;> simp only [meetingHands, pull] <;> constructive_ring

/-- Two things that stood here, after their meeting. -/
def met {k m r : Int} (size : k * k = m * m + 2 * (r * r)) (some : 0 < m * m + r * r) : Log Pair := .turn (.rest ((false, false), false)) _ _ (meeting_turns size some)

/-- Eight entries, added up. -/
theorem total_eight (f : (Bool × Bool) × Bool → Int) : total f = ((f ((false, false), false) + f ((false, false), true)) + (f ((false, true), false) + f ((false, true), true))) + ((f ((true, false), false) + f ((true, false), true)) + (f ((true, true), false) + f ((true, true), true))) := by
  have two : ∀ g : Bool → Int, total g = g false + g true := fun g => by show g false + (g true + 0) = _; constructive_ring
  exact (total_pair f).trans ((TheTickMixesArrows.total_four _).trans (by rw [two, two, two, two]))

/-- What the meeting leaves: at each cell the four hands, added up with plus and minus. -/
theorem meeting_record {k m r : Int} (size : k * k = m * m + 2 * (r * r)) (some : 0 < m * m + r * r) (p q : Bool) :
    (met size some).record ((p, q), false) = wave (fun c d => (meetingHands k m r (c, d)).1) p q ∧ (met size some).record ((p, q), true) = wave (fun c d => (meetingHands k m r (c, d)).2) p q := by
  have start : ∀ x, (met size some).record x = times signs (times (spun (meetingHands k m r)) signs) x ((false, false), false) := fun x => total_unit _ _
  rw [start, start]
  constructor <;> cases p <;> cases q <;>
  · simp only [times, total_eight, signs, spun, sign, wave, unit, TheTickMixesArrows.byHand, reduceCtorEq, Prod.mk.injEq, and_true, and_false, ite_true, ite_false]
    constructive_ring

end Whole

end OneTickForTwo
