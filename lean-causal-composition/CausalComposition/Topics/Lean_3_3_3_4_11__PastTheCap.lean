/-
  3.3.3.4.11 Past the cap, the order shows
  ========================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_11__past-the-cap/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A. `Mirror`, and what one reading and two readings in a row count.
  B. `half_of_the_score`: each half of the score is bounded by what the near end sees when it asks twice.
  C. `past_the_cap_the_order_shows`: if that can't depend on the far question, the halves join: s₀² + s₁² ≤ 4, so s² ≤ 8.

  Known: Tsirelson (1980); one quantum end with no signalling, Barnum and others (2010); by halves, Carmi and Cohen (2018). See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_8__SquaresHere

namespace PastTheCap

open AnyNumberOfSteps EvenHere SquaresHere

variable {A J K : Type} [Entries A] [Entries J] [Entries K] [DecidableEq A]

/-! ## A. Reading by mirrors -/

/-- **A question at the near end:** a mirror, up to scale. R is symmetric and R² = h². Shape: every arrow is kept or turned over along R's own directions. -/
structure Mirror (R : Tab A A) (h : Int) : Prop where
  same : ∀ a b, R a b = R b a
  square : times R R = scaled (h * h) still

/-- The dot of two lists of arrows, one arrow for each j. -/
def dot (V W : Tab A J) : Int := total fun j => total fun a => V a j * W a j

/-- What answer s = 1 or −1 to the question R leaves of the arrows: hv + sRv. -/
def answered (h : Int) (R : Tab A A) (s : Int) (W : Tab A J) : Tab A J := fun a j => h * W a j + s * times R W a j

/-- How often answer s comes: squared lengths, each arrow j weighed by g j. -/
def countOf (h : Int) (R : Tab A A) (s : Int) (g : J → Int) (W : Tab A J) : Int := total fun j => g j * total fun a => answered h R s W a j * answered h R s W a j

/-- How often answer s and then answer r come when R and then R' are asked in a row. -/
def inARow (h : Int) (R R' : Tab A A) (s r : Int) (W : Tab A J) : Int := countOf h R' r (fun _ => 1) (answered h R s W)

omit [DecidableEq A] in
theorem dot_comm (V W : Tab A J) : dot V W = dot W V := total_congr fun _ => total_congr fun _ => Int.mul_comm ..

theorem total_add {B : Type} [Entries B] (f g : B → Int) : total (fun b => f b + g b) = total f + total g := by
  have : ∀ l : List B, (l.map fun b => f b + g b).sum = (l.map f).sum + (l.map g).sum := fun l => by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; constructive_ring
  exact this _

/-- p arrows of U and q of V, put end to end. -/
def mixed (p : Int) (U : Tab A J) (q : Int) (V : Tab A J) : Tab A J := fun a j => p * U a j + q * V a j

omit [DecidableEq A] in
theorem dot_mixed (U V W : Tab A J) (p q : Int) : dot (mixed p U q V) W = p * dot U W + q * dot V W := by
  unfold dot
  rw [← total_times, ← total_times, ← total_add]
  exact total_congr fun j => by rw [← total_times, ← total_times, ← total_add]; exact total_congr fun a => by unfold mixed; constructive_ring

omit [DecidableEq A] in
theorem mixed_dot (U V W : Tab A J) (p q : Int) : dot W (mixed p U q V) = p * dot W U + q * dot W V := by rw [dot_comm, dot_mixed, dot_comm U, dot_comm V]

omit [DecidableEq A] in
/-- A symmetric table may be moved to the other side of a dot. -/
theorem dot_moved {R : Tab A A} (same : ∀ a b, R a b = R b a) (V W : Tab A J) : dot (times R V) W = dot V (times R W) := total_congr fun j => by
  show (total fun a => (total fun b => R a b * V b j) * W a j) = total fun b => V b j * total fun a => R b a * W a j
  rw [total_congr fun a => (Int.mul_comm _ _).trans (total_times _ _).symm, total_swap]
  exact total_congr fun b => (total_congr fun a => by rw [same a b]; constructive_ring).trans (total_times _ _)

/-- A mirror keeps dots, up to h². -/
theorem dot_mirrored {R : Tab A A} {h : Int} (m : Mirror R h) (V W : Tab A J) : dot (times R V) (times R W) = h * h * dot V W := by
  have twice : times R (times R W) = mixed (h * h) W 0 W := by
    rw [← times_assoc, m.square, times_scaled, still_times]; exact funext fun _ => funext fun _ => by unfold scaled mixed; constructive_ring
  rw [dot_moved m.same, twice, mixed_dot]; constructive_ring

omit [DecidableEq A] in
/-- **The area rule** for lists of arrows: (V·W)² ≤ V²·W². Shape: a slanted box is no larger than the upright one with the same sides. -/
theorem area (V W : Tab A J) (pos : 0 < dot V V) : dot V W * dot V W ≤ dot V V * dot W W := by
  have sq : ∀ U : Tab A J, 0 ≤ dot U U := fun U => by
    have one : ∀ {B : Type} [Entries B] (f : B → Int), (∀ b, 0 ≤ f b) → 0 ≤ total f := fun {B} _ f h => by
      have : ∀ l : List B, 0 ≤ (l.map f).sum := fun l => by
        induction l with
        | nil => exact Int.le_refl _
        | cons b l ih => rw [List.map_cons, List.sum_cons]; exact Int.add_nonneg (h b) ih
      exact this _
    exact one _ fun j => one _ fun a => by rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
  have h := sq (mixed (dot V V) W (-dot V W) V)
  rw [dot_mixed, mixed_dot, mixed_dot, dot_comm W V] at h
  have h : 0 ≤ dot V V * (dot V V * dot W W - dot V W * dot V W) := by
    rw [show dot V V * (dot V V * dot W W - dot V W * dot V W) = dot V V * (dot V V * dot W W + -dot V W * dot V W) + -dot V W * (dot V V * dot V W + -dot V W * dot V V) by constructive_ring]; exact h
  exact Decidable.byContradiction fun no => absurd (Int.mul_neg_of_pos_of_neg pos (Int.sub_neg_of_lt (Int.not_le.1 no))) (Int.not_lt.2 h)

/-! ## B. Half the score -/

/-- The arrows, each turned over where the far answer is −1. -/
def signed (g : J → Int) (W : Tab A J) : Tab A J := fun a j => g j * W a j

/-- What one reading counts: half of everything, and a part that follows the mirror. -/
theorem count_is {R : Tab A A} {h : Int} (m : Mirror R h) {s : Int} (hs : s * s = 1) (g : J → Int) (W : Tab A J) :
    countOf h R s g W = 2 * h * h * dot (signed g W) W + 2 * s * h * dot (signed g W) (times R W) := by
  have mirrored : dot (signed g (times R W)) (times R W) = h * h * dot (signed g W) W := by
    rw [← dot_mirrored m]; refine total_congr fun j => total_congr fun a => ?_
    show g j * times R W a j * _ = (total fun b => R a b * (g j * W b j)) * _
    rw [total_congr fun b => show R a b * (g j * W b j) = g j * (R a b * W b j) by constructive_ring, total_times]; rfl
  have cross : dot (signed g (times R W)) W = dot (signed g W) (times R W) := total_congr fun j => total_congr fun a => by unfold signed; constructive_ring
  have open_up : countOf h R s g W = dot (mixed h (signed g W) s (signed g (times R W))) (mixed h W s (times R W)) := total_congr fun j => by
    rw [← total_times]; exact total_congr fun a => by unfold answered mixed signed; constructive_ring
  rw [open_up, dot_mixed, mixed_dot, mixed_dot, mirrored, cross,
    show h * (h * dot (signed g W) W + s * dot (signed g W) (times R W)) + s * (h * dot (signed g W) (times R W) + s * (h * h * dot (signed g W) W)) =
      h * h * dot (signed g W) W + 2 * s * h * dot (signed g W) (times R W) + s * s * (h * h * dot (signed g W) W) by constructive_ring, hs]
  constructive_ring

/-- All the runs of a reading: both answers together. -/
def runs (h : Int) (R : Tab A A) (W : Tab A J) : Int := countOf h R 1 (fun _ => 1) W + countOf h R (-1) (fun _ => 1) W

/-- How much oftener the near answer is the far one than not: the far answer times the near one, added up. -/
def balance (h : Int) (R : Tab A A) (g : J → Int) (W : Tab A J) : Int := countOf h R 1 g W - countOf h R (-1) g W

omit [Entries A] [Entries J] [DecidableEq A] in
theorem unsigned (W : Tab A J) : signed (fun _ => 1) W = W := funext fun _ => funext fun _ => Int.one_mul _

theorem runs_is {R : Tab A A} {h : Int} (m : Mirror R h) (W : Tab A J) : runs h R W = 4 * h * h * dot W W := by
  unfold runs; rw [count_is m (by decide), count_is m (by decide), unsigned]; constructive_ring

theorem balance_is {R : Tab A A} {h : Int} (m : Mirror R h) (g : J → Int) (W : Tab A J) : balance h R g W = 4 * h * dot (signed g W) (times R W) := by
  unfold balance; rw [count_is m (by decide), count_is m (by decide)]; constructive_ring

/-- How much oftener two near answers in a row are alike than not. -/
def alike (h : Int) (R R' : Tab A A) (W : Tab A J) : Int := inARow h R R' 1 1 W - inARow h R R' 1 (-1) W - inARow h R R' (-1) 1 W + inARow h R R' (-1) (-1) W

theorem alike_is {R R' : Tab A A} {h : Int} (m' : Mirror R' h) (W : Tab A J) : alike h R R' W = 16 * h * h * dot (times R W) (times R' W) := by
  have left : ∀ s, answered h R s W = mixed h W s (times R W) := fun _ => rfl
  have through : ∀ s, times R' (mixed h W s (times R W)) = mixed h (times R' W) s (times R' (times R W)) := fun s => funext fun a => funext fun j => by
    show (total fun b => R' a b * (h * W b j + s * times R W b j)) = h * (total fun b => R' a b * W b j) + s * total fun b => R' a b * times R W b j
    rw [← total_times, ← total_times, ← total_add]; exact total_congr fun b => by constructive_ring
  have each : ∀ s, inARow h R R' s 1 W - inARow h R R' s (-1) W = 4 * h * (h * h * dot W (times R' W) + 2 * s * h * dot (times R W) (times R' W) + s * s * dot (times R W) (times R' (times R W))) := fun s => by
    have b := balance_is m' (fun _ => 1) (answered h R s W)
    rw [unsigned, left, through, dot_mixed, mixed_dot, mixed_dot, ← dot_moved m'.same W (times R W), dot_comm (times R' W) (times R W)] at b
    refine Eq.trans (b := balance h R' (fun _ => 1) (answered h R s W)) rfl (b.trans ?_); constructive_ring
  have a := each 1; have b := each (-1)
  unfold alike
  rw [show inARow h R R' 1 1 W - inARow h R R' 1 (-1) W - inARow h R R' (-1) 1 W + inARow h R R' (-1) (-1) W = (inARow h R R' 1 1 W - inARow h R R' 1 (-1) W) - (inARow h R R' (-1) 1 W - inARow h R R' (-1) (-1) W) by constructive_ring, a, b]
  constructive_ring

/-- **Half the score.**
Plain words: with one far question, the near end's two agreements add up to at most what its own two answers in a row allow.
Shape: two arrows of one length, the sum of the two mirror images and the far answer's; the dot is at most the box.
Formal: with e = ±1 and far answers g = ±1, (balance R + e·balance R')² ≤ runs² · 2 · (1 + e·alike/(all in a row)), written without fractions. -/
theorem half_of_the_score {R R' : Tab A A} {h : Int} (m : Mirror R h) (m' : Mirror R' h) {e : Int} (he : e * e = 1) {g : J → Int} (hg : ∀ j, g j * g j = 1) {W : Tab A J} (pos : 0 < dot W W) :
    (balance h R g W + e * balance h R' g W) * (balance h R g W + e * balance h R' g W) ≤ 16 * h * h * dot W W * (2 * h * h * dot W W + 2 * e * dot (times R W) (times R' W)) := by
  have size : dot (signed g W) (signed g W) = dot W W := total_congr fun j => total_congr fun a => by
    show g j * W a j * (g j * W a j) = _; rw [show g j * W a j * (g j * W a j) = g j * g j * (W a j * W a j) by constructive_ring, hg, Int.one_mul]
  have box := area (signed g W) (mixed 1 (times R W) e (times R' W)) (by rw [size]; exact pos)
  rw [size, mixed_dot, dot_mixed, mixed_dot, mixed_dot, dot_mirrored m, dot_mirrored m', dot_comm (times R' W)] at box
  have wide : (0 : Int) ≤ 16 * (h * h) := Int.mul_nonneg (by decide) (by rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _)
  have box := Int.mul_le_mul_of_nonneg_left box wide
  rw [balance_is m, balance_is m']
  refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans box (Int.le_of_eq ?_))
  · constructive_ring
  · rw [show 16 * (h * h) * (dot W W * (1 * (1 * (h * h * dot W W) + e * dot (times R W) (times R' W)) + e * (1 * dot (times R W) (times R' W) + e * (h * h * dot W W)))) =
      16 * h * h * dot W W * (h * h * dot W W + 2 * e * dot (times R W) (times R' W) + e * e * (h * h * dot W W)) by constructive_ring, he]; constructive_ring

/-! ## C. The order joins the halves -/

/-- **The order never shows at the near end.** `waiting` holds the arrows there while the far end hasn't been written; `arrived b` what the far end leaves when it is written first with question b.
Asked twice in a row, the near end finds the same shares of all four pairs of answers in both orders. -/
def OrderNeverShows (h : Int) (R R' : Tab A A) (arrived : Bool → Tab A J) (waiting : Tab A K) : Prop :=
  ∀ b s r, (s = 1 ∨ s = -1) → (r = 1 ∨ r = -1) → inARow h R R' s r (arrived b) * dot waiting waiting = inARow h R R' s r waiting * dot (arrived b) (arrived b)

/-- **Past the cap, the order shows.**
Plain words: the near end is read by mirrors; the far end may be anything at all. If the near end, asked twice in a row, can't tell whether the far end was written yet or with which question, then the four-question score is at most 2√2. So past 2√2 the order shows.
Shape: the two halves of the score are the legs of a right triangle that fits in a circle of radius 2.
Formal: with Mᵦ the runs at far question b, P₀ = balance R + balance R' at b = 0 and P₁ = balance R − balance R' at b = 1, (P₀/M₀)² + (P₁/M₁)² ≤ 4 and (P₀/M₀ + P₁/M₁)² ≤ 8, written without fractions. -/
theorem past_the_cap_the_order_shows {R R' : Tab A A} {h : Int} (sized : 0 < h) (m : Mirror R h) (m' : Mirror R' h) {arrived : Bool → Tab A J} {far : Bool → J → Int} (answers : ∀ b j, far b j * far b j = 1)
    (some_arrive : ∀ b, 0 < dot (arrived b) (arrived b)) {waiting : Tab A K} (some_wait : 0 < dot waiting waiting) (hidden : OrderNeverShows h R R' arrived waiting) :
    let M := fun b => runs h R (arrived b)
    let P₀ := balance h R (far false) (arrived false) + balance h R' (far false) (arrived false)
    let P₁ := balance h R (far true) (arrived true) - balance h R' (far true) (arrived true)
    (P₀ * M true) * (P₀ * M true) + (P₁ * M false) * (P₁ * M false) ≤ 4 * ((M false * M true) * (M false * M true)) ∧
    (P₀ * M true + P₁ * M false) * (P₀ * M true + P₁ * M false) ≤ 8 * ((M false * M true) * (M false * M true)) := by
  intro M P₀ P₁
  -- what the near end sees when asked twice is the same for both far questions
  have seen : ∀ b, dot (times R (arrived b)) (times R' (arrived b)) * dot waiting waiting = dot (times R waiting) (times R' waiting) * dot (arrived b) (arrived b) := fun b => by
    have a := alike_is (R := R) m' (arrived b); have w := alike_is (R := R) m' waiting
    have same : alike h R R' (arrived b) * dot waiting waiting = alike h R R' waiting * dot (arrived b) (arrived b) := by
      unfold alike
      have e1 := hidden b 1 1 (.inl rfl) (.inl rfl); have e2 := hidden b 1 (-1) (.inl rfl) (.inr rfl); have e3 := hidden b (-1) 1 (.inr rfl) (.inl rfl); have e4 := hidden b (-1) (-1) (.inr rfl) (.inr rfl)
      constructive_linarith
    rw [a, w] at same
    refine Int.eq_of_mul_eq_mul_left (a := 16 * h * h) (Int.ne_of_gt (Int.mul_pos (Int.mul_pos (by decide) sized) sized)) ?_
    rw [← Int.mul_assoc, ← Int.mul_assoc]; exact same
  have joined : dot (times R (arrived false)) (times R' (arrived false)) * dot (arrived true) (arrived true) = dot (times R (arrived true)) (times R' (arrived true)) * dot (arrived false) (arrived false) := by
    refine Int.eq_of_mul_eq_mul_left (a := dot waiting waiting) (Int.ne_of_gt some_wait) ?_
    have e := seen false; have e' := seen true
    generalize dot waiting waiting = w at *; generalize dot (times R waiting) (times R' waiting) = k at *
    rw [show ∀ x y : Int, w * (x * y) = (x * w) * y from fun x y => by constructive_ring, e, show ∀ x y : Int, w * (x * y) = (x * w) * y from fun x y => by constructive_ring, e']; constructive_ring
  have half₀ := half_of_the_score m m' (e := 1) (by decide) (answers false) (some_arrive false)
  have half₁ := half_of_the_score m m' (e := -1) (by decide) (answers true) (some_arrive true)
  have hM : ∀ b, M b = 4 * h * h * dot (arrived b) (arrived b) := fun b => runs_is m _
  have hP₀ : balance h R (far false) (arrived false) + 1 * balance h R' (far false) (arrived false) = P₀ := by rw [Int.one_mul]
  have hP₁ : balance h R (far true) (arrived true) + -1 * balance h R' (far true) (arrived true) = P₁ := by rw [Int.neg_one_mul]; rfl
  rw [hP₀] at half₀; rw [hP₁] at half₁; rw [hM, hM]
  have n₀ := some_arrive false; have n₁ := some_arrive true
  generalize dot (arrived false) (arrived false) = N₀ at *; generalize dot (arrived true) (arrived true) = N₁ at *
  generalize dot (times R (arrived false)) (times R' (arrived false)) = K₀ at *; generalize dot (times R (arrived true)) (times R' (arrived true)) = K₁ at *
  generalize P₀ = p at *; generalize P₁ = q at *
  have sq : ∀ z : Int, 0 ≤ z * z := fun z => by rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _
  have a := Int.mul_le_mul_of_nonneg_left half₀ (sq (4 * h * h * N₁)); have b := Int.mul_le_mul_of_nonneg_left half₁ (sq (4 * h * h * N₀))
  have legs : (p * (4 * h * h * N₁)) * (p * (4 * h * h * N₁)) + (q * (4 * h * h * N₀)) * (q * (4 * h * h * N₀)) ≤ 4 * ((4 * h * h * N₀ * (4 * h * h * N₁)) * (4 * h * h * N₀ * (4 * h * h * N₁))) := by
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans (Int.add_le_add a b) (Int.le_of_eq ?_))
    · constructive_ring
    · rw [show 4 * h * h * N₁ * (4 * h * h * N₁) * (16 * h * h * N₀ * (2 * h * h * N₀ + 2 * 1 * K₀)) + 4 * h * h * N₀ * (4 * h * h * N₀) * (16 * h * h * N₁ * (2 * h * h * N₁ + 2 * -1 * K₁)) =
        4 * ((4 * h * h * N₀ * (4 * h * h * N₁)) * (4 * h * h * N₀ * (4 * h * h * N₁))) + 512 * (h * h * h * h * h * h) * (N₀ * N₁) * (K₀ * N₁ - K₁ * N₀) by constructive_ring, joined]
      constructive_ring
  refine ⟨legs, ?_⟩
  have gap := sq (p * (4 * h * h * N₁) - q * (4 * h * h * N₀))
  constructive_linarith

end PastTheCap
