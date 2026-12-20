/-
  4.1.5 The speed ruler: from a clock and a ruler read as one value
  ==================================================================

  Companion: topics/4__gravity/4_1_5__speed-ruler/README.md and its checks.py. Core Lean 4.37.0-rc1 only
  (no mathlib), no `sorry`. `grind` does the arithmetic.

  Brennan (Dec 6, 2026): "Start it", to deriving the speed ruler so that Reality Check's first speed target (L1)
  can count. Until now the ruler that turns an element of a dial into a speed, v = (s − 1)/(s + 1) with s the
  lift, and the moving clock's rate 2D/(D² + 1), were read in from Einstein and Bondi (C114: "a choice of ruler").

  The reading this file rests on, stated once. A frame is a clock and a ruler (axiom 2). Read a step between two
  events, t ticks of the clock and x cells of the ruler, as ONE two-part value t + x·u of a plane (C115), where
  the move u, one cell of the ruler, has u·u = p·u + q. Read a change to a moving frame as one of axiom 6's turns
  at a cell: a rule that can't tell where the frame's zero sits (C119). Nothing else is put in. The reading is
  the relativity principle in the theory's words, and whether axiom 2's own zero covers it is Brennan's call; the
  page says so. Everything below is proved for any p and q.

  A. `frame_change_is_turn`: such a change multiplies by one fixed value of the plane (C119 on the plane), so
     changes chain by multiplying (`turns_chain`), are straight (`turn_adds`, `turn_scales`) and are undone
     (`turn_undone`).
  B. The ruler. The turned clock's ticks lie on the line x = v·t with v = (ruler part)/(clock part) of the
     turn's value (`clock_line`, `clock_on_line`): that is `speed`. It doesn't depend on units (`speed_units`).
     Chaining two changes gives speed (v + w + p·v·w)/(1 + q·v·w) (`speed_chain`): Einstein's rule at p = 0,
     q = 1/c² (`einstein`), Galileo's at q = 0 (`galileo`). Undoing a change reverses its speed exactly when
     p = 0 (`undo_reverses`, `undo_speed`).
  C. Walls. A value's size is x² + p·x·y − q·y² (C115's `psize`); sizes multiply, so a ray of size zero stays
     one under every change (`wall_absorbs`): its speed solves 1 + p·v − q·v² = 0 (`size_speed`), the same in
     every frame. With p = 0 and q·c² = 1 that speed is c (`light_iff_wall`, `light_stays_light`), slower rays
     are exactly the ones of positive size (`below_light_iff`), and slower chained with slower is slower
     (`below_chain`). At q = 0 no finite speed is shared (`galileo_no_light`), at q < 0 none at all
     (`circle_no_light`). So one observed fact, a finite speed every frame agrees on, picks the split plane and
     sets q = 1/c².
  D. The dial. The two walls stretch by `plus` and `minus`, each multiplying under chaining (`plus_mul`,
     `minus_mul`). Their ratio is the lift (`lift_mul`), so the one-number element a = (lift − 1)/k composes by
     the operation on dial k (`ruler_is_operation`), and the speed is c·(lift − 1)/(lift + 1)
     (`speed_from_lift`, `speed_of_element`): the old ruler, now a theorem.
  E. The clock. With no time direction the changes that keep a frame's unit all have size one
     (`size_one_of_no_time_direction`; the time-reverse of a turn is the turn by its mirror, `reverse_is_mirror`);
     dropping that lets a one-wall family through (`one_wall_family`). A size-one change moving at v slows the
     clock by r with r² = 1 − q·v² (`clock_rate`), keeps the interval (`interval_kept`), and its lift is the
     forward wall's stretch squared (`lift_is_doppler_sq`).
  F. Names for the answer sheet. `turnOf c D` is the size-one turn whose forward wall stretches by D, `clockRay D` the
     same direction without the division, so D = 0 is the wall itself (`turnOf_size`, `turnOf_mul`,
     `turn_is_turnOf`, `turnOf_rate`, `rate_pos`, `ray_mul`, `ray_size`, `ray_speed_sq_lt`, `ray_speed_sq_eq`, `rate_sq_ray`), and the tie to the ruler
     C114 read in (`speed_is_wall_speed`, `ray_speed_sq_doppler`).

  Known mathematics throughout: Ignatowski (1910, 1911), Frank and Rothe (1911), Lévy-Leblond (1976), Mermin
  (1984); the plane form is the classical one of Yaglom (1979). See the page's Known vs new.
-/
import FusedAlgebra.Topics.Lean_0_4_4_1__NumberJobs
import FusedAlgebra.Topics.Lean_4_4_29_32_1_2__NoSharedZero
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing

namespace SpeedRuler

open NumberJobs

/-- A frame's reading of a step: `x` ticks of its clock and `y` cells of its ruler, as one two-part value. -/
abbrev V := Pl Rat

/-- One tick of the clock and no cells: the clock's own direction. -/
def tick : V := ⟨1, 0⟩

/-! ## A. A change of frame that can't tell the zero is a multiplication -/

theorem pmul_tick (p q : Rat) (v : V) : pmul p q v tick = v := by
  simp only [pmul, tick]; ext <;> simp <;> grind

theorem pmul_assoc (p q : Rat) (a b c : V) : pmul p q (pmul p q a b) c = pmul p q a (pmul p q b c) := by
  simp only [pmul]; ext <;> simp <;> grind

theorem pmul_comm (p q : Rat) (a b : V) : pmul p q a b = pmul p q b a := by
  simp only [pmul]; ext <;> simp <;> grind

/-- **A change of frame multiplies by one fixed value: a turn and a stretch.** If the rule T can't tell where the
frame's zero sits (moving the zero by any value c and then changing frame is the same as changing frame and then
moving the zero), then T multiplies by one fixed value: the reading of the old clock's tick. A value is a turn (its
size-one part) and a stretch (its size); the speed reads only the turn. This is C119 (`NoSharedZero.rezero_is_mult`)
on the plane. Familiar terms, with the dials (u² = p·u + q, so the kind is set by the sign of p² + 4q): Lorentz boost
(p = 0, q = 1/c²), a hyperbolic turn; Galilean boost (q = 0), a parabolic turn; rotation (p² + 4q < 0), an elliptic
turn. The name keeps "turn" as the umbrella word for all three. -/
theorem frame_change_is_turn (p q : Rat) (T : V → V) (h : ∀ c v, T (pmul p q c v) = pmul p q c (T v)) :
    ∀ v, T v = pmul p q v (T tick) :=
  NoSharedZero.rezero_is_mult (pmul p q) tick (pmul_tick p q) T h

/-- Two changes in a row are one change, by the product of their values. -/
theorem turns_chain (p q : Rat) (z w v : V) : pmul p q (pmul p q v z) w = pmul p q v (pmul p q z w) :=
  pmul_assoc p q v z w

/-- A change of frame is straight: it adds. -/
theorem turn_adds (p q : Rat) (z a b : V) :
    pmul p q ⟨a.x + b.x, a.y + b.y⟩ z = ⟨(pmul p q a z).x + (pmul p q b z).x, (pmul p q a z).y + (pmul p q b z).y⟩ := by
  simp only [pmul]; ext <;> simp <;> grind

/-- A change of frame is straight: it scales. -/
theorem turn_scales (p q r : Rat) (z a : V) :
    pmul p q ⟨r * a.x, r * a.y⟩ z = ⟨r * (pmul p q a z).x, r * (pmul p q a z).y⟩ := by
  simp only [pmul]; ext <;> simp <;> grind

/-- The mirror of a value: the other root of the move, u ↦ p − u. -/
def mirror (p : Rat) (z : V) : V := ⟨z.x + p * z.y, -z.y⟩

/-- A value times its mirror is its size, a plain number. -/
theorem mul_mirror (p q : Rat) (z : V) : pmul p q z (mirror p z) = ⟨psize p q z, 0⟩ := by
  simp only [pmul, mirror, psize]; ext <;> simp <;> grind

/-- A change of nonzero size is undone by its mirror over its size. -/
theorem turn_undone (p q : Rat) (z v : V) (h : psize p q z ≠ 0) :
    pmul p q (pmul p q v z) ⟨(mirror p z).x / psize p q z, (mirror p z).y / psize p q z⟩ = v := by
  have hm := mul_mirror p q z
  have hx : (pmul p q z (mirror p z)).x = psize p q z := by rw [hm]
  have hy : (pmul p q z (mirror p z)).y = 0 := by rw [hm]
  simp only [pmul, mirror, psize] at *
  ext <;> simp <;> grind

/-! ## B. The ruler: a speed is cells of the ruler per tick of the clock -/

/-- The speed of the frame a value turns to: the ruler part of the turned clock over its clock part. -/
def speed (z : V) : Rat := z.y / z.x

/-- The turned clock's t ticks, read in the old frame. -/
theorem clock_line (p q t : Rat) (z : V) : pmul p q ⟨t, 0⟩ z = ⟨t * z.x, t * z.y⟩ := by
  simp only [pmul]; ext <;> simp <;> grind

/-- They lie on the line x = v·t with v the speed: the ruler reads off the clock's motion. -/
theorem clock_on_line (p q t : Rat) (z : V) (hz : z.x ≠ 0) :
    (pmul p q ⟨t, 0⟩ z).y = speed z * (pmul p q ⟨t, 0⟩ z).x := by
  rw [clock_line]; unfold speed; simp only; grind

/-- The speed doesn't depend on the units the new frame keeps. -/
theorem speed_units (r : Rat) (z : V) (hr : r ≠ 0) (hz : z.x ≠ 0) : speed ⟨r * z.x, r * z.y⟩ = speed z := by
  unfold speed; simp only; grind

/-- **Speeds compose.** Chaining a change at speed v with one at speed w gives (v + w + p·v·w)/(1 + q·v·w). -/
theorem speed_chain (p q : Rat) (z w : V) (hz : z.x ≠ 0) (hw : w.x ≠ 0)
    (h : 1 + q * speed z * speed w ≠ 0) :
    speed (pmul p q z w) * (1 + q * speed z * speed w) = speed z + speed w + p * speed z * speed w := by
  have hx : (pmul p q z w).x = z.x * w.x * (1 + q * speed z * speed w) := by
    unfold speed; simp only [pmul]; grind
  have hy : (pmul p q z w).y = z.x * w.x * (speed z + speed w + p * speed z * speed w) := by
    unfold speed; simp only [pmul]; grind
  have hne : (pmul p q z w).x ≠ 0 := by
    rw [hx]; intro h0
    rcases Rat.mul_eq_zero.mp h0 with h1 | h1
    · rcases Rat.mul_eq_zero.mp h1 with h2 | h2 <;> contradiction
    · contradiction
  have hs : speed (pmul p q z w) * (pmul p q z w).x = (pmul p q z w).y := by
    unfold speed; exact Rat.div_mul_cancel hne
  generalize speed (pmul p q z w) = s at *
  generalize speed z = v at *
  generalize speed w = v' at *
  generalize (pmul p q z w).x = X at *
  generalize (pmul p q z w).y = Y at *
  subst hx; subst hy
  have hzw : z.x * w.x ≠ 0 := by
    intro h0; rcases Rat.mul_eq_zero.mp h0 with h2 | h2 <;> contradiction
  have e : (s * (1 + q * v * v') - (v + v' + p * v * v')) * (z.x * w.x) = 0 := by grind
  rcases Rat.mul_eq_zero.mp e with h1 | h1
  · grind
  · contradiction

/-- Einstein's rule: with p = 0 and q = 1/c², (v + w)/(1 + v·w/c²). -/
theorem einstein (q : Rat) (z w : V) (hz : z.x ≠ 0) (hw : w.x ≠ 0) (h : 1 + q * speed z * speed w ≠ 0) :
    speed (pmul 0 q z w) * (1 + q * speed z * speed w) = speed z + speed w := by
  have := speed_chain 0 q z w hz hw h; grind

/-- Galileo's rule: on the dual plane (p = 0, q = 0) speeds add. -/
theorem galileo (z w : V) (hz : z.x ≠ 0) (hw : w.x ≠ 0) : speed (pmul 0 0 z w) = speed z + speed w := by
  have := speed_chain 0 0 z w hz hw (by grind); grind

/-- With p = 0 the undo of a change runs at the opposite speed (reciprocity comes out). -/
theorem undo_reverses (z : V) : speed (mirror 0 z) = -speed z := by
  unfold speed mirror; simp only; grind

/-- With p ≠ 0 it doesn't: the undo runs at −v/(1 + p·v). The far clocks are set unevenly. -/
theorem undo_speed (p : Rat) (z : V) (hz : z.x ≠ 0) (h : 1 + p * speed z ≠ 0) :
    speed (mirror p z) * (1 + p * speed z) = -speed z := by
  have hx : (mirror p z).x = z.x * (1 + p * speed z) := by unfold speed mirror; simp only; grind
  have hne : (mirror p z).x ≠ 0 := by
    rw [hx]; intro h0; rcases Rat.mul_eq_zero.mp h0 with h1 | h1 <;> contradiction
  have hs : speed (mirror p z) * (mirror p z).x = (mirror p z).y := by unfold speed; exact Rat.div_mul_cancel hne
  have hy : (mirror p z).y = -(z.x * speed z) := by unfold speed mirror; simp only; grind
  generalize speed (mirror p z) = s at *
  generalize (mirror p z).x = X at *
  generalize (mirror p z).y = Y at *
  generalize speed z = v at *
  subst hx; subst hy
  have e : (s * (1 + p * v) + v) * z.x = 0 := by grind
  rcases Rat.mul_eq_zero.mp e with h1 | h1
  · grind
  · contradiction

/-- Setting the far clocks again (t ↦ t + (p/2)·x, the ruler left alone) is a change of the move, u ↦ u − p/2,
which squares to the plain number q + p²/4: every plane can be read with p = 0, and the clock's own direction
doesn't move. -/
theorem reset_far_clocks (p q : Rat) (a b : V) :
    let s : V → V := fun v => ⟨v.x + p / 2 * v.y, v.y⟩
    s (pmul p q a b) = pmul 0 (q + p * p / 4) (s a) (s b) ∧ s tick = tick := by
  simp only [pmul, tick]
  constructor
  · ext <;> simp <;> grind
  · ext <;> simp <;> grind

/-! ## C. Walls: the speeds every frame agrees on -/

/-- A value's size in terms of its speed: x²·(1 + p·v − q·v²). -/
theorem size_speed (p q : Rat) (z : V) (hz : z.x ≠ 0) :
    psize p q z = z.x * z.x * (1 + p * speed z - q * (speed z * speed z)) := by
  unfold speed psize; grind

/-- **The wall absorbs.** A ray of size zero has size zero after every change of frame. -/
theorem wall_absorbs (p q : Rat) (z w : V) (h : psize p q z = 0) : psize p q (pmul p q z w) = 0 := by
  rw [psize_mul, h]; grind

-- `sq_nn`: same statement as `Moves.Missing.sq_nonneg`, kept there (one proof per fact, Dec 17, 2026).

-- `sq_pos`: same statement as `LeaningHelix.Spin.sq_pos'`, kept there (one proof per fact, Dec 17, 2026).

/-- With p = 0 and q·c² = 1, a ray moves at speed c exactly when its size is zero. -/
theorem light_iff_wall (q c : Rat) (hq : q * (c * c) = 1) (z : V) (hz : z.x ≠ 0) :
    speed z * speed z = c * c ↔ psize 0 q z = 0 := by
  rw [size_speed 0 q z hz]
  have hx := LeaningHelix.Spin.sq_pos' z.x hz
  constructor
  · intro e; rw [e, hq]; grind
  · intro e
    rcases Rat.mul_eq_zero.mp e with h1 | h1
    · grind
    · have e2 : q * (speed z * speed z) * (c * c) = 1 * (c * c) := by
        have : q * (speed z * speed z) = 1 := by grind
        rw [this]
      grind

/-- Slower than c exactly when the size is positive. -/
theorem below_light_iff (q c : Rat) (hq : q * (c * c) = 1) (z : V) (hz : z.x ≠ 0) :
    speed z * speed z < c * c ↔ 0 < psize 0 q z := by
  rw [size_speed 0 q z hz]
  have hx := LeaningHelix.Spin.sq_pos' z.x hz
  have hc : 0 < c * c := by
    have : c ≠ 0 := by intro h0; subst h0; grind
    exact LeaningHelix.Spin.sq_pos' c this
  have hq0 : 0 < q := by
    rcases (@Rat.le_total q 0) with h1 | h1
    · have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hc); grind
    · rcases Rat.le_iff_lt_or_eq.mp h1 with h2 | h2
      · exact h2
      · subst h2; grind
  generalize speed z * speed z = s at *
  generalize z.x * z.x = X at *
  generalize c * c = C at *
  constructor
  · intro h
    have h1 : q * s < q * C := Rat.mul_lt_mul_of_pos_left h hq0
    have h2 : 0 < 1 - q * s := by grind
    have := Rat.mul_pos hx h2
    grind
  · intro h
    rcases (@Rat.le_total C s) with h1 | h1
    · exfalso
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hq0)
      have h3 : 1 - q * s ≤ 0 := by grind
      have h4 : X * (1 - q * s) ≤ X * 0 := Rat.mul_le_mul_of_nonneg_left h3 (Rat.le_of_lt hx)
      grind
    · rcases Rat.le_iff_lt_or_eq.mp h1 with h2 | h2
      · exact h2
      · exfalso
        have e0 : 1 + 0 * speed z - q * s = 0 := by rw [h2]; grind
        rw [e0] at h; grind

/-- A ray of positive size has a clock part. -/
theorem clock_part_of_size (q : Rat) (hq : 0 ≤ q) (z : V) (h : 0 < psize 0 q z) : z.x ≠ 0 := by
  intro h0
  have := Rat.mul_nonneg hq (Moves.Missing.sq_nonneg z.y)
  unfold psize at h; rw [h0] at h; grind

/-- **Light stays light.** A ray at speed c, after any change of frame that leaves it a clock part, is at c. -/
theorem light_stays_light (q c : Rat) (hq : q * (c * c) = 1) (z w : V) (hz : z.x ≠ 0)
    (hzw : (pmul 0 q z w).x ≠ 0) (h : speed z * speed z = c * c) :
    speed (pmul 0 q z w) * speed (pmul 0 q z w) = c * c :=
  (light_iff_wall q c hq _ hzw).mpr (wall_absorbs 0 q z w ((light_iff_wall q c hq z hz).mp h))

/-- **Slower stays slower.** Sizes multiply, so two changes below c chain to one below c. -/
theorem below_chain (q : Rat) (z w : V) (hz : 0 < psize 0 q z) (hw : 0 < psize 0 q w) :
    0 < psize 0 q (pmul 0 q z w) := by
  rw [psize_mul]; exact Rat.mul_pos hz hw

/-- On the dual plane (q = 0) no ray with a clock part has size zero: Galileo's frames share no finite speed. -/
theorem galileo_no_light (z : V) (h : psize 0 0 z = 0) : z.x = 0 := by
  unfold psize at h
  have e : z.x * z.x = 0 := by grind
  rcases Rat.mul_eq_zero.mp e with h1 | h1 <;> exact h1

/-- On a complex plane (q < 0) only the zero value has size zero: no speed is shared, and none is a limit. -/
theorem circle_no_light (q : Rat) (hq : q < 0) (z : V) (h : psize 0 q z = 0) : z.x = 0 ∧ z.y = 0 := by
  unfold psize at h
  have h1 := Moves.Missing.sq_nonneg z.x
  have h2 := Moves.Missing.sq_nonneg z.y
  have h3 : 0 ≤ -q * (z.y * z.y) := Rat.mul_nonneg (by grind) h2
  have ex : z.x * z.x = 0 := by grind
  have ey : -q * (z.y * z.y) = 0 := by grind
  constructor
  · rcases Rat.mul_eq_zero.mp ex with h4 | h4 <;> exact h4
  · rcases Rat.mul_eq_zero.mp ey with h4 | h4
    · exfalso; grind
    · rcases Rat.mul_eq_zero.mp h4 with h5 | h5 <;> exact h5

/-! ## D. The dial: the lift is the ratio of the two walls' stretches -/

/-- How a value stretches the forward wall, and the backward one (p = 0, light speed c). -/
def plus (c : Rat) (z : V) : Rat := z.x + z.y / c
def minus (c : Rat) (z : V) : Rat := z.x - z.y / c

theorem plus_mul (q c : Rat) (hq : q * (c * c) = 1) (z w : V) :
    plus c (pmul 0 q z w) = plus c z * plus c w := by
  have hc : c ≠ 0 := by intro h0; subst h0; grind
  have hqq : q = 1 / (c * c) := by grind
  unfold plus; simp only [pmul]; subst hqq; grind

theorem minus_mul (q c : Rat) (hq : q * (c * c) = 1) (z w : V) :
    minus c (pmul 0 q z w) = minus c z * minus c w := by
  have hc : c ≠ 0 := by intro h0; subst h0; grind
  have hqq : q = 1 / (c * c) := by grind
  unfold minus; simp only [pmul]; subst hqq; grind

/-- The size is the product of the two stretches. -/
theorem size_is_walls (q c : Rat) (hq : q * (c * c) = 1) (z : V) : psize 0 q z = plus c z * minus c z := by
  have hc : c ≠ 0 := by intro h0; subst h0; grind
  have hqq : q = 1 / (c * c) := by grind
  unfold plus minus psize; subst hqq; grind

/-- The lift of a change of frame: forward stretch over backward stretch. It needs no unit. -/
def lift (c : Rat) (z : V) : Rat := plus c z / minus c z

/-- **Lifts multiply.** -/
theorem lift_mul (q c : Rat) (hq : q * (c * c) = 1) (z w : V) (hz : minus c z ≠ 0) (hw : minus c w ≠ 0) :
    lift c (pmul 0 q z w) = lift c z * lift c w := by
  unfold lift; rw [plus_mul q c hq, minus_mul q c hq]; grind

/-- **The ruler is the operation.** Name a change of frame by the one number a with 1 + k·a = lift (the element
of dial k whose slope is the lift). Chaining changes composes the names by a ∘ₖ b = a + b + k·a·b. -/
theorem ruler_is_operation (q c k : Rat) (hq : q * (c * c) = 1) (hk : k ≠ 0) (z w : V)
    (hz : minus c z ≠ 0) (hw : minus c w ≠ 0) :
    (lift c (pmul 0 q z w) - 1) / k = CircleOp.circK k ((lift c z - 1) / k) ((lift c w - 1) / k) := by
  rw [lift_mul q c hq z w hz hw]; unfold CircleOp.circK; grind

/-- **The speed from the lift:** v = c·(s − 1)/(s + 1). The ruler C114 read in is a theorem. -/
theorem speed_from_lift (c : Rat) (hc : c ≠ 0) (z : V) (hz : z.x ≠ 0) (hm : minus c z ≠ 0) :
    speed z = c * ((lift c z - 1) / (lift c z + 1)) := by
  have hd : plus c z - minus c z = 2 * (z.y / c) := by unfold plus minus; grind
  have hs : plus c z + minus c z = 2 * z.x := by unfold plus minus; grind
  unfold lift speed
  generalize plus c z = P at *
  generalize minus c z = M at *
  have h1 : P / M - 1 = (2 * (z.y / c)) / M := by grind
  have h2 : P / M + 1 = (2 * z.x) / M := by grind
  rw [h1, h2]
  have h3 : (2 * z.x) ≠ 0 := by grind
  grind

/-- The same in the dial's letters: the element a on dial k has slope m = 1 + k·a, and its speed is
c·k·a/(2 + k·a). -/
theorem speed_of_element (c k : Rat) (hc : c ≠ 0) (z : V) (hz : z.x ≠ 0) (hm : minus c z ≠ 0) (hk : k ≠ 0) :
    let a := (lift c z - 1) / k
    speed z = c * (k * a / (2 + k * a)) := by
  intro a
  have e : k * a = lift c z - 1 := by simp only [a]; grind
  rw [e, speed_from_lift c hc z hz hm]
  have : 2 + (lift c z - 1) = lift c z + 1 := by grind
  rw [this]

/-! ## E. The clock: no time direction makes the unit-keeping changes size one -/

/-- A reading with time run the other way (p = 0). -/
def reverse (v : V) : V := ⟨-v.x, v.y⟩

/-- The time-reverse of the turn by z is the turn by its mirror, which runs at the opposite speed. -/
theorem reverse_is_mirror (q : Rat) (z v : V) :
    reverse (pmul 0 q (reverse v) z) = pmul 0 q v (mirror 0 z) := by
  simp only [reverse, pmul, mirror]; ext <;> simp <;> grind

/-- **No time direction gives size one.** Let `Same` pick out the changes of frame that keep the frame's unit of
size. If they chain, if the time-reverse of one is one (no time direction), and if the only one that stays at
rest with its clock running forward is no change at all, then every one below the wall has size exactly 1. -/
theorem size_one_of_no_time_direction (p q : Rat) (Same : V → Prop)
    (chain : ∀ z w, Same z → Same w → Same (pmul p q z w))
    (rev : ∀ z, Same z → Same (mirror p z))
    (rest : ∀ r : Rat, 0 < r → Same ⟨r, 0⟩ → r = 1)
    (z : V) (hz : Same z) (hpos : 0 < psize p q z) : psize p q z = 1 := by
  have h := chain z (mirror p z) hz (rev z hz)
  rw [mul_mirror] at h
  exact rest _ hpos h

/-- The condition can't be dropped: the changes that leave the forward wall alone (x + y = 1, at c = 1) chain and
hold only the identity at rest, yet one of them has size 3. They are not closed under time reversal. -/
theorem one_wall_family :
    let Same : V → Prop := fun z => z.x + z.y = 1
    (∀ z w, Same z → Same w → Same (pmul 0 1 z w)) ∧ (∀ r : Rat, 0 < r → Same ⟨r, 0⟩ → r = 1) ∧
      Same ⟨2, -1⟩ ∧ psize 0 1 ⟨2, -1⟩ = 3 ∧ ¬ Same (mirror 0 ⟨2, -1⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z w hz hw
    simp only [pmul] at *
    have e : z.x * w.x + 1 * z.y * w.y + (z.x * w.y + z.y * w.x + 0 * z.y * w.y) = (z.x + z.y) * (w.x + w.y) := by
      grind
    rw [e, hz, hw]; grind
  · intro r _ h; simp only at h; grind
  · show (2 : Rat) + -1 = 1; grind
  · unfold psize; simp only; grind
  · show ¬ ((2 : Rat) + 0 * -1 + - -1 = 1); grind

/-- **The moving clock's rate.** A size-one change with clock part a moves at v and stretches the resting clock's
count of the moving clock's ticks by a (`clock_line`), so the moving clock runs at r = 1/a, and
r² = 1 − q·v². With q = 1/c² that is r²·c² = c² − v². -/
theorem clock_rate (q : Rat) (z : V) (hz : z.x ≠ 0) (h : psize 0 q z = 1) :
    (1 / z.x) * (1 / z.x) = 1 - q * (speed z * speed z) := by
  rw [size_speed 0 q z hz] at h
  have hx := LeaningHelix.Spin.sq_pos' z.x hz
  generalize speed z * speed z = s at *
  have e : (1 / z.x) * (1 / z.x) * (z.x * z.x) = 1 := by
    have : 1 / z.x * z.x = 1 := Rat.div_mul_cancel hz
    grind
  generalize 1 / z.x = r at *
  have e2 : (r * r - (1 - q * s)) * (z.x * z.x) = 0 := by grind
  rcases Rat.mul_eq_zero.mp e2 with h1 | h1
  · grind
  · exfalso; grind

/-- A size-one change keeps the interval of every step. -/
theorem interval_kept (p q : Rat) (z d : V) (h : psize p q z = 1) : psize p q (pmul p q d z) = psize p q d := by
  rw [psize_mul, h]; grind

/-- For a size-one change the lift is the forward stretch squared: Bondi's k, the Doppler factor, squared. -/
theorem lift_is_doppler_sq (q c : Rat) (hq : q * (c * c) = 1) (z : V) (h : psize 0 q z = 1) :
    lift c z = plus c z * plus c z := by
  have hs := size_is_walls q c hq z
  rw [h] at hs
  have hm : minus c z ≠ 0 := by intro h0; rw [h0] at hs; grind
  unfold lift
  generalize plus c z = P at *
  generalize minus c z = M at *
  grind

/-! ## F. Names for the answer sheet -/

/-- The size-one turn whose forward wall stretches by D (D > 0): a hyperbolic turn (q·c² = 1 here); familiar names:
Lorentz boost, squeeze. -/
def turnOf (c D : Rat) : V := ⟨(D * D + 1) / (2 * D), c * (D * D - 1) / (2 * D)⟩

theorem turnOf_plus (c D : Rat) (hc : c ≠ 0) (hD : D ≠ 0) : plus c (turnOf c D) = D := by
  unfold plus turnOf; simp only; grind

theorem turnOf_minus (c D : Rat) (hc : c ≠ 0) (hD : D ≠ 0) : minus c (turnOf c D) = 1 / D := by
  unfold minus turnOf; simp only; grind

theorem turnOf_size (q c D : Rat) (hq : q * (c * c) = 1) (hD : D ≠ 0) : psize 0 q (turnOf c D) = 1 := by
  have hc : c ≠ 0 := by intro h0; subst h0; grind
  rw [size_is_walls q c hq, turnOf_plus c D hc hD, turnOf_minus c D hc hD]; grind

/-- Chaining multiplies the stretches. -/
theorem turnOf_mul (q c D E : Rat) (hq : q * (c * c) = 1) (hD : D ≠ 0) (hE : E ≠ 0) :
    pmul 0 q (turnOf c D) (turnOf c E) = turnOf c (D * E) := by
  have hc : c ≠ 0 := by intro h0; subst h0; grind
  have hqq : q = 1 / (c * c) := by grind
  subst hqq
  simp only [pmul, turnOf]; ext <;> simp <;> grind

/-- Every size-one change is `turnOf` of its forward stretch. -/
theorem turn_is_turnOf (q c : Rat) (hq : q * (c * c) = 1) (z : V) (h : psize 0 q z = 1) :
    z = turnOf c (plus c z) := by
  have hc : c ≠ 0 := by intro h0; subst h0; grind
  have hs := size_is_walls q c hq z
  rw [h] at hs
  have hP : plus c z ≠ 0 := by intro h0; rw [h0] at hs; grind
  have hx : z.x = (plus c z + minus c z) / 2 := by unfold plus minus; grind
  have hy : z.y = c * (plus c z - minus c z) / 2 := by unfold plus minus; grind
  have hM : minus c z = 1 / plus c z := by grind
  unfold turnOf
  ext
  · simp only; rw [hx, hM]; generalize plus c z = P at *; grind
  · simp only; rw [hy, hM]; generalize plus c z = P at *; grind

theorem turnOf_speed (c D : Rat) (hD : D ≠ 0) : speed (turnOf c D) = c * (D * D - 1) / (D * D + 1) := by
  have hp : D * D + 1 ≠ 0 := by have := Moves.Missing.sq_nonneg D; grind
  unfold speed turnOf; simp only; grind

/-- The clock rate of the turn by D: one over its clock part, 2D/(D² + 1). -/
def rate (D : Rat) : Rat := 2 * D / (D * D + 1)

theorem turnOf_rate (c D : Rat) (hD : D ≠ 0) : 1 / (turnOf c D).x = rate D := by
  have hp : D * D + 1 ≠ 0 := by have := Moves.Missing.sq_nonneg D; grind
  unfold turnOf rate; simp only; grind

/-- Positive below light. -/
theorem rate_pos (D : Rat) (h : 0 < D) : 0 < rate D := LeaningHelix.Doppler.rate_pos D h

/-- The same direction with no division, at c = 1: D = 0 is the wall itself, a ray of light. -/
def clockRay (D : Rat) : V := ⟨D * D + 1, D * D - 1⟩

theorem ray_clock (D : Rat) : (clockRay D).x ≠ 0 := by have := Moves.Missing.sq_nonneg D; unfold clockRay; simp only; grind

/-- A ray is its turn in other units. -/
theorem ray_is_turn (D : Rat) (hD : D ≠ 0) : clockRay D = ⟨2 * D * (turnOf 1 D).x, 2 * D * (turnOf 1 D).y⟩ := by
  unfold clockRay turnOf; ext <;> simp <;> grind

/-- Chaining two rays is the ray of the product, up to units. -/
theorem ray_mul (D E : Rat) : pmul 0 1 (clockRay D) (clockRay E) = ⟨2 * (clockRay (D * E)).x, 2 * (clockRay (D * E)).y⟩ := by
  simp only [pmul, clockRay]; ext <;> simp <;> grind

theorem ray_size (D : Rat) : psize 0 1 (clockRay D) = 4 * (D * D) := by
  unfold psize clockRay; simp only; grind

/-- A ray is slower than light exactly when D ≠ 0. -/
theorem ray_speed_sq_lt (D : Rat) : speed (clockRay D) * speed (clockRay D) < 1 * 1 ↔ D ≠ 0 := by
  rw [below_light_iff 1 1 (by grind) (clockRay D) (ray_clock D), ray_size]
  constructor
  · intro h h0; subst h0; grind
  · intro h; have := LeaningHelix.Spin.sq_pos' D h; grind

/-- It is light exactly at D = 0, the wall. -/
theorem ray_speed_sq_eq (D : Rat) : speed (clockRay D) * speed (clockRay D) = 1 * 1 ↔ D = 0 := by
  rw [light_iff_wall 1 1 (by grind) (clockRay D) (ray_clock D), ray_size]
  constructor
  · intro h
    have e : D * D = 0 := by grind
    rcases Rat.mul_eq_zero.mp e with h1 | h1 <;> exact h1
  · intro h; subst h; grind

/-- The speed of a chained pair of rays is the speed of the product's ray. -/
theorem ray_chain_speed (D E : Rat) : speed (pmul 0 1 (clockRay D) (clockRay E)) = speed (clockRay (D * E)) := by
  rw [ray_mul]; exact speed_units 2 (clockRay (D * E)) (by grind) (ray_clock (D * E))

/-- The clock rate 2D/(D² + 1) of the turn by D, squared, is 1 − speed²: `clock_rate` for `turnOf`. -/
theorem rate_sq_ray (D : Rat) (hD : D ≠ 0) :
    rate D * rate D = 1 - speed (clockRay D) * speed (clockRay D) := by
  have hx : (turnOf 1 D).x ≠ 0 := by
    have hp : D * D + 1 ≠ 0 := by have := Moves.Missing.sq_nonneg D; grind
    unfold turnOf; simp only; intro h0
    have : (D * D + 1) / (2 * D) * (2 * D) = D * D + 1 := Rat.div_mul_cancel (by grind)
    rw [h0] at this; grind
  have h := clock_rate 1 (turnOf 1 D) hx (turnOf_size 1 1 D (by grind) hD)
  rw [turnOf_rate 1 D hD] at h
  have hs : speed (clockRay D) = speed (turnOf 1 D) := by
    rw [ray_is_turn D hD]; exact speed_units (2 * D) (turnOf 1 D) (by grind) hx
  rw [hs]; grind

/-- The ruler C114 read in, `LeaningHelix.Wall.speed`, is the derived one: v = c·(s − 1)/(s + 1) at the lift s. -/
theorem speed_is_wall_speed (c : Rat) (hc : c ≠ 0) (z : V) (hz : z.x ≠ 0) (hm : minus c z ≠ 0) :
    speed z = c * LeaningHelix.Wall.speed (lift c z) := by
  unfold LeaningHelix.Wall.speed; exact speed_from_lift c hc z hz hm

/-- The Doppler naming's speed (`LeaningHelix.Doppler.speed`, the size of the wall speed at lift D²) has the
same square as the ray's. -/
theorem ray_speed_sq_doppler (D : Rat) :
    speed (clockRay D) * speed (clockRay D) = LeaningHelix.Doppler.speed D * LeaningHelix.Doppler.speed D := by
  rw [LeaningHelix.Doppler.speed_eq, LeaningHelix.Doppler.mag_sq]; rfl

end SpeedRuler
