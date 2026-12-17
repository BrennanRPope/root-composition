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
-/
import FusedAlgebra.Topics.Lean_4_4_29_32_1_2__NoSharedZero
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
  simp only [tick0]; grind

/-- Both readings of A–B hold for `tick0`: moving the zero moves everything; moving the rest moves the step. -/
theorem tick0_zero (w c now before : Int) : tick0 w (c + now) (c + before) = c + tick0 w now before := by
  simp only [tick0]; grind
theorem tick0_rest (w c s now : Int) :
    tick0 w now (now - (c + s)) - now = c + (tick0 w now (now - s) - now) := by
  simp only [tick0]; grind

/-- Dual values (step, now): (a, b)·(c, d) = (a·c, a·d + b·c), with ε = (0, 1). -/
def dmul (x y : Int × Int) : Int × Int := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- The tick on (step, now) is multiplication by 1 + ε after the step is shifted by the pull w. -/
theorem dual_tick (w s now : Int) :
    (s + w, tick0 w now (now - s)) = dmul (s + w, now) (1, 1) := by
  simp only [tick0, dmul, Prod.mk.injEq]
  constructor <;> grind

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
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- A cubic pull toward one neighbour keeps the own zero too, and isn't linear: own zero doesn't force linearity. -/
def cubic2 (w : Int) (x y : Int × Int) : Int × Int :=
  (2 * x.1 - y.1 + w * (x.2 - x.1) ^ 3, 2 * x.2 - y.2 + w * (x.1 - x.2) ^ 3)
theorem cubic2_zero (w c : Int) (x y : Int × Int) :
    cubic2 w (c + x.1, c + x.2) (c + y.1, c + y.2) = (c + (cubic2 w x y).1, c + (cubic2 w x y).2) := by
  simp only [cubic2, Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;> grind
theorem cubic2_not_linear :
    cubic2 1 (2, 0) (0, 0) ≠ ((cubic2 1 (1, 0) (0, 0)).1 * 2, (cubic2 1 (1, 0) (0, 0)).2 * 2) := by decide

/-! ## E. Round 2: a pull that is a meeting is linear -/
/-- Keeping information doesn't help: a two-entry tick with any pull F is undone by the same tick run backwards. -/
theorem any_pull_undone (F : Int → Int) (now before : Int) :
    2 * now - (2 * now - before + F now) + F now = before := by grind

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
  | meet a b ha hb => simp only [Built.eval, Built.count, ha, hb]; grind
  | undo a ha => simp only [Built.eval, Built.count, ha]; grind

/-- The cubic pull is not built: no meeting of the displacements gives d1³. -/
theorem cubic_not_built : ¬ ∃ t : Built, ∀ d1 d2, t.eval d1 d2 = d1 ^ 3 := by
  intro ⟨t, ht⟩
  have h1 := ht 1 0
  have h2 := ht 2 0
  rw [built_linear] at h1 h2
  simp at h1 h2
  omega

/-- With pull strength 1 (one meeting of the two displacements) a wave moves exactly one cell per tick: any shape
    f moving right plus any shape g moving left solves the tick exactly (the magic step). -/
theorem magic_step (f g : Int → Int) (i t : Int) :
    let x := fun (j s : Int) => f (j - s) + g (j + s)
    2 * x i t - x i (t - 1) + ((x (i + 1) t - x i t) + (x (i - 1) t - x i t)) = x i (t + 1) := by
  simp only
  have a1 : i + 1 - t = i - (t - 1) := by omega
  have a2 : i - 1 + t = i + (t - 1) := by omega
  have a3 : i - 1 - t = i - (t + 1) := by omega
  have a4 : i + 1 + t = i + (t + 1) := by omega
  rw [a1, a2, a3, a4]
  omega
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
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- ... favours neither neighbour (mirror the ring and the tick mirrors) ... -/
def mirror3 (x : Int × Int × Int) : Int × Int × Int := (x.1, x.2.2, x.2.1)
theorem cring3_mirror (x y : Int × Int × Int) : cring3 (mirror3 x) (mirror3 y) = mirror3 (cring3 x y) := by
  simp only [cring3, mirror3, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- ... and is undone by running it backwards (shown for the first cell; the others are the same), yet isn't a meeting
    (`cubic_not_built`). -/
theorem cring3_back (x y : Int × Int × Int) :
    2 * x.1 - (cring3 x y).1 + ((x.2.1 - x.1) ^ 3 + (x.2.2 - x.1) ^ 3) = y.1 := by
  simp only [cring3]; grind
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
    rw [Int.mul_add, Int.mul_comm t.count.1 n]; omega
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
    (l.map (fun d => a + d * b)).sum = l.length * a + l.sum * b := by
  induction l with
  | nil => simp
  | cons x t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; grind

/-- A straight-line pull sends no signal: its total over a collection depends only on the count and the sum. -/
theorem line_noSignal (a b : Int) : NoSignal (fun d => a + d * b) := by
  intro l l' hl hs
  rw [sum_map_line, sum_map_line, hl, hs]

/-- For whole numbers n ≥ 0: n beside n − 1 zeros has the mix of n ones, so F(n) = F(0) + n·(F(1) − F(0)). -/
theorem noSignal_nat (F : Int → Int) (h : NoSignal F) (n : Nat) : F n = F 0 + n * (F 1 - F 0) := by
  cases n with
  | zero => simp
  | succ m =>
    have p := h ((m + 1 : Nat) :: List.replicate m 0) (List.replicate (m + 1) 1) (by simp) (by simp)
    simp [List.map_replicate] at p
    push_cast at p ⊢
    grind

/-- **No signal, exactly when the pull is a straight line.** One comparison covers every n ≥ 0 at once, and its
mirror (−n beside n has the mix of two zeros) covers the rest. -/
theorem noSignal_iff (F : Int → Int) : NoSignal F ↔ ∀ d, F d = F 0 + d * (F 1 - F 0) := by
  constructor
  · intro h d
    rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
    · exact noSignal_nat F h n
    · have p := h [-(n : Int), n] [0, 0] (by simp) (by simp; omega)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at p
      have q := noSignal_nat F h n
      grind
  · intro hF
    have : F = fun d => F 0 + d * (F 1 - F 0) := funext hF
    rw [this]; exact line_noSignal _ _

/-- **With no pull at rest, linear.** A pull that sends no signal and is zero at zero displacement is F(d) = d·F(1). -/
theorem noSignal_linear (F : Int → Int) (h : NoSignal F) (h0 : F 0 = 0) (d : Int) : F d = d * F 1 := by
  rw [(noSignal_iff F).mp h d, h0]; grind

/-- **The cubic pull signals.** The collections {2, 0} and {1, 1} have the same mix, but one tick of w·d³ gives 8w
against 2w: a far reading could choose which, and be seen. -/
theorem cubic_pull_signals (w : Int) (hw : w ≠ 0) : ¬ NoSignal (fun d => w * d ^ 3) := by
  intro h
  have p := h [2, 0] [1, 1] (by simp) (by simp)
  simp at p
  omega

/-- **A pull built by meetings sends no signal**, in each displacement (`built_linear` makes it a straight line). -/
theorem built_noSignal (t : Built) (d2 : Int) : NoSignal (fun d1 => t.eval d1 d2) := by
  have : (fun d1 => t.eval d1 d2) = fun d => t.count.2 * d2 + d * t.count.1 := by
    funext d; rw [built_linear]; grind
  rw [this]; exact line_noSignal _ _
end OwnZeroTick
