/-
  3.3.3.4.19 Hands on a line of any length
  ========================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_19__hands-on-a-line/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  A row or ring of cells, each with a next one and one before. They tick by core result 2.11's pull with strength a/(a + b) from each neighbour.

  A. `LineTicks`, `line_tick_turns_parts`: the parts `ahead` and `off` of 3.3.3.4.17, taken against one neighbour only, are turned by a tick into a mix with the next cell's.
  B. `turn_step_turn_back`: the tick as two turns with a step between them.
  C. `stepped_turns`, `line_turns`: on a ring of any size it is a turn of the log's record. `odds_of_a_step`: the thing on a path moves on with odds equal to the strength.
  D. `squares_are_energy_and_drift`: what the squares add up to, and the other hand's.

  Known: quantum walks and quantum cellular automata built from two layers. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_18__OneTickForTwo

namespace HandsOnALine

open AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts WhyOnlyTheRecord TheTickMixesArrows OneTickForTwo

/-- Cells in a row or a ring: each has a next one, and one before it. -/
structure Row (C : Type) where
  next : C → C
  back : C → C
  there : ∀ j, back (next j) = j
  home : ∀ j, next (back j) = j

/-! ## A. The tick on a line -/

section Line
variable {K : Type} [Lean.Grind.CommRing K] {C : Type}

/-- **One tick of a line.** The next value is twice the value now, less the value before, plus strength a/(a + b) times what the two neighbours are ahead. Multiplied through by a + b. -/
def LineTicks (o : Row C) (a b : K) (before now next : C → K) : Prop :=
  ∀ j, (a + b) * next j = (a + b) * (2 * now j - before j) + a * ((now (o.back j) - now j) + (now (o.next j) - now j))

/-- **A line's tick turns its parts, and reaches one cell.**
Plain words: compare each cell with the neighbour behind it, and only that one. Its two parts after a tick are made of its own two parts and those of one cell beside it.
Formal: with A = ahead and S = off taken against the cell before, for t² = a·b:
(a + b)·A'(j) = b·A(j) + a·A(j + 1) + t·(S(j + 1) − S(j)) and (a + b)·S'(j) = b·S(j) + a·S(j − 1) + t·(A(j) − A(j − 1)). -/
theorem line_tick_turns_parts (o : Row C) {a b t : K} (size : t * t = a * b) {x y z : C → K} (tick : LineTicks o a b x y z) (j : C) :
    let A := fun (u v : C → K) j => ahead a b (u j) (u (o.back j)) (v j)
    let S := fun (u : C → K) j => off t (u j) (u (o.back j))
    (a + b) * A y z j = b * A x y j + a * A x y (o.next j) + t * (S x (o.next j) - S x j) ∧
    (a + b) * S y j = b * S x j + a * S x (o.back j) + t * (A x y j - A x y (o.back j)) := by
  intro A S
  constructor
  · show (a + b) * ((a + b) * z j - (b * y j + a * y (o.back j))) = b * ((a + b) * y j - (b * x j + a * x (o.back j))) + a * ((a + b) * y (o.next j) - (b * x (o.next j) + a * x (o.back (o.next j)))) + t * (t * (x (o.next j) - x (o.back (o.next j))) - t * (x j - x (o.back j)))
    rw [o.there, tick j, show t * (t * (x (o.next j) - x j) - t * (x j - x (o.back j))) = (t * t) * (x (o.next j) - 2 * x j + x (o.back j)) by constructive_ring, size]
    constructive_ring
  · show (a + b) * (t * (y j - y (o.back j))) = b * (t * (x j - x (o.back j))) + a * (t * (x (o.back j) - x (o.back (o.back j)))) + t * (((a + b) * y j - (b * x j + a * x (o.back j))) - ((a + b) * y (o.back j) - (b * x (o.back j) + a * x (o.back (o.back j)))))
    constructive_ring

/-! ## B. Turn, step, turn back -/

/-- **The tick is a turn, a step and a turn back.**
Plain words: turn the two parts of every cell by the same bit. Move the second part over by one cell. Turn back. If nothing had moved, the two turns would undo each other.
Formal: with P = k·A − m·S and Q = m·A + k·S in each cell, the tick of `line_tick_turns_parts` for a = m², b = k², t = k·m is A'(j) = k·P(j) + m·Q(j + 1), S'(j + 1) = k·Q(j + 1) − m·P(j). -/
theorem turn_step_turn_back (o : Row C) (k m : K) (A S : C → K) (j : C) :
    let P := fun j => k * A j - m * S j
    let Q := fun j => m * A j + k * S j
    (k * k) * A j + (m * m) * A (o.next j) + (k * m) * (S (o.next j) - S j) = k * P j + m * Q (o.next j) ∧
    (k * k) * S (o.next j) + (m * m) * S (o.back (o.next j)) + (k * m) * (A (o.next j) - A (o.back (o.next j))) = k * Q (o.next j) - m * P j := by
  intro P Q; rw [o.there]
  constructor <;> (simp only [P, Q]; constructive_ring)

/-! ## What the squares add up to -/

/-- **Squares, cell by cell.** The two parts' squares are the energy's share, plus a term that says which way the values drift. Taken against the other neighbour, the drift has the other sign; half of both together is what axiom 3c gives a floor.
Formal: with x, y, z a cell's value before, its neighbour's before, and its value now, and t² = a·b: ahead² + off² = (a + b)·((a + b)·z² + b·x² + a·y² − 2z·(b·x + a·y)). -/
theorem squares_are_energy_and_drift {a b t : K} (size : t * t = a * b) (x y z : K) :
    ahead a b x y z * ahead a b x y z + off t x y * off t x y = (a + b) * ((a + b) * (z * z) + b * (x * x) + a * (y * y) - 2 * (z * (b * x + a * y))) := by
  unfold ahead off
  rw [show t * (x - y) * (t * (x - y)) = (t * t) * ((x - y) * (x - y)) by constructive_ring, size]; constructive_ring

/-- **The mirror.** Read the row the other way round and the tick is the same. So everything here holds for the other neighbour too. -/
def Row.mirror (o : Row C) : Row C := ⟨o.back, o.next, o.home, o.there⟩

theorem mirror_ticks {o : Row C} {a b : K} {x y z : C → K} (tick : LineTicks o a b x y z) : LineTicks o.mirror a b x y z := fun j => by
  rw [tick j]; show _ = _ + a * ((y (o.next j) - y j) + (y (o.back j) - y j)); constructive_ring

end Line

/-! ## C. The tick of a ring, as a step of the log -/

section Ring
variable {C : Type} [Entries C] [DecidableEq C]

/-- A path on a ring: a cell, and the arrow's two parts there. -/
abbrev OnRing (C : Type) [Entries C] [DecidableEq C] : World := ⟨C × Bool⟩

/-- Entries carried from place to place: what stands at x afterwards stood at f x. -/
def carried {A : Type} [DecidableEq A] (f : A → A) : Tab A A := fun x y => unit (f x) y

/-- Carrying along a map with an undo is a turn. -/
theorem carried_turns {A : Type} [Entries A] [DecidableEq A] {f g : A → A} (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) : Turn (carried f) 1 := by
  have half : ∀ {f g : A → A}, (∀ x, g (f x) = x) → times (carried f) (transpose (carried f)) = scaled 1 still := fun {f g} gf => funext fun x => funext fun z => by
    refine (total_congr fun y => Int.mul_comm _ _).trans ((total_unit (fun y => unit (f z) y) (f x)).trans ?_)
    show unit (f z) (f x) = 1 * unit z x
    rw [Int.one_mul]; unfold unit; by_cases e : x = z
    · rw [ite_eq_left e, ite_eq_left (congrArg f e)]
    · rw [ite_eq_right e, ite_eq_right fun k => e (by rw [← gf x, k, gf])]
  have flip : transpose (carried f) = carried g := funext fun x => funext fun y => by
    show unit (f y) x = unit (g x) y
    unfold unit; by_cases e : x = f y
    · rw [ite_eq_left e, ite_eq_left (by rw [e, gf])]
    · rw [ite_eq_right e, ite_eq_right fun k => e (by rw [k, fg])]
  refine ⟨by decide, half gf, ?_⟩
  have := half fg; rw [← flip] at this; exact this

/-- One step over for the second part of every cell. -/
def step (o : Row C) : C × Bool → C × Bool
  | (j, false) => (j, false)
  | (j, true) => (o.next j, true)

/-- And back. -/
def unstep (o : Row C) : C × Bool → C × Bool
  | (j, false) => (j, false)
  | (j, true) => (o.back j, true)

omit [Entries C] [DecidableEq C] in
theorem unstep_step (o : Row C) : ∀ x, unstep o (step o x) = x
  | (_, false) => rfl
  | (j, true) => congrArg (·, true) (o.there j)

omit [Entries C] [DecidableEq C] in
theorem step_unstep (o : Row C) : ∀ x, step o (unstep o x) = x
  | (_, false) => rfl
  | (j, true) => congrArg (·, true) (o.home j)

/-- The tick of a ring, with strength m²/(m² + k²): turn, step, turn back, step back. -/
def lineTable (o : Row C) (k m : Int) : Tab (OnRing C).Ways (OnRing C).Ways :=
  times (carried (unstep o)) (times (spun fun _ => (k, -m)) (times (carried (step o)) (spun fun _ => (k, m))))

/-- **On a ring of any size the tick is a turn,** up to the scale (m² + k²)². -/
theorem line_turns (o : Row C) {k m : Int} (some : 0 < m * m + k * k) : Turn (lineTable o k m) ((m * m + k * k) * (m * m + k * k)) := by
  have there : Turn (spun fun _ : C => (k, m)) (m * m + k * k) := spun_turns some fun _ => by show k * k + m * m = _; constructive_ring
  have back : Turn (spun fun _ : C => (k, -m)) (m * m + k * k) := spun_turns some fun _ => by show k * k + -m * -m = _; constructive_ring
  have := (carried_turns (step_unstep o) (unstep_step o)).times (back.times ((carried_turns (unstep_step o) (step_unstep o)).times there))
  rw [show (m * m + k * k) * 1 * (m * m + k * k) * 1 = (m * m + k * k) * (m * m + k * k) by constructive_ring] at this
  exact this

/-- What a table does to arrows. -/
def onArrows {A : Type} [Entries A] (M : Tab A A) (v : A → Int) : A → Int := fun x => total fun y => M x y * v y

theorem onArrows_times {A : Type} [Entries A] (M N : Tab A A) (v : A → Int) : onArrows (times M N) v = onArrows M (onArrows N v) :=
  funext fun x => congrFun (congrFun (times_assoc M N fun y (_ : Unit) => v y) x) ()

theorem onArrows_carried {A : Type} [Entries A] [DecidableEq A] (f : A → A) (v : A → Int) : onArrows (carried f) v = fun x => v (f x) :=
  funext fun x => (total_congr fun _ => Int.mul_comm _ _).trans (total_unit v (f x))

theorem onArrows_spun (k m : Int) (v : C × Bool → Int) (j : C) :
    onArrows (spun fun _ : C => (k, m)) v (j, false) = k * v (j, false) - m * v (j, true) ∧ onArrows (spun fun _ : C => (k, m)) v (j, true) = m * v (j, false) + k * v (j, true) := by
  have at_cell : ∀ c, onArrows (spun fun _ : C => (k, m)) v (j, c) = total fun d : Bool => byHand k m c d * v (j, d) := fun c =>
    (total_pair _).trans ((total_congr fun i => show _ = (total fun d : Bool => byHand k m c d * v (i, d)) * unit j i by
      rw [Int.mul_comm, ← total_times]; exact total_congr fun d => by show unit j i * byHand k m c d * v (i, d) = _; constructive_ring).trans (total_unit _ j))
  rw [at_cell, at_cell]
  constructor
  · show k * v (j, false) + (-m * v (j, true) + 0) = _; constructive_ring
  · show m * v (j, false) + (k * v (j, true) + 0) = _; constructive_ring

/-- **The table is the line's tick:** on any arrows it does what `line_tick_turns_parts` says, and reaches one cell. -/
theorem line_table_is_the_tick (o : Row C) (k m : Int) (v : C × Bool → Int) (j : C) :
    onArrows (lineTable o k m) v (j, false) = (k * k) * v (j, false) + (m * m) * v (o.next j, false) + (k * m) * (v (o.next j, true) - v (j, true)) ∧
    onArrows (lineTable o k m) v (j, true) = (k * k) * v (j, true) + (m * m) * v (o.back j, true) + (k * m) * (v (j, false) - v (o.back j, false)) := by
  unfold lineTable
  rw [onArrows_times, onArrows_times, onArrows_times, onArrows_carried, onArrows_carried]
  constructor
  · show onArrows (spun fun _ => (k, -m)) _ (j, false) = _
    rw [(onArrows_spun k (-m) _ j).1]
    show k * onArrows (spun fun _ => (k, m)) v (j, false) - -m * onArrows (spun fun _ => (k, m)) v (o.next j, true) = _
    rw [(onArrows_spun k m v j).1, (onArrows_spun k m v (o.next j)).2]; constructive_ring
  · show onArrows (spun fun _ => (k, -m)) _ (o.back j, true) = _
    rw [(onArrows_spun k (-m) _ (o.back j)).2]
    show -m * onArrows (spun fun _ => (k, m)) v (o.back j, false) + k * onArrows (spun fun _ => (k, m)) v (o.next (o.back j), true) = _
    rw [(onArrows_spun k m v (o.back j)).1, (onArrows_spun k m v _).2, o.home]; constructive_ring

/-- A thing that stood at j, after one tick of the ring. -/
def stepped (o : Row C) (k m : Int) (some : 0 < m * m + k * k) (j : C) : Log (OnRing C) := .turn (.rest (j, false)) _ _ (line_turns o some)

/-- **What follows a path leaves its cell with odds equal to the strength,** and is never found past the cells on either side.
Formal: on a ring where the next cell is another one, (m² + k²) · share(found where it stood) = k², and every arrow away from j and its two neighbours is 0. -/
theorem odds_of_a_step (s : LocalShares Moves.Fraction) (o : Row C) (k m : Int) (some : 0 < m * m + k * k) (j : C) (apart : o.next j ≠ j) :
    ((m * m + k * k : Int) : Moves.Fraction) * s.share ((stepped o k m some j).read ⟨Bool⟩ (fun p => decide (p.1 = j)) true) = ((k * k : Int) : Moves.Fraction) ∧
    ∀ i c, i ≠ j → i ≠ o.next j → i ≠ o.back j → (stepped o k m some j).record (i, c) = 0 := by
  have left : ∀ x, (stepped o k m some j).record x = onArrows (lineTable o k m) (unit (j, false)) x := fun _ => rfl
  have at_part : ∀ i, unit (j, false) (i, false) = unit j i := fun i => by
    rw [← unit_pair j false (i, false)]; exact Int.mul_one _
  have at_other : ∀ i, unit (j, false) (i, true) = 0 := fun i => by
    rw [← unit_pair j false (i, true)]; exact Int.mul_zero _
  have parts : ∀ i, (stepped o k m some j).record (i, false) = k * k * unit j i + m * m * unit j (o.next i) ∧ (stepped o k m some j).record (i, true) = k * m * (unit j i - unit j (o.back i)) := fun i => by
    rw [left, left, (line_table_is_the_tick o k m _ i).1, (line_table_is_the_tick o k m _ i).2]
    simp only [at_part, at_other]; constructor <;> constructive_ring
  have here : unit j j = 1 := ite_eq_left rfl
  have off_next : unit j (o.next j) = 0 := ite_eq_right apart
  have off_back : unit j (o.back j) = 0 := ite_eq_right fun e => apart ((congrArg o.next e).symm.trans (o.home j))
  refine ⟨share_out_of s _ some (by show (m * m + k * k) * (m * m + k * k) * 1 = _; exact Int.mul_one _) ?_, fun i c a b d => ?_⟩
  · refine (total_pair _).trans ((total_congr fun i => show _ = (total fun c : Bool => (stepped o k m some j).record (i, c) * (stepped o k m some j).record (i, c)) * unit j i from ?_).trans ((total_unit _ j).trans ?_))
    · by_cases e : i = j
      · rw [show unit j i = 1 from ite_eq_left e, Int.mul_one]
        exact total_congr fun c => by
          show (if decide (i = j) = true then _ else 0) * (if decide (i = j) = true then _ else 0) = _
          rw [ite_eq_left (decide_eq_true e)]
      · rw [show unit j i = 0 from ite_eq_right e, Int.mul_zero]
        refine (total_congr fun c => ?_).trans (total_times 0 fun _ : Bool => 0)
        show (if decide (i = j) = true then _ else 0) * (if decide (i = j) = true then _ else 0) = _
        rw [ite_eq_right fun h => e (of_decide_eq_true h)]
    · show (stepped o k m some j).record (j, false) * _ + ((stepped o k m some j).record (j, true) * _ + 0) = _
      rw [(parts j).1, (parts j).2, here, off_next, off_back]; constructive_ring
  · have z1 : unit j i = 0 := ite_eq_right a
    have z2 : unit j (o.next i) = 0 := ite_eq_right fun e => d (by rw [← e, o.there])
    have z3 : unit j (o.back i) = 0 := ite_eq_right fun e => b (by rw [← e, o.home])
    cases c
    · rw [(parts i).1, z1, z2]; constructive_ring
    · rw [(parts i).2, z1, z3]; constructive_ring

end Ring

end HandsOnALine
