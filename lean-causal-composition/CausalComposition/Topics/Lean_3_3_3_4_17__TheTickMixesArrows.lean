/-
  3.3.3.4.17 The tick already mixes arrows
  ========================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_17__the-tick-mixes-arrows/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Two neighbouring cells, here and there, whose values x and y tick by core result 2.11's pull. The strength is a/(a + b): a parts of pull to b parts of rest.

  A. `Ticks`: the tick, multiplied through by a + b. `arrow_turns`, `arrows_square_to_what_is_kept`: one arrow for each cell, from its values now and before.
  B. `floor_leaves_a_true_mix`: axiom 3c's floor, with more than one direction of space.
  C. `mixing`, `mixing_turns`, `ticked`: the same step as a turn of the log's record. `odds_of_crossing`: its odds are the strength.
  D. `every_turn_is_a_tick`: with a quarter turn of one cell's own zero, every whole-number turn of two arrows.

  Known: leapfrog and its stability bound (Courant, Friedrichs and Lewy 1928); quantum walks. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_16__WhyOnlyTheRecord
import CausalComposition.Topics.Lean_4_4_29_32_1_4__OwnZeroTick

namespace TheTickMixesArrows

open AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts WhyOnlyTheRecord

/-! ## A. The tick, and one arrow for each cell -/

section Tick
variable {K : Type} [Lean.Grind.CommRing K]

/-- **One tick of a cell with value x beside a neighbour's value y.** The next value is twice the value now, less the value before, plus the pull: strength a/(a + b) times what the two neighbours are ahead, both of them holding y (the pattern on which axiom 3c's floor was found). Multiplied through by a + b. -/
def Ticks (a b before now other next : K) : Prop := (a + b) * next = (a + b) * (2 * now - before) + a * ((other - now) + (other - now))

/-- The cell's arrow, first part: its value now, less what was there before, mixed b to a with the neighbour's. -/
def ahead (a b before other now : K) : K := (a + b) * now - (b * before + a * other)

/-- The cell's arrow, second part: how far it stood off its neighbour before. Here t is the size between the two weights, t² = a·b. -/
def off (t before other : K) : K := t * (before - other)

/-- **A tick turns the arrows of two neighbours into each other.**
Plain words: what stays is b parts with a turn t, what crosses from the neighbour is a parts with a turn back.
Shape: the arrow of a cell has a part along (its motion) and a part across (its stretch), like a clock hand; the tick turns the pair of hands.
Formal: with i for the quarter turn, (a + b)·ψ'(x) = (b + i·t)·ψ(x) + (a − i·t)·ψ(y), read off part by part, for every a, b, t with t² = a·b in any commutative ring. -/
theorem arrow_turns {a b t x x' x'' y y' : K} (size : t * t = a * b) (tick : Ticks a b x x' y' x'') :
    (a + b) * ahead a b x' y' x'' = (b * ahead a b x y x' - t * off t x y) + (a * ahead a b y x y' + t * off t y x) ∧
    (a + b) * off t x' y' = (b * off t x y + t * ahead a b x y x') + (a * off t y x - t * ahead a b y x y') := by
  constructor
  · unfold ahead off Ticks at *
    rw [show b * ((a + b) * x' - (b * x + a * y)) - t * (t * (x - y)) + (a * ((a + b) * y' - (b * y + a * x)) + t * (t * (y - x)))
      = b * ((a + b) * x' - (b * x + a * y)) + a * ((a + b) * y' - (b * y + a * x)) - (t * t) * (2 * (x - y)) by constructive_ring, size, tick]
    constructive_ring
  · unfold ahead off; constructive_ring

/-- **The squares of the arrows are what the tick keeps.**
Plain words: add up the squares of the two arrows. Out comes the quantity axiom 3c speaks of: motion squared, plus the strength times the stretch between neighbours, now against before.
Formal: Σ|ψ|² = (a + b)·((a + b)·((x' − x)² + (y' − y)²) + 2a·(x' − y')(x − y)). -/
theorem arrows_square_to_what_is_kept {a b t : K} (size : t * t = a * b) (x y x' y' : K) :
    (ahead a b x y x' * ahead a b x y x' + off t x y * off t x y) + (ahead a b y x y' * ahead a b y x y' + off t y x * off t y x) =
      (a + b) * ((a + b) * ((x' - x) * (x' - x) + (y' - y) * (y' - y)) + 2 * a * ((x' - y') * (x - y))) := by
  unfold ahead off
  have gather (p q : K) : (p * p + t * (x - y) * (t * (x - y))) + (q * q + t * (y - x) * (t * (y - x))) = p * p + q * q + (t * t) * (2 * ((x - y) * (x - y))) := by constructive_ring
  rw [gather, size]; constructive_ring

end Tick

/-- **The tick is core result 2.11's.** A pull that keeps its own zero, sends no signal through a pair and favours neither neighbour, counted from its rest, moves a cell by such a tick, with strength n. -/
theorem tick_of_a_pull (P : Int → Int → Int → Int) (zero : OwnZeroTick.KeepsOwnZero P) (quiet : OwnZeroTick.PairNoSignal fun v => P 0 v.1 v.2) (even : ∀ x l r, P x l r = P x r l) (before now other : Int) :
    let n := P 0 1 0 - P 0 0 0
    Ticks n (1 - n) before now other (2 * now - before + (P now other other - P 0 0 0)) := by
  intro n; unfold Ticks
  rw [OwnZeroTick.mirror_equal_strength P zero quiet even now other other]
  show (n + (1 - n)) * (2 * now - before + (P 0 0 0 + n * ((other - now) + (other - now)) - P 0 0 0)) = _
  constructive_ring

/-! ## B. The floor leaves a true mix -/

/-- **With two directions of space or more, a tick is a true mix.**
Plain words: axiom 3b says that neighbours pull. Axiom 3c says that what the tick keeps has a floor, on the pattern where all neighbours differ. In d directions the pulls of all of them share that floor, so along any one direction some of a cell stays and some crosses.
Formal: if d ≥ 2, a ≠ 0 and the kept quantity of the checkerboard gap in d directions is never negative, then 0 < a and 0 < b. -/
theorem floor_leaves_a_true_mix {a b d : Int} (more : 2 ≤ d) (pulls : a ≠ 0) (floor : ∀ u v, 0 ≤ OwnZeroTick.scaledKept (a + b) (2 * (a + b) - 4 * (d * a)) u v) : 0 < a ∧ 0 < b := by
  obtain ⟨lo, hi⟩ := (OwnZeroTick.dims_floor_iff (a + b) d a).1 floor
  have hd : 0 < d := by constructive_linarith
  have ha : 0 < a := by
    rcases Int.lt_or_lt_of_ne pulls with h | h
    · have := Int.mul_neg_of_pos_of_neg hd h; constructive_linarith
    · exact h
  have := Int.mul_le_mul_of_nonneg_right more (Int.le_of_lt ha)
  exact ⟨ha, by constructive_linarith⟩

/-! ## C. The tick as a turn of the record -/

/-- The arrow of a thing that can stand here (false) or there (true) in two parts: along (false) and across (true). -/
abbrev Place : World := ⟨Bool × Bool⟩

/-- Four entries, added up. -/
theorem total_four (f : Bool × Bool → Int) : total f = (f (false, false) + f (false, true)) + (f (true, false) + f (true, true)) := (total_pair f).trans (by
  show (f (false, false) + (f (false, true) + 0)) + ((f (true, false) + (f (true, true) + 0)) + 0) = _; constructive_ring)

/-- Open the named tables at one entry, then compare both sides as polynomials. -/
local macro "entries" "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [$l,*, Prod.mk.injEq, reduceCtorEq, and_true, true_and, and_false, false_and, ite_true, ite_false]; constructive_ring))

/-- What one part of an arrow gives to another when it is multiplied by u + i·v. -/
def byHand (u v : Int) : Bool → Bool → Int
  | false, false => u
  | false, true => -v
  | true, false => v
  | true, true => u

/-- The tick's table for strength m²/(m² + k²): what stays is k² + i·k·m, what crosses is m² − i·k·m. -/
def mixing (k m : Int) : Tab Place.Ways Place.Ways := fun x y => if x.1 = y.1 then byHand (k * k) (k * m) x.2 y.2 else byHand (m * m) (-(k * m)) x.2 y.2

/-- **On the arrows of two cells, the table does what the tick does.** -/
theorem mixing_is_the_tick {k m x x' x'' y y' y'' : Int} (here : Ticks (m * m) (k * k) x x' y' x'') (there : Ticks (m * m) (k * k) y y' x' y'') (p : Place.Ways) :
    let arrows (x y x' y' : Int) (p : Bool × Bool) : Int := match p with
      | (false, false) => ahead (m * m) (k * k) x y x'
      | (false, true) => off (k * m) x y
      | (true, false) => ahead (m * m) (k * k) y x y'
      | (true, true) => off (k * m) y x
    (m * m + k * k) * arrows x' y' x'' y'' p = total fun q => mixing k m p q * arrows x y x' y' q := by
  have size : (k * m) * (k * m) = (m * m) * (k * k) := by constructive_ring
  obtain ⟨h1, h2⟩ := arrow_turns (y := y) size here
  obtain ⟨t1, t2⟩ := arrow_turns (y := x) size there
  intro arrows
  rw [total_four]
  match p with
  | (false, false) => exact h1.trans (by show _ = (k * k * _ + -(k * m) * _) + (m * m * _ + -(-(k * m)) * _); constructive_ring)
  | (false, true) => exact h2.trans (by show _ = (k * m * _ + k * k * _) + (-(k * m) * _ + m * m * _); constructive_ring)
  | (true, false) => exact t1.trans (by show _ = (m * m * _ + -(-(k * m)) * _) + (k * k * _ + -(k * m) * _); constructive_ring)
  | (true, true) => exact t2.trans (by show _ = (-(k * m) * _ + m * m * _) + (k * m * _ + k * k * _); constructive_ring)

/-- The table is a turn: it keeps squares, up to the scale (m² + k²)². Nobody asked for that; it comes with the tick. -/
theorem mixing_turns {k m : Int} (some : 0 < m * m + k * k) : Turn (mixing k m) ((m * m + k * k) * (m * m + k * k)) := by
  refine ⟨Int.mul_pos some some, funext fun x => funext fun z => ?_, funext fun x => funext fun z => ?_⟩ <;>
  · refine (total_four _).trans ?_
    obtain ⟨p, q⟩ := x; obtain ⟨r, s⟩ := z
    cases p <;> cases q <;> cases r <;> cases s <;> entries [transpose, mixing, byHand, scaled, still, unit]

/-- A thing that stood here, after one tick. -/
def ticked (k m : Int) (some : 0 < m * m + k * k) : Log Place := .turn (.rest (false, false)) (mixing k m) _ (mixing_turns some)

/-- **Reading off the odds.** A log whose turns scale by q² and whose squares are q·p has the share p out of q. -/
theorem share_out_of (o : LocalShares Moves.Fraction) {X : World} (l : Log X) {p q : Int} (some : 0 < q) (scale : l.scale = q * q) (squares : l.squares = q * p) : (q : Moves.Fraction) * o.share l = (p : Moves.Fraction) := by
  have reduced : ∀ u : Moves.Fraction, u * u = 0 → u = 0 := fun u h => by
    by_cases z : u = 0
    · exact z
    · exact OrderedFieldFacts.mul_left_cancel_of_ne_zero z (h.trans (Lean.Grind.Semiring.mul_zero u).symm)
  have := odds_from_local_rules o reduced l
  rw [squares, scale, OrderedFieldFacts.intCast_mul, OrderedFieldFacts.intCast_mul, Lean.Grind.Semiring.mul_assoc] at this
  exact OrderedFieldFacts.mul_left_cancel_of_ne_zero (fun z => Int.ne_of_gt some (Moves.Fraction.intCast_inj z)) this

/-- **The odds of crossing are the pull's strength.**
Plain words: the thing that follows a path stood here. One tick later, ask where it is. It is found there in m² out of m² + k² runs, and that is the strength of the pull between the two cells.
Formal: for the local rules of 3.3.3.4.16 with fractions, (m² + k²) · share(found there) = m². -/
theorem odds_of_crossing (o : LocalShares Moves.Fraction) (k m : Int) (some : 0 < m * m + k * k) :
    ((m * m + k * k : Int) : Moves.Fraction) * o.share ((ticked k m some).read ⟨Bool⟩ (fun p => p.1) true) = ((m * m : Int) : Moves.Fraction) :=
  share_out_of o _ some (Int.mul_one _) (by
    refine (total_four _).trans ?_
    entries [Log.record, ticked, total_four, mixing, byHand, unit])

/-! ## D. Every turn of two arrows is a tick -/

/-- A quarter turn of the zero of the cell there. The cell here keeps its own. -/
def ownQuarter : Tab Place.Ways Place.Ways := fun x y => if x.1 = y.1 then (if x.1 then byHand 0 1 x.2 y.2 else byHand 1 0 x.2 y.2) else 0

/-- Both cells turned alike, by k + i·m. -/
def together (k m : Int) : Tab Place.Ways Place.Ways := fun x y => if x.1 = y.1 then byHand k m x.2 y.2 else 0

/-- The plain turn of two places by k to m: the turn that the tie's settings use. -/
def plain (k m : Int) : Tab Place.Ways Place.Ways := fun x y => byHand k m x.1 y.1 * unit y.2 x.2

/-- **Every whole-number turn of two arrows is a tick.**
Plain words: read the cell there from a zero turned by a quarter. Then the tick of strength m²/(m² + k²) is the plain turn by k to m, together with one turn that both cells share.
Formal: Q · mixing · Qᵀ = together · plain. -/
theorem every_turn_is_a_tick (k m : Int) : times ownQuarter (times (mixing k m) (transpose ownQuarter)) = times (together k m) (plain k m) := by
  funext x z
  refine (total_four _).trans (Eq.trans ?_ (total_four _).symm)
  simp only [times, total_four]
  obtain ⟨p, q⟩ := x; obtain ⟨r, s⟩ := z
  cases p <;> cases q <;> cases r <;> cases s <;> entries [transpose, mixing, ownQuarter, together, plain, byHand, unit]

/-- **A turn that both cells share never shows in where the thing is.** It scales the squares at each place alike. -/
theorem shared_turn_never_shows (k m : Int) (v : Place.Ways → Int) (place : Bool) :
    let w := fun x => total fun y => together k m x y * v y
    w (place, false) * w (place, false) + w (place, true) * w (place, true) = (m * m + k * k) * (v (place, false) * v (place, false) + v (place, true) * v (place, true)) := by
  intro w; simp only [w, total_four]
  cases place <;> entries [together, byHand]

end TheTickMixesArrows
