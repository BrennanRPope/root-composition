/-
  3.3.3.4.33: a limit on how far a crowd of paths gets from the clocks.

  A path is a path through time: one thing followed from tick to tick, with a hand in each cell it may run through.
  Many paths run through two cells. At each tick every path takes the same exchange at a right angle, and then each two paths in a
  cell add one fixed turn (3.3.3.4.30). A clock beside them ticks by the clock net's rule for one gap. Two lengths are followed at once:
  how far the crowd is from having the clock's hand, and from having its pace. Each can grow only by a share of the other, so weighed and
  added they grow by one share of themselves at each tick, and that is a composition power on the dial of that share. One argument
  covers every number of paths, turn, strength and number of ticks, and any start whose misses are given.

  No square roots: a length is said by a bound on its square. No angles: a turn is a whole number of marks, as fine as you like.
-/
import CausalComposition.Topics.Lean_3_3_3_4_32__EachTimePathAddsItsMotion

namespace TimePathsFollowClocks

open CircleOp WhatSetsAClocksRate
open Lean.Grind (CommSemiring)

/-! ## 1. A record of many paths in two cells -/

attribute [local instance] Lean.Grind.Ring.intCast Lean.Grind.Semiring.natCast

section Pages
variable {R : Type} [Lean.Grind.CommRing R]

/-- A page says for each path which of the two cells it runs through: `false` for the first, `true` for the second. -/
def Page : Nat → Type
  | 0 => Unit
  | paths + 1 => Bool × Page paths

/-- A record: a hand on every page. -/
abbrev Record (R : Type) (paths : Nat) : Type := Page paths → ComplexNumber R

/-- Add up over all pages. -/
def overPages : (paths : Nat) → (Page paths → R) → R
  | 0, amount => amount ()
  | paths + 1, amount => overPages paths (fun rest => amount (false, rest)) + overPages paths fun rest => amount (true, rest)

theorem overPages_congr {paths : Nat} {f g : Page paths → R} (same : ∀ page, f page = g page) : overPages paths f = overPages paths g := congrArg _ (funext same)

theorem overPages_add : (paths : Nat) → (f g : Page paths → R) → overPages paths (fun page => f page + g page) = overPages paths f + overPages paths g
  | 0, _, _ => rfl
  | paths + 1, f, g => by
    show overPages paths (fun rest => f (false, rest) + g (false, rest)) + overPages paths (fun rest => f (true, rest) + g (true, rest)) = (overPages paths _ + overPages paths _) + (overPages paths _ + overPages paths _)
    rw [overPages_add, overPages_add]; constructive_ring

theorem overPages_mul (c : R) : (paths : Nat) → (f : Page paths → R) → overPages paths (fun page => c * f page) = c * overPages paths f
  | 0, _ => rfl
  | paths + 1, f => by
    show overPages paths (fun rest => c * f (false, rest)) + overPages paths (fun rest => c * f (true, rest)) = c * (overPages paths _ + overPages paths _)
    rw [overPages_mul, overPages_mul]; constructive_ring

theorem overPages_sub (paths : Nat) (f g : Page paths → R) : overPages paths f - overPages paths g = overPages paths fun page => f page + -1 * g page := by
  rw [overPages_add, overPages_mul]; constructive_ring

theorem overPages_zero : (paths : Nat) → overPages paths (fun _ => (0 : R)) = 0
  | 0 => rfl
  | paths + 1 => by show overPages paths _ + overPages paths _ = _; rw [overPages_zero]; constructive_ring

/-- The square on a record: the squares of its hands, over all pages. -/
def squareOf {paths : Nat} (record : Record R paths) : R := overPages paths fun page => ComplexNumber.squaredNorm (record page)

/-- How many more paths a page has in the first cell than in the second. -/
def unevenness : {paths : Nat} → Page paths → Int
  | 0, _ => 0
  | _ + 1, (second, rest) => unevenness rest + if second then -1 else 1

/-- The hand between the cells, each way round. On each page, for each path that runs through the cell read, the hand on the page where that path runs through the other one, twice. -/
def handInto (cell : Bool) : {paths : Nat} → Record R paths → Record R paths
  | 0, _ => fun _ => 0
  | _ + 1, record => fun (through, rest) => handInto cell (fun others => record (through, others)) rest + if through = cell then 2 * record (!through, rest) else 0

/-- Every path takes the same exchange between the two cells: `stay` of its own hand, and `go` of the other, turned by a quarter turn. -/
def everyoneExchanges (stay go : R) : {paths : Nat} → Record R paths → Record R paths
  | 0, record => record
  | _ + 1, record => fun (through, rest) => exchange ⟨stay, 0⟩ ⟨0, go⟩ (everyoneExchanges stay go (fun others => record (through, others)) rest) (everyoneExchanges stay go (fun others => record (!through, others)) rest)

/-- How many paths of a page run through a cell. -/
def timePathsThrough (cell : Bool) : {paths : Nat} → Page paths → Nat
  | 0, _ => 0
  | _ + 1, (through, rest) => timePathsThrough cell rest + if through = cell then 1 else 0

/-- Each two paths that run together through a cell add one turn to the page. -/
def pairsTurn (turn : ComplexNumber R) {paths : Nat} (record : Record R paths) : Record R paths := fun page => pairTurn turn (timePathsThrough false page) * pairTurn turn (timePathsThrough true page) * record page

/-- One tick of the crowd: everyone exchanges, and then each two paths in a cell add their turn. -/
def crowdTick (stay go : R) (turn : ComplexNumber R) {paths : Nat} (record : Record R paths) : Record R paths := pairsTurn turn (everyoneExchanges stay go record)

/-! ### Steps that add -/

theorem handInto_add (cell : Bool) (x y : ComplexNumber R) : {paths : Nat} → (f g : Record R paths) → (page : Page paths) →
    handInto cell (fun page => x * f page + y * g page) page = x * handInto cell f page + y * handInto cell g page
  | 0, _, _, _ => by show (0 : ComplexNumber R) = x * 0 + y * 0; constructive_ring
  | _ + 1, f, g, (through, rest) => by
    show handInto cell (fun others => x * f (through, others) + y * g (through, others)) rest + (if through = cell then 2 * (x * f (!through, rest) + y * g (!through, rest)) else 0) =
      x * (handInto cell (fun others => f (through, others)) rest + if through = cell then 2 * f (!through, rest) else 0) + y * (handInto cell (fun others => g (through, others)) rest + if through = cell then 2 * g (!through, rest) else 0)
    rw [handInto_add cell x y]; split <;> constructive_ring

theorem everyoneExchanges_add (stay go : R) (x y : ComplexNumber R) : {paths : Nat} → (f g : Record R paths) → (page : Page paths) →
    everyoneExchanges stay go (fun page => x * f page + y * g page) page = x * everyoneExchanges stay go f page + y * everyoneExchanges stay go g page
  | 0, _, _, _ => rfl
  | _ + 1, f, g, (through, rest) => by
    show ⟨stay, 0⟩ * everyoneExchanges stay go (fun others => x * f (through, others) + y * g (through, others)) rest + ⟨0, go⟩ * everyoneExchanges stay go (fun others => x * f (!through, others) + y * g (!through, others)) rest =
      x * (⟨stay, 0⟩ * _ + ⟨0, go⟩ * _) + y * (⟨stay, 0⟩ * _ + ⟨0, go⟩ * _)
    rw [everyoneExchanges_add stay go x y, everyoneExchanges_add stay go x y]; constructive_ring

/-- The exchange holds the square on the record. -/
theorem squareOf_everyoneExchanges {stay go : R} (whole : stay * stay + go * go = 1) : {paths : Nat} → (record : Record R paths) → squareOf (everyoneExchanges stay go record) = squareOf record
  | 0, _ => rfl
  | paths + 1, record => by
    let near := everyoneExchanges stay go fun others => record (false, others)
    let far := everyoneExchanges stay go fun others => record (true, others)
    show overPages paths (fun rest => ComplexNumber.squaredNorm (⟨stay, 0⟩ * near rest + ⟨0, go⟩ * far rest)) + overPages paths (fun rest => ComplexNumber.squaredNorm (⟨stay, 0⟩ * far rest + ⟨0, go⟩ * near rest)) = squareOf (fun others => record (false, others)) + squareOf fun others => record (true, others)
    rw [← overPages_add, ← squareOf_everyoneExchanges whole fun others => record (false, others), ← squareOf_everyoneExchanges whole fun others => record (true, others)]
    unfold squareOf
    rw [← overPages_add]
    refine overPages_congr fun rest => ?_
    show (stay * (near rest).re - 0 * (near rest).im + (0 * (far rest).re - go * (far rest).im)) * (stay * (near rest).re - 0 * (near rest).im + (0 * (far rest).re - go * (far rest).im)) + (stay * (near rest).im + 0 * (near rest).re + (0 * (far rest).im + go * (far rest).re)) * (stay * (near rest).im + 0 * (near rest).re + (0 * (far rest).im + go * (far rest).re)) +
      ((stay * (far rest).re - 0 * (far rest).im + (0 * (near rest).re - go * (near rest).im)) * (stay * (far rest).re - 0 * (far rest).im + (0 * (near rest).re - go * (near rest).im)) + (stay * (far rest).im + 0 * (far rest).re + (0 * (near rest).im + go * (near rest).re)) * (stay * (far rest).im + 0 * (far rest).re + (0 * (near rest).im + go * (near rest).re))) =
      ((near rest).re * (near rest).re + (near rest).im * (near rest).im) + ((far rest).re * (far rest).re + (far rest).im * (far rest).im)
    have grown : ∀ m : R, m = (stay * stay + go * go) * m := fun m => by rw [whole]; constructive_ring
    rw [grown ((near rest).re * (near rest).re + (near rest).im * (near rest).im), grown ((far rest).re * (far rest).re + (far rest).im * (far rest).im)]; constructive_ring

/-- Four at once. -/
theorem everyoneExchanges_add_add_add (stay go : R) (w x y z : ComplexNumber R) {paths : Nat} (e f g h : Record R paths) (page : Page paths) :
    everyoneExchanges stay go (fun page => w * e page + x * f page + (y * g page + z * h page)) page = w * everyoneExchanges stay go e page + x * everyoneExchanges stay go f page + (y * everyoneExchanges stay go g page + z * everyoneExchanges stay go h page) := by
  rw [show (fun page => w * e page + x * f page + (y * g page + z * h page)) = fun page => 1 * (w * e page + x * f page) + 1 * (y * g page + z * h page) from funext fun page => by constructive_ring,
    everyoneExchanges_add stay go 1 1, everyoneExchanges_add, everyoneExchanges_add]; constructive_ring

/-! ### What an exchange does to the unevenness and to the hands -/

theorem squareOf_mul (c : ComplexNumber R) {paths : Nat} (record : Record R paths) : squareOf (fun page => c * record page) = ComplexNumber.squaredNorm c * squareOf record :=
  (overPages_congr fun page => ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms c (record page)).trans (overPages_mul _ _ _)

/-- What two records do together: the along parts of their hands, over all pages. -/
def alongEachOther {paths : Nat} (f g : Record R paths) : R := overPages paths fun page => (f page).re * (g page).re + (f page).im * (g page).im

theorem squareOf_add {paths : Nat} (x y : R) (f g : Record R paths) : squareOf (fun page => ⟨x, 0⟩ * f page + ⟨y, 0⟩ * g page) = x * x * squareOf f + (2 * (x * y) * alongEachOther f g + y * y * squareOf g) := by
  unfold squareOf alongEachOther
  rw [← overPages_mul, ← overPages_mul, ← overPages_mul, ← overPages_add, ← overPages_add]
  refine overPages_congr fun page => ?_
  show (x * (f page).re - 0 * (f page).im + (y * (g page).re - 0 * (g page).im)) * (x * (f page).re - 0 * (f page).im + (y * (g page).re - 0 * (g page).im)) + (x * (f page).im + 0 * (f page).re + (y * (g page).im + 0 * (g page).re)) * (x * (f page).im + 0 * (f page).re + (y * (g page).im + 0 * (g page).re)) =
    x * x * ((f page).re * (f page).re + (f page).im * (f page).im) + (2 * (x * y) * ((f page).re * (g page).re + (f page).im * (g page).im) + y * y * ((g page).re * (g page).re + (g page).im * (g page).im))
  constructive_ring

/-- How uneven a page is, as a number, times its hand. -/
def weighUnevenness {paths : Nat} (record : Record R paths) : Record R paths := fun page => ⟨((unevenness page : Int) : R), 0⟩ * record page

theorem weighUnevenness_false {paths : Nat} (record : Record R (paths + 1)) (rest : Page paths) : weighUnevenness record (false, rest) = weighUnevenness (fun others => record (false, others)) rest + record (false, rest) := by
  show (⟨((unevenness rest + 1 : Int) : R), 0⟩ : ComplexNumber R) * record (false, rest) = ⟨((unevenness rest : Int) : R), 0⟩ * record (false, rest) + record (false, rest)
  rw [OrderedFieldFacts.intCast_add, Lean.Grind.Ring.intCast_one]
  refine ComplexNumber.ext ?_ ?_
  · show (((unevenness rest : Int) : R) + 1) * (record (false, rest)).re - 0 * (record (false, rest)).im = ((unevenness rest : Int) : R) * (record (false, rest)).re - 0 * (record (false, rest)).im + (record (false, rest)).re; constructive_ring
  · show (((unevenness rest : Int) : R) + 1) * (record (false, rest)).im + 0 * (record (false, rest)).re = ((unevenness rest : Int) : R) * (record (false, rest)).im + 0 * (record (false, rest)).re + (record (false, rest)).im; constructive_ring

theorem weighUnevenness_true {paths : Nat} (record : Record R (paths + 1)) (rest : Page paths) : weighUnevenness record (true, rest) = weighUnevenness (fun others => record (true, others)) rest - record (true, rest) := by
  show (⟨((unevenness rest + -1 : Int) : R), 0⟩ : ComplexNumber R) * record (true, rest) = ⟨((unevenness rest : Int) : R), 0⟩ * record (true, rest) - record (true, rest)
  rw [OrderedFieldFacts.intCast_add, Lean.Grind.Ring.intCast_neg, Lean.Grind.Ring.intCast_one]
  refine ComplexNumber.ext ?_ ?_
  · show (((unevenness rest : Int) : R) + -1) * (record (true, rest)).re - 0 * (record (true, rest)).im = ((unevenness rest : Int) : R) * (record (true, rest)).re - 0 * (record (true, rest)).im - (record (true, rest)).re; constructive_ring
  · show (((unevenness rest : Int) : R) + -1) * (record (true, rest)).im + 0 * (record (true, rest)).re = ((unevenness rest : Int) : R) * (record (true, rest)).im + 0 * (record (true, rest)).re - (record (true, rest)).im; constructive_ring

/-- What the unevenness was before the exchange that made it what it is. A and G are the two weights, G with its quarter turn. -/
def unevennessBefore (A G : ComplexNumber R) {paths : Nat} (record : Record R paths) : Record R paths := fun page =>
  (A * A + G * G) * weighUnevenness record page + A * G * handInto false record page + (-(A * G) * handInto true record page + 0 * record page)

theorem weighUnevenness_everyoneExchanges {stay go : R} (whole : stay * stay + go * go = 1) : {paths : Nat} → (record : Record R paths) → (page : Page paths) →
    weighUnevenness (everyoneExchanges stay go record) page = everyoneExchanges stay go (unevennessBefore ⟨stay, 0⟩ ⟨0, go⟩ record) page
  | 0, record, page => by
    show (⟨((0 : Int) : R), 0⟩ : ComplexNumber R) * record page = (⟨stay, 0⟩ * ⟨stay, 0⟩ + ⟨0, go⟩ * ⟨0, go⟩) * (⟨((0 : Int) : R), 0⟩ * record page) + ⟨stay, 0⟩ * ⟨0, go⟩ * 0 + (-(⟨stay, 0⟩ * ⟨0, go⟩) * 0 + 0 * record page)
    rw [show (⟨((0 : Int) : R), 0⟩ : ComplexNumber R) = 0 by rw [Lean.Grind.Ring.intCast_zero]; rfl]; constructive_ring
  | paths + 1, record, (through, rest) => by
    have one_weight : (⟨stay, 0⟩ : ComplexNumber R) * ⟨stay, 0⟩ - ⟨0, go⟩ * ⟨0, go⟩ = 1 := ComplexNumber.ext (by show stay * stay - 0 * 0 - (0 * 0 - go * go) = 1; rw [← whole]; constructive_ring) (by show stay * 0 + 0 * stay - (0 * go + go * 0) = 0; constructive_ring)
    generalize hA : (⟨stay, 0⟩ : ComplexNumber R) = A at one_weight ⊢
    generalize hG : (⟨0, go⟩ : ComplexNumber R) = G at one_weight ⊢
    let first : Record R paths := fun others => record (false, others)
    let second : Record R paths := fun others => record (true, others)
    have known_first := weighUnevenness_everyoneExchanges whole first rest
    have known_second := weighUnevenness_everyoneExchanges whole second rest
    rw [hA, hG] at known_first known_second
    have at_first : everyoneExchanges stay go (fun others => unevennessBefore A G record (false, others)) rest = weighUnevenness (everyoneExchanges stay go first) rest + (A * A + G * G) * everyoneExchanges stay go first rest + 2 * (A * G) * everyoneExchanges stay go second rest := by
      rw [known_first, show (fun others => unevennessBefore A G record (false, others)) = fun others => 1 * unevennessBefore A G first others + (A * A + G * G) * first others + (2 * (A * G) * second others + 0 * first others) from funext fun others => by
        show (A * A + G * G) * weighUnevenness record (false, others) + A * G * (handInto false first others + 2 * second others) + (-(A * G) * (handInto true first others + 0) + 0 * first others) = 1 * ((A * A + G * G) * weighUnevenness first others + A * G * handInto false first others + (-(A * G) * handInto true first others + 0 * first others)) + (A * A + G * G) * first others + (2 * (A * G) * second others + 0 * first others)
        rw [weighUnevenness_false]; constructive_ring, everyoneExchanges_add_add_add]; constructive_ring
    have at_second : everyoneExchanges stay go (fun others => unevennessBefore A G record (true, others)) rest = weighUnevenness (everyoneExchanges stay go second) rest - (A * A + G * G) * everyoneExchanges stay go second rest - 2 * (A * G) * everyoneExchanges stay go first rest := by
      rw [known_second, show (fun others => unevennessBefore A G record (true, others)) = fun others => 1 * unevennessBefore A G second others + -(A * A + G * G) * second others + (-(2 * (A * G)) * first others + 0 * first others) from funext fun others => by
        show (A * A + G * G) * weighUnevenness record (true, others) + A * G * (handInto false second others + 0) + (-(A * G) * (handInto true second others + 2 * first others) + 0 * second others) = 1 * ((A * A + G * G) * weighUnevenness second others + A * G * handInto false second others + (-(A * G) * handInto true second others + 0 * second others)) + -(A * A + G * G) * second others + (-(2 * (A * G)) * first others + 0 * first others)
        rw [weighUnevenness_true]; constructive_ring, everyoneExchanges_add_add_add]; constructive_ring
    have grown : ∀ m : ComplexNumber R, m = (A * A - G * G) * m := fun m => by rw [one_weight]; constructive_ring
    cases through
    · rw [weighUnevenness_false]
      show ⟨((unevenness rest : Int) : R), 0⟩ * (⟨stay, 0⟩ * everyoneExchanges stay go first rest + ⟨0, go⟩ * everyoneExchanges stay go second rest) + (⟨stay, 0⟩ * everyoneExchanges stay go first rest + ⟨0, go⟩ * everyoneExchanges stay go second rest) =
        ⟨stay, 0⟩ * everyoneExchanges stay go (fun others => unevennessBefore A G record (false, others)) rest + ⟨0, go⟩ * everyoneExchanges stay go (fun others => unevennessBefore A G record (true, others)) rest
      rw [at_first, at_second, hA, hG]
      refine (congrArg (⟨((unevenness rest : Int) : R), 0⟩ * (A * everyoneExchanges stay go first rest + G * everyoneExchanges stay go second rest) + ·) (grown (A * everyoneExchanges stay go first rest + G * everyoneExchanges stay go second rest))).trans ?_
      unfold weighUnevenness; constructive_ring
    · rw [weighUnevenness_true]
      show ⟨((unevenness rest : Int) : R), 0⟩ * (⟨stay, 0⟩ * everyoneExchanges stay go second rest + ⟨0, go⟩ * everyoneExchanges stay go first rest) - (⟨stay, 0⟩ * everyoneExchanges stay go second rest + ⟨0, go⟩ * everyoneExchanges stay go first rest) =
        ⟨stay, 0⟩ * everyoneExchanges stay go (fun others => unevennessBefore A G record (true, others)) rest + ⟨0, go⟩ * everyoneExchanges stay go (fun others => unevennessBefore A G record (false, others)) rest
      rw [at_first, at_second, hA, hG]
      refine (congrArg (⟨((unevenness rest : Int) : R), 0⟩ * (A * everyoneExchanges stay go second rest + G * everyoneExchanges stay go first rest) - ·) (grown (A * everyoneExchanges stay go second rest + G * everyoneExchanges stay go first rest))).trans ?_
      unfold weighUnevenness; constructive_ring

theorem eq_of_add_equal {l r x y : ComplexNumber R} (equal : x = y) (sums : l + x = r + y) : l = r := by
  rw [show l = l + x - x by constructive_ring, sums, ← equal]; constructive_ring

/-- What the hand into a cell was before the exchange. `way` is 1 for the first cell and −1 for the second. -/
def handBefore (cell : Bool) (way A G : ComplexNumber R) {paths : Nat} (record : Record R paths) : Record R paths := fun page =>
  1 * handInto cell record page + way * (G * G) * handInto false record page + (-(way * (G * G)) * handInto true record page + way * (2 * (A * G)) * weighUnevenness record page)

theorem handInto_everyoneExchanges {stay go : R} (whole : stay * stay + go * go = 1) (cell : Bool) : {paths : Nat} → (record : Record R paths) → (page : Page paths) →
    handInto cell (everyoneExchanges stay go record) page = everyoneExchanges stay go (handBefore cell (if cell then -1 else 1) ⟨stay, 0⟩ ⟨0, go⟩ record) page
  | 0, record, page => by
    show (0 : ComplexNumber R) = 1 * 0 + (if cell then -1 else 1) * (⟨0, go⟩ * ⟨0, go⟩) * 0 + (-((if cell then -1 else 1) * (⟨0, go⟩ * ⟨0, go⟩)) * 0 + (if cell then -1 else 1) * (2 * (⟨stay, 0⟩ * ⟨0, go⟩)) * (⟨((0 : Int) : R), 0⟩ * record page))
    rw [show (⟨((0 : Int) : R), 0⟩ : ComplexNumber R) = 0 by rw [Lean.Grind.Ring.intCast_zero]; rfl]; constructive_ring
  | paths + 1, record, (through, rest) => by
    have one_weight : (⟨stay, 0⟩ : ComplexNumber R) * ⟨stay, 0⟩ - ⟨0, go⟩ * ⟨0, go⟩ = 1 := ComplexNumber.ext (by show stay * stay - 0 * 0 - (0 * 0 - go * go) = 1; rw [← whole]; constructive_ring) (by show stay * 0 + 0 * stay - (0 * go + go * 0) = 0; constructive_ring)
    let first : Record R paths := fun others => record (false, others)
    let second : Record R paths := fun others => record (true, others)
    have known_first := handInto_everyoneExchanges whole cell first rest
    have known_second := handInto_everyoneExchanges whole cell second rest
    have together : ∀ f g : Record R paths, handInto cell (fun others => ⟨stay, 0⟩ * f others + ⟨0, go⟩ * g others) rest = ⟨stay, 0⟩ * handInto cell f rest + ⟨0, go⟩ * handInto cell g rest := fun f g => handInto_add cell _ _ f g rest
    generalize hA : (⟨stay, 0⟩ : ComplexNumber R) = A at one_weight known_first known_second together ⊢
    generalize hG : (⟨0, go⟩ : ComplexNumber R) = G at one_weight known_first known_second together ⊢
    generalize hw : (if cell = true then (-1 : ComplexNumber R) else 1) = way at known_first known_second ⊢
    have at_first : everyoneExchanges stay go (fun others => handBefore cell way A G record (false, others)) rest = handInto cell (everyoneExchanges stay go first) rest + (if false = cell then 2 else 0) * everyoneExchanges stay go second rest + way * (2 * (G * G) * everyoneExchanges stay go second rest + 2 * (A * G) * everyoneExchanges stay go first rest) := by
      rw [known_first, show (fun others => handBefore cell way A G record (false, others)) = fun others => 1 * handBefore cell way A G first others + (if false = cell then 2 else 0) * second others + (way * (2 * (G * G)) * second others + way * (2 * (A * G)) * first others) from funext fun others => by
        show 1 * (handInto cell first others + if false = cell then 2 * second others else 0) + way * (G * G) * (handInto false first others + 2 * second others) + (-(way * (G * G)) * (handInto true first others + 0) + way * (2 * (A * G)) * weighUnevenness record (false, others)) =
          1 * (1 * handInto cell first others + way * (G * G) * handInto false first others + (-(way * (G * G)) * handInto true first others + way * (2 * (A * G)) * weighUnevenness first others)) + (if false = cell then 2 else 0) * second others + (way * (2 * (G * G)) * second others + way * (2 * (A * G)) * first others)
        rw [weighUnevenness_false]; split <;> constructive_ring, everyoneExchanges_add_add_add]; constructive_ring
    have at_second : everyoneExchanges stay go (fun others => handBefore cell way A G record (true, others)) rest = handInto cell (everyoneExchanges stay go second) rest + (if true = cell then 2 else 0) * everyoneExchanges stay go first rest - way * (2 * (G * G) * everyoneExchanges stay go first rest + 2 * (A * G) * everyoneExchanges stay go second rest) := by
      rw [known_second, show (fun others => handBefore cell way A G record (true, others)) = fun others => 1 * handBefore cell way A G second others + (if true = cell then 2 else 0) * first others + (-(way * (2 * (G * G))) * first others + -(way * (2 * (A * G))) * second others) from funext fun others => by
        show 1 * (handInto cell second others + if true = cell then 2 * first others else 0) + way * (G * G) * (handInto false second others + 0) + (-(way * (G * G)) * (handInto true second others + 2 * first others) + way * (2 * (A * G)) * weighUnevenness record (true, others)) =
          1 * (1 * handInto cell second others + way * (G * G) * handInto false second others + (-(way * (G * G)) * handInto true second others + way * (2 * (A * G)) * weighUnevenness second others)) + (if true = cell then 2 else 0) * first others + (-(way * (2 * (G * G))) * first others + -(way * (2 * (A * G))) * second others)
        rw [weighUnevenness_true]; split <;> constructive_ring, everyoneExchanges_add_add_add]; constructive_ring
    have weights (m : ComplexNumber R) : (A * A - G * G) * m = m := by rw [one_weight]; constructive_ring
    let near := everyoneExchanges stay go first rest
    let far := everyoneExchanges stay go second rest
    cases through
    · show handInto cell (fun others => ⟨stay, 0⟩ * everyoneExchanges stay go first others + ⟨0, go⟩ * everyoneExchanges stay go second others) rest + (if false = cell then 2 * (⟨stay, 0⟩ * far + ⟨0, go⟩ * near) else 0) =
        ⟨stay, 0⟩ * everyoneExchanges stay go (fun others => handBefore cell way A G record (false, others)) rest + ⟨0, go⟩ * everyoneExchanges stay go (fun others => handBefore cell way A G record (true, others)) rest
      rw [at_first, at_second, hA, hG, together]
      cases cell
      · subst hw
        refine eq_of_add_equal (weights (2 * G * near)) ?_
        show _ + 2 * (A * far + G * near) + _ = A * (_ + 2 * far + 1 * (2 * (G * G) * far + 2 * (A * G) * near)) + G * (_ + 0 * near - 1 * (2 * (G * G) * near + 2 * (A * G) * far)) + _; constructive_ring
      · subst hw
        refine eq_of_add_equal (weights (-(2 * G * near))) ?_
        show _ + (0 : ComplexNumber R) + _ = A * (_ + 0 * far + -1 * (2 * (G * G) * far + 2 * (A * G) * near)) + G * (_ + 2 * near - -1 * (2 * (G * G) * near + 2 * (A * G) * far)) + _; constructive_ring
    · show handInto cell (fun others => ⟨stay, 0⟩ * everyoneExchanges stay go second others + ⟨0, go⟩ * everyoneExchanges stay go first others) rest + (if true = cell then 2 * (⟨stay, 0⟩ * near + ⟨0, go⟩ * far) else 0) =
        ⟨stay, 0⟩ * everyoneExchanges stay go (fun others => handBefore cell way A G record (true, others)) rest + ⟨0, go⟩ * everyoneExchanges stay go (fun others => handBefore cell way A G record (false, others)) rest
      rw [at_first, at_second, hA, hG, together]
      cases cell
      · subst hw
        refine eq_of_add_equal (weights (-(2 * G * far))) ?_
        show _ + (0 : ComplexNumber R) + _ = A * (_ + 0 * near - 1 * (2 * (G * G) * near + 2 * (A * G) * far)) + G * (_ + 2 * far + 1 * (2 * (G * G) * far + 2 * (A * G) * near)) + _; constructive_ring
      · subst hw
        refine eq_of_add_equal (weights (2 * G * far)) ?_
        show _ + 2 * (A * near + G * far) + _ = A * (_ + 2 * near - -1 * (2 * (G * G) * near + 2 * (A * G) * far)) + G * (_ + 0 * far + -1 * (2 * (G * G) * far + 2 * (A * G) * near)) + _; constructive_ring

theorem conjugate_mul_self_of_one {z : ComplexNumber R} (whole : ComplexNumber.squaredNorm z = 1) : ComplexNumber.conjugate z * z = 1 := by
  refine ComplexNumber.ext ?_ ?_
  · show z.re * z.re - -z.im * z.im = 1
    rw [← whole]; show _ = z.re * z.re + z.im * z.im; constructive_ring
  · show z.re * z.im + -z.im * z.re = 0; constructive_ring

/-! ### What the turn for each two does to the hands -/

/-- Weigh the pages by a number that goes by how many run through either cell. If moving one path across changes the number from g to g', the hand comes out weighed by g'. -/
theorem handInto_false_mul : {paths : Nat} → {g g' : Nat → Nat → ComplexNumber R} → (∀ a b, g a (b + 1) = g' (a + 1) b) → (record : Record R paths) → (page : Page paths) →
    handInto false (fun page => g (timePathsThrough false page) (timePathsThrough true page) * record page) page = g' (timePathsThrough false page) (timePathsThrough true page) * handInto false record page
  | 0, _, g', _, _, page => by show (0 : ComplexNumber R) = g' 0 0 * 0; constructive_ring
  | _ + 1, g, g', across, record, (false, rest) => by
    show handInto false (fun others => g (timePathsThrough false others + 1) (timePathsThrough true others) * record (false, others)) rest + 2 * (g (timePathsThrough false rest) (timePathsThrough true rest + 1) * record (true, rest)) =
      g' (timePathsThrough false rest + 1) (timePathsThrough true rest) * (handInto false (fun others => record (false, others)) rest + 2 * record (true, rest))
    rw [handInto_false_mul (g := fun a b => g (a + 1) b) (g' := fun a b => g' (a + 1) b) (fun a b => across (a + 1) b), across]; constructive_ring
  | _ + 1, g, g', across, record, (true, rest) => by
    show handInto false (fun others => g (timePathsThrough false others) (timePathsThrough true others + 1) * record (true, others)) rest + 0 = g' (timePathsThrough false rest) (timePathsThrough true rest + 1) * (handInto false (fun others => record (true, others)) rest + 0)
    rw [handInto_false_mul (g := fun a b => g a (b + 1)) (g' := fun a b => g' a (b + 1)) (fun a b => across a (b + 1))]; constructive_ring

theorem handInto_true_mul : {paths : Nat} → {g g' : Nat → Nat → ComplexNumber R} → (∀ a b, g (a + 1) b = g' a (b + 1)) → (record : Record R paths) → (page : Page paths) →
    handInto true (fun page => g (timePathsThrough false page) (timePathsThrough true page) * record page) page = g' (timePathsThrough false page) (timePathsThrough true page) * handInto true record page
  | 0, _, g', _, _, page => by show (0 : ComplexNumber R) = g' 0 0 * 0; constructive_ring
  | _ + 1, g, g', across, record, (true, rest) => by
    show handInto true (fun others => g (timePathsThrough false others) (timePathsThrough true others + 1) * record (true, others)) rest + 2 * (g (timePathsThrough false rest + 1) (timePathsThrough true rest) * record (false, rest)) =
      g' (timePathsThrough false rest) (timePathsThrough true rest + 1) * (handInto true (fun others => record (true, others)) rest + 2 * record (false, rest))
    rw [handInto_true_mul (g := fun a b => g a (b + 1)) (g' := fun a b => g' a (b + 1)) (fun a b => across a (b + 1)), across]; constructive_ring
  | _ + 1, g, g', across, record, (false, rest) => by
    show handInto true (fun others => g (timePathsThrough false others + 1) (timePathsThrough true others) * record (false, others)) rest + 0 = g' (timePathsThrough false rest + 1) (timePathsThrough true rest) * (handInto true (fun others => record (false, others)) rest + 0)
    rw [handInto_true_mul (g := fun a b => g (a + 1) b) (g' := fun a b => g' (a + 1) b) (fun a b => across (a + 1) b)]; constructive_ring

theorem unevenness_eq_timePathsThrough_sub_timePathsThrough : {paths : Nat} → (page : Page paths) → unevenness page = (timePathsThrough false page : Int) - timePathsThrough true page
  | 0, _ => rfl
  | _ + 1, (false, rest) => by show unevenness rest + 1 = ((timePathsThrough false rest + 1 : Nat) : Int) - (timePathsThrough true rest : Nat); rw [unevenness_eq_timePathsThrough_sub_timePathsThrough, Int.natCast_succ]; constructive_ring
  | _ + 1, (true, rest) => by show unevenness rest + -1 = ((timePathsThrough false rest : Nat) : Int) - (timePathsThrough true rest + 1 : Nat); rw [unevenness_eq_timePathsThrough_sub_timePathsThrough, Int.natCast_succ]; constructive_ring

/-! ### A crowd that starts even, with one hand -/

/-- Every path runs through both cells alike, with the same hand from the first to the second. -/
def evenRecord (hand : ComplexNumber R) : {paths : Nat} → Record R paths
  | 0, _ => 1
  | _ + 1, (second, rest) => (if second then hand else 1) * evenRecord hand rest

theorem handInto_mul (cell : Bool) (c : ComplexNumber R) {paths : Nat} (record : Record R paths) (page : Page paths) : handInto cell (fun page => c * record page) page = c * handInto cell record page := by
  rw [show (fun page => c * record page) = fun page => c * record page + 0 * record page from funext fun page => by constructive_ring, handInto_add]; constructive_ring

/-- The two diagonals of a parallelogram: their squares are the squares of its four sides. -/
theorem squareOf_add_and_sub {paths : Nat} (f g : Record R paths) {c : ComplexNumber R} (whole : ComplexNumber.squaredNorm c = 1) :
    squareOf (fun page => f page + c * g page) + squareOf (fun page => f page - c * g page) = 2 * squareOf f + 2 * squareOf g := by
  rw [show squareOf g = squareOf fun page => c * g page by rw [squareOf_mul, whole]; constructive_ring]
  unfold squareOf
  rw [← overPages_add, ← overPages_mul, ← overPages_mul, ← overPages_add]
  refine overPages_congr fun page => ?_
  show ComplexNumber.squaredNorm (f page + c * g page) + ComplexNumber.squaredNorm (f page - c * g page) = 2 * ComplexNumber.squaredNorm (f page) + 2 * ComplexNumber.squaredNorm (c * g page)
  generalize c * g page = z
  show ((f page).re + z.re) * ((f page).re + z.re) + ((f page).im + z.im) * ((f page).im + z.im) + (((f page).re - z.re) * ((f page).re - z.re) + ((f page).im - z.im) * ((f page).im - z.im)) = 2 * ((f page).re * (f page).re + (f page).im * (f page).im) + 2 * (z.re * z.re + z.im * z.im)
  constructive_ring

/-- A record whose two halves are such diagonals grows by one square of the even record for each path. -/
theorem squareOf_succ_eq_mul_squareOf_evenRecord {hand : ComplexNumber R} (whole : ComplexNumber.squaredNorm hand = 1) {paths : Nat} {f : Record R paths} {g : Record R (paths + 1)} {c : ComplexNumber R} (unit : ComplexNumber.squaredNorm c = 1) (squares_equal : squareOf f = paths * squareOf (evenRecord hand : Record R paths))
    (first : ∀ rest, g (false, rest) = f rest + c * evenRecord hand rest) (second : ∀ rest, g (true, rest) = hand * (f rest - c * evenRecord hand rest)) : squareOf g = ((paths + 1 : Nat) : R) * squareOf (evenRecord hand : Record R (paths + 1)) := by
  show squareOf (fun rest => g (false, rest)) + squareOf (fun rest => g (true, rest)) = _ * (squareOf (fun rest => 1 * evenRecord hand rest) + squareOf fun rest => hand * evenRecord hand rest)
  rw [show (fun rest => g (false, rest)) = _ from funext first, show (fun rest => g (true, rest)) = _ from funext second, squareOf_mul, squareOf_mul, squareOf_mul, whole, show ComplexNumber.squaredNorm (1 : ComplexNumber R) = 1 by show (1 : R) * 1 + 0 * 0 = 1; constructive_ring]
  have both := squareOf_add_and_sub f (evenRecord hand) unit
  rw [squares_equal] at both
  rw [Lean.Grind.Semiring.natCast_succ, show squareOf (fun page => f page + c * evenRecord hand page) + 1 * squareOf (fun page => f page - c * evenRecord hand page) = _ from (by constructive_ring : _ = squareOf (fun page => f page + c * evenRecord hand page) + squareOf (fun page => f page - c * evenRecord hand page)).trans both]
  constructive_ring

theorem squareOf_weighUnevenness_evenRecord {hand : ComplexNumber R} (whole : ComplexNumber.squaredNorm hand = 1) : (paths : Nat) → squareOf (weighUnevenness (evenRecord hand : Record R paths)) = paths * squareOf (evenRecord hand : Record R paths)
  | 0 => by
    show (((0 : Int) : R) * 1 - 0 * 0) * (((0 : Int) : R) * 1 - 0 * 0) + (((0 : Int) : R) * 0 + 0 * 1) * (((0 : Int) : R) * 0 + 0 * 1) = ((0 : Nat) : R) * _
    rw [Lean.Grind.Ring.intCast_zero, Lean.Grind.Semiring.natCast_zero]; constructive_ring
  | paths + 1 => by
    refine squareOf_succ_eq_mul_squareOf_evenRecord whole (c := 1) (by show (1 : R) * 1 + 0 * 0 = 1; constructive_ring) (squareOf_weighUnevenness_evenRecord whole paths) (fun rest => ?_) fun rest => ?_
    · rw [weighUnevenness_false]; show ⟨((unevenness rest : Int) : R), 0⟩ * (1 * evenRecord hand rest) + 1 * evenRecord hand rest = ⟨((unevenness rest : Int) : R), 0⟩ * evenRecord hand rest + 1 * evenRecord hand rest; constructive_ring
    · rw [weighUnevenness_true]; show ⟨((unevenness rest : Int) : R), 0⟩ * (hand * evenRecord hand rest) - hand * evenRecord hand rest = hand * (⟨((unevenness rest : Int) : R), 0⟩ * evenRecord hand rest - 1 * evenRecord hand rest); constructive_ring

theorem mk_natCast_succ (n : Nat) : ComplexNumber.mk ((n + 1 : Nat) : R) 0 = ComplexNumber.mk (n : R) 0 + 1 := by
  rw [Lean.Grind.Semiring.natCast_succ]; exact ComplexNumber.ext rfl (by show (0 : R) = 0 + 0; constructive_ring)

theorem squareOf_handInto_false_sub_evenRecord {hand : ComplexNumber R} (whole : ComplexNumber.squaredNorm hand = 1) : (paths : Nat) →
    squareOf (fun page => handInto false (evenRecord hand : Record R paths) page - ⟨(paths : R), 0⟩ * hand * evenRecord hand page) = paths * squareOf (evenRecord hand : Record R paths)
  | 0 => by
    rw [show (fun page => handInto false (evenRecord hand : Record R 0) page - ⟨((0 : Nat) : R), 0⟩ * hand * evenRecord hand page) = fun page => (0 : ComplexNumber R) * evenRecord hand page from funext fun page => by
      rw [Lean.Grind.Semiring.natCast_zero]; show (0 : ComplexNumber R) - 0 * hand * _ = _; constructive_ring, squareOf_mul, Lean.Grind.Semiring.natCast_zero]
    show ((0 : R) * 0 + 0 * 0) * _ = _; constructive_ring
  | paths + 1 => by
    refine squareOf_succ_eq_mul_squareOf_evenRecord whole whole (squareOf_handInto_false_sub_evenRecord whole paths) (fun rest => ?_) fun rest => ?_
    · show handInto false (fun others => 1 * evenRecord hand others) rest + 2 * (hand * evenRecord hand rest) - _ * hand * (1 * evenRecord hand rest) = _
      rw [handInto_mul, mk_natCast_succ]; constructive_ring
    · show handInto false (fun others => hand * evenRecord hand others) rest + 0 - _ * hand * (hand * evenRecord hand rest) = _
      rw [handInto_mul, mk_natCast_succ]; constructive_ring

theorem squareOf_handInto_true_sub_evenRecord {hand : ComplexNumber R} (whole : ComplexNumber.squaredNorm hand = 1) : (paths : Nat) →
    squareOf (fun page => handInto true (evenRecord hand : Record R paths) page - ⟨(paths : R), 0⟩ * ComplexNumber.conjugate hand * evenRecord hand page) = paths * squareOf (evenRecord hand : Record R paths)
  | 0 => by
    rw [show (fun page => handInto true (evenRecord hand : Record R 0) page - ⟨((0 : Nat) : R), 0⟩ * ComplexNumber.conjugate hand * evenRecord hand page) = fun page => (0 : ComplexNumber R) * evenRecord hand page from funext fun page => by
      rw [Lean.Grind.Semiring.natCast_zero]; show (0 : ComplexNumber R) - 0 * ComplexNumber.conjugate hand * _ = _; constructive_ring, squareOf_mul, Lean.Grind.Semiring.natCast_zero]
    show ((0 : R) * 0 + 0 * 0) * _ = _; constructive_ring
  | paths + 1 => by
    have undone := conjugate_mul_self_of_one whole
    refine squareOf_succ_eq_mul_squareOf_evenRecord whole (c := -ComplexNumber.conjugate hand) (by
      rw [← whole]; show -hand.re * -hand.re + - -hand.im * - -hand.im = hand.re * hand.re + hand.im * hand.im; constructive_ring) (squareOf_handInto_true_sub_evenRecord whole paths) (fun rest => ?_) fun rest => ?_
    · show handInto true (fun others => 1 * evenRecord hand others) rest + 0 - _ * ComplexNumber.conjugate hand * (1 * evenRecord hand rest) = _
      rw [handInto_mul, mk_natCast_succ]; constructive_ring
    · show handInto true (fun others => hand * evenRecord hand others) rest + 2 * (1 * evenRecord hand rest) - _ * ComplexNumber.conjugate hand * (hand * evenRecord hand rest) = _
      rw [handInto_mul, mk_natCast_succ]
      refine eq_of_add_equal (congrArg (2 * · * evenRecord hand rest) undone) ?_
      constructive_ring

end Pages

/-! ## 2. Lengths of records, without square roots -/

section Lengths
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

theorem overPages_le : {paths : Nat} → {f g : Page paths → R} → (∀ page, f page ≤ g page) → overPages paths f ≤ overPages paths g
  | 0, _, _, each => each ()
  | paths + 1, f, g, each => by
    have first := overPages_le fun rest : Page paths => each (false, rest)
    have second := overPages_le fun rest : Page paths => each (true, rest)
    show overPages paths (fun rest => f (false, rest)) + overPages paths (fun rest => f (true, rest)) ≤ overPages paths (fun rest => g (false, rest)) + overPages paths fun rest => g (true, rest)
    constructive_linarith

theorem squaredNorm_nonneg (z : ComplexNumber R) : 0 ≤ ComplexNumber.squaredNorm z := by
  have h := OrderedFieldFacts.mul_self_nonneg z.re
  have h' := OrderedFieldFacts.mul_self_nonneg z.im
  show 0 ≤ z.re * z.re + z.im * z.im; constructive_linarith

theorem squareOf_nonneg {paths : Nat} (record : Record R paths) : 0 ≤ squareOf record := by
  have h := overPages_le (f := fun _ : Page paths => (0 : R)) fun page => squaredNorm_nonneg (record page)
  rwa [overPages_zero] at h

/-- **At most so many times as long.** The record is at most `times` as long as one whose square is `whole`. Said with squares, so no square root is needed. -/
def LengthAtMost (whole : R) {paths : Nat} (record : Record R paths) (times : R) : Prop := 0 ≤ times ∧ squareOf record ≤ times * times * whole

theorem LengthAtMost.mono {whole : R} (nonneg : 0 ≤ whole) {paths : Nat} {record : Record R paths} {times more : R} (short : LengthAtMost whole record times) (le : times ≤ more) : LengthAtMost whole record more :=
  ⟨OrderedFieldFacts.le_trans short.1 le, OrderedFieldFacts.le_trans short.2 (OrderedFieldFacts.mul_le_mul_of_nonneg_right (Moves.Shortcuts.mul_le_mul' short.1 short.1 le le) nonneg)⟩

/-- Page by page no longer, so no longer. -/
theorem LengthAtMost.of_squaredNorm_le {whole : R} {paths : Nat} {record other : Record R paths} {times : R} (short : LengthAtMost whole other times) (each : ∀ page, ComplexNumber.squaredNorm (record page) ≤ ComplexNumber.squaredNorm (other page)) : LengthAtMost whole record times :=
  ⟨short.1, OrderedFieldFacts.le_trans (overPages_le each) short.2⟩

omit [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem LengthAtMost.of_eq {whole : R} {paths : Nat} {record other : Record R paths} {times : R} (short : LengthAtMost whole other times) (each : ∀ page, record page = other page) : LengthAtMost whole record times := by
  rwa [show record = other from funext each]

/-- Times a number of length at most `size`. -/
theorem LengthAtMost.mul {whole : R} {paths : Nat} {record : Record R paths} {times : R} (short : LengthAtMost whole record times) {size : R} (size_nonneg : 0 ≤ size) {c : ComplexNumber R} (factor_short : ComplexNumber.squaredNorm c ≤ size * size) :
    LengthAtMost whole (fun page => c * record page) (size * times) := by
  refine ⟨OrderedFieldFacts.mul_nonneg size_nonneg short.1, ?_⟩
  rw [squareOf_mul, show size * times * (size * times) * whole = size * size * (times * times * whole) by constructive_ring]
  exact Moves.Shortcuts.mul_le_mul' (squaredNorm_nonneg c) (squareOf_nonneg _) factor_short short.2

theorem eq_zero_of_squareOf_le_zero : {paths : Nat} → {record : Record R paths} → squareOf record ≤ 0 → ∀ page, record page = 0
  | 0, record, short, () => by
    letI : DecidableEq R := fun a b => decidable_of_iff (a ≤ b ∧ b ≤ a) ⟨fun h => Std.IsPartialOrder.le_antisymm _ _ h.1 h.2, fun h => h ▸ ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl⟩⟩
    change (record ()).re * (record ()).re + (record ()).im * (record ()).im ≤ 0 at short
    have h := OrderedFieldFacts.mul_self_nonneg (record ()).re
    have h' := OrderedFieldFacts.mul_self_nonneg (record ()).im
    exact ComplexNumber.ext ((fun h => (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h).elim id id) (Std.IsPartialOrder.le_antisymm _ _ (by constructive_linarith) h)) ((fun h => (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h).elim id id) (Std.IsPartialOrder.le_antisymm _ _ (by constructive_linarith) h'))
  | paths + 1, record, short, (through, rest) => by
    change squareOf (fun others => record (false, others)) + squareOf (fun others => record (true, others)) ≤ 0 at short
    have h := squareOf_nonneg fun others => record (false, others)
    have h' := squareOf_nonneg fun others => record (true, others)
    cases through
    · exact eq_zero_of_squareOf_le_zero (record := fun others => record (false, others)) (by constructive_linarith) rest
    · exact eq_zero_of_squareOf_le_zero (record := fun others => record (true, others)) (by constructive_linarith) rest

/-- **What two lengths leave for the product between them.** Plain words: let every mix of two things have a square that isn't below nought. If the first is at most `a` long and the second at most `b`, they point along each other by no more than `a` times `b`. *Standard terms:* the Cauchy–Schwarz inequality, from a quadratic form that is nowhere negative. Here the lengths are said by their squares; `dot_within` in the mathematics library is the same for lists of directions. -/
theorem le_mul_mul_of_square_nonneg {first second along a b whole : R} (first_nonneg : 0 ≤ a) (second_nonneg : 0 ≤ b) (first_short : first ≤ a * a * whole) (second_short : second ≤ b * b * whole) (square : ∀ p q : R, 0 ≤ p * p * first + 2 * (p * q) * along + q * q * second) : along ≤ a * b * whole := by
  letI : DecidableEq R := fun a b => decidable_of_iff (a ≤ b ∧ b ≤ a) ⟨fun h => Std.IsPartialOrder.le_antisymm _ _ h.1 h.2, fun h => h ▸ ⟨OrderedFieldFacts.le_refl, OrderedFieldFacts.le_refl⟩⟩
  have nought : ∀ {first second : R}, first ≤ 0 → (∀ p q : R, 0 ≤ p * p * first + 2 * (p * q) * along + q * q * second) → along = 0 := fun {first second} small square => by
    have second_square_nonneg : 0 ≤ second := by have := square 0 1; constructive_linarith
    have mixed := square (second + 1) (-along)
    have shrunk := OrderedFieldFacts.mul_le_mul_of_nonneg_left small (OrderedFieldFacts.mul_self_nonneg (second + 1))
    have more := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_self_nonneg along) second_square_nonneg
    have none : along * along = 0 := Std.IsPartialOrder.le_antisymm _ _ (by constructive_linarith) (OrderedFieldFacts.mul_self_nonneg along)
    exact (OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero none).elim id id
  if a_small : a ≤ 0 then
    have a_zero := Std.IsPartialOrder.le_antisymm _ _ a_small first_nonneg
    rw [a_zero] at first_short ⊢
    rw [nought (by constructive_linarith) square]; constructive_linarith
  else if b_small : b ≤ 0 then
    have b_zero := Std.IsPartialOrder.le_antisymm _ _ b_small second_nonneg
    rw [b_zero] at second_short ⊢
    rw [nought (first := second) (second := first) (by constructive_linarith) fun p q => by have := square q p; constructive_linarith]; constructive_linarith
  else
    have positive := OrderedFieldFacts.mul_pos (OrderedFieldFacts.lt_of_not_le a_small) (OrderedFieldFacts.lt_of_not_le b_small)
    have mixed := square b (-a)
    have left := OrderedFieldFacts.mul_le_mul_of_nonneg_left first_short (OrderedFieldFacts.mul_self_nonneg b)
    have right := OrderedFieldFacts.mul_le_mul_of_nonneg_left second_short (OrderedFieldFacts.mul_self_nonneg a)
    exact OrderedFieldFacts.le_of_mul_le_mul_right (by constructive_linarith) positive

/-- Two records point along each other by no more than their lengths allow. Standard terms: the Cauchy–Schwarz inequality. -/
theorem alongEachOther_le {whole : R} {paths : Nat} {f g : Record R paths} {a b : R} (first_short : LengthAtMost whole f a) (second_short : LengthAtMost whole g b) : alongEachOther f g ≤ a * b * whole :=
  le_mul_mul_of_square_nonneg first_short.1 second_short.1 first_short.2 second_short.2 fun p q => by
    have h := squareOf_nonneg fun page => ⟨p, 0⟩ * f page + ⟨q, 0⟩ * g page
    rwa [squareOf_add, ← Lean.Grind.Semiring.add_assoc] at h

/-- **Lengths add.** A sum of two records is at most as long as both together. Standard terms: the triangle inequality. -/
theorem LengthAtMost.add {whole : R} {paths : Nat} {f g : Record R paths} {a b : R} (first_short : LengthAtMost whole f a) (second_short : LengthAtMost whole g b) : LengthAtMost whole (fun page => f page + g page) (a + b) := by
  have cross := alongEachOther_le first_short second_short
  have h := first_short.1; have h' := second_short.1; have s := first_short.2; have s' := second_short.2
  refine ⟨by constructive_linarith, ?_⟩
  have expand := squareOf_add 1 1 f g
  rw [show (fun page => (⟨1, 0⟩ : ComplexNumber R) * f page + ⟨1, 0⟩ * g page) = fun page => f page + g page from funext fun page => by show (1 : ComplexNumber R) * f page + 1 * g page = _; constructive_ring] at expand
  rw [expand]; constructive_linarith

omit [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
/-- The exchange keeps lengths. -/
theorem LengthAtMost.everyoneExchanges {whole : R} {stay go : R} (weights : stay * stay + go * go = 1) {paths : Nat} {record : Record R paths} {times : R} (short : LengthAtMost whole record times) : LengthAtMost whole (everyoneExchanges stay go record) times :=
  ⟨short.1, by rw [squareOf_everyoneExchanges weights]; exact short.2⟩

/-- Both hands together are at most twice as long as there are paths. -/
theorem lengthAtMost_handInto_sub_handInto : {paths : Nat} → (record : Record R paths) → LengthAtMost (squareOf record) (fun page => handInto false record page - handInto true record page) (2 * (paths : R))
  | 0, record => by
    refine ⟨by rw [Lean.Grind.Semiring.natCast_zero]; constructive_linarith, ?_⟩
    rw [Lean.Grind.Semiring.natCast_zero]
    show ((0 : R) - 0) * (0 - 0) + (0 - 0) * (0 - 0) ≤ 2 * 0 * (2 * 0) * _
    constructive_linarith
  | paths + 1, record => by
    let first : Record R paths := fun others => record (false, others)
    let second : Record R paths := fun others => record (true, others)
    have one := lengthAtMost_handInto_sub_handInto first
    have two := lengthAtMost_handInto_sub_handInto second
    have others_too : LengthAtMost (squareOf record) (fun page : Page (paths + 1) => handInto false (fun others => record (page.1, others)) page.2 - handInto true (fun others => record (page.1, others)) page.2) (2 * (paths : R)) := by
      refine ⟨one.1, ?_⟩
      show squareOf (fun rest => handInto false first rest - handInto true first rest) + squareOf (fun rest => handInto false second rest - handInto true second rest) ≤ 2 * (paths : R) * (2 * (paths : R)) * (squareOf first + squareOf second)
      have h := one.2; have h' := two.2
      constructive_linarith
    have flipped : LengthAtMost (squareOf record) (fun page : Page (paths + 1) => (if page.1 then -2 else 2) * record (!page.1, page.2)) 2 := by
      refine ⟨by constructive_linarith, OrderedFieldFacts.le_of_eq ?_⟩
      show squareOf (fun rest => 2 * second rest) + squareOf (fun rest => -2 * first rest) = 2 * 2 * (squareOf first + squareOf second)
      rw [squareOf_mul, squareOf_mul]
      show ((2 : R) * 2 + 0 * 0) * _ + (-(2 : R) * -2 + -0 * -0) * _ = _; constructive_ring
    have both := others_too.add flipped
    rw [Lean.Grind.Semiring.natCast_succ, show 2 * ((paths : R) + 1) = 2 * (paths : R) + 2 by constructive_ring]
    refine both.of_eq fun (through, rest) => ?_
    cases through
    · show handInto false first rest + 2 * second rest - (handInto true first rest + 0) = handInto false first rest - handInto true first rest + 2 * second rest; constructive_ring
    · show handInto false second rest + 0 - (handInto true second rest + 2 * first rest) = handInto false second rest - handInto true second rest + -2 * first rest; constructive_ring

end Lengths

/-! ## 3. Turns counted in marks, and a clock that counts them -/

/-- **A dial of small marks.** `turn n` is the turn by n marks, so marks add where turns multiply, and a turn holds lengths. One mark moves a hand of length one by at most `size`. The marks may be as fine as you like. -/
structure Marks (R : Type) [Lean.Grind.Field R] [LE R] where
  turn : Int → ComplexNumber R
  turn_add : ∀ m n, turn (m + n) = turn m * turn n
  turn_whole : ∀ m, ComplexNumber.squaredNorm (turn m) = 1
  size : R
  size_nonneg : 0 ≤ size
  one_mark_small : ComplexNumber.squaredNorm (turn 1 - 1) ≤ size * size

section Dial
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

omit [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem Marks.turn_zero (marks : Marks R) : marks.turn 0 = 1 := by
  have twice := marks.turn_add 0 0
  have h := conjugate_mul_self_of_one (marks.turn_whole 0)
  calc marks.turn 0 = ComplexNumber.conjugate (marks.turn 0) * marks.turn 0 * marks.turn 0 := by rw [h]; constructive_ring
    _ = ComplexNumber.conjugate (marks.turn 0) * marks.turn (0 + 0) := by rw [twice]; constructive_ring
    _ = 1 := h

omit [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem Marks.turn_neg (marks : Marks R) (m : Int) : marks.turn (-m) = ComplexNumber.conjugate (marks.turn m) := by
  have h := conjugate_mul_self_of_one (marks.turn_whole m)
  calc marks.turn (-m) = ComplexNumber.conjugate (marks.turn m) * marks.turn m * marks.turn (-m) := by rw [h]; constructive_ring
    _ = ComplexNumber.conjugate (marks.turn m) * marks.turn (m + -m) := by rw [marks.turn_add]; constructive_ring
    _ = _ := by rw [show m + -m = 0 by constructive_ring, marks.turn_zero]; constructive_ring

omit [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem Marks.turn_pow (marks : Marks R) (m : Int) (n : Nat) : marks.turn m ^ n = marks.turn (m * n) := by
  induction n with
  | zero => rw [show m * ((0 : Nat) : Int) = 0 by exact Int.mul_zero m, marks.turn_zero]; rfl
  | succ n known => rw [show m * ((n + 1 : Nat) : Int) = m * n + m by rw [Int.natCast_succ]; constructive_ring, marks.turn_add, ← known]; rfl

omit [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] [LE R] in
/-- A hand turned on and turned back is where the difference puts it, however the two counts are written. -/
theorem pow_mul_conjugate_pow_eq_of_add_eq {z : ComplexNumber R} (whole : ComplexNumber.squaredNorm z = 1) {a b c d : Nat} (same : a + d = c + b) : z ^ a * ComplexNumber.conjugate z ^ b = z ^ c * ComplexNumber.conjugate z ^ d := by
  have undone : ∀ n : Nat, z ^ n * ComplexNumber.conjugate z ^ n = 1 := fun n => by
    induction n with
    | zero => rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero]; constructive_ring
    | succ n known =>
      rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]
      calc z ^ n * z * (ComplexNumber.conjugate z ^ n * ComplexNumber.conjugate z) = z ^ n * ComplexNumber.conjugate z ^ n * (ComplexNumber.conjugate z * z) := by constructive_ring
        _ = 1 := by rw [known, conjugate_mul_self_of_one whole]; constructive_ring
  calc z ^ a * ComplexNumber.conjugate z ^ b = z ^ a * ComplexNumber.conjugate z ^ b * (z ^ d * ComplexNumber.conjugate z ^ d) := by rw [undone]; constructive_ring
    _ = z ^ (a + d) * (ComplexNumber.conjugate z ^ b * ComplexNumber.conjugate z ^ d) := by rw [Lean.Grind.Semiring.pow_add]; constructive_ring
    _ = z ^ c * ComplexNumber.conjugate z ^ d * (z ^ b * ComplexNumber.conjugate z ^ b) := by rw [same, Lean.Grind.Semiring.pow_add]; constructive_ring
    _ = _ := by rw [undone]; constructive_ring

omit [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
/-- **Any turn makes a dial of marks.** Take a turn of length one as the one mark, and turn back by its mirror. -/
def marksOfTurn (z : ComplexNumber R) (whole : ComplexNumber.squaredNorm z = 1) (size : R) (size_nonneg : 0 ≤ size) (small : ComplexNumber.squaredNorm (z - 1) ≤ size * size) : Marks R where
  turn m := z ^ m.toNat * ComplexNumber.conjugate z ^ (-m).toNat
  turn_add m n := by
    have same : (m + n).toNat + ((-m).toNat + (-n).toNat) = (m.toNat + n.toNat) + (-(m + n)).toNat := Int.ofNat.inj (by
      show (((m + n).toNat + ((-m).toNat + (-n).toNat) : Nat) : Int) = ((m.toNat + n.toNat + (-(m + n)).toNat : Nat) : Int)
      have hm := Int.toNat_sub_toNat_neg m; have hn := Int.toNat_sub_toNat_neg n; have hs := Int.toNat_sub_toNat_neg (m + n)
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_add]
      have both : ((m + n).toNat : Int) - (-(m + n)).toNat = (m.toNat - (-m).toNat) + (n.toNat - (-n).toNat) := by rw [hm, hn, hs]
      constructive_linarith)
    rw [pow_mul_conjugate_pow_eq_of_add_eq whole same, Lean.Grind.Semiring.pow_add, Lean.Grind.Semiring.pow_add]; constructive_ring
  turn_whole m := (ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _).trans (by rw [squaredNorm_pow_of_one whole, squaredNorm_pow_of_one ((ComplexNumber.squaredNorm_conjugate z).trans whole)]; constructive_ring)
  size := size
  size_nonneg := size_nonneg
  one_mark_small := by
    rw [show (1 : Int).toNat = 1 from rfl, show (-1 : Int).toNat = 0 from rfl, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero, show 1 * z * 1 - 1 = z - 1 by constructive_ring]; exact small

/-- Two numbers of length at most so much: as records of no paths. -/
theorem squaredNorm_add_le {x y : ComplexNumber R} {a b : R} (first_nonneg : 0 ≤ a) (second_nonneg : 0 ≤ b) (first_small : ComplexNumber.squaredNorm x ≤ a * a) (second_small : ComplexNumber.squaredNorm y ≤ b * b) : ComplexNumber.squaredNorm (x + y) ≤ (a + b) * (a + b) := by
  have h := (LengthAtMost.add (whole := 1) (paths := 0) (f := fun _ => x) (g := fun _ => y) ⟨first_nonneg, by show ComplexNumber.squaredNorm x ≤ _; constructive_linarith⟩ ⟨second_nonneg, by show ComplexNumber.squaredNorm y ≤ _; constructive_linarith⟩).2
  change ComplexNumber.squaredNorm (x + y) ≤ _ at h
  constructive_linarith

theorem Marks.squaredNorm_turn_sub_one_le (marks : Marks R) (n : Nat) : ComplexNumber.squaredNorm (marks.turn n - 1) ≤ (n * marks.size) * (n * marks.size) := by
  induction n with
  | zero =>
    rw [show marks.turn ((0 : Nat) : Int) = 1 from marks.turn_zero, Lean.Grind.Semiring.natCast_zero]
    show ((1 : R) - 1) * (1 - 1) + (0 - 0) * (0 - 0) ≤ 0 * _ * (0 * _); constructive_linarith
  | succ n known =>
    have split : marks.turn ((n + 1 : Nat) : Int) - 1 = (marks.turn n - 1) + marks.turn n * (marks.turn 1 - 1) := by
      rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 from Int.natCast_succ n, marks.turn_add]; constructive_ring
    have turned : ComplexNumber.squaredNorm (marks.turn n * (marks.turn 1 - 1)) ≤ marks.size * marks.size := by
      rw [show ComplexNumber.squaredNorm (marks.turn n * (marks.turn 1 - 1)) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, marks.turn_whole]
      have h := marks.one_mark_small; constructive_linarith
    have h := squaredNorm_add_le (OrderedFieldFacts.mul_nonneg OrderedFieldFacts.natCast_nonneg marks.size_nonneg) marks.size_nonneg known turned
    rw [split, Lean.Grind.Semiring.natCast_succ]
    rwa [show ((n : R) + 1) * marks.size = n * marks.size + marks.size by constructive_ring]

/-- **Turns are as near as their marks.** -/
theorem Marks.squaredNorm_turn_sub_turn_le (marks : Marks R) (m n : Int) : ComplexNumber.squaredNorm (marks.turn m - marks.turn n) ≤ (((m - n : Int) : R) * marks.size) * (((m - n : Int) : R) * marks.size) := by
  have apart : ∀ (n : Int) (j : Nat), ComplexNumber.squaredNorm (marks.turn (n + j) - marks.turn n) ≤ (j * marks.size) * (j * marks.size) := fun n j => by
    rw [show marks.turn (n + j) - marks.turn n = marks.turn n * (marks.turn j - 1) by rw [marks.turn_add]; constructive_ring]
    rw [show ComplexNumber.squaredNorm (marks.turn n * (marks.turn j - 1)) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, marks.turn_whole]
    have h := marks.squaredNorm_turn_sub_one_le j; constructive_linarith
  rcases Int.le_total n m with up | down
  · have h := apart n (m - n).toNat
    rw [Int.toNat_of_nonneg (Int.sub_nonneg_of_le up), show n + (m - n) = m by constructive_ring] at h
    rw [show ((m - n : Int) : R) = (((m - n).toNat : Nat) : R) by rw [← Lean.Grind.Ring.intCast_natCast, Int.toNat_of_nonneg (Int.sub_nonneg_of_le up)]]
    exact h
  · have h := apart m (n - m).toNat
    rw [Int.toNat_of_nonneg (Int.sub_nonneg_of_le down), show m + (n - m) = n by constructive_ring] at h
    rw [show ((m - n : Int) : R) = -(((n - m).toNat : Nat) : R) by rw [← Lean.Grind.Ring.intCast_natCast, Int.toNat_of_nonneg (Int.sub_nonneg_of_le down), ← Lean.Grind.Ring.intCast_neg]; congr 1; constructive_ring]
    have mirrored : ComplexNumber.squaredNorm (marks.turn m - marks.turn n) = ComplexNumber.squaredNorm (marks.turn n - marks.turn m) := by
      show ((marks.turn m).re - (marks.turn n).re) * ((marks.turn m).re - (marks.turn n).re) + ((marks.turn m).im - (marks.turn n).im) * ((marks.turn m).im - (marks.turn n).im) = ((marks.turn n).re - (marks.turn m).re) * ((marks.turn n).re - (marks.turn m).re) + ((marks.turn n).im - (marks.turn m).im) * ((marks.turn n).im - (marks.turn m).im)
      constructive_ring
    rw [mirrored]; constructive_linarith

omit [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
/-- After the turns for each two, the hand into a cell goes on by one such turn for each path by which the other cell holds more, and one. -/
theorem handInto_pairsTurn (marks : Marks R) (each : Int) {paths : Nat} (record : Record R paths) (page : Page paths) :
    handInto false (pairsTurn (marks.turn each) record) page = pairTurn (marks.turn each) (timePathsThrough false page) * pairTurn (marks.turn each) (timePathsThrough true page) * (marks.turn (each * (1 - unevenness page)) * handInto false record page) ∧
    handInto true (pairsTurn (marks.turn each) record) page = pairTurn (marks.turn each) (timePathsThrough false page) * pairTurn (marks.turn each) (timePathsThrough true page) * (marks.turn (each * (1 + unevenness page)) * handInto true record page) := by
  let w := marks.turn each
  have more (a b : Nat) : pairTurn w (a + 1) = w ^ a * pairTurn w a := rfl
  constructor
  · have h := handInto_false_mul (g := fun a b => pairTurn w a * pairTurn w b) (g' := fun a b => pairTurn w a * pairTurn w b * marks.turn (each * (1 - ((a : Int) - b)))) (fun a b => by
      show pairTurn w a * (w ^ b * pairTurn w b) = w ^ a * pairTurn w a * pairTurn w b * marks.turn (each * (1 - (((a + 1 : Nat) : Int) - b)))
      have joined : w ^ a * marks.turn (each * (1 - (((a + 1 : Nat) : Int) - b))) = w ^ b := by
        show marks.turn each ^ a * _ = marks.turn each ^ b
        rw [marks.turn_pow, marks.turn_pow, ← marks.turn_add, Int.natCast_succ]; congr 1; constructive_ring
      rw [← joined]; constructive_ring) record page
    rw [unevenness_eq_timePathsThrough_sub_timePathsThrough]
    refine h.trans ?_; constructive_ring
  · have h := handInto_true_mul (g := fun a b => pairTurn w a * pairTurn w b) (g' := fun a b => pairTurn w a * pairTurn w b * marks.turn (each * (1 + ((a : Int) - b)))) (fun a b => by
      show w ^ a * pairTurn w a * pairTurn w b = pairTurn w a * (w ^ b * pairTurn w b) * marks.turn (each * (1 + ((a : Int) - (b + 1 : Nat))))
      have joined : w ^ b * marks.turn (each * (1 + ((a : Int) - (b + 1 : Nat)))) = w ^ a := by
        show marks.turn each ^ b * _ = marks.turn each ^ a
        rw [marks.turn_pow, marks.turn_pow, ← marks.turn_add, Int.natCast_succ]; congr 1; constructive_ring
      rw [← joined]; constructive_ring) record page
    rw [unevenness_eq_timePathsThrough_sub_timePathsThrough]
    refine h.trans ?_; constructive_ring

end Dial

/-! ## 4. One tick of the crowd beside one tick of the clock -/

/-- A clock: where its hand points, a number of length one, and how many marks it goes on by at a tick. -/
structure Clock (R : Type) where
  hand : ComplexNumber R
  pace : Int

section Follow
variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- **The clock net's rule for one gap.** Plain words: at each tick the pace changes by the pull times the sideways part of the hand (the sine of the gap), and then the hand goes on by the new pace. The pace is a whole number of marks, so it may be off by `slip`, which is as small as the marks are fine. -/
def ClockTicks (marks : Marks R) (pull slip : R) (now next : Clock R) : Prop :=
  next.hand = now.hand * marks.turn next.pace ∧ 0 ≤ slip ∧ (((next.pace - now.pace : Int) : R) * marks.size - pull * now.hand.im) * (((next.pace - now.pace : Int) : R) * marks.size - pull * now.hand.im) ≤ slip * slip

/-- The clock's hand as the hand into either cell sees it: into the second cell it is mirrored. -/
def Clock.handInto (clock : Clock R) (cell : Bool) : ComplexNumber R := if cell then ComplexNumber.conjugate clock.hand else clock.hand

/-- **How far a crowd is from a clock.** On average over the record: each hand between the cells is within `inHand` of the clock's hand times the number of paths, the pace that the unevenness gives is within `inPace` of the clock's, and the unevenness is at most `uneven`. -/
structure Within (marks : Marks R) (each : Int) {paths : Nat} (record : Record R paths) (clock : Clock R) (uneven inHand inPace : R) : Prop where
  uneven : LengthAtMost (squareOf record) (weighUnevenness record) uneven
  hand : ∀ cell, LengthAtMost (squareOf record) (fun page => handInto cell record page - ⟨(paths : R), 0⟩ * clock.handInto cell * record page) inHand
  pace : LengthAtMost (squareOf record) (fun page => ⟨((each * unevenness page + clock.pace : Int) : R) * marks.size, 0⟩ * record page) inPace
  hand_whole : ComplexNumber.squaredNorm clock.hand = 1

omit [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem squareOf_crowdTick {stay go : R} (weights : stay * stay + go * go = 1) (marks : Marks R) (each : Int) {paths : Nat} (record : Record R paths) : squareOf (crowdTick stay go (marks.turn each) record) = squareOf record := by
  rw [← squareOf_everyoneExchanges weights record]
  refine overPages_congr fun page => ?_
  show ComplexNumber.squaredNorm (ComplexNumber.mul (ComplexNumber.mul (pairTurn (marks.turn each) (timePathsThrough false page)) (pairTurn (marks.turn each) (timePathsThrough true page))) (everyoneExchanges stay go record page)) = _
  rw [ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms, squaredNorm_pairTurn (marks.turn_whole each), squaredNorm_pairTurn (marks.turn_whole each)]; constructive_ring

omit [LE R] [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem mk_mul_add (x y z : R) : ComplexNumber.mk (x * y + z) 0 = ComplexNumber.mk x 0 * ComplexNumber.mk y 0 + ComplexNumber.mk z 0 :=
  ComplexNumber.ext (by show x * y + z = x * y - 0 * 0 + z; constructive_ring) (by show (0 : R) = x * 0 + 0 * y + 0; constructive_ring)

/-- Turning each page changes no length. -/
theorem LengthAtMost.mul_of_squaredNorm_eq_one {whole : R} {paths : Nat} {record : Record R paths} {times : R} (short : LengthAtMost whole record times) {turnOf : Page paths → ComplexNumber R} (unit : ∀ page, ComplexNumber.squaredNorm (turnOf page) = 1) : LengthAtMost whole (fun page => turnOf page * record page) times :=
  short.of_squaredNorm_le fun page => by rw [show ComplexNumber.squaredNorm (turnOf page * record page) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, unit]; constructive_linarith

/-- **The miss after one tick.** Plain words: the crowd ticks, and so does the clock, by a pull worked out from the exchange, the count and the turn for each two. Then the miss in the pace grows by a share of the miss in the hand, and the miss in the hand by the new miss in the pace. The rest are small shares: what the exchange evens out, one turn for two, and the slip. -/
theorem crowd_near_clock_is_near_after_tick {marks : Marks R} {each : Int} {stay go eachSize : R} (weights : stay * stay + go * go = 1) (stay_nonneg : 0 ≤ stay) (go_nonneg : 0 ≤ go) (eachSize_nonneg : 0 ≤ eachSize) (each_small : (each : R) * marks.size * ((each : R) * marks.size) ≤ eachSize * eachSize)
    {paths : Nat} {record : Record R paths} {now next : Clock R} {uneven inHand inPace slip : R} (near : Within marks each record now uneven inHand inPace) (ticks : ClockTicks marks (2 * (stay * go) * ((each : R) * marks.size) * paths) slip now next) :
    Within marks each (crowdTick stay go (marks.turn each) record) next (uneven + 2 * (stay * go) * paths)
      (inHand + 2 * (go * go) * paths + 2 * (stay * go) * uneven + paths * (eachSize + (inPace + 2 * (go * go) * eachSize * uneven + 2 * (stay * go) * eachSize * inHand + slip)))
      (inPace + 2 * (go * go) * eachSize * uneven + 2 * (stay * go) * eachSize * inHand + slip) := by
  have stay_go : 0 ≤ stay * go := OrderedFieldFacts.mul_nonneg stay_nonneg go_nonneg
  have go_go : 0 ≤ go * go := OrderedFieldFacts.mul_self_nonneg go
  have whole_nonneg := squareOf_nonneg record
  have itself : LengthAtMost (squareOf record) record 1 := ⟨by constructive_linarith, by constructive_linarith⟩
  have paths_nonneg : 0 ≤ (paths : R) := OrderedFieldFacts.natCast_nonneg
  have ⟨next_hand, slip_nonneg, slips⟩ := ticks
  let A : ComplexNumber R := ⟨stay, 0⟩
  let G : ComplexNumber R := ⟨0, go⟩
  let N : ComplexNumber R := ⟨(paths : R), 0⟩
  let E : ComplexNumber R := ⟨(each : R) * marks.size, 0⟩
  have one_weight : A * A - G * G = 1 := ComplexNumber.ext (by show stay * stay - 0 * 0 - (0 * 0 - go * go) = 1; rw [← weights]; constructive_ring) (by show stay * 0 + 0 * stay - (0 * go + go * 0) = 0; constructive_ring)
  have sideways : ComplexNumber.squaredNorm (A * G) ≤ (stay * go) * (stay * go) := OrderedFieldFacts.le_of_eq (by show (stay * 0 - 0 * go) * (stay * 0 - 0 * go) + (stay * go + 0 * 0) * (stay * go + 0 * 0) = _; constructive_ring)
  have evened : ComplexNumber.squaredNorm (G * G) ≤ (go * go) * (go * go) := OrderedFieldFacts.le_of_eq (by show (0 * 0 - go * go) * (0 * 0 - go * go) + (0 * go + go * 0) * (0 * go + go * 0) = _; constructive_ring)
  have apart := lengthAtMost_handInto_sub_handInto record
  let crossed := everyoneExchanges stay go record
  -- the pace, after the exchange
  have pace_marks (m : Int) (page : Page paths) : (⟨((each * unevenness page + m : Int) : R) * marks.size, 0⟩ : ComplexNumber R) = E * ⟨((unevenness page : Int) : R), 0⟩ + ⟨(m : R) * marks.size, 0⟩ := by
    rw [← mk_mul_add, OrderedFieldFacts.intCast_add, OrderedFieldFacts.intCast_mul]; congr 1; constructive_ring
  have pace_after : LengthAtMost (squareOf record) (fun page => ⟨((each * unevenness page + next.pace : Int) : R) * marks.size, 0⟩ * crossed page) (inPace + 2 * (go * go) * eachSize * uneven + 2 * (stay * go) * eachSize * inHand + slip) := by
    have evens := near.uneven.mul (size := 2 * (go * go) * eachSize) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (by constructive_linarith) go_go) eachSize_nonneg) (c := 2 * E * (G * G)) (by
      show ((2 * ((each : R) * marks.size) - 0 * 0) * (0 * 0 - go * go) - (2 * 0 + 0 * ((each : R) * marks.size)) * (0 * go + go * 0)) * ((2 * ((each : R) * marks.size) - 0 * 0) * (0 * 0 - go * go) - (2 * 0 + 0 * ((each : R) * marks.size)) * (0 * go + go * 0)) + ((2 * ((each : R) * marks.size) - 0 * 0) * (0 * go + go * 0) + (2 * 0 + 0 * ((each : R) * marks.size)) * (0 * 0 - go * go)) * ((2 * ((each : R) * marks.size) - 0 * 0) * (0 * go + go * 0) + (2 * 0 + 0 * ((each : R) * marks.size)) * (0 * 0 - go * go)) ≤ _
      have h := OrderedFieldFacts.mul_le_mul_of_nonneg_left each_small (OrderedFieldFacts.mul_self_nonneg (2 * (go * go)))
      constructive_linarith)
    have pulls (way : ComplexNumber R) (one : way * way = 1) (real : way.im = 0) (cell : Bool) := (near.hand cell).mul (size := stay * go * eachSize) (OrderedFieldFacts.mul_nonneg stay_go eachSize_nonneg) (c := way * (E * (A * G))) (by
      have length_one : way.re * way.re = 1 := by have h := congrArg ComplexNumber.re one; change way.re * way.re - way.im * way.im = 1 at h; rw [real] at h; constructive_linarith
      show (way.re * ((each : R) * marks.size * (stay * 0 - 0 * go) - 0 * (stay * go + 0 * 0)) - way.im * ((each : R) * marks.size * (stay * go + 0 * 0) + 0 * (stay * 0 - 0 * go))) * (way.re * ((each : R) * marks.size * (stay * 0 - 0 * go) - 0 * (stay * go + 0 * 0)) - way.im * ((each : R) * marks.size * (stay * go + 0 * 0) + 0 * (stay * 0 - 0 * go))) + (way.re * ((each : R) * marks.size * (stay * go + 0 * 0) + 0 * (stay * 0 - 0 * go)) + way.im * ((each : R) * marks.size * (stay * 0 - 0 * go) - 0 * (stay * go + 0 * 0))) * (way.re * ((each : R) * marks.size * (stay * go + 0 * 0) + 0 * (stay * 0 - 0 * go)) + way.im * ((each : R) * marks.size * (stay * 0 - 0 * go) - 0 * (stay * go + 0 * 0))) ≤ _
      rw [real]
      have h := OrderedFieldFacts.mul_le_mul_of_nonneg_left each_small (OrderedFieldFacts.mul_self_nonneg (stay * go))
      rw [show (way.re * ((each : R) * marks.size * (stay * 0 - 0 * go) - 0 * (stay * go + 0 * 0)) - 0 * ((each : R) * marks.size * (stay * go + 0 * 0) + 0 * (stay * 0 - 0 * go))) * (way.re * ((each : R) * marks.size * (stay * 0 - 0 * go) - 0 * (stay * go + 0 * 0)) - 0 * ((each : R) * marks.size * (stay * go + 0 * 0) + 0 * (stay * 0 - 0 * go))) + (way.re * ((each : R) * marks.size * (stay * go + 0 * 0) + 0 * (stay * 0 - 0 * go)) + 0 * ((each : R) * marks.size * (stay * 0 - 0 * go) - 0 * (stay * go + 0 * 0))) * (way.re * ((each : R) * marks.size * (stay * go + 0 * 0) + 0 * (stay * 0 - 0 * go)) + 0 * ((each : R) * marks.size * (stay * 0 - 0 * go) - 0 * (stay * go + 0 * 0))) =
        way.re * way.re * (stay * go * (stay * go) * ((each : R) * marks.size * ((each : R) * marks.size))) by constructive_ring, length_one]
      constructive_linarith)
    have slipped := itself.mul (size := slip) slip_nonneg (c := E * (A * G) * N * (now.hand - ComplexNumber.conjugate now.hand) + (⟨(next.pace : R) * marks.size, 0⟩ - ⟨(now.pace : R) * marks.size, 0⟩)) (by
      refine OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_eq ?_) slips
      rw [Int.sub_eq_add_neg, OrderedFieldFacts.intCast_add, Lean.Grind.Ring.intCast_neg]
      have value : E * (A * G) * N * (now.hand - ComplexNumber.conjugate now.hand) + (⟨(next.pace : R) * marks.size, 0⟩ - ⟨(now.pace : R) * marks.size, 0⟩) = ⟨((next.pace : R) - now.pace) * marks.size - 2 * (stay * go) * ((each : R) * marks.size) * paths * now.hand.im, 0⟩ := by
        have unit : A * G = ⟨0, stay * go⟩ := ComplexNumber.ext (by show stay * 0 - 0 * go = 0; constructive_ring) (by show stay * go + 0 * 0 = stay * go; constructive_ring)
        have double : now.hand - ComplexNumber.conjugate now.hand = ⟨0, 2 * now.hand.im⟩ := ComplexNumber.ext (by show now.hand.re - now.hand.re = 0; constructive_ring) (by show now.hand.im - -now.hand.im = 2 * now.hand.im; constructive_ring)
        rw [unit, double]
        refine ComplexNumber.ext ?_ ?_
        · show ((((each : R) * marks.size) * 0 - 0 * (stay * go)) * (paths : R) - (((each : R) * marks.size) * (stay * go) + 0 * 0) * 0) * 0 - ((((each : R) * marks.size) * 0 - 0 * (stay * go)) * 0 + (((each : R) * marks.size) * (stay * go) + 0 * 0) * (paths : R)) * (2 * now.hand.im) + ((next.pace : R) * marks.size - (now.pace : R) * marks.size) = ((next.pace : R) - now.pace) * marks.size - 2 * (stay * go) * ((each : R) * marks.size) * paths * now.hand.im; constructive_ring
        · show ((((each : R) * marks.size) * 0 - 0 * (stay * go)) * (paths : R) - (((each : R) * marks.size) * (stay * go) + 0 * 0) * 0) * (2 * now.hand.im) + ((((each : R) * marks.size) * 0 - 0 * (stay * go)) * 0 + (((each : R) * marks.size) * (stay * go) + 0 * 0) * (paths : R)) * 0 + (0 - 0) = 0; constructive_ring
      rw [value]
      show (((next.pace : R) - now.pace) * marks.size - 2 * (stay * go) * ((each : R) * marks.size) * paths * now.hand.im) * (((next.pace : R) - now.pace) * marks.size - 2 * (stay * go) * ((each : R) * marks.size) * paths * now.hand.im) + 0 * 0 = _; constructive_ring)
    have sum := (((near.pace.add evens).add ((pulls 1 (by constructive_ring) rfl false).add (pulls (-1) (by constructive_ring) (by show -(0 : R) = 0; constructive_ring) true))).add slipped).everyoneExchanges weights
    refine (sum.mono whole_nonneg (by constructive_linarith)).of_eq fun page => ?_
    have crossing := weighUnevenness_everyoneExchanges weights record page
    calc (⟨((each * unevenness page + next.pace : Int) : R) * marks.size, 0⟩ : ComplexNumber R) * crossed page
        = E * weighUnevenness crossed page + ⟨(next.pace : R) * marks.size, 0⟩ * crossed page := by rw [pace_marks]; unfold weighUnevenness; constructive_ring
      _ = everyoneExchanges stay go (fun page => E * unevennessBefore A G record page + ⟨(next.pace : R) * marks.size, 0⟩ * record page) page := by rw [crossing, everyoneExchanges_add]
      _ = _ := congrArg (fun before => everyoneExchanges stay go before page) (funext fun page => by
          show E * ((A * A + G * G) * weighUnevenness record page + A * G * handInto false record page + (-(A * G) * handInto true record page + 0 * record page)) + ⟨(next.pace : R) * marks.size, 0⟩ * record page =
            ⟨((each * unevenness page + now.pace : Int) : R) * marks.size, 0⟩ * record page + 2 * E * (G * G) * weighUnevenness record page + (1 * (E * (A * G)) * (handInto false record page - N * now.hand * record page) + -1 * (E * (A * G)) * (handInto true record page - N * ComplexNumber.conjugate now.hand * record page)) +
              (E * (A * G) * N * (now.hand - ComplexNumber.conjugate now.hand) + (⟨(next.pace : R) * marks.size, 0⟩ - ⟨(now.pace : R) * marks.size, 0⟩)) * record page
          rw [pace_marks, show A * A + G * G = 1 + 2 * (G * G) by rw [← one_weight]; constructive_ring]
          unfold weighUnevenness; constructive_ring)
  -- how uneven it is, after the exchange
  have uneven_after : LengthAtMost (squareOf record) (fun page => weighUnevenness crossed page) (uneven + 2 * (stay * go) * paths) := by
    have less : ComplexNumber.squaredNorm (A * A + G * G) ≤ (1 : R) * 1 := by
      show (stay * stay - 0 * 0 + (0 * 0 - go * go)) * (stay * stay - 0 * 0 + (0 * 0 - go * go)) + (stay * 0 + 0 * stay + (0 * go + go * 0)) * (stay * 0 + 0 * stay + (0 * go + go * 0)) ≤ 1 * 1
      have h : (stay * stay + go * go) * (stay * stay + go * go) = 1 * 1 := by rw [weights]
      have h' := OrderedFieldFacts.mul_self_nonneg (stay * go)
      constructive_linarith
    have sum := ((near.uneven.mul (size := 1) (by constructive_linarith) less).add (apart.mul stay_go sideways)).everyoneExchanges weights
    refine (sum.mono whole_nonneg (by constructive_linarith)).of_eq fun page => ?_
    rw [show weighUnevenness crossed page = _ from weighUnevenness_everyoneExchanges weights record page]
    exact congrArg (fun before => everyoneExchanges stay go before page) (funext fun page => by
      show (A * A + G * G) * weighUnevenness record page + A * G * handInto false record page + (-(A * G) * handInto true record page + 0 * record page) = (A * A + G * G) * weighUnevenness record page + A * G * (handInto false record page - handInto true record page); constructive_ring)
  -- the hands, after the exchange
  have hand_after (cell : Bool) : LengthAtMost (squareOf record) (fun page => handInto cell crossed page - N * now.handInto cell * crossed page) (inHand + 2 * (go * go) * paths + 2 * (stay * go) * uneven) := by
    let way : ComplexNumber R := if cell then -1 else 1
    have signed (c : ComplexNumber R) : ComplexNumber.squaredNorm (way * c) = ComplexNumber.squaredNorm c := by
      rw [show ComplexNumber.squaredNorm (way * c) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, show ComplexNumber.squaredNorm way = 1 by cases cell; (show (1 : R) * 1 + 0 * 0 = 1; constructive_ring); (show (-1 : R) * -1 + -0 * -0 = 1; constructive_ring)]; constructive_ring
    have twice : ComplexNumber.squaredNorm (way * (2 * (A * G))) ≤ (2 * (stay * go)) * (2 * (stay * go)) := by
      rw [signed, show ComplexNumber.squaredNorm (2 * (A * G)) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, show ComplexNumber.squaredNorm (2 : ComplexNumber R) = 4 by show (2 : R) * 2 + 0 * 0 = 4; constructive_ring]; constructive_linarith
    have sum := ((near.hand cell).add ((apart.mul go_go (by rw [signed]; exact evened : ComplexNumber.squaredNorm (way * (G * G)) ≤ _)).add (near.uneven.mul (by constructive_linarith) twice))).everyoneExchanges weights
    refine (sum.mono whole_nonneg (by constructive_linarith)).of_eq fun page => ?_
    calc handInto cell crossed page - N * now.handInto cell * crossed page
        = 1 * everyoneExchanges stay go (handBefore cell way A G record) page + -(N * now.handInto cell) * everyoneExchanges stay go record page := by rw [show handInto cell crossed page = _ from handInto_everyoneExchanges weights cell record page]; constructive_ring
      _ = everyoneExchanges stay go (fun page => 1 * handBefore cell way A G record page + -(N * now.handInto cell) * record page) page := (everyoneExchanges_add _ _ _ _ _ _ _).symm
      _ = _ := congrArg (fun before => everyoneExchanges stay go before page) (funext fun page => by
          show 1 * (1 * handInto cell record page + way * (G * G) * handInto false record page + (-(way * (G * G)) * handInto true record page + way * (2 * (A * G)) * weighUnevenness record page)) + -(N * now.handInto cell) * record page =
            (handInto cell record page - N * now.handInto cell * record page) + (way * (G * G) * (handInto false record page - handInto true record page) + way * (2 * (A * G)) * weighUnevenness record page)
          constructive_ring)
  -- the turn for each two
  have one_turn : LengthAtMost (squareOf record) crossed 1 := itself.everyoneExchanges weights
  have hand_unit : ∀ cell, ComplexNumber.squaredNorm (now.handInto cell) = 1
    | false => near.hand_whole
    | true => (ComplexNumber.squaredNorm_conjugate _).trans near.hand_whole
  have turned (cell : Bool) : LengthAtMost (squareOf record) (fun page => N * now.handInto cell * ((marks.turn (each * (1 + if cell then unevenness page else -unevenness page)) - marks.turn (if cell then -next.pace else next.pace)) * crossed page)) (paths * (eachSize + (inPace + 2 * (go * go) * eachSize * uneven + 2 * (stay * go) * eachSize * inHand + slip))) := by
    have bigger : LengthAtMost (squareOf record) (fun page => E * crossed page + (if cell then 1 else -1) * (⟨((each * unevenness page + next.pace : Int) : R) * marks.size, 0⟩ * crossed page)) (eachSize * 1 + 1 * (inPace + 2 * (go * go) * eachSize * uneven + 2 * (stay * go) * eachSize * inHand + slip)) :=
      (one_turn.mul eachSize_nonneg (by show (each : R) * marks.size * ((each : R) * marks.size) + 0 * 0 ≤ _; constructive_linarith)).add (pace_after.mul (by constructive_linarith) (by cases cell; (show (-1 : R) * -1 + -0 * -0 ≤ 1 * 1; constructive_linarith); (show (1 : R) * 1 + 0 * 0 ≤ 1 * 1; constructive_linarith)))
    have near_enough := (bigger.of_squaredNorm_le (record := fun page => (marks.turn (each * (1 + if cell then unevenness page else -unevenness page)) - marks.turn (if cell then -next.pace else next.pace)) * crossed page) fun page => by
      rw [show ComplexNumber.squaredNorm ((marks.turn (each * (1 + if cell then unevenness page else -unevenness page)) - marks.turn (if cell then -next.pace else next.pace)) * crossed page) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _]
      have value : E * crossed page + (if cell then 1 else -1) * (⟨((each * unevenness page + next.pace : Int) : R) * marks.size, 0⟩ * crossed page) = ⟨((each * (1 + if cell then unevenness page else -unevenness page) - (if cell then -next.pace else next.pace) : Int) : R) * marks.size, 0⟩ * crossed page := by
        have joined : (⟨((each * (1 + if cell then unevenness page else -unevenness page) - (if cell then -next.pace else next.pace) : Int) : R) * marks.size, 0⟩ : ComplexNumber R) = E + (if cell then 1 else -1) * ⟨((each * unevenness page + next.pace : Int) : R) * marks.size, 0⟩ := by
          cases cell
          · rw [show each * (1 + if false = true then unevenness page else -unevenness page) - (if false = true then -next.pace else next.pace) = each + -(each * unevenness page + next.pace) by show each * (1 + -unevenness page) - next.pace = _; constructive_ring, OrderedFieldFacts.intCast_add, Lean.Grind.Ring.intCast_neg]
            refine ComplexNumber.ext ?_ ?_
            · show ((each : R) + -((each * unevenness page + next.pace : Int) : R)) * marks.size = (each : R) * marks.size + (-1 * (((each * unevenness page + next.pace : Int) : R) * marks.size) - -0 * 0); constructive_ring
            · show (0 : R) = 0 + (-1 * 0 + -0 * (((each * unevenness page + next.pace : Int) : R) * marks.size)); constructive_ring
          · rw [show each * (1 + if true = true then unevenness page else -unevenness page) - (if true = true then -next.pace else next.pace) = each + (each * unevenness page + next.pace) by show each * (1 + unevenness page) - -next.pace = _; constructive_ring, OrderedFieldFacts.intCast_add]
            refine ComplexNumber.ext ?_ ?_
            · show ((each : R) + ((each * unevenness page + next.pace : Int) : R)) * marks.size = (each : R) * marks.size + (1 * (((each * unevenness page + next.pace : Int) : R) * marks.size) - 0 * 0); constructive_ring
            · show (0 : R) = 0 + (1 * 0 + 0 * (((each * unevenness page + next.pace : Int) : R) * marks.size)); constructive_ring
        rw [joined]; constructive_ring
      rw [value, show ∀ c : ComplexNumber R, ComplexNumber.squaredNorm (c * crossed page) = _ from fun c => ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms c (crossed page)]
      refine OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.le_trans (marks.squaredNorm_turn_sub_turn_le _ _) (OrderedFieldFacts.le_of_eq ?_)) (squaredNorm_nonneg _)
      have flat : ∀ m : R, m * m = ComplexNumber.squaredNorm (⟨m, 0⟩ : ComplexNumber R) := fun m => by show m * m = m * m + 0 * 0; constructive_ring
      exact flat _).mul paths_nonneg (c := N * now.handInto cell) (by
        rw [show ComplexNumber.squaredNorm (N * now.handInto cell) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, hand_unit]
        show ((paths : R) * paths + 0 * 0) * 1 ≤ _; constructive_linarith)
    exact near_enough.mono whole_nonneg (OrderedFieldFacts.le_of_eq (by constructive_ring))
  let turns : Page paths → ComplexNumber R := fun page => pairTurn (marks.turn each) (timePathsThrough false page) * pairTurn (marks.turn each) (timePathsThrough true page)
  have turns_unit (page : Page paths) : ComplexNumber.squaredNorm (turns page) = 1 := by
    rw [show ComplexNumber.squaredNorm (turns page) = _ from ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _, squaredNorm_pairTurn (marks.turn_whole each), squaredNorm_pairTurn (marks.turn_whole each)]; constructive_ring
  have next_into : ∀ cell, next.handInto cell = now.handInto cell * marks.turn (if cell then -next.pace else next.pace)
    | false => next_hand
    | true => by show ComplexNumber.conjugate next.hand = ComplexNumber.conjugate now.hand * marks.turn (-next.pace); rw [next_hand, ComplexNumber.conjugate_mul, marks.turn_neg]
  refine ⟨?_, fun cell => ?_, ?_, ?_⟩
  · rw [squareOf_crowdTick weights]
    refine (uneven_after.mul_of_squaredNorm_eq_one turns_unit).of_eq fun page => ?_
    show _ * (turns page * crossed page) = turns page * (_ * crossed page); constructive_ring
  · rw [squareOf_crowdTick weights]
    have sum := (((hand_after cell).mul_of_squaredNorm_eq_one (turnOf := fun page => marks.turn (each * (1 + if cell then unevenness page else -unevenness page))) fun page => marks.turn_whole _).add (turned cell)).mul_of_squaredNorm_eq_one turns_unit
    refine sum.of_eq fun page => ?_
    rw [next_into]
    have into : handInto cell (crowdTick stay go (marks.turn each) record) page = turns page * (marks.turn (each * (1 + if cell then unevenness page else -unevenness page)) * handInto cell crossed page) := by
      cases cell
      · exact (handInto_pairsTurn marks each crossed page).1
      · exact (handInto_pairsTurn marks each crossed page).2
    rw [into]
    show _ - N * _ * (turns page * crossed page) = _; constructive_ring
  · rw [squareOf_crowdTick weights]
    refine (pace_after.mul_of_squaredNorm_eq_one turns_unit).of_eq fun page => ?_
    show _ * (turns page * crossed page) = turns page * (_ * crossed page); constructive_ring
  · rw [next_hand]; exact (ComplexNumber.squared_norm_of_product_equal_product_of_squared_norms _ _).trans (by rw [near.hand_whole, marks.turn_whole]; constructive_ring)

/-! ## 5. Any number of ticks -/

/-- The crowd after so many ticks. -/
def crowdAfter (stay go : R) (turn : ComplexNumber R) {paths : Nat} (record : Record R paths) : Nat → Record R paths
  | 0 => record
  | ticks + 1 => crowdTick stay go turn (crowdAfter stay go turn record ticks)

omit [LT R] [DecidableLE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R] in
theorem squareOf_crowdAfter {stay go : R} (weights : stay * stay + go * go = 1) (marks : Marks R) (each : Int) {paths : Nat} (record : Record R paths) (ticks : Nat) : squareOf (crowdAfter stay go (marks.turn each) record ticks) = squareOf record := by
  induction ticks with
  | zero => rfl
  | succ ticks known => exact (squareOf_crowdTick weights marks each _).trans known

/-- **The limit on the miss.** `growth` times the miss in the hand is at most this. The first part is the start: its misses in the hand and in the pace, grown by the slope `1 + growth` at each tick. The second is what one tick adds of itself, put together with itself once for each tick on the dial `growth`. `most` is the most uneven that the crowd gets. -/
def limitOnMiss (stay go eachSize slip growth inHand inPace most : R) (paths ticks : Nat) : R :=
  (growth * inHand + paths * inPace) * (1 + growth) ^ ticks +
    (growth * (2 * (go * go) * paths + 2 * (stay * go) * most + paths * eachSize) + (1 + growth) * paths * (2 * (go * go) * eachSize * most + slip)) * wpow growth 1 ticks

/-- **The limit, for any number of ticks.** Plain words: weigh the miss in the hand by `growth` and the miss in the pace by the number of paths, and add. At each tick that sum grows by the share `growth` of itself and by a small amount that stays the same. So it is what small amounts add up to on the dial `growth`. The growth is any number whose square is at least the pull's strength times one and the growth.

*Shape:* two lengths that each feed the other, seen as one crowd that draws more to itself. -/
theorem misses_stay_within_limit_for_any_number_of_ticks {marks : Marks R} {each : Int} {stay go eachSize : R} (weights : stay * stay + go * go = 1) (stay_nonneg : 0 ≤ stay) (go_nonneg : 0 ≤ go) (eachSize_nonneg : 0 ≤ eachSize) (each_small : (each : R) * marks.size * ((each : R) * marks.size) ≤ eachSize * eachSize)
    {paths : Nat} {record : Record R paths} {clock : Nat → Clock R} {uneven inHand inPace slip growth most : R} (start : Within marks each record (clock 0) uneven inHand inPace)
    (each_tick : ∀ ticks, ClockTicks marks (2 * (stay * go) * ((each : R) * marks.size) * paths) slip (clock ticks) (clock (ticks + 1)))
    (growth_nonneg : 0 ≤ growth) (growth_enough : 2 * (stay * go) * eachSize * paths * (1 + growth) ≤ growth * growth) (ticks : Nat) (most_enough : uneven + ticks * (2 * (stay * go) * paths) ≤ most) :
    ∃ handMiss paceMiss, Within marks each (crowdAfter stay go (marks.turn each) record ticks) (clock ticks) (uneven + ticks * (2 * (stay * go) * paths)) handMiss paceMiss ∧
      growth * handMiss + paths * paceMiss ≤ limitOnMiss stay go eachSize slip growth inHand inPace most paths ticks := by
  have stay_go : 0 ≤ stay * go := OrderedFieldFacts.mul_nonneg stay_nonneg go_nonneg
  have go_go : 0 ≤ go * go := OrderedFieldFacts.mul_self_nonneg go
  have paths_nonneg : 0 ≤ (paths : R) := OrderedFieldFacts.natCast_nonneg
  have per_tick : 0 ≤ 2 * (stay * go) * (paths : R) := by have h := OrderedFieldFacts.mul_nonneg stay_go paths_nonneg; constructive_linarith
  induction ticks with
  | zero =>
    refine ⟨inHand, inPace, ?_, OrderedFieldFacts.le_of_eq (by show _ = _ * (1 + growth) ^ 0 + _ * 0; constructive_ring)⟩
    rw [Lean.Grind.Semiring.natCast_zero, show uneven + 0 * (2 * (stay * go) * paths) = uneven by constructive_ring]; exact start
  | succ ticks known =>
    rw [Lean.Grind.Semiring.natCast_succ] at most_enough ⊢
    have ⟨handMiss, paceMiss, near, limit⟩ := known (by constructive_linarith)
    have after := crowd_near_clock_is_near_after_tick weights stay_nonneg go_nonneg eachSize_nonneg each_small near (each_tick ticks)
    rw [show uneven + ((ticks : R) + 1) * (2 * (stay * go) * paths) = uneven + ticks * (2 * (stay * go) * paths) + 2 * (stay * go) * paths by constructive_ring]
    refine ⟨_, _, after, ?_⟩
    · unfold limitOnMiss
      rw [Lean.Grind.Semiring.pow_succ]
      let now := uneven + (ticks : R) * (2 * (stay * go) * paths)
      show growth * (handMiss + 2 * (go * go) * paths + 2 * (stay * go) * now + paths * (eachSize + (paceMiss + 2 * (go * go) * eachSize * now + 2 * (stay * go) * eachSize * handMiss + slip))) + paths * (paceMiss + 2 * (go * go) * eachSize * now + 2 * (stay * go) * eachSize * handMiss + slip) ≤
        (growth * inHand + paths * inPace) * ((1 + growth) ^ ticks * (1 + growth)) + (growth * (2 * (go * go) * paths + 2 * (stay * go) * most + paths * eachSize) + (1 + growth) * paths * (2 * (go * go) * eachSize * most + slip)) * (wpow growth 1 ticks + 1 + wpow growth 1 ticks * growth * 1)
      have now_le : now ≤ most := by show uneven + (ticks : R) * (2 * (stay * go) * paths) ≤ most; constructive_linarith
      have hand_nonneg := (near.hand false).1
      have shared := OrderedFieldFacts.mul_le_mul_of_nonneg_right growth_enough hand_nonneg
      have more := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show _ ≤ (growth * inHand + paths * inPace) * (1 + growth) ^ ticks + (growth * (2 * (go * go) * paths + 2 * (stay * go) * most + paths * eachSize) + (1 + growth) * paths * (2 * (go * go) * eachSize * most + slip)) * wpow growth 1 ticks from limit) (show 0 ≤ 1 + growth by constructive_linarith)
      have first := OrderedFieldFacts.mul_le_mul_of_nonneg_left now_le (OrderedFieldFacts.mul_nonneg growth_nonneg stay_go)
      have second := OrderedFieldFacts.mul_le_mul_of_nonneg_left now_le (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (show 0 ≤ 1 + growth by constructive_linarith) paths_nonneg) (OrderedFieldFacts.mul_nonneg go_go eachSize_nonneg))
      constructive_linarith

/-! ## 6. The average hand -/

/-- The average hand from the first cell to the second, times the square on the record. -/
def averageHand {paths : Nat} (record : Record R paths) : ComplexNumber R := ⟨alongEachOther record (handInto false record), overPages paths fun page => (record page).re * (handInto false record page).im - (record page).im * (handInto false record page).re⟩

/-- An even crowd is as near to a clock at rest as its number of paths allows: the square of the miss is one for each path. -/
theorem even_crowd_starts_near_clock_at_rest {marks : Marks R} {each : Int} {eachSize spread : R} (eachSize_nonneg : 0 ≤ eachSize) (each_small : (each : R) * marks.size * ((each : R) * marks.size) ≤ eachSize * eachSize) {hand : ComplexNumber R} (whole : ComplexNumber.squaredNorm hand = 1)
    {paths : Nat} (spread_nonneg : 0 ≤ spread) (spread_enough : (paths : R) ≤ spread * spread) : Within marks each (evenRecord hand : Record R paths) ⟨hand, 0⟩ spread spread (eachSize * spread) := by
  have enough := OrderedFieldFacts.mul_le_mul_of_nonneg_right spread_enough (squareOf_nonneg (evenRecord hand : Record R paths))
  have uneven : LengthAtMost (squareOf (evenRecord hand : Record R paths)) (weighUnevenness (evenRecord hand)) spread := ⟨spread_nonneg, by rw [squareOf_weighUnevenness_evenRecord whole]; exact enough⟩
  refine ⟨uneven, fun cell => ⟨spread_nonneg, ?_⟩, ?_, whole⟩
  · cases cell
    · exact OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_eq (squareOf_handInto_false_sub_evenRecord whole paths)) enough
    · exact OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_eq (squareOf_handInto_true_sub_evenRecord whole paths)) enough
  · refine (uneven.mul eachSize_nonneg (c := ⟨(each : R) * marks.size, 0⟩) (by show (each : R) * marks.size * ((each : R) * marks.size) + 0 * 0 ≤ _; constructive_linarith)).of_eq fun page => ?_
    show (⟨((each * unevenness page + 0 : Int) : R) * marks.size, 0⟩ : ComplexNumber R) * _ = ⟨(each : R) * marks.size, 0⟩ * (⟨((unevenness page : Int) : R), 0⟩ * _)
    rw [show each * unevenness page + 0 = each * unevenness page by constructive_ring, OrderedFieldFacts.intCast_mul, show (⟨(each : R) * (unevenness page : Int) * marks.size, 0⟩ : ComplexNumber R) = ⟨(each : R) * marks.size, 0⟩ * ⟨((unevenness page : Int) : R), 0⟩ from
      ComplexNumber.ext (by show (each : R) * (unevenness page : Int) * marks.size = (each : R) * marks.size * (unevenness page : Int) - 0 * 0; constructive_ring) (by show (0 : R) = (each : R) * marks.size * 0 + 0 * (unevenness page : Int); constructive_ring)]
    constructive_ring

/-- If the hands are near a clock's on the pages, the average hand is as near. Standard terms: the Cauchy–Schwarz inequality for complex numbers. -/
theorem average_hand_is_near_when_crowd_is_near {marks : Marks R} {each : Int} {paths : Nat} {record : Record R paths} (square_pos : 0 < squareOf record) {clock : Clock R} {uneven inHand inPace : R} (near : Within marks each record clock uneven inHand inPace) :
    ComplexNumber.squaredNorm (averageHand record - ⟨squareOf record * paths, 0⟩ * clock.hand) ≤ (squareOf record * inHand) * (squareOf record * inHand) := by
  have miss := (near.hand false).2
  let off : Record R paths := fun page => handInto false record page - ⟨(paths : R), 0⟩ * clock.hand * record page
  let z := averageHand record - ⟨squareOf record * paths, 0⟩ * clock.hand
  have along : alongEachOther (fun page => z * record page) off = ComplexNumber.squaredNorm z := by
    have real : z.re = alongEachOther record off := by
      show alongEachOther record (handInto false record) - (squareOf record * paths * clock.hand.re - 0 * clock.hand.im) = _
      unfold alongEachOther squareOf
      rw [show overPages paths (fun page => ComplexNumber.squaredNorm (record page)) * (paths : R) * clock.hand.re = (paths : R) * clock.hand.re * overPages paths (fun page => ComplexNumber.squaredNorm (record page)) by constructive_ring, ← overPages_mul]
      refine Eq.trans ?_ (overPages_congr (f := fun page => (record page).re * (handInto false record page).re + (record page).im * (handInto false record page).im + -1 * ((paths : R) * clock.hand.re * ComplexNumber.squaredNorm (record page))) fun page => ?_)
      · refine Eq.trans ?_ (overPages_sub paths _ _); constructive_ring
      · show _ + -1 * (_ * ((record page).re * (record page).re + (record page).im * (record page).im)) = (record page).re * ((handInto false record page).re - (((paths : R) * clock.hand.re - 0 * clock.hand.im) * (record page).re - ((paths : R) * clock.hand.im + 0 * clock.hand.re) * (record page).im)) + (record page).im * ((handInto false record page).im - (((paths : R) * clock.hand.re - 0 * clock.hand.im) * (record page).im + ((paths : R) * clock.hand.im + 0 * clock.hand.re) * (record page).re)); constructive_ring
    have side : z.im = overPages paths fun page => (record page).re * (off page).im - (record page).im * (off page).re := by
      show overPages paths (fun page => (record page).re * (handInto false record page).im - (record page).im * (handInto false record page).re) - (squareOf record * paths * clock.hand.im + 0 * clock.hand.re) = _
      unfold squareOf
      rw [show overPages paths (fun page => ComplexNumber.squaredNorm (record page)) * (paths : R) * clock.hand.im = (paths : R) * clock.hand.im * overPages paths (fun page => ComplexNumber.squaredNorm (record page)) by constructive_ring, ← overPages_mul]
      refine Eq.trans ?_ (overPages_congr (f := fun page => (record page).re * (handInto false record page).im - (record page).im * (handInto false record page).re + -1 * ((paths : R) * clock.hand.im * ComplexNumber.squaredNorm (record page))) fun page => ?_)
      · refine Eq.trans ?_ (overPages_sub paths _ _); constructive_ring
      · show _ + -1 * (_ * ((record page).re * (record page).re + (record page).im * (record page).im)) = (record page).re * ((handInto false record page).im - (((paths : R) * clock.hand.re - 0 * clock.hand.im) * (record page).im + ((paths : R) * clock.hand.im + 0 * clock.hand.re) * (record page).re)) - (record page).im * ((handInto false record page).re - (((paths : R) * clock.hand.re - 0 * clock.hand.im) * (record page).re - ((paths : R) * clock.hand.im + 0 * clock.hand.re) * (record page).im)); constructive_ring
    show _ = z.re * z.re + z.im * z.im
    rw [show z.re * z.re + z.im * z.im = z.re * alongEachOther record off + z.im * overPages paths (fun page => (record page).re * (off page).im - (record page).im * (off page).re) by rw [← real, ← side]]
    unfold alongEachOther
    rw [← overPages_mul, ← overPages_mul, ← overPages_add]
    refine overPages_congr fun page => ?_
    show (z.re * (record page).re - z.im * (record page).im) * (off page).re + (z.re * (record page).im + z.im * (record page).re) * (off page).im = _; constructive_ring
  have square := squareOf_nonneg fun page => ⟨squareOf record, 0⟩ * off page + ⟨-1, 0⟩ * (z * record page)
  rw [squareOf_add, squareOf_mul, show alongEachOther off (fun page => z * record page) = alongEachOther (fun page => z * record page) off from overPages_congr fun page => by constructive_ring, along] at square
  have scaled := OrderedFieldFacts.mul_le_mul_of_nonneg_left miss (OrderedFieldFacts.mul_self_nonneg (squareOf record))
  change squareOf record * squareOf record * squareOf off ≤ _ at scaled
  have both : squareOf record * ComplexNumber.squaredNorm z ≤ squareOf record * (squareOf record * inHand * (squareOf record * inHand)) := by constructive_linarith
  exact OrderedFieldFacts.le_of_mul_le_mul_right (by rwa [CommSemiring.mul_comm, CommSemiring.mul_comm _ (squareOf record)]) square_pos

/-- **A crowd near a clock keeps its direction.** Looked at along the clock's hand, the average hand is as long as the number of paths, less the miss. -/
theorem average_hand_along_clock_at_least_number_of_paths_less_miss {marks : Marks R} {each : Int} {paths : Nat} {record : Record R paths} {clock : Clock R} {uneven inHand inPace : R} (near : Within marks each record clock uneven inHand inPace) :
    squareOf record * (paths - inHand) ≤ alongEachOther (fun page => clock.hand * record page) (handInto false record) := by
  let off : Record R paths := fun page => handInto false record page - ⟨(paths : R), 0⟩ * clock.hand * record page
  have turned_back : LengthAtMost (squareOf record) (fun page => -clock.hand * record page) 1 :=
    ⟨by have h : (0 : R) < 1 := OrderedFieldFacts.zero_lt_one; constructive_linarith, OrderedFieldFacts.le_of_eq (by
      rw [squareOf_mul, show ComplexNumber.squaredNorm (-clock.hand) = ComplexNumber.squaredNorm clock.hand by show -clock.hand.re * -clock.hand.re + -clock.hand.im * -clock.hand.im = clock.hand.re * clock.hand.re + clock.hand.im * clock.hand.im; constructive_ring, near.hand_whole]; constructive_ring)⟩
  have short := alongEachOther_le turned_back (near.hand false)
  have split : alongEachOther (fun page => clock.hand * record page) (handInto false record) - paths * squareOf record = -alongEachOther (fun page => -clock.hand * record page) off := by
    unfold squareOf
    rw [← overPages_mul]
    refine (overPages_sub paths _ _).trans (Eq.trans (overPages_congr fun page => ?_) ((overPages_mul (-1) paths _).trans (by constructive_ring)))
    have unit := near.hand_whole
    change clock.hand.re * clock.hand.re + clock.hand.im * clock.hand.im = 1 at unit
    have same : (paths : R) * ComplexNumber.squaredNorm (record page) = paths * ((clock.hand.re * clock.hand.re + clock.hand.im * clock.hand.im) * ComplexNumber.squaredNorm (record page)) := by rw [unit]; constructive_ring
    rw [same]
    show (clock.hand.re * (record page).re - clock.hand.im * (record page).im) * (handInto false record page).re + (clock.hand.re * (record page).im + clock.hand.im * (record page).re) * (handInto false record page).im + -1 * (paths * ((clock.hand.re * clock.hand.re + clock.hand.im * clock.hand.im) * ((record page).re * (record page).re + (record page).im * (record page).im))) =
      -1 * ((-clock.hand.re * (record page).re - -clock.hand.im * (record page).im) * ((handInto false record page).re - (((paths : R) * clock.hand.re - 0 * clock.hand.im) * (record page).re - ((paths : R) * clock.hand.im + 0 * clock.hand.re) * (record page).im)) + (-clock.hand.re * (record page).im + -clock.hand.im * (record page).re) * ((handInto false record page).im - (((paths : R) * clock.hand.re - 0 * clock.hand.im) * (record page).im + ((paths : R) * clock.hand.im + 0 * clock.hand.re) * (record page).re)))
    constructive_ring
  change alongEachOther (fun page => -clock.hand * record page) off ≤ 1 * inHand * squareOf record at short
  constructive_linarith

omit [DecidableLE R] in
theorem squareOf_evenRecord_pos {hand : ComplexNumber R} (whole : ComplexNumber.squaredNorm hand = 1) : (paths : Nat) → 0 < squareOf (evenRecord hand : Record R paths)
  | 0 => by show 0 < (1 : R) * 1 + 0 * 0; have h : (0 : R) < 1 := OrderedFieldFacts.zero_lt_one; constructive_linarith
  | paths + 1 => by
    have known := squareOf_evenRecord_pos whole paths
    show 0 < squareOf (fun rest => 1 * evenRecord hand rest) + squareOf fun rest => hand * evenRecord hand rest
    rw [squareOf_mul, squareOf_mul, whole, show ComplexNumber.squaredNorm (1 : ComplexNumber R) = 1 by show (1 : R) * 1 + 0 * 0 = 1; constructive_ring]; constructive_linarith

/-- **The average hand of a crowd follows the clock net, within a limit.** Plain words: any number of paths start evenly in two cells, all with one hand. At each tick each path takes the same exchange, and then each two in a cell add one fixed turn. A clock starts with that hand, at rest, and ticks by the clock net's rule, with its pull worked out from the exchange, the turn for each two and the number of paths. Then after any number of ticks the average hand is within `handMiss` of the clock's, and `growth` times that is at most a small start and small amounts put together on the dial `growth`. -/
theorem average_hand_of_crowd_follows_clock_within_limit {marks : Marks R} {each : Int} {stay go eachSize : R} (weights : stay * stay + go * go = 1) (stay_nonneg : 0 ≤ stay) (go_nonneg : 0 ≤ go) (eachSize_nonneg : 0 ≤ eachSize) (each_small : (each : R) * marks.size * ((each : R) * marks.size) ≤ eachSize * eachSize)
    (paths : Nat) {spread : R} (spread_nonneg : 0 ≤ spread) (spread_enough : (paths : R) ≤ spread * spread) {hand : ComplexNumber R} (whole : ComplexNumber.squaredNorm hand = 1) {clock : Nat → Clock R} (starts : clock 0 = ⟨hand, 0⟩) {slip growth : R}
    (each_tick : ∀ ticks, ClockTicks marks (2 * (stay * go) * ((each : R) * marks.size) * paths) slip (clock ticks) (clock (ticks + 1)))
    (growth_nonneg : 0 ≤ growth) (growth_enough : 2 * (stay * go) * eachSize * paths * (1 + growth) ≤ growth * growth) (ticks : Nat) :
    ∃ handMiss, growth * handMiss ≤ limitOnMiss stay go eachSize slip growth spread (eachSize * spread) (spread + ticks * (2 * (stay * go) * paths)) paths ticks ∧
      let crowd : Record R paths := crowdAfter stay go (marks.turn each) (evenRecord hand) ticks
      ComplexNumber.squaredNorm (averageHand crowd - ⟨squareOf crowd * paths, 0⟩ * (clock ticks).hand) ≤ (squareOf crowd * handMiss) * (squareOf crowd * handMiss) := by
  have start : Within marks each (evenRecord hand : Record R paths) (clock 0) spread spread (eachSize * spread) := by rw [starts]; exact even_crowd_starts_near_clock_at_rest eachSize_nonneg each_small whole spread_nonneg spread_enough
  have ⟨handMiss, paceMiss, near, limit⟩ := misses_stay_within_limit_for_any_number_of_ticks weights stay_nonneg go_nonneg eachSize_nonneg each_small start each_tick growth_nonneg growth_enough ticks OrderedFieldFacts.le_refl
  refine ⟨handMiss, ?_, average_hand_is_near_when_crowd_is_near ?_ near⟩
  · have pace := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.natCast_nonneg (α := R) (a := paths)) near.pace.1
    constructive_linarith
  · rw [squareOf_crowdAfter weights]; exact squareOf_evenRecord_pos whole paths

end Follow

end TimePathsFollowClocks
