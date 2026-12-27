/-
  3.3.3.4.20 Two mirrors: the tick in every direction of space
  ============================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_4__swap-the-reads/3_3_3_4_20__two-mirrors/README.md, checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`, no real numbers, no choice. It adds no axiom.

  Any number of directions. A cell has one part for each set of directions (`Corner`). A mirror leaves a part or passes it to the set with one direction more or less, one cell along that direction.

  A. `mirror`: the mirror. `mirror_twice`: done twice it gives everything back. `mirrors_meet`: two mirrors in both orders, added up.
  B. `two_mirrors_tick`: one mirror inside the cells and one with steps make the tick of core result 2.11 in every direction.
  C. `mirror_turns`: on a finite world a mirror is a turn of the log's record. `odds_of_staying`, `odds_of_a_direction`.

  Known: the algebra of anticommuting flips (Clifford); staggered lattice fields. See the page's Known vs new.
-/
import CausalComposition.Topics.Lean_3_3_3_4_19__HandsOnALine

namespace TwoMirrors

open AnyNumberOfSteps EvenHere SquaresHere OnlyTheRecordCounts WhyOnlyTheRecord TheTickMixesArrows HandsOnALine

variable {K : Type} [Lean.Grind.CommRing K] {C : Type}

/-! ## A. The mirror -/

/-- The sets of directions, out of the first n: for each direction, in or out. The corners of a cube in n directions. -/
def Corner : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Corner n

/-- **The mirror.** Along direction n it passes a part on with weight s n: into the set, one step on; out of the set, one step back. What stays, stays with weight c, and with a minus for every direction in the set.
Formal: M(0) = c, and M(n + 1) = [[M(n), s·back], [s·next, −M(n)]]. -/
def mirror (c : K) (s : Nat → K) (o : Nat → Row C) : (n : Nat) → (Corner n → C → K) → Corner n → C → K
  | 0, ψ => fun p j => c * ψ p j
  | n + 1, ψ => fun (b, p) j => match b with
    | false => mirror c s o n (fun q => ψ (false, q)) p j + s n * ψ (true, p) ((o n).back j)
    | true => s n * ψ (false, p) ((o n).next j) - mirror c s o n (fun q => ψ (true, q)) p j

/-- The first n weights, squared and added to c². -/
def whole (c : K) (s : Nat → K) : Nat → K
  | 0 => c * c
  | n + 1 => whole c s n + s n * s n

/-- A mirror adds up: it takes a·ψ + b·φ to a times the one plus b times the other. -/
theorem mirror_adds (c : K) (s : Nat → K) (o : Nat → Row C) (a b : K) : ∀ n (ψ φ : Corner n → C → K) p j,
    mirror c s o n (fun q i => a * ψ q i + b * φ q i) p j = a * mirror c s o n ψ p j + b * mirror c s o n φ p j
  | 0, _, _, _, _ => by simp only [mirror]; constructive_ring
  | n + 1, ψ, φ, (false, p), j => by simp only [mirror]; rw [mirror_adds c s o a b n]; constructive_ring
  | n + 1, ψ, φ, (true, p), j => by simp only [mirror]; rw [mirror_adds c s o a b n]; constructive_ring

/-- Steps that can be taken in any order: g and every step of o. -/
def Trades (o : Nat → Row C) (n : Nat) (g : C → C) : Prop := ∀ i, i < n → ∀ j, g ((o i).next j) = (o i).next (g j) ∧ g ((o i).back j) = (o i).back (g j)

theorem Trades.fewer {o : Nat → Row C} {n : Nat} {g : C → C} (h : Trades o (n + 1) g) : Trades o n g := fun i hi => h i (Nat.lt_succ_of_lt hi)

/-- A step that trades places with the mirror's steps can be taken before or after it. -/
theorem mirror_moved (c : K) (s : Nat → K) (o : Nat → Row C) (g : C → C) : ∀ n, Trades o n g → ∀ (ψ : Corner n → C → K) p j,
    mirror c s o n (fun q i => ψ q (g i)) p j = mirror c s o n ψ p (g j)
  | 0, _, _, _, _ => rfl
  | n + 1, t, ψ, (false, p), j => by
    simp only [mirror]; rw [mirror_moved c s o g n (Trades.fewer t) (fun q => ψ (false, q)), (t n (Nat.lt_succ_self n) j).2]
  | n + 1, t, ψ, (true, p), j => by
    simp only [mirror]; rw [mirror_moved c s o g n (Trades.fewer t) (fun q => ψ (true, q)), (t n (Nat.lt_succ_self n) j).1]

/-- Space whose first n directions can be walked in any order. -/
def Space (o : Nat → Row C) (n : Nat) : Prop := ∀ k, k < n → Trades o n (o k).next ∧ Trades o n (o k).back

theorem Space.fewer {o : Nat → Row C} {n : Nat} (h : Space o (n + 1)) : Space o n := fun k hk => ⟨(h k (Nat.lt_succ_of_lt hk)).1.fewer, (h k (Nat.lt_succ_of_lt hk)).2.fewer⟩

/-- **A mirror done twice gives everything back.**
Plain words: what stays comes back with weight c². What was passed on along a direction comes back with that direction's weight squared. What was passed on along two directions comes back twice, once with a plus and once with a minus, and is gone.
Formal: M·M = c² + s₀² + s₁² + …, for any number of directions. -/
theorem mirror_twice (c : K) (s : Nat → K) (o : Nat → Row C) : ∀ n, Space o n → ∀ (ψ : Corner n → C → K) p j,
    mirror c s o n (mirror c s o n ψ) p j = whole c s n * ψ p j
  | 0, _, ψ, p, j => by simp only [mirror, whole]; constructive_ring
  | n + 1, h, ψ, (false, p), j => by
    have there := (h n (Nat.lt_succ_self n)).2.fewer
    show mirror c s o n (fun q i => mirror c s o n (fun r => ψ (false, r)) q i + s n * ψ (true, q) ((o n).back i)) p j + s n * (s n * ψ (false, p) ((o n).next ((o n).back j)) - mirror c s o n (fun r => ψ (true, r)) p ((o n).back j)) = _
    have e := mirror_adds c s o 1 (s n) n (mirror c s o n fun r => ψ (false, r)) (fun q i => ψ (true, q) ((o n).back i)) p j
    simp only [Lean.Grind.Semiring.one_mul] at e
    rw [e, mirror_twice c s o n h.fewer, mirror_moved c s o (o n).back n there (fun q => ψ (true, q)), (o n).home]
    simp only [whole]; constructive_ring
  | n + 1, h, ψ, (true, p), j => by
    have there := (h n (Nat.lt_succ_self n)).1.fewer
    show s n * (mirror c s o n (fun r => ψ (false, r)) p ((o n).next j) + s n * ψ (true, p) ((o n).back ((o n).next j))) - mirror c s o n (fun q i => s n * ψ (false, q) ((o n).next i) - mirror c s o n (fun r => ψ (true, r)) q i) p j = _
    have e := mirror_adds c s o (s n) (-1) n (fun q i => ψ (false, q) ((o n).next i)) (mirror c s o n fun r => ψ (true, r)) p j
    rw [show (fun q i => s n * ψ (false, q) ((o n).next i) - mirror c s o n (fun r => ψ (true, r)) q i) = fun q i => s n * ψ (false, q) ((o n).next i) + -1 * mirror c s o n (fun r => ψ (true, r)) q i from funext fun q => funext fun i => by constructive_ring,
      e, mirror_twice c s o n h.fewer, mirror_moved c s o (o n).next n there (fun q => ψ (false, q)), (o n).there]
    simp only [whole]; constructive_ring

/-! ## B. Two mirrors make the tick -/

/-- No steps at all: every cell is its own next one. The mirror inside the cells. -/
def stay (C : Type) : Nat → Row C := fun _ => ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- What a cell and its neighbours along the first n directions add up to, each direction with its weight squared, the cell itself with c², all twice over. -/
def spread (c : K) (s : Nat → K) (o : Nat → Row C) : Nat → (C → K) → C → K
  | 0, f => fun j => 2 * (c * c) * f j
  | n + 1, f => fun j => spread c s o n f j + s n * s n * (f ((o n).next j) + f ((o n).back j))

/-- What the neighbours are ahead, along all the first n directions, each with its weight squared. -/
def pulls (s : Nat → K) (o : Nat → Row C) : Nat → (C → K) → C → K
  | 0, _ => fun _ => 0
  | n + 1, f => fun j => pulls s o n f j + s n * s n * ((f ((o n).back j) - f j) + (f ((o n).next j) - f j))

theorem spread_is_pull (c : K) (s : Nat → K) (o : Nat → Row C) (f : C → K) (j : C) : ∀ n, spread c s o n f j = 2 * whole c s n * f j + pulls s o n f j
  | 0 => by simp only [spread, whole, pulls]; constructive_ring
  | n + 1 => by simp only [spread, whole, pulls]; rw [spread_is_pull c s o f j n]; constructive_ring

/-- **Two mirrors meet.** The mirror with steps and the mirror inside the cells, one after the other in both orders and added up, give what each cell and its neighbours add up to. All that was passed on along two different directions cancels.
Formal: M·I + I·M = 2c² + Σ sᵢ²·(nextᵢ + backᵢ). -/
theorem mirrors_meet (c : K) (s : Nat → K) (o : Nat → Row C) : ∀ n (ψ : Corner n → C → K) p j,
    mirror c s o n (mirror c s (stay C) n ψ) p j + mirror c s (stay C) n (mirror c s o n ψ) p j = spread c s o n (ψ p) j
  | 0, ψ, p, j => by simp only [mirror, spread]; constructive_ring
  | n + 1, ψ, (false, p), j => by
    have moved := mirror_moved c s (stay C) (o n).back n (fun _ _ _ => ⟨rfl, rfl⟩) (fun q => ψ (true, q)) p j
    have e₁ := mirror_adds c s o 1 (s n) n (mirror c s (stay C) n fun r => ψ (false, r)) (fun q => ψ (true, q)) p j
    have e₂ := mirror_adds c s (stay C) 1 (s n) n (mirror c s o n fun r => ψ (false, r)) (fun q i => ψ (true, q) ((o n).back i)) p j
    simp only [Lean.Grind.Semiring.one_mul] at e₁ e₂
    show (mirror c s o n (fun q i => mirror c s (stay C) n (fun r => ψ (false, r)) q i + s n * ψ (true, q) i) p j + s n * (s n * ψ (false, p) ((o n).back j) - mirror c s (stay C) n (fun r => ψ (true, r)) p ((o n).back j))) +
      (mirror c s (stay C) n (fun q i => mirror c s o n (fun r => ψ (false, r)) q i + s n * ψ (true, q) ((o n).back i)) p j + s n * (s n * ψ (false, p) ((o n).next j) - mirror c s o n (fun r => ψ (true, r)) p j)) = _
    rw [e₁, e₂, moved]; simp only [spread]; rw [← mirrors_meet c s o n (fun r => ψ (false, r)) p j]; constructive_ring
  | n + 1, ψ, (true, p), j => by
    have moved := mirror_moved c s (stay C) (o n).next n (fun _ _ _ => ⟨rfl, rfl⟩) (fun q => ψ (false, q)) p j
    have e₁ := mirror_adds c s o (s n) (-1) n (fun q => ψ (false, q)) (mirror c s (stay C) n fun r => ψ (true, r)) p j
    have e₂ := mirror_adds c s (stay C) (s n) (-1) n (fun q i => ψ (false, q) ((o n).next i)) (mirror c s o n fun r => ψ (true, r)) p j
    have minus : ∀ x y : K, x - y = x + -1 * y := fun x y => by constructive_ring
    show (s n * (mirror c s (stay C) n (fun r => ψ (false, r)) p ((o n).next j) + s n * ψ (true, p) ((o n).next j)) - mirror c s o n (fun q i => s n * ψ (false, q) i - mirror c s (stay C) n (fun r => ψ (true, r)) q i) p j) +
      (s n * (mirror c s o n (fun r => ψ (false, r)) p j + s n * ψ (true, p) ((o n).back j)) - mirror c s (stay C) n (fun q i => s n * ψ (false, q) ((o n).next i) - mirror c s o n (fun r => ψ (true, r)) q i) p j) = _
    simp only [minus] at e₁ e₂ ⊢
    rw [e₁, e₂, moved]; simp only [spread]; rw [← mirrors_meet c s o n (fun r => ψ (true, r)) p j]; constructive_ring

/-- The mirror with steps passes over what neighbours add up to. -/
theorem mirror_spread (c : K) (s : Nat → K) (o : Nat → Row C) {n : Nat} (h : Space o n) (ψ : Corner n → C → K) (p : Corner n) : ∀ m, m ≤ n → ∀ j,
    mirror c s o n (fun q i => spread c s o m (ψ q) i) p j = spread c s o m (mirror c s o n ψ p) j
  | 0, _, j => by
    have := mirror_adds c s o (2 * (c * c)) 0 n ψ ψ p j
    simp only [spread]
    rw [show (fun q i => 2 * (c * c) * ψ q i) = fun q i => 2 * (c * c) * ψ q i + 0 * ψ q i from funext fun q => funext fun i => by constructive_ring, this]; constructive_ring
  | m + 1, hm, j => by
    have t := h m hm
    simp only [spread]
    have e := mirror_adds c s o 1 (s m * s m) n (fun q i => spread c s o m (ψ q) i) (fun q i => 1 * ψ q ((o m).next i) + 1 * ψ q ((o m).back i)) p j
    rw [mirror_adds c s o 1 1 n (fun q i => ψ q ((o m).next i)) (fun q i => ψ q ((o m).back i)), mirror_moved c s o _ n t.1, mirror_moved c s o _ n t.2, mirror_spread c s o h ψ p m (Nat.le_of_succ_le hm)] at e
    simp only [Lean.Grind.Semiring.one_mul] at e
    exact e

/-- One tick: the mirror inside the cells, then the mirror with steps. -/
def tick (c : K) (s : Nat → K) (o : Nat → Row C) (n : Nat) (ψ : Corner n → C → K) : Corner n → C → K := mirror c s o n (mirror c s (stay C) n ψ)

/-- **Two mirrors make the tick, in any number of directions.**
Plain words: do the mirror inside the cells and then the mirror with steps. Every one of a cell's parts then moves by the clock's own tick: twice its value now, less its value before, plus the pulls of the neighbours along every direction.
Shape: two mirrors make a turn. The angle between them is how far the hand goes round.
Formal: with N = c² + Σ sᵢ², each tick growing all parts by N: ψ″ = 2N·ψ′ + Σ sᵢ²·((backᵢ ψ′ − ψ′) + (nextᵢ ψ′ − ψ′)) − N²·ψ. So the strength along direction i is sᵢ²/N. -/
theorem two_mirrors_tick (c : K) (s : Nat → K) (o : Nat → Row C) (n : Nat) (h : Space o n) (ψ : Corner n → C → K) (p : Corner n) (j : C) :
    tick c s o n (tick c s o n ψ) p j = 2 * whole c s n * tick c s o n ψ p j + pulls s o n (tick c s o n ψ p) j - whole c s n * whole c s n * ψ p j := by
  let N := whole c s n
  let φ := mirror c s (stay C) n ψ
  have still : Space (stay C) n := fun _ _ => ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  have inside : mirror c s (stay C) n (mirror c s o n φ) = fun q i => 1 * spread c s o n (φ q) i + -N * mirror c s o n ψ q i := funext fun q => funext fun i => by
    have twice : mirror c s (stay C) n φ = fun r k => N * ψ r k + 0 * ψ r k := funext fun r => funext fun k => (mirror_twice c s (stay C) n still ψ r k).trans (by constructive_ring)
    have := mirrors_meet c s o n φ q i
    rw [twice, mirror_adds] at this
    rw [← this]; constructive_ring
  show mirror c s o n (mirror c s (stay C) n (mirror c s o n φ)) p j = _
  rw [inside, mirror_adds, mirror_spread c s o h φ p n (Nat.le_refl n), mirror_twice c s o n h, spread_is_pull]
  show _ = 2 * N * mirror c s o n φ p j + pulls s o n (mirror c s o n φ p) j - N * N * ψ p j
  constructive_ring

/-- **It reaches one cell.** What a cell's parts become in one tick hangs only on the cell itself and its neighbours along the directions, one step away. -/
theorem mirror_reaches_one (c : K) (s : Nat → K) (o : Nat → Row C) : ∀ n (ψ φ : Corner n → C → K) (j : C), (∀ q, ψ q j = φ q j) → (∀ i, i < n → ∀ q, ψ q ((o i).next j) = φ q ((o i).next j) ∧ ψ q ((o i).back j) = φ q ((o i).back j)) → ∀ p, mirror c s o n ψ p j = mirror c s o n φ p j
  | 0, _, _, _, here, _, p => congrArg (c * ·) (here p)
  | n + 1, ψ, φ, j, here, near, (false, p) => by
    simp only [mirror]
    rw [mirror_reaches_one c s o n _ (fun q => φ (false, q)) j (fun q => here _) (fun i hi q => near i (Nat.lt_succ_of_lt hi) _), show ψ (true, p) _ = φ (true, p) _ from (near n (Nat.lt_succ_self n) (true, p)).2]
  | n + 1, ψ, φ, j, here, near, (true, p) => by
    simp only [mirror]
    rw [mirror_reaches_one c s o n _ (fun q => φ (true, q)) j (fun q => here _) (fun i hi q => near i (Nat.lt_succ_of_lt hi) _), show ψ (false, p) _ = φ (false, p) _ from (near n (Nat.lt_succ_self n) (false, p)).1]

/-! ## C. The mirror as a turn of the log -/

section Log
variable [Entries C] [DecidableEq C]

instance cornerSame : ∀ n, DecidableEq (Corner n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => have := cornerSame n; inferInstanceAs (DecidableEq (Bool × Corner n))

instance cornerEntries : ∀ n, Entries (Corner n)
  | 0 => ⟨[()], by decide, fun _ => List.mem_cons_self ..⟩
  | n + 1 => have := cornerEntries n; inferInstanceAs (Entries (Bool × Corner n))

/-- One arrow at the corner q of the cell i. -/
def only {n : Nat} (q : Corner n) (i : C) : Corner n → C → Int := fun p j => unit q p * unit i j

/-- The mirror's table: how much of the arrow at y goes to x. -/
def mirrorTable (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) : Tab (Corner n × C) (Corner n × C) := fun x y => mirror c s o n (only y.1 y.2) x.1 x.2

omit [Entries C] in
/-- **The mirror is even-handed:** as much goes from y to x as from x to y. -/
theorem mirror_even (c : Int) (s : Nat → Int) (o : Nat → Row C) : ∀ n (p q : Corner n) (j i : C), mirror c s o n (only q i) p j = mirror c s o n (only p j) q i
  | 0, _, _, j, i => by show c * (unit _ _ * unit i j) = c * (unit _ _ * unit j i); rw [unit_comm i j, unit_comm (_ : Corner 0)]
  | n + 1, (a, p), (b, q), j, i => by
    have split : ∀ (a b : Bool) (q : Corner n) (i : C), (fun r k => only (n := n + 1) (b, q) i (a, r) k) = fun r k => unit b a * only q i r k + 0 * only q i r k := fun a b q i => funext fun r => funext fun k => by
      show unit (b, q) (a, r) * unit i k = _; rw [← unit_pair b q (a, r)]; show unit b a * unit q r * unit i k = unit b a * (unit q r * unit i k) + 0 * _; constructive_ring
    have moved : unit i ((o n).back j) = unit j ((o n).next i) := by
      unfold unit; by_cases e : (o n).back j = i
      · rw [ite_eq_left e, ite_eq_left (by rw [← e, (o n).home])]
      · rw [ite_eq_right e, ite_eq_right fun k => e (by rw [← k, (o n).there])]
    have moved' : unit i ((o n).next j) = unit j ((o n).back i) := by
      unfold unit; by_cases e : (o n).next j = i
      · rw [ite_eq_left e, ite_eq_left (by rw [← e, (o n).there])]
      · rw [ite_eq_right e, ite_eq_right fun k => e (by rw [← k, (o n).home])]
    have single : ∀ (a b : Bool) (p q : Corner n) (j i : C), only (n := n + 1) (b, q) i (a, p) j = unit b a * unit q p * unit i j := fun a b p q j i => by rw [show unit b a * unit q p = _ from unit_pair b q (a, p)]; rfl
    cases a <;> cases b <;> simp only [mirror, split, mirror_adds, single]
    · rw [mirror_even c s o n p q j i, show unit false true = 0 from rfl, show unit false false = 1 from rfl]; constructive_ring
    · rw [moved, unit_comm q p]; simp only [show unit true false = 0 from rfl, show unit false true = 0 from rfl, show unit true true = 1 from rfl, show unit false false = 1 from rfl]; constructive_ring
    · rw [moved', unit_comm q p]; simp only [show unit true false = 0 from rfl, show unit false true = 0 from rfl, show unit true true = 1 from rfl, show unit false false = 1 from rfl]; constructive_ring
    · rw [mirror_even c s o n p q j i, show unit true false = 0 from rfl, show unit true true = 1 from rfl]; constructive_ring

omit [Entries C] [DecidableEq C] in
/-- A mirror takes a sum to the sum. -/
theorem mirror_total {Y : Type} [Entries Y] (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (v : Y → Int) (f : Y → Corner n → C → Int) (p : Corner n) (j : C) :
    mirror c s o n (fun q i => total fun y => v y * f y q i) p j = total fun y => v y * mirror c s o n (f y) p j := by
  unfold total
  induction (Entries.list : List Y) with
  | nil =>
    have := mirror_adds c s o 0 0 n (fun _ _ => 0) (fun _ _ => 0) p j
    simp only [Int.zero_mul, Int.add_zero] at this; exact this
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := mirror_adds c s o (v y) 1 n (f y) (fun q i => (l.map fun y => v y * f y q i).sum) p j
    simp only [Int.one_mul] at this; rw [this, ih]

/-- **The table does what the mirror does,** on any arrows. -/
theorem table_is_mirror (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (v : Corner n × C → Int) (x : Corner n × C) :
    (total fun y => mirrorTable c s o n x y * v y) = mirror c s o n (fun q i => v (q, i)) x.1 x.2 := by
  refine (total_congr fun y => Int.mul_comm _ _).trans ((mirror_total c s o n v (fun y => only y.1 y.2) x.1 x.2).symm.trans ?_)
  refine congrArg (fun f => mirror c s o n f x.1 x.2) (funext fun q => funext fun i => ?_)
  refine (total_congr fun y => ?_).trans (total_unit v (q, i))
  show v y * (unit y.1 q * unit y.2 i) = _
  rw [unit_pair y.1 y.2 (q, i), unit_comm]

/-- **On a finite world a mirror is a turn,** with scale c² + Σ sᵢ², for any number of directions. -/
theorem mirror_turns (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (h : Space o n) (some : 0 < whole c s n) : Turn (mirrorTable c s o n) (whole c s n) := by
  have even : transpose (mirrorTable c s o n) = mirrorTable c s o n := funext fun x => funext fun y => mirror_even c s o n y.1 x.1 y.2 x.2
  have twice : times (mirrorTable c s o n) (mirrorTable c s o n) = scaled (whole c s n) still := funext fun x => funext fun z => by
    refine (table_is_mirror c s o n (fun y => mirrorTable c s o n y z) x).trans ((mirror_twice c s o n h (only z.1 z.2) x.1 x.2).trans ?_)
    show _ * (unit z.1 x.1 * unit z.2 x.2) = _ * unit z x
    rw [unit_pair z.1 z.2 x]
  exact ⟨some, by rw [even]; exact twice, by rw [even]; exact twice⟩

/-- A path in a finite world: a set of directions and a cell. -/
abbrev Placed (C : Type) [Entries C] [DecidableEq C] (n : Nat) : World := ⟨Corner n × C⟩

omit [Entries C] [DecidableEq C] in
theorem still_space (n : Nat) : Space (stay C) n := fun _ _ => ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- A thing that stood at the cell j with the set p, after one tick. -/
def ticked (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (h : Space o n) (some : 0 < whole c s n) (p : Corner n) (j : C) : Log (Placed C n) :=
  .turn (.turn (.rest (p, j)) _ _ (mirror_turns c s (stay C) n (still_space n) some)) _ _ (mirror_turns c s o n h some)

omit [Entries C] [DecidableEq C] in
/-- With nothing at the neighbours, what is at a cell afterwards is c times what was there, up to a sign. -/
theorem stay_square (c : Int) (s : Nat → Int) (o : Nat → Row C) : ∀ n (ψ : Corner n → C → Int) (j : C), (∀ i, i < n → ∀ q, ψ q ((o i).next j) = 0 ∧ ψ q ((o i).back j) = 0) → ∀ p,
    mirror c s o n ψ p j * mirror c s o n ψ p j = c * c * (ψ p j * ψ p j)
  | 0, ψ, j, _, p => by simp only [mirror]; constructive_ring
  | n + 1, ψ, j, empty, (false, p) => by
    have low := stay_square c s o n (fun q => ψ (false, q)) j (fun i hi q => empty i (Nat.lt_succ_of_lt hi) _) p
    simp only [mirror]
    rw [show ψ (true, p) _ = 0 from (empty n (Nat.lt_succ_self n) (true, p)).2, Int.mul_zero, Int.add_zero]; exact low
  | n + 1, ψ, j, empty, (true, p) => by
    have low := stay_square c s o n (fun q => ψ (true, q)) j (fun i hi q => empty i (Nat.lt_succ_of_lt hi) _) p
    simp only [mirror]
    rw [show ψ (false, p) _ = 0 from (empty n (Nat.lt_succ_self n) (false, p)).1, Int.mul_zero, Int.zero_sub, Int.neg_mul_neg]; exact low

omit [Entries C] [DecidableEq C] in
/-- Nothing at a cell and nothing beside it: nothing there after a mirror. -/
theorem mirror_none (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (ψ : Corner n → C → Int) (k : C) (here : ∀ q, ψ q k = 0) (near : ∀ i, i < n → ∀ q, ψ q ((o i).next k) = 0 ∧ ψ q ((o i).back k) = 0) (p : Corner n) : mirror c s o n ψ p k = 0 := by
  refine (mirror_reaches_one c s o n ψ (fun _ _ => 0) k here near p).trans ?_
  have := mirror_adds c s o 0 0 n (fun _ _ => 0) (fun _ _ => 0) p k
  simp only [Int.zero_mul, Int.add_zero] at this; exact this

/-- The cell k lies beside j along the direction i and along no other of the first n. -/
def BesideOnly (o : Nat → Row C) (n i : Nat) (j k : C) : Prop := k ≠ j ∧ ∀ m, m < n → m ≠ i → (o m).next k ≠ j ∧ (o m).back k ≠ j

theorem total_corner {n : Nat} (f : Corner (n + 1) → Int) : total f = (total fun p : Corner n => f (false, p)) + total fun p : Corner n => f (true, p) := (total_pair (A := Bool) (B := Corner n) f).trans (by
  show total _ + (total _ + 0) = _; rw [Int.add_zero])

omit [Entries C] [DecidableEq C] in
/-- With all of a path's arrow at one cell, the squares found one step along a direction, either way, are that direction's weight squared times what there was. -/
theorem leave_squares (c : Int) (s : Nat → Int) (o : Nat → Row C) (i : Nat) (j : C) (two : (o i).next ((o i).next j) ≠ j) : ∀ n (ψ : Corner n → C → Int), i < n → (∀ q k, k ≠ j → ψ q k = 0) → BesideOnly o n i j ((o i).next j) → BesideOnly o n i j ((o i).back j) →
    (total fun p => mirror c s o n ψ p ((o i).next j) * mirror c s o n ψ p ((o i).next j)) + (total fun p => mirror c s o n ψ p ((o i).back j) * mirror c s o n ψ p ((o i).back j)) = s i * s i * total fun p => ψ p j * ψ p j
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero i)
  | n + 1, ψ, hi, only_j, after, before => by
    have two' : (o i).back ((o i).back j) ≠ j := fun e => two (by have := congrArg (fun k => (o i).next ((o i).next k)) e; simp only [(o i).home] at this; exact this.symm)
    rw [total_corner, total_corner, total_corner]
    by_cases e : i = n
    · subst e
      have none : ∀ (b : Bool) k, BesideOnly o (i + 1) i j k → ∀ p, mirror c s o i (fun q => ψ (b, q)) p k = 0 := fun b k far p =>
        mirror_none c s o i _ k (fun q => only_j _ _ far.1) (fun m hm q => ⟨only_j _ _ (far.2 m (Nat.lt_succ_of_lt hm) (Nat.ne_of_lt hm)).1, only_j _ _ (far.2 m (Nat.lt_succ_of_lt hm) (Nat.ne_of_lt hm)).2⟩) p
      have e₁ : ∀ p, mirror c s o (i + 1) ψ (false, p) ((o i).next j) = s i * ψ (true, p) j := fun p => by simp only [mirror]; rw [none false _ after p, Int.zero_add]; exact congrArg (fun k => s i * ψ (true, p) k) ((o i).there j)
      have e₂ : ∀ p, mirror c s o (i + 1) ψ (true, p) ((o i).next j) = 0 := fun p => by simp only [mirror]; rw [none true _ after p, show ψ (false, p) _ = 0 from only_j _ _ two, Int.mul_zero]; rfl
      have e₃ : ∀ p, mirror c s o (i + 1) ψ (false, p) ((o i).back j) = 0 := fun p => by simp only [mirror]; rw [none false _ before p, show ψ (true, p) _ = 0 from only_j _ _ two', Int.mul_zero]; rfl
      have e₄ : ∀ p, mirror c s o (i + 1) ψ (true, p) ((o i).back j) = s i * ψ (false, p) j := fun p => by simp only [mirror]; rw [none true _ before p, Int.sub_zero]; exact congrArg (fun k => s i * ψ (false, p) k) ((o i).home j)
      have nought : (total fun _ : Corner i => (0 : Int) * 0) = 0 := (total_times 0 fun _ => 0).trans (Int.zero_mul _)
      have pull : ∀ b : Bool, (total fun p : Corner i => s i * ψ (b, p) j * (s i * ψ (b, p) j)) = s i * s i * total fun p : Corner i => ψ (b, p) j * ψ (b, p) j := fun b => (total_congr fun p => by constructive_ring).trans (total_times (s i * s i) _)
      simp only [e₁, e₂, e₃, e₄, nought, pull]; constructive_ring
    · have low : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) e
      have fewer : ∀ k, BesideOnly o (n + 1) i j k → BesideOnly o n i j k := fun k h => ⟨h.1, fun m hm => h.2 m (Nat.lt_succ_of_lt hm)⟩
      have part := fun b : Bool => leave_squares c s o i j two n (fun q => ψ (b, q)) low (fun q k => only_j _ k) (fewer _ after) (fewer _ before)
      have f : ∀ k, BesideOnly o (n + 1) i j k → ∀ p, mirror c s o (n + 1) ψ (false, p) k = mirror c s o n (fun q => ψ (false, q)) p k := fun k h p => by
        simp only [mirror]; rw [show ψ (true, p) _ = 0 from only_j _ _ (h.2 n (Nat.lt_succ_self n) fun x => e x.symm).2, Int.mul_zero, Int.add_zero]
      have t : ∀ k, BesideOnly o (n + 1) i j k → ∀ p, mirror c s o (n + 1) ψ (true, p) k * mirror c s o (n + 1) ψ (true, p) k = mirror c s o n (fun q => ψ (true, q)) p k * mirror c s o n (fun q => ψ (true, q)) p k := fun k h p => by
        simp only [mirror]; rw [show ψ (false, p) _ = 0 from only_j _ _ (h.2 n (Nat.lt_succ_self n) fun x => e x.symm).1, Int.mul_zero, Int.zero_sub, Int.neg_mul_neg]
      simp only [f _ after, f _ before, t _ after, t _ before]
      rw [Int.mul_add, ← part false, ← part true]; constructive_ring

/-- What a path's arrows are after the first mirror. -/
def inside (c : Int) (s : Nat → Int) (n : Nat) (p : Corner n) (j : C) : Corner n → C → Int := mirror c s (stay C) n (only p j)

omit [Entries C] in
/-- The first mirror takes nothing out of the cell. -/
theorem inside_only (c : Int) (s : Nat → Int) (n : Nat) (p : Corner n) (j : C) (q : Corner n) (i : C) (e : i ≠ j) : inside c s n p j q i = 0 :=
  have gone : ∀ r, only p j r i = 0 := fun r => by show unit p r * unit j i = 0; rw [show unit j i = 0 from ite_eq_right e, Int.mul_zero]
  mirror_none c s (stay C) n _ i gone (fun _ _ r => ⟨gone r, gone r⟩) q

theorem inside_all (c : Int) (s : Nat → Int) (n : Nat) (some : 0 < whole c s n) (p : Corner n) (j : C) : (total fun q => inside c s n p j q j * inside c s n p j q j) = whole c s n := by
  have col := congrFun (congrFun (mirror_turns c s (stay C) n (still_space n) some).columns (p, j)) (p, j)
  rw [show scaled (whole c s n) still (p, j) (p, j) = whole c s n from (congrArg (_ * ·) (ite_eq_left rfl)).trans (Int.mul_one _)] at col
  rw [← col]
  refine ((total_pair _).trans (total_congr fun q => (total_congr fun i => ?_).trans (total_unit (fun i => inside c s n p j q i * inside c s n p j q i) j))).symm
  show inside c s n p j q i * inside c s n p j q i = _
  by_cases e : i = j
  · rw [show unit j i = 1 from ite_eq_left e, Int.mul_one]
  · rw [inside_only c s n p j q i e, Int.zero_mul, Int.zero_mul]

/-- **Reading off where a thing is.** For any set of cells: if the squares there add up to w times N, it is found there in w out of N runs. -/
theorem odds_among (sh : LocalShares Moves.Fraction) (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (h : Space o n) (some : 0 < whole c s n) (p : Corner n) (j : C) (look : C → Bool) (w : Int)
    (counts : (total fun q => total fun i => if look i = true then mirror c s o n (inside c s n p j) q i * mirror c s o n (inside c s n p j) q i else 0) = w * whole c s n) :
    ((whole c s n : Int) : Moves.Fraction) * sh.share ((ticked c s o n h some p j).read ⟨Bool⟩ (fun x => look x.2) true) = (w : Moves.Fraction) := by
  have first : ∀ x : Corner n × C, (Log.turn (X := Placed C n) (.rest (p, j)) _ _ (mirror_turns c s (stay C) n (still_space n) some)).record x = inside c s n p j x.1 x.2 := fun x => total_unit _ _
  have second : ∀ x, (ticked c s o n h some p j).record x = mirror c s o n (inside c s n p j) x.1 x.2 := fun x =>
    Eq.trans (total_congr fun y => congrArg (_ * ·) (first y)) (table_is_mirror c s o n (fun y => inside c s n p j y.1 y.2) x)
  refine share_out_of sh _ some (congrArg (whole c s n * ·) (Int.mul_one _)) ?_
  refine (total_pair _).trans ((total_congr fun q => total_congr fun i => ?_).trans (counts.trans (Int.mul_comm _ _)))
  show (if look i = true then _ else 0) * (if look i = true then _ else 0) = _
  by_cases e : look i = true
  · rw [ite_eq_left e, ite_eq_left e, second]
  · rw [ite_eq_right e, ite_eq_right e, Int.zero_mul]

/-- **The thing on a path stays with the odds left over.**
Plain words: one tick after it stood at a cell, the thing that follows the path is found there in c² out of N runs.
Formal: in a world where a step leads to another cell, N · share(found at j) = c², with N = c² + Σ sᵢ². -/
theorem odds_of_staying (sh : LocalShares Moves.Fraction) (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (h : Space o n) (some : 0 < whole c s n) (p : Corner n) (j : C)
    (apart : ∀ i, i < n → (o i).next j ≠ j ∧ (o i).back j ≠ j) :
    ((whole c s n : Int) : Moves.Fraction) * sh.share ((ticked c s o n h some p j).read ⟨Bool⟩ (fun x => decide (x.2 = j)) true) = ((c * c : Int) : Moves.Fraction) := by
  refine odds_among sh c s o n h some p j (fun i => decide (i = j)) (c * c) ?_
  refine (total_congr fun q => (total_congr fun i => ?_).trans (total_unit (fun i => mirror c s o n (inside c s n p j) q i * mirror c s o n (inside c s n p j) q i) j)).trans
    ((total_congr fun q => stay_square c s o n (inside c s n p j) j (fun i hi r => ⟨inside_only c s n p j r _ (apart i hi).1, inside_only c s n p j r _ (apart i hi).2⟩) q).trans ((total_times _ _).trans (by rw [inside_all c s n some])))
  by_cases e : i = j
  · rw [ite_eq_left (decide_eq_true e), show unit j i = 1 from ite_eq_left e, Int.mul_one]
  · rw [ite_eq_right fun k => e (of_decide_eq_true k), show unit j i = 0 from ite_eq_right e, Int.mul_zero]

/-- **The thing on a path moves along a direction with that direction's strength.**
Plain words: one tick after it stood at a cell, the thing that follows the path is found one step along the direction i, one way or the other, in sᵢ² out of N runs.
Formal: N · share(found at nextᵢ j or backᵢ j) = sᵢ², where those two cells lie beside j along i only and two steps don't lead back. -/
theorem odds_of_a_direction (sh : LocalShares Moves.Fraction) (c : Int) (s : Nat → Int) (o : Nat → Row C) (n : Nat) (h : Space o n) (some : 0 < whole c s n) (p : Corner n) (j : C) (i : Nat) (hi : i < n)
    (two : (o i).next ((o i).next j) ≠ j) (after : BesideOnly o n i j ((o i).next j)) (before : BesideOnly o n i j ((o i).back j)) :
    ((whole c s n : Int) : Moves.Fraction) * sh.share ((ticked c s o n h some p j).read ⟨Bool⟩ (fun x => decide (x.2 = (o i).next j) || decide (x.2 = (o i).back j)) true) = ((s i * s i : Int) : Moves.Fraction) := by
  refine odds_among sh c s o n h some p j (fun k => decide (k = (o i).next j) || decide (k = (o i).back j)) (s i * s i) ?_
  have ne : (o i).next j ≠ (o i).back j := fun e => two (by rw [e, (o i).home])
  let f := fun q k => mirror c s o n (inside c s n p j) q k * mirror c s o n (inside c s n p j) q k
  refine (total_congr fun q => (total_congr fun k => ?_).trans ((total_add (fun k => f q k * unit ((o i).next j) k) (fun k => f q k * unit ((o i).back j) k)).trans (congr (congrArg (· + ·) (total_unit (f q) _)) (total_unit (f q) _)))).trans
    ((total_add _ _).trans ((leave_squares c s o i j two n (inside c s n p j) hi (fun q k => inside_only c s n p j q k) after before).trans (by rw [inside_all c s n some])))
  by_cases e : k = (o i).next j
  · rw [ite_eq_left (by rw [decide_eq_true e]; rfl), show unit ((o i).next j) k = 1 from ite_eq_left e, show unit ((o i).back j) k = 0 from ite_eq_right fun x => ne (e.symm.trans x), Int.mul_one, Int.mul_zero, Int.add_zero]
  · by_cases e' : k = (o i).back j
    · rw [ite_eq_left (by rw [decide_eq_true e', Bool.or_true]), show unit ((o i).back j) k = 1 from ite_eq_left e', show unit ((o i).next j) k = 0 from ite_eq_right e, Int.mul_one, Int.mul_zero, Int.zero_add]
    · rw [ite_eq_right (by rw [decide_eq_false e, decide_eq_false e']; exact Bool.false_ne_true), show unit ((o i).back j) k = 0 from ite_eq_right e', show unit ((o i).next j) k = 0 from ite_eq_right e, Int.mul_zero, Int.add_zero]

end Log

end TwoMirrors
