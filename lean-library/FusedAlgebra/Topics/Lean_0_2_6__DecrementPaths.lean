/-
  FusedAlgebra.Topics.Lean_0_2_6__DecrementPaths: a timing assumption is a path through the cube (tree 0.2.6)
  ===========================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/0__trunk/0_2_6__decrement-paths/README.md.

  A policy can end by several causes in a year. The point p(t) = (chance each cause has struck by time t) runs through a
  cube from the start of the year to its end. The chance of having ended by then is the k = −1 fold, 1 − ∏(1 − pᵢ).
  Cause j's share is the area under (∏_{i ≠ j} (1 − pᵢ))·(rate of pⱼ): only policies still alive can end by j.

  **The view.** The proofs use only two facts about time: the rate of a product is each factor's rate times the others
  (the product rule), and the area under a rate is the rise (`AreaUnderRate`, two lines of high-school calculus written as
  rules on a commutative ring of curves). From them:
  - on every path the shares add up to the same total (`area_shares`);
  - on the straight path (uniform timing) each corner of the cube is shared equally among its causes (`uniform_share`);
  - on the constant-force path the shares are in proportion to the forces (`constant_force_share`), with no exponential
    integrated: the survival curve is its own area.

  **What replaced what.** The Mathlib file in the page's folder states these for real functions with Mathlib's integral.
  Here a curve is an element of any commutative ring that carries a rate and an area, so real functions, polynomials in
  t, and sums of exponentials are cases of one statement. The core does not build a ring of curves with an area here, so
  the theorems are stated for any such ring rather than for one example.

  Known: the uniform (UDD) and constant-force formulas (Bowers and others 1986); the equal split of corners (Harsanyi 1959);
  the straight-path formula (Owen 1972). Ours: reading a timing assumption as a path through the cube, and the calculus-free
  proofs.
-/
import FusedAlgebra.Topics.Lean_2_1_1__CubeCorners

namespace DecrementPaths

open CircleOp Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

/-- **Curves over a stretch of time that have a rate and an area.** F is the ring of curves, K the ring of numbers.
    Plain words: every curve has a start, an end, a rate of change and an area under it; a steady curve doesn't change;
    the rate of a product is each factor's rate times the other; the area under a rate is how much the curve rose.
    Formal: a derivation `rate` on F killing the constants K → F, two ring maps `start`, `finish` : F → K that fix
    constants, and a K-linear `area` with area (rate f) = finish f − start f.
    Standard terms: a differential ring with a definite integral obeying the fundamental theorem of calculus. -/
structure AreaUnderRate (K F : Type) [CommRing K] [CommRing F] where
  /-- **const**: the steady curve at height c.
      Plain words: a level line. Formal: the ring map K → F. -/
  const : K → F
  /-- **rate**: how fast a curve rises.
      Plain words: its slope at each moment. Formal: a derivation on F. Standard terms: time derivative. -/
  rate : F → F
  /-- **start**: the curve's height when the stretch begins.
      Plain words: where it starts. Formal: evaluation at t = 0. -/
  start : F → K
  /-- **finish**: the curve's height when the stretch ends.
      Plain words: where it ends. Formal: evaluation at t = 1. -/
  finish : F → K
  /-- **area**: the area under the curve over the stretch.
      Plain words: the curve's heights added up over time. Formal: ∫₀¹ f dt. Standard terms: definite integral. -/
  area : F → K
  const_one : const 1 = 1
  const_add : ∀ a b, const (a + b) = const a + const b
  const_mul : ∀ a b, const (a * b) = const a * const b
  rate_const : ∀ c, rate (const c) = 0
  rate_add : ∀ f g, rate (f + g) = rate f + rate g
  rate_mul : ∀ f g, rate (f * g) = rate f * g + f * rate g
  start_const : ∀ c, start (const c) = c
  start_mul : ∀ f g, start (f * g) = start f * start g
  start_sub : ∀ f g, start (f - g) = start f - start g
  finish_const : ∀ c, finish (const c) = c
  finish_mul : ∀ f g, finish (f * g) = finish f * finish g
  finish_sub : ∀ f g, finish (f - g) = finish f - finish g
  area_add : ∀ f g, area (f + g) = area f + area g
  area_const_mul : ∀ c f, area (const c * f) = c * area f
  area_rate : ∀ f, area (rate f) = finish f - start f

section Paths
variable {K F : Type} [CommRing K] [CommRing F]

/-- The chance that nothing has struck: ∏ (1 − pᵢ). -/
def alive {R : Type} [CommRing R] (p : List R) : R := prodL (p.map fun x => 1 - x)

/-- The chance that some cause has struck, 1 − ∏(1 − pᵢ): the fold of the operation at k = −1. -/
def ended {R : Type} [CommRing R] (p : List R) : R := 1 - alive p

theorem alive_append {R : Type} [CommRing R] (p q : List R) : alive (p ++ q) = alive p * alive q := by
  unfold alive
  induction p with
  | nil => show _ = 1 * _; constructive_ring
  | cons a p ih => show (1 - a) * prodL ((p ++ q).map _) = (1 - a) * _ * _; rw [ih]; constructive_ring

namespace AreaUnderRate
variable (A : AreaUnderRate K F)

theorem const_neg (a : K) : A.const (-a) = -A.const a := by
  have z : A.const 0 = 0 := by
    have h := A.const_add 0 0
    rw [show (0 : K) + 0 = 0 by constructive_ring] at h
    calc A.const 0 = A.const 0 + A.const 0 - A.const 0 := by constructive_ring
      _ = 0 := by rw [← h]; constructive_ring
  have h := A.const_add (-a) a
  rw [show -a + a = 0 by constructive_ring, z] at h
  calc A.const (-a) = A.const (-a) + A.const a - A.const a := by constructive_ring
    _ = _ := by rw [← h]; constructive_ring

theorem rate_one : A.rate 1 = 0 := by rw [← A.const_one]; exact A.rate_const 1

/-- What is left falls exactly as fast as the thing rises. -/
theorem rate_one_sub (f : F) : A.rate (1 - f) = -A.rate f := by
  have h := A.rate_add (1 - f) f
  rw [show 1 - f + f = 1 by constructive_ring, A.rate_one] at h
  calc A.rate (1 - f) = A.rate (1 - f) + A.rate f - A.rate f := by constructive_ring
    _ = _ := by rw [← h]; constructive_ring

theorem area_zero : A.area 0 = 0 := by
  have := A.area_rate 1
  rw [A.rate_one] at this
  rw [this, ← A.const_one, A.finish_const, A.start_const]; constructive_ring

theorem area_sumL : ∀ l : List F, A.area (sumL l) = sumL (l.map A.area)
  | [] => A.area_zero
  | f :: l => by show A.area (f + sumL l) = _ + sumL _; rw [A.area_add, area_sumL l]

/-- **What each cause takes per moment**, listed: its own rate times the chance that every other cause has yet to strike.
    Built one cause at a time; `share_at` reads the entry off. -/
def shares : List F → List F
  | [] => []
  | p :: ps => alive ps * A.rate p :: (shares ps).map fun s => (1 - p) * s

/-- Cause number |before| takes (∏ over the others of 1 − pᵢ)·(its rate). -/
theorem share_at (p : F) (after : List F) : ∀ before : List F, ∃ l r, l.length = before.length ∧
    A.shares (before ++ p :: after) = l ++ alive (before ++ after) * A.rate p :: r
  | [] => ⟨[], _, rfl, rfl⟩
  | b :: before => by
    obtain ⟨l, r, hl, h⟩ := share_at p after before
    refine ⟨alive (before ++ p :: after) * A.rate b :: l.map (fun s => (1 - b) * s), r.map fun s => (1 - b) * s, ?_, ?_⟩
    · show (l.map _).length + 1 = before.length + 1; rw [List.length_map, hl]
    · show _ :: (A.shares (before ++ p :: after)).map _ = _
      rw [h, List.map_append]
      show _ :: (_ ++ (1 - b) * (alive (before ++ after) * A.rate p) :: _) =
        _ :: (_ ++ (1 - b) * alive (before ++ after) * A.rate p :: _)
      rw [Semiring.mul_assoc]
      rfl

/-- The chance of being alive falls by the sum of the shares: the product rule over all causes at once.
    Shape: the box of survivors loses one slab per cause. -/
theorem rate_alive : ∀ p : List F, A.rate (alive p) = -sumL (A.shares p)
  | [] => by show A.rate 1 = -0; rw [A.rate_one]; constructive_ring
  | p :: ps => by
    have scaled : ∀ l : List F, sumL (l.map fun s => (1 - p) * s) = (1 - p) * sumL l := by
      intro l; induction l with
      | nil => show (0 : F) = (1 - p) * 0; constructive_ring
      | cons a l ih => show (1 - p) * a + sumL (l.map _) = (1 - p) * (a + sumL l); rw [ih]; constructive_ring
    show A.rate ((1 - p) * alive ps) = -(alive ps * A.rate p + sumL ((A.shares ps).map _))
    rw [A.rate_mul, A.rate_one_sub, rate_alive ps, scaled]; constructive_ring

theorem finish_alive : ∀ p : List F, A.finish (alive p) = alive (p.map A.finish)
  | [] => by show A.finish 1 = 1; rw [← A.const_one, A.finish_const]
  | p :: ps => by
    show A.finish ((1 - p) * alive ps) = (1 - A.finish p) * alive (ps.map A.finish)
    rw [A.finish_mul, A.finish_sub, finish_alive ps, show A.finish 1 = 1 by rw [← A.const_one, A.finish_const]]

theorem start_alive : ∀ p : List F, A.start (alive p) = alive (p.map A.start)
  | [] => by show A.start 1 = 1; rw [← A.const_one, A.start_const]
  | p :: ps => by
    show A.start ((1 - p) * alive ps) = (1 - A.start p) * alive (ps.map A.start)
    rw [A.start_mul, A.start_sub, start_alive ps, show A.start 1 = 1 by rw [← A.const_one, A.start_const]]

/-- **On every path the shares add up to the same total**: whatever the timing, the causes' areas add to
    (1 − ∏(1 − pᵢ)) at the end minus the same at the start.
    Plain words: when each cause strikes changes who gets the blame, never how many policies end.
    Formal: Σⱼ ∫ (∏_{i≠j}(1 − pᵢ))·pⱼ' = ended(p at the end) − ended(p at the start), for any finite list of causes.
    Shape: the areas are the slabs lost by the box of survivors, and only the first and last box matter. -/
theorem area_shares (p : List F) :
    sumL ((A.shares p).map A.area) = ended (p.map A.finish) - ended (p.map A.start) := by
  have h := A.area_rate (1 - alive p)
  rw [A.rate_one_sub, A.rate_alive, show - -sumL (A.shares p) = sumL (A.shares p) by constructive_ring, A.area_sumL,
    A.finish_sub, A.start_sub, A.finish_alive, A.start_alive, ← A.const_one, A.finish_const, A.start_const] at h
  exact h

/-! ## Uniform timing: the straight path -/

/-- The area under tᵐ is 1/(m + 1), when t climbs steadily from 0 to 1. -/
theorem area_pow {t : F} (ht : A.rate t = 1) (h0 : A.start t = 0) (h1 : A.finish t = 1) (m : Nat) :
    ((m + 1 : Nat) : K) * A.area (t ^ m) = 1 := by
  have cadd : ∀ n : Nat, A.rate (t ^ (n + 1)) = ((n + 1 : Nat) : F) * t ^ n := by
    intro n; induction n with
    | zero =>
      rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul, ht, Semiring.natCast_one]; constructive_ring
    | succ n ih =>
      rw [Semiring.pow_succ t (n + 1), A.rate_mul, ih, ht, Semiring.natCast_succ (n + 1), Semiring.pow_succ t n]
      constructive_ring
  have nsmul : ∀ (n : Nat) (f : F), A.area ((n : F) * f) = (n : K) * A.area f := by
    intro n f; induction n with
    | zero => rw [Semiring.natCast_zero, Semiring.natCast_zero, Semiring.zero_mul, Semiring.zero_mul, A.area_zero]
    | succ n ih =>
      rw [Semiring.natCast_succ, Semiring.natCast_succ, show ((n : F) + 1) * f = n * f + f by constructive_ring, A.area_add,
        ih]; constructive_ring
  have ends : ∀ n, A.finish (t ^ (n + 1)) = 1 ∧ A.start (t ^ (n + 1)) = 0 := by
    intro n; induction n with
    | zero => rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]; exact ⟨h1, h0⟩
    | succ n ih =>
      rw [Semiring.pow_succ, A.finish_mul, A.start_mul, ih.1, ih.2, h1, h0]
      exact ⟨Semiring.one_mul _, Semiring.zero_mul _⟩
  have h := A.area_rate (t ^ (m + 1))
  rw [cadd, nsmul, (ends m).1, (ends m).2] at h
  rw [h]; constructive_ring

/-- The worth of the corner holding cause q and the causes g, (−1)^|g|·q·∏g, divided equally among its |g| + 1 causes.
    `split m` is the fraction 1/(m + 1). -/
def cornerShare (split : Nat → K) (q : K) (g : List K) : K := prodL (g.map fun x => -x) * q * split g.length

/-- **Uniform timing shares each corner of the cube equally among its causes.** With pᵢ = t·qᵢ, cause q takes, for every
    group g of the other causes, the corner worth (−1)^|g|·q·∏g divided by |g| + 1.
    Plain words: if every cause strikes evenly through the year, a collision of three causes is split in thirds.
    Formal: ∫ (∏(1 − t·qᵢ))·q dt = Σ_{g ⊆ others} (−1)^|g| q ∏g /(|g| + 1), for any finite list of other causes.
    Shape: the straight line from the empty corner to q; a corner of dimension m + 1 is swept as tᵐ. By Harsanyi (1959) the
    equal split of corners is the Shapley value of the game 1 − ∏(1 − qᵢ) (core: `GameTheory.shapley2_union`,
    `shapley3_corners`). -/
theorem uniform_share {t : F} (ht : A.rate t = 1) (h0 : A.start t = 0) (h1 : A.finish t = 1)
    {split : Nat → K} (hs : ∀ m, ((m + 1 : Nat) : K) * split m = 1)
    (q : K) (others : List K) :
    A.area (alive (others.map fun x => A.const x * t) * A.rate (A.const q * t)) =
      sumL ((groups others).map (cornerShare split q)) := by
  have area_split : ∀ m, A.area (t ^ m) = split m := by
    intro m
    calc A.area (t ^ m) = (((m + 1 : Nat) : K) * split m) * A.area (t ^ m) := by rw [hs]; constructive_ring
      _ = split m * (((m + 1 : Nat) : K) * A.area (t ^ m)) := by constructive_ring
      _ = split m := by rw [A.area_pow ht h0 h1]; constructive_ring
  have corner : ∀ g : List K, prodL (g.map fun x => -(A.const x * t)) = A.const (prodL (g.map fun x => -x)) * t ^ g.length := by
    intro g; induction g with
    | nil => show (1 : F) = A.const 1 * t ^ 0; rw [A.const_one, Semiring.pow_zero]; constructive_ring
    | cons a g ih =>
      show -(A.const a * t) * prodL (g.map _) = A.const (-a * prodL (g.map _)) * t ^ (g.length + 1)
      rw [ih, A.const_mul, A.const_neg, Semiring.pow_succ]; constructive_ring
  have expand : alive (others.map fun x => A.const x * t) =
      sumL ((groups others).map fun g => prodL (g.map fun x => -(A.const x * t))) := by
    have h := CubeCorners.zeta_ofPoint (fun x : K => -(A.const x * t)) others
    unfold alive; rw [List.map_map]
    refine Eq.trans ?_ h.symm
    congr 1
    refine List.map_congr_left fun x _ => ?_
    show 1 - A.const x * t = 1 + -(A.const x * t); constructive_ring
  have r : A.rate (A.const q * t) = A.const q := by rw [A.rate_mul, A.rate_const, ht]; constructive_ring
  rw [r, expand]
  generalize groups others = gs
  induction gs with
  | nil => show A.area (0 * _) = 0; rw [Semiring.zero_mul, A.area_zero]
  | cons g gs ih =>
    show A.area ((prodL (g.map _) + sumL (gs.map _)) * _) = cornerShare split q g + sumL (gs.map _)
    rw [Semiring.right_distrib, A.area_add, ih, corner,
      show A.const (prodL (g.map fun x => -x)) * t ^ g.length * A.const q =
        A.const (prodL (g.map fun x => -x) * q) * t ^ g.length by rw [A.const_mul]; constructive_ring, A.area_const_mul, area_split]
    rfl

/-! ## Constant force: the straight path in logs -/

/-- **The survivors of several constant forces fall at the sum of the forces.** Each survival curve E falls at rate μ·E, so
    their product falls at rate (Σμ)·∏E. Shape: exponents add when curves multiply. -/
theorem rate_survivors : ∀ l : List (K × F), (∀ c ∈ l, A.rate c.2 = -(A.const c.1 * c.2)) →
    A.rate (prodL (l.map Prod.snd)) = -(A.const (sumL (l.map Prod.fst)) * prodL (l.map Prod.snd))
  | [], _ => by
    show A.rate 1 = -(A.const 0 * 1)
    rw [A.rate_one, show (0 : K) = 1 + -1 by constructive_ring, A.const_add, A.const_neg]; constructive_ring
  | c :: l, h => by
    show A.rate (c.2 * prodL (l.map Prod.snd)) = -(A.const (c.1 + sumL (l.map Prod.fst)) * (c.2 * _))
    rw [A.rate_mul, h c List.mem_cons_self, rate_survivors l fun d hd => h d (List.mem_cons_of_mem _ hd), A.const_add]
    constructive_ring

theorem alive_one_sub {R : Type} [CommRing R] : ∀ l : List R, alive (l.map fun x => 1 - x) = prodL l
  | [] => rfl
  | x :: l => by
    show (1 - (1 - x)) * alive (l.map _) = x * prodL l; rw [alive_one_sub l]; constructive_ring

/-- **Constant force splits the total in proportion to the forces.** Each cause has a survival curve E falling at rate μ·E;
    with M the sum of all the forces, M times cause μ's area is μ times the whole fall of the survivors ∏E.
    Plain words: if each cause strikes at a steady rate, blame is shared in proportion to the rates.
    Formal: with p = 1 − E and E' = −μE for each cause (E = e^(−μt) when E starts at 1),
    (Σμ)·∫ (∏_{others}(1 − pᵢ))·p' = μ·(∏E at the start − ∏E at the end). No division, so Σμ = 0 needs no exception.
    Shape: the straight line in log coordinates. Every share is the one curve ∏E, scaled by its μ. -/
theorem constant_force_share (c : K × F) (others : List (K × F))
    (h : ∀ d ∈ c :: others, A.rate d.2 = -(A.const d.1 * d.2)) :
    sumL ((c :: others).map Prod.fst) * A.area (alive (others.map fun d => 1 - d.2) * A.rate (1 - c.2)) =
      c.1 * (prodL ((c :: others).map fun d => A.start d.2) - prodL ((c :: others).map fun d => A.finish d.2)) := by
  have hT := A.rate_survivors _ h
  obtain ⟨T, eT⟩ : ∃ T, T = prodL ((c :: others).map Prod.snd) := ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M, M = sumL ((c :: others).map Prod.fst) := ⟨_, rfl⟩
  have share : alive (others.map fun d => 1 - d.2) * A.rate (1 - c.2) = A.const c.1 * T := by
    rw [show (others.map fun d => 1 - d.2) = (others.map Prod.snd).map (fun x => 1 - x) by rw [List.map_map]; rfl,
      alive_one_sub, A.rate_one_sub, h c List.mem_cons_self, eT]
    show _ = A.const c.1 * (c.2 * prodL (others.map Prod.snd)); constructive_ring
  have ends : ∀ (e : F → K), e 1 = 1 → (∀ f g, e (f * g) = e f * e g) → ∀ l : List (K × F),
      e (prodL (l.map Prod.snd)) = prodL (l.map fun d => e d.2) := by
    intro e e1 em l; induction l with
    | nil => exact e1
    | cons d l ih => show e (d.2 * prodL (l.map _)) = e d.2 * prodL (l.map _); rw [em, ih]
  have whole : M * A.area T = A.start T - A.finish T := by
    have r := A.area_rate T
    rw [eT, hT, ← eT, ← eM, show -(A.const M * T) = A.const (-M) * T by rw [A.const_neg]; constructive_ring,
      A.area_const_mul] at r
    calc M * A.area T = -(-M * A.area T) := by constructive_ring
      _ = _ := by rw [r]; constructive_ring
  rw [share, A.area_const_mul, ← ends A.start (by rw [← A.const_one, A.start_const]) A.start_mul,
    ← ends A.finish (by rw [← A.const_one, A.finish_const]) A.finish_mul, ← eT, ← eM, ← whole]
  constructive_ring

end AreaUnderRate
end Paths
end DecrementPaths
