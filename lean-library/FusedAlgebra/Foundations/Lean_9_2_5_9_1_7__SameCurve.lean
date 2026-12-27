/-
# Same layer aggregates, same curve (9.2.5.9.1.7)

  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_9__core/9_2_5_9_1__area/9_2_5_9_1_7__steady-curves/

  The layer aggregates of a curve are its totals: how far it got in each direction, the areas it swept, the volumes, and so on. This file
  proves that they settle a curve that never stops and turns gently: two such curves with the same layer aggregates go to the same places
  in the same order (`yield_curves_follow_each_other_of_equal_layer_aggregates`). Only the clock and the starting point are forgotten.

  How the proof goes. Read a walk at a strength: a size y and a needle Z, moved by each step v as
      (y, Z) ↦ (y + w·v·Z, Z + y·v),   w the square of the strength.
  Take one stop on each curve, equally far along, and call "there and back" the walk along the rest of the first curve and back along the
  rest of the second.
    1. A steady walk of length ℓ has a reading between e^(strength·ℓ), over a fixed number, and e^(strength·ℓ) (`Paced.growth_le`,
       `carry_within_growth`).
    2. Both whole curves have the same reading. So by one completed square (`pairing_four_points`) the reading of there and back is at most
       a fixed number, the same at every strength (`Ready.pairing_le`).
    3. At a w below 0 a reading turns instead of growing, so there too it is bounded (`carry_turns`).
    4. The reading is a series in w whose first coefficient is half the square of how far there and back gets (`first_layer`). Up to n·h
       only the first 2n layers matter, for h about as large as n. A polynomial with 2n coefficients that is bounded at the 2n places
       ±h, …, ±n·h has a first coefficient of at most a share log(n)/h of that bound (`value_at_middle_within`). Let n grow: there and back
       gets nowhere, so the two stops are at the same place (`RoomToGrow.gets_nowhere`).
  Everything happens on one fine cut, in fractions. No choice, no real numbers, no limit of functions.

  Known mathematics: the fact itself (Chen, 1958, for such curves; Hambly and Lyons, 2010, for every curve of finite length), the
  development of a path into hyperbolic space, the four-point condition and central differences. The route from the bound on both sides of
  0 to the place was not found in print in a short search; see the page.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_9_1_7__SteadyCurves
import FusedAlgebra.Foundations.Lean_9_2_5_4_40__RootOfNumber
import FusedAlgebra.Foundations.Lean_9_2_5_2__Roots

namespace Moves.Layers

open CircleOp CircleOp.E Lean.Grind Moves.Limits Moves.Limits.Bracket Moves.Limits.Integral Moves.Limits.BoxAreas
open Moves.Limits.BracketConstructiveReals LayerAggregates

set_option linter.unusedSectionVars false

/-! ## 1. A polynomial of low degree can't hide its value at 0 -/

section Differences
variable {α : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **fadesAfter**: after d differences of stride h nothing is left. Standard terms: a polynomial of degree less than d. -/
def FadesAfter (h : α) : Nat → (α → α) → Prop
  | 0, p => ∀ x, p x = 0
  | d + 1, p => FadesAfter h d fun x => p (x + h) - p x

theorem FadesAfter.congr {h : α} {p q : α → α} (e : ∀ x, p x = q x) {d : Nat} (H : FadesAfter h d p) : FadesAfter h d q := by
  rwa [← show p = q from funext e]

theorem FadesAfter.zero {h : α} : ∀ {d : Nat}, FadesAfter h d fun _ => 0
  | 0 => fun _ => rfl
  | d + 1 => FadesAfter.congr (d := d) (fun _ => by constructive_ring) (FadesAfter.zero (d := d))

theorem FadesAfter.succ {h : α} : ∀ {d : Nat} {p : α → α}, FadesAfter h d p → FadesAfter h (d + 1) p
  | 0, p, H => fun x => by have a := H x; have b := H (x + h); show p (x + h) - p x = 0; rw [a, b]; constructive_ring
  | d + 1, _, H => FadesAfter.succ (d := d) H

theorem FadesAfter.add {h : α} : ∀ {d : Nat} {p q : α → α}, FadesAfter h d p → FadesAfter h d q → FadesAfter h d fun x => p x + q x
  | 0, p, q, P, Q => fun x => by show p x + q x = 0; rw [P x, Q x]; constructive_ring
  | d + 1, _, _, P, Q => FadesAfter.congr (d := d) (fun _ => by dsimp only; constructive_ring) (FadesAfter.add (d := d) P Q)

theorem FadesAfter.mul {h : α} (c : α) : ∀ {d : Nat} {p : α → α}, FadesAfter h d p → FadesAfter h d fun x => c * p x
  | 0, p, P => fun x => by show c * p x = 0; rw [P x]; constructive_ring
  | d + 1, _, P => FadesAfter.congr (d := d) (fun _ => by dsimp only; constructive_ring) (FadesAfter.mul c (d := d) P)

theorem FadesAfter.shift {h : α} (c : α) : ∀ {d : Nat} {p : α → α}, FadesAfter h d p → FadesAfter h d fun x => p (x + c)
  | 0, p, P => fun x => P (x + c)
  | d + 1, p, P => FadesAfter.congr (d := d) (fun x => by dsimp only; rw [show x + c + h = x + h + c by constructive_ring]) (FadesAfter.shift c (d := d) P)

/-- Times x raises the degree by one. -/
theorem FadesAfter.mul_place {h : α} : ∀ {d : Nat} {p : α → α}, FadesAfter h d p → FadesAfter h (d + 1) fun x => x * p x
  | 0, p, P => fun x => by show (x + h) * p (x + h) - x * p x = 0; rw [P x, P (x + h)]; constructive_ring
  | d + 1, p, P => show FadesAfter h (d + 1) (fun x => (x + h) * p (x + h) - x * p x) from
    FadesAfter.congr (p := fun x => x * (p (x + h) - p x) + h * p (x + h)) (fun x => by constructive_ring)
      (FadesAfter.add (FadesAfter.mul_place (d := d) P) (FadesAfter.mul h (FadesAfter.shift h (d := d + 1) P)))

theorem FadesAfter.power {h : α} : ∀ n : Nat, FadesAfter h (n + 1) fun x : α => x ^ n
  | 0 => fun x => by show (x + h) ^ 0 - x ^ 0 = 0; rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero]; constructive_ring
  | n + 1 => FadesAfter.congr (fun x => by rw [OrderedFieldFacts.pow_succ]; constructive_ring) (FadesAfter.mul_place (FadesAfter.power n))

/-- A polynomial with d coefficients is gone after d differences. -/
theorem FadesAfter.polynomial {h : α} (c : Nat → α) : ∀ d : Nat, FadesAfter h d fun x : α => rsum (fun n => c n * x ^ n) d
  | 0 => fun _ => rfl
  | d + 1 => FadesAfter.add (FadesAfter.succ (FadesAfter.polynomial c d)) (FadesAfter.mul (c d) (FadesAfter.power d))

/-- **bend**: twice the middle less the two neighbours. Standard terms: minus the second central difference. -/
def bend (h : α) (p : α → α) (x : α) : α := 2 * p x - p (x - h) - p (x + h)

theorem FadesAfter.bend {h : α} {d : Nat} {p : α → α} (H : FadesAfter h (d + 2) p) : FadesAfter h d (Layers.bend h p) :=
  FadesAfter.congr (fun x => by
    show (-1 : α) * (p (x + -h + h + h) - p (x + -h + h) - (p (x + -h + h) - p (x + -h))) = 2 * p x - p (x - h) - p (x + h)
    rw [show x + -h + h + h = x + h by constructive_ring, show x + -h + h = x by constructive_ring, show x + -h = x - h by constructive_ring]
    constructive_ring) (FadesAfter.mul (-1) (FadesAfter.shift (-h) (show FadesAfter h d _ from H)))

/-- **bendWeight**: how often a point k strides out is used by n bends at the middle. Standard terms: the binomial
    coefficient C(2n, n + k). -/
def bendWeight : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => 2 * bendWeight n 0 + 2 * bendWeight n 1
  | n + 1, k + 1 => bendWeight n k + 2 * bendWeight n (k + 1) + bendWeight n (k + 2)

theorem bendWeight_falls : ∀ n k, bendWeight n (k + 1) ≤ bendWeight n k
  | 0, 0 => Nat.zero_le _
  | 0, _ + 1 => Nat.le_refl _
  | n + 1, 0 => by
    have := bendWeight_falls n 0; have := bendWeight_falls n 1
    show bendWeight n 0 + 2 * bendWeight n 1 + bendWeight n 2 ≤ 2 * bendWeight n 0 + 2 * bendWeight n 1
    constructive_linarith
  | n + 1, k + 1 => by
    have := bendWeight_falls n k; have := bendWeight_falls n (k + 1); have := bendWeight_falls n (k + 2)
    show bendWeight n (k + 1) + 2 * bendWeight n (k + 2) + bendWeight n (k + 3) ≤ bendWeight n k + 2 * bendWeight n (k + 1) + bendWeight n (k + 2)
    constructive_linarith

theorem bendWeight_le_middle (n : Nat) : ∀ k, bendWeight n k ≤ bendWeight n 0
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (bendWeight_falls n k) (bendWeight_le_middle n k)

theorem bendWeight_middle_pos : ∀ n, 0 < bendWeight n 0
  | 0 => Nat.zero_lt_one
  | n + 1 => by have := bendWeight_middle_pos n; show 0 < 2 * bendWeight n 0 + 2 * bendWeight n 1; constructive_linarith

theorem bendWeight_far : ∀ n k, n < k → bendWeight n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl _)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h := Nat.lt_of_succ_lt_succ h
    show bendWeight n k + 2 * bendWeight n (k + 1) + bendWeight n (k + 2) = 0
    rw [bendWeight_far n k h, bendWeight_far n (k + 1) (Nat.lt_succ_of_lt h), bendWeight_far n (k + 2) (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt h))]

/-- **bends**: n bends in a row. -/
def bends (h : α) : Nat → (α → α) → α → α
  | 0, p => p
  | n + 1, p => bends h n (bend h p)

theorem FadesAfter.bends {h : α} : ∀ (n : Nat) {p : α → α}, FadesAfter h (2 * n) p → ∀ x, Layers.bends h n p x = 0
  | 0, _, H => H
  | n + 1, _, H => FadesAfter.bends n (FadesAfter.bend (d := 2 * n) H)

/-- What a polynomial holds at the two places k strides out. -/
def bothSides (h : α) (p : α → α) (k : Nat) : α := p ((k : α) * h) + p (-((k : α) * h))

theorem bothSides_bend_middle (h : α) (p : α → α) : bothSides h (bend h p) 0 = 2 * bothSides h p 0 - 2 * bothSides h p 1 := by
  unfold bothSides bend
  rw [Semiring.natCast_zero, Semiring.natCast_one, show (0 : α) * h = 0 by constructive_ring, show (-0 : α) = 0 by constructive_ring,
    show (0 : α) - h = -(1 * h) by constructive_ring, show (0 : α) + h = 1 * h by constructive_ring]
  constructive_ring

theorem bothSides_bend_succ (h : α) (p : α → α) (k : Nat) :
    bothSides h (bend h p) (k + 1) = 2 * bothSides h p (k + 1) - bothSides h p k - bothSides h p (k + 2) := by
  unfold bothSides bend
  rw [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_add, Semiring.natCast_one, show ((2 : Nat) : α) = 2 from (Semiring.ofNat_eq_natCast 2).symm,
    show ((k : α) + 1) * h - h = (k : α) * h by constructive_ring, show ((k : α) + 1) * h + h = ((k : α) + 2) * h by constructive_ring,
    show -(((k : α) + 1) * h) - h = -(((k : α) + 2) * h) by constructive_ring, show -(((k : α) + 1) * h) + h = -((k : α) * h) by constructive_ring]
  constructive_ring

/-- The total over all places of what a bend uses, weighed. -/
def weighed (c : Nat → Nat) (e : Nat → α) (K : Nat) : α := (c 0 : α) * e 0 + 2 * rsum (fun k => (-1) ^ (k + 1) * (c (k + 1) : α) * e (k + 1)) K

theorem natCast_two_mul (a : Nat) : ((2 * a : Nat) : α) = 2 * (a : α) := by rw [OrderedFieldFacts.natCast_mul, ← Semiring.ofNat_eq_natCast 2]

/-- A bend of the values can be passed on to the weights, up to what happens at the far end. -/
theorem weighed_bend (n : Nat) (h : α) (p : α → α) : ∀ K,
    weighed (bendWeight n) (bothSides h (bend h p)) K = weighed (bendWeight (n + 1)) (bothSides h p) K
      + 2 * ((-1) ^ (K + 1) * ((bendWeight n K : α) * bothSides h p (K + 1) + (bendWeight n (K + 1) : α) * bothSides h p K))
  | 0 => by
    show (bendWeight n 0 : α) * _ + 2 * 0 = ((2 * bendWeight n 0 + 2 * bendWeight n 1 : Nat) : α) * _ + 2 * 0 + 2 * ((-1) ^ 1 * _)
    rw [bothSides_bend_middle, OrderedFieldFacts.natCast_add, natCast_two_mul, natCast_two_mul, OrderedFieldFacts.pow_one]
    show (bendWeight n 0 : α) * _ + 2 * 0 = _ + 2 * (-1 * ((bendWeight n 0 : α) * bothSides h p 1 + (bendWeight n 1 : α) * bothSides h p 0))
    constructive_ring
  | K + 1 => by
    have ih := weighed_bend n h p K
    unfold weighed at ih ⊢
    simp only [rsum] at ih ⊢
    rw [bothSides_bend_succ]
    have e : ((bendWeight (n + 1) (K + 1) : Nat) : α) = (bendWeight n K : α) + 2 * (bendWeight n (K + 1) : α) + (bendWeight n (K + 2) : α) := by
      show ((bendWeight n K + 2 * bendWeight n (K + 1) + bendWeight n (K + 2) : Nat) : α) = _
      rw [OrderedFieldFacts.natCast_add, OrderedFieldFacts.natCast_add, natCast_two_mul]
    rw [e, OrderedFieldFacts.pow_succ (-1 : α) (K + 1)]
    constructive_linarith

/-- n bends at the middle, written out. -/
theorem bends_at_middle (h : α) : ∀ (n : Nat) (p : α → α) (K : Nat), n < K + 1 → 2 * bends h n p 0 = weighed (bendWeight n) (bothSides h p) K
  | 0, p, K, _ => by
    unfold weighed
    rw [rsum_congr K fun k _ => show (-1) ^ (k + 1) * ((bendWeight 0 (k + 1) : Nat) : α) * bothSides h p (k + 1) = 0 by
      show _ * ((0 : Nat) : α) * _ = 0; rw [Semiring.natCast_zero]; constructive_ring, rsum_zero]
    show 2 * p 0 = ((1 : Nat) : α) * (p (((0 : Nat) : α) * h) + p (-(((0 : Nat) : α) * h))) + 2 * 0
    rw [Semiring.natCast_zero, Semiring.natCast_one, show (0 : α) * h = 0 by constructive_ring, show (-0 : α) = 0 by constructive_ring]; constructive_ring
  | n + 1, p, K, hK => by
    have hK := Nat.lt_of_succ_lt_succ hK
    have ih := bends_at_middle h n (bend h p) K (Nat.lt_succ_of_lt hK)
    rw [weighed_bend, bendWeight_far n K hK, bendWeight_far n (K + 1) (Nat.lt_succ_of_lt hK), Semiring.natCast_zero] at ih
    show 2 * bends h n (bend h p) 0 = _
    rw [ih]; constructive_ring

/-- **A polynomial of low degree can't hide its value at 0.**
    Plain words: if a polynomial with 2n coefficients is small at the n places to the right of 0 and the n places to the left, evenly
    spaced, then it is small at 0, by the plain total of those bounds.
    Formal: |p(kh) + p(−kh)| ≤ β k for k = 1, …, n gives |p 0| ≤ Σ β k. -/
theorem value_at_middle_within {h : α} {n : Nat} {p : α → α} (H : FadesAfter h (2 * n) p) {β : Nat → α}
    (hβ : ∀ k, k < n → Within (bothSides h p (k + 1)) (β k)) : Within (p 0) (rsum β n) := by
  have z := bends_at_middle h n p n (Nat.lt_succ_self n)
  rw [FadesAfter.bends n H] at z
  have c0 : (0 : α) < (bendWeight n 0 : α) := by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) (bendWeight_middle_pos n)
    rw [show Nat.succ 0 = 1 from rfl, Semiring.natCast_one] at this
    exact OrderedFieldFacts.lt_of_lt_of_le OrderedFieldFacts.zero_lt_one this
  have mid : bothSides h p 0 = 2 * p 0 := by
    unfold bothSides
    rw [Semiring.natCast_zero, show (0 : α) * h = 0 by constructive_ring, show (-0 : α) = 0 by constructive_ring]; constructive_ring
  have sum : ∀ K, K ≤ n → Within (rsum (fun k => (-1) ^ (k + 1) * (bendWeight n (k + 1) : α) * bothSides h p (k + 1)) K) ((bendWeight n 0 : α) * rsum β K) := by
    intro K
    induction K with
    | zero => intro _; show -(_ * 0) ≤ (0 : α) ∧ (0 : α) ≤ _ * 0; constructor <;> constructive_linarith
    | succ K ih =>
      intro hK
      have ih := ih (Nat.le_of_succ_le hK)
      have w0 : (0 : α) ≤ (bendWeight n (K + 1) : α) := OrderedFieldFacts.natCast_nonneg
      have w1 : (bendWeight n (K + 1) : α) ≤ (bendWeight n 0 : α) := OrderedFieldFacts.natCast_le_natCast_of_le (bendWeight_le_middle n (K + 1))
      have b := hβ K hK
      have β0 : 0 ≤ β K := by unfold Within at b; constructive_linarith
      have t : Within ((bendWeight n (K + 1) : α) * bothSides h p (K + 1)) ((bendWeight n 0 : α) * β K) := by
        have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.1 w0
        have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.2 w0
        have m := OrderedFieldFacts.mul_le_mul_of_nonneg_right w1 β0
        constructor <;> constructive_linarith
      have sgn : ∀ k : Nat, (-1 : α) ^ k = 1 ∨ (-1 : α) ^ k = -1 := fun k => by
        induction k with
        | zero => exact .inl (OrderedFieldFacts.pow_zero _)
        | succ k ih => rw [OrderedFieldFacts.pow_succ]; rcases ih with e | e
                       · exact .inr (by rw [e]; constructive_ring)
                       · exact .inl (by rw [e]; constructive_ring)
      unfold Within at ih t ⊢
      simp only [rsum]
      rcases sgn (K + 1) with e | e <;> rw [e] <;> constructor <;> constructive_linarith
  have s := sum n (Nat.le_refl n)
  unfold weighed at z
  rw [mid] at z
  constructor
  · refine OrderedFieldFacts.le_of_mul_le_mul_right (c := (bendWeight n 0 : α)) ?_ c0
    have := s.2; constructive_linarith
  · refine OrderedFieldFacts.le_of_mul_le_mul_right (c := (bendWeight n 0 : α)) ?_ c0
    have := s.1; constructive_linarith

end Differences

/-! ## 2. The reading, at a strength of either sign -/

section Readings
variable {R ι : Type} [CommRing R]

/-- **step the reading**: a size y and a needle Z, moved by one step v at squared strength w.
    Formal: (y, Z) ↦ (y + w·v·Z, Z + y·v). -/
def pull (dirs : List ι) (w : R) (v : ι → R) (a : R × (ι → R)) : R × (ι → R) := (a.1 + w * dot dirs v a.2, fun i => a.2 i + a.1 * v i)

/-- A reading carried along the steps v, from any start. -/
def carry (dirs : List ι) (w : R) (v : Nat → ι → R) (a : R × (ι → R)) : Nat → R × (ι → R)
  | 0 => a
  | s + 1 => pull dirs w (v s) (carry dirs w v a s)

/-- The reading of standing still. -/
def still : R × (ι → R) := (1, fun _ => 0)

theorem carry_congr (dirs : List ι) (w : R) {v v' : Nat → ι → R} (a : R × (ι → R)) : ∀ s, (∀ r, r < s → v r = v' r) → carry dirs w v a s = carry dirs w v' a s
  | 0, _ => rfl
  | s + 1, h => by
    show pull dirs w (v s) _ = pull dirs w (v' s) _
    rw [carry_congr dirs w a s fun r hr => h r (Nat.lt_succ_of_lt hr), h s (Nat.lt_succ_self s)]

/-- Carry along s steps, then along the rest. -/
theorem carry_add (dirs : List ι) (w : R) (v : Nat → ι → R) (a : R × (ι → R)) (s : Nat) : ∀ t,
    carry dirs w v a (s + t) = carry dirs w (fun r => v (s + r)) (carry dirs w v a s) t
  | 0 => rfl
  | t + 1 => by show pull dirs w (v (s + t)) (carry dirs w v a (s + t)) = _; rw [carry_add dirs w v a s t]; rfl

/-- **pairing**: how two readings from one start compare. Formal: y·y' − w·Z·Z', the Lorentz form. -/
def pairing (dirs : List ι) (w : R) (a b : R × (ι → R)) : R := a.1 * b.1 - w * dot dirs a.2 b.2

theorem dot_comm (dirs : List ι) (v u : ι → R) : dot dirs v u = dot dirs u v :=
  overDirections_congr (fun i => CommSemiring.mul_comm (v i) (u i)) dirs

theorem dot_zero (dirs : List ι) (v : ι → R) : dot dirs v (fun _ => 0) = 0 := by
  have e := overDirections_mul (0 : R) v dirs
  calc dot dirs v (fun _ => 0) = overDirections dirs (fun i => 0 * v i) := overDirections_congr (fun i => by dsimp only; constructive_ring) dirs
    _ = 0 := by rw [e]; constructive_ring

theorem dot_step_left (dirs : List ι) (u Y w : ι → R) (c : R) : dot dirs (fun i => Y i + c * w i) u = dot dirs Y u + c * dot dirs w u := by
  rw [dot_comm, dot_step, dot_comm dirs u Y, dot_comm dirs u w]

theorem dot_neg_left (dirs : List ι) (v u : ι → R) : dot dirs (fun i => -v i) u = -dot dirs v u := by
  have e := dot_step_left dirs u (fun _ => 0) v (-1)
  rw [show (fun i => -v i) = fun i => (fun _ => (0 : R)) i + -1 * v i from funext fun i => by dsimp only; constructive_ring, e, dot_comm, dot_zero]
  constructive_ring

/-- A step undone on one side is the step taken on the other. -/
theorem pairing_undo (dirs : List ι) (w : R) (v : ι → R) (a b : R × (ι → R)) :
    pairing dirs w (pull dirs w (fun i => -v i) a) b = pairing dirs w a (pull dirs w v b) := by
  unfold pairing pull
  dsimp only
  rw [dot_neg_left, dot_step_left, dot_step, dot_neg_left, dot_comm dirs a.2 v]
  constructive_ring

/-- The same step on both sides changes the pairing only in second order. -/
theorem pairing_step (dirs : List ι) (w : R) (v : ι → R) (a b : R × (ι → R)) :
    pairing dirs w (pull dirs w v a) (pull dirs w v b) = pairing dirs w a b + w * (w * (dot dirs v a.2 * dot dirs v b.2) - dot dirs v v * (a.1 * b.1)) := by
  unfold pairing pull
  dsimp only
  rw [dot_step_left, dot_step, dot_step, dot_comm dirs a.2 v]
  constructive_ring

/-- The steps of a walk, then the steps of another undone, last one first. -/
def thereAndBack (u v : Nat → ι → R) (m n : Nat) : Nat → ι → R := fun r => if r < m then u r else fun i => -v (m + n - 1 - r) i

theorem carry_undone (dirs : List ι) (w : R) (v : Nat → ι → R) (a : R × (ι → R)) (n : Nat) : ∀ t, t ≤ n →
    pairing dirs w (carry dirs w (fun r i => -v (n - 1 - r) i) a t) (carry dirs w v still (n - t)) = pairing dirs w a (carry dirs w v still n)
  | 0, _ => rfl
  | t + 1, h => by
    have ih := carry_undone dirs w v a n t (Nat.le_of_succ_le h)
    show pairing dirs w (pull dirs w (fun i => -v (n - 1 - t) i) _) _ = _
    rw [pairing_undo, show n - 1 - t = n - (t + 1) by constructive_linarith, ← ih]
    show pairing dirs w _ (carry dirs w v still (n - (t + 1) + 1)) = _
    rw [show n - (t + 1) + 1 = n - t by constructive_linarith]

/-- **There and back is a pairing**: walk along u, then back along v. The size of the reading is the pairing of the two readings. -/
theorem carry_thereAndBack (dirs : List ι) (w : R) (u v : Nat → ι → R) (m n : Nat) :
    (carry dirs w (thereAndBack u v m n) still (m + n)).1 = pairing dirs w (carry dirs w u still m) (carry dirs w v still n) := by
  have e1 : carry dirs w (thereAndBack u v m n) still m = carry dirs w u still m :=
    carry_congr dirs w still m fun r hr => ite_eq_left hr
  have e2 : carry dirs w (thereAndBack u v m n) still (m + n) = carry dirs w (fun r i => -v (n - 1 - r) i) (carry dirs w u still m) n := by
    rw [carry_add, e1]
    refine carry_congr dirs w _ n fun r hr => ?_
    show (if m + r < m then _ else _) = _
    rw [ite_eq_right (by constructive_linarith), show m + n - 1 - (m + r) = n - 1 - r by constructive_linarith]
  have h := carry_undone dirs w v (carry dirs w u still m) n n (Nat.le_refl n)
  rw [Nat.sub_self] at h
  rw [e2, ← h]
  show _ = _ * 1 - w * dot dirs _ (fun _ => 0)
  rw [dot_zero]; constructive_ring

end Readings
/-! ## 3. How a reading grows -/

section Bounds
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

theorem dot_scale (dirs : List ι) (v Z : ι → α) (c : α) : dot dirs v (fun i => c * Z i) = c * dot dirs v Z := by
  unfold dot; rw [← overDirections_mul]; exact overDirections_congr (fun i => by dsimp only; constructive_ring) dirs

/-- A projection is at most the product of the lengths. Standard terms: the Cauchy–Schwarz inequality. -/
theorem dot_within (dirs : List ι) {u v : ι → α} {A B : α} (hA : 0 < A) (hB : 0 < B) (hu : dot dirs u u ≤ A * A) (hv : dot dirs v v ≤ B * B) :
    Within (dot dirs u v) (A * B) := by
  have AB := OrderedFieldFacts.mul_pos hA hB
  have e1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hu (OrderedFieldFacts.mul_self_nonneg B)
  have e2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left hv (OrderedFieldFacts.mul_self_nonneg A)
  have p := dot_self_nonneg dirs fun i => B * u i + A * v i
  have q := dot_self_nonneg dirs fun i => B * u i + -A * v i
  rw [dot_square] at p q
  constructor <;> refine OrderedFieldFacts.le_of_mul_le_mul_right (c := A * B) ?_ AB <;> constructive_linarith

/-- **growth**: what a size becomes when each step multiplies it by 1 + a s. Formal: ∏ (1 + a r) over r < s. -/
def growth (a : Nat → α) : Nat → α
  | 0 => 1
  | s + 1 => growth a s * (1 + a s)

theorem growth_ge_one {a : Nat → α} : ∀ {s : Nat}, (∀ r, r < s → 0 ≤ a r) → 1 ≤ growth a s
  | 0, _ => OrderedFieldFacts.le_refl
  | s + 1, h => by
    have ih := growth_ge_one fun r hr => h r (Nat.lt_succ_of_lt hr)
    have a0 := h s (Nat.lt_succ_self s)
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right ih a0
    show 1 ≤ growth a s * (1 + a s); constructive_linarith

theorem growth_ge_sum {a : Nat → α} : ∀ {s : Nat}, (∀ r, r < s → 0 ≤ a r) → 1 + rsum a s ≤ growth a s
  | 0, _ => by show 1 + 0 ≤ (1 : α); constructive_linarith
  | s + 1, h => by
    have h' := fun r hr => h r (Nat.lt_succ_of_lt hr)
    have ih := growth_ge_sum h'
    have a0 := h s (Nat.lt_succ_self s)
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (growth_ge_one h') a0
    show 1 + (rsum a s + a s) ≤ growth a s * (1 + a s); constructive_linarith

theorem growth_add (a : Nat → α) (s : Nat) : ∀ t, growth a (s + t) = growth a s * growth (fun r => a (s + r)) t
  | 0 => by show growth a s = growth a s * 1; constructive_ring
  | t + 1 => by show growth a (s + t) * _ = _ * (_ * _); rw [growth_add a s t]; constructive_ring

theorem growth_mono {a : Nat → α} {s M : Nat} (h : ∀ r, r < M → 0 ≤ a r) (hs : s ≤ M) : growth a s ≤ growth a M := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [growth_add]
  have g1 := growth_ge_one fun r hr => h r (Nat.lt_of_lt_of_le hr hs)
  have g2 := growth_ge_one (a := fun r => a (s + r)) (s := t) fun r hr => h (s + r) (Nat.add_lt_add_left hr s)
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_left g2 (show 0 ≤ growth a s by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
  constructive_linarith

/-- **Equal totals grow alike**, however the steps are cut: if the steps a, with a surplus G, add up to no more than the steps b with a small
    credit g, then a's growth, times 1 + G, is at most b's, up to the credit and one small factor for each step.
    Formal: G + Σ a ≤ g + Σ b gives (1 + G)·∏(1 + a) ≤ (1 + g)·∏(1 + b)·(1 + 2cθ)^m when a ≤ θ and g, b ≤ c. -/
theorem growth_le_of_sum_le {a b : Nat → α} {c θ G : α} (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hG : 0 ≤ G) : ∀ (m n : Nat) (g : α), 0 ≤ g → g ≤ 2 * c →
    (∀ r, r < m → 0 ≤ a r ∧ a r ≤ θ ∧ a r ≤ c) → (∀ r, r < n → 0 ≤ b r ∧ b r ≤ c) → G + rsum a m ≤ g + rsum b n →
      (1 + G) * growth a m ≤ (1 + g) * growth b n * (1 + 2 * c * θ) ^ m
  | 0, n, g, g0, _, _, hb, h => by
    have g1 := growth_ge_sum fun r hr => (hb r hr).1
    have h : G + 0 ≤ g + rsum b n := h
    have s0 : 0 ≤ rsum b n := rsum_nonneg _ _ fun r hr => (hb r hr).1
    have p1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left g1 g0
    have p2 := OrderedFieldFacts.mul_nonneg g0 s0
    rw [OrderedFieldFacts.pow_zero]
    show (1 + G) * 1 ≤ _
    constructive_linarith
  | m + 1, n, g, g0, gc, ha, hb, h => by
    have h : G + (rsum a m + a m) ≤ g + rsum b n := h
    obtain ⟨x0, xθ, xc⟩ := ha m (Nat.lt_succ_self m)
    have cθ := OrderedFieldFacts.mul_nonneg hc hθ
    have pw : (0 : α) ≤ (1 + 2 * c * θ) ^ m := OrderedFieldFacts.pow_nonneg (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
    have gb := growth_ge_one fun r hr => (hb r hr).1
    have a1 : growth a (m + 1) = growth a m * (1 + a m) := rfl
    by_cases hx : a m ≤ g
    · have ih := growth_le_of_sum_le hc hθ hG m n (g - a m) (by constructive_linarith) (by constructive_linarith)
        (fun r hr => ha r (Nat.lt_succ_of_lt hr)) hb (by constructive_linarith)
      have k := OrderedFieldFacts.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + a m by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
      have q : (1 + (g - a m)) * (1 + a m) ≤ (1 + g) * (1 + 2 * c * θ) := by
        have q1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right gc x0
        have q2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left xθ hc
        have q3 := OrderedFieldFacts.mul_nonneg g0 cθ
        have q4 := OrderedFieldFacts.mul_self_nonneg (a m)
        constructive_linarith
      have r := OrderedFieldFacts.mul_le_mul_of_nonneg_left q (OrderedFieldFacts.mul_nonneg (show 0 ≤ growth b n by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith) pw)
      rw [a1, OrderedFieldFacts.pow_succ]; constructive_linarith
    · match n, hb, h, gb with
      | 0, _, h, _ =>
        have h : G + (rsum a m + a m) ≤ g + 0 := h
        have s0 : 0 ≤ rsum a m := rsum_nonneg _ _ fun r hr => (ha r (Nat.lt_succ_of_lt hr)).1
        exact absurd (show a m ≤ g by constructive_linarith) hx
      | n + 1, hb, h, _ =>
        have h : G + (rsum a m + a m) ≤ g + (rsum b n + b n) := h
        have hx := OrderedFieldFacts.lt_of_not_le hx
        obtain ⟨y0, yc⟩ := hb n (Nat.lt_succ_self n)
        have ih := growth_le_of_sum_le hc hθ hG (m + 1) n (g + b n) (by constructive_linarith) (by constructive_linarith) ha
          (fun r hr => hb r (Nat.lt_succ_of_lt hr)) (by show G + (rsum a m + a m) ≤ _; constructive_linarith)
        have q : 1 + (g + b n) ≤ (1 + g) * (1 + b n) := by have := OrderedFieldFacts.mul_nonneg g0 y0; constructive_linarith
        have gb' := growth_ge_one fun r hr => (hb r (Nat.lt_succ_of_lt hr)).1
        have pw' : (0 : α) ≤ (1 + 2 * c * θ) ^ (m + 1) := OrderedFieldFacts.pow_nonneg (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
        have r := OrderedFieldFacts.mul_le_mul_of_nonneg_right q (OrderedFieldFacts.mul_nonneg (show 0 ≤ growth b n by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith) pw')
        show _ ≤ (1 + g) * (growth b n * (1 + b n)) * _
        constructive_linarith
  termination_by m n => m + n

/-- What a pull along a step no longer than μ can be, when the needle is at most E/ρ long. -/
theorem pull_within (dirs : List ι) {w ρ μ E : α} {v Z : ι → α} (hw : 0 ≤ w) (hρ : 0 < ρ) (wρ : w ≤ ρ * ρ) (hμ : 0 < μ) (hE : 0 < E)
    (hv : dot dirs v v ≤ μ * μ) (hZ : ρ * ρ * dot dirs Z Z ≤ E * E) : Within (ρ * dot dirs v Z) (μ * E) ∧ Within (w * dot dirs v Z) (ρ * μ * E) := by
  have h : Within (dot dirs v fun i => ρ * Z i) (μ * E) := dot_within dirs hμ hE hv (by
    rw [dot_scale, dot_comm, dot_scale]; constructive_linarith)
  rw [dot_scale] at h
  refine ⟨h, ?_⟩
  have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left h.1 hw
  have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left h.2 hw
  have s := OrderedFieldFacts.mul_le_mul_of_nonneg_right wρ (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos hμ hE))
  constructor <;> refine OrderedFieldFacts.le_of_mul_le_mul_right (c := ρ) ?_ hρ <;> constructive_linarith

/-- **A reading grows no faster than its length allows**: by at most 1 + ρ·|v| at each step, at strength ρ. -/
theorem carry_within_growth (dirs : List ι) {w ρ : α} {v : Nat → ι → α} {μ : Nat → α} {M : Nat} (hw : 0 ≤ w) (hρ : 0 < ρ) (wρ : w ≤ ρ * ρ)
    (hμ : ∀ r, r < M → 0 < μ r) (hv : ∀ r, r < M → dot dirs (v r) (v r) ≤ μ r * μ r) : ∀ s, s ≤ M →
      Within (carry dirs w v still s).1 (growth (fun r => ρ * μ r) s) ∧
        ρ * ρ * dot dirs (carry dirs w v still s).2 (carry dirs w v still s).2 ≤ growth (fun r => ρ * μ r) s * growth (fun r => ρ * μ r) s
  | 0, _ => by
    refine ⟨⟨?_, OrderedFieldFacts.le_refl⟩, ?_⟩
    · show -(1 : α) ≤ 1; have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
    · show ρ * ρ * dot dirs (fun _ => 0) (fun _ => 0) ≤ 1 * 1
      rw [dot_zero]; have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
  | s + 1, hs => by
    obtain ⟨h1, h2⟩ := carry_within_growth dirs hw hρ wρ hμ hv s (Nat.le_of_succ_le hs)
    have E1 := growth_ge_one (a := fun r => ρ * μ r) (s := s) fun r hr => OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos hρ (hμ r (Nat.lt_trans hr hs)))
    simp only [carry, pull, growth]
    generalize growth (fun r => ρ * μ r) s = E at *
    generalize (carry dirs w v still s).1 = y at *
    generalize (carry dirs w v still s).2 = Z at *
    have E0 : 0 < E := OrderedFieldFacts.lt_of_lt_of_le OrderedFieldFacts.zero_lt_one E1
    have hm := hμ s hs
    obtain ⟨p1, p2⟩ := pull_within dirs hw hρ wρ hm E0 (hv s hs) h2
    refine ⟨?_, ?_⟩
    · unfold Within at h1 p2 ⊢; constructor <;> constructive_linarith
    · have e := dot_square dirs Z (v s) 1 y
      rw [show (fun i => Z i + y * v s i) = fun i => 1 * Z i + y * v s i from funext fun i => by constructive_ring, e, dot_comm dirs Z (v s)]
      have q1 := (h1.mul p1).2
      have yy : y * y ≤ E * E := (h1.mul h1).2
      have ρρ := OrderedFieldFacts.mul_self_nonneg ρ
      have q2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (hv s hs) (OrderedFieldFacts.mul_nonneg ρρ (OrderedFieldFacts.mul_self_nonneg y))
      have q3 := OrderedFieldFacts.mul_le_mul_of_nonneg_right yy (OrderedFieldFacts.mul_nonneg ρρ (OrderedFieldFacts.mul_self_nonneg (μ s)))
      have q4 := OrderedFieldFacts.mul_le_mul_of_nonneg_left q1 (OrderedFieldFacts.le_of_lt hρ)
      constructive_linarith

end Bounds
/-! ## 4. A paced walk at one strength -/

section Paced
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **paced**: M steps that never stop and turn gently, with a length written down for each: at least lam, at most mu, both fractions.
    One step differs from the next by at most κ, which is at most ζ/2 of a step. -/
structure Paced (dirs : List ι) (v : Nat → ι → α) (M : Nat) (κ ζ : α) (lam mu : Nat → α) : Prop where
  turn_pos : 0 < κ
  uneven_nonneg : 0 ≤ ζ
  never_stops : ∀ s, s < M → 0 < lam s
  at_least : ∀ s, s < M → lam s * lam s ≤ dot dirs (v s) (v s)
  at_most : ∀ s, s < M → dot dirs (v s) (v s) ≤ mu s * mu s
  lam_le_mu : ∀ s, s < M → lam s ≤ mu s
  mu_le : ∀ s, s < M → mu s ≤ 2 * lam s
  turns_gently : ∀ s, s + 1 < M → dot dirs (fun i => v (s + 1) i - v s i) (fun i => v (s + 1) i - v s i) ≤ κ * κ
  even : ∀ s, s + 1 < M → lam (s + 1) ≤ (1 + ζ) * lam s
  slight : ∀ s, s < M → 2 * κ ≤ ζ * lam s

/-- The last steps of a paced walk are a paced walk. -/
theorem Paced.rest {dirs : List ι} {v : Nat → ι → α} {M : Nat} {κ ζ : α} {lam mu : Nat → α} (H : Paced dirs v M κ ζ lam mu) (s : Nat) :
    Paced dirs (fun r => v (s + r)) (M - s) κ ζ (fun r => lam (s + r)) (fun r => mu (s + r)) := by
  have lt : ∀ {r}, r < M - s → s + r < M := fun h => by constructive_linarith
  exact {
    turn_pos := H.turn_pos, uneven_nonneg := H.uneven_nonneg
    never_stops := fun r h => H.never_stops _ (lt h), at_least := fun r h => H.at_least _ (lt h), at_most := fun r h => H.at_most _ (lt h)
    lam_le_mu := fun r h => H.lam_le_mu _ (lt h), mu_le := fun r h => H.mu_le _ (lt h)
    turns_gently := fun r h => H.turns_gently (s + r) (lt h), even := fun r h => H.even (s + r) (lt h), slight := fun r h => H.slight _ (lt h) }

/-- **fits**: a strength at which a paced walk pulls harder than it turns, and a cut fine enough for it. The squared strength w lies between
    ρ² and ρ'². -/
structure Fits (M : Nat) (κ : α) (lam mu : Nat → α) (w ρ ρ' η : α) : Prop where
  strength : 0 < ρ
  below : ρ * ρ ≤ w
  above : w ≤ ρ' * ρ'
  close : ρ ≤ ρ'
  strong : ∀ s, s < M → 4 * κ ≤ ρ * (lam s * lam s)
  fine : ∀ s, s < M → ρ' * (ρ' * mu s * 2) ≤ ρ
  second : ∀ s, s < M → w * (mu s * mu s) ≤ η
  seconds : (M : α) * η ≤ 3

theorem Fits.rest {M : Nat} {κ : α} {lam mu : Nat → α} {w ρ ρ' η : α} (F : Fits M κ lam mu w ρ ρ' η) (hη : 0 ≤ η) (s : Nat) :
    Fits (M - s) κ (fun r => lam (s + r)) (fun r => mu (s + r)) w ρ ρ' η := by
  have lt : ∀ {r}, r < M - s → s + r < M := fun h => by constructive_linarith
  exact {
    strength := F.strength, below := F.below, above := F.above, close := F.close
    strong := fun r h => F.strong _ (lt h), fine := fun r h => F.fine _ (lt h), second := fun r h => F.second _ (lt h)
    seconds := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le (Nat.sub_le M s)) hη) F.seconds }

variable {dirs : List ι} {v : Nat → ι → α} {M : Nat} {κ ζ : α} {lam mu : Nat → α} {w ρ ρ' η : α}

/-- One step of a paced walk, from a reading whose needle does not point back. -/
theorem Paced.one_step (H : Paced dirs v M κ ζ lam mu) (F : Fits M κ lam mu w ρ ρ' η) (s : Nat) (hs : s < M) {y : α} {Z : ι → α} (y1 : 1 ≤ y)
    (forward : 0 ≤ dot dirs (v s) Z) (needle : w * dot dirs Z Z ≤ (1 + (s : α) * η) * (y * y)) :
    y ≤ y + w * dot dirs (v s) Z ∧ y + w * dot dirs (v s) Z ≤ 2 * y ∧ y * (lam s * lam s) ≤ dot dirs (v s) (fun i => Z i + y * v s i) ∧
      w * dot dirs (fun i => Z i + y * v s i) (fun i => Z i + y * v s i)
        ≤ (1 + ((s + 1 : Nat) : α) * η) * ((y + w * dot dirs (v s) Z) * (y + w * dot dirs (v s) Z)) := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have y0 : 0 < y := OrderedFieldFacts.lt_of_lt_of_le one0 y1
  have ρ0 := F.strength
  have ρ'0 : 0 < ρ' := OrderedFieldFacts.lt_of_lt_of_le ρ0 F.close
  have w0 : 0 ≤ w := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_self_nonneg ρ) F.below
  have l0 := H.never_stops s hs
  have m0 : 0 < mu s := OrderedFieldFacts.lt_of_lt_of_le l0 (H.lam_le_mu s hs)
  have yy := OrderedFieldFacts.mul_pos y0 y0
  have η0 : 0 ≤ η := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_nonneg w0 (OrderedFieldFacts.mul_self_nonneg (mu s))) (F.second s hs)
  have s0 : (0 : α) ≤ (s : α) := OrderedFieldFacts.natCast_nonneg
  have small : (s : α) * η ≤ 3 := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_of_lt hs)) η0) F.seconds
  have Z4 : w * dot dirs Z Z ≤ 4 * (y * y) := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right small (OrderedFieldFacts.le_of_lt yy); constructive_linarith
  have wq := OrderedFieldFacts.mul_nonneg w0 forward
  have pull1 : ρ * dot dirs (v s) Z ≤ mu s * (2 * y) := by
    refine (pull_within dirs (OrderedFieldFacts.mul_self_nonneg ρ) ρ0 OrderedFieldFacts.le_refl m0 (show 0 < 2 * y by constructive_linarith) (H.at_most s hs) ?_).1.2
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right F.below (dot_self_nonneg dirs Z); constructive_linarith
  have pull2 : w * dot dirs (v s) Z ≤ y := by
    refine OrderedFieldFacts.le_of_mul_le_mul_right (c := ρ) ?_ ρ0
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left pull1 w0
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_right F.above (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos m0 (show 0 < 2 * y by constructive_linarith)))
    have c := OrderedFieldFacts.mul_le_mul_of_nonneg_right (F.fine s hs) (OrderedFieldFacts.le_of_lt y0)
    constructive_linarith
  refine ⟨by constructive_linarith, by constructive_linarith, ?_, ?_⟩
  · rw [dot_step]
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (H.at_least s hs) (OrderedFieldFacts.le_of_lt y0); constructive_linarith
  · have e := dot_square dirs Z (v s) 1 y
    rw [show (fun i => Z i + y * v s i) = fun i => 1 * Z i + y * v s i from funext fun i => by constructive_ring, e, dot_comm dirs Z (v s),
      OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    generalize dot dirs (v s) Z = q at *
    have p1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (H.at_most s hs) (OrderedFieldFacts.mul_nonneg w0 (OrderedFieldFacts.le_of_lt yy))
    have p2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (F.second s hs) (OrderedFieldFacts.le_of_lt yy)
    have ywq := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt y0) wq
    have t0 : 0 ≤ ((s : α) + 1) * η := OrderedFieldFacts.mul_nonneg (by constructive_linarith) η0
    have p3 := OrderedFieldFacts.mul_nonneg t0 ywq
    have p4 := OrderedFieldFacts.mul_nonneg (show 0 ≤ 1 + ((s : α) + 1) * η by constructive_linarith) (OrderedFieldFacts.mul_self_nonneg (w * q))
    constructive_linarith

/-- The needle of a paced walk never points back, and stays close to the size. -/
theorem Paced.invariant (H : Paced dirs v M κ ζ lam mu) (F : Fits M κ lam mu w ρ ρ' η) : ∀ s, s < M →
    1 ≤ (carry dirs w v still s).1 ∧ 0 ≤ dot dirs (v s) (carry dirs w v still s).2 ∧
      w * dot dirs (carry dirs w v still s).2 (carry dirs w v still s).2 ≤ (1 + (s : α) * η) * ((carry dirs w v still s).1 * (carry dirs w v still s).1)
  | 0, _ => by
    have one0 := OrderedFieldFacts.zero_lt_one (α := α)
    refine ⟨OrderedFieldFacts.le_refl, ?_, ?_⟩
    · show 0 ≤ dot dirs (v 0) (fun _ => 0); rw [dot_zero]; exact OrderedFieldFacts.le_refl
    · show w * dot dirs (fun _ => 0) (fun _ => 0) ≤ (1 + ((0 : Nat) : α) * η) * (1 * 1)
      rw [dot_zero, Semiring.natCast_zero]; constructive_linarith
  | s + 1, hs => by
    have hs' := Nat.lt_of_succ_lt hs
    obtain ⟨y1, fwd, ndl⟩ := H.invariant F s hs'
    obtain ⟨a1, a2, a3, a4⟩ := H.one_step F s hs' y1 fwd ndl
    simp only [carry, pull]
    generalize (carry dirs w v still s).1 = y at *
    generalize (carry dirs w v still s).2 = Z at *
    refine ⟨by constructive_linarith, ?_, a4⟩
    have one0 := OrderedFieldFacts.zero_lt_one (α := α)
    have η0 : 0 ≤ η := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_self_nonneg ρ) F.below) (OrderedFieldFacts.mul_self_nonneg (mu s))) (F.second s hs')
    have small : ((s + 1 : Nat) : α) * η ≤ 3 := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_of_lt hs)) η0) F.seconds
    generalize hy' : y + w * dot dirs (v s) Z = y' at *
    have y'0 : 0 < y' := by constructive_linarith
    have Z4 : ρ * ρ * dot dirs (fun i => Z i + y * v s i) (fun i => Z i + y * v s i) ≤ 2 * y' * (2 * y') := by
      have p := OrderedFieldFacts.mul_le_mul_of_nonneg_right F.below (dot_self_nonneg dirs fun i => Z i + y * v s i)
      have q := OrderedFieldFacts.mul_le_mul_of_nonneg_right small (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos y'0 y'0))
      constructive_linarith
    have turn := (pull_within dirs (OrderedFieldFacts.mul_self_nonneg ρ) F.strength OrderedFieldFacts.le_refl H.turn_pos (show 0 < 2 * y' by constructive_linarith) (H.turns_gently s hs) Z4).1.1
    have e : dot dirs (v (s + 1)) (fun i => Z i + y * v s i)
        = dot dirs (fun i => v (s + 1) i - v s i) (fun i => Z i + y * v s i) + dot dirs (v s) (fun i => Z i + y * v s i) := by
      rw [← dot_add_left]; congr 1; funext i; constructive_ring
    rw [e]
    refine OrderedFieldFacts.le_of_mul_le_mul_right (c := ρ) ?_ F.strength
    have p1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left a3 (OrderedFieldFacts.le_of_lt F.strength)
    have p2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (F.strong s hs') (show 0 ≤ y by constructive_linarith)
    have p3 := OrderedFieldFacts.mul_le_mul_of_nonneg_left a2 (OrderedFieldFacts.le_of_lt H.turn_pos)
    constructive_linarith

/-- After the last step too, the size is at least 1 and the needle stays close to it. -/
theorem Paced.at_end (H : Paced dirs v M κ ζ lam mu) (F : Fits M κ lam mu w ρ ρ' η) :
    1 ≤ (carry dirs w v still M).1 ∧
      w * dot dirs (carry dirs w v still M).2 (carry dirs w v still M).2 ≤ (1 + (M : α) * η) * ((carry dirs w v still M).1 * (carry dirs w v still M).1) := by
  match M, H, F with
  | 0, _, _ =>
    have one0 := OrderedFieldFacts.zero_lt_one (α := α)
    refine ⟨OrderedFieldFacts.le_refl, ?_⟩
    show w * dot dirs (fun _ => 0) (fun _ => 0) ≤ (1 + ((0 : Nat) : α) * η) * (1 * 1)
    rw [dot_zero, Semiring.natCast_zero]; constructive_linarith
  | s + 1, H, F =>
    obtain ⟨y1, fwd, ndl⟩ := H.invariant F s (Nat.lt_succ_self s)
    obtain ⟨a1, _, _, a4⟩ := H.one_step F s (Nat.lt_succ_self s) y1 fwd ndl
    exact ⟨OrderedFieldFacts.le_trans y1 a1, a4⟩

/-- The size and the pull together lose at most a factor 1 + ζ at each turn. -/
theorem Paced.keeps_up (H : Paced dirs v M κ ζ lam mu) (F : Fits M κ lam mu w ρ ρ' η) : ∀ s, s < M →
    growth (fun r => ρ * lam r) (s + 1) * lam s
      ≤ (1 + ζ) ^ s * (lam s * (carry dirs w v still (s + 1)).1 + ρ * dot dirs (v s) (carry dirs w v still (s + 1)).2) := by
  -- a step taken from what holds before it
  have step : ∀ s, s < M → ∀ {g f : α}, 0 ≤ f → g * lam s ≤ f * (lam s * (carry dirs w v still s).1 + ρ * dot dirs (v s) (carry dirs w v still s).2) →
      g * (1 + ρ * lam s) * lam s ≤ f * (lam s * (carry dirs w v still (s + 1)).1 + ρ * dot dirs (v s) (carry dirs w v still (s + 1)).2) := by
    intro s hs g f f0 h
    obtain ⟨y1, fwd, _⟩ := H.invariant F s hs
    simp only [carry, pull]
    rw [dot_step]
    generalize (carry dirs w v still s).1 = y at *
    generalize dot dirs (v s) (carry dirs w v still s).2 = q at *
    have l0 := H.never_stops s hs
    have r0 := OrderedFieldFacts.mul_pos F.strength l0
    have y0 : 0 ≤ y := by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + ρ * lam s by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_right F.below (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt l0) fwd)
    have c := OrderedFieldFacts.mul_le_mul_of_nonneg_left (H.at_least s hs) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt F.strength) y0)
    have d := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show (lam s * y + ρ * q) * (1 + ρ * lam s) ≤ lam s * (y + w * q) + ρ * (q + y * dot dirs (v s) (v s)) by constructive_linarith) f0
    constructive_linarith
  intro s
  induction s with
  | zero =>
    intro hs
    refine step 0 hs (g := 1) (by rw [OrderedFieldFacts.pow_zero]; exact OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) ?_
    show 1 * lam 0 ≤ (1 + ζ) ^ 0 * (lam 0 * 1 + ρ * dot dirs (v 0) (fun _ => 0))
    rw [dot_zero, OrderedFieldFacts.pow_zero]; constructive_linarith
  | succ s ih =>
    intro hs
    have hs' := Nat.lt_of_succ_lt hs
    have ih := ih hs'
    have ζ0 := H.uneven_nonneg
    have one0 := OrderedFieldFacts.zero_lt_one (α := α)
    have f0 : (0 : α) ≤ (1 + ζ) ^ s := OrderedFieldFacts.pow_nonneg (by constructive_linarith)
    refine step (s + 1) hs (OrderedFieldFacts.pow_nonneg (by constructive_linarith)) ?_
    obtain ⟨y1, fwd, ndl⟩ := H.invariant F (s + 1) hs
    have η0 : 0 ≤ η := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_self_nonneg ρ) F.below) (OrderedFieldFacts.mul_self_nonneg (mu s))) (F.second s hs')
    have small : ((s + 1 : Nat) : α) * η ≤ 3 := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le (Nat.le_of_lt hs)) η0) F.seconds
    generalize (carry dirs w v still (s + 1)).1 = y at *
    generalize (carry dirs w v still (s + 1)).2 = Z at *
    generalize growth (fun r => ρ * lam r) (s + 1) = g at *
    have y0 : 0 < y := by constructive_linarith
    have Z4 : ρ * ρ * dot dirs Z Z ≤ 2 * y * (2 * y) := by
      have p := OrderedFieldFacts.mul_le_mul_of_nonneg_right F.below (dot_self_nonneg dirs Z)
      have q := OrderedFieldFacts.mul_le_mul_of_nonneg_right small (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos y0 y0))
      constructive_linarith
    have turn := (pull_within dirs (OrderedFieldFacts.mul_self_nonneg ρ) F.strength OrderedFieldFacts.le_refl H.turn_pos (show 0 < 2 * y by constructive_linarith) (H.turns_gently s hs) Z4).1.1
    have e : dot dirs (v (s + 1)) Z = dot dirs (fun i => v (s + 1) i - v s i) Z + dot dirs (v s) Z := by
      rw [← dot_add_left]; congr 1; funext i; constructive_ring
    have before : ρ * dot dirs (v s) Z ≤ ρ * dot dirs (v (s + 1)) Z + κ * (2 * y) := by rw [e]; constructive_linarith
    have l0 := H.never_stops s hs'
    have l1 := H.never_stops (s + 1) hs
    have slight := OrderedFieldFacts.mul_le_mul_of_nonneg_right (H.slight s hs') (OrderedFieldFacts.le_of_lt y0)
    have ρq := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt F.strength) fwd
    have ev := H.even s hs
    generalize ρ * dot dirs (v (s + 1)) Z = q at *
    generalize ρ * dot dirs (v s) Z = q' at *
    generalize lam (s + 1) = l' at *
    refine OrderedFieldFacts.le_of_mul_le_mul_right (c := lam s) ?_ l0
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_right ih (OrderedFieldFacts.le_of_lt l1)
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show q' * l' ≤ (q + ζ * lam s * y) * l' from
      OrderedFieldFacts.mul_le_mul_of_nonneg_right (by constructive_linarith) (OrderedFieldFacts.le_of_lt l1)) f0
    have c := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.mul_le_mul_of_nonneg_left ev ρq) f0
    rw [OrderedFieldFacts.pow_succ]
    constructive_linarith

/-- **A paced walk grows as fast as its length allows**, up to a factor for its turning that is the same at every strength. -/
theorem Paced.growth_le (H : Paced dirs v M κ ζ lam mu) (F : Fits M κ lam mu w ρ ρ' η) :
    growth (fun r => ρ * lam r) M ≤ 5 * (1 + ζ) ^ M * (carry dirs w v still M).1 := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  match M, H, F with
  | 0, _, _ =>
    show (1 : α) ≤ 5 * (1 + ζ) ^ 0 * 1
    rw [OrderedFieldFacts.pow_zero]; constructive_linarith
  | s + 1, H, F =>
    have hs := Nat.lt_succ_self s
    have k := H.keeps_up F s hs
    obtain ⟨y1, ndl⟩ := H.at_end F
    have ζ0 := H.uneven_nonneg
    have f0 : (0 : α) ≤ (1 + ζ) ^ s := OrderedFieldFacts.pow_nonneg (by constructive_linarith)
    generalize (carry dirs w v still (s + 1)).1 = y at *
    generalize (carry dirs w v still (s + 1)).2 = Z at *
    have y0 : 0 < y := by constructive_linarith
    have l0 := H.never_stops s hs
    have m0 : 0 < mu s := OrderedFieldFacts.lt_of_lt_of_le l0 (H.lam_le_mu s hs)
    have Z4 : ρ * ρ * dot dirs Z Z ≤ 2 * y * (2 * y) := by
      have p := OrderedFieldFacts.mul_le_mul_of_nonneg_right F.below (dot_self_nonneg dirs Z)
      have q := OrderedFieldFacts.mul_le_mul_of_nonneg_right F.seconds (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos y0 y0))
      constructive_linarith
    have pull := (pull_within dirs (OrderedFieldFacts.mul_self_nonneg ρ) F.strength OrderedFieldFacts.le_refl m0 (show 0 < 2 * y by constructive_linarith) (H.at_most s hs) Z4).1.2
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_right (H.mu_le s hs) (OrderedFieldFacts.le_of_lt y0)
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show lam s * y + ρ * dot dirs (v s) Z ≤ 5 * (lam s * y) by constructive_linarith) f0
    refine OrderedFieldFacts.le_of_mul_le_mul_right (c := lam s) ?_ l0
    have c := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg f0 ζ0) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos l0 y0))
    rw [OrderedFieldFacts.pow_succ]
    constructive_linarith

end Paced
/-! ## 5. Two walks with one far end stay side by side -/

section Pair
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

theorem dot_square_three (dirs : List ι) (x y z : ι → α) (p q r : α) :
    dot dirs (fun i => p * x i + q * y i + r * z i) (fun i => p * x i + q * y i + r * z i)
      = p * p * dot dirs x x + q * q * dot dirs y y + r * r * dot dirs z z + 2 * (p * q) * dot dirs x y + 2 * (p * r) * dot dirs z x + 2 * (q * r) * dot dirs z y := by
  have e := dot_square dirs (fun i => p * x i + q * y i) z 1 r
  rw [show (fun i => p * x i + q * y i + r * z i) = fun i => 1 * (p * x i + q * y i) + r * z i from funext fun i => by constructive_ring, e, dot_square,
    dot_comm dirs _ z, show dot dirs z (fun i => p * x i + q * y i) = p * dot dirs z x + q * dot dirs z y by
      rw [← dot_scale, dot_step]]
  constructive_ring

/-- **Two readings that both pair small with a third pair small with each other**, whatever the size S of the third.
    Plain words: seen from the start, if two places lie close to the way to one far place, and equally far along, they lie close together.
    Formal: with needles inside the cone up to σ, ⟨x, y⟩·S ≤ 2·(A·⟨p, y⟩ + B·⟨p, x⟩) + 3σ·A·B·S. Standard terms: a four-point condition for
    hyperbolic space, by one completed square. -/
theorem pairing_four_points (dirs : List ι) {w σ : α} (hw : 0 ≤ w) {x y p : α × (ι → α)} (hA : 0 < x.1) (hB : 0 < y.1) (hS : 0 < p.1)
    (hx : w * dot dirs x.2 x.2 ≤ (1 + σ) * (x.1 * x.1)) (hy : w * dot dirs y.2 y.2 ≤ (1 + σ) * (y.1 * y.1))
    (hp : w * dot dirs p.2 p.2 ≤ (1 + σ) * (p.1 * p.1)) :
    pairing dirs w x y * p.1 ≤ 2 * (x.1 * pairing dirs w p y + y.1 * pairing dirs w p x) + 3 * (σ * (x.1 * y.1)) * p.1 := by
  have sq := OrderedFieldFacts.mul_nonneg hw (dot_self_nonneg dirs fun i => p.1 * y.1 * x.2 i + p.1 * x.1 * y.2 i + -(2 * (x.1 * y.1)) * p.2 i)
  rw [dot_square_three] at sq
  unfold pairing
  generalize x.1 = A at *
  generalize y.1 = B at *
  generalize p.1 = S at *
  have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left hx (OrderedFieldFacts.mul_self_nonneg (S * B))
  have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left hy (OrderedFieldFacts.mul_self_nonneg (S * A))
  have c := OrderedFieldFacts.mul_le_mul_of_nonneg_left hp (OrderedFieldFacts.mul_self_nonneg (2 * (A * B)))
  refine OrderedFieldFacts.le_of_mul_le_mul_right (c := A * B * S) ?_ (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hA hB) hS)
  constructive_linarith

/-- Taking the same t steps changes a pairing by little, when both sizes stay under E. -/
theorem pairing_carry_within (dirs : List ι) {w ρ η E : α} {v : Nat → ι → α} {μ : Nat → α} {a b : α × (ι → α)} (hw : 0 ≤ w) (hρ : 0 < ρ) (wρ : w ≤ ρ * ρ)
    (hE : 0 < E) : ∀ t, (∀ r, r < t → 0 < μ r ∧ dot dirs (v r) (v r) ≤ μ r * μ r ∧ w * (μ r * μ r) ≤ η) →
      (∀ r, r < t → Within (carry dirs w v a r).1 E ∧ ρ * ρ * dot dirs (carry dirs w v a r).2 (carry dirs w v a r).2 ≤ E * E) →
      (∀ r, r < t → Within (carry dirs w v b r).1 E ∧ ρ * ρ * dot dirs (carry dirs w v b r).2 (carry dirs w v b r).2 ≤ E * E) →
      Within (pairing dirs w (carry dirs w v a t) (carry dirs w v b t) - pairing dirs w a b) ((t : α) * (2 * (η * (E * E))))
  | 0, _, _, _ => by
    show -(((0 : Nat) : α) * _) ≤ pairing dirs w a b - pairing dirs w a b ∧ pairing dirs w a b - pairing dirs w a b ≤ ((0 : Nat) : α) * _
    rw [Semiring.natCast_zero]; constructor <;> constructive_linarith
  | t + 1, h, ha, hb => by
    have ih := pairing_carry_within dirs hw hρ wρ hE t (fun r hr => h r (Nat.lt_succ_of_lt hr)) (fun r hr => ha r (Nat.lt_succ_of_lt hr)) (fun r hr => hb r (Nat.lt_succ_of_lt hr))
    obtain ⟨m0, hv, hη⟩ := h t (Nat.lt_succ_self t)
    obtain ⟨a1, a2⟩ := ha t (Nat.lt_succ_self t)
    obtain ⟨b1, b2⟩ := hb t (Nat.lt_succ_self t)
    simp only [carry]
    rw [pairing_step, OrderedFieldFacts.natCast_add, Semiring.natCast_one]
    generalize carry dirs w v a t = x at *
    generalize carry dirs w v b t = y at *
    have p := (pull_within dirs hw hρ wρ m0 hE hv a2).1.mul (pull_within dirs hw hρ wρ m0 hE hv b2).1
    have EE := OrderedFieldFacts.mul_self_nonneg E
    have second := OrderedFieldFacts.mul_le_mul_of_nonneg_right hη EE
    -- w²·(v·X)(v·Y) is within w·μ²·E²
    have q : Within (w * (w * (dot dirs (v t) x.2 * dot dirs (v t) y.2))) (η * (E * E)) := by
      have ww := OrderedFieldFacts.mul_le_mul_of_nonneg_left wρ hw
      have M0 : 0 ≤ μ t * E * (μ t * E) := OrderedFieldFacts.mul_self_nonneg _
      have r := OrderedFieldFacts.mul_le_mul_of_nonneg_right wρ M0
      have ρρ := OrderedFieldFacts.mul_pos hρ hρ
      have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left p.1 (OrderedFieldFacts.mul_nonneg hw hw)
      have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left p.2 (OrderedFieldFacts.mul_nonneg hw hw)
      have r' := OrderedFieldFacts.mul_le_mul_of_nonneg_left r hw
      have s' := OrderedFieldFacts.mul_le_mul_of_nonneg_left second (OrderedFieldFacts.le_of_lt ρρ)
      constructor <;> refine OrderedFieldFacts.le_of_mul_le_mul_right (c := ρ * ρ) ?_ ρρ <;> constructive_linarith
    have r : Within (w * (dot dirs (v t) (v t) * (x.1 * y.1))) (η * (E * E)) := by
      have xy := a1.mul b1
      have d0 := dot_self_nonneg dirs (v t)
      have wd := OrderedFieldFacts.mul_nonneg hw d0
      have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left xy.1 wd
      have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left xy.2 wd
      have k := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.mul_le_mul_of_nonneg_left hv hw) EE
      constructor <;> constructive_linarith
    unfold Within at ih q r ⊢
    constructor <;> constructive_linarith

end Pair
/-! ## 6. The strength of there and back stays bounded -/

section Bounded
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- The growth of the last steps is at most the growth of them all. -/
theorem growth_rest_le {a : Nat → α} {s M : Nat} (h : ∀ r, r < M → 0 ≤ a r) (hs : s ≤ M) : growth (fun r => a (s + r)) (M - s) ≤ growth a M := by
  have e := growth_add a s (M - s)
  rw [show s + (M - s) = M by constructive_linarith] at e
  have g1 := growth_ge_one fun r hr => h r (Nat.lt_of_lt_of_le hr hs)
  have g2 := growth_ge_one (a := fun r => a (s + r)) (s := M - s) fun r hr => h (s + r) (by constructive_linarith)
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_right g1 (show 0 ≤ growth (fun r => a (s + r)) (M - s) by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
  rw [e]; constructive_linarith

/-- A walk and one strength, with every bound the two walks share. -/
structure Ready (dirs : List ι) (v : Nat → ι → α) (M : Nat) (κ ζ : α) (lam mu : Nat → α) (w ρ ρ' η E G c θ : α) : Prop where
  paced : Paced dirs v M κ ζ lam mu
  fits : Fits M κ lam mu w ρ ρ' η
  second_nonneg : 0 ≤ η
  under : growth (fun r => ρ' * mu r) M ≤ E
  seconds : (M : α) * (2 * (η * (E * E))) ≤ 1
  turning : (1 + ζ) ^ M ≤ G
  credit_nonneg : 0 ≤ c
  credit_le : c ≤ 1
  width_nonneg : 0 ≤ θ
  narrow : ∀ r, r < M → ρ' * mu r ≤ θ ∧ ρ' * mu r ≤ c
  extra : (1 + 2 * c * θ) ^ M ≤ 2

variable {dirs : List ι} {v v' : Nat → ι → α} {M M' : Nat} {κ ζ κ' ζ' : α} {lam mu lam' mu' : Nat → α} {w ρ ρ' η E G c θ : α}

theorem Ready.pos (H : Ready dirs v M κ ζ lam mu w ρ ρ' η E G c θ) : 0 < ρ' ∧ 0 ≤ w ∧ (∀ r, r < M → 0 < mu r) ∧ (∀ r, r < M → 0 ≤ ρ' * mu r) ∧
    (∀ r, r < M → 0 ≤ ρ * lam r ∧ ρ * lam r ≤ ρ' * mu r) := by
  have ρ0 := H.fits.strength
  have ρ'0 : 0 < ρ' := OrderedFieldFacts.lt_of_lt_of_le ρ0 H.fits.close
  have m0 : ∀ r, r < M → 0 < mu r := fun r hr => OrderedFieldFacts.lt_of_lt_of_le (H.paced.never_stops r hr) (H.paced.lam_le_mu r hr)
  refine ⟨ρ'0, OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_self_nonneg ρ) H.fits.below, m0,
    fun r hr => OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos ρ'0 (m0 r hr)), fun r hr => ⟨OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos ρ0 (H.paced.never_stops r hr)), ?_⟩⟩
  exact OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left (H.paced.lam_le_mu r hr) (OrderedFieldFacts.le_of_lt ρ0))
    (OrderedFieldFacts.mul_le_mul_of_nonneg_right H.fits.close (OrderedFieldFacts.le_of_lt (m0 r hr)))

/-- The reading of the first s steps. -/
theorem Ready.head (H : Ready dirs v M κ ζ lam mu w ρ ρ' η E G c θ) (s : Nat) (hs : s ≤ M) :
    Within (carry dirs w v still s).1 (growth (fun r => ρ' * mu r) s) ∧ Within (carry dirs w v still s).1 E ∧
      ρ' * ρ' * dot dirs (carry dirs w v still s).2 (carry dirs w v still s).2 ≤ E * E := by
  obtain ⟨ρ'0, w0, m0, a0, _⟩ := H.pos
  obtain ⟨h1, h2⟩ := carry_within_growth dirs w0 ρ'0 H.fits.above m0 H.paced.at_most s hs
  have g := OrderedFieldFacts.le_trans (growth_mono a0 hs) H.under
  have g0 : 0 ≤ growth (fun r => ρ' * mu r) s := by unfold Within at h1; constructive_linarith
  have gg := OrderedFieldFacts.mul_le_mul_of_nonneg_right g g0
  have gg' := OrderedFieldFacts.mul_le_mul_of_nonneg_left g (OrderedFieldFacts.le_trans g0 g)
  exact ⟨h1, ⟨by have := h1.1; constructive_linarith, OrderedFieldFacts.le_trans h1.2 g⟩, by constructive_linarith⟩

/-- The reading of the steps after the first s, from a fresh start. -/
theorem Ready.tail (H : Ready dirs v M κ ζ lam mu w ρ ρ' η E G c θ) (s : Nat) (hs : s ≤ M) (t : Nat) (ht : t ≤ M - s) :
    Within (carry dirs w (fun r => v (s + r)) still t).1 (growth (fun r => ρ' * mu (s + r)) t) ∧ Within (carry dirs w (fun r => v (s + r)) still t).1 E ∧
      ρ' * ρ' * dot dirs (carry dirs w (fun r => v (s + r)) still t).2 (carry dirs w (fun r => v (s + r)) still t).2 ≤ E * E := by
  obtain ⟨ρ'0, w0, m0, a0, _⟩ := H.pos
  have lt : ∀ {r}, r < M - s → s + r < M := fun h => by constructive_linarith
  obtain ⟨h1, h2⟩ := carry_within_growth dirs w0 ρ'0 H.fits.above (M := M - s) (μ := fun r => mu (s + r)) (fun r h => m0 _ (lt h)) (fun r h => H.paced.at_most _ (lt h)) t ht
  have g := OrderedFieldFacts.le_trans (OrderedFieldFacts.le_trans (growth_mono (a := fun r => ρ' * mu (s + r)) (fun r h => a0 _ (lt h)) ht) (growth_rest_le a0 hs)) H.under
  have g0 : 0 ≤ growth (fun r => ρ' * mu (s + r)) t := by unfold Within at h1; constructive_linarith
  have gg := OrderedFieldFacts.mul_le_mul_of_nonneg_right g g0
  have gg' := OrderedFieldFacts.mul_le_mul_of_nonneg_left g (OrderedFieldFacts.le_trans g0 g)
  exact ⟨h1, ⟨by have := h1.1; constructive_linarith, OrderedFieldFacts.le_trans h1.2 g⟩, by constructive_linarith⟩

/-- The far end, seen from the reading of the last steps, is the reading of the first steps, up to 1. -/
theorem Ready.far_end (H : Ready dirs v M κ ζ lam mu w ρ ρ' η E G c θ) (s : Nat) (hs : s ≤ M) :
    pairing dirs w (carry dirs w v still M) (carry dirs w (fun r => v (s + r)) still (M - s)) ≤ (carry dirs w v still s).1 + 1 := by
  obtain ⟨ρ'0, w0, m0, a0, _⟩ := H.pos
  have lt : ∀ {r}, r < M - s → s + r < M := fun h => by constructive_linarith
  have E0 : 0 < E := OrderedFieldFacts.lt_of_lt_of_le OrderedFieldFacts.zero_lt_one (OrderedFieldFacts.le_trans (growth_ge_one a0) H.under)
  have h := pairing_carry_within dirs (v := fun r => v (s + r)) (μ := fun r => mu (s + r)) (η := η) (a := carry dirs w v still s) (b := still) w0 ρ'0 H.fits.above E0 (M - s)
    (fun r hr => ⟨m0 _ (lt hr), H.paced.at_most _ (lt hr), H.fits.second _ (lt hr)⟩)
    (fun r hr => by rw [← carry_add]; exact (H.head (s + r) (Nat.le_of_lt (lt hr))).2)
    (fun r hr => (H.tail s hs r (Nat.le_of_lt hr)).2)
  rw [← carry_add, show s + (M - s) = M by constructive_linarith] at h
  have e : pairing dirs w (carry dirs w v still s) still = (carry dirs w v still s).1 := by
    unfold pairing; show _ * 1 - w * dot dirs _ (fun _ => 0) = _; rw [dot_zero]; constructive_ring
  rw [e] at h
  have k := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le (α := α) (Nat.sub_le M s))
    (show 0 ≤ 2 * (η * (E * E)) from OrderedFieldFacts.ofNat_mul_nonneg 2 (OrderedFieldFacts.mul_nonneg H.second_nonneg (OrderedFieldFacts.mul_self_nonneg E)))
  have := h.2; have := H.seconds
  constructive_linarith

/-- Two sums that agree up to the credit c grow alike, up to a factor of 4, and a surplus on one side has to be paid for. -/
theorem growth_alike {a b : Nat → α} {c θ G : α} {m n N : Nat} (c0 : 0 ≤ c) (c1 : c ≤ 1) (θ0 : 0 ≤ θ) (hG : 0 ≤ G) (hN : m ≤ N) (h2 : (1 + 2 * c * θ) ^ N ≤ 2)
    (ha : ∀ r, r < m → 0 ≤ a r ∧ a r ≤ θ ∧ a r ≤ c) (hb : ∀ r, r < n → 0 ≤ b r ∧ b r ≤ c) (h : G + rsum a m ≤ c + rsum b n) :
    (1 + G) * growth a m ≤ 4 * growth b n := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have cθ : 0 ≤ 2 * c * θ := by have := OrderedFieldFacts.mul_nonneg c0 θ0; constructive_linarith
  have p : (1 + 2 * c * θ) ^ m ≤ 2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hN
    have p := GammaFractions.one_le_pow (show 1 ≤ 1 + 2 * c * θ by constructive_linarith) t
    have q : (0 : α) ≤ (1 + 2 * c * θ) ^ m := OrderedFieldFacts.pow_nonneg (by constructive_linarith)
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left p q
    rw [OrderedFieldFacts.pow_add] at h2; constructive_linarith
  have k := growth_le_of_sum_le c0 θ0 hG m n c c0 (by constructive_linarith) ha hb h
  have g1 := growth_ge_one fun r hr => (hb r hr).1
  have q := OrderedFieldFacts.mul_le_mul_of_nonneg_left p (OrderedFieldFacts.mul_nonneg (show 0 ≤ 1 + c by constructive_linarith) (show 0 ≤ growth b n by constructive_linarith))
  have r := OrderedFieldFacts.mul_le_mul_of_nonneg_right c1 (show 0 ≤ growth b n by constructive_linarith)
  constructive_linarith

/-- The two sizes in front and behind, one from each walk, multiply to at most a fixed multiple of the whole. -/
theorem Ready.sizes (H : Ready dirs v M κ ζ lam mu w ρ ρ' η E G c θ) (H' : Ready dirs v' M' κ' ζ' lam' mu' w ρ ρ' η E G c θ)
    {s s' : Nat} (hs : s ≤ M) (hs' : s' ≤ M')
    (front : rsum (fun r => ρ' * mu' r) s' ≤ c + rsum (fun r => ρ * lam r) s)
    (behind : rsum (fun r => ρ' * mu (s + r)) (M - s) ≤ c + rsum (fun r => ρ * lam (s + r)) (M - s)) :
    (carry dirs w (fun r => v (s + r)) still (M - s)).1 * (carry dirs w v' still s').1 ≤ 80 * G * (carry dirs w v still M).1 := by
  obtain ⟨_, _, _, a0, l0⟩ := H.pos
  obtain ⟨_, _, _, a0', _⟩ := H'.pos
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have lt : ∀ {r}, r < M - s → s + r < M := fun h => by constructive_linarith
  have bound : ∀ {a b : Nat → α} {m n N : Nat}, m ≤ N → (1 + 2 * c * θ) ^ N ≤ 2 → (∀ r, r < m → 0 ≤ a r ∧ a r ≤ θ ∧ a r ≤ c) → (∀ r, r < n → 0 ≤ b r ∧ b r ≤ c) →
      rsum a m ≤ c + rsum b n → growth a m ≤ 4 * growth b n := fun hN h2 ha hb h => by
    have := growth_alike H.credit_nonneg H.credit_le H.width_nonneg (G := 0) OrderedFieldFacts.le_refl hN h2 ha hb (by constructive_linarith)
    constructive_linarith
  have b1 := bound (a := fun r => ρ' * mu' r) (b := fun r => ρ * lam r) hs' H'.extra
    (fun r hr => ⟨a0' r (Nat.lt_of_lt_of_le hr hs'), H'.narrow r (Nat.lt_of_lt_of_le hr hs')⟩)
    (fun r hr => ⟨(l0 r (Nat.lt_of_lt_of_le hr hs)).1, OrderedFieldFacts.le_trans (l0 r (Nat.lt_of_lt_of_le hr hs)).2 (H.narrow r (Nat.lt_of_lt_of_le hr hs)).2⟩) front
  have b2 := bound (a := fun r => ρ' * mu (s + r)) (b := fun r => ρ * lam (s + r)) (Nat.sub_le M s) H.extra
    (fun r hr => ⟨a0 _ (lt hr), H.narrow _ (lt hr)⟩)
    (fun r hr => ⟨(l0 _ (lt hr)).1, OrderedFieldFacts.le_trans (l0 _ (lt hr)).2 (H.narrow _ (lt hr)).2⟩) behind
  have t1 := (H.tail s hs (M - s) (Nat.le_refl _)).1.2
  have t2 := (H'.head s' hs').1.2
  have y1 := ((H.paced.rest s).at_end (H.fits.rest H.second_nonneg s)).1
  have whole := H.paced.growth_le H.fits
  have e := growth_add (fun r => ρ * lam r) s (M - s)
  rw [show s + (M - s) = M by constructive_linarith] at e
  rw [e] at whole
  have g1 := growth_ge_one fun r hr => (l0 r (Nat.lt_of_lt_of_le hr hs)).1
  have g2 := growth_ge_one (a := fun r => ρ * lam (s + r)) (s := M - s) fun r hr => (l0 _ (lt hr)).1
  have S1 := (H.paced.at_end H.fits).1
  generalize (carry dirs w (fun r => v (s + r)) still (M - s)).1 = A at *
  generalize (carry dirs w v' still s').1 = B at *
  generalize (carry dirs w v still M).1 = S at *
  generalize growth (fun r => ρ * lam r) s = L1 at *
  generalize growth (fun r => ρ * lam (s + r)) (M - s) = L2 at *
  have p1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_trans t2 b1) (show 0 ≤ A by constructive_linarith)
  have p2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.le_trans t1 b2) (show 0 ≤ 4 * L1 by constructive_linarith)
  have p3 := OrderedFieldFacts.mul_le_mul_of_nonneg_right H.turning (show 0 ≤ S by constructive_linarith)
  constructive_linarith

/-- **There and back stays bounded at every strength** when two paced walks have the same far end and the same length behind them.
    Plain words: walk the rest of the first curve, then the rest of the second one backwards. If both curves have the same reading as a whole, and
    the two places are equally far along, then the reading of this walk is at most a fixed number, the same at every strength.
    Formal: ⟨x, y⟩ ≤ 1443·G for the readings x, y of the last steps. -/
theorem Ready.pairing_le (H : Ready dirs v M κ ζ lam mu w ρ ρ' η E G c θ) (H' : Ready dirs v' M' κ' ζ' lam' mu' w ρ ρ' η E G c θ)
    {s s' : Nat} (hs : s ≤ M) (hs' : s' ≤ M') {e : α} (e0 : 0 < e) (e1 : e * (E * (1 + ρ')) ≤ 1)
    (near : Within ((carry dirs w v still M).1 - (carry dirs w v' still M').1) e)
    (near' : dot dirs (fun i => (carry dirs w v still M).2 i - (carry dirs w v' still M').2 i) (fun i => (carry dirs w v still M).2 i - (carry dirs w v' still M').2 i) ≤ e * e)
    (front' : rsum (fun r => ρ' * mu' r) s' ≤ c + rsum (fun r => ρ * lam r) s)
    (behind : rsum (fun r => ρ' * mu (s + r)) (M - s) ≤ c + rsum (fun r => ρ * lam (s + r)) (M - s))
    (front : rsum (fun r => ρ' * mu r) s ≤ c + rsum (fun r => ρ * lam' r) s')
    (behind' : rsum (fun r => ρ' * mu' (s' + r)) (M' - s') ≤ c + rsum (fun r => ρ * lam' (s' + r)) (M' - s')) :
    pairing dirs w (carry dirs w (fun r => v (s + r)) still (M - s)) (carry dirs w (fun r => v' (s' + r)) still (M' - s')) ≤ 1443 * G := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  obtain ⟨ρ'0, w0, _, a0, _⟩ := H.pos
  have z1 := H.sizes H' hs hs' front' behind
  have z2 := H'.sizes H hs' hs front behind'
  have E1 := OrderedFieldFacts.le_trans (growth_ge_one a0) H.under
  have far := H.far_end s hs
  have far' := H'.far_end s' hs'
  obtain ⟨A1, hA⟩ := (H.paced.rest s).at_end (H.fits.rest H.second_nonneg s)
  obtain ⟨B1, hB⟩ := (H'.paced.rest s').at_end (H'.fits.rest H'.second_nonneg s')
  obtain ⟨S1, hS⟩ := H.paced.at_end H.fits
  have S1' := (H'.paced.at_end H'.fits).1
  have F1 := (H.paced.rest s)
  have a1 : 1 ≤ (carry dirs w v still s).1 := by
    match s, hs with
    | 0, _ => exact OrderedFieldFacts.le_refl
    | s + 1, hs =>
      obtain ⟨y1, fwd, ndl⟩ := H.paced.invariant H.fits s hs
      exact OrderedFieldFacts.le_trans y1 (H.paced.one_step H.fits s hs y1 fwd ndl).1
  have b1 : 1 ≤ (carry dirs w v' still s').1 := by
    match s', hs' with
    | 0, _ => exact OrderedFieldFacts.le_refl
    | s + 1, hs =>
      obtain ⟨y1, fwd, ndl⟩ := H'.paced.invariant H'.fits s hs
      exact OrderedFieldFacts.le_trans y1 (H'.paced.one_step H'.fits s hs y1 fwd ndl).1
  have AE := (H.tail s hs (M - s) (Nat.le_refl _)).2.1.2
  have hBE := (H'.tail s' hs' (M' - s') (Nat.le_refl _)).2
  -- one cone for all three
  obtain ⟨σ, hσ, σ1, σ2⟩ : ∃ σ : α, σ * (E * E) ≤ 1 ∧ (M : α) * η ≤ σ ∧ (M' : α) * η ≤ σ := by
    rcases Nat.le_total M M' with h | h
    · exact ⟨(M' : α) * η, by have := H'.seconds; have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.natCast_nonneg (α := α) (a := M')) H.second_nonneg) (OrderedFieldFacts.mul_self_nonneg E); constructive_linarith,
        OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le h) H.second_nonneg, OrderedFieldFacts.le_refl⟩
    · exact ⟨(M : α) * η, by have := H.seconds; have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.natCast_nonneg (α := α) (a := M)) H.second_nonneg) (OrderedFieldFacts.mul_self_nonneg E); constructive_linarith,
        OrderedFieldFacts.le_refl, OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le h) H.second_nonneg⟩
  have widen : ∀ {N j : Nat} {y D : α}, (N : α) * η ≤ σ → D ≤ (1 + ((N - j : Nat) : α) * η) * (y * y) → D ≤ (1 + σ) * (y * y) := fun {N j y D} hN h => by
    have p := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le (α := α) (Nat.sub_le N j)) H.second_nonneg
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.le_trans p hN) (OrderedFieldFacts.mul_self_nonneg y)
    constructive_linarith
  have hA := widen σ1 hA
  have hB := widen σ2 hB
  have hS := widen (j := 0) σ1 hS
  -- the first walk's end, seen from the second walk
  have swap : pairing dirs w (carry dirs w v still M) (carry dirs w (fun r => v' (s' + r)) still (M' - s'))
      ≤ pairing dirs w (carry dirs w v' still M') (carry dirs w (fun r => v' (s' + r)) still (M' - s')) + 1 := by
    have p1 := (near.mul hBE.1).2
    have p2 := (pull_within dirs w0 ρ'0 H.fits.above e0 (show 0 < E by constructive_linarith) near' hBE.2).2.1
    have d : dot dirs (carry dirs w v still M).2 (carry dirs w (fun r => v' (s' + r)) still (M' - s')).2
        = dot dirs (fun i => (carry dirs w v still M).2 i - (carry dirs w v' still M').2 i) (carry dirs w (fun r => v' (s' + r)) still (M' - s')).2
          + dot dirs (carry dirs w v' still M').2 (carry dirs w (fun r => v' (s' + r)) still (M' - s')).2 := by
      rw [← dot_add_left]; congr 1; funext i; constructive_ring
    unfold pairing
    rw [d]; constructive_linarith
  have four := pairing_four_points dirs w0 (σ := σ) (x := carry dirs w (fun r => v (s + r)) still (M - s)) (y := carry dirs w (fun r => v' (s' + r)) still (M' - s'))
    (p := carry dirs w v still M) (by constructive_linarith) (by constructive_linarith) (by constructive_linarith) hA hB hS
  have BE := hBE.1.2
  have nearS := near.1
  generalize pairing dirs w (carry dirs w (fun r => v (s + r)) still (M - s)) (carry dirs w (fun r => v' (s' + r)) still (M' - s')) = f at *
  generalize pairing dirs w (carry dirs w v still M) (carry dirs w (fun r => v' (s' + r)) still (M' - s')) = f1 at *
  generalize pairing dirs w (carry dirs w v still M) (carry dirs w (fun r => v (s + r)) still (M - s)) = f2 at *
  generalize pairing dirs w (carry dirs w v' still M') (carry dirs w (fun r => v' (s' + r)) still (M' - s')) = f3 at *
  generalize (carry dirs w (fun r => v (s + r)) still (M - s)).1 = A' at *
  generalize (carry dirs w (fun r => v' (s' + r)) still (M' - s')).1 = B' at *
  generalize (carry dirs w v still M).1 = S at *
  generalize (carry dirs w v' still M').1 = S' at *
  generalize (carry dirs w v still s).1 = A at *
  generalize (carry dirs w v' still s').1 = B at *
  have e2 : e ≤ 1 := by
    have p := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 1 ≤ E * (1 + ρ') by
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_left E1 (OrderedFieldFacts.le_of_lt ρ'0); constructive_linarith) (OrderedFieldFacts.le_of_lt e0)
    constructive_linarith
  have G0 : 0 ≤ G := OrderedFieldFacts.le_trans (OrderedFieldFacts.pow_nonneg (by have := H.paced.uneven_nonneg; constructive_linarith)) H.turning
  have G1 : 1 ≤ G := OrderedFieldFacts.le_trans (GammaFractions.one_le_pow (by have := H.paced.uneven_nonneg; constructive_linarith) M) H.turning
  refine OrderedFieldFacts.le_of_mul_le_mul_right (c := S) ?_ (by constructive_linarith)
  have q1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show f1 ≤ 3 * B by constructive_linarith) (show 0 ≤ A' by constructive_linarith)
  have q2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show f2 ≤ 2 * A by constructive_linarith) (show 0 ≤ B' by constructive_linarith)
  have σ0 : 0 ≤ σ := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_nonneg OrderedFieldFacts.natCast_nonneg H.second_nonneg) σ1
  have q3 : σ * (A' * B') ≤ 1 := by
    have r1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right AE (show 0 ≤ B' by constructive_linarith)
    have r2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left BE (show 0 ≤ E by constructive_linarith)
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_trans r1 r2) σ0
    constructive_linarith
  have q4 := OrderedFieldFacts.mul_le_mul_of_nonneg_right q3 (show 0 ≤ S by constructive_linarith)
  have q5 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show S' ≤ 2 * S by constructive_linarith) G0
  have q6 := OrderedFieldFacts.mul_le_mul_of_nonneg_right G1 (show 0 ≤ S by constructive_linarith)
  constructive_linarith

/-- The reading of there and back is never far below 0. -/
theorem Ready.pairing_ge (H : Ready dirs v M κ ζ lam mu w ρ ρ' η E G c θ) (H' : Ready dirs v' M' κ' ζ' lam' mu' w ρ ρ' η E G c θ)
    {s s' : Nat} (hs : s ≤ M) (hs' : s' ≤ M') :
    -1 ≤ pairing dirs w (carry dirs w (fun r => v (s + r)) still (M - s)) (carry dirs w (fun r => v' (s' + r)) still (M' - s')) := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  obtain ⟨_, w0, _, _, _⟩ := H.pos
  -- the cone is within 1 of the size, for either walk
  have cone : ∀ {N j : Nat} {D y z : α}, (N : α) * (2 * (η * (E * E))) ≤ 1 → 0 ≤ y → y ≤ E → 0 ≤ z → z ≤ E → D ≤ (1 + ((N - j : Nat) : α) * η) * (y * y) →
      D * (z * z) ≤ y * z * (y * z) + 1 / 2 * (y * z) := fun {N j D y z} hN y0 yE z0 zE hD => by
    have n0 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le (α := α) (Nat.sub_le N j)) H.second_nonneg
    have m0 : 0 ≤ (N : α) * η := OrderedFieldFacts.mul_nonneg OrderedFieldFacts.natCast_nonneg H.second_nonneg
    have yz0 := OrderedFieldFacts.mul_nonneg y0 z0
    have yz : y * z ≤ E * E := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_right yE z0) (OrderedFieldFacts.mul_le_mul_of_nonneg_left zE (OrderedFieldFacts.le_trans y0 yE))
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_right hD (OrderedFieldFacts.mul_self_nonneg z)
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_right n0 (OrderedFieldFacts.mul_self_nonneg (y * z))
    have c := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.mul_le_mul_of_nonneg_left yz m0) yz0
    have d := OrderedFieldFacts.mul_le_mul_of_nonneg_left hN yz0
    constructive_linarith
  obtain ⟨A1, hA⟩ := (H.paced.rest s).at_end (H.fits.rest H.second_nonneg s)
  obtain ⟨B1, hB⟩ := (H'.paced.rest s').at_end (H'.fits.rest H'.second_nonneg s')
  have AE := (H.tail s hs (M - s) (Nat.le_refl _)).2.1.2
  have BE := (H'.tail s' hs' (M' - s') (Nat.le_refl _)).2.1.2
  unfold pairing
  generalize carry dirs w (fun r => v (s + r)) still (M - s) = x at *
  generalize carry dirs w (fun r => v' (s' + r)) still (M' - s') = y at *
  have p1 := cone H.seconds (show 0 ≤ x.1 by constructive_linarith) AE (show 0 ≤ y.1 by constructive_linarith) BE hA
  have p2 := cone H'.seconds (show 0 ≤ y.1 by constructive_linarith) BE (show 0 ≤ x.1 by constructive_linarith) AE hB
  have sq := OrderedFieldFacts.mul_nonneg w0 (dot_self_nonneg dirs fun i => y.1 * x.2 i + -x.1 * y.2 i)
  rw [dot_square] at sq
  have xy : 0 < x.1 * y.1 := OrderedFieldFacts.mul_pos (by constructive_linarith) (by constructive_linarith)
  refine OrderedFieldFacts.le_of_mul_le_mul_right (c := x.1 * y.1) ?_ xy
  constructive_linarith

/-- **Same reading, same length**: two paced walks whose readings agree at a strength strong enough can't differ much in length. -/
theorem Ready.length_le (H : Ready dirs v M κ ζ lam mu w ρ ρ' η E G c θ) (H' : Ready dirs v' M' κ' ζ' lam' mu' w ρ ρ' η E G c θ) {g : α} (g0 : 0 ≤ g)
    (near : (carry dirs w v still M).1 ≤ (carry dirs w v' still M').1 + 1) (loose : rsum (fun r => ρ' * mu' r) M' ≤ c + rsum (fun r => ρ * lam' r) M')
    (strong : 160 * G < 1 + g) : rsum (fun r => ρ * lam r) M ≤ g + rsum (fun r => ρ * lam' r) M' := by
  by_cases h : rsum (fun r => ρ * lam r) M ≤ g + rsum (fun r => ρ * lam' r) M'
  · exact h
  have h := OrderedFieldFacts.lt_of_not_le h
  obtain ⟨_, _, _, a0, l0⟩ := H.pos
  obtain ⟨_, _, _, a0', l0'⟩ := H'.pos
  have x1 := growth_alike H.credit_nonneg H.credit_le H.width_nonneg g0 (Nat.le_refl M') H'.extra (a := fun r => ρ * lam' r) (b := fun r => ρ * lam r)
    (fun r hr => ⟨(l0' r hr).1, OrderedFieldFacts.le_trans (l0' r hr).2 (H'.narrow r hr).1, OrderedFieldFacts.le_trans (l0' r hr).2 (H'.narrow r hr).2⟩)
    (fun r hr => ⟨(l0 r hr).1, OrderedFieldFacts.le_trans (l0 r hr).2 (H.narrow r hr).2⟩) (n := M) (by have := H.credit_nonneg; constructive_linarith)
  have x2 := growth_alike H.credit_nonneg H.credit_le H.width_nonneg (G := 0) OrderedFieldFacts.le_refl (Nat.le_refl M') H'.extra (a := fun r => ρ' * mu' r) (b := fun r => ρ * lam' r)
    (fun r hr => ⟨a0' r hr, H'.narrow r hr⟩)
    (fun r hr => ⟨(l0' r hr).1, OrderedFieldFacts.le_trans (l0' r hr).2 (H'.narrow r hr).2⟩) (n := M') (by constructive_linarith)
  have whole := H.paced.growth_le H.fits
  have up := (H'.head M' (Nat.le_refl M')).1.2
  have S1 := (H.paced.at_end H.fits).1
  have S1' := (H'.paced.at_end H'.fits).1
  have g1 := growth_ge_one fun r hr => (l0' r hr).1
  generalize growth (fun r => ρ * lam' r) M' = Y at *
  generalize growth (fun r => ρ' * mu' r) M' = Y' at *
  generalize growth (fun r => ρ * lam r) M = X at *
  generalize (carry dirs w v still M).1 = S at *
  generalize (carry dirs w v' still M').1 = S' at *
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have G0 : 0 ≤ G := OrderedFieldFacts.le_trans (OrderedFieldFacts.pow_nonneg (by have := H.paced.uneven_nonneg; constructive_linarith)) H.turning
  have p1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right H.turning (show 0 ≤ S by constructive_linarith)
  have p2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show S ≤ 8 * Y by constructive_linarith) G0
  have p3 := OrderedFieldFacts.mul_pos (show 0 < 1 + g - 160 * G by constructive_linarith) (show 0 < Y by constructive_linarith)
  exact absurd (show (0 : α) < 0 by constructive_linarith) (OrderedFieldFacts.lt_irrefl _)

end Bounded
/-! ## 7. The layers behind a reading, at a strength of either sign -/

section Layers
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- The size and the needle, as running sums. -/
theorem carry_eq_sums (dirs : List ι) (w : α) (v : Nat → ι → α) : ∀ s,
    (carry dirs w v still s).1 = 1 + w * twoMore dirs v (fun r => (carry dirs w v still r).1) s ∧
      ∀ i, (carry dirs w v still s).2 i = rsum (fun r => (carry dirs w v still r).1 * v r i) s
  | 0 => ⟨by show (1 : α) = 1 + w * 0; constructive_ring, fun i => rfl⟩
  | s + 1 => by
    obtain ⟨h1, h2⟩ := carry_eq_sums dirs w v s
    constructor
    · show (carry dirs w v still s).1 + w * dot dirs (v s) (carry dirs w v still s).2 = 1 + w * (twoMore dirs v (fun r => (carry dirs w v still r).1) s + _)
      rw [h1, funext h2, dot_comm]
      show _ + w * overDirections dirs _ = _; constructive_ring
    · intro i
      show (carry dirs w v still s).2 i + (carry dirs w v still s).1 * v s i = _
      rw [h2]; rfl

/-- **A reading is its layers and a remainder**, at a squared strength of either sign. -/
theorem carry_eq_layers (dirs : List ι) (w : α) (v : Nat → ι → α) : ∀ (N s : Nat),
    (carry dirs w v still s).1 = rsum (fun n => w ^ n * twoMoreTimes dirs v n (fun _ => 1) s) N
      + w ^ N * twoMoreTimes dirs v N (fun r => (carry dirs w v still r).1) s
  | 0, s => by show _ = 0 + w ^ 0 * (carry dirs w v still s).1; rw [OrderedFieldFacts.pow_zero]; constructive_ring
  | N + 1, s => by
    have e : twoMoreTimes dirs v N (fun r => (carry dirs w v still r).1) s
        = twoMoreTimes dirs v N (fun _ => 1) s + w * twoMoreTimes dirs v (N + 1) (fun r => (carry dirs w v still r).1) s := by
      have := congrFun (twoMoreTimes_add_mul dirs v w N (fun _ => 1) (twoMore dirs v fun r => (carry dirs w v still r).1)) s
      rw [← funext fun r => (carry_eq_sums dirs w v r).1] at this; exact this
    rw [carry_eq_layers dirs w v N s, e]
    show _ = rsum _ N + w ^ N * _ + _
    rw [OrderedFieldFacts.pow_succ]; constructive_ring

/-- A running sum, with its first term taken out in front. -/
theorem rsum_front (f : Nat → α) : ∀ N, rsum f (N + 1) = f 0 + rsum (fun j => f (j + 1)) N
  | 0 => by show 0 + f 0 = f 0 + 0; constructive_ring
  | N + 1 => by show rsum f (N + 1) + f (N + 1) = f 0 + (rsum _ N + f (N + 1)); rw [rsum_front f N]; constructive_ring

/-- A power of something within P is within the power of P. -/
theorem Within.pow {w P : α} (hP : 0 < P) (h : Within w P) : ∀ n : Nat, Within (w ^ n) (P ^ n)
  | 0 => by rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero]; have := OrderedFieldFacts.zero_lt_one (α := α); constructor <;> constructive_linarith
  | n + 1 => by rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]; exact (Within.pow hP h n).mul h

/-- What holds at the strength P holds at any strength within it. -/
theorem Within.of_stronger {w P t B : α} (hP : 0 < P) (h : Within w P) (ht : Within (P * t) B) : Within (w * t) B := by
  have p := h.mul ht
  constructor
  · refine OrderedFieldFacts.le_of_mul_le_mul_right (c := P) ?_ hP; have := p.1; constructive_linarith
  · refine OrderedFieldFacts.le_of_mul_le_mul_right (c := P) ?_ hP; have := p.2; constructive_linarith

variable {dirs : List ι} {v : Nat → ι → α} {M : Nat} {L e x w : α}

/-- At any squared strength within L², a reading grows no faster than (1 + x)^s. -/
theorem RoomToGrow.carry_within (H : RoomToGrow dirs v M L e x) (hL : 0 < L) (hw : Within w (L * L)) : ∀ s, s ≤ M →
    Within (carry dirs w v still s).1 ((1 + x) ^ s) ∧ ∀ i, Within (L * (carry dirs w v still s).2 i) (1 / 4 * (1 + x) ^ s)
  | 0, _ => by
    have one0 := OrderedFieldFacts.zero_lt_one (α := α)
    rw [OrderedFieldFacts.pow_zero]
    refine ⟨?_, fun i => ?_⟩
    · show -(1 : α) ≤ 1 ∧ (1 : α) ≤ 1; constructor <;> constructive_linarith
    · show -(1 / 4 * 1 : α) ≤ L * 0 ∧ L * 0 ≤ (1 / 4 * 1 : α); constructor <;> constructive_linarith
  | s + 1, hs => by
    obtain ⟨h1, h2⟩ := H.carry_within hL hw s (Nat.le_of_succ_le hs)
    obtain ⟨r1, r2, x0⟩ := H.rate_nonneg
    have room := H.room
    have p0 : (0 : α) ≤ (1 + x) ^ s := OrderedFieldFacts.pow_nonneg (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
    have k := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 4 * (L * e * (dirs.length : α)) ≤ x by constructive_linarith) p0
    have k' := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 4 * (L * e) ≤ x by constructive_linarith) p0
    have xp := OrderedFieldFacts.mul_nonneg p0 x0
    rw [OrderedFieldFacts.pow_succ]; simp only [carry, pull]
    refine ⟨?_, fun i => ?_⟩
    · have b := overDirections_within (fun i => (H.steps s hs i).mul (h2 i)) dirs
      have c : Within (L * L * dot dirs (v s) (carry dirs w v still s).2) (L * ((dirs.length : α) * (e * (1 / 4 * (1 + x) ^ s)))) := by
        have q : L * L * dot dirs (v s) (carry dirs w v still s).2 = L * overDirections dirs (fun i => v s i * (L * (carry dirs w v still s).2 i)) := by
          show L * L * dot dirs (v s) _ = L * dot dirs (v s) (fun i => L * (carry dirs w v still s).2 i)
          rw [dot_scale]; constructive_ring
        rw [q]
        have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.1 H.strength
        have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.2 H.strength
        constructor <;> constructive_linarith
      have c := hw.of_stronger (OrderedFieldFacts.mul_pos hL hL) c
      unfold Within at h1 c ⊢
      constructor <;> constructive_linarith
    · have b := h1.mul (H.steps s hs i)
      have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.1 H.strength
      have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.2 H.strength
      have h2 := h2 i
      unfold Within at h2 ⊢
      constructor <;> constructive_linarith

/-- The far layers add little, at any squared strength within L². -/
theorem RoomToGrow.far_layers_within (H : RoomToGrow dirs v M L e x) (hL : 0 < L) (hw : Within w (L * L)) (N s : Nat) (hs : s ≤ M) :
    Within (w ^ N * twoMoreTimes dirs v N (fun r => (carry dirs w v still r).1) s) ((1 / 16) ^ N * (1 + x) ^ s) := by
  have h := H.twoMoreTimes_within N 1 (fun r => (carry dirs w v still r).1) 1 (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one)
    (fun r hr => by rw [OrderedFieldFacts.one_mul, OrderedFieldFacts.one_mul]; exact (H.carry_within hL hw r hr).1) s hs
  rw [OrderedFieldFacts.one_mul, OrderedFieldFacts.one_mul] at h
  exact (hw.pow (OrderedFieldFacts.mul_pos hL hL) N).of_stronger (OrderedFieldFacts.pow_pos (OrderedFieldFacts.mul_pos hL hL)) h

/-- **At a squared strength below 0 a reading turns instead of growing**: its size stays under 2. -/
theorem carry_turns (dirs : List ι) {q m : α} {v : Nat → ι → α} {M : Nat} (hm : 0 ≤ m) (hv : ∀ r, r < M → m * dot dirs (v r) (v r) ≤ q)
    (hq : (1 + q) ^ M ≤ 4) (q0 : 0 ≤ q) : Within (carry dirs (-m) v still M).1 2 := by
  have key : ∀ s, s ≤ M → (carry dirs (-m) v still s).1 * (carry dirs (-m) v still s).1 + m * dot dirs (carry dirs (-m) v still s).2 (carry dirs (-m) v still s).2 ≤ (1 + q) ^ s := by
    intro s
    induction s with
    | zero => intro _; show (1 : α) * 1 + m * dot dirs (fun _ => 0) (fun _ => 0) ≤ _; rw [dot_zero, OrderedFieldFacts.pow_zero]; constructive_linarith
    | succ s ih =>
      intro hs
      have ih := ih (Nat.le_of_succ_le hs)
      simp only [carry, pull]
      generalize (carry dirs (-m) v still s).1 = y at *
      generalize (carry dirs (-m) v still s).2 = Z at *
      have d := dot_square dirs Z (v s) 1 y
      rw [show (fun i => Z i + y * v s i) = fun i => 1 * Z i + y * v s i from funext fun i => by constructive_ring, d, dot_comm dirs Z (v s)]
      -- the pull along v is at most the needle times v
      have cs : dot dirs (v s) Z * dot dirs (v s) Z ≤ dot dirs (v s) (v s) * dot dirs Z Z := by
        have vv := dot_self_nonneg dirs (v s)
        have sq := dot_self_nonneg dirs fun i => dot dirs (v s) (v s) * Z i + -dot dirs (v s) Z * v s i
        rw [dot_square, dot_comm dirs Z (v s)] at sq
        rcases OrderedFieldFacts.lt_or_eq_of_le vv with h | h
        · refine OrderedFieldFacts.le_of_mul_le_mul_right (c := dot dirs (v s) (v s)) ?_ h
          constructive_linarith
        · rw [← h] at sq ⊢
          have sq2 := dot_self_nonneg dirs fun i => (dot dirs Z Z + 1) * v s i + -dot dirs (v s) Z * Z i
          rw [dot_square, ← h] at sq2
          have zz := dot_self_nonneg dirs Z
          have qq := OrderedFieldFacts.mul_self_nonneg (dot dirs (v s) Z)
          have := OrderedFieldFacts.mul_nonneg zz qq
          constructive_linarith
      have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left cs (OrderedFieldFacts.mul_nonneg hm hm)
      have b := OrderedFieldFacts.mul_le_mul_of_nonneg_right (hv s hs)
        (show 0 ≤ y * y + m * dot dirs Z Z by have := OrderedFieldFacts.mul_self_nonneg y; have := OrderedFieldFacts.mul_nonneg hm (dot_self_nonneg dirs Z); constructive_linarith)
      have c := OrderedFieldFacts.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + q by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
      rw [OrderedFieldFacts.pow_succ]
      constructive_linarith
  have k := key M (Nat.le_refl M)
  have z := OrderedFieldFacts.mul_nonneg hm (dot_self_nonneg dirs (carry dirs (-m) v still M).2)
  generalize (carry dirs (-m) v still M).1 = y at *
  have yy : y * y ≤ 4 := by constructive_linarith
  constructor
  · by_cases h : -(2 : α) ≤ y
    · exact h
    · have h := OrderedFieldFacts.lt_of_not_le h
      have := OrderedFieldFacts.mul_pos (show 0 < -y - 2 by constructive_linarith) (show 0 < -y - 2 by constructive_linarith)
      constructive_linarith
  · by_cases h : y ≤ 2
    · exact h
    · have h := OrderedFieldFacts.lt_of_not_le h
      have := OrderedFieldFacts.mul_pos (show 0 < y - 2 by constructive_linarith) (show 0 < y - 2 by constructive_linarith)
      constructive_linarith

/-- The first layer of equal pairs: half the square of how far the walk got, less half the squares of its steps. -/
theorem first_layer (dirs : List ι) (v : Nat → ι → α) : ∀ s,
    2 * twoMore dirs v (fun _ => 1) s = dot dirs (fun i => rsum (fun r => v r i) s) (fun i => rsum (fun r => v r i) s) - rsum (fun r => dot dirs (v r) (v r)) s
  | 0 => by show 2 * (0 : α) = dot dirs (fun _ => 0) (fun _ => 0) - 0; rw [dot_zero]; constructive_ring
  | s + 1 => by
    have ih := first_layer dirs v s
    show 2 * (twoMore dirs v (fun _ => 1) s + dot dirs (fun i => rsum (fun r => 1 * v r i) s) (v s))
      = dot dirs (fun i => rsum (fun r => v r i) s + v s i) (fun i => rsum (fun r => v r i) s + v s i) - (rsum (fun r => dot dirs (v r) (v r)) s + dot dirs (v s) (v s))
    have d := dot_square dirs (fun i => rsum (fun r => v r i) s) (v s) 1 1
    rw [show (fun i => rsum (fun r => 1 * v r i) s) = fun i => rsum (fun r => v r i) s from funext fun i => rsum_congr s fun r _ => by constructive_ring,
      show (fun i => rsum (fun r => v r i) s + v s i) = fun i => 1 * rsum (fun r => v r i) s + 1 * v s i from funext fun i => by constructive_ring, d]
    constructive_linarith

/-- **A walk whose readings stay bounded has a small first layer.**
    Plain words: read a walk at n evenly spaced squared strengths on either side of 0. If all those readings are at most B, the strengths reach
    far enough, and the layers past the first 2n add at most 1, then the first layer is at most a small share of B.
    Formal: |a₁| ≤ Σ_{k ≤ n} 2(B + 2)/(k·h). -/
theorem RoomToGrow.first_layer_within (H : RoomToGrow dirs v M L e x) (hL : 0 < L) {n : Nat} (hn : 0 < n) {h B : α} (h0 : 0 < h) (reach : (n : α) * h ≤ L * L)
    (far : (1 / 16) ^ (2 * n + 1) * (1 + x) ^ M ≤ 1) (up : ∀ k, k < n → Within (carry dirs (((k + 1 : Nat) : α) * h) v still M).1 B)
    (down : ∀ k, k < n → Within (carry dirs (-(((k + 1 : Nat) : α) * h)) v still M).1 B) :
    Within (twoMore dirs v (fun _ => 1) M) (rsum (fun k => 2 * ((B + 2) * (((k + 1 : Nat) : α) * h)⁻¹)) n) := by
  let p : α → α := fun x => rsum (fun j => twoMoreTimes dirs v (j + 1) (fun _ => 1) M * x ^ j) (2 * n)
  have p0 : p 0 = twoMore dirs v (fun _ => 1) M := by
    show rsum _ (2 * n) = _
    rw [show 2 * n = (2 * n - 1) + 1 by constructive_linarith, rsum_front, rsum_congr (2 * n - 1) fun j _ => show _ * (0 : α) ^ (j + 1) = 0 by
      rw [OrderedFieldFacts.pow_succ]; constructive_ring, rsum_zero, OrderedFieldFacts.pow_zero]
    show twoMore dirs v (fun _ => 1) M * 1 + 0 = _; constructive_ring
  rw [← p0]
  refine value_at_middle_within (h := h) (n := n) (FadesAfter.polynomial _ (2 * n)) fun k hk => ?_
  have kp : (0 : α) < ((k + 1 : Nat) : α) * h := OrderedFieldFacts.mul_pos (by
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith) h0
  have kL : ((k + 1 : Nat) : α) * h ≤ L * L := OrderedFieldFacts.le_trans
    (OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le hk) (OrderedFieldFacts.le_of_lt h0)) reach
  -- away from 0 the polynomial is the reading, less 1 and less the far layers, shared out over x
  have at_place : ∀ x' : α, Within x' (L * L) → Within (carry dirs x' v still M).1 B → Within (x' * p x') (B + 2) := fun x' hx hB => by
    have r := H.far_layers_within hL hx (2 * n + 1) M (Nat.le_refl M)
    have q := carry_eq_layers dirs x' v (2 * n + 1) M
    have s : rsum (fun j => x' ^ j * twoMoreTimes dirs v j (fun _ => 1) M) (2 * n + 1) = 1 + x' * p x' := by
      rw [rsum_front, OrderedFieldFacts.pow_zero]
      show 1 * 1 + _ = 1 + x' * rsum _ (2 * n)
      rw [← rsum_mul, rsum_congr (2 * n) fun j _ => show x' ^ (j + 1) * twoMoreTimes dirs v (j + 1) (fun _ => 1) M
        = x' * (twoMoreTimes dirs v (j + 1) (fun _ => 1) M * x' ^ j) by rw [OrderedFieldFacts.pow_succ]; constructive_ring]
      constructive_ring
    rw [s] at q
    unfold Within at r hB ⊢
    constructor <;> constructive_linarith
  have a := at_place _ ⟨by constructive_linarith, kL⟩ (up k hk)
  have b := at_place _ ⟨by constructive_linarith, by constructive_linarith⟩ (down k hk)
  have inv := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt kp)
  have ip := OrderedFieldFacts.inv_pos_of_pos kp
  unfold bothSides
  generalize ((k + 1 : Nat) : α) * h = X at *
  have a1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left a.1 (OrderedFieldFacts.le_of_lt ip)
  have a2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left a.2 (OrderedFieldFacts.le_of_lt ip)
  have b1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.1 (OrderedFieldFacts.le_of_lt ip)
  have b2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left b.2 (OrderedFieldFacts.le_of_lt ip)
  have e1 : X⁻¹ * (X * p X) = p X := by rw [← OrderedFieldFacts.mul_assoc, inv]; constructive_ring
  have e2 : X⁻¹ * (-X * p (-X)) = -p (-X) := by
    calc _ = -((X⁻¹ * X) * p (-X)) := by constructive_ring
      _ = _ := by rw [inv]; constructive_ring
  rw [e1] at a1 a2
  rw [e2] at b1 b2
  constructor <;> constructive_linarith

end Layers
/-! ## 8. For every fine enough cut -/

section FineCuts
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **every fine enough**: true from some stage of halving on. Standard terms: eventually. -/
def EveryFineEnough (p : Nat → Prop) : Prop := ∃ n0, ∀ n, n0 ≤ n → p n

theorem EveryFineEnough.and {p q : Nat → Prop} : EveryFineEnough p → EveryFineEnough q → EveryFineEnough fun n => p n ∧ q n
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun n h => ⟨ha n (by constructive_linarith), hb n (by constructive_linarith)⟩⟩

theorem EveryFineEnough.mono {p q : Nat → Prop} (h : ∀ n, p n → q n) : EveryFineEnough p → EveryFineEnough q
  | ⟨a, ha⟩ => ⟨a, fun n hn => h n (ha n hn)⟩

/-- A fixed multiple of the width of a step gets as small as wanted. -/
theorem fine_width {a b : α} (hab : a ≤ b) {A ε : α} (hA : 0 ≤ A) (hε : 0 < ε) : EveryFineEnough fun n => A * boxWidth a b n ≤ ε := by
  obtain ⟨n0, h0⟩ := halving_to_zero (fun j => A * boxWidth a b j) (fun j => by simp only [boxWidth]; constructive_linarith) ε hε
  exact ⟨n0, fun n hn => OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_left (boxWidth_anti hab hn) hA) h0⟩

/-- Growth at a set rate over the whole time is bounded, however fine the cut. -/
theorem fine_power {a b : α} (hab : a ≤ b) {A : α} (hA : 0 ≤ A) : ∃ B, 1 ≤ B ∧ EveryFineEnough fun n => (1 + A * boxWidth a b n) ^ boxCount n ≤ B := by
  obtain ⟨k, hk⟩ := fine_width hab hA (show (0 : α) < 1 / 2 by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
  refine ⟨2 ^ boxCount k, GammaFractions.one_le_pow (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith) _, k, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm k j]
  refine power_le_of_doubling (OrderedFieldFacts.mul_nonneg hA (boxWidth_nonneg hab _)) j ?_ k
  have e := boxWidth_mul_boxCount_early a b k j
  have h := hk k (Nat.le_refl k)
  calc (boxCount j : α) * (A * boxWidth a b (j + k)) = A * ((boxCount j : α) * boxWidth a b (j + k)) := by constructive_ring
    _ = A * boxWidth a b k := by rw [e]
    _ ≤ 1 / 2 := h

/-- Every positive fraction has a fraction close under its square root. -/
theorem root_from_below {q η : α} (hq : 0 < q) (hη : 0 < η) : ∃ r, 0 < r ∧ r * r ≤ q ∧ q ≤ (1 + η) * r * ((1 + η) * r) := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have q1 : 0 < 1 + q := by constructive_linarith
  have inv := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt q1)
  have ip := OrderedFieldFacts.inv_pos_of_pos q1
  obtain ⟨b, hb⟩ : ∃ b, b = q * (1 + q)⁻¹ := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; exact OrderedFieldFacts.mul_pos hq ip
  have bq : b * (1 + q) = q := by rw [hb, OrderedFieldFacts.mul_assoc, inv]; constructive_ring
  have b1 : b ≤ 1 := OrderedFieldFacts.le_of_mul_le_mul_right (c := 1 + q) (by constructive_linarith) q1
  have bb : b * b ≤ q := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left b1 (OrderedFieldFacts.le_of_lt b0)
    have := OrderedFieldFacts.mul_pos b0 hq
    constructive_linarith
  obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε, 0 < ε ∧ ε ≤ b * (1 / 2) ∧ ε ≤ η * (b * (1 / 2)) := by
    have h := OrderedFieldFacts.mul_pos hη b0
    by_cases c : b * (1 / 2) ≤ η * (b * (1 / 2))
    · exact ⟨b * (1 / 2), by constructive_linarith, OrderedFieldFacts.le_refl, c⟩
    · exact ⟨η * (b * (1 / 2)), by constructive_linarith, OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le c), OrderedFieldFacts.le_refl⟩
  obtain ⟨m, hm⟩ := halving_to_zero (fun j => (1 + q) * (1 / 2 : α) ^ j) (fun j => by rw [OrderedFieldFacts.pow_succ]; constructive_linarith) ε ε0
  obtain ⟨i1, i2, _, i4, i5⟩ := FractionPowers.rootCuts_inv 1 (OrderedFieldFacts.le_of_lt hq) m
  have width := RootOfNumber.rootCuts_width 1 (OrderedFieldFacts.le_of_lt hq) m
  rw [← width] at hm
  generalize (FractionPowers.rootCuts 1 q m).1 = lo at *
  generalize (FractionPowers.rootCuts 1 q m).2 = hi at *
  have sq : ∀ y : α, y ^ (1 + 1) = y * y := fun y => by rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_one]
  rw [sq] at i4 i5
  have hb' : b ≤ hi := by
    by_cases h : b ≤ hi
    · exact h
    · have h := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le h)
      have x1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left h (OrderedFieldFacts.le_trans i1 i2)
      have x2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right h (OrderedFieldFacts.le_of_lt b0)
      exact absurd (show q < q by constructive_linarith) (OrderedFieldFacts.lt_irrefl _)
  have lo0 : b * (1 / 2) ≤ lo := by constructive_linarith
  have near : hi ≤ (1 + η) * lo := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left lo0 (OrderedFieldFacts.le_of_lt hη); constructive_linarith
  refine ⟨lo, by constructive_linarith, i4, ?_⟩
  have h0 : 0 ≤ hi := OrderedFieldFacts.le_trans i1 i2
  have x1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left near h0
  have x2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right near (OrderedFieldFacts.le_trans h0 near)
  constructive_linarith

theorem pairedTotal_near (dirs : List ι) {q : α} : ∀ (n : Nat) (F F' : List ι → α), (∀ u : List ι, u.length ≤ 2 * n → Within (F u - F' u) q) →
    Within (pairedTotal dirs n F - pairedTotal dirs n F') ((dirs.length : α) ^ n * q)
  | 0, F, F', h => by rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.one_mul]; exact h [] (Nat.zero_le _)
  | n + 1, F, F', h => by
    have ih := fun i => pairedTotal_near dirs n (fun w => F (i :: i :: w)) (fun w => F' (i :: i :: w)) fun u hu => h _ (by
      show u.length + 1 + 1 ≤ 2 * (n + 1); constructive_linarith)
    have b := overDirections_within ih dirs
    have e : overDirections dirs (fun i => pairedTotal dirs n (fun w => F (i :: i :: w)) - pairedTotal dirs n (fun w => F' (i :: i :: w)))
        = pairedTotal dirs (n + 1) F - pairedTotal dirs (n + 1) F' := by
      have a := overDirections_add (fun i => pairedTotal dirs n (fun w => F (i :: i :: w)) - pairedTotal dirs n (fun w => F' (i :: i :: w)))
        (fun i => pairedTotal dirs n (fun w => F' (i :: i :: w))) dirs
      rw [show (fun i => pairedTotal dirs n (fun w => F (i :: i :: w)) - pairedTotal dirs n (fun w => F' (i :: i :: w)) + pairedTotal dirs n (fun w => F' (i :: i :: w)))
        = fun i => pairedTotal dirs n (fun w => F (i :: i :: w)) from funext fun i => by constructive_ring] at a
      show _ = overDirections dirs (fun i => pairedTotal dirs n fun w => F (i :: i :: w)) - overDirections dirs (fun i => pairedTotal dirs n fun w => F' (i :: i :: w))
      rw [a]; constructive_ring
    rw [e] at b
    rw [OrderedFieldFacts.pow_succ, show (dirs.length : α) ^ n * (dirs.length : α) * q = (dirs.length : α) * ((dirs.length : α) ^ n * q) by constructive_ring]
    exact b

/-- What the needle holds in one direction: its layers and a remainder. -/
theorem needle_eq_layers (dirs : List ι) (w : α) (P : Nat → ι → α) (N M : Nat) (i : ι) :
    (carry dirs w (stepOf P) still M).2 i = rsum (fun n => w ^ n * pairedTotal dirs n fun u => walkSum P (i :: u) M) N
      + rsum (fun r => w ^ N * twoMoreTimes dirs (stepOf P) N (fun r => (carry dirs w (stepOf P) still r).1) r * stepOf P r i) M := by
  rw [(carry_eq_sums dirs w (stepOf P) M).2 i]
  have e : ∀ n, pairedTotal dirs n (fun u => walkSum P (i :: u) M) = rsum (fun r => twoMoreTimes dirs (stepOf P) n (fun _ => 1) r * stepOf P r i) M := fun n =>
    (pairedTotal_rsum dirs (fun r => stepOf P r i) M n fun r u => walkSum P u r).trans (rsum_congr M fun r _ => by rw [twoMoreTimes_one_eq_pairedTotal dirs P n r])
  induction N with
  | zero => show _ = 0 + _; rw [OrderedFieldFacts.zero_add]; exact rsum_congr M fun r _ => by
              show (carry dirs w (stepOf P) still r).1 * _ = w ^ 0 * (carry dirs w (stepOf P) still r).1 * _; rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.one_mul]
  | succ N ih =>
    rw [ih]
    show _ = rsum _ N + w ^ N * _ + _
    rw [e, ← rsum_mul, show ∀ a b c : α, a + b + c = a + (b + c) from fun a b c => by constructive_ring, ← rsum_add]
    congr 1
    refine rsum_congr M fun r _ => ?_
    have h : twoMoreTimes dirs (stepOf P) N (fun r => (carry dirs w (stepOf P) still r).1) r
        = twoMoreTimes dirs (stepOf P) N (fun _ => 1) r + w * twoMoreTimes dirs (stepOf P) (N + 1) (fun r => (carry dirs w (stepOf P) still r).1) r := by
      have := congrFun (twoMoreTimes_add_mul dirs (stepOf P) w N (fun _ => 1) (twoMore dirs (stepOf P) fun r => (carry dirs w (stepOf P) still r).1)) r
      rw [← funext fun r => (carry_eq_sums dirs w (stepOf P) r).1] at this; exact this
    rw [h, OrderedFieldFacts.pow_succ]; constructive_ring

end FineCuts
/-! ## 9. Curves with the same layer aggregates have readings that close in on each other -/

section SameAggregates
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- The steps of a curve at stage n of halving. -/
def Curve.stepsAt {a b : α} (C : Curve ι a b) (n : Nat) : Nat → ι → α := stepOf (C.corners (boxPoint a b n))

theorem Curve.step_within {a b : α} (C : Curve ι a b) (n : Nat) : ∀ s, s < boxCount n → ∀ i, Within (C.stepsAt n s i) (C.speed * boxWidth a b n) := fun s hs i => by
  have cut := boxPoint_isCut C.le n
  have next := boxPoint_succ a b n s
  have h := C.steady i _ _ (cut.inside s (Nat.le_of_lt hs)).1 (cut.rises s hs) (cut.inside (s + 1) hs).2
  rw [next] at h
  show -(C.speed * boxWidth a b n) ≤ C.place i (boxPoint a b n (s + 1)) - C.place i (boxPoint a b n s) ∧
    C.place i (boxPoint a b n (s + 1)) - C.place i (boxPoint a b n s) ≤ C.speed * boxWidth a b n
  rw [next]; constructor <;> constructive_linarith

/-- For every fine enough cut the far layers are under control at strength L. -/
theorem Curve.room {a b : α} (C : Curve ι a b) (dirs : List ι) {L : α} (hL : 0 < L) : ∃ μ B, 0 ≤ μ ∧ 1 ≤ B ∧ EveryFineEnough fun n =>
    RoomToGrow dirs (C.stepsAt n) (boxCount n) L (C.speed * boxWidth a b n) (μ * boxWidth a b n) ∧ (1 + μ * boxWidth a b n) ^ boxCount n ≤ B := by
  have d0 : (0 : α) ≤ (dirs.length : α) := OrderedFieldFacts.natCast_nonneg
  have μ0 : 0 ≤ 4 * (L * C.speed * ((dirs.length : α) + 1)) :=
    OrderedFieldFacts.ofNat_mul_nonneg 4 (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hL) C.speed_nonneg)
      (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith))
  obtain ⟨B, B1, hB⟩ := fine_power C.le μ0
  exact ⟨_, B, μ0, B1, hB.mono fun n h => ⟨{
    strength := OrderedFieldFacts.le_of_lt hL, small := OrderedFieldFacts.mul_nonneg C.speed_nonneg (boxWidth_nonneg C.le n), steps := C.step_within n
    room := by constructive_linarith }, h⟩⟩

theorem layers_near (dirs : List ι) {w W q : α} (hw : 0 ≤ w) (hW : w ≤ W) (hq : 0 ≤ q) {F F' : List ι → α} : ∀ N, (∀ u : List ι, u.length ≤ 2 * N → Within (F u - F' u) q) →
    Within (rsum (fun n => w ^ n * pairedTotal dirs n F) N - rsum (fun n => w ^ n * pairedTotal dirs n F') N) (rsum (fun n => W ^ n * (dirs.length : α) ^ n) N * q)
  | 0, _ => by show -(0 * q) ≤ 0 - 0 ∧ (0 : α) - 0 ≤ 0 * q; constructor <;> constructive_linarith
  | N + 1, h => by
    have ih := layers_near dirs hw hW hq N fun u hu => h u (by constructive_linarith)
    have t := pairedTotal_near dirs N F F' fun u hu => h u (by constructive_linarith)
    have w0 : (0 : α) ≤ w ^ N := OrderedFieldFacts.pow_nonneg hw
    have wW : w ^ N ≤ W ^ N := by
      have W0 := OrderedFieldFacts.le_trans hw hW
      clear ih t h
      induction N with
      | zero => rw [OrderedFieldFacts.pow_zero, OrderedFieldFacts.pow_zero]; exact OrderedFieldFacts.le_refl
      | succ N ih =>
        have ih := ih (OrderedFieldFacts.pow_nonneg hw)
        rw [OrderedFieldFacts.pow_succ, OrderedFieldFacts.pow_succ]
        exact OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_right ih hw) (OrderedFieldFacts.mul_le_mul_of_nonneg_left hW (OrderedFieldFacts.pow_nonneg W0))
    have b0 : 0 ≤ (dirs.length : α) ^ N * q := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.pow_nonneg OrderedFieldFacts.natCast_nonneg) hq
    have l := OrderedFieldFacts.mul_le_mul_of_nonneg_left t.1 w0
    have u := OrderedFieldFacts.mul_le_mul_of_nonneg_left t.2 w0
    have k := OrderedFieldFacts.mul_le_mul_of_nonneg_right wW b0
    simp only [rsum]
    unfold Within at ih ⊢
    constructor <;> constructive_linarith

/-- Entry by entry, two curves with the same layer aggregates agree on fine cuts, for all words up to a length at once. -/
theorem Curve.entries_near {a b a' b' : α} (C : Curve ι a b) (C' : Curve ι a' b') (h : C.layerAggregates = C'.layerAggregates) (K : Nat) {q : α} (hq : 0 < q) :
    EveryFineEnough fun n => ∀ u : List ι, u.length ≤ K →
      Within (walkSum (C.corners (boxPoint a b n)) u (boxCount n) - walkSum (C'.corners (boxPoint a' b' n)) u (boxCount n)) q := by
  obtain ⟨S, S0, hS⟩ := C.spread_bounded K
  obtain ⟨S', S0', hS'⟩ := C'.spread_bounded K
  have f := fine_width C.le (OrderedFieldFacts.ofNat_mul_nonneg 2 S0) (show 0 < q * (1 / 2) by constructive_linarith)
  have f' := fine_width C'.le (OrderedFieldFacts.ofNat_mul_nonneg 2 S0') (show 0 < q * (1 / 2) by constructive_linarith)
  refine (f.and f').mono fun n ⟨h1, h2⟩ u hu => ?_
  have h1 : 2 * S * boxWidth a b n ≤ q * (1 / 2) := h1
  have h2 : 2 * S' * boxWidth a' b' n ≤ q * (1 / 2) := h2
  match u, hu with
  | [], _ => show -q ≤ (1 : α) - 1 ∧ (1 : α) - 1 ≤ q; constructor <;> constructive_linarith
  | i :: u, hu =>
    have ne : (i :: u).reverse ≠ [] := fun e => by have := congrArg List.length e; rw [List.length_reverse] at this; exact absurd this (Nat.succ_ne_zero _)
    have e1 := C.layerAggregates_entry_eq (i :: u).reverse ne
    have e2 := C'.layerAggregates_entry_eq (i :: u).reverse ne
    rw [List.reverse_reverse] at e1 e2
    have e : BracketConstructiveReal.mk (C.entryBracket (i :: u)) = BracketConstructiveReal.mk (C'.entryBracket (i :: u)) := by rw [← e1, ← e2, h]
    have x := BracketConstructiveReal.exact e
    have x1 := x.1 n
    have x2 := x.2 n
    have s1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (hS _ hu).1 (boxWidth_nonneg C.le n)
    have s2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (hS' _ hu).1 (boxWidth_nonneg C'.le n)
    have x1 : walkSum (C.corners (boxPoint a b n)) (i :: u) (boxCount n) - 2 * (C.spread (i :: u) * boxWidth a b n)
      ≤ walkSum (C'.corners (boxPoint a' b' n)) (i :: u) (boxCount n) + 2 * (C'.spread (i :: u) * boxWidth a' b' n) := x1
    have x2 : walkSum (C'.corners (boxPoint a' b' n)) (i :: u) (boxCount n) - 2 * (C'.spread (i :: u) * boxWidth a' b' n)
      ≤ walkSum (C.corners (boxPoint a b n)) (i :: u) (boxCount n) + 2 * (C.spread (i :: u) * boxWidth a b n) := x2
    constructor <;> constructive_linarith

/-- What the layers past N hold at the end of a fine cut, in the size and in the needle. -/
theorem Curve.far_within {a b : α} (C : Curve ι a b) (dirs : List ι) {L μ B w : α} {n : Nat} (hL : 0 < L) (hw : Within w (L * L)) (μ0 : 0 ≤ μ)
    (H : RoomToGrow dirs (C.stepsAt n) (boxCount n) L (C.speed * boxWidth a b n) (μ * boxWidth a b n)) (hB : (1 + μ * boxWidth a b n) ^ boxCount n ≤ B) (N : Nat) :
    Within (w ^ N * twoMoreTimes dirs (C.stepsAt n) N (fun r => (carry dirs w (C.stepsAt n) still r).1) (boxCount n)) ((1 / 16) ^ N * B) ∧
      ∀ i, Within (rsum (fun r => w ^ N * twoMoreTimes dirs (C.stepsAt n) N (fun r => (carry dirs w (C.stepsAt n) still r).1) r * C.stepsAt n r i) (boxCount n))
        ((1 / 16) ^ N * (B * (C.speed * (b - a)))) := by
  have p16 : (0 : α) ≤ (1 / 16) ^ N := OrderedFieldFacts.pow_nonneg (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
  have δ0 := boxWidth_nonneg C.le n
  have each : ∀ r, r ≤ boxCount n → Within (w ^ N * twoMoreTimes dirs (C.stepsAt n) N (fun r => (carry dirs w (C.stepsAt n) still r).1) r) ((1 / 16) ^ N * B) := fun r hr => by
    have h := H.far_layers_within hL hw N r hr
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hr
    have one := GammaFractions.one_le_pow (show 1 ≤ 1 + μ * boxWidth a b n by have := OrderedFieldFacts.mul_nonneg μ0 δ0; constructive_linarith)
    have g : (1 + μ * boxWidth a b n) ^ r ≤ B := by
      refine OrderedFieldFacts.le_trans ?_ hB
      rw [ht, OrderedFieldFacts.pow_add]
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (one t) (show 0 ≤ (1 + μ * boxWidth a b n) ^ r by have := one r; have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
      constructive_linarith
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left g p16
    unfold Within at h ⊢; constructor <;> constructive_linarith
  refine ⟨each _ (Nat.le_refl _), fun i => ?_⟩
  have s := rsum_within_even_rise (m := boxCount n) fun r hr => (each r (Nat.le_of_lt hr)).mul (C.step_within n r hr i)
  have count := boxWidth_mul_count a b n
  have e : (boxCount n : α) * ((1 / 16) ^ N * B * (C.speed * boxWidth a b n)) = (1 / 16) ^ N * (B * (C.speed * (b - a))) := by rw [← count]; constructive_ring
  rw [e] at s; exact s

/-- **Same layer aggregates, same readings in the end**: for every fine enough cut, the readings of two curves with the same layer aggregates
    differ by at most ε, at all squared strengths up to W at once. -/
theorem Curve.readings_near {a b a' b' : α} (C : Curve ι a b) (C' : Curve ι a' b') (h : C.layerAggregates = C'.layerAggregates) (dirs : List ι) {W ε : α} (hW : 0 ≤ W) (hε : 0 < ε) :
    EveryFineEnough fun n => ∀ w, 0 ≤ w → w ≤ W →
      Within ((carry dirs w (C.stepsAt n) still (boxCount n)).1 - (carry dirs w (C'.stepsAt n) still (boxCount n)).1) ε ∧
      dot dirs (fun i => (carry dirs w (C.stepsAt n) still (boxCount n)).2 i - (carry dirs w (C'.stepsAt n) still (boxCount n)).2 i)
        (fun i => (carry dirs w (C.stepsAt n) still (boxCount n)).2 i - (carry dirs w (C'.stepsAt n) still (boxCount n)).2 i) ≤ ε * ε := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have d0 : (0 : α) ≤ (dirs.length : α) := OrderedFieldFacts.natCast_nonneg
  have L0 : 0 < W + 1 := by constructive_linarith
  have WL : W ≤ (W + 1) * (W + 1) := by have := OrderedFieldFacts.mul_nonneg hW hW; constructive_linarith
  obtain ⟨μ, B, μ0, B1, room⟩ := C.room dirs L0
  obtain ⟨μ', B', μ0', B1', room'⟩ := C'.room dirs L0
  -- a share of ε for each direction
  obtain ⟨ε2, ε20, hε2⟩ : ∃ ε2, 0 < ε2 ∧ ((dirs.length : α) + 1) * ε2 = ε := by
    have D : 0 < (dirs.length : α) + 1 := by constructive_linarith
    have inv := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt D)
    refine ⟨((dirs.length : α) + 1)⁻¹ * ε, OrderedFieldFacts.mul_pos (OrderedFieldFacts.inv_pos_of_pos D) hε, ?_⟩
    calc _ = (((dirs.length : α) + 1)⁻¹ * ((dirs.length : α) + 1)) * ε := by constructive_ring
      _ = ε := by rw [inv]; constructive_ring
  have d2 := OrderedFieldFacts.mul_nonneg d0 (OrderedFieldFacts.le_of_lt ε20)
  have reach0 := OrderedFieldFacts.mul_nonneg (show 0 ≤ B by constructive_linarith) C.reach_nonneg
  have reach0' := OrderedFieldFacts.mul_nonneg (show 0 ≤ B' by constructive_linarith) C'.reach_nonneg
  obtain ⟨A, hA⟩ : ∃ A, A = B + B' + B * C.reach + B' * C'.reach := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; constructive_linarith
  have p16 : ∀ N : Nat, (0 : α) ≤ (1 / 16) ^ N := fun N => OrderedFieldFacts.pow_nonneg (by constructive_linarith)
  obtain ⟨N, hN⟩ := halving_to_zero (fun j => (1 / 16 : α) ^ j * A) (fun j => by
    have := OrderedFieldFacts.mul_nonneg (p16 j) A0
    rw [OrderedFieldFacts.pow_succ]; constructive_linarith) (ε2 * (1 / 2)) (by constructive_linarith)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = rsum (fun n => W ^ n * (dirs.length : α) ^ n) N := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; exact rsum_nonneg _ _ fun n _ => OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.pow_nonneg hW) (OrderedFieldFacts.pow_nonneg d0)
  obtain ⟨q, q0, hq⟩ : ∃ q, 0 < q ∧ Q * q ≤ ε2 * (1 / 2) := by
    have D : 0 < Q + 1 := by constructive_linarith
    have inv := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt D)
    have q0 : 0 < (Q + 1)⁻¹ * (ε2 * (1 / 2)) := OrderedFieldFacts.mul_pos (OrderedFieldFacts.inv_pos_of_pos D) (by constructive_linarith)
    refine ⟨_, q0, ?_⟩
    have e : (Q + 1) * ((Q + 1)⁻¹ * (ε2 * (1 / 2))) = ε2 * (1 / 2) := by
      calc _ = ((Q + 1)⁻¹ * (Q + 1)) * (ε2 * (1 / 2)) := by constructive_ring
        _ = _ := by rw [inv]; constructive_ring
    constructive_linarith
  refine ((room.and room').and (C.entries_near C' h (2 * N + 1) q0)).mono fun n ⟨⟨⟨r, rB⟩, ⟨r', rB'⟩⟩, near⟩ w w0 wW => ?_
  have wL : Within w ((W + 1) * (W + 1)) := ⟨by constructive_linarith, by constructive_linarith⟩
  obtain ⟨f1, f2⟩ := C.far_within dirs L0 wL μ0 r rB N
  obtain ⟨f1', f2'⟩ := C'.far_within dirs L0 wL μ0' r' rB' N
  have c1 : B * (C.speed * (b - a)) = B * C.reach := rfl
  have c1' : B' * (C'.speed * (b' - a')) = B' * C'.reach := rfl
  have hN : (1 / 16) ^ N * A ≤ ε2 * (1 / 2) := hN
  rw [hA] at hN
  have b1 := OrderedFieldFacts.mul_nonneg (p16 N) (show 0 ≤ B by constructive_linarith)
  have b1' := OrderedFieldFacts.mul_nonneg (p16 N) (show 0 ≤ B' by constructive_linarith)
  have b2 := OrderedFieldFacts.mul_nonneg (p16 N) reach0
  have b2' := OrderedFieldFacts.mul_nonneg (p16 N) reach0'
  constructor
  · have l := layers_near dirs w0 wW (OrderedFieldFacts.le_of_lt q0) (F := fun u => walkSum (C.corners (boxPoint a b n)) u (boxCount n))
      (F' := fun u => walkSum (C'.corners (boxPoint a' b' n)) u (boxCount n)) N fun u hu => near u (by constructive_linarith)
    rw [← hQ] at l
    have e := carry_eq_layers dirs w (C.stepsAt n) N (boxCount n)
    have e' := carry_eq_layers dirs w (C'.stepsAt n) N (boxCount n)
    rw [rsum_congr N fun m _ => show w ^ m * twoMoreTimes dirs (C.stepsAt n) m (fun _ => 1) (boxCount n)
      = w ^ m * pairedTotal dirs m fun u => walkSum (C.corners (boxPoint a b n)) u (boxCount n) by rw [Curve.stepsAt, twoMoreTimes_one_eq_pairedTotal]] at e
    rw [rsum_congr N fun m _ => show w ^ m * twoMoreTimes dirs (C'.stepsAt n) m (fun _ => 1) (boxCount n)
      = w ^ m * pairedTotal dirs m fun u => walkSum (C'.corners (boxPoint a' b' n)) u (boxCount n) by rw [Curve.stepsAt, twoMoreTimes_one_eq_pairedTotal]] at e'
    rw [e, e']
    unfold Within at l f1 f1' ⊢
    constructor <;> constructive_linarith
  · have each : ∀ i, Within ((carry dirs w (C.stepsAt n) still (boxCount n)).2 i - (carry dirs w (C'.stepsAt n) still (boxCount n)).2 i) ε2 := fun i => by
      have l := layers_near dirs w0 wW (OrderedFieldFacts.le_of_lt q0) (F := fun u => walkSum (C.corners (boxPoint a b n)) (i :: u) (boxCount n))
        (F' := fun u => walkSum (C'.corners (boxPoint a' b' n)) (i :: u) (boxCount n)) N fun u hu => near (i :: u) (by show u.length + 1 ≤ _; constructive_linarith)
      rw [← hQ] at l
      have e := needle_eq_layers dirs w (C.corners (boxPoint a b n)) N (boxCount n) i
      have e' := needle_eq_layers dirs w (C'.corners (boxPoint a' b' n)) N (boxCount n) i
      have f2 := f2 i
      have f2' := f2' i
      rw [c1] at f2
      rw [c1'] at f2'
      unfold Curve.stepsAt at f2 f2' ⊢
      rw [e, e']
      unfold Within at l f2 f2' ⊢
      constructor <;> constructive_linarith
    have s := (overDirections_within (fun i => (each i).mul (each i)) dirs).2
    refine OrderedFieldFacts.le_trans s ?_
    rw [← hε2]
    have := OrderedFieldFacts.mul_nonneg d2 d2
    have := OrderedFieldFacts.mul_nonneg d2 (OrderedFieldFacts.le_of_lt ε20)
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt ε20) (OrderedFieldFacts.le_of_lt ε20)
    constructive_linarith

end SameAggregates
/-! ## 10. A steady curve, cut finely, is a paced walk -/

section SteadyIsPaced
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- Finitely many picks make one list of picks. -/
theorem pick_each {β : Type} [Inhabited β] {P : Nat → β → Prop} : ∀ M, (∀ r, r < M → ∃ x, P r x) → ∃ f : Nat → β, ∀ r, r < M → P r (f r)
  | 0, _ => ⟨fun _ => default, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | M + 1, h => by
    obtain ⟨f, hf⟩ := pick_each M fun r hr => h r (Nat.lt_succ_of_lt hr)
    obtain ⟨x, hx⟩ := h M (Nat.lt_succ_self M)
    refine ⟨fun r => if r = M then x else f r, fun r hr => ?_⟩
    by_cases e : r = M
    · subst e; dsimp only; rw [ite_eq_left rfl]; exact hx
    · dsimp only; rw [ite_eq_right e]; exact hf r (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hr) e)

theorem boxWidth_pos {a b : α} (hab : a < b) : ∀ n, 0 < boxWidth a b n
  | 0 => by show 0 < b - a; constructive_linarith
  | n + 1 => by have := boxWidth_pos hab n; show 0 < boxWidth a b n / 2; constructive_linarith

theorem boxWidth_le {a b T : α} (h : b - a ≤ T) : ∀ n, boxWidth a b n ≤ boxWidth 0 T n
  | 0 => by show b - a ≤ T - 0; constructive_linarith
  | n + 1 => by have := boxWidth_le h n; show boxWidth a b n / 2 ≤ boxWidth 0 T n / 2; constructive_linarith

theorem dot_speed (dirs : List ι) {v : ι → α} {e : α} (h : ∀ i, Within (v i) e) : dot dirs v v ≤ (dirs.length : α) * (e * e) :=
  (overDirections_within (fun i => (h i).mul (h i)) dirs).2

/-- **A steady curve cut finely enough is a paced walk**, at any precision q for the lengths of its steps. -/
theorem Curve.Steady.paced {a b : α} {C : Curve ι a b} {dirs : List ι} (H : C.Steady dirs) (hab : a < b) :
    ∃ ρ0 p G : α, 0 < ρ0 ∧ 0 < p ∧ 1 ≤ G ∧ EveryFineEnough fun n => ∀ q0 : α, 0 < q0 → q0 ≤ 1 → ∃ (κ ζ : α) (lam mu : Nat → α),
      Paced dirs (C.stepsAt n) (boxCount n) κ ζ lam mu ∧ (1 + ζ) ^ boxCount n ≤ G ∧
        ∀ r, r < boxCount n → mu r ≤ (1 + q0) * lam r ∧ lam r ≤ p * boxWidth a b n ∧ 4 * κ ≤ ρ0 * (lam r * lam r) := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have d0 : (0 : α) ≤ (dirs.length : α) := OrderedFieldFacts.natCast_nonneg
  have sp0 := C.speed_nonneg
  obtain ⟨K, K0, Kt⟩ : ∃ K, 0 < K ∧ H.turning ≤ K := ⟨H.turning + 1, by have := H.turning_nonneg; constructive_linarith, by constructive_linarith⟩
  obtain ⟨m2, m20, hm2, _⟩ := root_from_below H.slowest_pos one0
  obtain ⟨m, hm⟩ : ∃ m, m = m2 * (1 / 2) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; constructive_linarith
  have mm := OrderedFieldFacts.mul_pos m0 m0
  obtain ⟨z, z0, hz⟩ : ∃ z, 0 < z ∧ z * m = 2 * K := by
    have inv := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt m0)
    refine ⟨2 * K * m⁻¹, OrderedFieldFacts.mul_pos (by constructive_linarith) (OrderedFieldFacts.inv_pos_of_pos m0), ?_⟩
    rw [OrderedFieldFacts.mul_assoc, inv]; constructive_ring
  obtain ⟨ρ0, ρ00, hρ0⟩ : ∃ ρ0, 0 < ρ0 ∧ ρ0 * (m * m) = 4 * K := by
    have inv := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt mm)
    refine ⟨4 * K * (m * m)⁻¹, OrderedFieldFacts.mul_pos (by constructive_linarith) (OrderedFieldFacts.inv_pos_of_pos mm), ?_⟩
    rw [OrderedFieldFacts.mul_assoc, inv]; constructive_ring
  obtain ⟨V, hV⟩ : ∃ V, V = (dirs.length : α) * (C.speed * C.speed) := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; exact OrderedFieldFacts.mul_nonneg d0 (OrderedFieldFacts.mul_nonneg sp0 sp0)
  obtain ⟨G, G1, hG⟩ := fine_power C.le (OrderedFieldFacts.le_of_lt z0)
  refine ⟨ρ0, V + 1, G, ρ00, by constructive_linarith, G1, (hG.and (fine_width C.le (OrderedFieldFacts.le_of_lt one0) H.reachIn_pos)).mono fun n ⟨g, reach⟩ q0 q00 q01 => ?_⟩
  have δ0 := boxWidth_pos hab n
  have cut := boxPoint_isCut C.le n
  have next := fun s => boxPoint_succ a b n s
  have steps := C.step_within n
  have reach : 1 * boxWidth a b n ≤ H.reachIn := reach
  have g : (1 + z * boxWidth a b n) ^ boxCount n ≤ G := g
  have never : ∀ s, s < boxCount n → H.slowest * (boxWidth a b n * boxWidth a b n) ≤ dot dirs (C.stepsAt n s) (C.stepsAt n s) := fun s hs => by
    have h := H.never_stops _ _ (cut.inside s (Nat.le_of_lt hs)).1 (cut.rises s hs) (cut.inside (s + 1) hs).2 (by rw [next]; constructive_linarith)
    have e : boxPoint a b n (s + 1) - boxPoint a b n s = boxWidth a b n := by rw [next]; constructive_ring
    rw [e] at h; exact h
  have top : ∀ s, s < boxCount n → dot dirs (C.stepsAt n s) (C.stepsAt n s) ≤ V * (boxWidth a b n * boxWidth a b n) := fun s hs => by
    have h := dot_speed dirs (steps s hs)
    rw [hV]; constructive_linarith
  have gentle : ∀ s, s + 1 < boxCount n → dot dirs (fun i => C.stepsAt n (s + 1) i - C.stepsAt n s i) (fun i => C.stepsAt n (s + 1) i - C.stepsAt n s i)
      ≤ K * (boxWidth a b n * boxWidth a b n) * (K * (boxWidth a b n * boxWidth a b n)) := fun s hs => by
    have hs' := Nat.lt_of_succ_lt hs
    have top := (cut.inside (s + 1 + 1) hs).2
    rw [next, next] at top
    have h := H.turns_gently _ (boxWidth a b n) (cut.inside s (Nat.le_of_lt hs')).1 (OrderedFieldFacts.le_of_lt δ0) top
    have dd := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt δ0) (OrderedFieldFacts.le_of_lt δ0)
    have m1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right Kt dd
    have m0 := OrderedFieldFacts.mul_nonneg H.turning_nonneg dd
    have m2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left m1 m0
    have m3 := OrderedFieldFacts.mul_le_mul_of_nonneg_right m1 (OrderedFieldFacts.le_trans m0 m1)
    have e : ∀ i, C.stepsAt n (s + 1) i - C.stepsAt n s i
        = C.place i (boxPoint a b n s + boxWidth a b n + boxWidth a b n) - C.place i (boxPoint a b n s + boxWidth a b n)
          - (C.place i (boxPoint a b n s + boxWidth a b n) - C.place i (boxPoint a b n s)) := fun i => by
      show C.place i (boxPoint a b n (s + 1 + 1)) - C.place i (boxPoint a b n (s + 1)) - (C.place i (boxPoint a b n (s + 1)) - C.place i (boxPoint a b n s)) = _
      rw [next, next]
    rw [funext e]; exact OrderedFieldFacts.le_trans h (OrderedFieldFacts.le_trans m2 m3)
  generalize boxWidth a b n = δ at *
  have dd := OrderedFieldFacts.mul_pos δ0 δ0
  -- a precision fine enough for the turning too
  obtain ⟨q, qp, qq, qz⟩ : ∃ q, 0 < q ∧ q ≤ q0 ∧ q ≤ z * δ * (1 / 2) := by
    have := OrderedFieldFacts.mul_pos z0 δ0
    by_cases h : q0 ≤ z * δ * (1 / 2)
    · exact ⟨q0, q00, OrderedFieldFacts.le_refl, h⟩
    · exact ⟨z * δ * (1 / 2), by constructive_linarith, OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le h), OrderedFieldFacts.le_refl⟩
  have : Inhabited α := ⟨0⟩
  obtain ⟨lam, hlam⟩ := pick_each (P := fun s x => 0 < x ∧ x * x ≤ dot dirs (C.stepsAt n s) (C.stepsAt n s) ∧
      dot dirs (C.stepsAt n s) (C.stepsAt n s) ≤ (1 + q) * x * ((1 + q) * x)) (boxCount n) fun s hs =>
    root_from_below (OrderedFieldFacts.lt_of_lt_of_le (OrderedFieldFacts.mul_pos H.slowest_pos dd) (never s hs)) qp
  -- no step is written down shorter than m·δ
  have low : ∀ s, s < boxCount n → m * δ ≤ lam s := fun s hs => by
    obtain ⟨l0, _, l2⟩ := hlam s hs
    have x := OrderedFieldFacts.mul_pos m0 δ0
    have h : m2 * δ ≤ (1 + q) * lam s := by
      refine Roots.le_of_sq_le (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos (by constructive_linarith) l0)) ?_
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_right hm2 (OrderedFieldFacts.le_of_lt dd)
      have := never s hs
      constructive_linarith
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show q ≤ 1 by constructive_linarith) (OrderedFieldFacts.le_of_lt l0)
    rw [hm]; constructive_linarith
  have qlam : ∀ s, s < boxCount n → q * lam s ≤ z * δ * (1 / 2) * lam s := fun s hs => OrderedFieldFacts.mul_le_mul_of_nonneg_right qz (OrderedFieldFacts.le_of_lt (hlam s hs).1)
  have slight : ∀ s, s < boxCount n → 2 * (K * (δ * δ)) ≤ z * δ * lam s := fun s hs => by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left (low s hs) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos z0 δ0))
    calc 2 * (K * (δ * δ)) = (2 * K) * (δ * δ) := by constructive_ring
      _ = z * δ * (m * δ) := by rw [← hz]; constructive_ring
      _ ≤ _ := this
  refine ⟨K * (δ * δ), z * δ, lam, fun s => (1 + q) * lam s, {
    turn_pos := OrderedFieldFacts.mul_pos K0 dd
    uneven_nonneg := OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos z0 δ0)
    never_stops := fun s hs => (hlam s hs).1
    at_least := fun s hs => (hlam s hs).2.1
    at_most := fun s hs => (hlam s hs).2.2
    lam_le_mu := fun s hs => by have := OrderedFieldFacts.mul_pos qp (hlam s hs).1; constructive_linarith
    mu_le := fun s hs => by
      have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show q ≤ 1 by constructive_linarith) (OrderedFieldFacts.le_of_lt (hlam s hs).1); constructive_linarith
    turns_gently := gentle
    even := fun s hs => by
      have hs' := Nat.lt_of_succ_lt hs
      obtain ⟨l0, _, l2⟩ := hlam s hs'
      have κ0 := OrderedFieldFacts.mul_pos K0 dd
      have mu0 : 0 < (1 + q) * lam s := OrderedFieldFacts.mul_pos (by constructive_linarith) l0
      have cs := (dot_within dirs mu0 κ0 l2 (gentle s hs)).2
      have e := dot_square dirs (C.stepsAt n s) (fun i => C.stepsAt n (s + 1) i - C.stepsAt n s i) 1 1
      rw [show (fun i => 1 * C.stepsAt n s i + 1 * (C.stepsAt n (s + 1) i - C.stepsAt n s i)) = C.stepsAt n (s + 1) from funext fun i => by constructive_ring] at e
      have h : lam (s + 1) ≤ (1 + q) * lam s + K * (δ * δ) := by
        refine Roots.le_of_sq_le (by constructive_linarith) (OrderedFieldFacts.le_trans (hlam (s + 1) hs).2.1 ?_)
        have := gentle s hs
        rw [e]; constructive_linarith
      have := qlam s hs'
      have := slight s hs'
      constructive_linarith
    slight := slight }, g, fun s hs => ?_⟩
  obtain ⟨l0, l1, _⟩ := hlam s hs
  refine ⟨?_, ?_, ?_⟩
  · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right qq (OrderedFieldFacts.le_of_lt l0); show (1 + q) * lam s ≤ _; constructive_linarith
  · refine Roots.le_of_sq_le (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos (by constructive_linarith) δ0)) (OrderedFieldFacts.le_trans l1 (OrderedFieldFacts.le_trans (top s hs) ?_))
    have := OrderedFieldFacts.mul_nonneg V0 (OrderedFieldFacts.le_of_lt dd)
    have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg V0 V0) (OrderedFieldFacts.le_of_lt dd)
    constructive_linarith
  · have x := OrderedFieldFacts.mul_pos m0 δ0
    have a1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right (low s hs) (OrderedFieldFacts.le_of_lt x)
    have a2 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (low s hs) (OrderedFieldFacts.le_of_lt l0)
    have a3 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_trans a1 a2) (OrderedFieldFacts.le_of_lt ρ00)
    calc 4 * (K * (δ * δ)) = (4 * K) * (δ * δ) := by constructive_ring
      _ = ρ0 * (m * δ * (m * δ)) := by rw [← hρ0]; constructive_ring
      _ ≤ _ := a3

theorem growth_le_power {a : Nat → α} {θ : α} (hθ : 0 ≤ θ) : ∀ {M : Nat}, (∀ r, r < M → 0 ≤ a r ∧ a r ≤ θ) → growth a M ≤ (1 + θ) ^ M
  | 0, _ => by show (1 : α) ≤ _; rw [OrderedFieldFacts.pow_zero]; exact OrderedFieldFacts.le_refl
  | M + 1, h => by
    have ih := growth_le_power hθ fun r hr => h r (Nat.lt_succ_of_lt hr)
    obtain ⟨a0, a1⟩ := h M (Nat.lt_succ_self M)
    have p := OrderedFieldFacts.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + a M by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith)
    have q := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 1 + a M ≤ 1 + θ by constructive_linarith)
      (show (0 : α) ≤ (1 + θ) ^ M from OrderedFieldFacts.pow_nonneg (by have := OrderedFieldFacts.zero_lt_one (α := α); constructive_linarith))
    rw [OrderedFieldFacts.pow_succ]; exact OrderedFieldFacts.le_trans p q

/-- What a cut into M steps of length at most ℓ must satisfy at strengths up to R, for either walk. -/
structure FineFor (M : Nat) (R ℓ E c : α) : Prop where
  width : 0 ≤ ℓ
  narrow : 4 * (R * ℓ) ≤ c
  small : 16 * (R * ℓ) ≤ 1
  under : (1 + 4 * (R * ℓ)) ^ M ≤ E
  seconds : (M : α) * (2 * (16 * (R * ℓ * (R * ℓ)) * (E * E))) ≤ 1
  extra : (1 + 2 * c * (4 * (R * ℓ))) ^ M ≤ 2

theorem fineFor_eventually {T p R c : α} (hT : 0 ≤ T) (hp : 0 < p) (hR : 0 < R) (hc : 0 < c) (hc' : c * (16 * (R * p * T)) ≤ 1) :
    ∃ E, 1 ≤ E ∧ EveryFineEnough fun n => FineFor (boxCount n) R (p * boxWidth 0 T n) E c := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have Rp := OrderedFieldFacts.mul_pos hR hp
  obtain ⟨E, E1, hE⟩ := fine_power hT (A := 4 * (R * p)) (by constructive_linarith)
  have EE := OrderedFieldFacts.mul_self_nonneg E
  have f1 := fine_width hT (A := 4 * (R * p)) (by constructive_linarith) hc
  have f2 := fine_width hT (A := 16 * (R * p)) (by constructive_linarith) one0
  have f3 := fine_width hT (A := 32 * (R * p * (R * p)) * (E * E) * T) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_nonneg
    (by have := OrderedFieldFacts.mul_self_nonneg (R * p); constructive_linarith) EE) hT) one0
  refine ⟨E, E1, (hE.and (f1.and (f2.and f3))).mono fun n ⟨h0, h1, h2, h3⟩ => ?_⟩
  have h0 : (1 + 4 * (R * p) * boxWidth 0 T n) ^ boxCount n ≤ E := h0
  have h1 : 4 * (R * p) * boxWidth 0 T n ≤ c := h1
  have h2 : 16 * (R * p) * boxWidth 0 T n ≤ 1 := h2
  have h3 : 32 * (R * p * (R * p)) * (E * E) * T * boxWidth 0 T n ≤ 1 := h3
  have count := boxWidth_mul_count 0 T n
  have δ0 := boxWidth_nonneg hT n
  have e : 4 * (R * p) * boxWidth 0 T n = 4 * (R * (p * boxWidth 0 T n)) := by constructive_ring
  generalize boxWidth 0 T n = δ at *
  have ℓ0 := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hp) δ0
  exact {
    width := ℓ0
    narrow := by constructive_linarith
    small := by constructive_linarith
    under := by rw [← e]; exact h0
    seconds := by
      calc _ = 32 * (R * p * (R * p)) * (E * E) * (δ * (boxCount n : α)) * δ := by constructive_ring
        _ = 32 * (R * p * (R * p)) * (E * E) * T * δ := by rw [count]; constructive_ring
        _ ≤ 1 := h3
    extra := by
      have h : (boxCount n : α) * (2 * c * (4 * (R * (p * δ)))) ≤ 1 / 2 := by
        calc _ = c * (8 * (R * p * (δ * (boxCount n : α)))) := by constructive_ring
          _ = c * (8 * (R * p * T)) := by rw [count]; constructive_ring
          _ ≤ 1 / 2 := by constructive_linarith
      have := power_le_twice_simple (h := 2 * c * (4 * (R * (p * δ)))) (by have := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hc) (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt hR) ℓ0); constructive_linarith) (boxCount n) h
      constructive_linarith }

/-- A paced walk is ready at every strength from ρ0 to R. -/
theorem Paced.ready {dirs : List ι} {v : Nat → ι → α} {M : Nat} {κ ζ : α} {lam mu : Nat → α} (H : Paced dirs v M κ ζ lam mu) {G ρ0 R ℓ E c w ρ ρ' : α}
    (hG : (1 + ζ) ^ M ≤ G) (each : ∀ r, r < M → lam r ≤ ℓ ∧ 4 * κ ≤ ρ0 * (lam r * lam r)) (F : FineFor M R ℓ E c) (c1 : c ≤ 1) (E1 : 1 ≤ E)
    (h0 : 0 < ρ) (h1 : ρ0 ≤ ρ) (h2 : ρ ≤ R) (h3 : ρ ≤ ρ') (h4 : ρ' ≤ 2 * ρ) (below : ρ * ρ ≤ w) (above : w ≤ ρ' * ρ') :
    Ready dirs v M κ ζ lam mu w ρ ρ' (16 * (R * ℓ * (R * ℓ))) E G c (4 * (R * ℓ)) := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have R0 : 0 < R := OrderedFieldFacts.lt_of_lt_of_le h0 h2
  have Rℓ := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt R0) F.width
  have mu2 : ∀ r, r < M → 0 < mu r ∧ mu r ≤ 2 * ℓ := fun r hr => ⟨OrderedFieldFacts.lt_of_lt_of_le (H.never_stops r hr) (H.lam_le_mu r hr), by
    have := H.mu_le r hr; have := (each r hr).1; constructive_linarith⟩
  have ρ'0 : 0 < ρ' := OrderedFieldFacts.lt_of_lt_of_le h0 h3
  have pull : ∀ r, r < M → 0 ≤ ρ' * mu r ∧ ρ' * mu r ≤ 4 * (R * ℓ) := fun r hr => by
    obtain ⟨m0, m1⟩ := mu2 r hr
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left m1 (OrderedFieldFacts.le_of_lt ρ'0)
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show ρ' ≤ 2 * R by constructive_linarith) F.width
    exact ⟨OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos ρ'0 m0), by constructive_linarith⟩
  exact {
    paced := H
    fits := {
      strength := h0, below := below, above := above, close := h3
      strong := fun r hr => OrderedFieldFacts.le_trans (each r hr).2 (OrderedFieldFacts.mul_le_mul_of_nonneg_right h1 (OrderedFieldFacts.mul_self_nonneg _))
      fine := fun r hr => by
        have a := (pull r hr).2
        have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show ρ' * mu r * 2 ≤ 1 / 2 by have := F.small; constructive_linarith) (OrderedFieldFacts.le_of_lt ρ'0)
        constructive_linarith
      second := fun r hr => by
        obtain ⟨p0, p1⟩ := pull r hr
        have a := OrderedFieldFacts.mul_le_mul_of_nonneg_right above (OrderedFieldFacts.mul_self_nonneg (mu r))
        have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left p1 p0
        have c := OrderedFieldFacts.mul_le_mul_of_nonneg_right p1 (show 0 ≤ 4 * (R * ℓ) by constructive_linarith)
        constructive_linarith
      seconds := by
        have a := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.natCast_nonneg (α := α) (a := M)) (OrderedFieldFacts.mul_self_nonneg (R * ℓ))
        have e : 1 ≤ E * E := by have := OrderedFieldFacts.mul_le_mul_of_nonneg_left E1 (show 0 ≤ E by constructive_linarith); constructive_linarith
        have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left e a
        have := F.seconds; constructive_linarith }
    second_nonneg := by have := OrderedFieldFacts.mul_self_nonneg (R * ℓ); constructive_linarith
    under := OrderedFieldFacts.le_trans (growth_le_power (show 0 ≤ 4 * (R * ℓ) by constructive_linarith) pull) F.under
    seconds := F.seconds
    turning := hG
    credit_nonneg := OrderedFieldFacts.le_trans (show 0 ≤ 4 * (R * ℓ) by constructive_linarith) F.narrow
    credit_le := c1
    width_nonneg := by constructive_linarith
    narrow := fun r hr => ⟨(pull r hr).2, OrderedFieldFacts.le_trans (pull r hr).2 F.narrow⟩
    extra := F.extra }

end SteadyIsPaced
/-! ## 11. Same layer aggregates, same curve -/

section SameCurve
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **firstPast**: the first stop, up to n, by which the total S has reached x; n if none has. -/
def firstPast (S : Nat → α) (x : α) : Nat → Nat
  | 0 => 0
  | n + 1 => if x ≤ S (firstPast S x n) then firstPast S x n else n + 1

theorem firstPast_spec (S : Nat → α) (x : α) : ∀ n, firstPast S x n ≤ n ∧ (x ≤ S (firstPast S x n) ∨ firstPast S x n = n) ∧
    (firstPast S x n = 0 ∨ ∃ k, firstPast S x n = k + 1 ∧ S k < x)
  | 0 => ⟨Nat.le_refl 0, .inr rfl, .inl rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := firstPast_spec S x n
    simp only [firstPast]
    by_cases h : x ≤ S (firstPast S x n)
    · rw [ite_eq_left h]; exact ⟨Nat.le_succ_of_le h1, .inl h, h3⟩
    · rw [ite_eq_right h]
      refine ⟨Nat.le_refl _, .inr rfl, .inr ⟨n, rfl, ?_⟩⟩
      rcases h2 with h2 | h2
      · exact absurd h2 h
      · rw [h2] at h; exact OrderedFieldFacts.lt_of_not_le h

theorem firstPast_mono (S : Nat → α) {x y : α} (hxy : x ≤ y) : ∀ n, firstPast S x n ≤ firstPast S y n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have ih := firstPast_mono S hxy n
    obtain ⟨x1, x2, _⟩ := firstPast_spec S x n
    obtain ⟨y1, _, _⟩ := firstPast_spec S y n
    simp only [firstPast]
    by_cases h : x ≤ S (firstPast S x n)
    · rw [ite_eq_left h]
      by_cases h' : y ≤ S (firstPast S y n)
      · rw [ite_eq_left h']; exact ih
      · rw [ite_eq_right h']; exact Nat.le_succ_of_le x1
    · have e : firstPast S x n = n := by rcases x2 with x2 | x2
                                         · exact absurd x2 h
                                         · exact x2
      have e' : firstPast S y n = n := Nat.le_antisymm y1 (by rw [e] at ih; exact ih)
      rw [ite_eq_right h, ite_eq_right (by rw [e'] ; rw [e] at h; exact fun h' => h (OrderedFieldFacts.le_trans hxy h'))]; exact Nat.le_refl _

/-- The steps of a walk add up to how far it got. -/
theorem rsum_stepOf (P : Nat → ι → α) (s : Nat) (i : ι) : ∀ t, rsum (fun r => stepOf P (s + r) i) t = P (s + t) i - P s i
  | 0 => by show 0 = P s i - P s i; constructive_ring
  | t + 1 => by show rsum _ t + (P (s + t + 1) i - P (s + t) i) = P (s + (t + 1)) i - P s i; rw [rsum_stepOf P s i t]; show _ = P (s + t + 1) i - _; constructive_ring

theorem rsum_backwards (f : Nat → α) : ∀ n, rsum (fun j => f (n - 1 - j)) n = rsum f n
  | 0 => rfl
  | n + 1 => by
    rw [rsum_front, rsum_congr n fun j _ => show f (n + 1 - 1 - (j + 1)) = f (n - 1 - j) by
      rw [show n + 1 - 1 - (j + 1) = n - 1 - j by constructive_linarith], rsum_backwards f n]
    show f n + _ = rsum f n + f n; constructive_ring

/-- There and back again gets as far as the two walks differ. -/
theorem rsum_thereAndBack (u v : Nat → ι → α) (m n : Nat) (i : ι) :
    rsum (fun r => thereAndBack u v m n r i) (m + n) = rsum (fun r => u r i) m - rsum (fun r => v r i) n := by
  rw [rsum_cut, rsum_congr m fun r hr => show thereAndBack u v m n r i = u r i by unfold thereAndBack; rw [ite_eq_left hr],
    rsum_congr n fun r hr => show thereAndBack u v m n (m + r) i = -1 * v (n - 1 - r) i by
      unfold thereAndBack; rw [ite_eq_right (by constructive_linarith), show m + n - 1 - (m + r) = n - 1 - r by constructive_linarith]; constructive_ring,
    rsum_mul, rsum_backwards fun r => v r i]
  constructive_ring

/-- The first j·j terms of 1 + 1/2 + 1/3 + … add up to at most 2j. -/
theorem harmonic_le {j : Nat} (hj : 0 < j) : rsum (fun k => ((k + 1 : Nat) : α)⁻¹) (j * j) ≤ 2 * (j : α) := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have pos : ∀ k : Nat, (0 : α) < ((k + 1 : Nat) : α) := fun k => by
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith
  have small : ∀ {k : Nat} {c : α}, 0 < c → c ≤ ((k + 1 : Nat) : α) → c * ((k + 1 : Nat) : α)⁻¹ ≤ 1 := fun {k c} c0 h => by
    have inv := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt (pos k))
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right h (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.inv_pos_of_pos (pos k)))
    constructive_linarith
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show j ≤ j * j from Nat.le_mul_of_pos_left j hj)
  have j0 : (0 : α) < (j : α) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj); exact pos i
  have inv := OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt j0)
  have ip := OrderedFieldFacts.inv_pos_of_pos j0
  rw [ht, rsum_cut]
  have a := rsum_le (fun k => ((k + 1 : Nat) : α)⁻¹) (fun _ => 1) j fun k _ => by
    have := small (k := k) one0 (by rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith)
    constructive_linarith
  have b := rsum_le (fun k => ((j + k + 1 : Nat) : α)⁻¹) (fun _ => (j : α)⁻¹) t fun k _ => by
    have := small (k := j + k) j0 (OrderedFieldFacts.natCast_le_natCast_of_le (by constructive_linarith))
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left this (OrderedFieldFacts.le_of_lt ip)
    calc ((j + k + 1 : Nat) : α)⁻¹ = ((j : α)⁻¹ * (j : α)) * ((j + k + 1 : Nat) : α)⁻¹ := by rw [inv]; constructive_ring
      _ ≤ _ := by constructive_linarith
  rw [rsum_of_constant] at a b
  have tj : (t : α) ≤ (j : α) * (j : α) := by
    rw [← OrderedFieldFacts.natCast_mul]; exact OrderedFieldFacts.natCast_le_natCast_of_le (by rw [ht]; exact Nat.le_add_left t j)
  have c := OrderedFieldFacts.mul_le_mul_of_nonneg_right tj (OrderedFieldFacts.le_of_lt ip)
  have e : (j : α) * (j : α) * (j : α)⁻¹ = (j : α) := by
    calc _ = (j : α) * ((j : α)⁻¹ * (j : α)) := by constructive_ring
      _ = _ := by rw [inv]; constructive_ring
  constructive_linarith

/-- One more step's length, added over at most M steps, is at most the longest step times M. -/
theorem rsum_le_const {f : Nat → α} {c : α} (hc : 0 ≤ c) {m M : Nat} (hm : m ≤ M) (h : ∀ r, r < m → f r ≤ c) : rsum f m ≤ (M : α) * c := by
  have a := rsum_le f (fun _ => c) m h
  rw [rsum_of_constant] at a
  exact OrderedFieldFacts.le_trans a (OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le hm) hc)

theorem boxWidth_scale (T : α) : ∀ n, boxWidth 0 T n = T * boxWidth 0 1 n
  | 0 => by show T - 0 = T * (1 - 0); constructive_ring
  | n + 1 => by have := boxWidth_scale T n; show boxWidth 0 T n / 2 = T * (boxWidth 0 1 n / 2); rw [this]; constructive_linarith

/-- (1 + A/M)^M is at most 4^j when A is at most j, for M = 2, 4, 8, …. -/
theorem power_le_four {T A : α} (hT : 0 ≤ T) (hA : 0 ≤ A) {j : Nat} (hj : A * T ≤ (j : α)) (n : Nat) :
    (1 + A * boxWidth 0 T (n + 1)) ^ boxCount (n + 1) ≤ 4 ^ j := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have y0 : (0 : α) ≤ boxWidth 0 1 (n + 1) := boxWidth_nonneg (OrderedFieldFacts.le_of_lt one0) _
  have half : (boxCount n : α) * boxWidth 0 1 (n + 1) ≤ 1 / 2 := by
    have := boxWidth_mul_boxCount_early (0 : α) 1 1 n
    rw [this]; show (1 - 0 : α) / 2 ≤ _; constructive_linarith
  have base : (1 + boxWidth 0 1 (n + 1)) ^ boxCount (n + 1) ≤ (4 : α) := by
    have a := power_le_twice_simple y0 (boxCount n) half
    have p : (0 : α) ≤ (1 + boxWidth 0 1 (n + 1)) ^ boxCount n := OrderedFieldFacts.pow_nonneg (by constructive_linarith)
    show _ ^ (2 * boxCount n) ≤ _
    rw [Nat.two_mul, OrderedFieldFacts.pow_add]
    generalize (1 + boxWidth 0 1 (n + 1) : α) ^ boxCount n = x at *
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show x ≤ 2 by constructive_linarith) p
    constructive_linarith
  have all : ∀ j : Nat, (1 + (j : α) * boxWidth 0 1 (n + 1)) ^ boxCount (n + 1) ≤ 4 ^ j := by
    intro j
    induction j with
    | zero => rw [Semiring.natCast_zero, OrderedFieldFacts.pow_zero, show (1 : α) + 0 * boxWidth 0 1 (n + 1) = 1 by constructive_ring, OrderedFieldFacts.one_pow]
              exact OrderedFieldFacts.le_refl
    | succ j ih =>
      have j0 : (0 : α) ≤ (j : α) := OrderedFieldFacts.natCast_nonneg
      have jy := OrderedFieldFacts.mul_nonneg j0 y0
      have s : 1 + ((j + 1 : Nat) : α) * boxWidth 0 1 (n + 1) ≤ (1 + (j : α) * boxWidth 0 1 (n + 1)) * (1 + boxWidth 0 1 (n + 1)) := by
        rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]
        have := OrderedFieldFacts.mul_nonneg jy y0; constructive_linarith
      have c0 : (0 : α) ≤ ((j + 1 : Nat) : α) := OrderedFieldFacts.natCast_nonneg
      have p := FractionPowers.pow_le_pow_of_le (show 0 ≤ 1 + ((j + 1 : Nat) : α) * boxWidth 0 1 (n + 1) by
        have := OrderedFieldFacts.mul_nonneg c0 y0; constructive_linarith) s (boxCount (n + 1))
      rw [OrderedFieldFacts.mul_pow] at p
      have q := OrderedFieldFacts.mul_le_mul_of_nonneg_right ih (show (0 : α) ≤ (1 + boxWidth 0 1 (n + 1)) ^ boxCount (n + 1) from OrderedFieldFacts.pow_nonneg (by constructive_linarith))
      have r := OrderedFieldFacts.mul_le_mul_of_nonneg_left base (show (0 : α) ≤ 4 ^ j from OrderedFieldFacts.pow_nonneg (by constructive_linarith))
      rw [OrderedFieldFacts.pow_succ (4 : α)]
      exact OrderedFieldFacts.le_trans p (OrderedFieldFacts.le_trans q r)
  refine OrderedFieldFacts.le_trans (FractionPowers.pow_le_pow_of_le ?_ ?_ _) (all j)
  · have := OrderedFieldFacts.mul_nonneg hA (boxWidth_nonneg hT (n + 1)); constructive_linarith
  · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right hj y0
    rw [boxWidth_scale]; constructive_linarith

end SameCurve
section Assembly
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **A walk whose readings stay bounded gets nowhere.**
    Plain words: if the reading of a walk stays under B at j·j evenly spaced squared strengths, and the steps are short, the walk ends close
    to where it began, and closer the larger j is. -/
theorem RoomToGrow.gets_nowhere {dirs : List ι} {X : Nat → ι → α} {M : Nat} {L e x : α} (H : RoomToGrow dirs X M L e x) {j : Nat} (hj : 0 < j) {γ B ε q : α}
    (hγ : 0 < γ) (hL : L = (j : α) * (j : α) * γ) (far : (1 / 16) ^ (2 * (j * j) + 1) * (1 + x) ^ M ≤ 1)
    (up : ∀ k, k < j * j → Within (carry dirs (((k + 1 : Nat) : α) * ((j : α) * (j : α) * (γ * γ))) X still M).1 B) (B2 : 2 ≤ B)
    (q0 : 0 ≤ q) (turn : ∀ r, r < M → L * L * dot dirs (X r) (X r) ≤ q) (hq : (1 + q) ^ M ≤ 4)
    (enough : 16 * (B + 2) ≤ ε * ((j : α) * (γ * γ))) (short : rsum (fun r => dot dirs (X r) (X r)) M ≤ ε * (1 / 2)) :
    dot dirs (fun i => rsum (fun r => X r i) M) (fun i => rsum (fun r => X r i) M) ≤ ε := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have j0 : (0 : α) < (j : α) := OrderedFieldFacts.lt_of_lt_of_le one0 (by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) hj; rwa [show Nat.succ 0 = 1 from rfl, Semiring.natCast_one] at this)
  have jj := OrderedFieldFacts.mul_pos j0 j0
  have γγ := OrderedFieldFacts.mul_pos hγ hγ
  have L0 : 0 < L := by rw [hL]; exact OrderedFieldFacts.mul_pos jj hγ
  obtain ⟨h, hh⟩ : ∃ h, h = (j : α) * (j : α) * (γ * γ) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; exact OrderedFieldFacts.mul_pos jj γγ
  rw [← hh] at up
  have cast : ((j * j : Nat) : α) = (j : α) * (j : α) := OrderedFieldFacts.natCast_mul j j
  have reach : ((j * j : Nat) : α) * h = L * L := by rw [cast, hh, hL]; constructive_ring
  have n0 : 0 < j * j := Nat.mul_pos hj hj
  have first := (H.first_layer_within L0 n0 h0 (by rw [reach]; exact OrderedFieldFacts.le_refl) far up fun k hk => by
    have k0 : (0 : α) ≤ ((k + 1 : Nat) : α) := OrderedFieldFacts.natCast_nonneg
    have kL : ((k + 1 : Nat) : α) * h ≤ L * L := by
      rw [← reach]; exact OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le hk) (OrderedFieldFacts.le_of_lt h0)
    have t := carry_turns dirs (OrderedFieldFacts.mul_nonneg k0 (OrderedFieldFacts.le_of_lt h0)) (fun r hr => OrderedFieldFacts.le_trans
      (OrderedFieldFacts.mul_le_mul_of_nonneg_right kL (dot_self_nonneg dirs (X r))) (turn r hr)) hq q0
    exact ⟨by have := t.1; constructive_linarith, OrderedFieldFacts.le_trans t.2 B2⟩).2
  have layer := first_layer dirs X M
  -- the total of the bounds
  have inv : ∀ {y : α}, 0 < y → y⁻¹ * y = 1 := fun hy => OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt hy)
  have share : rsum (fun k => 2 * ((B + 2) * (((k + 1 : Nat) : α) * h)⁻¹)) (j * j) * h = 2 * (B + 2) * rsum (fun k => ((k + 1 : Nat) : α)⁻¹) (j * j) := by
    rw [← rsum_mul, show ∀ a b : α, a * b = b * a from OrderedFieldFacts.mul_comm, ← rsum_mul]
    refine rsum_congr (j * j) fun k _ => ?_
    have k0 : (0 : α) < ((k + 1 : Nat) : α) := by
      rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith
    have a := inv (OrderedFieldFacts.mul_pos k0 h0)
    have b := inv k0
    generalize ((k + 1 : Nat) : α) = K at *
    calc h * (2 * ((B + 2) * (K * h)⁻¹)) = 2 * (B + 2) * ((K * h)⁻¹ * h) * 1 := by constructive_ring
      _ = 2 * (B + 2) * ((K * h)⁻¹ * h) * (K⁻¹ * K) := by rw [b]
      _ = 2 * (B + 2) * (((K * h)⁻¹ * (K * h)) * K⁻¹) := by constructive_ring
      _ = 2 * (B + 2) * K⁻¹ := by rw [a]; constructive_ring
  have harm := OrderedFieldFacts.mul_le_mul_of_nonneg_left (harmonic_le (α := α) hj) (show 0 ≤ 2 * (B + 2) by constructive_linarith)
  rw [← share] at harm
  have goal : rsum (fun k => 2 * ((B + 2) * (((k + 1 : Nat) : α) * h)⁻¹)) (j * j) ≤ ε * (1 / 4) := by
    refine OrderedFieldFacts.le_of_mul_le_mul_right (c := h) (OrderedFieldFacts.le_trans harm ?_) h0
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_left enough (OrderedFieldFacts.le_of_lt j0)
    rw [hh]; constructive_linarith
  constructive_linarith

/-- A step of there and back is a step of one of the two walks, forward or undone. -/
theorem thereAndBack_cases {u v : Nat → ι → α} {m n : Nat} {p : (ι → α) → Prop} (hu : ∀ r, r < m → p (u r)) (hv : ∀ r, r < n → p fun i => -v r i) :
    ∀ r, r < m + n → p (thereAndBack u v m n r) := fun r hr => by
  unfold thereAndBack
  by_cases h : r < m
  · rw [ite_eq_left h]; exact hu r h
  · rw [ite_eq_right h]; exact hv _ (by constructive_linarith)

end Assembly
section Main
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- More steps, more growth. -/
theorem power_le_power_of_le {y : α} (hy : 1 ≤ y) {m N : Nat} (h : m ≤ N) : y ^ m ≤ y ^ N := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have a := GammaFractions.one_le_pow hy t
  have b : (0 : α) ≤ y ^ m := OrderedFieldFacts.le_trans (OrderedFieldFacts.le_of_lt OrderedFieldFacts.zero_lt_one) (GammaFractions.one_le_pow hy m)
  have := OrderedFieldFacts.mul_le_mul_of_nonneg_left a b
  rw [OrderedFieldFacts.pow_add]; constructive_linarith

theorem inverse_of_pos {y : α} (hy : 0 < y) : ∃ z, 0 < z ∧ z * y = 1 :=
  ⟨y⁻¹, OrderedFieldFacts.inv_pos_of_pos hy, OrderedFieldFacts.inv_mul_cancel _ (OrderedFieldFacts.ne_of_gt hy)⟩

/-- Same layer aggregates, same far end: the lengths in each direction are the first aggregates. -/
theorem Curve.same_reach {a b a' b' : α} (C : Curve ι a b) (C' : Curve ι a' b') (h : C.layerAggregates = C'.layerAggregates) (i : ι) :
    C.place i b - C.place i a = C'.place i b' - C'.place i a' := by
  have e := congrArg (fun r => LayerAggregates.length r i) h
  rw [C.length_layerAggregates, C'.length_layerAggregates] at e
  have x := BracketConstructiveReal.exact e
  exact Std.IsPartialOrder.le_antisymm _ _ (x.1 0) (x.2 0)

/-- The two walks of paced steps at every strength the proof uses, matched by length: what `Ready.pairing_le` needs. -/
theorem matched_sums {lam mu lam' : Nat → α} {M : Nat} {q0 ρ ρ' R Λ c D g0 : α} (hρ : 0 ≤ ρ) (hR : ρ ≤ R) (hq : 0 ≤ q0) (hq1 : q0 ≤ 1) (hρ' : ρ' ≤ (1 + q0) * ρ) (hρ'0 : 0 ≤ ρ')
    (l0 : ∀ r, r < M → 0 ≤ lam r) (m1 : ∀ r, r < M → mu r ≤ (1 + q0) * lam r) (hΛ : rsum lam M ≤ Λ)
    (credit : 3 * (q0 * (R * Λ)) + R * D + R * g0 ≤ c) (D0 : 0 ≤ D) (g00 : 0 ≤ g0) (Λ0 : 0 ≤ Λ) :
    (∀ s s' : Nat, s ≤ M → rsum lam s ≤ rsum lam' s' + (D + g0) → rsum (fun r => ρ' * mu r) s ≤ c + rsum (fun r => ρ * lam' r) s') ∧
      ∀ s, s ≤ M → rsum (fun r => ρ' * mu (s + r)) (M - s) ≤ c + rsum (fun r => ρ * lam (s + r)) (M - s) := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  -- any stretch, written down long, is at most the same stretch written down short, and a little more
  have stretch : ∀ s t, s + t ≤ M → rsum (fun r => ρ' * mu (s + r)) t ≤ ρ * rsum (fun r => lam (s + r)) t + 3 * (q0 * (R * Λ)) := fun s t ht => by
    have a := rsum_le (fun r => ρ' * mu (s + r)) (fun r => ((1 + q0) * (1 + q0) * ρ) * lam (s + r)) t fun r hr => by
      have hr : s + r < M := by constructive_linarith
      have x := OrderedFieldFacts.mul_le_mul_of_nonneg_left (m1 _ hr) hρ'0
      have y := OrderedFieldFacts.mul_le_mul_of_nonneg_right hρ' (OrderedFieldFacts.mul_nonneg (show 0 ≤ 1 + q0 by constructive_linarith) (l0 _ hr))
      constructive_linarith
    rw [rsum_mul (c := (1 + q0) * (1 + q0) * ρ)] at a
    have t0 : 0 ≤ rsum (fun r => lam (s + r)) t := rsum_nonneg _ _ fun r hr => l0 _ (by constructive_linarith)
    have tΛ : rsum (fun r => lam (s + r)) t ≤ Λ := by
      refine OrderedFieldFacts.le_trans ?_ hΛ
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [rsum_cut, rsum_cut]
      have := rsum_nonneg (fun r => lam r) s fun r hr => l0 r (by constructive_linarith)
      have := rsum_nonneg (fun r => lam (s + t + r)) k fun r hr => l0 _ (by constructive_linarith)
      constructive_linarith
    generalize rsum (fun r => lam (s + r)) t = Y at *
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left tΛ hρ
    have b' := OrderedFieldFacts.mul_le_mul_of_nonneg_right hR Λ0
    have c := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_trans b b') hq
    have d := OrderedFieldFacts.mul_le_mul_of_nonneg_right hq1 (OrderedFieldFacts.mul_nonneg hq (OrderedFieldFacts.mul_nonneg hρ t0))
    constructive_linarith
  have rΛ := OrderedFieldFacts.mul_nonneg hq (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_trans hρ hR) Λ0)
  have r1 := OrderedFieldFacts.mul_le_mul_of_nonneg_right hR D0
  have r2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right hR g00
  have r3 := OrderedFieldFacts.mul_nonneg hρ D0
  have r4 := OrderedFieldFacts.mul_nonneg hρ g00
  constructor
  · intro s s' hs h
    have a := stretch 0 s (by constructive_linarith)
    simp only [Nat.zero_add] at a
    have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left h hρ
    rw [rsum_mul (c := ρ)]; constructive_linarith
  · intro s hs
    have a := stretch s (M - s) (by constructive_linarith)
    rw [rsum_mul (c := ρ)]; constructive_linarith

/-- The numbers the proof picks before it cuts: j·j strengths up to L², a credit c, a stronger reading R that compares lengths to within g0,
    with its own credit c', and the precision q0 at which lengths are written down. -/
structure Choices (ρ0 p G T S d ε B : α) (j : Nat) (γ L c g0 R c' q0 : α) : Prop where
  j_pos : 0 < j
  γ_pos : 0 < γ
  hγ : γ * (4 * (S * (d + 1)) * T + 1) = 1
  enough : 16 * (B + 2) ≤ ε * ((j : α) * (γ * γ))
  strong : 2 * ρ0 ≤ (j : α) * γ
  hL : L = (j : α) * (j : α) * γ
  L_pos : 0 < L
  c_pos : 0 < c
  hc : c * (16 * (L * p * T) + 1) = 1
  g_pos : 0 < g0
  hg : L * g0 ≤ c * (1 / 4)
  R_pos : 0 < R
  hR : ρ0 ≤ R
  hR' : 160 * G < 1 + R * g0
  c'_pos : 0 < c'
  hc' : c' * (16 * (R * p * T) + 1) = 1
  q_pos : 0 < q0
  q_le : q0 ≤ 1
  exact : 3 * (q0 * (L * (p * T))) ≤ c * (1 / 4)
  exact' : 3 * (q0 * (R * (p * T))) ≤ c'

theorem choices_exist {ρ0 p G T S d ε B : α} (ρ00 : 0 < ρ0) (p0 : 0 < p) (G1 : 1 ≤ G) (T0 : 0 < T) (S0 : 0 ≤ S) (d0 : 0 ≤ d) (hε : 0 < ε) (B2 : 2 ≤ B) :
    ∃ (j : Nat) (γ L c g0 R c' q0 : α), Choices ρ0 p G T S d ε B j γ L c g0 R c' q0 := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  -- how strongly to read, and at how many strengths
  have Sd := OrderedFieldFacts.mul_nonneg S0 (show 0 ≤ d + 1 by constructive_linarith)
  obtain ⟨γ, γ0, hγ⟩ := inverse_of_pos (show 0 < 4 * (S * (d + 1)) * T + 1 by
    have := OrderedFieldFacts.mul_nonneg Sd (OrderedFieldFacts.le_of_lt T0); constructive_linarith)
  have γγ := OrderedFieldFacts.mul_pos γ0 γ0
  obtain ⟨j, hj, j1, j2⟩ : ∃ j : Nat, 0 < j ∧ 16 * (B + 2) ≤ ε * ((j : α) * (γ * γ)) ∧ 2 * ρ0 ≤ (j : α) * γ := by
    obtain ⟨u, u0, hu⟩ := inverse_of_pos (OrderedFieldFacts.mul_pos hε γγ)
    obtain ⟨t, t0, ht⟩ := inverse_of_pos γ0
    obtain ⟨j, hj⟩ := OrderedFieldFacts.WholeNumbersUnbounded.exists_nat_ge (16 * (B + 2) * u + 2 * ρ0 * t)
    have x := OrderedFieldFacts.mul_pos (show 0 < 16 * (B + 2) by constructive_linarith) u0
    have y := OrderedFieldFacts.mul_pos (show 0 < 2 * ρ0 by constructive_linarith) t0
    have j0 : 0 < j := Nat.pos_of_ne_zero fun e => by
      rw [e, Semiring.natCast_zero] at hj; exact OrderedFieldFacts.lt_irrefl (0 : α) (by constructive_linarith)
    refine ⟨j, j0, ?_, ?_⟩
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show 16 * (B + 2) * u ≤ (j : α) by constructive_linarith) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos hε γγ))
      calc 16 * (B + 2) = 16 * (B + 2) * (u * (ε * (γ * γ))) := by rw [hu]; constructive_ring
        _ ≤ _ := by constructive_linarith
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show 2 * ρ0 * t ≤ (j : α) by constructive_linarith) (OrderedFieldFacts.le_of_lt γ0)
      calc 2 * ρ0 = 2 * ρ0 * (t * γ) := by rw [ht]; constructive_ring
        _ ≤ _ := by constructive_linarith
  have j0 : (1 : α) ≤ (j : α) := by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) hj; rwa [show Nat.succ 0 = 1 from rfl, Semiring.natCast_one] at this
  have cast : ((j * j : Nat) : α) = (j : α) * (j : α) := OrderedFieldFacts.natCast_mul j j
  obtain ⟨L, hL⟩ : ∃ x, x = (j : α) * (j : α) * γ := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; exact OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos (by constructive_linarith) (by constructive_linarith)) γ0
  obtain ⟨c, c0, hc⟩ := inverse_of_pos (show 0 < 16 * (L * p * T) + 1 by
    have := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos L0 p0) T0; constructive_linarith)
  have LpT := OrderedFieldFacts.mul_pos c0 (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos L0 p0) T0)
  -- the one stronger reading that compares the two lengths
  obtain ⟨g0, g00, hg0⟩ : ∃ g0, 0 < g0 ∧ L * g0 ≤ c * (1 / 4) := by
    obtain ⟨u, u0, hu⟩ := inverse_of_pos L0
    refine ⟨u * (c * (1 / 4)), OrderedFieldFacts.mul_pos u0 (by constructive_linarith), ?_⟩
    calc _ = u * L * (c * (1 / 4)) := by constructive_ring
      _ ≤ _ := by rw [hu]; constructive_linarith
  obtain ⟨R, hR0, hR1, hR2⟩ : ∃ R, 0 < R ∧ ρ0 ≤ R ∧ 160 * G < 1 + R * g0 := by
    obtain ⟨u, u0, hu⟩ := inverse_of_pos g00
    have := OrderedFieldFacts.mul_pos (show 0 < 160 * G by constructive_linarith) u0
    refine ⟨160 * G * u + ρ0, by constructive_linarith, by constructive_linarith, ?_⟩
    have := OrderedFieldFacts.mul_pos ρ00 g00
    calc 160 * G = 160 * G * (u * g0) := by rw [hu]; constructive_ring
      _ < _ := by constructive_linarith
  obtain ⟨c', c'0, hc'⟩ := inverse_of_pos (show 0 < 16 * (R * p * T) + 1 by
    have := OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hR0 p0) T0; constructive_linarith)
  have RpT := OrderedFieldFacts.mul_pos c'0 (OrderedFieldFacts.mul_pos (OrderedFieldFacts.mul_pos hR0 p0) T0)
  -- how exactly to write down lengths
  obtain ⟨q0, q00, q01, q02, q03⟩ : ∃ q0, 0 < q0 ∧ q0 ≤ 1 ∧ 3 * (q0 * (L * (p * T))) ≤ c * (1 / 4) ∧ 3 * (q0 * (R * (p * T))) ≤ c' := by
    have x := OrderedFieldFacts.mul_pos L0 (OrderedFieldFacts.mul_pos p0 T0)
    have y := OrderedFieldFacts.mul_pos hR0 (OrderedFieldFacts.mul_pos p0 T0)
    obtain ⟨u, u0, hu⟩ := inverse_of_pos (show 0 < 1 + 12 * (L * (p * T)) + 12 * (R * (p * T)) + c + c' by constructive_linarith)
    have cc := OrderedFieldFacts.mul_pos c0 c'0
    have c1 : c ≤ 1 := by constructive_linarith
    have c1' : c' ≤ 1 := by constructive_linarith
    have k1 := OrderedFieldFacts.mul_le_mul_of_nonneg_left c1' (OrderedFieldFacts.le_of_lt c0)
    have k2 := OrderedFieldFacts.mul_le_mul_of_nonneg_right c1 (OrderedFieldFacts.le_of_lt c'0)
    have ux := OrderedFieldFacts.mul_pos u0 x
    have uy := OrderedFieldFacts.mul_pos u0 y
    have uc := OrderedFieldFacts.mul_pos u0 c0
    have uc' := OrderedFieldFacts.mul_pos u0 c'0
    refine ⟨c * c' * u, OrderedFieldFacts.mul_pos cc u0, ?_, ?_, ?_⟩
    · have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show c * c' ≤ 1 by constructive_linarith) (OrderedFieldFacts.le_of_lt u0)
      constructive_linarith
    · have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 12 * (u * (L * (p * T))) ≤ 1 by constructive_linarith) (OrderedFieldFacts.le_of_lt cc)
      constructive_linarith
    · have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 12 * (u * (R * (p * T))) ≤ 1 by constructive_linarith) (OrderedFieldFacts.le_of_lt cc)
      constructive_linarith
  exact ⟨j, γ, L, c, g0, R, c', q0, ⟨hj, γ0, hγ, j1, j2, hL, L0, c0, hc, g00, hg0, hR0, hR1, hR2, c'0, hc', q00, q01, q02, q03⟩⟩

/-- A paced walk whose steps are written down at precision q0, none longer than ℓ, and strong enough from ρ0 on. -/
structure Written (dirs : List ι) (v : Nat → ι → α) (M : Nat) (ρ0 ℓ G q0 κ ζ : α) (lam mu : Nat → α) : Prop where
  paced : Paced dirs v M κ ζ lam mu
  turning : (1 + ζ) ^ M ≤ G
  precise : ∀ r, r < M → mu r ≤ (1 + q0) * lam r
  each : ∀ r, r < M → lam r ≤ ℓ ∧ 4 * κ ≤ ρ0 * (lam r * lam r)

theorem Written.nonneg {dirs : List ι} {v : Nat → ι → α} {M : Nat} {ρ0 ℓ G q0 κ ζ : α} {lam mu : Nat → α} (W : Written dirs v M ρ0 ℓ G q0 κ ζ lam mu) :
    ∀ r, r < M → 0 ≤ lam r := fun r hr => OrderedFieldFacts.le_of_lt (W.paced.never_stops r hr)

theorem Written.total {dirs : List ι} {v : Nat → ι → α} {M : Nat} {ρ0 ℓ G q0 κ ζ Λ : α} {lam mu : Nat → α} (W : Written dirs v M ρ0 ℓ G q0 κ ζ lam mu)
    (ℓ0 : 0 ≤ ℓ) (hΛ : (M : α) * ℓ = Λ) : rsum lam M ≤ Λ := by
  rw [← hΛ]; exact rsum_le_const ℓ0 (Nat.le_refl _) fun r hr => (W.each r hr).1

section TwoWalks
variable {dirs : List ι} {v v' : Nat → ι → α} {M : Nat} {ρ0 p G T S d ε ℓ κ ζ κ' ζ' : α} {lam mu lam' mu' : Nat → α}
  {j : Nat} {γ L c g0 R c' q0 E E' e : α}

/-- The two lengths can't differ by more than g0, or the stronger reading would tell them apart. -/
theorem lengths_agree (W : Written dirs v M ρ0 ℓ G q0 κ ζ lam mu) (W' : Written dirs v' M ρ0 ℓ G q0 κ' ζ' lam' mu') (K : Choices ρ0 p G T S d ε (1443 * G) j γ L c g0 R c' q0)
    (F : FineFor M R ℓ E' c') (E1 : 1 ≤ E') (p0 : 0 < p) (T0 : 0 < T) (hℓ : (M : α) * ℓ = p * T)
    (near : (carry dirs (R * R) v still M).1 ≤ (carry dirs (R * R) v' still M).1 + 1) : rsum lam M ≤ g0 + rsum lam' M := by
  have R0 := K.R_pos
  have q00 := K.q_pos
  have pT := OrderedFieldFacts.mul_pos p0 T0
  have RpT := OrderedFieldFacts.mul_pos K.c'_pos (OrderedFieldFacts.mul_pos R0 pT)
  have c1 : c' ≤ 1 := by have := K.hc'; constructive_linarith
  have ra := W.paced.ready (w := R * R) (ρ' := R) W.turning W.each F c1 E1 R0 K.hR OrderedFieldFacts.le_refl OrderedFieldFacts.le_refl (by constructive_linarith) OrderedFieldFacts.le_refl OrderedFieldFacts.le_refl
  have rb := W'.paced.ready (w := R * R) (ρ' := R) W'.turning W'.each F c1 E1 R0 K.hR OrderedFieldFacts.le_refl OrderedFieldFacts.le_refl (by constructive_linarith) OrderedFieldFacts.le_refl OrderedFieldFacts.le_refl
  have loose := (matched_sums (lam' := lam) (M := M) (q0 := q0) (ρ := R) (ρ' := R) (R := R) (Λ := p * T) (c := c') (D := 0) (g0 := 0) (OrderedFieldFacts.le_of_lt R0) OrderedFieldFacts.le_refl
    (OrderedFieldFacts.le_of_lt q00) K.q_le (by have := OrderedFieldFacts.mul_pos q00 R0; constructive_linarith) (OrderedFieldFacts.le_of_lt R0) W'.nonneg W'.precise (W'.total F.width hℓ)
    (by have := K.exact'; constructive_linarith) OrderedFieldFacts.le_refl OrderedFieldFacts.le_refl (OrderedFieldFacts.le_of_lt pT)).2 0 (Nat.zero_le _)
  simp only [Nat.zero_add, Nat.sub_zero] at loose
  have k := ra.length_le rb (g := R * g0) (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.mul_pos R0 K.g_pos)) near loose K.hR'
  rw [rsum_mul (c := R), rsum_mul (c := R)] at k
  exact OrderedFieldFacts.le_of_mul_le_mul_right (c := R) (by constructive_linarith) R0

/-- Every reading of there and back that the proof uses is bounded, when the two stops are equally far along. -/
theorem there_and_back_bounded (W : Written dirs v M ρ0 ℓ G q0 κ ζ lam mu) (W' : Written dirs v' M ρ0 ℓ G q0 κ' ζ' lam' mu') (K : Choices ρ0 p G T S d ε (1443 * G) j γ L c g0 R c' q0)
    (F : FineFor M L ℓ E c) (E1 : 1 ≤ E) (p0 : 0 < p) (T0 : 0 < T) (hℓ : (M : α) * ℓ = p * T) (e0 : 0 < e) (he : e * (E * (1 + 2 * L)) ≤ 1)
    (near : ∀ w, 0 ≤ w → w ≤ L * L → Within ((carry dirs w v still M).1 - (carry dirs w v' still M).1) e ∧
      dot dirs (fun i => (carry dirs w v still M).2 i - (carry dirs w v' still M).2 i) (fun i => (carry dirs w v still M).2 i - (carry dirs w v' still M).2 i) ≤ e * e)
    {s s' : Nat} (hs : s ≤ M) (hs' : s' ≤ M) (m1 : rsum lam s ≤ rsum lam' s' + (ℓ + g0)) (m2 : rsum lam' s' ≤ rsum lam s + (ℓ + g0)) (G1 : 1 ≤ G) :
    ∀ k, k < j * j → Within (carry dirs (((k + 1 : Nat) : α) * ((j : α) * (j : α) * (γ * γ)))
      (thereAndBack (fun r => v (s + r)) (fun r => v' (s' + r)) (M - s) (M - s')) still (M - s + (M - s'))).1 (1443 * G) := fun k hk => by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have L0 := K.L_pos
  have q00 := K.q_pos
  have q01 := K.q_le
  have hL := K.hL
  have γ0 := K.γ_pos
  have pT := OrderedFieldFacts.mul_pos p0 T0
  have LpT := OrderedFieldFacts.mul_pos K.c_pos (OrderedFieldFacts.mul_pos L0 pT)
  have c1 : c ≤ 1 := by have := K.hc; constructive_linarith
  have credit : 3 * (q0 * (L * (p * T))) + L * ℓ + L * g0 ≤ c := by have := F.narrow; have := K.exact; have := K.hg; have := K.c_pos; constructive_linarith
  have j0 : (1 : α) ≤ (j : α) := by
    have := OrderedFieldFacts.natCast_le_natCast_of_le (α := α) K.j_pos; rwa [show Nat.succ 0 = 1 from rfl, Semiring.natCast_one] at this
  have jγ := OrderedFieldFacts.mul_pos (show 0 < (j : α) by constructive_linarith) γ0
  have h0 : 0 < (j : α) * (j : α) * (γ * γ) := by have := OrderedFieldFacts.mul_pos jγ jγ; constructive_linarith
  have k1 : (1 : α) ≤ ((k + 1 : Nat) : α) := by
    rw [OrderedFieldFacts.natCast_add, Semiring.natCast_one]; have := OrderedFieldFacts.natCast_nonneg (α := α) (a := k); constructive_linarith
  have wl := OrderedFieldFacts.mul_le_mul_of_nonneg_right k1 (OrderedFieldFacts.le_of_lt h0)
  have wu : ((k + 1 : Nat) : α) * ((j : α) * (j : α) * (γ * γ)) ≤ L * L := by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (OrderedFieldFacts.natCast_le_natCast_of_le (α := α) hk) (OrderedFieldFacts.le_of_lt h0)
    rw [show Nat.succ k = k + 1 from rfl, OrderedFieldFacts.natCast_mul j j] at this
    rw [hL]; constructive_linarith
  generalize ((k + 1 : Nat) : α) * ((j : α) * (j : α) * (γ * γ)) = w at *
  have w0 : 0 < w := by constructive_linarith
  obtain ⟨ρ, ρp, ρl, ρu⟩ := root_from_below w0 q00
  have qρ := OrderedFieldFacts.mul_pos q00 ρp
  have qρ' := OrderedFieldFacts.mul_le_mul_of_nonneg_right q01 (OrderedFieldFacts.le_of_lt ρp)
  have ρL : ρ ≤ L := Roots.le_of_sq_le (OrderedFieldFacts.le_of_lt L0) (OrderedFieldFacts.le_trans ρl wu)
  have ρ0ρ : ρ0 ≤ ρ := by
    have : (j : α) * γ ≤ (1 + q0) * ρ := Roots.le_of_sq_le (by constructive_linarith) (by constructive_linarith)
    have := K.strong
    constructive_linarith
  have ra := W.paced.ready (w := w) (ρ' := (1 + q0) * ρ) W.turning W.each F c1 E1 ρp ρ0ρ ρL (by constructive_linarith) (by constructive_linarith) ρl ρu
  have rb := W'.paced.ready (w := w) (ρ' := (1 + q0) * ρ) W'.turning W'.each F c1 E1 ρp ρ0ρ ρL (by constructive_linarith) (by constructive_linarith) ρl ρu
  obtain ⟨n1, n2⟩ := near w (OrderedFieldFacts.le_of_lt w0) wu
  obtain ⟨f1, f2⟩ := matched_sums (lam' := lam') (M := M) (ρ' := (1 + q0) * ρ) (OrderedFieldFacts.le_of_lt ρp) ρL (OrderedFieldFacts.le_of_lt q00) q01 OrderedFieldFacts.le_refl (by constructive_linarith)
    W.nonneg W.precise (W.total F.width hℓ) credit F.width (OrderedFieldFacts.le_of_lt K.g_pos) (OrderedFieldFacts.le_of_lt pT)
  obtain ⟨f1', f2'⟩ := matched_sums (lam' := lam) (M := M) (ρ' := (1 + q0) * ρ) (OrderedFieldFacts.le_of_lt ρp) ρL (OrderedFieldFacts.le_of_lt q00) q01 OrderedFieldFacts.le_refl (by constructive_linarith)
    W'.nonneg W'.precise (W'.total F.width hℓ) credit F.width (OrderedFieldFacts.le_of_lt K.g_pos) (OrderedFieldFacts.le_of_lt pT)
  have eE : e * (E * (1 + (1 + q0) * ρ)) ≤ 1 := by
    have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show 1 + (1 + q0) * ρ ≤ 1 + 2 * L by constructive_linarith) (show 0 ≤ e * E from OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt e0) (by constructive_linarith))
    constructive_linarith
  rw [carry_thereAndBack]
  refine ⟨?_, ?_⟩
  · have := ra.pairing_ge rb hs hs'; constructive_linarith
  · exact ra.pairing_le rb hs hs' e0 eE n1 n2 (f1' s' s hs' m2) (f2 s hs) (f1 s s' hs m1) (f2' s' hs')

/-- Match the stops of two walks by length: the matches start together, keep the order, and are equally far along up to one step and the
    difference of the lengths. -/
theorem match_by_length (ℓ0 : 0 ≤ ℓ) (g00 : 0 ≤ g0) (l0 : ∀ r, r < M → 0 ≤ lam r) (l0' : ∀ r, r < M → 0 ≤ lam' r) (l1' : ∀ r, r < M → lam' r ≤ ℓ)
    (lengths : rsum lam M ≤ g0 + rsum lam' M) : ∃ τ : Nat → Nat, τ 0 = 0 ∧ (∀ s t, s ≤ t → τ s ≤ τ t) ∧ ∀ s, s ≤ M → τ s ≤ M ∧
      rsum lam s ≤ rsum lam' (τ s) + (ℓ + g0) ∧ rsum lam' (τ s) ≤ rsum lam s + (ℓ + g0) := by
  have mono : ∀ s t, s ≤ t → t ≤ M → rsum lam s ≤ rsum lam t := fun s t hst ht => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
    rw [rsum_cut]
    have := rsum_nonneg (fun r => lam (s + r)) k fun r hr => l0 _ (by constructive_linarith)
    constructive_linarith
  refine ⟨fun s => firstPast (rsum lam') (rsum lam (min s M)) M, ?_, fun s t hst => firstPast_mono _ (mono _ _ (by
    show min s M ≤ min t M; exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) hst, Nat.min_le_right _ _⟩) (Nat.min_le_right _ _)) _, fun s hs => ?_⟩
  · show firstPast (rsum lam') (rsum lam (min 0 M)) M = 0
    rw [Nat.zero_min]
    obtain ⟨h1, _, h3⟩ := firstPast_spec (rsum lam') (rsum lam 0) M
    rcases h3 with h3 | ⟨k, hk, lt⟩
    · exact h3
    · have := rsum_nonneg lam' k fun r hr => l0' r (by constructive_linarith)
      exact absurd (show rsum lam' k < (0 : α) from lt) fun lt => OrderedFieldFacts.lt_irrefl (0 : α) (by constructive_linarith)
  dsimp only
  rw [Nat.min_eq_left hs]
  obtain ⟨h1, h2, h3⟩ := firstPast_spec (rsum lam') (rsum lam s) M
  generalize firstPast (rsum lam') (rsum lam s) M = s' at *
  refine ⟨h1, ?_, ?_⟩
  · rcases h2 with h2 | h2
    · constructive_linarith
    · rw [h2]; have := mono s _ hs (Nat.le_refl _); constructive_linarith
  · rcases h3 with h3 | ⟨k, hk, lt⟩
    · rw [h3]; have := rsum_nonneg lam s fun r hr => l0 r (by constructive_linarith)
      show 0 ≤ _; constructive_linarith
    · rw [hk]; have := l1' k (by constructive_linarith)
      show rsum lam' k + lam' k ≤ _; constructive_linarith

end TwoWalks

/-- There and back in 2M short steps gets nowhere, when its readings stay bounded: the sizes the proof picks are enough. -/
theorem Choices.gets_nowhere {ρ0 p G T S ε B : α} {j : Nat} {γ L c g0 R c' q0 : α} {dirs : List ι} (K : Choices ρ0 p G T S (dirs.length : α) ε B j γ L c g0 R c' q0)
    (T0 : 0 < T) (S0 : 0 ≤ S) (B2 : 2 ≤ B) {n N : Nat} (n1 : 1 ≤ n) {X : Nat → ι → α} (hN : N ≤ boxCount n + boxCount n)
    (moves : ∀ r, r < N → ∀ i, Within (X r i) (S * boxWidth 0 T n))
    (w2 : L * L * ((dirs.length : α) * (S * S)) * T * boxWidth 0 T n ≤ 1 / 2) (w3 : 2 * ((dirs.length : α) * (S * S) * T) * boxWidth 0 T n ≤ ε * (1 / 2))
    (up : ∀ k, k < j * j → Within (carry dirs (((k + 1 : Nat) : α) * ((j : α) * (j : α) * (γ * γ))) X still N).1 B) :
    dot dirs (fun i => rsum (fun r => X r i) N) (fun i => rsum (fun r => X r i) N) ≤ ε := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have d0 : (0 : α) ≤ (dirs.length : α) := OrderedFieldFacts.natCast_nonneg
  have L0 := K.L_pos
  have hL := K.hL
  have γ0 := K.γ_pos
  have hγ := K.hγ
  have LL := OrderedFieldFacts.mul_pos L0 L0
  have Sd := OrderedFieldFacts.mul_nonneg S0 (show 0 ≤ (dirs.length : α) + 1 by constructive_linarith)
  have count := boxWidth_mul_count 0 T n
  have Δ0 := boxWidth_nonneg (OrderedFieldFacts.le_of_lt T0) n
  have four : (1 + 4 * (L * (S * ((dirs.length : α) + 1))) * boxWidth 0 T n) ^ boxCount n ≤ 4 ^ (j * j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le n1
    rw [Nat.add_comm 1 k]
    refine power_le_four (OrderedFieldFacts.le_of_lt T0) (OrderedFieldFacts.ofNat_mul_nonneg 4 (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt L0) Sd)) ?_ k
    rw [OrderedFieldFacts.natCast_mul j j, hL]
    have b := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.mul_self_nonneg (j : α)) (OrderedFieldFacts.le_of_lt γ0)
    calc 4 * ((j : α) * (j : α) * γ * (S * ((dirs.length : α) + 1))) * T = (j : α) * (j : α) * (γ * (4 * (S * ((dirs.length : α) + 1)) * T + 1)) - (j : α) * (j : α) * γ := by constructive_ring
      _ ≤ (j : α) * (j : α) := by rw [hγ]; constructive_linarith
  have room : RoomToGrow dirs X N L
      (S * boxWidth 0 T n) (4 * (L * (S * ((dirs.length : α) + 1))) * boxWidth 0 T n) := {
    strength := OrderedFieldFacts.le_of_lt L0, small := OrderedFieldFacts.mul_nonneg S0 Δ0, steps := moves
    room := by constructive_linarith }
  have sq : ∀ r, r < N → dot dirs (X r) (X r) ≤ (dirs.length : α) * (S * boxWidth 0 T n * (S * boxWidth 0 T n)) := fun r hr => dot_speed dirs (moves r hr)
  generalize boxWidth 0 T n = δ at *
  have sq0 := OrderedFieldFacts.mul_nonneg d0 (OrderedFieldFacts.mul_self_nonneg (S * δ))
  have μ0 : 0 ≤ 4 * (L * (S * ((dirs.length : α) + 1))) * δ := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.ofNat_mul_nonneg 4 (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt L0) Sd)) Δ0
  exact room.gets_nowhere K.j_pos γ0 hL (B := B) (ε := ε) (q := L * L * ((dirs.length : α) * (S * δ * (S * δ)))) (by
      -- the layers past the ones read add little
      have a := OrderedFieldFacts.le_trans (power_le_power_of_le (show 1 ≤ 1 + 4 * (L * (S * ((dirs.length : α) + 1))) * δ by constructive_linarith) hN) OrderedFieldFacts.le_refl
      rw [OrderedFieldFacts.pow_add] at a
      have u0 : (0 : α) ≤ (1 / 16) ^ (j * j) := OrderedFieldFacts.pow_nonneg (by constructive_linarith)
      have t0 : (0 : α) ≤ 4 ^ (j * j) := OrderedFieldFacts.pow_nonneg (by constructive_linarith)
      have ut : (1 / 16 : α) ^ (j * j) * 4 ^ (j * j) ≤ 1 := by
        rw [← OrderedFieldFacts.mul_pow]
        have := FractionPowers.pow_le_pow_of_le (a := (1 : α)) (b := 1 / 16 * 4) (by constructive_linarith) (by constructive_linarith) (j * j)
        rwa [OrderedFieldFacts.one_pow] at this
      rw [OrderedFieldFacts.pow_succ, Nat.two_mul, OrderedFieldFacts.pow_add]
      have g0 : (0 : α) ≤ (1 + 4 * (L * (S * ((dirs.length : α) + 1))) * δ) ^ boxCount n := OrderedFieldFacts.pow_nonneg (by constructive_linarith)
      generalize (1 + 4 * (L * (S * ((dirs.length : α) + 1))) * δ) ^ boxCount n = g at *
      generalize (1 + 4 * (L * (S * ((dirs.length : α) + 1))) * δ) ^ N = gN at *
      generalize (1 / 16 : α) ^ (j * j) = u at *
      generalize (4 : α) ^ (j * j) = t at *
      have b := OrderedFieldFacts.le_trans (OrderedFieldFacts.mul_le_mul_of_nonneg_right four g0) (OrderedFieldFacts.mul_le_mul_of_nonneg_left four t0)
      have uu := OrderedFieldFacts.mul_nonneg u0 u0
      have c := OrderedFieldFacts.mul_le_mul_of_nonneg_left (OrderedFieldFacts.le_trans a b) uu
      have ut0 := OrderedFieldFacts.mul_nonneg u0 t0
      have d := OrderedFieldFacts.mul_le_mul_of_nonneg_left ut ut0
      constructive_linarith) up B2 (OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt LL) sq0)
    (fun r hr => OrderedFieldFacts.mul_le_mul_of_nonneg_left (sq r hr) (OrderedFieldFacts.le_of_lt LL)) (by
      have q0 := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt LL) sq0
      have half := power_le_twice_simple q0 (boxCount n) (by
        calc (boxCount n : α) * (L * L * ((dirs.length : α) * (S * δ * (S * δ)))) = L * L * ((dirs.length : α) * (S * S)) * (δ * (boxCount n : α)) * δ := by constructive_ring
          _ = L * L * ((dirs.length : α) * (S * S)) * T * δ := by rw [count]; constructive_ring
          _ ≤ 1 / 2 := w2)
      have half' : (boxCount n : α) * (L * L * ((dirs.length : α) * (S * δ * (S * δ)))) ≤ 1 / 2 := by
        calc _ = L * L * ((dirs.length : α) * (S * S)) * (δ * (boxCount n : α)) * δ := by constructive_ring
          _ = L * L * ((dirs.length : α) * (S * S)) * T * δ := by rw [count]; constructive_ring
          _ ≤ 1 / 2 := w2
      have a := power_le_power_of_le (show 1 ≤ 1 + L * L * ((dirs.length : α) * (S * δ * (S * δ))) by constructive_linarith) hN
      rw [OrderedFieldFacts.pow_add] at a
      have p0 : (0 : α) ≤ (1 + L * L * ((dirs.length : α) * (S * δ * (S * δ)))) ^ boxCount n := OrderedFieldFacts.pow_nonneg (by constructive_linarith)
      have p2 : (1 + L * L * ((dirs.length : α) * (S * δ * (S * δ)))) ^ boxCount n ≤ 2 := by constructive_linarith
      generalize (1 + L * L * ((dirs.length : α) * (S * δ * (S * δ)))) ^ boxCount n = y at *
      have b := OrderedFieldFacts.mul_le_mul_of_nonneg_left p2 p0
      constructive_linarith) K.enough (by
      have a := rsum_le_const sq0 hN sq
      refine OrderedFieldFacts.le_trans a ?_
      rw [OrderedFieldFacts.natCast_add]
      calc ((boxCount n : α) + (boxCount n : α)) * ((dirs.length : α) * (S * δ * (S * δ))) = 2 * ((dirs.length : α) * (S * S) * (δ * (boxCount n : α))) * δ := by constructive_ring
        _ = 2 * ((dirs.length : α) * (S * S) * T) * δ := by rw [count]; constructive_ring
        _ ≤ _ := w3)

/-- **The second curve follows the first, stop by stop.**
    Plain words: cut two steady curves with the same layer aggregates finely. Then each stop on the first has a stop on the second at almost
    the same place, seen from the two starts, and the stops come in the same order.
    Formal: for every ε there are, on every fine enough cut, matches τ with τ 0 = 0, τ rising, and |ΔC(s) − ΔC'(τ s)|² ≤ ε. -/
theorem Curve.Steady.stops_follow {a b a' b' : α} {C : Curve ι a b} {C' : Curve ι a' b'} {dirs : List ι} (H : C.Steady dirs) (H' : C'.Steady dirs)
    (hab : a < b) (hab' : a' < b') (h : C.layerAggregates = C'.layerAggregates) {ε : α} (hε : 0 < ε) :
    EveryFineEnough fun n => ∃ τ : Nat → Nat, τ 0 = 0 ∧ (∀ s t, s ≤ t → τ s ≤ τ t) ∧ ∀ s, s ≤ boxCount n → τ s ≤ boxCount n ∧
      dot dirs (fun i => (C.place i (boxPoint a b n s) - C.place i a) - (C'.place i (boxPoint a' b' n (τ s)) - C'.place i a'))
        (fun i => (C.place i (boxPoint a b n s) - C.place i a) - (C'.place i (boxPoint a' b' n (τ s)) - C'.place i a')) ≤ ε := by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have d0 : (0 : α) ≤ (dirs.length : α) := OrderedFieldFacts.natCast_nonneg
  obtain ⟨ρa, pa, Ga, ρa0, pa0, Ga1, Fa⟩ := H.paced hab
  obtain ⟨ρb, pb, Gb, ρb0, pb0, Gb1, Fb⟩ := H'.paced hab'
  -- what the two curves share
  obtain ⟨ρ0, hρ0⟩ : ∃ x, x = ρa + ρb := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ x, x = pa + pb := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ x, x = Ga + Gb := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x, x = (b - a) + (b' - a') := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ x, x = C.speed + C'.speed := ⟨_, rfl⟩
  have ρ00 : 0 < ρ0 := by rw [hρ0]; constructive_linarith
  have p0 : 0 < p := by rw [hp]; constructive_linarith
  have G1 : 1 ≤ G := by rw [hG]; constructive_linarith
  have T0 : 0 < T := by rw [hT]; constructive_linarith
  have sC := C.speed_nonneg
  have sC' := C'.speed_nonneg
  have S0 : 0 ≤ S := by rw [hS]; constructive_linarith
  have Ta : b - a ≤ T := by rw [hT]; constructive_linarith
  have Tb : b' - a' ≤ T := by rw [hT]; constructive_linarith
  obtain ⟨B, hB⟩ : ∃ x, x = 1443 * G := ⟨_, rfl⟩
  have B2 : 2 ≤ B := by rw [hB]; constructive_linarith
  obtain ⟨j, γ, L, c, g0, R, c', q0, K⟩ := choices_exist ρ00 p0 G1 T0 S0 d0 hε (B := 1443 * G) (by constructive_linarith)
  have L0 := K.L_pos
  have hR0 := K.R_pos
  obtain ⟨E, E1, fineL⟩ := fineFor_eventually (OrderedFieldFacts.le_of_lt T0) p0 L0 K.c_pos (by have := K.hc; have := K.c_pos; constructive_linarith)
  obtain ⟨E', E1', fineR⟩ := fineFor_eventually (OrderedFieldFacts.le_of_lt T0) p0 hR0 K.c'_pos (by have := K.hc'; have := K.c'_pos; constructive_linarith)
  obtain ⟨e, e0, he⟩ := inverse_of_pos (show 0 < E * (1 + 2 * L) + 1 by
    have := OrderedFieldFacts.mul_pos (show 0 < E by constructive_linarith) (show 0 < 1 + 2 * L by constructive_linarith); constructive_linarith)
  have eE := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt e0) (OrderedFieldFacts.mul_nonneg (show 0 ≤ E by constructive_linarith) (show 0 ≤ 1 + 2 * L by constructive_linarith))
  have LL := OrderedFieldFacts.mul_pos L0 L0
  have RR := OrderedFieldFacts.mul_pos hR0 hR0
  have near := C.readings_near C' h dirs (W := L * L + R * R) (by constructive_linarith) e0
  have dS := OrderedFieldFacts.mul_nonneg d0 (OrderedFieldFacts.mul_self_nonneg S)
  have LdS := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt LL) dS
  have w2 := fine_width (OrderedFieldFacts.le_of_lt T0) (A := L * L * ((dirs.length : α) * (S * S)) * T) (OrderedFieldFacts.mul_nonneg LdS (OrderedFieldFacts.le_of_lt T0)) (show (0 : α) < 1 / 2 by constructive_linarith)
  have w3 := fine_width (OrderedFieldFacts.le_of_lt T0) (A := 2 * ((dirs.length : α) * (S * S) * T)) (OrderedFieldFacts.ofNat_mul_nonneg 2 (OrderedFieldFacts.mul_nonneg dS (OrderedFieldFacts.le_of_lt T0))) (show 0 < ε * (1 / 2) by constructive_linarith)
  have big : EveryFineEnough fun n => 1 ≤ n := ⟨1, fun n hn => hn⟩
  refine ((Fa.and Fb).and ((fineL.and fineR).and (near.and ((w2.and w3).and big)))).mono fun n ⟨⟨fa, fb⟩, ⟨fL, fR⟩, near, ⟨w2, w3⟩, n1⟩ => ?_
  obtain ⟨κ, ζ, lam, mu, Pa, ga, ea⟩ := fa q0 K.q_pos K.q_le
  obtain ⟨κ', ζ', lam', mu', Pb, gb, eb⟩ := fb q0 K.q_pos K.q_le
  have count := boxWidth_mul_count 0 T n
  have Δ0 := boxWidth_nonneg (OrderedFieldFacts.le_of_lt T0) n
  have δa := boxWidth_le Ta n
  have δb := boxWidth_le Tb n
  have Wa : Written dirs (C.stepsAt n) (boxCount n) ρ0 (p * boxWidth 0 T n) G q0 κ ζ lam mu := {
    paced := Pa, turning := by rw [hG]; constructive_linarith
    precise := fun r hr => (ea r hr).1
    each := fun r hr => by
      obtain ⟨_, x, y⟩ := ea r hr
      have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left δa (OrderedFieldFacts.le_of_lt pa0)
      have b := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt pb0) Δ0
      have c := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt ρb0) (OrderedFieldFacts.mul_self_nonneg (lam r))
      rw [hp, hρ0]; constructor <;> constructive_linarith }
  have Wb : Written dirs (C'.stepsAt n) (boxCount n) ρ0 (p * boxWidth 0 T n) G q0 κ' ζ' lam' mu' := {
    paced := Pb, turning := by rw [hG]; constructive_linarith
    precise := fun r hr => (eb r hr).1
    each := fun r hr => by
      obtain ⟨_, x, y⟩ := eb r hr
      have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left δb (OrderedFieldFacts.le_of_lt pb0)
      have b := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt pa0) Δ0
      have c := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.le_of_lt ρa0) (OrderedFieldFacts.mul_self_nonneg (lam' r))
      rw [hp, hρ0]; constructor <;> constructive_linarith }
  have hℓ : (boxCount n : α) * (p * boxWidth 0 T n) = p * T := by
    calc _ = p * (boxWidth 0 T n * (boxCount n : α)) := by constructive_ring
      _ = _ := by rw [count]; constructive_ring
  have lengths := lengths_agree Wa Wb K fR E1' p0 T0 hℓ (by
    have := (near (R * R) (OrderedFieldFacts.le_of_lt RR) (by constructive_linarith)).1.2; constructive_linarith)
  obtain ⟨τ, τ0, τm, hτ⟩ := match_by_length fL.width (OrderedFieldFacts.le_of_lt K.g_pos) Wa.nonneg Wb.nonneg (fun r hr => (Wb.each r hr).1) lengths
  refine ⟨τ, τ0, τm, fun s hs => ?_⟩
  obtain ⟨h1, m1, m2⟩ := hτ s hs
  refine ⟨h1, ?_⟩
  have up := there_and_back_bounded Wa Wb K fL E1 p0 T0 hℓ e0 (by constructive_linarith) (fun w w0 wL => near w w0 (by constructive_linarith)) hs h1 m1 m2 G1
  have moves : ∀ r, r < boxCount n - s + (boxCount n - τ s) → ∀ i, Within (thereAndBack (fun r => C.stepsAt n (s + r)) (fun r => C'.stepsAt n (τ s + r)) (boxCount n - s) (boxCount n - τ s) r i) (S * boxWidth 0 T n) :=
    thereAndBack_cases (p := fun u => ∀ i, Within (u i) (S * boxWidth 0 T n)) (fun r hr i => by
      have h := C.step_within n (s + r) (by constructive_linarith) i
      have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left δa sC
      have b := OrderedFieldFacts.mul_nonneg sC' Δ0
      unfold Within at h ⊢; rw [hS]; constructor <;> constructive_linarith) fun r hr i => by
      have h := C'.step_within n (τ s + r) (by constructive_linarith) i
      have a := OrderedFieldFacts.mul_le_mul_of_nonneg_left δb sC'
      have b := OrderedFieldFacts.mul_nonneg sC Δ0
      show Within (-C'.stepsAt n (τ s + r) i) _
      unfold Within at h ⊢; rw [hS]; constructor <;> constructive_linarith
  have result := K.gets_nowhere T0 S0 (by constructive_linarith) n1 (Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)) moves w2 w3 up
  have total : ∀ i, rsum (fun r => thereAndBack (fun r => C.stepsAt n (s + r)) (fun r => C'.stepsAt n (τ s + r)) (boxCount n - s) (boxCount n - τ s) r i) (boxCount n - s + (boxCount n - τ s))
      = -((C.place i (boxPoint a b n s) - C.place i a) - (C'.place i (boxPoint a' b' n (τ s)) - C'.place i a')) := fun i => by
    rw [rsum_thereAndBack]
    have x := rsum_stepOf (C.corners (boxPoint a b n)) s i (boxCount n - s)
    have y := rsum_stepOf (C'.corners (boxPoint a' b' n)) (τ s) i (boxCount n - τ s)
    have z := C.same_reach C' h i
    rw [show s + (boxCount n - s) = boxCount n by constructive_linarith] at x
    rw [show τ s + (boxCount n - τ s) = boxCount n by constructive_linarith] at y
    have x : rsum (fun r => C.stepsAt n (s + r) i) (boxCount n - s) = C.place i (boxPoint a b n (boxCount n)) - C.place i (boxPoint a b n s) := x
    have y : rsum (fun r => C'.stepsAt n (τ s + r) i) (boxCount n - τ s) = C'.place i (boxPoint a' b' n (boxCount n)) - C'.place i (boxPoint a' b' n (τ s)) := y
    rw [x, y, boxPoint_count, boxPoint_count]
    have key : ∀ {A a P A' a' P' : α}, A - a = A' - a' → A - P - (A' - P') = -((P - a) - (P' - a')) := fun {A a P A' a' P'} z => by
      calc A - P - (A' - P') = (A - a) - (A' - a') - ((P - a) - (P' - a')) := by constructive_ring
        _ = _ := by rw [z]; constructive_ring
    exact key z
  rw [funext total, dot_neg_left, dot_comm, dot_neg_left] at result
  rw [dot_comm]
  constructive_linarith

end Main
/-! ## 12. Stated for every moment -/

section EveryMoment
variable {α ι : Type} [Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] [DecidableLE α]
  [OrderedFieldFacts.WholeNumbersUnbounded α]
attribute [local instance] Semiring.natCast Ring.intCast

/-- **follows**: a curve C goes where C' goes, in the same order, as closely as wanted, each seen from its own start.
    Formal: for every ε > 0 there is a rising match τ of times, with starts matched, and |ΔC(t) − ΔC'(τ t)|² ≤ ε for every t. When each
    of two curves follows the other, they are one curve walked by two clocks. Standard terms: compare the Fréchet distance. -/
def Curve.Follows {a b a' b' : α} (C : Curve ι a b) (C' : Curve ι a' b') (dirs : List ι) : Prop :=
  ∀ ε : α, 0 < ε → ∃ τ : α → α, τ a = a' ∧ (∀ s t, s ≤ t → τ s ≤ τ t) ∧ ∀ t, a ≤ t → t ≤ b → a' ≤ τ t ∧ τ t ≤ b' ∧
    dot dirs (fun i => (C.place i t - C.place i a) - (C'.place i (τ t) - C'.place i a'))
      (fun i => (C.place i t - C.place i a) - (C'.place i (τ t) - C'.place i a')) ≤ ε

/-- **Same layer aggregates, same curve.**
    Plain words: take two curves that never stop and turn gently. If every total agrees (every length, every area swept, every volume, and so
    on), then the first goes where the second goes, in the same order, as closely as wanted. Only the clock and the starting point can differ.
    Formal: C.layerAggregates = C'.layerAggregates gives C.Follows C'. -/
theorem Curve.Steady.follows {a b a' b' : α} {C : Curve ι a b} {C' : Curve ι a' b'} {dirs : List ι} (H : C.Steady dirs) (H' : C'.Steady dirs)
    (hab : a < b) (hab' : a' < b') (h : C.layerAggregates = C'.layerAggregates) : C.Follows C' dirs := fun ε hε => by
  have one0 := OrderedFieldFacts.zero_lt_one (α := α)
  have V0 := OrderedFieldFacts.mul_nonneg (OrderedFieldFacts.natCast_nonneg (α := α) (a := dirs.length)) (OrderedFieldFacts.mul_nonneg C.speed_nonneg C.speed_nonneg)
  obtain ⟨n, hn⟩ := (H.stops_follow H' hab hab' h (show 0 < ε * (1 / 4) by constructive_linarith)).and
    ((fine_width C.le (OrderedFieldFacts.le_of_lt one0) one0).and (fine_width C.le V0 (show 0 < ε * (1 / 4) by constructive_linarith)))
  obtain ⟨⟨τ, τ0, τm, near⟩, w1, w2⟩ := hn n (Nat.le_refl n)
  have w1 : 1 * boxWidth a b n ≤ 1 := w1
  have w2 : (dirs.length : α) * (C.speed * C.speed) * boxWidth a b n ≤ ε * (1 / 4) := w2
  have δ0 := boxWidth_nonneg C.le n
  have cut := boxPoint_isCut C.le n
  have cut' := boxPoint_isCut C'.le n
  refine ⟨fun t => boxPoint a' b' n (τ (firstPast (boxPoint a b n) t (boxCount n))), ?_, fun s t hst => boxPoint_mono C'.le n (τm _ _ (firstPast_mono _ hst _)), fun t h1 h2 => ?_⟩
  · obtain ⟨k1, _, k3⟩ := firstPast_spec (boxPoint a b n) a (boxCount n)
    have e : firstPast (boxPoint a b n) a (boxCount n) = 0 := by
      rcases k3 with k3 | ⟨k, hk, lt⟩
      · exact k3
      · have := (cut.inside k (by constructive_linarith)).1
        exact absurd (OrderedFieldFacts.lt_of_lt_of_le lt this) (OrderedFieldFacts.lt_irrefl _)
    dsimp only
    rw [e, τ0, boxPoint_zero]
  -- the first stop at or past t is at most one step away
  dsimp only
  obtain ⟨k1, k2, k3⟩ := firstPast_spec (boxPoint a b n) t (boxCount n)
  generalize firstPast (boxPoint a b n) t (boxCount n) = s at *
  have past : t ≤ boxPoint a b n s := by
    rcases k2 with k2 | k2
    · exact k2
    · rw [k2, boxPoint_count]; exact h2
  have close : boxPoint a b n s - t ≤ boxWidth a b n := by
    rcases k3 with k3 | ⟨k, hk, lt⟩
    · rw [k3, boxPoint_zero]; constructive_linarith
    · rw [hk, boxPoint_succ]; constructive_linarith
  obtain ⟨m1, m2⟩ := near s k1
  refine ⟨(cut'.inside _ m1).1, (cut'.inside _ m1).2, ?_⟩
  have gap := dot_speed dirs (v := fun i => C.place i t - C.place i (boxPoint a b n s)) (e := C.speed * boxWidth a b n) fun i => by
    have q := C.steady i t (boxPoint a b n s) h1 past (cut.inside s k1).2
    have r := OrderedFieldFacts.mul_le_mul_of_nonneg_left close C.speed_nonneg
    constructor <;> constructive_linarith
  generalize boxPoint a' b' n (τ s) = t' at *
  -- both small gaps together
  have twice : ∀ x y : ι → α, dot dirs (fun i => x i + y i) (fun i => x i + y i) ≤ 2 * dot dirs x x + 2 * dot dirs y y := fun x y => by
    have p := dot_square dirs x y 1 1
    have m := dot_self_nonneg dirs fun i => 1 * x i + -1 * y i
    rw [dot_square] at m
    rw [show (fun i => x i + y i) = fun i => 1 * x i + 1 * y i from funext fun i => by constructive_ring, p]
    constructive_linarith
  have sum := twice (fun i => C.place i t - C.place i (boxPoint a b n s)) (fun i => (C.place i (boxPoint a b n s) - C.place i a) - (C'.place i t' - C'.place i a'))
  rw [show (fun i => C.place i t - C.place i (boxPoint a b n s) + ((C.place i (boxPoint a b n s) - C.place i a) - (C'.place i t' - C'.place i a')))
    = fun i => (C.place i t - C.place i a) - (C'.place i t' - C'.place i a') from funext fun i => by constructive_ring] at sum
  have w3 := OrderedFieldFacts.mul_le_mul_of_nonneg_left (show boxWidth a b n * boxWidth a b n ≤ boxWidth a b n by
    have := OrderedFieldFacts.mul_le_mul_of_nonneg_right (show boxWidth a b n ≤ 1 by constructive_linarith) δ0; constructive_linarith) V0
  constructive_linarith

/-- **The layer aggregates of a steady curve settle it, up to its clock and its starting point**: two steady curves with the same layer
    aggregates follow each other. -/
theorem yield_curves_follow_each_other_of_equal_layer_aggregates {a b a' b' : α} {C : Curve ι a b} {C' : Curve ι a' b'} {dirs : List ι}
    (H : C.Steady dirs) (H' : C'.Steady dirs) (hab : a < b) (hab' : a' < b') (h : C.layerAggregates = C'.layerAggregates) :
    C.Follows C' dirs ∧ C'.Follows C dirs :=
  ⟨H.follows H' hab hab' h, H'.follows H hab' hab h.symm⟩

end EveryMoment

end Moves.Layers
