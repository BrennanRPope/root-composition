/-
  Graph theory through the circle operation (called mult-add before 1.0)
  =============================

  Companion page: ../index.html.  Numbers: ../checks.py.
  Core Lean 4.37 only (no mathlib), no `sorry`, standard axioms only.
  Intended library path: FusedAlgebra/Topics/Lean_7_5_2__GraphTheory.lean
  Imports FusedAlgebra.Topics.Lean_7_2_8__Statistics for the Ali–Mikhail–Haq copula `amh`, and
  FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber for composing on two dials, `composeOnTwoDials k d a b`.

  1. Potts / random-cluster bonds (edge weight v, Q colours). Two bonds in parallel
     join with weight v₁ ◯ v₂ (the circle operation); two in series with v₁v₂/(Q + v₁ + v₂).
     In the transmissivity t = v/(Q + v): series multiplies, t = t₁t₂, and parallel
     is composing on the dials (Q − 2, 1 − Q), on the "or" line k + q = −1. Q = 1 is the
     failure union (reliability), Q = 2 velocity addition (Ising, tanh), and the
     law is AMH union with θ = 1 − Q. Walls: a perfect bond t = 1, and the proper
     colouring bond v = −1, t = −1/(Q − 1).
  2. Two-terminal reliability: series ×, parallel ◯₋₁; the failure side swaps them;
     in odds-against coordinates series is the plain circle operation. The Wheatstone bridge
     by pivoting.
  3. The diamond hierarchical lattice: the dial pair iterated. Percolation fixed
     point is the golden ratio (√5 − 1)/2; Ising's solves t³ + t² + t = 1; Q = 3's is 1/2.
  4. Products: closed adjacency (A + I) of the strong product is the Kronecker
     product, so entries, degrees and the count 2m + n follow the circle operation; edge counts
     of P₃ ⊠ P₃ and C₄ ⊠ C₄ by computation.
  5. Independence polynomials: disjoint union combines I − 1 by the circle operation, join adds it;
     checked on C₄ = K̄₂ + K̄₂ by brute force over vertex subsets.

  Classical sources: Moore and Shannon 1956; Fortuin and Kasteleyn 1972; Sokal 2005;
  Berker and Ostlund 1979; Ali, Mikhail and Haq 1978; Gutman and Harary 1983.
  Ours: the placement on the landscape's "or" line and the AMH reading θ = 1 − Q.
  LIBRARY NOTE: in the shared library at FusedAlgebra/Topics/Lean_7_5_2__GraphTheory.lean; four exact twins removed (see the LIBRARY comments).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Topics.Lean_7_2_8__Statistics
import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5__WrapAroundField

namespace GraphTheory
open CircleOp
open StatFused (amh)

open scoped CircleOp

set_option linter.unusedSectionVars false

/-! # 1. Potts bonds: parallel combines by the circle operation, series multiplies transmissivity -/

/-- Two parallel bonds join their ends with weight v₁ + v₂ + v₁v₂: one, the other, or both. -/
theorem parallel_join (v₁ v₂ : Moves.Fraction) : v₁ + v₂ + v₁ * v₂ = v₁ ◯ v₂ := rfl

/-- Series pair through a middle vertex: "ends not joined" weighs Q + v₁ + v₂ (middle alone,
    or tied to one end), "ends joined" weighs v₁v₂. One bond of weight v with the factor
    Q + v₁ + v₂ gives the same two numbers. -/
theorem series_local (Q v₁ v₂ : Moves.Fraction) (h : Q + v₁ + v₂ ≠ 0) :
    (Q + v₁ + v₂) * 1 = Q + v₁ + v₂ ∧ (Q + v₁ + v₂) * (v₁ * v₂ / (Q + v₁ + v₂)) = v₁ * v₂ := by
  constructor
  · constructive_ring
  · constructive_arith

theorem add_div' (Q x S : Moves.Fraction) (hS : S ≠ 0) : Q + x / S = (Q * S + x) / S := by constructive_arith

theorem ddiv (x y z : Moves.Fraction) (hz : z ≠ 0) (hy : y ≠ 0) : x / z / (y / z) = x / y := by constructive_arith

theorem cancel_left (Q W : Moves.Fraction) (hQ : Q ≠ 0) (h : Q + W ≠ 0) :
    Q * W / (Q * (Q + W)) = W / (Q + W) := by constructive_arith

/-- Transmissivity of a bond. -/
def tr (Q v : Moves.Fraction) : Moves.Fraction := v / (Q + v)

/-- **Series multiplies transmissivity.** -/
theorem series_tr (Q v₁ v₂ : Moves.Fraction) (h1 : Q + v₁ ≠ 0) (h2 : Q + v₂ ≠ 0) (h : Q + v₁ + v₂ ≠ 0) :
    tr Q (v₁ * v₂ / (Q + v₁ + v₂)) = tr Q v₁ * tr Q v₂ := by
  unfold tr
  rw [add_div' _ _ _ h]
  have e : Q * (Q + v₁ + v₂) + v₁ * v₂ = (Q + v₁) * (Q + v₂) := by constructive_ring
  rw [e]; constructive_arith

/-- **Parallel composes on two dials.** With tᵢ = vᵢ/(Q + vᵢ), the joined bond v₁ ◯ v₂ has
    t = (t₁ + t₂ + (Q − 2)t₁t₂)/(1 − (1 − Q)t₁t₂) = F_{Q−2, 1−Q}(t₁, t₂). -/
theorem parallel_tr (Q v₁ v₂ : Moves.Fraction) (h1 : Q + v₁ ≠ 0) (h2 : Q + v₂ ≠ 0)
    (h : Q + (v₁ ◯ v₂) ≠ 0) (hQ : Q ≠ 0) :
    tr Q (v₁ ◯ v₂) = composeOnTwoDials (Q - 2) (1 - Q) (tr Q v₁) (tr Q v₂) := by
  unfold tr; simp only [composeOnTwoDials_eq_div]
  have hp : (Q + v₁) * (Q + v₂) ≠ 0 := by constructive_arith
  have hn : v₁ / (Q + v₁) + v₂ / (Q + v₂) + (Q - 2) * (v₁ / (Q + v₁)) * (v₂ / (Q + v₂)) =
      Q * (v₁ ◯ v₂) / ((Q + v₁) * (Q + v₂)) := by
    unfold circ; constructive_arith
  have hd : 1 - (1 - Q) * (v₁ / (Q + v₁)) * (v₂ / (Q + v₂)) =
      Q * (Q + (v₁ ◯ v₂)) / ((Q + v₁) * (Q + v₂)) := by
    have e : (1 - Q) * (v₁ / (Q + v₁)) * (v₂ / (Q + v₂)) =
        (1 - Q) * v₁ * v₂ / ((Q + v₁) * (Q + v₂)) := by constructive_arith
    rw [e]
    unfold circ; constructive_arith
  rw [hn, hd, ddiv _ _ _ hp (by constructive_arith)]
  exact (cancel_left Q _ hQ h).symm

-- LIBRARY: or_line (every Q lands on the line k + q = −1) was an exact twin of LogicSets.hamacher_line and is removed.

/-- The lift of the parallel law is 1 + v: (1 + (Q − 1)t)/(1 − t) = 1 + v. -/
theorem parallel_lift (Q v : Moves.Fraction) (h : Q + v ≠ 0) (hQ : Q ≠ 0) :
    (1 + (Q - 1) * tr Q v) / (1 - tr Q v) = 1 + v := by
  unfold tr
  have e : 1 - v / (Q + v) = Q / (Q + v) := by constructive_arith
  rw [e]; constructive_arith

/-- Q = 1: percolation and reliability, the failure union a ◯₋₁ b. -/
theorem q_one (a b : Moves.Fraction) : composeOnTwoDials (1 - 2) (1 - 1) a b = circK (-1) a b := by
  unfold circK; simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- Q = 2: Ising, velocity addition (tanh addition). -/
theorem q_two (a b : Moves.Fraction) : composeOnTwoDials (2 - 2) (1 - 2) a b = (a + b) / (1 + a * b) := by
  simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- Q = 0: the spanning-forest end, the cusp k² = 4q of the landscape. -/
theorem q_zero_cusp : ((0 : Moves.Fraction) - 2) * (0 - 2) = 4 * (1 - 0) := by constructive_ring

/-- **Potts parallel is AMH union**, with dependence θ = 1 − Q: the two bonds "fail"
    together like AMH-dependent events. -/
theorem potts_is_amh (Q a b : Moves.Fraction) (h : 1 - (1 - Q) * a * b ≠ 0) :
    composeOnTwoDials (Q - 2) (1 - Q) a b = 1 - amh (1 - Q) (1 - a) (1 - b) := by
  rw [StatFused.one_sub_amh_eq_composeOnTwoDials (1 - Q) a b h]
  have e : (-(1 + (1 - Q))) = Q - 2 := by constructive_ring
  rw [e]

/-- Wall 1: a perfect bond t = 1 swallows anything put in parallel with it. -/
theorem perfect_bond_absorbs (Q a : Moves.Fraction) (h : 1 - (1 - Q) * a * 1 ≠ 0) :
    composeOnTwoDials (Q - 2) (1 - Q) a 1 = 1 := by
  simp only [composeOnTwoDials_eq_div] at *; constructive_arith

/-- The proper-colouring bond v = −1 has t = −1/(Q − 1). -/
theorem colouring_bond (Q : Moves.Fraction) : tr Q (-1) = -1 / (Q - 1) := by
  unfold tr; constructive_arith

/-- Wall 2: that bond swallows anything in parallel (a forbidden pair stays forbidden). -/
theorem colouring_wall_absorbs (Q a : Moves.Fraction) (h : Q - 1 ≠ 0)
    (hd : 1 - (1 - Q) * a * (-1 / (Q - 1)) ≠ 0) :
    composeOnTwoDials (Q - 2) (1 - Q) a (-1 / (Q - 1)) = -1 / (Q - 1) := by
  simp only [composeOnTwoDials_eq_div] at *
  have e : 1 - (1 - Q) * a * (-1 / (Q - 1)) = 1 - a := by constructive_arith
  rw [e] at hd ⊢
  constructive_arith

/-- In weights, the colouring bond is the circle operation's own wall −1. -/
theorem colouring_is_wall (v : Moves.Fraction) : (-1) ◯ v = -1 := neg_one_absorbs v

/-! # 2. Two-terminal reliability: the dial pair (×, ◯₋₁) -/

-- LIBRARY: parallel_rel (parallel works if either works) was an exact twin of InfoFused.union_rule and is removed.

-- LIBRARY: series_fails (a series pair fails by ◯₋₁) was an exact twin of InfoFused.gini_simpson and is removed.

/-- In odds against, u = 1/p − 1, series is the plain circle operation. -/
theorem series_odds (p₁ p₂ : Moves.Fraction) (h1 : p₁ ≠ 0) (h2 : p₂ ≠ 0) :
    1 / (p₁ * p₂) - 1 = (1 / p₁ - 1) ◯ (1 / p₂ - 1) := by
  rw [circ_sub_one]; constructive_arith

/-- **The Wheatstone bridge** has no series or parallel pair; pivot on the middle bond:
    contracted, it is two parallel pairs in series; deleted, two series pairs in parallel. -/
theorem wheatstone (p : Moves.Fraction) :
    p * (circK (-1) p p * circK (-1) p p) + (1 - p) * circK (-1) (p * p) (p * p) =
      2 * p ^ 2 + 2 * p ^ 3 - 5 * p ^ 4 + 2 * p ^ 5 := by
  unfold circK; constructive_ring

/-! # 3. The diamond lattice: the dial pair iterated -/

/-- One diamond step: two series pairs in parallel. -/
def diamond {R : Type} [Lean.Grind.CommRing R] (p : R) : R := circK (-1) (p * p) (p * p)

theorem diamond_poly {R : Type} [Lean.Grind.CommRing R] (p : R) : diamond p = 2 * p ^ 2 - p ^ 4 := by
  unfold diamond circK; constructive_ring

/-- **The golden fixed point.** If p² = 1 − p (p = (√5 − 1)/2), the diamond step fixes p. Over any commutative ring,
    since no fraction has p² = 1 − p; `golden_point_witness` is a point that does. -/
theorem golden_fixed {R : Type} [Lean.Grind.CommRing R] (p : R) (h : p * p = 1 - p) : diamond p = p := by
  unfold diamond; rw [h, circK_neg_one_one_sub, h]; constructive_ring

/-- Slope there: 4p − 4p³ = 4 − 4p (≈ 1.528 > 1 at the golden ratio on the number line, so the fixed point repels). -/
theorem golden_slope {R : Type} [Lean.Grind.CommRing R] (p : R) (h : p * p = 1 - p) : 4 * p - 4 * (p * p * p) = 4 - 4 * p := by
  have h3 : p * p * p = p - (1 - p) := by
    have : p * p * p = p * (p * p) := by constructive_ring
    rw [this, h]; constructive_arith
  rw [h3]; constructive_ring

/-- **`golden_fixed` and `golden_slope` are not empty:** 6 among the whole numbers that wrap round 41 has 6² = 1 − 6;
    the diamond step fixes it, with slope 4 − 4·6. -/
theorem golden_point_witness : ∃ p : WrapAroundField.Wrap41,
    p * p = 1 - p ∧ diamond p = p ∧ 4 * p - 4 * (p * p * p) = 4 - 4 * p :=
  ⟨6, by decide, golden_fixed 6 (by decide), golden_slope 6 (by decide)⟩

/-- The Potts diamond step at Q colours. -/
def diamondQ {K : Type} [Lean.Grind.Field K] (Q t : K) : K := composeOnTwoDials (Q - 2) (1 - Q) (t * t) (t * t)

theorem diamondQ_one {K : Type} [Lean.Grind.Field K] (t : K) : diamondQ 1 t = diamond t := by
  unfold diamondQ diamond circK; simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- Ising (Q = 2): if t³ + t² + t = 1, the diamond step fixes t. Over any field, since no fraction solves the cubic;
    `ising_fixed_witness` is a point that does. Where 2 = 0 the cubic's only solution is t = 1, and the step's own
    denominator is 0 there, so 2 ≠ 0 is asked for. -/
theorem ising_fixed {K : Type} [Lean.Grind.Field K] (t : K) (h2 : (2 : K) ≠ 0) (h : t * t * t + t * t + t = 1) : diamondQ 2 t = t := by
  unfold diamondQ; simp only [composeOnTwoDials_eq_div]
  have h4 : t * t * (t * t) = 2 * t - 1 := by
    have e : t * t * (t * t) = t * (t * t * t) := by constructive_ring
    rw [e]
    have e2 : t * t * t = 1 - t * t - t := by constructive_arith
    rw [e2]; constructive_arith
  have hd : 1 - (1 - 2) * (t * t) * (t * t) = 2 * t := by constructive_arith
  rw [hd]
  have ht : t ≠ 0 := by intro h0; rw [h0] at h; constructive_arith
  constructive_arith

/-- **`ising_fixed` is not empty:** 13 among the whole numbers that wrap round 41 solves the cubic, and the diamond
    step fixes it. -/
theorem ising_fixed_witness : ∃ t : WrapAroundField.Wrap41,
    (2 : WrapAroundField.Wrap41) ≠ 0 ∧ t * t * t + t * t + t = 1 ∧ diamondQ 2 t = t :=
  ⟨13, by decide, by decide, ising_fixed 13 (by decide) (by decide)⟩

/-- Three colours: the diamond fixed point is exactly 1/2. -/
theorem three_state_fixed : diamondQ 3 (1 / 2) = (1 / 2 : Moves.Fraction) := by
  unfold diamondQ; simp only [composeOnTwoDials_eq_div]; constructive_arith

/-! # 4. Products: the strong product is the Kronecker circle operation -/

/-- Closed adjacency entries multiply: (a + i)(b + j) − i·j = a·j + i·b + a·b. With
    i = j = 1 (same vertex in both) this is a ◯ b; the three terms are the Cartesian
    pieces A⊗I, I⊗B and the tensor corner A⊗B. -/
theorem strong_entry (a b i j : Int) : (a + i) * (b + j) - i * j = a * j + i * b + a * b := by
  constructive_ring

theorem strong_entry_diag (a b : Int) : (a + 1) * (b + 1) - 1 = a ◯ b := by
  rw [← circ_add_one, Int.add_sub_cancel]

/-- Edge counts: 2m + n multiplies. -/
theorem strong_count (n₁ m₁ n₂ m₂ : Nat) :
    2 * (n₁ * m₂ + n₂ * m₁ + 2 * m₁ * m₂) + n₁ * n₂ = (2 * m₁ + n₁) * (2 * m₂ + n₂) := by
  constructive_ring

/-- A small graph: vertex count and adjacency test. -/
structure SG where
  n : Nat
  adj : Nat → Nat → Bool

def edgeCount (g : SG) : Nat :=
  ((List.range g.n).map (fun i => ((List.range g.n).filter (fun j => i < j && g.adj i j)).length)).foldl (· + ·) 0

def path (n : Nat) : SG := ⟨n, fun i j => i + 1 == j || j + 1 == i⟩
def cycle (n : Nat) : SG := ⟨n, fun i j => i != j && ((i + 1) % n == j || (j + 1) % n == i)⟩

/-- Strong product: different pairs that are equal-or-adjacent in both coordinates. -/
def strong (g h : SG) : SG :=
  ⟨g.n * h.n, fun x y =>
    let (a, b) := (x / h.n, x % h.n); let (c, d) := (y / h.n, y % h.n)
    x != y && (a == c || g.adj a c) && (b == d || h.adj b d)⟩

theorem p3_strong_p3 : edgeCount (strong (path 3) (path 3)) = 20 := by decide

theorem c4_strong_c4 : edgeCount (strong (cycle 4) (cycle 4)) = 4 * 4 + 4 * 4 + 2 * 4 * 4 := by decide

theorem c5_strong_p2 : edgeCount (strong (cycle 5) (path 2)) = 5 * 1 + 2 * 5 + 2 * 5 * 1 := by decide

/-! # 5. Independence polynomials: union combines by the circle operation, join adds -/

-- LIBRARY: union_circ (disjoint union multiplies independence polynomials, so I − 1 combines by the circle operation) was an exact twin of SolitonsRungs.glue_is_circ and is removed.

/-- A join lets a set use only one side, so I − 1 adds (dial k = 0). -/
theorem join_adds (IG IH : Int) : (IG + IH - 1) - 1 = circK 0 (IG - 1) (IH - 1) := by
  unfold circK; constructive_ring

/-- Coefficients of the independence polynomial by brute force over vertex subsets. -/
def subsetsOf : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subsetsOf l ++ (subsetsOf l).map (a :: ·)

def isIndep (g : SG) (S : List Nat) : Bool :=
  S.all (fun i => S.all (fun j => !(g.adj i j)))

def indepPoly (g : SG) : List Nat :=
  let ind := (subsetsOf (List.range g.n)).filter (isIndep g)
  (List.range (g.n + 1)).map (fun r => (ind.filter (fun S => S.length == r)).length)

/-- C₄ is the join of two non-edges: I = (1 + x)² + (1 + x)² − 1 = 1 + 4x + 2x². -/
theorem c4_indep : indepPoly (cycle 4) = [1, 4, 2, 0, 0] := by decide

/-- The disjoint union of two edges, 2K₂ = the complement of C₄: I = (1 + 2x)². -/
def twoK2 : SG := ⟨4, fun i j => (i == 0 && j == 1) || (i == 1 && j == 0) || (i == 2 && j == 3) || (i == 3 && j == 2)⟩

theorem two_k2_indep : indepPoly twoK2 = [1, 4, 4, 0, 0] := by decide

theorem c5_indep : indepPoly (cycle 5) = [1, 5, 5, 0, 0, 0] := by decide

end GraphTheory
