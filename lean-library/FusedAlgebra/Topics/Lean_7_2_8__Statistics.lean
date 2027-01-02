/-
  Statistics in Fused Hyperoperation Algebra
  ==========================================

  Companion page: ../index.html.  Numbers: ../checks.py.

  Core Lean 4.37 only (no mathlib), no `sorry`, standard axioms only.
  Library-ready: imports FusedAlgebra.Lean_0_1__Base, .Cube and .Topics.Lean_0_3_1__E, and uses
  their circle operation (called mult-add before 1.0) a ◯ b = a + b + ab, the circle operation a ◯[k] b = a + b + k·ab
  (`circK k a b`), powers, list folds and the cube's corner expansion.

  What this file proves, by part:

  1. Indicators.  On 0/1 numbers the corner a·b is AND, k = −1 is OR, k = −2 is
     XOR, and (x − y)² = XOR.  The complement x ↦ 1 − x turns OR into AND (De
     Morgan).  Inclusion–exclusion for n events is the k = −1 aggregate, i.e. the
     signed corners of the n-cube.
  2. Finite probability spaces.  For events that need not be independent,
     P(A ∪ B) = P(A) ◯[k] P(B) with k = −lift, lift = P(A∩B)/(P(A)P(B)):
     disjoint is k = 0 (Kolmogorov's additivity), independent is k = −1.
     Inclusion–exclusion for n events with any dependence.
  3. The generating-function dial.  G(t) = E[t^X] multiplies under independent
     sums, so with t = 1 + k the "k-moment" a, 1 + k·a = G(1 + k), composes by
     ◯[k].  A coin's k-moment is p at every k.  t = 0 gives P(none) (the union
     rule), t = −1 gives P(even) − P(odd) (piling-up, unequal coins).  The
     binomial is the weighted Pascal layers C(n,j)·pʲ·qⁿ⁻ʲ.
  4. Moments and cumulants.  Moments of X + Y follow the Pascal rows
     1·2·1, 1·3·3·1, 1·4·6·4·1; cumulants κ₂, κ₃, κ₄ add.  For n copies the
     shape numbers fall exactly as 1/n (the exact part of the central limit
     theorem).  Coin and binomial mean, variance, κ₃, κ₄.
  5. Bayes.  Posterior odds = prior odds × likelihood ratio, so odds − 1
     combines by the circle operation; the complement is the circle inverse in odds; pooling two
     opinions is velocity addition in ρ = 2p − 1.
  6. The dependence line.  Union under Ali–Mikhail–Haq dependence θ is the
     composition on two dials at k = −(1 + θ), d = θ: the pairs of dials with one wall
     at certainty.  Certainty absorbs (a ⊙ 1 = 1) exactly when
     k + d = −1, so this line is every pair of dials that can be an "or".  θ = 0 is independence, θ = −1 velocity addition, θ = 1 the
     cusp.

  Not here (needs real numbers or limits): the normal density, the limit in
  the CLT, the Poisson law, logs.  Those are checked in ../checks.py.

  LIBRARY NOTE: copied from statistics/lean/Statistics.lean (Nov 25) as Topics/Lean_7_2_8__Statistics.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5__WholeNumberFacts
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_0_1_9__QuadraticNumber
import FusedAlgebra.Lean_0_1_2__Cube
import FusedAlgebra.Topics.Lean_0_3_1__E
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Topics.Lean_7_1_6__LogicSets

open CircleOp

namespace StatFused

set_option linter.unusedSectionVars false

/-! # 1. Indicators: Boolean logic is the circle operation with dial k on {0, 1} -/

/-- An indicator: a 0/1 number, x·x = x. -/
def IsInd (x : Moves.Fraction) : Prop := x * x = x

theorem ind_cases {x : Moves.Fraction} (h : IsInd x) : x = 0 ∨ x = 1 := by
  unfold IsInd at h
  have h2 : x * (x - 1) = 0 := by constructive_linarith
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h2 with h3 | h3
  · exact Or.inl h3
  · exact Or.inr (by constructive_linarith)

theorem and_ind {x y : Moves.Fraction} (hx : IsInd x) (hy : IsInd y) : IsInd (x * y) := by
  unfold IsInd at *; constructive_arith

theorem or_ind {x y : Moves.Fraction} (hx : IsInd x) (hy : IsInd y) : IsInd (circK (-1) x y) := by
  have h := LogicSets.idem_defect (-1) x y hx hy
  unfold IsInd; constructive_linarith

theorem xor_ind {x y : Moves.Fraction} (hx : IsInd x) (hy : IsInd y) : IsInd (circK (-2) x y) := by
  have h := LogicSets.idem_defect (-2) x y hx hy
  unfold IsInd; constructive_linarith

theorem not_ind {x : Moves.Fraction} (hx : IsInd x) : IsInd (1 - x) := by
  unfold IsInd at *; constructive_linarith

/-- Truth tables. -/
theorem or_table : circK (-1) (0:Moves.Fraction) 0 = 0 ∧ circK (-1) (0:Moves.Fraction) 1 = 1 ∧
    circK (-1) (1:Moves.Fraction) 0 = 1 ∧ circK (-1) (1:Moves.Fraction) 1 = 1 := by
  unfold circK; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring

theorem xor_table : circK (-2) (0:Moves.Fraction) 0 = 0 ∧ circK (-2) (0:Moves.Fraction) 1 = 1 ∧
    circK (-2) (1:Moves.Fraction) 0 = 1 ∧ circK (-2) (1:Moves.Fraction) 1 = 0 := by
  unfold circK; refine ⟨?_, ?_, ?_, ?_⟩ <;> constructive_ring

theorem count_table : circK 0 (1:Moves.Fraction) 1 = 2 := by unfold circK; constructive_ring

/-- The squared difference of two indicators is their XOR (k = −2). -/
theorem sq_diff_is_xor {x y : Moves.Fraction} (hx : IsInd x) (hy : IsInd y) :
    (x - y) * (x - y) = circK (-2) x y := by
  unfold IsInd at *; unfold circK; constructive_linarith

-- `de_morgan` (De Morgan): same statement as `InfoFused.survival`, kept there (one proof per fact, Dec 17, 2026).

/-- The complement conjugates OR into AND: 1 − ((1−x) ◯[−1] (1−y)) = x·y. -/
theorem de_morgan_and (x y : Moves.Fraction) : 1 - circK (-1) (1 - x) (1 - y) = x * y := by
  rw [circK_neg_one_one_sub]; constructive_ring

/-- XOR is self-dual under complement of both inputs. -/
theorem xor_complement (x y : Moves.Fraction) : circK (-2) (1 - x) (1 - y) = circK (-2) x y := by
  unfold circK; constructive_ring

/-! ### n events: the k = −1 aggregate and its signed corners -/

/-! The union of a list, x₁ ◯[−1] x₂ ◯[−1] …, is the aggregate of the chain on dial −1. -/

-- `union_misses` (nothing happens: 1 − union = product of the misses): same statement as `CubeSimplex.fold_either`,
-- kept there (one proof per fact, Dec 26, 2026).

/-- The k = −1 aggregate is the circle operation read on the negatives. -/
theorem union_neg_foldCirc (l : List Moves.Fraction) : (chain (-1) l).aggregate = -(foldCirc (l.map (fun x => -x))) := by
  have c := Moves.aggregate_map_rescale (k := -1) (k' := 1) (s := (-1 : Moves.Fraction)) (by constructive_ring) l fun x => x
  rw [List.map_id', aggregate_one_eq_foldCirc] at c
  rw [show (fun x : Moves.Fraction => -x) = fun x => -1 * x from funext fun x => by constructive_ring, ← c]; constructive_ring

/-- **Inclusion–exclusion for n events**: 1 − P(union) is the sum over every corner g
    of the n-cube of the signed product Π_{i∈g}(−xᵢ). -/
theorem inclusion_exclusion (l : List Moves.Fraction) :
    1 - (chain (-1) l).aggregate = sumL ((groups (l.map (fun x => -x))).map prodL) := by
  rw [union_neg_foldCirc, ← one_add_foldCirc_eq_corners]; constructive_ring

theorem incl_excl_two (p q : Moves.Fraction) : (chain (-1) [p, q]).aggregate = p + q - p * q := by
  simp only [aggregate_cons, aggregate_nil, circK_zero]; rw [circK_def]; constructive_ring


/-! # 2. Finite probability spaces: dependence is the weight -/

section Spaces
variable {α : Type}

/-- A finite probability space: outcomes with weights. Expectation of f. -/
def Ex {α : Type} : List (α × Moves.Fraction) → (α → Moves.Fraction) → Moves.Fraction
  | [], _ => 0
  | (a, w) :: ws, f => w * f a + Ex ws f

/-- `Ex` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem Ex_eq_aggregate {α : Type} (f : α → Moves.Fraction) (l : List (α × Moves.Fraction)) : Ex l f = (CircleOp.chain 0 (l.map (fun p => p.2 * f p.1))).aggregate :=
  Moves.list_sum_eq_aggregate (fun l => Ex l f) _ rfl (fun _ _ => rfl) l


theorem Ex_congr (ws : List (α × Moves.Fraction)) (f g : α → Moves.Fraction) (h : ∀ a, f a = g a) :
    Ex ws f = Ex ws g := by
  have : f = g := funext h
  rw [this]

theorem Ex_add (ws : List (α × Moves.Fraction)) (f g : α → Moves.Fraction) :
    Ex ws (fun a => f a + g a) = Ex ws f + Ex ws g := by
  rw [Ex_eq_aggregate, Ex_eq_aggregate, Ex_eq_aggregate, ← Moves.aggregate_zero_map_add]
  exact Moves.aggregate_map_congr 0 fun p _ => by constructive_ring

theorem Ex_smul (ws : List (α × Moves.Fraction)) (c : Moves.Fraction) (f : α → Moves.Fraction) :
    Ex ws (fun a => c * f a) = c * Ex ws f := by
  rw [Ex_eq_aggregate, Ex_eq_aggregate, Moves.aggregate_map_rescale (Lean.Grind.Semiring.zero_mul c)]
  exact Moves.aggregate_map_congr 0 fun p _ => by constructive_ring

theorem Ex_sub (ws : List (α × Moves.Fraction)) (f g : α → Moves.Fraction) :
    Ex ws (fun a => f a - g a) = Ex ws f - Ex ws g := by
  rw [Ex_congr ws _ (fun a => f a + -1 * g a) fun a => by constructive_ring, Ex_add, Ex_smul]; constructive_ring

theorem Ex_const (ws : List (α × Moves.Fraction)) (c : Moves.Fraction) :
    Ex ws (fun _ => c) = c * Ex ws (fun _ => 1) := by
  rw [Ex_congr ws _ (fun _ => c * 1) fun _ => by constructive_ring, Ex_smul]

/-- Linearity over a finite list of functions. -/
theorem Ex_sumL {β : Type} (ws : List (α × Moves.Fraction)) (gs : List β) (F : β → α → Moves.Fraction) :
    Ex ws (fun a => sumL (gs.map (fun g => F g a))) = sumL (gs.map (fun g => Ex ws (F g))) := by
  have none : Ex ws (fun _ => 0) = 0 := by rw [Ex_const]; constructive_ring
  exact (Moves.list_sum_eq_aggregate (fun gs => Ex ws fun a => sumL (gs.map fun g => F g a)) (fun g => Ex ws (F g)) none
    (fun g gs => Ex_add ws (F g) fun a => sumL (gs.map fun g => F g a)) gs).trans (aggregate_zero_eq_sumL _)


/-- Two lists of outcomes run together. -/
theorem Ex_append (d e : List (α × Moves.Fraction)) (f : α → Moves.Fraction) : Ex (d ++ e) f = Ex d f + Ex e f := by
  rw [Ex_eq_aggregate, Ex_eq_aggregate, Ex_eq_aggregate, List.map_append, Moves.aggregate_zero_append]

/-- Move every outcome by x and scale every weight by w: the expectation reads f moved by x, scaled by w. -/
theorem Ex_shift [Add α] (x : α) (w : Moves.Fraction) (e : List (α × Moves.Fraction)) (f : α → Moves.Fraction) :
    Ex (e.map fun p => (x + p.1, w * p.2)) f = w * Ex e fun y => f (x + y) := by
  rw [Ex_eq_aggregate, Ex_eq_aggregate, Moves.aggregate_map_rescale (Lean.Grind.Semiring.zero_mul w), List.map_map]
  exact Moves.aggregate_map_congr 0 fun p _ => Lean.Grind.Semiring.mul_assoc w p.2 _

/-- **The expectation of a function of an independent sum** is taken one variable at a time: over the first, of the expectation over the
    second. `sum` is any way to build the outcomes of X + Y that puts a moved, scaled copy of the second list for each outcome of the first.
    Shape: the grid of outcomes, added up row by row. -/
theorem Ex_of_sum [Add α] {sum : List (α × Moves.Fraction) → List (α × Moves.Fraction)} (e : List (α × Moves.Fraction))
    (none : sum [] = []) (row : ∀ p d, sum (p :: d) = (e.map fun q => (p.1 + q.1, p.2 * q.2)) ++ sum d) (d : List (α × Moves.Fraction))
    (f : α → Moves.Fraction) : Ex (sum d) f = Ex d fun x => Ex e fun y => f (x + y) :=
  (Moves.list_sum_eq_aggregate (fun d => Ex (sum d) f) (fun p => p.2 * Ex e fun y => f (p.1 + y)) (by rw [none]; rfl)
    (fun p d => by rw [row, Ex_append, Ex_shift]) d).trans
    (Ex_eq_aggregate (fun x => Ex e fun y => f (x + y)) d).symm

/-! ## Events that need not be independent -/

/-- **The average of a composition**, dependent or not: E[X ◯ₖ Y] = E X + E Y + k·E[X·Y]. The corner is averaged on its own.
    Settings: k = −1 is the union of two events (`union_general`), k = −2 the exclusive or (`xor_lift`); page 7.2.7 reads
    the covariance off it (`dial_gap_cov`). -/
theorem Ex_circK (k : Moves.Fraction) (ws : List (α × Moves.Fraction)) (X Y : α → Moves.Fraction) :
    Ex ws (fun a => circK k (X a) (Y a)) = Ex ws X + Ex ws Y + k * Ex ws (fun a => X a * Y a) := by
  rw [← Ex_smul, ← Ex_add, ← Ex_add]
  exact Ex_congr ws _ _ fun a => by unfold circK; constructive_ring

/-- Union of two events, dependent or not: P(A ∪ B) = P(A) + P(B) − P(A ∩ B). -/
theorem union_general (ws : List (α × Moves.Fraction)) (A B : α → Moves.Fraction) :
    Ex ws (fun a => circK (-1) (A a) (B a)) = Ex ws A + Ex ws B - Ex ws (fun a => A a * B a) := by
  rw [Ex_circK]; constructive_ring

/-- The same with nothing taken away: union plus overlap is the plain sum. -/
theorem union_add_overlap (ws : List (α × Moves.Fraction)) (A B : α → Moves.Fraction) :
    Ex ws (fun a => circK (-1) (A a) (B a)) + Ex ws (fun a => A a * B a) = Ex ws A + Ex ws B := by
  rw [union_general]; constructive_ring

/-- **Either event splits into three distinct pieces**, pointwise: x ∘₋₁ y = x·(1 − y) + y·(1 − x) + x·y, that is
    A only, B only, and both. For 0/1 indicators exactly one piece is 1 wherever either event holds, so nothing is
    counted twice. Shape: the three regions of a Venn diagram. -/
theorem or_pieces (x y : Moves.Fraction) : circK (-1) x y = x * (1 - y) + y * (1 - x) + x * y := by
  unfold circK; constructive_ring

/-- **The chance of either event is the chances of its three pieces added**:
    P(A ∪ B) = P(A only) + P(B only) + P(both), by `or_pieces` and adding chances. -/
theorem union_pieces (ws : List (α × Moves.Fraction)) (A B : α → Moves.Fraction) :
    Ex ws (fun a => circK (-1) (A a) (B a)) =
      Ex ws (fun a => A a * (1 - B a)) + Ex ws (fun a => B a * (1 - A a)) + Ex ws (fun a => A a * B a) := by
  rw [Ex_congr ws _ _ (fun a => or_pieces (A a) (B a)), Ex_add, Ex_add]

/-- **Dependence is the weight.** If the overlap is `lift` times what independence
    predicts, P(A ∩ B) = lift·P(A)·P(B), then P(A ∪ B) = P(A) ◯[k] P(B) with k = −lift.
    From the three pieces (`union_pieces`): P(A) = P(A only) + P(both), the same for B, and the dial −lift is the
    one whose cross term takes away the second copy of P(both) that P(A) + P(B) holds. -/
theorem union_lift (ws : List (α × Moves.Fraction)) (A B : α → Moves.Fraction) (lift : Moves.Fraction)
    (h : Ex ws (fun a => A a * B a) = lift * Ex ws A * Ex ws B) :
    Ex ws (fun a => circK (-1) (A a) (B a)) = circK (-lift) (Ex ws A) (Ex ws B) := by
  have eA : ∀ a, A a * (1 - B a) = A a - A a * B a := by intro a; constructive_ring
  have eB : ∀ a, B a * (1 - A a) = B a - A a * B a := by intro a; constructive_ring
  rw [union_pieces, Ex_congr ws _ _ eA, Ex_congr ws _ _ eB, Ex_sub, Ex_sub, h]
  unfold circK; constructive_ring

/-- Disjoint events (lift 0): k = 0, plain addition, Kolmogorov's axiom. -/
theorem union_disjoint (ws : List (α × Moves.Fraction)) (A B : α → Moves.Fraction)
    (h : Ex ws (fun a => A a * B a) = 0) :
    Ex ws (fun a => circK (-1) (A a) (B a)) = circK 0 (Ex ws A) (Ex ws B) := by
  have hl := union_lift ws A B 0 (by rw [h]; constructive_ring)
  exact hl.trans (by unfold circK; constructive_ring)

/-- Exclusive or with dependence: k = −2·lift. -/
theorem xor_lift (ws : List (α × Moves.Fraction)) (A B : α → Moves.Fraction) (lift : Moves.Fraction)
    (h : Ex ws (fun a => A a * B a) = lift * Ex ws A * Ex ws B) :
    Ex ws (fun a => circK (-2) (A a) (B a)) = circK (-2 * lift) (Ex ws A) (Ex ws B) := by
  rw [Ex_circK, h]; unfold circK; constructive_ring

/-- Covariance of two indicators is the corner's excess over the independent corner. -/
theorem cov_is_corner_excess (ws : List (α × Moves.Fraction)) (A B : α → Moves.Fraction) (lift : Moves.Fraction)
    (h : Ex ws (fun a => A a * B a) = lift * Ex ws A * Ex ws B) :
    Ex ws (fun a => A a * B a) - Ex ws A * Ex ws B = (lift - 1) * Ex ws A * Ex ws B := by
  rw [h]; constructive_ring

/-! ### Inclusion–exclusion for n events, with any dependence -/

def sgn : List β → Moves.Fraction
  | [] => 1
  | _ :: l => -(sgn l)

theorem prodL_neg_sgn (g : List Moves.Fraction) : prodL (g.map (fun x => -x)) = sgn g * prodL g := by
  rw [Moves.list_product_eq_prodL sgn (fun _ => -1) rfl (fun _ g => by simp only [sgn]; constructive_ring) g,
    show (fun x : Moves.Fraction => -x) = fun x => -1 * x from funext fun x => by constructive_ring, Moves.prodL_map_mul, List.map_id']

theorem union_corners (l : List Moves.Fraction) :
    1 - (chain (-1) l).aggregate = sumL ((groups l).map (fun g => sgn g * prodL g)) := by
  rw [show 1 - (chain (-1) l).aggregate = 1 + foldCirc (l.map (fun x => -x)) by rw [union_neg_foldCirc]; constructive_ring,
    one_add_foldCirc_eq_corners, groups_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  exact prodL_neg_sgn g

/-- The indicator of "every event in g happens". -/
def allOf (g : List (α → Moves.Fraction)) (a : α) : Moves.Fraction := prodL (g.map (fun A => A a))

theorem sgn_map {γ δ : Type} (f : γ → δ) (g : List γ) : sgn (g.map f) = sgn g := by
  induction g with
  | nil => rfl
  | cons a g ih => simp only [List.map, sgn]; rw [ih]

/-- **Inclusion–exclusion, n events, any dependence.** With total weight 1,
    P(no event happens) = Σ over every corner g of the cube of (−1)^|g|·P(all of g). -/
theorem inclusion_exclusion_general (ws : List (α × Moves.Fraction)) (As : List (α → Moves.Fraction)) :
    Ex ws (fun a => 1 - (chain (-1) (As.map (fun A => A a))).aggregate) =
      sumL ((groups As).map (fun g => sgn g * Ex ws (allOf g))) := by
  have pt : ∀ a, 1 - (chain (-1) (As.map (fun A => A a))).aggregate =
      sumL ((groups As).map (fun g => sgn g * allOf g a)) := by
    intro a
    rw [union_corners, groups_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    simp only [Function.comp, allOf]; rw [sgn_map]
  rw [Ex_congr ws _ _ pt, Ex_sumL]
  congr 1
  apply List.map_congr_left
  intro g _
  exact Ex_smul ws (sgn g) (allOf g)

end Spaces

/-! # 3. The generating-function dial t = 1 + k -/

/-! ## Counts and the generating-function dial t = 1 + k -/

abbrev NDist := List (Nat × Moves.Fraction)

/-- G(t) = E[t^X]. -/
def gen : NDist → Moves.Fraction → Moves.Fraction
  | [], _ => 0
  | (x, w) :: d, t => w * pw t x + gen d t

/-- `gen` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem gen_eq_aggregate (t : Moves.Fraction) (l : NDist) : gen l t = (CircleOp.chain 0 (l.map (fun p => p.2 * pw t p.1))).aggregate :=
  Moves.list_sum_eq_aggregate (fun l => gen l t) _ rfl (fun _ _ => rfl) l

/-- G(t) is the expectation of t^X. -/
theorem gen_eq_Ex (d : NDist) (t : Moves.Fraction) : gen d t = Ex d (pw t) :=
  (gen_eq_aggregate t d).trans (Ex_eq_aggregate (pw t) d).symm

def nshift (x : Nat) (w : Moves.Fraction) (e : NDist) : NDist := e.map (fun p => (x + p.1, w * p.2))

def nconv : NDist → NDist → NDist
  | [], _ => []
  | (x, w) :: d, e => nshift x w e ++ nconv d e

theorem gen_append (d e : NDist) (t : Moves.Fraction) : gen (d ++ e) t = gen d t + gen e t := by
  rw [gen_eq_Ex, gen_eq_Ex, gen_eq_Ex, Ex_append]

theorem gen_nshift (x : Nat) (w t : Moves.Fraction) (e : NDist) : gen (nshift x w e) t = w * pw t x * gen e t := by
  rw [gen_eq_Ex, gen_eq_Ex, nshift, Ex_shift, Ex_congr e _ _ fun y => pw_add t x y, Ex_smul]; constructive_ring

/-- Generating functions multiply under independent sums: the volume reading (1+a)(1+b). -/
theorem gen_conv (d e : NDist) (t : Moves.Fraction) : gen (nconv d e) t = gen d t * gen e t := by
  rw [gen_eq_Ex, gen_eq_Ex, gen_eq_Ex, Ex_of_sum (sum := fun d => nconv d e) e rfl (fun _ _ => rfl) d,
    Ex_congr d _ (fun x => Ex e (pw t) * pw t x) fun x => by
      rw [Ex_congr e _ _ fun y => pw_add t x y, Ex_smul]; constructive_ring, Ex_smul]; constructive_ring

/-- **The dial.** If a and b are the k-moments of X and Y, read through 1 + k·a = G(1 + k),
    then the k-moment of X + Y is a ◯[k] b. -/
theorem kmoment_law (k a b : Moves.Fraction) (d e : NDist) (ha : 1 + k * a = gen d (1 + k))
    (hb : 1 + k * b = gen e (1 + k)) : 1 + k * circK k a b = gen (nconv d e) (1 + k) := by
  rw [gen_conv, ← ha, ← hb, slope_of_circK_equal_product_of_slopes]

def nbern (p : Moves.Fraction) : NDist := [(0, 1 - p), (1, p)]

/-- A coin's k-moment is p at every k: one number, every weight. -/
theorem bern_kmoment (k p : Moves.Fraction) : gen (nbern p) (1 + k) = 1 + k * p := by
  simp only [nbern, gen, pw]; constructive_ring

/-- Coins with different chances: X = number of heads. -/
def heads : List Moves.Fraction → NDist
  | [] => [(0, 1)]
  | p :: ps => nconv (nbern p) (heads ps)

theorem heads_kmoment (k : Moves.Fraction) (ps : List Moves.Fraction) : gen (heads ps) (1 + k) = 1 + k * (chain k ps).aggregate := by
  induction ps with
  | nil => simp only [heads, aggregate_nil, gen, pw]; constructive_ring
  | cons p ps ih => simp only [heads, aggregate_cons]; rw [gen_conv, bern_kmoment, ih, slope_of_circK_equal_product_of_slopes]

/-- t = 0 (k = −1): G(0) = P(no heads) = Π(1 − pᵢ), the union rule's survival. -/
theorem heads_none (ps : List Moves.Fraction) : gen (heads ps) 0 = 1 - (chain (-1) ps).aggregate := by
  have h := heads_kmoment (-1) ps
  have e : (1 : Moves.Fraction) + -1 = 0 := by constructive_ring
  rw [e] at h; rw [h]; constructive_ring

/-- t = −1 (k = −2): G(−1) = P(even) − P(odd) = 1 − 2·(p₁ ◯[−2] p₂ ◯[−2] …): piling-up for unequal coins. -/
theorem heads_parity (ps : List Moves.Fraction) : gen (heads ps) (-1) = 1 - 2 * (chain (-2) ps).aggregate := by
  have h := heads_kmoment (-2) ps
  have e : (1 : Moves.Fraction) + -2 = -1 := by constructive_ring
  rw [e] at h; rw [h]; constructive_ring

theorem pw_neg_one_parity (x : Nat) : pw (-1 : Moves.Fraction) x = (if x % 2 = 0 then 1 else -1) := by
  induction x with
  | zero => rfl
  | succ n ih =>
    rw [pw, ih]
    by_cases h : n % 2 = 0
    · have h' : ¬ (n + 1) % 2 = 0 := by
        rw [WholeNumberFacts.succ_mod_two_of_mod_two_eq_zero h]; decide
      simp only [h, h', ↓reduceIte]; constructive_ring
    · have h1 : n % 2 = 1 := match Nat.mod_two_eq_zero_or_one n with
        | .inl h0 => absurd h0 h
        | .inr h1 => h1
      have h' : (n + 1) % 2 = 0 := WholeNumberFacts.succ_mod_two_of_mod_two_eq_one h1
      simp only [h, h', ↓reduceIte]; constructive_ring

def pEven : NDist → Moves.Fraction
  | [] => 0
  | (x, w) :: d => (if x % 2 = 0 then w else 0) + pEven d

/-- `pEven` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem pEven_eq_aggregate (l : NDist) : pEven l = (CircleOp.chain 0 (l.map (fun p => if p.1 % 2 = 0 then p.2 else 0))).aggregate :=
  Moves.list_sum_eq_aggregate pEven _ rfl (fun _ _ => rfl) l

def pOdd : NDist → Moves.Fraction
  | [] => 0
  | (x, w) :: d => (if x % 2 = 0 then 0 else w) + pOdd d

/-- `pOdd` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem pOdd_eq_aggregate (l : NDist) : pOdd l = (CircleOp.chain 0 (l.map (fun p => if p.1 % 2 = 0 then 0 else p.2))).aggregate :=
  Moves.list_sum_eq_aggregate pOdd _ rfl (fun _ _ => rfl) l

theorem gen_neg_one (d : NDist) : gen d (-1) = pEven d - pOdd d := by
  have even : pEven d = Ex d fun x => if x % 2 = 0 then 1 else 0 := by
    rw [pEven_eq_aggregate, Ex_eq_aggregate]
    exact Moves.aggregate_map_congr 0 fun p _ => by split <;> constructive_ring
  have odd : pOdd d = Ex d fun x => if x % 2 = 0 then 0 else 1 := by
    rw [pOdd_eq_aggregate, Ex_eq_aggregate]
    exact Moves.aggregate_map_congr 0 fun p _ => by split <;> constructive_ring
  rw [gen_eq_Ex, even, odd, ← Ex_sub]
  exact Ex_congr d _ _ fun x => by rw [pw_neg_one_parity]; split <;> constructive_ring

def pZero : NDist → Moves.Fraction
  | [] => 0
  | (x, w) :: d => (if x = 0 then w else 0) + pZero d

/-- `pZero` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem pZero_eq_aggregate (l : NDist) : pZero l = (CircleOp.chain 0 (l.map (fun p => if p.1 = 0 then p.2 else 0))).aggregate :=
  Moves.list_sum_eq_aggregate pZero _ rfl (fun _ _ => rfl) l

theorem gen_zero (d : NDist) : gen d 0 = pZero d := by
  rw [gen_eq_aggregate, pZero_eq_aggregate]
  refine Moves.aggregate_map_congr 0 fun p _ => ?_
  cases p.1 with
  | zero => simp [pw]; constructive_ring
  | succ n => simp [pw]; constructive_ring

/-- n equal coins: the k-moment climbs, 1 + k·a = (1 + kp)ⁿ = 1 + k·p^(◯[k] n) (rung 2). -/
def binom (p : Moves.Fraction) : Nat → NDist
  | 0 => [(0, 1)]
  | n + 1 => nconv (nbern p) (binom p n)

theorem binom_kmoment (k p : Moves.Fraction) (n : Nat) : gen (binom p n) (1 + k) = 1 + k * wpow k p n := by
  induction n with
  | zero => simp only [binom, wpow, gen, pw]; constructive_ring
  | succ n ih =>
    simp only [binom, wpow]; rw [gen_conv, bern_kmoment, ih, slope_of_circK_equal_product_of_slopes]; constructive_ring

/-- The k-moment counts lit corners: (1 + k)^x = Σⱼ C(x, j)·kʲ, so
    G(1 + k) = Σ over outcomes of weight × Σⱼ C(x, j)·kʲ (factorial moments). -/
def litCorners : NDist → Moves.Fraction → Moves.Fraction
  | [], _ => 0
  | (x, w) :: d, k => w * E.rsum (fun j => (Cube.layer x j : Moves.Fraction) * k ^ j) (x + 1) + litCorners d k

theorem gen_is_lit_corners (d : NDist) (k : Moves.Fraction) : gen d (1 + k) = litCorners d k := by
  induction d with
  | nil => rfl
  | cons p d ih =>
    obtain ⟨x, w⟩ := p
    simp only [gen, litCorners]; rw [ih, pw_eq_pow, E.binomial]

/-! ### The binomial distribution is the weighted Pascal layers -/

/-- P(n coins show j heads), built by adding one coin at a time. -/
def bp (p q : Moves.Fraction) : Nat → Nat → Moves.Fraction
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => q * bp p q n 0
  | n + 1, j + 1 => q * bp p q n (j + 1) + p * bp p q n j

theorem bp_zero_col (p q : Moves.Fraction) (n : Nat) : bp p q n 0 = pw q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [bp, pw]; rw [ih]; constructive_ring

theorem bp_above (p q : Moves.Fraction) : ∀ n j, n < j → bp p q n j = 0
  | 0, 0, h => absurd h (by constructive_linarith)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (by constructive_linarith)
  | n + 1, j + 1, h => by
    simp only [bp]; rw [bp_above p q n (j + 1) (by constructive_linarith), bp_above p q n j (by constructive_linarith)]; constructive_ring

/-- **Binomial = Pascal layers**: P(j heads of n) = C(n, j)·pʲ·qⁿ⁻ʲ. -/
theorem bp_layers (p q : Moves.Fraction) : ∀ n j, j ≤ n →
    bp p q n j = (Cube.layer n j : Moves.Fraction) * pw p j * pw q (n - j)
  | n, 0, _ => by rw [bp_zero_col, Cube.layer_zero_right]; simp only [pw, Nat.sub_zero]; constructive_arith
  | 0, _ + 1, h => absurd h (by constructive_linarith)
  | n + 1, j + 1, h => by
    simp only [bp]
    rw [bp_layers p q n j (by constructive_linarith), Cube.layer_succ_succ, OrderedFieldFacts.natCast_add]
    by_cases hj : j + 1 ≤ n
    · rw [bp_layers p q n (j + 1) hj]
      have e1 : n + 1 - (j + 1) = n - (j + 1) + 1 := by constructive_linarith
      have e2 : n - j = n - (j + 1) + 1 := by constructive_linarith
      rw [e1, e2]; simp only [pw]; constructive_ring
    · have hn : j = n := by constructive_linarith
      subst hn
      rw [bp_above p q j (j + 1) (by constructive_linarith), Cube.layer_eq_zero j (j + 1) (by constructive_linarith)]
      simp only [Nat.sub_self, pw]; constructive_arith


/-! # 4. Moments and cumulants: Pascal rows, then the log coordinate -/

/-! Distributions: lists of (value, weight). Independent sum = convolution. -/

abbrev Dist := List (Moves.Fraction × Moves.Fraction)

def mass : Dist → Moves.Fraction
  | [] => 0
  | (_, w) :: d => w + mass d

/-- `mass` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem mass_eq_aggregate (l : Dist) : mass l = (CircleOp.chain 0 (l.map Prod.snd)).aggregate :=
  Moves.list_sum_eq_aggregate mass _ rfl (fun _ _ => rfl) l

def m1 : Dist → Moves.Fraction
  | [] => 0
  | (x, w) :: d => w * x + m1 d

/-- `m1` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem m1_eq_aggregate (l : Dist) : m1 l = (CircleOp.chain 0 (l.map (fun p => p.2 * p.1))).aggregate :=
  Moves.list_sum_eq_aggregate m1 _ rfl (fun _ _ => rfl) l

def m2 : Dist → Moves.Fraction
  | [] => 0
  | (x, w) :: d => w * (x * x) + m2 d

/-- `m2` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem m2_eq_aggregate (l : Dist) : m2 l = (CircleOp.chain 0 (l.map (fun p => p.2 * (p.1 * p.1)))).aggregate :=
  Moves.list_sum_eq_aggregate m2 _ rfl (fun _ _ => rfl) l

def m3 : Dist → Moves.Fraction
  | [] => 0
  | (x, w) :: d => w * (x * x * x) + m3 d

/-- `m3` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem m3_eq_aggregate (l : Dist) : m3 l = (CircleOp.chain 0 (l.map (fun p => p.2 * (p.1 * p.1 * p.1)))).aggregate :=
  Moves.list_sum_eq_aggregate m3 _ rfl (fun _ _ => rfl) l

def m4 : Dist → Moves.Fraction
  | [] => 0
  | (x, w) :: d => w * (x * x * x * x) + m4 d

/-- `m4` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem m4_eq_aggregate (l : Dist) : m4 l = (CircleOp.chain 0 (l.map (fun p => p.2 * (p.1 * p.1 * p.1 * p.1)))).aggregate :=
  Moves.list_sum_eq_aggregate m4 _ rfl (fun _ _ => rfl) l

/-! The total weight and the four moments are one expectation, of 1, x, x², x³ and x⁴. So what is true of an expectation is
said once, for `Ex`, and read five times. -/
theorem mass_eq_Ex (d : Dist) : mass d = Ex d fun _ => 1 := by
  rw [mass_eq_aggregate, Ex_eq_aggregate]; exact Moves.aggregate_map_congr 0 fun p _ => by constructive_ring
theorem m1_eq_Ex (d : Dist) : m1 d = Ex d fun x => x :=
  (m1_eq_aggregate d).trans (Ex_eq_aggregate (fun x => x) d).symm
theorem m2_eq_Ex (d : Dist) : m2 d = Ex d fun x => x * x :=
  (m2_eq_aggregate d).trans (Ex_eq_aggregate (fun x => x * x) d).symm
theorem m3_eq_Ex (d : Dist) : m3 d = Ex d fun x => x * x * x :=
  (m3_eq_aggregate d).trans (Ex_eq_aggregate (fun x => x * x * x) d).symm
theorem m4_eq_Ex (d : Dist) : m4 d = Ex d fun x => x * x * x * x :=
  (m4_eq_aggregate d).trans (Ex_eq_aggregate (fun x => x * x * x * x) d).symm

/-- Shift every value by x and scale every weight by w. -/
def shift (x w : Moves.Fraction) (e : Dist) : Dist := e.map (fun p => (x + p.1, w * p.2))

/-- The distribution of X + Y for independent X, Y. -/
def conv : Dist → Dist → Dist
  | [], _ => []
  | (x, w) :: d, e => shift x w e ++ conv d e

theorem mass_append (d e : Dist) : mass (d ++ e) = mass d + mass e := by
  rw [mass_eq_Ex, mass_eq_Ex, mass_eq_Ex, Ex_append]
theorem m1_append (d e : Dist) : m1 (d ++ e) = m1 d + m1 e := by
  rw [m1_eq_Ex, m1_eq_Ex, m1_eq_Ex, Ex_append]
theorem m2_append (d e : Dist) : m2 (d ++ e) = m2 d + m2 e := by
  rw [m2_eq_Ex, m2_eq_Ex, m2_eq_Ex, Ex_append]
theorem m3_append (d e : Dist) : m3 (d ++ e) = m3 d + m3 e := by
  rw [m3_eq_Ex, m3_eq_Ex, m3_eq_Ex, Ex_append]
theorem m4_append (d e : Dist) : m4 (d ++ e) = m4 d + m4 e := by
  rw [m4_eq_Ex, m4_eq_Ex, m4_eq_Ex, Ex_append]

theorem mass_shift (x w : Moves.Fraction) (e : Dist) : mass (shift x w e) = w * mass e := by
  rw [mass_eq_Ex, mass_eq_Ex, shift, Ex_shift]
theorem m1_shift (x w : Moves.Fraction) (e : Dist) : m1 (shift x w e) = w * (x * mass e + m1 e) := by
  rw [mass_eq_Ex, m1_eq_Ex, m1_eq_Ex, shift, Ex_shift, Ex_congr e _ (fun y => x * 1 + y) fun y => by constructive_ring,
    Ex_add e (fun _ => x * 1) fun y => y, Ex_smul e x fun _ => 1]
theorem m2_shift (x w : Moves.Fraction) (e : Dist) :
    m2 (shift x w e) = w * (x * x * mass e + 2 * x * m1 e + m2 e) := by
  simp only [mass_eq_Ex, m1_eq_Ex, m2_eq_Ex]
  rw [shift, Ex_shift, Ex_congr e _
    (fun y => (x * x) * 1 + ((2 * x) * y + y * y))
    fun y => by constructive_ring]
  simp only [Ex_add, Ex_smul, fun c => Ex_smul e c fun y => y]; constructive_ring
theorem m3_shift (x w : Moves.Fraction) (e : Dist) :
    m3 (shift x w e) = w * (x*x*x * mass e + 3 * (x*x) * m1 e + 3 * x * m2 e + m3 e) := by
  simp only [mass_eq_Ex, m1_eq_Ex, m2_eq_Ex, m3_eq_Ex]
  rw [shift, Ex_shift, Ex_congr e _
    (fun y => (x * x * x) * 1 + ((3 * (x * x)) * y + ((3 * x) * (y * y) + y * y * y)))
    fun y => by constructive_ring]
  simp only [Ex_add, Ex_smul, fun c => Ex_smul e c fun y => y]; constructive_ring
theorem m4_shift (x w : Moves.Fraction) (e : Dist) :
    m4 (shift x w e) = w * (x*x*x*x * mass e + 4 * (x*x*x) * m1 e + 6 * (x*x) * m2 e
      + 4 * x * m3 e + m4 e) := by
  simp only [mass_eq_Ex, m1_eq_Ex, m2_eq_Ex, m3_eq_Ex, m4_eq_Ex]
  rw [shift, Ex_shift, Ex_congr e _
    (fun y => (x * x * x * x) * 1 + ((4 * (x * x * x)) * y + ((6 * (x * x)) * (y * y) + ((4 * x) * (y * y * y) + y * y * y * y))))
    fun y => by constructive_ring]
  simp only [Ex_add, Ex_smul, fun c => Ex_smul e c fun y => y]; constructive_ring

/-- **The expectation over X + Y**, one variable at a time. -/
theorem Ex_conv (d e : Dist) (f : Moves.Fraction → Moves.Fraction) : Ex (conv d e) f = Ex d fun x => Ex e fun y => f (x + y) :=
  Ex_of_sum (sum := fun d => conv d e) e rfl (fun _ _ => rfl) d f

/-- One row of the grid: f read at x + y over the second list is f read over that list moved by x. -/
theorem Ex_moved (x : Moves.Fraction) (e : Dist) (f : Moves.Fraction → Moves.Fraction) :
    (Ex e fun y => f (x + y)) = Ex (shift x 1 e) f := by
  rw [shift, Ex_shift]; constructive_ring

/-- Total weight multiplies: the grid of outcomes. -/
theorem mass_conv (d e : Dist) : mass (conv d e) = mass d * mass e := by
  rw [mass_eq_Ex, mass_eq_Ex, mass_eq_Ex, Ex_conv, Ex_const]; constructive_ring

/-- Moments of a sum: the Pascal rows 1·1, 1·2·1, 1·3·3·1, 1·4·6·4·1. -/
theorem m1_conv (d e : Dist) : m1 (conv d e) = m1 d * mass e + mass d * m1 e := by
  have row (x : Moves.Fraction) :
      (Ex e fun y => (x + y)) =
        mass e * x + m1 e * 1 :=
    (Ex_moved x e fun z => z).trans ((m1_eq_Ex _).symm.trans ((m1_shift x 1 e).trans (by constructive_ring)))
  rw [m1_eq_Ex, Ex_conv, Ex_congr d _ _ row]
  simp only [Ex_add, Ex_smul, fun c => Ex_smul d c fun x => x]
  simp only [← m1_eq_Ex, ← mass_eq_Ex]; constructive_ring
theorem m2_conv (d e : Dist) :
    m2 (conv d e) = m2 d * mass e + 2 * m1 d * m1 e + mass d * m2 e := by
  have row (x : Moves.Fraction) :
      (Ex e fun y => (x + y) * (x + y)) =
        mass e * (x * x) + ((2 * m1 e) * x + m2 e * 1) :=
    (Ex_moved x e fun z => z * z).trans ((m2_eq_Ex _).symm.trans ((m2_shift x 1 e).trans (by constructive_ring)))
  rw [m2_eq_Ex, Ex_conv, Ex_congr d _ _ row]
  simp only [Ex_add, Ex_smul, fun c => Ex_smul d c fun x => x]
  simp only [← m2_eq_Ex, ← m1_eq_Ex, ← mass_eq_Ex]; constructive_ring
theorem m3_conv (d e : Dist) :
    m3 (conv d e) = m3 d * mass e + 3 * m2 d * m1 e + 3 * m1 d * m2 e + mass d * m3 e := by
  have row (x : Moves.Fraction) :
      (Ex e fun y => (x + y) * (x + y) * (x + y)) =
        mass e * (x * x * x) + ((3 * m1 e) * (x * x) + ((3 * m2 e) * x + m3 e * 1)) :=
    (Ex_moved x e fun z => z * z * z).trans ((m3_eq_Ex _).symm.trans ((m3_shift x 1 e).trans (by constructive_ring)))
  rw [m3_eq_Ex, Ex_conv, Ex_congr d _ _ row]
  simp only [Ex_add, Ex_smul, fun c => Ex_smul d c fun x => x]
  simp only [← m3_eq_Ex, ← m2_eq_Ex, ← m1_eq_Ex, ← mass_eq_Ex]; constructive_ring
theorem m4_conv (d e : Dist) :
    m4 (conv d e) = m4 d * mass e + 4 * m3 d * m1 e + 6 * m2 d * m2 e
      + 4 * m1 d * m3 e + mass d * m4 e := by
  have row (x : Moves.Fraction) :
      (Ex e fun y => (x + y) * (x + y) * (x + y) * (x + y)) =
        mass e * (x * x * x * x) + ((4 * m1 e) * (x * x * x) + ((6 * m2 e) * (x * x) + ((4 * m3 e) * x + m4 e * 1))) :=
    (Ex_moved x e fun z => z * z * z * z).trans ((m4_eq_Ex _).symm.trans ((m4_shift x 1 e).trans (by constructive_ring)))
  rw [m4_eq_Ex, Ex_conv, Ex_congr d _ _ row]
  simp only [Ex_add, Ex_smul, fun c => Ex_smul d c fun x => x]
  simp only [← m4_eq_Ex, ← m3_eq_Ex, ← m2_eq_Ex, ← m1_eq_Ex, ← mass_eq_Ex]; constructive_ring

/-! Cumulants: the additive coordinates. -/
def k2 (d : Dist) : Moves.Fraction := m2 d - m1 d * m1 d
def k3 (d : Dist) : Moves.Fraction := m3 d - 3 * m2 d * m1 d + 2 * (m1 d * m1 d * m1 d)
def k4 (d : Dist) : Moves.Fraction :=
  m4 d - 4 * m3 d * m1 d - 3 * (m2 d * m2 d) + 12 * m2 d * (m1 d * m1 d)
    - 6 * (m1 d * m1 d * m1 d * m1 d)

theorem mean_add (d e : Dist) (hd : mass d = 1) (he : mass e = 1) :
    m1 (conv d e) = m1 d + m1 e := by rw [m1_conv, hd, he]; constructive_ring
theorem var_add (d e : Dist) (hd : mass d = 1) (he : mass e = 1) :
    k2 (conv d e) = k2 d + k2 e := by
  unfold k2; rw [m2_conv, m1_conv, hd, he]; constructive_ring
theorem k3_add (d e : Dist) (hd : mass d = 1) (he : mass e = 1) :
    k3 (conv d e) = k3 d + k3 e := by
  unfold k3; rw [m3_conv, m2_conv, m1_conv, hd, he]; constructive_ring
theorem k4_add (d e : Dist) (hd : mass d = 1) (he : mass e = 1) :
    k4 (conv d e) = k4 d + k4 e := by
  unfold k4; rw [m4_conv, m3_conv, m2_conv, m1_conv, hd, he]; constructive_ring


/-! ## n independent copies and the CLT's shrinking shape terms -/

def point0 : Dist := [(0, 1)]

def convPow (d : Dist) : Nat → Dist
  | 0 => point0
  | n + 1 => conv (convPow d n) d

theorem convPow_mass (d : Dist) (hd : mass d = 1) (n : Nat) : mass (convPow d n) = 1 := by
  induction n with
  | zero => simp only [convPow, point0, mass]; constructive_ring
  | succ n ih => simp only [convPow]; rw [mass_conv, ih, hd]; constructive_ring

theorem convPow_mean (d : Dist) (hd : mass d = 1) (n : Nat) : m1 (convPow d n) = n * m1 d := by
  induction n with
  | zero => simp only [convPow, point0, m1]; constructive_arith
  | succ n ih =>
    simp only [convPow]; rw [mean_add _ _ (convPow_mass d hd n) hd, ih, OrderedFieldFacts.natCast_add (α := Moves.Fraction), Lean.Grind.Semiring.natCast_one]; constructive_arith

theorem variance_of_repeated_sum_equal_count_times_variance (d : Dist) (hd : mass d = 1) (n : Nat) : k2 (convPow d n) = n * k2 d := by
  induction n with
  | zero => simp only [convPow, point0, k2, m2, m1]; constructive_arith
  | succ n ih =>
    simp only [convPow]; rw [var_add _ _ (convPow_mass d hd n) hd, ih, OrderedFieldFacts.natCast_add (α := Moves.Fraction), Lean.Grind.Semiring.natCast_one]; constructive_arith

theorem convPow_k3 (d : Dist) (hd : mass d = 1) (n : Nat) : k3 (convPow d n) = n * k3 d := by
  induction n with
  | zero => simp only [convPow, point0, k3, m3, m2, m1]; constructive_arith
  | succ n ih =>
    simp only [convPow]; rw [k3_add _ _ (convPow_mass d hd n) hd, ih, OrderedFieldFacts.natCast_add (α := Moves.Fraction), Lean.Grind.Semiring.natCast_one]; constructive_arith

theorem convPow_k4 (d : Dist) (hd : mass d = 1) (n : Nat) : k4 (convPow d n) = n * k4 d := by
  induction n with
  | zero => simp only [convPow, point0, k4, m4, m3, m2, m1]; constructive_arith
  | succ n ih =>
    simp only [convPow]; rw [k4_add _ _ (convPow_mass d hd n) hd, ih, OrderedFieldFacts.natCast_add (α := Moves.Fraction), Lean.Grind.Semiring.natCast_one]; constructive_arith

/-- Rescaling X ↦ c·X. -/
def scale (c : Moves.Fraction) (d : Dist) : Dist := d.map (fun p => (c * p.1, p.2))

theorem scale_m (c : Moves.Fraction) (d : Dist) : mass (scale c d) = mass d ∧ m1 (scale c d) = c * m1 d ∧
    m2 (scale c d) = c*c * m2 d ∧ m3 (scale c d) = c*c*c * m3 d ∧
    m4 (scale c d) = c*c*c*c * m4 d := by
  have moved (f : Moves.Fraction → Moves.Fraction) : Ex (scale c d) f = Ex d fun x => f (c * x) := by
    rw [Ex_eq_aggregate, Ex_eq_aggregate, scale, List.map_map]; rfl
  simp only [mass_eq_Ex, m1_eq_Ex, m2_eq_Ex, m3_eq_Ex, m4_eq_Ex, moved]
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩ <;> rw [← Ex_smul] <;> exact Ex_congr d _ _ fun x => by constructive_ring

/-- Cumulant r scales as cʳ: the reason the shape terms die after standardizing. -/
theorem scale_k (c : Moves.Fraction) (d : Dist) : k2 (scale c d) = c^2 * k2 d ∧
    k3 (scale c d) = c^3 * k3 d ∧ k4 (scale c d) = c^4 * k4 d := by
  obtain ⟨_, h1, h2, h3, h4⟩ := scale_m c d
  unfold k2 k3 k4; rw [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_⟩ <;> constructive_ring

/-- Skewness² and excess kurtosis, the two shape numbers (scale-free). -/
def skewSq (d : Dist) : Moves.Fraction := k3 d * k3 d / (k2 d * k2 d * k2 d)
def kurt (d : Dist) : Moves.Fraction := k4 d / (k2 d * k2 d)

theorem skewSq_scale (c : Moves.Fraction) (hc : c ≠ 0) (d : Dist) : skewSq (scale c d) = skewSq d := by
  obtain ⟨h2, h3, _⟩ := scale_k c d
  unfold skewSq; rw [h2, h3]
  by_cases hk : k2 d = 0
  · rw [hk]; constructive_arith
  · have : c ^ 2 ≠ 0 := by constructive_arith
    constructive_arith

theorem kurt_scale (c : Moves.Fraction) (hc : c ≠ 0) (d : Dist) : kurt (scale c d) = kurt d := by
  obtain ⟨h2, _, h4⟩ := scale_k c d
  unfold kurt; rw [h2, h4]
  by_cases hk : k2 d = 0
  · rw [hk]; constructive_arith
  · constructive_arith

/-- **CLT, the exact part.** For a sum of n independent copies the shape numbers
    fall as 1/n: skewness²(Sₙ) = skewness²(X)/n and kurtosis(Sₙ) = kurtosis(X)/n.
    Only the mean and variance survive. These are exact identities for each n, not a
    limit theorem: that the shape tends to the normal law is not proved here (said plainly after the Dec 8, 2026
    review). -/
theorem clt_skew (d : Dist) (hd : mass d = 1) (n : Nat) (hn : 0 < n) (hk : k2 d ≠ 0) :
    skewSq (convPow d n) * n = skewSq d := by
  unfold skewSq; rw [variance_of_repeated_sum_equal_count_times_variance d hd n, convPow_k3 d hd n]
  have : (n : Moves.Fraction) ≠ 0 := by
    have := (OrderedFieldFacts.natCast_pos (α := Moves.Fraction)).mpr hn; constructive_linarith
  constructive_arith

theorem clt_kurt (d : Dist) (hd : mass d = 1) (n : Nat) (hn : 0 < n) (hk : k2 d ≠ 0) :
    kurt (convPow d n) * n = kurt d := by
  unfold kurt; rw [variance_of_repeated_sum_equal_count_times_variance d hd n, convPow_k4 d hd n]
  have : (n : Moves.Fraction) ≠ 0 := by
    have := (OrderedFieldFacts.natCast_pos (α := Moves.Fraction)).mpr hn; constructive_linarith
  constructive_arith

/-! ## The coin -/

def bern (p : Moves.Fraction) : Dist := [(0, 1 - p), (1, p)]

theorem bern_stats (p : Moves.Fraction) : mass (bern p) = 1 ∧ m1 (bern p) = p ∧
    k2 (bern p) = p * (1 - p) ∧ k3 (bern p) = p * (1 - p) * (1 - 2 * p) ∧
    k4 (bern p) = p * (1 - p) * (1 - 6 * p + 6 * p * p) := by
  unfold k2 k3 k4; simp only [bern, mass, m1, m2, m3, m4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> constructive_ring

/-- A coin's variance is half its self-parity: Var = ½·(p ◯[−2] p), the chance two copies differ, halved. -/
theorem bern_var_parity (p : Moves.Fraction) : k2 (bern p) = circK (-2) p p / 2 := by
  rw [(bern_stats p).2.2.1]; unfold circK; constructive_linarith

/-- Binomial mean np and variance np(1 − p), from additivity alone. -/
theorem binom_mean_var (p : Moves.Fraction) (n : Nat) :
    m1 (convPow (bern p) n) = n * p ∧ k2 (convPow (bern p) n) = n * (p * (1 - p)) := by
  have hm := (bern_stats p).1
  rw [convPow_mean _ hm, variance_of_repeated_sum_equal_count_times_variance _ hm, (bern_stats p).2.1, (bern_stats p).2.2.1]
  exact ⟨rfl, rfl⟩

/-- Fair coins: skewness 0 and kurtosis −2/n, falling to the normal's 0. -/
theorem fair_coin_kurt (n : Nat) (hn : 0 < n) : kurt (convPow (bern (1/2)) n) * n = -2 := by
  have h := clt_kurt (bern (1/2)) (bern_stats _).1 n hn (by rw [(bern_stats _).2.2.1]; constructive_linarith)
  rw [h]; unfold kurt; rw [(bern_stats _).2.2.1, (bern_stats _).2.2.2.2]; constructive_arith


/-! # 5. Bayes: odds multiply, so odds − 1 combines by the circle operation -/

def odds (p : Moves.Fraction) : Moves.Fraction := p / (1 - p)

/-- Bayes' rule in odds form: posterior odds = prior odds × likelihood ratio. -/
theorem bayes_odds (p lH lN : Moves.Fraction) (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hH : lH ≠ 0) (hN : lN ≠ 0)
    (hden : p * lH + (1 - p) * lN ≠ 0) :
    odds (p * lH / (p * lH + (1 - p) * lN)) = odds p * (lH / lN) := by
  unfold odds
  have h1 : (1 : Moves.Fraction) - p ≠ 0 := by constructive_arith
  have e : 1 - p * lH / (p * lH + (1 - p) * lN) = (1 - p) * lN / (p * lH + (1 - p) * lN) := by
    constructive_arith
  rw [e]; constructive_arith

/-- Two independent pieces of evidence: o·L₁·L₂ − 1 = (o − 1) ◯ (L₁ − 1) ◯ (L₂ − 1). -/
theorem evidence_circ (o l1 l2 : Moves.Fraction) :
    o * l1 * l2 - 1 = circ (circ (o - 1) (l1 - 1)) (l2 - 1) := by
  rw [circ_sub_one, circ_sub_one]

/-- The same evidence n times: o·Lⁿ − 1 = (o − 1) ◯ (L − 1)^(◯n), the climb (rung 2). -/
theorem repeated_evidence (o l : Moves.Fraction) (n : Nat) :
    o * l ^ n - 1 = circ (o - 1) (mpow (l - 1) n) := by
  apply eq_circ_of_one_add_eq_mul
  rw [slope_of_circ_power_equal_power_of_slope, show (1 : Moves.Fraction) + (l - 1) = l by constructive_ring]; constructive_ring

/-- The complement is the way back: odds(1 − p) − 1 is the circle inverse of odds(p) − 1. -/
theorem complement_is_inverse (p : Moves.Fraction) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    odds (1 - p) - 1 = circInv (odds p - 1) := by
  unfold odds circInv
  have h1 : (1 : Moves.Fraction) - p ≠ 0 := by constructive_arith
  have e : (1 : Moves.Fraction) - (1 - p) = p := by constructive_ring
  rw [e]; constructive_arith

theorem complement_cancels (p : Moves.Fraction) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    circ (odds p - 1) (odds (1 - p) - 1) = 0 := by
  rw [complement_is_inverse p hp0 hp1]
  apply circ_circInv
  unfold odds; have h1 : (1 : Moves.Fraction) - p ≠ 0 := by constructive_arith
  constructive_arith

/-- Pooling two independent opinions from a flat prior. -/
def pool (p q : Moves.Fraction) : Moves.Fraction := p * q / (p * q + (1 - p) * (1 - q))

/-- In the coordinate ρ = 2p − 1 pooling is velocity addition, composing on the
    dials (0, −1), walls at ±1 (certainty). -/
theorem pool_velocity (p q : Moves.Fraction) (h : p * q + (1 - p) * (1 - q) ≠ 0) :
    2 * pool p q - 1 = ((2*p - 1) + (2*q - 1)) / (1 + (2*p - 1) * (2*q - 1)) := by
  unfold pool
  have e : 1 + (2*p - 1) * (2*q - 1) = 2 * (p * q + (1 - p) * (1 - q)) := by constructive_ring
  rw [e]; constructive_arith

/-- Pooling multiplies odds: the same law in the odds coordinate. -/
theorem pool_odds (p q : Moves.Fraction) (hp : p ≠ 1) (hq : q ≠ 1) (h : p * q + (1 - p) * (1 - q) ≠ 0) :
    odds (pool p q) = odds p * odds q := by
  unfold odds pool
  have hp' : (1 : Moves.Fraction) - p ≠ 0 := by constructive_arith
  have hq' : (1 : Moves.Fraction) - q ≠ 0 := by constructive_arith
  have e : 1 - p * q / (p * q + (1 - p) * (1 - q)) =
      (1 - p) * (1 - q) / (p * q + (1 - p) * (1 - q)) := by constructive_arith
  rw [e]; constructive_arith


/-! # 6. The dependence line: two dials with a wall at certainty -/

/-- The Ali–Mikhail–Haq copula: P(both) for marginals u, v and dependence θ ∈ [−1, 1]. -/
def amh (θ u v : Moves.Fraction) : Moves.Fraction := u * v / (1 - θ * (1 - u) * (1 - v))

/-- **Union under AMH dependence composes on two dials**, k = −(1 + θ) and d = θ:
    "neither happens" follows the AMH copula, so "at least one happens" is
    (p + q − (1 + θ)pq)/(1 − θpq). -/
theorem one_sub_amh_eq_composeOnTwoDials (θ p q : Moves.Fraction) (bottom_nonzero : 1 - θ * p * q ≠ 0) :
    1 - amh θ (1 - p) (1 - q) = composeOnTwoDials (-(1 + θ)) θ p q := by
  unfold amh; simp only [composeOnTwoDials_eq_div]
  have e : 1 - θ * (1 - (1 - p)) * (1 - (1 - q)) = 1 - θ * p * q := by constructive_ring
  rw [e]; constructive_arith

/-- Its walls: 1 + k·x + q·x² = (1 − x)(1 − θx). One wall sits at certainty, x = 1;
    the other at 1/θ. -/
theorem amh_walls (θ x : Moves.Fraction) : 1 + (-(1 + θ)) * x + θ * (x * x) = (1 - x) * (1 - θ * x) := by
  constructive_ring

/-- The lens M(x) = (1 − x)/(1 − θx) turns the operation into multiplication, so it is
    associative: two independent-looking "survivals" multiply in this coordinate. -/
theorem amh_lens_multiplies (θ a b : Moves.Fraction) (h : 1 - θ * a * b ≠ 0) :
    (1 - composeOnTwoDials (-(1 + θ)) θ a b) * ((1 - θ * a) * (1 - θ * b)) =
      (1 - a) * (1 - b) * (1 - θ * composeOnTwoDials (-(1 + θ)) θ a b) := by
  simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- θ = 0: independence, the union rule a ◯[−1] b. -/
theorem amh_independent (a b : Moves.Fraction) : composeOnTwoDials (-(1 + 0)) 0 a b = circK (-1) a b := by
  unfold circK; simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- θ = −1: walls at ±1, velocity addition, the same law as pooling opinions. -/
theorem amh_velocity (a b : Moves.Fraction) : composeOnTwoDials (-(1 + -1)) (-1) a b = (a + b) / (1 + a * b) := by
  simp only [composeOnTwoDials_eq_div]; constructive_arith

/-- θ = 1: a double wall at certainty, the border parabola k² = 4q (the cusp). -/
theorem amh_cusp : (-(1 + (1 : Moves.Fraction))) * (-(1 + 1)) = 4 * 1 := by constructive_ring

/-- Every θ lands on the line k + q = −1 of the landscape plane. -/
theorem amh_line (θ : Moves.Fraction) : (-(1 + θ)) + θ = -1 := by constructive_ring

/-- **Why the line.** An "or" law must let certainty swallow everything: a ⊙ 1 = 1.
    Composing on two dials does that exactly when k + q = −1, i.e. when it has a wall at 1. -/
theorem certainty_absorbs_iff (k q a : Moves.Fraction) (ha : a ≠ 0) (hd : 1 - q * a * 1 ≠ 0) :
    composeOnTwoDials k q a 1 = 1 ↔ k + q = -1 := by
  simp only [composeOnTwoDials_eq_div]
  constructor
  · intro h
    have h2 : a + 1 + k * a * 1 = 1 - q * a * 1 := by
      have e : (a + 1 + k * a * 1) / (1 - q * a * 1) * (1 - q * a * 1) = a + 1 + k * a * 1 := by
        constructive_arith
      rw [h] at e; constructive_linarith
    have h3 : a * (1 + k + q) = 0 := by constructive_linarith
    rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero h3 with h4 | h4
    · exact absurd h4 ha
    · constructive_linarith
  · intro h
    have e : a + 1 + k * a * 1 = 1 - q * a * 1 := by constructive_arith
    rw [e]; constructive_arith

/-- The AMH copula at θ = 0 is independence: P(both) = uv. -/
theorem amh_zero (u v : Moves.Fraction) : amh 0 u v = u * v := by unfold amh; constructive_arith


end StatFused
