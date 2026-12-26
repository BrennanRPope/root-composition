/-
  Fused Hyperoperation Algebra: adding a potential to the checkerboard / telegraph
  chain (topics/3__quantum/3_1__why-i/3_1_3__checkerboard-potential).
  Core Lean 4 only (no mathlib), no `sorry`.
  Library path: CausalComposition/Topics/Lean_3_1_3__CheckerboardPotential.lean (compiled, 3 theorems, standard axioms only).

  What is here (integer versions; the complex and limit statements are checks.py):
  1. a scalar potential element v·I commutes with any 2×2 turn element t, so one
     tick's factor (1 + k v)(1 + k t) equals 1 + k (v ∘ₖ t)   [A1 on the page];
  2. path by path, summing k^|S| ∏_{j∈S} v_j over every subset S of the ticks
     (every way to insert potential elements) gives ∏ (1 + k v_j)   [B2 on the page];
     this is the "each path still counted once" step: grouping the sub-chains of the
     2N-element chain by their turns leaves exactly this sum on each path.
-/
import FusedAlgebra.Topics.Lean_7_1_2__LinearAlgebra

namespace CheckerboardPotential

open CircleOp
open TwoByTwoMatrix (one add mul smul scalar)

/-- A potential element v·I commutes with any turn element. -/
theorem scalar_comm (v : Int) (t : TwoByTwoMatrix Int) : mul (scalar v) t = mul t (scalar v) := by
  cases t; simp only [mul, scalar, TwoByTwoMatrix.mk.injEq, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add]
  exact ⟨Int.mul_comm _ _, Int.mul_comm _ _, Int.mul_comm _ _, Int.mul_comm _ _⟩

/-- One tick with a potential: (1 + k v)(1 + k t) = 1 + k (v ∘ₖ t). The shared matrix's fact, read from the kicks to
the composition, with the number v as the first matrix. It stays because the page's sum over paths starts from this
product of kicks. -/
theorem tick_factor (k v : Int) (t : TwoByTwoMatrix Int) :
    mul (add one (smul k (scalar v))) (add one (smul k t)) =
    add one (smul k (TwoByTwoMatrix.circK k (scalar v) t)) :=
  (TwoByTwoMatrix.one_add_smul_circK k (scalar v) t).symm

/-! ## 2. Each path: the sum over insertion subsets is the product -/

/-- Sum over all subsets of the list of k^|S| ∏_{j∈S} v_j, built by choosing,
    for the head tick, "no potential kick" or "a kick". -/
def subsetSum (k : Int) : List Int → Int
  | [] => 1
  | v :: vs => subsetSum k vs + k * v * subsetSum k vs

def prodOnePlus (k : Int) : List Int → Int
  | [] => 1
  | v :: vs => (1 + k * v) * prodOnePlus k vs

theorem subsetSum_eq_prod (k : Int) (vs : List Int) : subsetSum k vs = prodOnePlus k vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [subsetSum, prodOnePlus, ih]
    rw [Int.add_mul, Int.one_mul]

/-- Spot check at four ticks. -/
example : subsetSum 3 [2, -1, 5, 7] = prodOnePlus 3 [2, -1, 5, 7] := by decide

end CheckerboardPotential
