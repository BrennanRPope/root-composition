/-
  FusedAlgebra.Topics.Lean_7_1_2__SquareTables: the lift for square tables of any size (tree 7.1.2)
  ==================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page: topics/7__pure-math/7_1_2__linear-algebra/.
  The page's first file, `Lean_7_1_2__LinearAlgebra.lean`, has the lift and the determinant for 2 × 2 and 3 × 3 tables
  written out entry by entry. This file proves both for n × n tables, every n at once.

  **The claim.** On dial k the slope of a table A is 1 + k·A. The slopes of A ∘ₖ B multiply (`slopeTable_circTable`), and
  the signed volume of a slope, its determinant, multiplies too: det(1 + k·(A ∘ₖ B)) = det(1 + k·A)·det(1 + k·B)
  (`det_slopeTable_circTable`). So det(1 + k·A) is one more slope of the operation, for a table of any size.

  **Why det(A·B) = det A · det B, in one picture.** Stand at the empty corner of the n-cube. A *step* along axis j moves a
  face to the next one up by adding axis j, with a sign that keeps track of handedness (`cornerStep`). Two rules hold:
  the same step twice gives nothing (a flat box has no volume), and two steps in the other order give the opposite sign
  (`AlternatingSteps`). A row of a table is a mixed step, so much of each axis (`mixedStep`). Take the n rows of A one
  after another. Only n axes exist, so every surviving walk uses each axis once and ends on the full corner, and the total
  that arrives is the determinant (`walk_eq_det`). Now let the axes themselves be the rows of B: mixed steps obey the same
  two rules, so the same sentence holds with A's rows walked along B's. Walking A's rows along B's rows is walking the
  rows of A·B along the plain axes, and the volume that arrives is counted in two ways: det(A·B) and det A · det B.

  No permutations are listed and no case is split on the size: the one induction is "peel off the first axis", which is
  the expansion along the first column that defines `det`.

  Known: the multiplicativity of the determinant (Cauchy, Binet 1812), by the exterior product (Grassmann 1844). Mathlib:
  `Matrix.det_mul`. Ours: reading det(1 + k·A) as a slope on dial k, and this choice-free proof on the corners of the cube.
  First proved here with Mathlib (`LinearAlgebraMA.det_one_add_smul_wmadd` in lean-library-mathlib).
-/
import FusedAlgebra.Foundations.Lean_9_2_5_4_4__SeriesProduct
import FusedAlgebra.Topics.Lean_7_1_2__LinearAlgebra

namespace LinearAlgebraCirc.SquareTables

open CircleOp CircleOp.E Lean.Grind Moves.Limits.SeriesProduct

variable {R : Type} [CommRing R] {S : Type}

/-! ## 1. Tables and their signed volume -/

/-- A table of numbers, row then column. An n × n table is one read at rows and columns below n. -/
abbrev Table (R : Type) := Nat → Nat → R

/-- The table left when row i and the first column are struck out. -/
def strikeOut (i : Nat) (M : Table R) : Table R := fun r c => M (if r < i then r else r + 1) (c + 1)

/-- **The determinant**: the signed volume of the box whose edges are the rows.
    Plain words: how much space the box takes up, with a minus sign if its edges are in left-handed order.
    Formal: expansion along the first column, det M = Σ_{i<n} (−1)^i · M i 0 · det (M with row i and column 0 struck out). -/
def det : Nat → Table R → R
  | 0, _ => 1
  | n + 1, M => rsum (fun i => (-1) ^ i * M i 0 * det n (strikeOut i M)) (n + 1)

/-- The product of two n × n tables. -/
def mulTable (n : Nat) (A B : Table R) : Table R := fun i j => rsum (fun l => A i l * B l j) n

/-- The slope of a table on dial k: 1 + k·A, with 1 on the diagonal. -/
def slopeTable (k : R) (A : Table R) : Table R := fun i j => (if i = j then 1 else 0) + k * A i j

/-- The operation on n × n tables: A ∘ₖ B = A + B + k·(A·B), page 0.1's with k times the product for its cross term. Tables add
    entry by entry. -/
def circTable (n : Nat) (k : R) : Table R → Table R → Table R :=
  @composeWithCrossTerm (Table R) ⟨fun A B i j => A i j + B i j⟩ fun A B i j => k * mulTable n A B i j

/-- The determinant reads only the n × n block. -/
theorem det_congr : ∀ (n : Nat) {M N : Table R}, (∀ i j, i < n → j < n → M i j = N i j) → det n M = det n N
  | 0, _, _, _ => rfl
  | n + 1, M, N, h => rsum_congr _ fun i hi => by
      rw [h i 0 hi (Nat.succ_pos n), det_congr n (M := strikeOut i M) (N := strikeOut i N) fun r c hr hc => ?_]
      show M _ _ = N _ _
      refine h _ _ ?_ (Nat.succ_lt_succ hc)
      by_cases hri : r < i
      · rw [ite_eq_left hri]; exact Nat.lt_succ_of_lt hr
      · rw [ite_eq_right hri]; exact Nat.succ_lt_succ hr

/-! ## 2. Steps along the axes -/

/-- **Alternating steps**: moves on the values at the points of S that add, scale, give nothing when repeated, and change
    sign when two are swapped.
    Plain words: steps along the edges of a box; going the same way twice sweeps out nothing, and swapping two directions
    turns the box inside out.
    Formal: a family of R-linear operators X₀, X₁, … on S → R with Xᵢ² = 0 and XᵢXⱼ = −XⱼXᵢ.
    Standard terms: exterior multiplication by basis vectors (algebra); wedge with a one-form (geometry); fermionic
    creation operators (physics). -/
structure AlternatingSteps (R S : Type) [CommRing R] where
  /-- **step**: the move along axis j.
      Plain words: push every value one edge along direction j.
      Formal: the operator X_j on functions S → R. -/
  step : Nat → (S → R) → S → R
  step_add : ∀ i f g, step i (fun s => f s + g s) = fun s => step i f s + step i g s
  step_mul : ∀ i (c : R) f, step i (fun s => c * f s) = fun s => c * step i f s
  step_twice : ∀ i f, step i (step i f) = fun _ => 0
  step_swap : ∀ i j f, step i (step j f) = fun s => -step j (step i f) s

namespace AlternatingSteps

variable (X : AlternatingSteps R S)

/-- The same steps with the first axis put aside. -/
def rest : AlternatingSteps R S where
  step j := X.step (j + 1)
  step_add j := X.step_add (j + 1)
  step_mul j := X.step_mul (j + 1)
  step_twice j := X.step_twice (j + 1)
  step_swap i j := X.step_swap (i + 1) (j + 1)

theorem step_zero (i : Nat) : X.step i (fun _ => 0) = fun _ => 0 := by
  have h := X.step_mul i 0 (fun _ => 0)
  rw [show (fun _ : S => (0 : R) * 0) = fun _ => 0 from funext fun _ => by constructive_ring] at h
  rw [h]; funext s; constructive_ring

theorem step_rsum (i : Nat) (g : Nat → S → R) : ∀ n,
    X.step i (fun s => rsum (fun j => g j s) n) = fun s => rsum (fun j => X.step i (g j) s) n
  | 0 => X.step_zero i
  | n + 1 => by simp only [rsum]; rw [X.step_add, step_rsum i g n]

/-- **A mixed step**: u 0 of axis 0, u 1 of axis 1, and so on, n axes in all. A row of a table read as a direction. -/
def mixedStep (n : Nat) (u : Nat → R) (f : S → R) : S → R := fun s => rsum (fun j => u j * X.step j f s) n

theorem mixedStep_succ (n : Nat) (u : Nat → R) (f : S → R) :
    X.mixedStep (n + 1) u f = fun s => u 0 * X.step 0 f s + X.rest.mixedStep n (fun j => u (j + 1)) f s :=
  funext fun s => rsum_shift (fun j => u j * X.step j f s) n

theorem mixedStep_add (n : Nat) (u : Nat → R) (f g : S → R) :
    X.mixedStep n u (fun s => f s + g s) = fun s => X.mixedStep n u f s + X.mixedStep n u g s := by
  funext s; unfold mixedStep; rw [← rsum_add]
  exact rsum_congr n fun j _ => by rw [X.step_add]; dsimp only; constructive_ring

theorem mixedStep_mul (n : Nat) (u : Nat → R) (c : R) (f : S → R) :
    X.mixedStep n u (fun s => c * f s) = fun s => c * X.mixedStep n u f s := by
  funext s; unfold mixedStep; rw [← rsum_mul]
  exact rsum_congr n fun j _ => by rw [X.step_mul]; dsimp only; constructive_ring

theorem mixedStep_zero (n : Nat) (u : Nat → R) : X.mixedStep n u (fun _ => 0) = fun _ => 0 := by
  funext s; unfold mixedStep
  rw [rsum_congr (g := fun _ => 0) n fun j _ => by rw [X.step_zero]; dsimp only; constructive_ring, rsum_zero]

theorem mixedStep_rsum (n : Nat) (u : Nat → R) (g : Nat → S → R) : ∀ m,
    X.mixedStep n u (fun s => rsum (fun i => g i s) m) = fun s => rsum (fun i => X.mixedStep n u (g i) s) m
  | 0 => X.mixedStep_zero n u
  | m + 1 => by simp only [rsum]; rw [X.mixedStep_add, mixedStep_rsum n u g m]

/-- The first axis and a mixed step of the other axes swap with a sign. -/
theorem step_zero_mixedStep_rest (n : Nat) (u : Nat → R) (f : S → R) :
    X.step 0 (X.rest.mixedStep n u f) = fun s => -X.rest.mixedStep n u (X.step 0 f) s := by
  unfold mixedStep
  rw [X.step_rsum 0 (fun j s => u j * X.rest.step j f s)]
  funext s
  rw [show ∀ t : R, -t = (-1) * t from fun t => by constructive_ring, ← rsum_mul]
  refine rsum_congr n fun j _ => ?_
  rw [X.step_mul]
  show u j * X.step 0 (X.step (j + 1) f) s = -1 * (u j * X.step (j + 1) (X.step 0 f) s)
  rw [X.step_swap 0 (j + 1)]; dsimp only; constructive_ring

/-! ## 3. Mixed steps obey the same two rules -/

/-- The same mixed step twice gives nothing. Shape: a box with two equal edges is flat. -/
theorem mixedStep_twice : ∀ (n : Nat) (X : AlternatingSteps R S) (u : Nat → R) (f : S → R),
    X.mixedStep n u (X.mixedStep n u f) = fun _ => 0
  | 0, _, _, _ => rfl
  | n + 1, X, u, f => by
    rw [X.mixedStep_succ n u f, X.mixedStep_add, X.mixedStep_mul]
    simp only [X.mixedStep_succ]
    rw [X.step_twice, X.step_zero_mixedStep_rest, mixedStep_twice n X.rest]
    funext s; dsimp only; constructive_ring

/-- Two mixed steps swap with a sign: apply the rule above to their sum. Shape: turn the box over. -/
theorem mixedStep_swap (n : Nat) (u v : Nat → R) (f : S → R) :
    X.mixedStep n u (X.mixedStep n v f) = fun s => -X.mixedStep n v (X.mixedStep n u f) s := by
  have add_row : ∀ g, X.mixedStep n (fun j => u j + v j) g = fun s => X.mixedStep n u g s + X.mixedStep n v g s := by
    intro g; funext s; unfold mixedStep; rw [← rsum_add]
    exact rsum_congr n fun j _ => by dsimp only; constructive_ring
  have h := mixedStep_twice n X (fun j => u j + v j) f
  rw [add_row f, X.mixedStep_add, add_row, add_row, mixedStep_twice n X u, mixedStep_twice n X v] at h
  funext s
  have hs := congrFun h s
  dsimp only at hs
  calc X.mixedStep n u (X.mixedStep n v f) s
      = ((0 + X.mixedStep n v (X.mixedStep n u f) s) + (X.mixedStep n u (X.mixedStep n v f) s + 0))
          - X.mixedStep n v (X.mixedStep n u f) s := by constructive_ring
    _ = -X.mixedStep n v (X.mixedStep n u f) s := by rw [hs]; constructive_ring

/-- **The rows of a table as axes**: step l is the mixed step along row l of B. -/
def alongRows (n : Nat) (B : Table R) : AlternatingSteps R S where
  step l := X.mixedStep n (B l)
  step_add l := X.mixedStep_add n (B l)
  step_mul l := X.mixedStep_mul n (B l)
  step_twice l := mixedStep_twice n X (B l)
  step_swap i j := X.mixedStep_swap n (B i) (B j)

/-- A mixed step along B's rows is a plain mixed step, by the row of the product. -/
theorem mixedStep_alongRows (n m : Nat) (B : Table R) (a : Nat → R) (f : S → R) :
    (X.alongRows n B).mixedStep m a f = X.mixedStep n (fun j => rsum (fun l => a l * B l j) m) f := by
  funext s
  show rsum (fun l => a l * rsum (fun j => B l j * X.step j f s) n) m = rsum (fun j => _ * X.step j f s) n
  rw [rsum_congr (g := fun l => rsum (fun j => a l * B l j * X.step j f s) n) m fun l _ => by
      rw [← rsum_mul]; exact rsum_congr n fun j _ => by constructive_ring, rsum_swap]
  exact rsum_congr n fun j _ => rsum_mul_right _ _ _

/-! ## 4. Walking along the rows -/

/-- Take the first m rows of M as mixed steps, one after another (row 0 last). -/
def walk (n : Nat) (M : Table R) : Nat → (S → R) → S → R
  | 0, f => f
  | m + 1, f => X.mixedStep n (M 0) (walk n (fun r => M (r + 1)) m f)

/-- Take each axis once: X₀(X₁(… X_{n−1} f)). -/
def eachAxisOnce (step : Nat → (S → R) → S → R) : Nat → (S → R) → S → R
  | 0, f => f
  | n + 1, f => step 0 (eachAxisOnce (fun j => step (j + 1)) n f)

/-- **Peel off the first axis**: either no row uses axis 0, or exactly one row i does, and moving that step to the front
    passes i others and picks up (−1)^i. -/
theorem walk_succ (n : Nat) (f : S → R) : ∀ (m : Nat) (M : Table R),
    X.walk (n + 1) M m f = fun s => X.rest.walk n (fun r c => M r (c + 1)) m f s +
      rsum (fun i => (-1) ^ i * M i 0 * X.step 0 (X.rest.walk n (strikeOut i M) (m - 1) f) s) m
  | 0, M => by funext s; show f s = f s + 0; constructive_ring
  | m + 1, M => by
    have ih := walk_succ n f m (fun r => M (r + 1))
    show X.mixedStep (n + 1) (M 0) (X.walk (n + 1) (fun r => M (r + 1)) m f) = _
    rw [ih, X.mixedStep_succ, X.step_add, X.rest.mixedStep_add,
      X.step_rsum 0 (fun i s => (-1) ^ i * M (i + 1) 0 *
        X.step 0 (X.rest.walk n (strikeOut i fun r => M (r + 1)) (m - 1) f) s),
      X.rest.mixedStep_rsum n _ (fun i s => (-1) ^ i * M (i + 1) 0 *
        X.step 0 (X.rest.walk n (strikeOut i fun r => M (r + 1)) (m - 1) f) s)]
    funext s
    -- the first axis twice gives nothing
    have h0 : rsum (fun i => X.step 0 (fun s => (-1) ^ i * M (i + 1) 0 *
        X.step 0 (X.rest.walk n (strikeOut i fun r => M (r + 1)) (m - 1) f) s) s) m = 0 := by
      rw [rsum_congr (g := fun _ => 0) m fun i _ => by rw [X.step_mul, X.step_twice]; dsimp only; constructive_ring, rsum_zero]
    -- row 0, which misses axis 0, slides past the step along axis 0
    have h1 : rsum (fun i => X.rest.mixedStep n (fun j => M 0 (j + 1)) (fun s => (-1) ^ i * M (i + 1) 0 *
        X.step 0 (X.rest.walk n (strikeOut i fun r => M (r + 1)) (m - 1) f) s) s) m =
        rsum (fun i => (-1) ^ (i + 1) * M (i + 1) 0 * X.step 0 (X.rest.walk n (strikeOut (i + 1) M) m f) s) m := by
      refine rsum_congr m fun i hi => ?_
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)).symm⟩
      have hw : X.rest.walk n (strikeOut (i + 1) M) (m' + 1) f =
          X.rest.mixedStep n (fun j => M 0 (j + 1)) (X.rest.walk n (strikeOut i fun r => M (r + 1)) m' f) := by
        show X.rest.mixedStep n (strikeOut (i + 1) M 0) (X.rest.walk n (fun r => strikeOut (i + 1) M (r + 1)) m' f) = _
        congr 1
        congr 1
        funext r c
        show M (if r + 1 < i + 1 then r + 1 else r + 1 + 1) (c + 1) = M ((if r < i then r else r + 1) + 1) (c + 1)
        by_cases hri : r < i
        · rw [ite_eq_left hri, ite_eq_left (Nat.succ_lt_succ hri)]
        · rw [ite_eq_right hri, ite_eq_right fun h => hri (Nat.lt_of_succ_lt_succ h)]
      rw [hw, X.step_zero_mixedStep_rest, X.rest.mixedStep_mul, Nat.add_sub_cancel, Semiring.pow_succ]
      dsimp only; constructive_ring
    dsimp only
    rw [h0, h1, rsum_shift]
    show M 0 0 * (X.step 0 (X.rest.walk n (fun r c => M (r + 1) (c + 1)) m f) s + 0) + (_ + _) =
      _ + ((-1) ^ 0 * M 0 0 * X.step 0 (X.rest.walk n (fun r c => M (r + 1) (c + 1)) m f) s + _)
    rw [Semiring.pow_zero]
    show _ + (X.rest.walk n (fun r c => M r (c + 1)) (m + 1) f s + _) = _
    constructive_ring

/-- **More rows than axes arrive nowhere**: n + 1 rows on n axes give 0. Shape: a box of n + 1 edges laid flat in n
    directions has no volume. Also called the pigeonhole step. -/
theorem walk_too_many : ∀ (n : Nat) (X : AlternatingSteps R S) (M : Table R) (f : S → R),
    X.walk n M (n + 1) f = fun _ => 0
  | 0, _, _, _ => rfl
  | n + 1, X, M, f => by
    rw [X.walk_succ]
    funext s
    have h : X.rest.walk n (fun r c => M r (c + 1)) (n + 1 + 1) f = fun _ => 0 := by
      show X.rest.mixedStep n _ (X.rest.walk n _ (n + 1) f) = _
      rw [walk_too_many n X.rest, X.rest.mixedStep_zero]
    rw [h, Nat.add_sub_cancel, rsum_congr (g := fun _ => 0) (n + 1 + 1) fun i _ => by
      rw [walk_too_many n X.rest, X.step_zero]; dsimp only; constructive_ring, rsum_zero]
    dsimp only; constructive_ring

/-- **What arrives is the determinant**: n rows on n axes give det M times "each axis once". -/
theorem walk_eq_det : ∀ (n : Nat) (X : AlternatingSteps R S) (M : Table R) (f : S → R),
    X.walk n M n f = fun s => det n M * eachAxisOnce X.step n f s
  | 0, _, _, _ => by funext s; show _ = 1 * _; rw [Semiring.one_mul]; rfl
  | n + 1, X, M, f => by
    rw [X.walk_succ, walk_too_many n X.rest]
    funext s
    rw [det, ← rsum_mul_right, Nat.add_sub_cancel]
    rw [show ∀ t : R, 0 + t = t from fun t => by constructive_ring]
    refine rsum_congr (n + 1) fun i _ => ?_
    rw [walk_eq_det n X.rest, X.step_mul]
    show _ = (-1) ^ i * M i 0 * det n (strikeOut i M) * X.step 0 (eachAxisOnce (fun j => X.step (j + 1)) n f) s
    dsimp only; constructive_ring

/-- Walking A's rows along B's rows is walking the rows of A·B. -/
theorem walk_alongRows (n l : Nat) (B : Table R) (f : S → R) : ∀ (m : Nat) (A : Table R),
    (X.alongRows n B).walk l A m f = X.walk n (mulTable l A B) m f
  | 0, _ => rfl
  | m + 1, A => by
    show (X.alongRows n B).mixedStep l (A 0) ((X.alongRows n B).walk l (fun r => A (r + 1)) m f) = _
    rw [walk_alongRows n l B f m, X.mixedStep_alongRows]; rfl

/-- B's rows, each once, are the walk along B. -/
theorem eachAxisOnce_alongRows (n : Nat) (f : S → R) : ∀ (m : Nat) (B : Table R),
    eachAxisOnce (X.alongRows n B).step m f = X.walk n B m f
  | 0, _ => rfl
  | m + 1, B => by
    show X.mixedStep n (B 0) (eachAxisOnce (X.alongRows n fun r => B (r + 1)).step m f) = _
    rw [eachAxisOnce_alongRows n f m]; rfl

end AlternatingSteps

/-! ## 5. The corners of the cube carry such steps -/

/-- **A step on the corners**: a corner of the cube is a list of yes and no, one per axis. The step along axis j moves the
    value at a corner without axis j to the corner with it, with a minus sign for every axis before j already in use.
    Shape: walk up one edge of the cube; the sign is the handedness of the box swept so far. -/
def cornerStep : Nat → (List Bool → R) → List Bool → R
  | _, _, [] => 0
  | 0, _, false :: _ => 0
  | 0, f, true :: l => f (false :: l)
  | j + 1, f, false :: l => cornerStep j (fun m => f (false :: m)) l
  | j + 1, f, true :: l => -cornerStep j (fun m => f (true :: m)) l

theorem cornerStep_add : ∀ (j : Nat) (f g : List Bool → R),
    cornerStep j (fun s => f s + g s) = fun s => cornerStep j f s + cornerStep j g s := by
  intro j; induction j with
  | zero => intro f g; funext l; match l with
    | [] => simp only [cornerStep]; constructive_ring
    | false :: _ => simp only [cornerStep]; constructive_ring
    | true :: _ => simp only [cornerStep]
  | succ j ih => intro f g; funext l; match l with
    | [] => simp only [cornerStep]; constructive_ring
    | false :: l => simp only [cornerStep]; rw [ih]
    | true :: l => simp only [cornerStep]; rw [ih]; dsimp only; constructive_ring

theorem cornerStep_mul : ∀ (j : Nat) (c : R) (f : List Bool → R),
    cornerStep j (fun s => c * f s) = fun s => c * cornerStep j f s := by
  intro j; induction j with
  | zero => intro c f; funext l; match l with
    | [] => simp only [cornerStep]; constructive_ring
    | false :: _ => simp only [cornerStep]; constructive_ring
    | true :: _ => simp only [cornerStep]
  | succ j ih => intro c f; funext l; match l with
    | [] => simp only [cornerStep]; constructive_ring
    | false :: l => simp only [cornerStep]; rw [ih]
    | true :: l => simp only [cornerStep]; rw [ih]; dsimp only; constructive_ring

theorem cornerStep_zero (j : Nat) : cornerStep j (fun _ => (0 : R)) = fun _ => 0 := by
  have h := cornerStep_mul j (0 : R) (fun _ => 0)
  rw [show (fun _ : List Bool => (0 : R) * 0) = fun _ => 0 from funext fun _ => by constructive_ring] at h
  rw [h]; funext s; constructive_ring

theorem cornerStep_neg (j : Nat) (f : List Bool → R) : cornerStep j (fun s => -f s) = fun s => -cornerStep j f s := by
  have h := cornerStep_mul j (-1 : R) f
  rw [show (fun s => -1 * f s) = fun s => -f s from funext fun _ => by constructive_ring] at h
  rw [h]; funext s; constructive_ring

theorem cornerStep_twice : ∀ (j : Nat) (f : List Bool → R), cornerStep j (cornerStep j f) = fun _ => 0 := by
  intro j; induction j with
  | zero => intro f; funext l; match l with
    | [] => rfl
    | false :: _ => rfl
    | true :: _ => rfl
  | succ j ih => intro f; funext l; match l with
    | [] => rfl
    | false :: l => exact congrFun (ih fun m => f (false :: m)) l
    | true :: l =>
      show -cornerStep j (fun m => -cornerStep j (fun m => f (true :: m)) m) l = 0
      rw [cornerStep_neg, ih]; dsimp only; constructive_ring

theorem cornerStep_swap : ∀ (i j : Nat) (f : List Bool → R),
    cornerStep i (cornerStep j f) = fun s => -cornerStep j (cornerStep i f) s := by
  intro i; induction i with
  | zero => intro j f; funext l; match j, l with
    | 0, [] => show (0 : R) = -0; constructive_ring
    | 0, false :: _ => show (0 : R) = -0; constructive_ring
    | 0, true :: _ => show (0 : R) = -0; constructive_ring
    | _ + 1, [] => show (0 : R) = -0; constructive_ring
    | j + 1, false :: l =>
      show (0 : R) = -cornerStep j (fun _ => 0) l
      rw [cornerStep_zero]; dsimp only; constructive_ring
    | j + 1, true :: l =>
      show cornerStep j (fun m => f (false :: m)) l = - -cornerStep j (fun m => f (false :: m)) l
      constructive_ring
  | succ i ih => intro j f; funext l; match j, l with
    | 0, [] => show (0 : R) = -0; constructive_ring
    | 0, false :: l =>
      show cornerStep i (fun _ => 0) l = -(0 : R)
      rw [cornerStep_zero]; dsimp only; constructive_ring
    | 0, true :: l => rfl
    | _ + 1, [] => show (0 : R) = -0; constructive_ring
    | j + 1, false :: l => exact congrFun (ih j fun m => f (false :: m)) l
    | j + 1, true :: l =>
      show -cornerStep i (fun m => -cornerStep j (fun m => f (true :: m)) m) l =
        - -cornerStep j (fun m => -cornerStep i (fun m => f (true :: m)) m) l
      rw [cornerStep_neg, cornerStep_neg, ih]

/-- The corners of the cube with their steps. -/
def corners (R : Type) [CommRing R] : AlternatingSteps R (List Bool) where
  step := cornerStep
  step_add := cornerStep_add
  step_mul := cornerStep_mul
  step_twice := cornerStep_twice
  step_swap := cornerStep_swap

/-- All the weight on the empty corner. -/
def atEmptyCorner : List Bool → R := fun l => if l.all (fun b => !b) then 1 else 0

/-- Steps that leave the first axis alone act on the face where it is off. -/
theorem eachAxisOnce_on_face : ∀ (n : Nat) (step step' : Nat → (List Bool → R) → List Bool → R) (f : List Bool → R) (l : List Bool),
    (∀ j f l, step j f (false :: l) = step' j (fun m => f (false :: m)) l) →
    AlternatingSteps.eachAxisOnce step n f (false :: l) = AlternatingSteps.eachAxisOnce step' n (fun m => f (false :: m)) l
  | 0, _, _, _, _, _ => rfl
  | n + 1, step, step', f, l, h => by
    show step 0 _ (false :: l) = step' 0 _ l
    rw [h]; congr 1; funext m
    exact eachAxisOnce_on_face n _ _ f m fun j f l => h (j + 1) f l

/-- **Each axis once goes from the empty corner to the full corner**, carrying 1. Shape: the long diagonal of the cube. -/
theorem eachAxisOnce_full_corner : ∀ n : Nat,
    AlternatingSteps.eachAxisOnce (corners R).step n atEmptyCorner (List.replicate n true) = 1
  | 0 => rfl
  | n + 1 => by
    show AlternatingSteps.eachAxisOnce (fun j => cornerStep (j + 1)) n atEmptyCorner (false :: List.replicate n true) = 1
    rw [eachAxisOnce_on_face n _ cornerStep _ _ fun _ _ _ => rfl]
    exact eachAxisOnce_full_corner n

/-! ## 6. Volumes multiply, and so do slopes -/

/-- **Volumes multiply**: det(A·B) = det A · det B for n × n tables over any commutative ring.
    Plain words: do one stretch after another and the volumes multiply.
    Formal: multiplicativity of the determinant (Mathlib `Matrix.det_mul`), with `det` the first-column expansion.
    Shape: walk A's rows along B's rows from the empty corner of the cube to the full one, and read the weight that
    arrives in two ways. -/
theorem det_mulTable (n : Nat) (A B : Table R) : det n (mulTable n A B) = det n A * det n B := by
  have h2 := congrFun (((corners R).alongRows n B).walk_eq_det n A atEmptyCorner) (List.replicate n true)
  rw [(corners R).walk_alongRows, (corners R).eachAxisOnce_alongRows, (corners R).walk_eq_det n (mulTable n A B),
    (corners R).walk_eq_det n B] at h2
  dsimp only at h2
  rw [eachAxisOnce_full_corner, Semiring.mul_one, Semiring.mul_one] at h2
  exact h2

/-- **The lift for tables**: 1 + k·(A ∘ₖ B) = (1 + k·A)·(1 + k·B), entry by entry in the n × n block. -/
theorem slopeTable_circTable (n : Nat) (k : R) (A B : Table R) (i j : Nat) (hi : i < n) (hj : j < n) :
    slopeTable k (circTable n k A B) i j = mulTable n (slopeTable k A) (slopeTable k B) i j := by
  have pick : ∀ g : Nat → R, rsum (fun l => (if i = l then g l else 0)) n = g i := fun g => by
    rw [rsum_congr (g := fun l => if i = l then g i else 0) n fun l _ => by
      by_cases h : i = l
      · rw [ite_eq_left h, ite_eq_left h, h]
      · rw [ite_eq_right h, ite_eq_right h], rsum_single, ite_eq_left hi]
  have pick' : ∀ g : Nat → R, rsum (fun l => (if j = l then g l else 0)) n = g j := fun g => by
    rw [rsum_congr (g := fun l => if j = l then g j else 0) n fun l _ => by
      by_cases h : j = l
      · rw [ite_eq_left h, ite_eq_left h, h]
      · rw [ite_eq_right h, ite_eq_right h], rsum_single, ite_eq_left hj]
  have e : mulTable n (slopeTable k A) (slopeTable k B) i j =
      rsum (fun l => (if i = l then (if l = j then 1 else 0) + k * B l j else 0)) n +
        (rsum (fun l => (if j = l then k * A i l else 0)) n + k * k * mulTable n A B i j) := by
    show rsum _ n = _ + (_ + k * k * rsum _ n)
    rw [← rsum_mul, ← rsum_add, ← rsum_add]
    refine rsum_congr n fun l _ => ?_
    show ((if i = l then 1 else 0) + k * A i l) * ((if l = j then 1 else 0) + k * B l j) = _
    by_cases h1 : i = l
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : l = j
      · rw [ite_eq_left h2, ite_eq_left h2.symm]; constructive_ring
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.symm]; constructive_ring
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : l = j
      · rw [ite_eq_left h2, ite_eq_left h2.symm]; constructive_ring
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.symm]; constructive_ring
  rw [e, pick (fun l => (if l = j then 1 else 0) + k * B l j), pick' (fun l => k * A i l)]
  show _ + k * (A i j + B i j + k * mulTable n A B i j) = _
  constructive_ring

/-- **The determinant of a slope is a slope**: det(1 + k·(A ∘ₖ B)) = det(1 + k·A)·det(1 + k·B), for tables of any size.
    Plain words: composing two tables multiplies the volumes of their slopes.
    Formal: for n × n tables over a commutative ring and any dial k.
    Shape: the box spanned by the rows of 1 + k·A, stretched by 1 + k·B. (Mathlib copy: `det_one_add_smul_wmadd`.) -/
theorem det_slopeTable_circTable (n : Nat) (k : R) (A B : Table R) :
    det n (slopeTable k (circTable n k A B)) = det n (slopeTable k A) * det n (slopeTable k B) := by
  rw [← det_mulTable]; exact det_congr n fun i j hi hj => slopeTable_circTable n k A B i j hi hj

/-- **Tables compose, their volumes compose**: the shifted determinant det(1 + A) − 1 carries the operation on tables to
    the operation on numbers, at any size. -/
theorem shifted_det_circTable (n : Nat) (A B : Table R) :
    det n (slopeTable 1 (circTable n 1 A B)) - 1 = circ (det n (slopeTable 1 A) - 1) (det n (slopeTable 1 B) - 1) := by
  rw [det_slopeTable_circTable]; unfold circ; constructive_ring

/-- The written-out 2 × 2 and 3 × 3 determinants of the page's first file are this one at n = 2 and n = 3. -/
theorem det_two (M : Table R) : det 2 M = TwoByTwoMatrix.determinant ⟨M 0 0, M 0 1, M 1 0, M 1 1⟩ := by
  simp only [det, rsum, strikeOut, TwoByTwoMatrix.determinant, Semiring.pow_zero, Semiring.pow_succ, Nat.lt_irrefl, if_false,
    Nat.not_lt_zero, Nat.zero_lt_succ, if_true]
  constructive_ring

theorem det_three (M : Table R) : det 3 M =
    M3.det ⟨M 0 0, M 0 1, M 0 2, M 1 0, M 1 1, M 1 2, M 2 0, M 2 1, M 2 2⟩ := by
  simp only [det, rsum, strikeOut, M3.det, Semiring.pow_zero, Semiring.pow_succ, Nat.lt_irrefl, if_false,
    Nat.not_lt_zero, Nat.zero_lt_succ, if_true, Nat.succ_lt_succ_iff]
  constructive_ring

end LinearAlgebraCirc.SquareTables
