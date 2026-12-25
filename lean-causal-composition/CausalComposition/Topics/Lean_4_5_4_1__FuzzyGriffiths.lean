/-
  FuzzyGriffiths: Griffiths' first inequality for the four-copy fuzzy-cut site, in integers (tree 4.5.4.1)
  =======================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`); whole numbers (`Nat`) and integers (`Int`), no fractions or real
  numbers. Page: topics/4__gravity/4_5_4__holographic-entropy-cube/4_5_4_1__fuzzy-monogamy/README.md.
  Builds on `Lean_4_5_4__FuzzyFrame.lean` (page 4.5.4, part 2) and uses its definitions (`dot`, `oddFrame`,
  `signs`, `alpha`, `monomial`, `moment`) unchanged.

  In plain words. Four copies of the Ising model sit at every vertex, so a vertex carries one of the 16 sign
  vectors σ ∈ {±1}⁴. Rotating to the odd frame v₁..v₄ gives whole-number coordinates αᵢ(σ) = vᵢ·σ / 2 in
  {−2,…,2}, and the four-copy coupling σ·σ' becomes Σᵢ αᵢ(σ) αᵢ(σ'). The 16 rotated points are the 8 sign
  vectors with α₁α₂α₃α₄ = +1 and the 8 points ±2eᵢ. Every moment of that point set is ≥ 0, so any sum over
  configurations of edge couplings is ≥ 0, and flipping the fourth pinned terminal can only lower it.

  1. **Every moment is nonnegative, for all exponents** (`moment_nonneg_all_exponents`). FuzzyFrame checked
     exponents up to 3 by computation (`FuzzyFrame.moments_nonneg`); this proves every exponent.
  2. **Griffiths' first inequality, polynomial form** (`griffiths_sum_nonneg`, plain form
     `griffiths_first_inequality`). On any multigraph of N interior vertices, Σ_configurations
     (Π_v Πᵢ αᵢ(σ_v)^{m_{v,i}}) · Π_{edges (u,w)} σ_u·σ_w ≥ 0: each edge factor splits into four monomials
     (`Q_cons`), and with no edges left the sum is a product of single-site moments (`sumConfigs_vprod`).
     Known math: Ginibre 1970 for single-site measures with nonnegative moments; proved here for this site.
  3. **Pinned terminals** (`pinned_terminals`). Terminals at v₁, v₂, v₃ and ±v₄: the +v₄ sum is ≥ 0, the −v₄ sum
     is (−1)^d times it (d = edges at terminal 4), so the +v₄ sum is at least the −v₄ sum.

  How it plugs into the fuzzy-monogamy proof. Expanding each Boltzmann factor exp(K_e σ_u·σ_w) as a power series
  writes Z(+v₄) − Z(−v₄) as Σ_n Π_e K_e^{n_e}/n_e! · [W_n(+v₄) − W_n(−v₄)], each bracket ≥ 0 by item 3. That
  series step is the one part left outside Lean (an assumption, not derived here).

  Conventions. Vertices are natural numbers; a configuration is a function `Nat → List Int`, summed over the
  vertices v < N only. Edges are a list, so repeats (multigraphs) and loops are allowed; endpoints must be < N.
  Coordinates and exponents are indexed 0..3 (the text's 1..4); terminal 4 is index 3. Terminal–terminal edges are
  left out of item 3: they contribute vᵢ·vⱼ = 0 for i ≠ j (`FuzzyFrame.oddFrame_orthogonal`).

  Moves used: none from the move set; `OrderedFieldFacts.one_pow` from the shared field facts. No new moves or fields. Candidate
  move noted on the page: "split an edge coupling into coordinate monomials" (use count 1).
-/

import FusedAlgebra.Lean_0_1__Base
import CausalComposition.Topics.Lean_4_5_4__FuzzyFrame
import FusedAlgebra.Topics.Lean_5_2_3__LeeYang
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves

open CircleOp FuzzyFrame

namespace FuzzyGriffiths

/-! ## Coordinates, exponent vectors and monomials -/

/-- The frame vector vᵢ for i = 0,1,2,3 (the text's v₁..v₄). -/
def frameVec : Fin 4 → List Int
  | 0 => [1,1,1,-1]
  | 1 => [1,1,-1,1]
  | 2 => [1,-1,1,1]
  | 3 => [-1,1,1,1]

/-- One rotated coordinate αᵢ(σ). -/
def coord (s : List Int) (i : Fin 4) : Int := dot (frameVec i) s / 2

theorem alpha_eq_coords (s : List Int) :
    alpha s = [coord s 0, coord s 1, coord s 2, coord s 3] := rfl

/-- An exponent vector (n₁, n₂, n₃, n₄), indexed 0..3. -/
abbrev Exps := Fin 4 → Nat

/-- The monomial Πᵢ αᵢ(σ)^{nᵢ}. -/
def mono (s : List Int) (n : Exps) : Int :=
  coord s 0 ^ n 0 * coord s 1 ^ n 1 * coord s 2 ^ n 2 * coord s 3 ^ n 3

/-- Raise exponent i by one. -/
def bump (n : Exps) (i : Fin 4) : Exps := fun j => if j = i then n j + 1 else n j

theorem mono_bump (s : List Int) (n : Exps) (i : Fin 4) :
    mono s (bump n i) = mono s n * coord s i := by
  match i with
  | 0 => simp [mono, bump, Int.pow_succ]; constructive_ring
  | 1 => simp [mono, bump, Int.pow_succ]; constructive_ring
  | 2 => simp [mono, bump, Int.pow_succ]; constructive_ring
  | 3 => simp [mono, bump, Int.pow_succ]; constructive_ring

/-! ## Finite sums and products -/

/-- Sum of `f` over a list (right fold, easier to reason with than `foldl`). -/
def lsum {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + lsum l f

/-- `lsum` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem lsum_eq_aggregate {α : Type} (f : α → Int) (l : List α) : lsum l f = (CircleOp.chain 0 (l.map f)).aggregate :=
  Moves.list_sum_eq_aggregate (fun l => lsum l f) _ rfl (fun _ _ => rfl) l

theorem lsum_add {α : Type} (l : List α) (f g : α → Int) :
    lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  simp only [lsum_eq_aggregate]; exact Moves.aggregate_zero_map_add l f g

theorem lsum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    lsum l (fun a => c * f a) = c * lsum l f := by
  simp only [lsum_eq_aggregate]; exact (Moves.aggregate_map_rescale (Int.zero_mul c) l f).symm

theorem lsum_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    lsum l (fun a => f a * c) = lsum l f * c := by
  rw [Int.mul_comm, ← lsum_mul_left]; exact congrArg (lsum l) (funext fun a => Int.mul_comm _ _)

theorem lsum_congr {α : Type} (l : List α) (f g : α → Int) (h : ∀ a ∈ l, f a = g a) :
    lsum l f = lsum l g := by
  rw [lsum_eq_aggregate, lsum_eq_aggregate]; exact Moves.aggregate_map_congr 0 h

theorem lsum_map {α β : Type} (l : List β) (f : β → α) (g : α → Int) :
    lsum (l.map f) g = lsum l (fun b => g (f b)) := by
  rw [lsum_eq_aggregate, lsum_eq_aggregate, List.map_map]; rfl

theorem foldl_add_map {α : Type} (l : List α) (f : α → Int) (c : Int) :
    (l.map f).foldl (· + ·) c = c + lsum l f := by
  induction l generalizing c with
  | nil => simp [lsum]
  | cons a l ih => simp only [List.map, List.foldl, ih, lsum]; constructive_linarith

/-- Product of `f v` over the vertices v < N. -/
def prodBelow : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | N + 1, f => prodBelow N f * f N

/-- The product over 0, …, N − 1 is the product of a list (page 0.1). -/
theorem prodBelow_eq_prodL (N : Nat) (f : Nat → Int) : prodBelow N f = CircleOp.prodL ((List.range N).map f) :=
  Moves.running_product_eq_prodL (fun N => prodBelow N f) f rfl (fun _ => rfl) N

theorem prodBelow_congr (N : Nat) (f g : Nat → Int) (h : ∀ v, v < N → f v = g v) :
    prodBelow N f = prodBelow N g := by
  rw [prodBelow_eq_prodL, prodBelow_eq_prodL]
  exact congrArg CircleOp.prodL (List.map_congr_left fun v hv => h v (List.mem_range.mp hv))

theorem prodBelow_nonneg (N : Nat) (f : Nat → Int) (h : ∀ v, v < N → 0 ≤ f v) :
    0 ≤ prodBelow N f := by
  rw [prodBelow_eq_prodL]
  refine Moves.prodL_property (fun a : Int => 0 ≤ a) (by decide) (fun _ _ => Int.mul_nonneg) _ fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact h v (List.mem_range.mp hv)

/-! ## T1: every single-site moment is nonnegative -/

/-- The moment M(n) = Σ_σ Πᵢ αᵢ(σ)^{nᵢ}, in the `Exps` form. -/
def moment4 (n : Exps) : Int := lsum signs (fun s => mono s n)

theorem moment_eq_moment4 (n : Exps) : moment [n 0, n 1, n 2, n 3] = moment4 n := by
  unfold moment moment4
  rw [foldl_add_map, Int.zero_add]
  apply lsum_congr
  intro s _
  simp [monomial, alpha_eq_coords, mono]

/-- The four coordinates of a point as a tuple. -/
def quad (s : List Int) : Int × Int × Int × Int := (coord s 0, coord s 1, coord s 2, coord s 3)

/-- The image of the 16 sign vectors under α, in the order of `signs`: the 8 sign vectors
with α₁α₂α₃α₄ = +1 and the 8 points ±2eᵢ. -/
def pts : List (Int × Int × Int × Int) :=
  [(1,1,1,1), (2,0,0,0), (0,2,0,0), (1,1,-1,-1), (0,0,2,0), (1,-1,1,-1), (-1,1,1,-1), (0,0,0,-2),
   (0,0,0,2), (1,-1,-1,1), (-1,1,-1,1), (0,0,-2,0), (-1,-1,1,1), (0,-2,0,0), (-2,0,0,0),
   (-1,-1,-1,-1)]

theorem signs_quad : signs.map quad = pts := by decide

theorem neg_two_pow (k : Nat) : (-2 : Int) ^ k = (-1) ^ k * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ, ih, Int.pow_succ, Int.pow_succ]; constructive_ring

-- `neg_one_pow_cases`: same statement as `LeeYang.neg_one_pow_cases`, kept there (one proof per fact, Dec 17, 2026).

theorem zero_pow_cases (k : Nat) : (0 : Int) ^ k = 0 ∨ (0 : Int) ^ k = 1 := by
  cases k with
  | zero => simp
  | succ k => simp [Int.pow_succ]

theorem two_pow_nonneg (k : Nat) : 0 ≤ (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; constructive_linarith

theorem moment4_nonneg (n : Exps) : 0 ≤ moment4 n := by
  have h : moment4 n = lsum pts (fun p => p.1 ^ n 0 * p.2.1 ^ n 1 * p.2.2.1 ^ n 2 * p.2.2.2 ^ n 3) := by
    rw [← signs_quad, lsum_map]; rfl
  rw [h]
  simp only [pts, lsum, OrderedFieldFacts.one_pow, neg_two_pow]
  have hp0 := LeeYang.neg_one_pow_cases (n 0)
  have hp1 := LeeYang.neg_one_pow_cases (n 1)
  have hp2 := LeeYang.neg_one_pow_cases (n 2)
  have hp3 := LeeYang.neg_one_pow_cases (n 3)
  have hz0 := zero_pow_cases (n 0)
  have hz1 := zero_pow_cases (n 1)
  have hz2 := zero_pow_cases (n 2)
  have hz3 := zero_pow_cases (n 3)
  have ht0 := two_pow_nonneg (n 0)
  have ht1 := two_pow_nonneg (n 1)
  have ht2 := two_pow_nonneg (n 2)
  have ht3 := two_pow_nonneg (n 3)
  generalize (-1 : Int) ^ n 0 = p0 at *
  generalize (-1 : Int) ^ n 1 = p1 at *
  generalize (-1 : Int) ^ n 2 = p2 at *
  generalize (-1 : Int) ^ n 3 = p3 at *
  generalize (0 : Int) ^ n 0 = z0 at *
  generalize (0 : Int) ^ n 1 = z1 at *
  generalize (0 : Int) ^ n 2 = z2 at *
  generalize (0 : Int) ^ n 3 = z3 at *
  generalize (2 : Int) ^ n 0 = t0 at *
  generalize (2 : Int) ^ n 1 = t1 at *
  generalize (2 : Int) ^ n 2 = t2 at *
  generalize (2 : Int) ^ n 3 = t3 at *
  rcases hp0 with rfl | rfl <;> rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;>
    rcases hp3 with rfl | rfl <;> rcases hz0 with rfl | rfl <;> rcases hz1 with rfl | rfl <;>
    rcases hz2 with rfl | rfl <;> rcases hz3 with rfl | rfl <;> simp <;> constructive_linarith

/-- The exponent vector (n₁, n₂, n₃, n₄). -/
def exps4 (n1 n2 n3 n4 : Nat) : Exps
  | 0 => n1
  | 1 => n2
  | 2 => n3
  | 3 => n4

/-- **T1.** Every single-site moment of the rotated fuzzy-cut site is nonnegative, for all
exponents, not only small ones.
Formally: for all n₁ n₂ n₃ n₄ : ℕ, `0 ≤ moment [n₁, n₂, n₃, n₄]`, where
`moment n = Σ_{σ ∈ signs} Πᵢ αᵢ(σ)^{nᵢ}` is FuzzyFrame's moment. -/
theorem moment_nonneg_all_exponents (n1 n2 n3 n4 : Nat) : 0 ≤ moment [n1, n2, n3, n4] := by
  have h := moment_eq_moment4 (exps4 n1 n2 n3 n4)
  simp only [exps4] at h
  rw [h]
  exact moment4_nonneg _

/-! ## Configurations of N interior vertices -/

/-- A configuration gives each vertex a sign vector (only vertices v < N are used). -/
abbrev Config := Nat → List Int

def ones : List Int := [1,1,1,1]

theorem ones_mem_signs : ones ∈ signs := by
  unfold signs; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

/-- Put sign vector `s` at vertex `v`. -/
def upd (g : Config) (v : Nat) (s : List Int) : Config := fun w => if w = v then s else g w

/-- Sum of `F g` over all 16^N configurations of the vertices 0..N-1
(vertices ≥ N are held at `ones`). -/
def sumConfigs : Nat → (Config → Int) → Int
  | 0, F => F (fun _ => ones)
  | N + 1, F => lsum signs (fun s => sumConfigs N (fun g => F (upd g N s)))

theorem sumConfigs_add (N : Nat) (F G : Config → Int) :
    sumConfigs N (fun g => F g + G g) = sumConfigs N F + sumConfigs N G := by
  induction N generalizing F G with
  | zero => rfl
  | succ N ih =>
    simp only [sumConfigs]
    rw [← lsum_add]
    apply lsum_congr
    intro s _
    exact ih (fun g => F (upd g N s)) (fun g => G (upd g N s))

theorem sumConfigs_mul_left (N : Nat) (c : Int) (F : Config → Int) :
    sumConfigs N (fun g => c * F g) = c * sumConfigs N F := by
  induction N generalizing F with
  | zero => rfl
  | succ N ih =>
    simp only [sumConfigs]
    rw [← lsum_mul_left]
    apply lsum_congr
    intro s _
    exact ih (fun g => F (upd g N s))

theorem sumConfigs_congr (N : Nat) (F G : Config → Int)
    (h : ∀ g : Config, (∀ v, g v ∈ signs) → F g = G g) :
    sumConfigs N F = sumConfigs N G := by
  induction N generalizing F G with
  | zero => exact h _ (fun _ => ones_mem_signs)
  | succ N ih =>
    simp only [sumConfigs]
    apply lsum_congr
    intro s hs
    apply ih
    intro g hg
    apply h
    intro v
    simp only [upd]
    split
    · exact hs
    · exact hg v

/-- Exponent vectors for every vertex. -/
abbrev VExps := Nat → Exps

/-- The product over vertices v < N of the site monomials Πᵢ αᵢ(σ_v)^{m_{v,i}}. -/
def vprod (N : Nat) (m : VExps) (g : Config) : Int := prodBelow N (fun v => mono (g v) (m v))

/-- Raise exponent i at vertex u by one. -/
def bumpAt (m : VExps) (u : Nat) (i : Fin 4) : VExps := fun v => if v = u then bump (m v) i else m v

theorem vprod_bumpAt (N : Nat) (m : VExps) (g : Config) (u : Nat) (i : Fin 4) (hu : u < N) :
    vprod N (bumpAt m u i) g = vprod N m g * coord (g u) i := by
  induction N with
  | zero => constructive_linarith
  | succ N ih =>
    unfold vprod at *
    simp only [prodBelow]
    by_cases h : u < N
    · rw [ih h]
      have hN : bumpAt m u i N = m N := by simp [bumpAt]; constructive_linarith
      rw [hN]; constructive_ring
    · have hu' : u = N := by constructive_linarith
      subst hu'
      have hc : prodBelow u (fun v => mono (g v) (bumpAt m u i v))
          = prodBelow u (fun v => mono (g v) (m v)) := by
        apply prodBelow_congr
        intro v hv
        have : v ≠ u := by constructive_linarith
        simp [bumpAt, this]
      have hb : bumpAt m u i u = bump (m u) i := by simp [bumpAt]
      rw [hc, hb, mono_bump]
      constructive_ring

/-- Factorization: the sum over configurations of a product over vertices is the product over
vertices of the single-site sums (here, the single-site moments). -/
theorem sumConfigs_vprod (N : Nat) (m : VExps) :
    sumConfigs N (vprod N m) = prodBelow N (fun v => moment4 (m v)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumConfigs]
    have hsplit : ∀ (s : List Int) (g : Config),
        vprod (N + 1) m (upd g N s) = mono s (m N) * vprod N m g := by
      intro s g
      unfold vprod
      simp only [prodBelow]
      have hc : prodBelow N (fun v => mono (upd g N s v) (m v))
          = prodBelow N (fun v => mono (g v) (m v)) := by
        apply prodBelow_congr
        intro v hv
        have : v ≠ N := by constructive_linarith
        simp [upd, this]
      have hN : upd g N s N = s := by simp [upd]
      rw [hc, hN]
      constructive_ring
    simp only [hsplit, sumConfigs_mul_left, ih, lsum_mul_right, prodBelow]
    unfold moment4
    constructive_ring

/-! ## T2: Griffiths' first inequality (polynomial form) -/

/-- Product of the edge factors σ_u·σ_w over a list of edges (repeats allowed: a multigraph;
loops (u,u) allowed too, giving σ_u·σ_u = 4). -/
def eprod : List (Nat × Nat) → Config → Int
  | [], _ => 1
  | e :: E, g => dot (g e.1) (g e.2) * eprod E g

/-- Q = Σ over configurations of (Π_v Πᵢ αᵢ(σ_v)^{m_{v,i}}) · Π_{(u,w) ∈ edges} σ_u·σ_w. -/
def Q (N : Nat) (E : List (Nat × Nat)) (m : VExps) : Int :=
  sumConfigs N (fun g => vprod N m g * eprod E g)

/-- Key identity σ·σ' = Σᵢ αᵢ(σ) αᵢ(σ'), exact over Int, for all 256 pairs. -/
theorem dot_eq_coord_sum : ∀ s ∈ signs, ∀ t ∈ signs,
    dot s t = coord s 0 * coord t 0 + coord s 1 * coord t 1
      + coord s 2 * coord t 2 + coord s 3 * coord t 3 := by
  decide +kernel

/-- Peeling one edge off: an edge factor is a sum of four monomial bumps. -/
theorem Q_cons (N : Nat) (u w : Nat) (E : List (Nat × Nat)) (m : VExps)
    (hu : u < N) (hw : w < N) :
    Q N ((u, w) :: E) m
      = Q N E (bumpAt (bumpAt m u 0) w 0) + Q N E (bumpAt (bumpAt m u 1) w 1)
        + Q N E (bumpAt (bumpAt m u 2) w 2) + Q N E (bumpAt (bumpAt m u 3) w 3) := by
  unfold Q
  rw [← sumConfigs_add, ← sumConfigs_add, ← sumConfigs_add]
  apply sumConfigs_congr
  intro g hg
  simp only [eprod, vprod_bumpAt N _ g _ _ hu, vprod_bumpAt N _ g _ _ hw]
  rw [dot_eq_coord_sum _ (hg u) _ (hg w)]
  constructive_ring

theorem Q_nil (N : Nat) (m : VExps) : Q N [] m = prodBelow N (fun v => moment4 (m v)) := by
  unfold Q
  rw [← sumConfigs_vprod]
  apply sumConfigs_congr
  intro g _
  simp [eprod]

/-- **T2 (Griffiths' first inequality, polynomial form).** On any multigraph of interior
vertices, the sum over all four-copy configurations of a monomial weight times the product
of the edge couplings is nonnegative.
Formally: if every edge (u,w) ∈ E has u, w < N, then for every exponent assignment m,
`0 ≤ Q N E m = Σ_g (Π_{v<N} Πᵢ αᵢ(g v)^{m v i}) · Π_{(u,w) ∈ E} (g u)·(g w)`. -/
theorem griffiths_sum_nonneg (N : Nat) (E : List (Nat × Nat))
    (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N) (m : VExps) : 0 ≤ Q N E m := by
  induction E generalizing m with
  | nil =>
    rw [Q_nil]
    exact prodBelow_nonneg _ _ (fun v _ => moment4_nonneg (m v))
  | cons e E ih =>
    obtain ⟨u, w⟩ := e
    have he := hE (u, w) (List.mem_cons_self ..)
    have hE' : ∀ e ∈ E, e.1 < N ∧ e.2 < N := fun e h => hE e (List.mem_cons_of_mem _ h)
    rw [Q_cons N u w E m he.1 he.2]
    have := ih hE' (bumpAt (bumpAt m u 0) w 0)
    have := ih hE' (bumpAt (bumpAt m u 1) w 1)
    have := ih hE' (bumpAt (bumpAt m u 2) w 2)
    have := ih hE' (bumpAt (bumpAt m u 3) w 3)
    constructive_linarith

/-- A product of ones is one. -/
theorem prodBelow_one (N : Nat) : prodBelow N (fun _ => 1) = 1 := by
  rw [prodBelow_eq_prodL, List.map_const', Moves.prodL_replicate]; exact Int.one_pow

/-- The plain Griffiths sum (no extra exponents) is the m = 0 case of `Q`. -/
theorem Q_zero_exps (N : Nat) (E : List (Nat × Nat)) :
    Q N E (fun _ _ => 0) = sumConfigs N (eprod E) := by
  unfold Q
  apply sumConfigs_congr
  intro g _
  have : vprod N (fun _ _ => 0) g = 1 := by
    unfold vprod
    rw [← prodBelow_one N]
    apply prodBelow_congr
    intro v _
    simp [mono]
  rw [this, Int.one_mul]

/-- **T2, plain form.** Σ over configurations of Π_{edges} σ_u·σ_w ≥ 0.
Formally: `0 ≤ sumConfigs N (eprod E)` when all edge endpoints are < N. -/
theorem griffiths_first_inequality (N : Nat) (E : List (Nat × Nat))
    (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N) : 0 ≤ sumConfigs N (eprod E) := by
  rw [← Q_zero_exps]
  exact griffiths_sum_nonneg N E hE _

/-- A small computed check: two vertices joined by a doubled edge,
Σ_{σ,σ'} (σ·σ')² = 16 · 16 · 4 = 1024. -/
theorem check_double_edge : sumConfigs 2 (eprod [(0, 1), (0, 1)]) = 1024 := by decide +kernel

/-! ## T3: pinned terminals -/

/-- The four pinned terminal vectors v₁, v₂, v₃ and s·v₄ (s = +1 or −1); index 3 is terminal 4. -/
def pin (s : Int) : Fin 4 → List Int
  | 0 => [1,1,1,-1]
  | 1 => [1,1,-1,1]
  | 2 => [1,-1,1,1]
  | 3 => [-s, s, s, s]

theorem pin_plus_is_oddFrame : [pin 1 0, pin 1 1, pin 1 2, pin 1 3] = oddFrame := by decide

theorem pin_minus_is_flipped :
    [pin (-1) 0, pin (-1) 1, pin (-1) 2, pin (-1) 3]
      = [[1,1,1,-1], [1,1,-1,1], [1,-1,1,1], [1,-1,-1,-1]] := by decide

/-- The sign a terminal edge carries: s for terminal 4, 1 for the others. -/
def tsign (s : Int) (j : Fin 4) : Int := if j = 3 then s else 1

/-- (pinned vⱼ)·σ = 2 αⱼ(σ), and (−v₄)·σ = −2 α₄(σ). -/
theorem pin_dot : ∀ s ∈ ([1, -1] : List Int), ∀ j : Fin 4, ∀ t ∈ signs,
    dot (pin s j) t = tsign s j * 2 * coord t j := by
  decide +kernel

/-- Product of the terminal-edge factors (pinned vⱼ)·σ_u over (j, u) ∈ T.
Terminal-terminal edges are left out: they give the constant vᵢ·vⱼ = 0 (i ≠ j). -/
def tprod (s : Int) : List (Fin 4 × Nat) → Config → Int
  | [], _ => 1
  | t :: T, g => dot (pin s t.1) (g t.2) * tprod s T g

/-- W = Σ over configurations of the vertex monomials times the terminal-edge factors
times the interior edge factors. -/
def W (N : Nat) (s : Int) (T : List (Fin 4 × Nat)) (E : List (Nat × Nat)) (m : VExps) : Int :=
  sumConfigs N (fun g => vprod N m g * tprod s T g * eprod E g)

/-- Number of terminal edges at terminal 4. -/
def count4 : List (Fin 4 × Nat) → Nat
  | [] => 0
  | t :: T => (if t.1 = 3 then 1 else 0) + count4 T

theorem W_nil (N : Nat) (s : Int) (E : List (Nat × Nat)) (m : VExps) :
    W N s [] E m = Q N E m := by
  unfold W Q
  apply sumConfigs_congr
  intro g _
  simp [tprod]

theorem W_cons (N : Nat) (s : Int) (hs : s = 1 ∨ s = -1) (j : Fin 4) (u : Nat)
    (T : List (Fin 4 × Nat)) (E : List (Nat × Nat)) (m : VExps) (hu : u < N) :
    W N s ((j, u) :: T) E m = tsign s j * 2 * W N s T E (bumpAt m u j) := by
  unfold W
  rw [← sumConfigs_mul_left]
  apply sumConfigs_congr
  intro g hg
  have hsm : s ∈ ([1, -1] : List Int) := by
    rcases hs with rfl | rfl
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  simp only [tprod, vprod_bumpAt N _ g _ _ hu]
  rw [pin_dot s hsm j (g u) (hg u)]
  constructive_ring

theorem W_plus_nonneg (N : Nat) (T : List (Fin 4 × Nat)) (E : List (Nat × Nat))
    (hT : ∀ t ∈ T, t.2 < N) (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N) (m : VExps) :
    0 ≤ W N 1 T E m := by
  induction T generalizing m with
  | nil => rw [W_nil]; exact griffiths_sum_nonneg N E hE m
  | cons t T ih =>
    obtain ⟨j, u⟩ := t
    rw [W_cons N 1 (Or.inl rfl) j u T E m (hT (j, u) (List.mem_cons_self ..))]
    have := ih (fun t h => hT t (List.mem_cons_of_mem _ h)) (bumpAt m u j)
    have h1 : tsign 1 j = 1 := by simp [tsign]
    rw [h1]
    constructive_linarith_cases

theorem W_minus_eq (N : Nat) (T : List (Fin 4 × Nat)) (E : List (Nat × Nat))
    (hT : ∀ t ∈ T, t.2 < N) (m : VExps) :
    W N (-1) T E m = (-1) ^ count4 T * W N 1 T E m := by
  induction T generalizing m with
  | nil => simp [W_nil, count4]
  | cons t T ih =>
    obtain ⟨j, u⟩ := t
    have hu := hT (j, u) (List.mem_cons_self ..)
    rw [W_cons N (-1) (Or.inr rfl) j u T E m hu, W_cons N 1 (Or.inl rfl) j u T E m hu,
      ih (fun t h => hT t (List.mem_cons_of_mem _ h))]
    by_cases hj : j = 3
    · simp [tsign, count4, hj]; rw [Nat.add_comm 1, Int.pow_succ]; constructive_ring
    · simp [tsign, count4, hj]; constructive_ring

/-- **T3 (pinned terminals).** With terminals pinned at v₁, v₂, v₃ and +v₄ the weighted sum is
nonnegative; flipping terminal 4 to −v₄ multiplies it by (−1)^d, d the number of terminal-4
edges; so the +v₄ sum is at least the −v₄ sum.
Formally: if every terminal edge (j,u) ∈ T and every interior edge (u,w) ∈ E has its interior
endpoints < N, then `0 ≤ W N 1 T E m`, `W N (-1) T E m = (-1)^(count4 T) * W N 1 T E m`, and
`0 ≤ W N 1 T E m - W N (-1) T E m`. -/
theorem pinned_terminals (N : Nat) (T : List (Fin 4 × Nat)) (E : List (Nat × Nat))
    (hT : ∀ t ∈ T, t.2 < N) (hE : ∀ e ∈ E, e.1 < N ∧ e.2 < N) (m : VExps) :
    0 ≤ W N 1 T E m ∧ W N (-1) T E m = (-1) ^ count4 T * W N 1 T E m
      ∧ 0 ≤ W N 1 T E m - W N (-1) T E m := by
  have h1 := W_plus_nonneg N T E hT hE m
  have h2 := W_minus_eq N T E hT m
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  rcases LeeYang.neg_one_pow_cases (count4 T) with h | h <;> rw [h] <;> constructive_linarith

end FuzzyGriffiths
