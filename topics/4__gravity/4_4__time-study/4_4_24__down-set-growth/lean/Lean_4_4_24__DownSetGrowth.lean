/-
  4.4.24 The partial power set: down-sets, series and parallel, and a writer made of maps
  ======================================================================================

  Companion: the README.md one folder up and its
  checks.py, which checked these on numbers first (S1, S2, W1). Core Lean 4.37.0-rc1 only
  (no mathlib), no `sorry`. Imports the library's Base only. It lives in the topic folder,
  where CI compiles it (tools/topic_lean.py); it is not yet merged into the library.

  A down-set of a causal order is a set that contains the past of each of its members
  (Rideout and Sorkin's "partial stem"). Weigh a down-set by the product of the weights of
  its members, and list the weights of all down-sets.

    - Side by side (A + B, nothing related across): a down-set is any pair, one down-set
      of A and one of B (`parDowns`).
    - One wholly below the other (A ⊕ B): a down-set is either a proper down-set of A,
      or all of A together with a down-set of B (`serDowns`).

  These two descriptions are standard combinatorics (order ideals of a disjoint union and
  of an ordinal sum); they are the definitions here, not theorems. What is proved:

    1. Side by side, counts multiply (`par_count`), and the counts of single points side by
       side are the law: two points of weights k·a and k·b give 1 + k·(a ∘ₖ b)
       (`two_points_law`); n points of weights t₁, …, tₙ give 1 + (t₁ ◯ … ◯ tₙ)
       (`antichain_count`). The law is the rule for things that are not ordered.
    2. One below the other, the summary (whole weight m, proper down-sets b) of A ⊕ B is
       the composite of the maps y = m x + b of A and B (`ser_is_comp`), and stacking is
       associative on the lists themselves (`ser_assoc`). Order matters: a point of
       weight 1 below a point of weight 2 counts 4, the other way round 5 (`ser_order`).
    3. The writer (W1). Seeds in [0, 1) write bits by the maps x ↦ x/p (bit 1) and
       x ↦ (x − p)/(1 − p) (bit 0). The seeds that write a given string are the image of
       [0, 1) under the composite of the inverse maps y = p x and y = (1 − p) x + p
       (`cyl`). Its length is p^(ones)·(1 − p)^(zeros) (`cyl_slope`), and a string's two
       children split its interval exactly at f(p) (`cyl_split`), so the strings of each
       length tile [0, 1). A uniform seed therefore writes each link independently with
       chance p: transitive percolation.
    4. The short-seed writer (Step 7). One law step is the line y = (1 + k·a)x + a
       (`law_step_line`), and every linear congruential generator x ↦ m x + a with an
       invertible increment is a law step, on the dial k = (m − 1)·a⁻¹ (`lcg_is_law`).

  What is not proved here, and why:
    - That a seed uniform on [0, 1) makes the bits independent needs measure theory, which
      core Lean doesn't have; the tiling (3) is the whole of the argument, and checks.py W1
      confirms the resulting distribution equals Rideout–Sorkin's eq. (12) exactly.
    - Birkhoff's theorem (B1), the N-shape bound (S3), the determinism bound in
      Rideout–Sorkin's family (G2), the sources test (W2) and every statistical test of
      Step 7 (checks_seed.py) stay checked results.
-/
import FusedAlgebra.Lean_0_1__Base

namespace DownSetGrowth

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

section Counts
variable {R : Type} [CommRing R]

/-- Do g, then f, on maps y = m x + b written (m, b). -/
def comp (f g : R × R) : R × R := (f.1 * g.1, f.1 * g.2 + f.2)

/-- The value of the map f at x. -/
def ev (f : R × R) (x : R) : R := f.1 * x + f.2

/-- Down-set weights of A + B (side by side): every pair, weights multiplied. -/
def parDowns : List R → List R → List R
  | [], _ => []
  | x :: xs, dB => dB.map (fun y => x * y) ++ parDowns xs dB

/-- Down-set weights of A ⊕ B (A wholly below B), from A's proper down-set weights pA,
    A's whole weight wA and all of B's down-set weights dB. -/
def serDowns (pA : List R) (wA : R) (dB : List R) : List R :=
  pA ++ dB.map (fun y => wA * y)

/-- A point of weight t has two down-sets: the empty one (weight 1) and itself. -/
def point (t : R) : List R := [1, t]

/-- Points side by side (an antichain). -/
def anti : List R → List R
  | [] => [1]
  | t :: ts => parDowns (point t) (anti ts)

theorem sumL_map_mul (c : R) (l : List R) :
    sumL (l.map (fun y => c * y)) = c * sumL l := by
  induction l with
  | nil => simp only [List.map, sumL]; grind
  | cons a l ih => simp only [List.map, sumL]; rw [ih]; grind

/-- 1. Side by side, counts multiply. -/
theorem par_count (dA dB : List R) : sumL (parDowns dA dB) = sumL dA * sumL dB := by
  induction dA with
  | nil => simp only [parDowns, sumL]; grind
  | cons x xs ih => simp only [parDowns, sumL]; rw [sumL_append, sumL_map_mul, ih]; grind

/-- 1'. Two points of weights k·a and k·b side by side count 1 + k·(a ∘ₖ b). -/
theorem two_points_law (k a b : R) :
    sumL (parDowns (point (k * a)) (point (k * b))) = 1 + k * circK k a b := by
  rw [par_count]
  simp only [point, sumL]
  unfold circK
  grind

/-- 1''. n points side by side count (1 + t₁)⋯(1 + tₙ) = 1 + (t₁ ◯ … ◯ tₙ). -/
theorem antichain_count (ts : List R) : sumL (anti ts) = 1 + foldCirc ts := by
  rw [slope_of_circ_aggregate_equal_product_of_slopes]
  induction ts with
  | nil => simp only [anti, sumL, List.map, prodL]; grind
  | cons t ts ih =>
    simp only [anti, List.map, prodL]
    rw [par_count, ih]
    simp only [point, sumL]
    grind

/-- 2. The down-sets of A ⊕ B are A's proper ones, then all of A with each of B's, and the
    last of them (all of A, all of B) has weight wA·wB. -/
theorem ser_top (pA pB : List R) (wA wB : R) :
    serDowns pA wA (pB ++ [wB]) = (pA ++ pB.map (fun y => wA * y)) ++ [wA * wB] := by
  simp only [serDowns, List.map_append, List.map, List.append_assoc]

/-- 2'. Stacking is composing maps: the summary (whole weight, proper down-sets) of A ⊕ B
    is the composite of A's map y = wA·x + b_A with B's map y = wB·x + b_B. -/
theorem ser_is_comp (pA pB : List R) (wA wB : R) :
    (wA * wB, sumL (pA ++ pB.map (fun y => wA * y))) = comp (wA, sumL pA) (wB, sumL pB) := by
  show (wA * wB, sumL (pA ++ pB.map (fun y => wA * y))) = (wA * wB, wA * sumL pB + sumL pA)
  rw [sumL_append, sumL_map_mul]
  congr 1
  grind

theorem map_mul_mul (a b : R) (l : List R) :
    l.map (fun y => a * b * y) = (l.map (fun y => b * y)).map (fun y => a * y) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.map, List.cons.injEq]
    exact ⟨by grind, ih⟩

/-- 2''. Stacking three is associative, on the lists of down-sets themselves. -/
theorem ser_assoc (pA pB dC : List R) (wA wB : R) :
    serDowns (serDowns pA wA pB) (wA * wB) dC = serDowns pA wA (serDowns pB wB dC) := by
  simp only [serDowns, List.map_append, List.append_assoc]
  rw [map_mul_mul]

/-- The map summary is associative too. -/
theorem comp_assoc (f g h : R × R) : comp (comp f g) h = comp f (comp g h) := by
  show (f.1 * g.1 * h.1, f.1 * g.1 * h.2 + (f.1 * g.2 + f.2)) =
    (f.1 * (g.1 * h.1), f.1 * (g.1 * h.2 + g.2) + f.2)
  congr 1 <;> grind

end Counts

/-- 2'''. Order matters: weight 1 below weight 2 counts 4; weight 2 below weight 1 counts 5. -/
theorem ser_order :
    sumL (serDowns [(1 : Int)] 1 (point 2)) = 4 ∧ sumL (serDowns [(1 : Int)] 2 (point 1)) = 5 := by
  decide

section Writer
variable {R : Type} [CommRing R]

/-- The inverse branch for one bit: bit 1 is y = p x (seeds [0, p)), bit 0 is
    y = (1 − p) x + p (seeds [p, 1)). -/
def br (p : R) : Bool → R × R
  | true => (p, 0)
  | false => (1 - p, p)

/-- The seeds that write the bits bs form the image of [0, 1) under this map. -/
def cyl (p : R) : List Bool → R × R
  | [] => (1, 0)
  | b :: bs => comp (br p b) (cyl p bs)

/-- One bit's chance: p for a link, 1 − p for none. -/
def chance (p : R) : Bool → R
  | true => p
  | false => 1 - p

/-- 3. A string's seed interval has length p^(ones)·(1 − p)^(zeros): slopes multiply. -/
theorem cyl_slope (p : R) (bs : List Bool) : (cyl p bs).1 = prodL (bs.map (chance p)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [cyl, comp, List.map, prodL]
    rw [ih]
    cases b <;> rfl

theorem cyl_snoc (p : R) (bs : List Bool) (b : Bool) :
    cyl p (bs ++ [b]) = comp (cyl p bs) (br p b) := by
  induction bs with
  | nil =>
    cases b
    · show ((1 - p) * 1, (1 - p) * 0 + p) = (1 * (1 - p), 1 * p + 0)
      congr 1 <;> grind
    · show (p * 1, p * 0 + 0) = (1 * p, 1 * 0 + 0)
      congr 1 <;> grind
  | cons c bs ih =>
    simp only [List.cons_append, cyl]
    rw [ih, comp_assoc]

/-- 3'. A string's two children split its interval exactly at f(p): the bit-1 child runs
    from f(0) to f(p), the bit-0 child from f(p) to f(1). So the strings of each length
    tile [0, 1), each with the length of `cyl_slope`. -/
theorem cyl_split (p : R) (bs : List Bool) :
    ev (cyl p (bs ++ [true])) 0 = ev (cyl p bs) 0 ∧
    ev (cyl p (bs ++ [true])) 1 = ev (cyl p bs) p ∧
    ev (cyl p (bs ++ [false])) 0 = ev (cyl p bs) p ∧
    ev (cyl p (bs ++ [false])) 1 = ev (cyl p bs) 1 := by
  rw [cyl_snoc, cyl_snoc]
  simp only [ev, comp, br]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end Writer

/-! ## The short-seed writer (Step 7): a seeded random-number generator is a law step

The linear congruential generator x ↦ m·x + a, the oldest seeded generator in computing, is the law
step a ∘ₖ x with m = 1 + k·a. Conversely, whenever the increment a is invertible (odd, mod 2^w), any
multiplier m is reached on the dial k = (m − 1)·a⁻¹. That every LCG with odd increment is a law step
is all that is proved; the statistics of its output (Step 7's tests) are checked, not proved. -/

section ShortSeed
variable {R : Type} [CommRing R]

/-- 4. One law step is the line y = (1 + k·a)·x + a. -/
theorem law_step_line (k a x : R) : circK k a x = (1 + k * a) * x + a := by
  unfold circK
  grind

/-- 4'. Every LCG x ↦ m·x + a with an invertible increment is a law step, on the dial k = (m − 1)·u
    where u is a's inverse. -/
theorem lcg_is_law {m a u : R} (hu : a * u = 1) (x : R) : circK ((m - 1) * u) a x = m * x + a := by
  rw [circK_eq_add_add_mul]
  have h : (m - 1) * u * a * x = (m - 1) * x * (a * u) := by grind
  rw [h, hu]
  grind

end ShortSeed

end DownSetGrowth
