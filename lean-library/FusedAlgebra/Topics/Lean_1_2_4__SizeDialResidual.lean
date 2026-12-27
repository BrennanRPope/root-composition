/-
  Size weighting as a dial, and what the circle operation (called mult-add before 1.0) leaves unexplained
  ==============================================================

  Part of Fused Hyperoperation Algebra. Companion page and checks:
  topics/1__dials/1_2_4__size-dial-residual/ (index.html, checks.py).
  Core Lean 4.37 only (no mathlib), no `sorry`. Imports Base only.

  What is proved (the elementary identities behind the page):

  1. A size weight is a per-element twist. Weighing an element by w and
     combining by the circle operation equals the twisted (weighted) circle operation at k = w, scaled by w
     (`weight_is_twist`, Base's circK_scale). Union of two weighted dials differs
     from weighing the union dial by exactly t·s·w·(w − 1) (`weighted_merge_gap`),
     so the two commute when w·w = w, the sharp count (`sharp_weight_commutes`).
     Under a twist k the half dial h, with (1 + kh)² = 1 + k, is a half:
     k·(h ◯ₖ h) = k (`twisted_half`).
  2. The residual is repetition at doubled size. One element used any number of
     times (1/(1 − x)) is the merge of "at most once" factors at x, x², x⁴, …;
     the base fact is (1 + x)(1 − x) = 1 − x², and over a list of elements the
     subsets times "everything at doubled size" give the multisets
     (`distinct_times_doubled`). The finite η–ζ law: the alternating sum is the
     plain sum minus twice the even terms (`alt_eq_sum_sub_evens`), and when
     doubling an element scales its weight by c (= 2^(−s)) the even terms are c
     times the whole (`alt_doubling`), which is the 1 − 2^(−β) share of the page.
     At most m copies: (1 − x)(1 + x + … + x^m) = 1 − x^(m+1) (`at_most_m`).
  3. The class-group residual is a sign (character) dial. Over a list of
     elements with dials x, the products ∏(1 + x) and ∏(1 − x) are the even part
     ± the odd part (`prod_plus_even_odd`, `prod_minus_even_odd`), so the even
     part (products of an even number of non-principal primes: the principal
     ones when the class group has order 2) is half their sum (`even_half`).
     Two elements: (1 + x)(1 + y) + (1 − x)(1 − y) = 2(1 + xy) (`two_sign_dials`).
  The polylogarithm limits (Li_{β+1}(−t)/Li_{β+1}(−1)) are computed in checks.py,
  not proved here.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_9__ChainMoves
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SizeDialResidual

open CircleOp
open Lean.Grind

set_option linter.unusedSectionVars false

open scoped CircleOp

/-! ## 1. Size weight = per-element twist -/

section Weight
variable {R : Type} [Lean.Grind.CommRing R]

-- `weight_is_twist`: same statement as `ZoomDial.zoom_is_twist`, kept there (one proof per fact, Dec 17, 2026).

/-- **Weighing does not commute with merging.** Union of the weighted dials vs the
    weighted union dial: the gap is t·s·w·(w − 1). -/
theorem weighted_merge_gap (t s w : R) :
    circ (t * w) (s * w) = circ t s * w + t * s * w * (w - 1) := by
  simp only [circ]; constructive_ring

/-- **Only a sharp count commutes.** If w·w = w (w is 0 or 1 in a domain), weighing
    and merging commute. -/
theorem sharp_weight_commutes (t s w : R) (h : w * w = w) :
    circ (t * w) (s * w) = circ t s * w := by
  rw [weighted_merge_gap]
  have : t * s * w * (w - 1) = t * s * (w * w - w) := by constructive_ring
  rw [this, h]; constructive_ring

/-- Weight 1 is the plain count. -/
theorem weight_one (t s : R) : circ (t * 1) (s * 1) = circ t s * 1 :=
  sharp_weight_commutes t s 1 (by constructive_ring)

/-- **The half under a twist.** If (1 + k·h)² = 1 + k then k·(h ◯ₖ h) = k. -/
theorem twisted_half (k h : R) (hh : (1 + k * h) * (1 + k * h) = 1 + k) :
    k * circK k h h = k := by
  have e := (slope_of_circK_equal_product_of_slopes k h h).trans hh
  calc k * circK k h h = (1 + k * circK k h h) - 1 := by constructive_ring
    _ = (1 + k) - 1 := by rw [e]
    _ = k := by constructive_ring

/-- Dial 1/2 under weight w is the dial w/2: the uniform dial and the weight multiply. -/
theorem stacked_dials (t w : R) : 1 + t * w = 1 + w * t := by constructive_ring

end Weight

/-! ## 2. The residual: repetition at doubled size -/

section Residual
variable {R : Type} [Lean.Grind.CommRing R]

/-- Subsets times multisets-at-doubled-size: element by element,
    ∏(1 + x) · ∏(1 − x²)⁻¹… in the finite form ∏(1 + x) · ∏(1 − x) = ∏(1 − x²). -/
theorem distinct_times_doubled (l : List R) :
    prodL (l.map (fun x => 1 + x)) * prodL (l.map (fun x => 1 - x))
      = prodL (l.map (fun x => 1 - x * x)) :=
  (Moves.prodL_map_mul _ _ l).symm.trans (congrArg prodL (List.map_congr_left fun x _ => by constructive_ring))

/-- Sum f(1) + … + f(n). -/
def S (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => S f n + f (n + 1)

/-- `S` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem S_eq_aggregate (f : Nat → R) (n : Nat) : S f n = (CircleOp.chain 0 ((List.range n).map (fun i => f (i + 1)))).aggregate :=
  Moves.running_sum_eq_aggregate (S f) _ rfl (fun _ => rfl) n

/-- Alternating sum over 1..2N: f(1) − f(2) + f(3) − … − f(2N). -/
def A (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => A f n + f (2 * n + 1) - f (2 * n + 2)

/-- `A` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem A_eq_aggregate (f : Nat → R) (n : Nat) : A f n = (CircleOp.chain 0 ((List.range n).map (fun i => f (2 * i + 1) - f (2 * i + 2)))).aggregate :=
  Moves.running_sum_eq_aggregate (A f) _ rfl (fun _ => by simp only [A]; constructive_ring) n

/-- Plain sum over 1..2N. -/
def S2 (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => S2 f n + f (2 * n + 1) + f (2 * n + 2)

/-- `S2` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem S2_eq_aggregate (f : Nat → R) (n : Nat) : S2 f n = (CircleOp.chain 0 ((List.range n).map (fun i => f (2 * i + 1) + f (2 * i + 2)))).aggregate :=
  Moves.running_sum_eq_aggregate (S2 f) _ rfl (fun _ => by simp only [S2]; constructive_ring) n

/-- Even terms f(2) + f(4) + … + f(2N). -/
def E (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => E f n + f (2 * n + 2)

/-- `E` is an aggregate on dial 0, so every fact about aggregates reads on it. -/
theorem E_eq_aggregate (f : Nat → R) (n : Nat) : E f n = (CircleOp.chain 0 ((List.range n).map (fun i => f (2 * i + 2)))).aggregate :=
  Moves.running_sum_eq_aggregate (E f) _ rfl (fun _ => rfl) n

theorem S2_eq_S (f : Nat → R) (N : Nat) : S2 f N = S f (2 * N) := by
  have t := Moves.running_sum_telescopes 1 (S2 f) (fun n => f (2 * n + 1) + f (2 * n + 2)) (fun n => S f (2 * n)) rfl (fun _ => by simp only [S2]; constructive_ring)
    (fun n => by show _ = S f (2 * n) + f (2 * n + 1) + f (2 * n + 1 + 1); constructive_ring) N
  rw [show S f (2 * 0) = 0 from rfl, Semiring.one_mul, Semiring.add_zero] at t; exact t

/-- **The finite η–ζ law.** Alternating sum = plain sum − 2 × even terms. -/
theorem alt_eq_sum_sub_evens (f : Nat → R) (N : Nat) :
    A f N = S2 f N - 2 * E f N := by
  have t := Moves.running_sum_telescopes 1 (A f) (fun n => f (2 * n + 1) - f (2 * n + 2)) (fun n => S2 f n - 2 * E f n) rfl (fun _ => by simp only [A]; constructive_ring)
    (fun n => by simp only [S2, E]; constructive_ring) N
  simp only [S2, E] at t; rw [← t]; constructive_ring

/-- If doubling scales a weight by c, the even terms are c times the first half. -/
theorem evens_scale (f : Nat → R) (c : R) (hc : ∀ n, f (2 * n) = c * f n) (N : Nat) :
    E f N = c * S f N := by
  have t := Moves.running_sum_telescopes 1 (E f) (fun n => f (2 * n + 2)) (fun n => c * S f n) rfl (fun _ => rfl)
    (fun n => by show 1 * f (2 * (n + 1)) + c * S f n = c * (S f n + f (n + 1)); rw [hc]; constructive_ring) N
  simp only [S] at t; rw [← t]; constructive_ring

/-- **Doubling law (η = (1 − 2c)·ζ in finite form).** With c = 2^(−s): the
    "at most once" share is the whole minus twice c times the first half. -/
theorem alt_doubling (f : Nat → R) (c : R) (hc : ∀ n, f (2 * n) = c * f n) (N : Nat) :
    A f N = S f (2 * N) - 2 * c * S f N := by
  rw [alt_eq_sum_sub_evens, S2_eq_S, evens_scale f c hc]; constructive_ring

/-- Geometric sum 1 + x + … + x^m. -/
def geo (x : R) : Nat → R
  | 0 => 1
  | m + 1 => geo x m + x ^ (m + 1)

/-- **At most m copies.** (1 − x)(1 + x + … + x^m) = 1 − x^(m+1); m = 1 is the circle operation's
    "at most once", m → ∞ is full repetition. -/
theorem at_most_m (x : R) (m : Nat) : (1 - x) * geo x m = 1 - x ^ (m + 1) := by
  induction m with
  | zero => simp only [geo]; rw [Semiring.pow_succ, Semiring.pow_zero]; constructive_ring
  | succ m ih =>
    simp only [geo]
    have e : x ^ (m + 1 + 1) = x ^ (m + 1) * x := Semiring.pow_succ x (m + 1)
    rw [e]; constructive_arith

/-- m = 1 is the circle-operation factor. -/
theorem at_most_one (x : R) : geo x 1 = 1 + x := by
  simp only [geo]; rw [Semiring.pow_succ, Semiring.pow_zero]; constructive_ring

end Residual

/-! ## 3. The class-group residual: sign dials -/

section Signs
variable {R : Type} [Lean.Grind.CommRing R]

mutual
/-- Products of an even number of the dials (sum over even-size subsets). -/
def ev : List R → R
  | [] => 1
  | x :: l => ev l + x * od l
/-- Products of an odd number of the dials. -/
def od : List R → R
  | [] => 0
  | x :: l => od l + x * ev l
end

theorem prod_plus_even_odd (l : List R) :
    prodL (l.map (fun x => 1 + x)) = ev l + od l := by
  induction l with
  | nil => simp only [List.map, prodL, ev, od]; constructive_ring
  | cons a l ih => simp only [List.map, prodL, ev, od]; rw [ih]; constructive_ring

theorem prod_minus_even_odd (l : List R) :
    prodL (l.map (fun x => 1 - x)) = ev l - od l := by
  induction l with
  | nil => simp only [List.map, prodL, ev, od]; constructive_ring
  | cons a l ih => simp only [List.map, prodL, ev, od]; rw [ih]; constructive_ring

/-- **Class group of order 2.** The principal part (even number of non-principal
    primes) is half of ∏(1 + x) + ∏(1 − x): the sign dial is the missing piece. -/
theorem even_half (l : List R) :
    prodL (l.map (fun x => 1 + x)) + prodL (l.map (fun x => 1 - x)) = 2 * ev l := by
  rw [prod_plus_even_odd, prod_minus_even_odd]; constructive_ring

theorem two_sign_dials (x y : R) : (1 + x) * (1 + y) + (1 - x) * (1 - y) = 2 * (1 + x * y) := by
  constructive_ring

/-- Two non-principal primes make a principal product (the xy term), one alone does not. -/
theorem two_sign_dials_example (x y : R) : ev [x, y] = 1 + x * y := by
  simp only [ev, od]; constructive_ring

end Signs

end SizeDialResidual
