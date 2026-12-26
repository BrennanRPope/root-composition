/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__Showcase: known proofs written in the moves (tree 9.2.5.2)
  ===============================================================================================

  A proof that is already geometrical makes a good showcase of how the language works; the language should also be
  robust, good for standard proofs as well as for porting geometric ones.

  So two parts. Part 1 ports proofs that already have a picture; part 2 takes standard proofs with no picture behind
  them. Each comes twice: as a chain of moves, and as a plain core-Lean proof, so the page can compare them honestly,
  including where the moves do not help (a longer proof may mean a missing move).

  Core Lean 4 only (no mathlib, no `sorry`). The plane proofs are stated over any ordered field and every proof
  here is free of the axiom of choice.
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__Shortcuts
import FusedAlgebra.Foundations.Lean_9_2_5_1__Animate
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing
import FusedAlgebra.Foundations.Lean_9_2_5_1__Curves
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Showcase

open CircleOp Lean.Grind Moves.Shortcuts Moves.Animate Moves.Missing Moves.Curves

section Plane
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]

omit [DecidableLE K] in
/-- Four halves of x make two x (2 is not zero in an ordered field). -/
private theorem four_mul_half (x : K) : 4 * (x / 2) = 2 * x := by
  have h2 : (2 : K) ≠ 0 := fun h => by
    have : (0 : K) < 2 := by constructive_linarith
    rw [h] at this; exact OrderedFieldFacts.lt_irrefl _ this
  rw [Field.div_eq_mul_inv]
  calc 4 * (x * (2 : K)⁻¹) = 2 * x * (2 * (2 : K)⁻¹) := by constructive_ring
    _ = 2 * x := by rw [Field.mul_inv_cancel h2]; constructive_ring

end Plane

/-! ## Part 1: proofs that already have a picture -/

/-! ### 1. Odd numbers make squares: 1 + 3 + … + (2n − 1) = n²

  The picture: each odd number is an L-shaped layer that grows an i-by-i square into an (i+1)-by-(i+1) square.
  In moves: the layers are the steps of a climb from 0² to n², and **unwrap**'s telescope reads the climb off its
  steps. -/

/-- Move chain: each layer is the step from i² to (i + 1)², so the layers add up to the climb, n². -/
theorem odd_squares (n : Nat) : CircleOp.E.rsum (fun i => 2 * (i : Int) + 1) n = (n : Int) * n := by
  have layer : ∀ i < n, 2 * (i : Int) + 1 = (fun j : Nat => (j : Int) * j) (i + 1) - (fun j : Nat => (j : Int) * j) i := by
    intro i _; simp only [Int.natCast_add, Int.natCast_one]; constructive_ring
  rw [CircleOp.E.rsum_congr n layer]
  exact (CircleOp.E.rsum_telescope (fun j : Nat => (j : Int) * j) n).trans
    (by show (n : Int) * n - ((0 : Nat) : Int) * ((0 : Nat) : Int) = (n : Int) * n
        rw [Int.natCast_zero, Int.mul_zero, Int.sub_zero])

-- `odd_squares_plain` (Plain proof): same statement as `Moves.Showcase.odd_squares`, kept there (one proof per fact, Dec 17, 2026).

/-! ### 2. Pythagoras by rearrangement

  The picture: four copies of the right triangle with legs a, b, laid round the inside of a square of side a + b,
  leave a tilted square in the middle. In moves: the tilted shape's sides are each a quarter turn of the one before
  (`cmul (0, 1)`), and turning keeps size (**split**), so it is a square; the big square minus the four triangles is
  its area, and that area is the size² of its side, a² + b². -/

/-- The four sides of the tilted shape, corners (a, 0), (a + b, a), (b, a + b), (0, b): each is the one before,
    turned a quarter turn. -/
theorem tilted_sides {K : Type} [CommRing K] (a b : K) :
    cmul (0, 1) (b, a) = (-a, b) ∧ cmul (0, 1) (-a, b) = (-b, -a) ∧ cmul (0, 1) (-b, -a) = (a, -b) := by
  unfold cmul; simp only [Prod.mk.injEq]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> constructive_ring

/-- Move chain: a quarter turn keeps size (split), so all four sides have the size of the first; the area left over
    by the four triangles, (a + b)² − 4·(ab/2), is that size². -/
theorem pythagoras {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (a b : K) :
    size2 (cmul (0, 1) (b, a)) = size2 (b, a) ∧ (a + b) * (a + b) - 4 * (a * b / 2) = size2 (b, a) := by
  refine ⟨?_, ?_⟩
  · rw [size2_cmul]; unfold size2; simp only; constructive_ring
  · unfold size2; simp only; rw [four_mul_half]; constructive_ring

/-- Plain proof: the area count alone. -/
theorem pythagoras_plain {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    (a b : K) : (a + b) * (a + b) - 4 * (a * b / 2) = a * a + b * b := by
  rw [four_mul_half]; constructive_ring

/-! ### 3. The fundamental theorem of algebra, by winding

  The picture: a polynomial of degree n ≥ 1 sends a huge circle to a loop that goes round zero n times (the top
  term wins) and a tiny circle round 0 to a loop near p(0) that goes round 0 times. Shrink the circle from huge to
  tiny. If the image loop never touched zero, **morph** would keep its turn count, so n = 0: a contradiction, so
  some circle's image touches zero, and that is a root.

  What is in Lean is the move chain: the frames are the image loops read on a circle of p steps; morph through the
  keyframes forces n = 0. The analytic inputs are hypotheses here, not proved: that the huge circle's loop turns n
  times, that the tiny one's turns 0 times, and that a polynomial with no root gives frames fine enough (the
  continuous morph, which needs real numbers). -/

/-- Move chain: if every frame is fine and each is a short leash from the last, the turn count of the huge circle
    (n turns) equals that of the tiny one (0 turns), so n = 0. -/
theorem fta_chain {p : Int} {m : Nat} (F : Nat → Nat → Int) (hp : 0 < p) (N : Nat) (n : Int)
    (huge : turnSum p m (F 0) = n * p) (tiny : turnSum p m (F N) = 0)
    (fine : ∀ j ≤ N, Fine p m (F j)) (leash : ∀ j < N, CloseWithinQuarterTurn p m (F j) (F (j + 1))) : n = 0 := by
  have h := equal_winding_numbers_across_frames F hp N fine leash
  rw [tiny, huge] at h
  exact (Int.mul_eq_zero.mp h.symm).resolve_right (Int.ne_of_gt hp)

/-- So for degree n ≠ 0 the frames cannot all be fine and leashed: somewhere a loop comes within a quarter-turn's
    reach of zero, which is where the root is. -/
theorem fta_root {p : Int} {m : Nat} (F : Nat → Nat → Int) (hp : 0 < p) (N : Nat) (n : Int) (hn : n ≠ 0)
    (huge : turnSum p m (F 0) = n * p) (tiny : turnSum p m (F N) = 0) :
    ¬ ((∀ j ≤ N, Fine p m (F j)) ∧ (∀ j < N, CloseWithinQuarterTurn p m (F j) (F (j + 1)))) :=
  fun ⟨f, l⟩ => hn (fta_chain F hp N n huge tiny f l)

/-- The huge circle, by **push** and **morph**: "the top term wins" says the image of the huge circle is a short leash
    from the circle C pushed through z ↦ zⁿ. Push makes that loop turn n times, morph carries the count to the image.
    So the hypothesis `huge` of `fta_chain` becomes a leash, which is the picture's actual claim. -/
theorem fta_huge {p n : Int} {m : Nat} (C G : Nat → Int) (hp : 0 < p) (hC : turnSum p m C = p)
    (hpush : ∀ i < m, Small p (n * shortStep p (C ((i + 1) % m) - C (i % m))))
    (hG : Fine p m G) (hL : CloseWithinQuarterTurn p m (fun i => n * C i) G) : turnSum p m G = n * p := by
  have hF : Fine p m (fun i => n * C i) := fun i hi => by
    show Small p (shortStep p (n * C ((i + 1) % m) - n * C (i % m)))
    rw [push_step (hpush i hi)]; exact hpush i hi
  rw [yield_equal_winding_numbers_by_pointwise_closeness_within_quarter_turn hp hF hG hL, yield_winding_number_of_loop_raised_to_power_equal_power_times_winding_number C hpush, hC]

/-! ## Part 2: standard proofs, no picture behind them -/

/-! ### 4. The geometric series: (m − 1)·(1 + m + … + m^(n−1)) = m^n − 1

  In moves: the sum is the **read** of the climb of the line y = m·x + 1 (dial m − 1, element 1), and the climb's
  **stretch** is m^n (`slope_of_circK_power_equal_power_of_slope`, **slope_of_iterated_affine_map**). Reading the same climb two ways is the whole proof. -/

/-- 1 + m·(1 + m·(… )): the geometric sum, built the way a line is applied again and again. -/
def geo (m : Int) : Nat → Int
  | 0 => 0
  | n + 1 => 1 + m * geo m n

/-- **climb**: the geometric sum is the climb of the element 1 on dial m − 1. -/
theorem geo_is_climb (m : Int) : ∀ n, geo m n = wpow (m - 1) 1 n
  | 0 => rfl
  | n + 1 => by rw [geo, wpow, geo_is_climb m n]; unfold circK; constructive_ring

/-- Move chain: read the climb by its stretch. -/
theorem geometric (m : Int) (n : Nat) : (m - 1) * geo m n = m ^ n - 1 := by
  have h := slope_of_circK_power_equal_power_of_slope (m - 1) 1 n
  rw [show 1 + (m - 1) * 1 = m by constructive_linarith] at h
  rw [geo_is_climb]; constructive_linarith

-- `geometric_plain` (Plain proof): same statement as `Moves.Showcase.geometric`, kept there (one proof per fact, Dec 17, 2026).

/-! ### 5. Cauchy–Schwarz in the plane: (ac + bd)² ≤ (a² + b²)(c² + d²)

  In moves: ac + bd is the first part of z·conj(w) for z = (a, b), w = (c, d) (the relative turn, **bend**'s
  `relative_turn`), and sizes multiply (**split**). A first part squared is at most the whole size². -/

/-- Move chain: split the size of z·conj(w), read its first part as the relative turn, bound the part by the whole (sq_le_of_add_sq_eq). -/
theorem cauchy_schwarz {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    [DecidableLE K]
    (a b c d : K) : (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have h := fst_sq_le_size2 (cmul (a, b) (conj (c, d)))
  rw [size2_cmul, relative_turn] at h
  unfold size2 conj at h; simp only at h; constructive_linarith

-- `cauchy_schwarz_plain` (Plain proof): same statement as `Moves.Showcase.cauchy_schwarz`, kept there (one proof per fact, Dec 17, 2026).

/-! ### 6. AM–GM for two numbers: 4ab ≤ (a + b)²

  In moves: a is a root of X² − (a + b)X + ab, so **yield_discriminant_sign_of_quadratic** (has-a-root setting) reads 4ab ≤ (a + b)² off it. The first version of
  this page (Dec 10) had no move for this and named the missing one; it is now built (page 9.2.5.2, Missing). On the
  operation the same move says the stretch of a ∘ₖ b is at most a quarter of the square of the two stretches' sum
  (`yield_discriminant_sign_of_quadratic_on_slopes_of_composition`). -/

/-- Move: yield_discriminant_sign_of_quadratic, has-a-root setting, at the root a. -/
theorem am_gm {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
    [DecidableLE K] (a b : K) : 4 * (a * b) ≤ (a + b) * (a + b) := yield_discriminant_sign_of_quadratic_of_monic_root (x := a) (by constructive_ring)

-- `am_gm_plain`: same statement as `Moves.Showcase.am_gm`, kept there (one proof per fact, Dec 17, 2026).

/-! ### 7. √2 is not a fraction

  The proof is infinite descent (a smallest counterexample would give a smaller one). The first version of this page
  had no move for it; **descent** is now built (page 9.2.5.2, Missing), and the chain below uses it. -/

theorem even_of_sq_even {p : Nat} (h : (p * p) % 2 = 0) : p % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
  · exact h0
  · rw [Nat.mul_mod, h1] at h; exact absurd h (by decide)

-- `sqrt2_plain`: same statement as `Moves.Showcase.sqrt2`, kept there (one proof per fact, Dec 17, 2026).

/-- Move: descent. If p² = 2q² with q > 0 then p = 2r, q² = 2r² and 0 < r < q: a smaller witness. -/
theorem sqrt2 : ∀ q p : Nat, 0 < q → p * p ≠ 2 * (q * q) := by
  have := yield_property_holds_nowhere_by_descent_along_well_founded_order_of_positive_whole_numbers (P := fun q => ∃ p, p * p = 2 * (q * q)) (fun q hq ⟨p, h⟩ => by
    have he : p % 2 = 0 := even_of_sq_even (p := p) (by rw [h, Nat.mul_mod_right])
    obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r := ⟨p / 2, by
      have := Nat.div_add_mod p 2; rw [he, Nat.add_zero] at this; exact this.symm⟩
    have h2 : q * q = 2 * (r * r) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
      rw [← h]; constructive_ring
    have hr : 0 < r := Nat.pos_of_ne_zero (fun hr0 => by
      have hpos := Nat.mul_pos hq hq
      rw [h2, hr0] at hpos; exact absurd hpos (by decide))
    have hrq : r < q := Nat.lt_of_not_le (fun h0 => by
      have h3 := Nat.mul_le_mul h0 h0
      rw [h2] at h3
      have h4 := Nat.mul_pos hr hr
      have h5 : r * r + r * r ≤ r * r + 0 := by rw [Nat.add_zero, ← Nat.two_mul]; exact h3
      exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le h4 (Nat.le_of_add_le_add_left h5)))
    exact ⟨r, hr, hrq, q, h2⟩)
  intro q p hq h; exact this q hq ⟨p, h⟩

end Moves.Showcase
