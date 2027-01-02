/-
  3.3.3.3 Is the product forced? Flagged axiom 7 from the operation
  ==================================================================

  Companion: topics/3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/README.md and its checks.py.
  Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Imports the core where order matters (0.4.4).

  Setting. Two cells with values in rings A and B. A joint is a ring J with maps f : A → J and g : B → J. The page asks
  four things of a joint, each in the operation's words (R1 to R4); this file proves the algebra behind them, which is
  what the tensor product's universal property rests on. Everything here is known algebra; the reading is new.

    1. hom_multiplies (R1): a map that adds, scales by the dial and carries the operation multiplies, wherever the dial
       can be cancelled.
    2. wall_absorbs_iff_unit (R2): the image w of a cell's wall (k·w = −f(1)) absorbs every joint value,
       w ∘ x = w, exactly when f(1) = 1. So "a cell's wall is a wall of the whole" rules out the side-by-side sum.
    3. order_free_iff, order_free_of_commute (R3): two values compose the same either way round exactly when
       k·ab = k·ba; commuting values always do. "No fact of order between cells" is commuting images.
    4. joint_mul: with commuting images, products obey (fa · gb)(fa' · gb') = (fa · fa')(gb · gb'), the
       multiplication of A ⊗ B. joint_lift: the lift joins them, 1 + k(fa ∘ gb) = (1 + k·fa)(1 + k·gb).
    5. split_* (complex cells): two commuting quarter turns iA, iB (iA² = iB² = −1) give u = iA·iB with u² = 1, so
       p = 1 − u and q = 1 + u split the pair (p² = 2p, q² = 2q, pq = 0, p + q = 2); on p the two quarter turns are the
       same (iA·p = iB·p), on q opposite (iA·q = −(iB·q)). Stated in a commutative ring: the ring the two commuting
       quarter turns make is commutative.

  Not proved here: the universal property itself (core Lean has no tensor product), the double centraliser theorem
  (checked numerically, T3), the dimension counts, and the infinite case (where the forcing fails: Tsirelson's problem).
-/
import FusedAlgebra.Topics.Lean_0_4_4__LawNonComm
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace ProductForced

open Lean.Grind
open CircleOp.LawNonComm (circN circN_eq_add_add_mul)

set_option linter.unusedSectionVars false

section Noncomm
variable {J : Type} [Ring J]

/-- 1. (R1) A map that adds, takes the dial to the dial and carries the operation also multiplies,
    wherever the dial can be cancelled. -/
theorem hom_multiplies {A : Type} [Ring A] (f : A → J) (kA : A) (kJ : J)
    (hadd : ∀ x y : A, f (x + y) = f x + f y) (hs : ∀ x : A, f (kA * x) = kJ * f x)
    (hcancel : ∀ u v : J, kJ * u = kJ * v → u = v) (a b : A)
    (h : f (circN kA a b) = circN kJ (f a) (f b)) : f (a * b) = f a * f b := by
  apply hcancel
  simp only [circN_eq_add_add_mul] at h
  rw [hadd, hadd, Semiring.mul_assoc kA a b, hs, Semiring.mul_assoc kJ (f a) (f b)] at h
  constructive_arith

/-- 2. (R2) Let w be where a cell's wall lands, so k·w = −e with e = f(1). Then w absorbs every joint value exactly
    when e is the joint's 1. -/
theorem wall_absorbs_iff_unit (k w e : J) (hkw : k * w = -e) :
    (∀ x : J, circN k w x = w) ↔ e = 1 := by
  constructor
  · intro h
    have h1 := h 1
    simp only [circN_eq_add_add_mul] at h1
    rw [hkw, Semiring.mul_one] at h1
    constructive_arith
  · intro he x
    simp only [circN_eq_add_add_mul]
    rw [hkw, he, OrderedFieldFacts.neg_mul, Semiring.one_mul]
    constructive_arith

/-- 3. (R3) Two values compose the same either way round exactly when k·ab = k·ba. -/
theorem order_free_iff (k a b : J) : circN k a b = circN k b a ↔ k * (a * b) = k * (b * a) := by
  simp only [circN_eq_add_add_mul]
  rw [Semiring.mul_assoc k a b, Semiring.mul_assoc k b a]
  constructor
  · intro h; constructive_arith
  · intro h; rw [h]; constructive_arith

/-- 3a. Values that commute (two cells with no fact of order between them) compose the same either way round. -/
theorem order_free_of_commute (k a b : J) (hc : a * b = b * a) : circN k a b = circN k b a := by
  rw [order_free_iff, hc]

/-- 4. With commuting images, the joint's products multiply like the tensor product's:
    (fa · gb)(fa' · gb') = (fa · fa')(gb · gb'). -/
theorem joint_mul (fa fa' gb gb' : J) (hc : gb * fa' = fa' * gb) :
    (fa * gb) * (fa' * gb') = (fa * fa') * (gb * gb') := by
  rw [Semiring.mul_assoc fa gb (fa' * gb'), ← Semiring.mul_assoc gb fa' gb', hc,
    Semiring.mul_assoc fa' gb gb', ← Semiring.mul_assoc fa fa' (gb * gb')]

-- `joint_lift` (4a): same statement as `CircleOp.LawNonComm.lift`, kept there (one proof per fact, Dec 17, 2026).

/-- 4b. With commuting images the joined slopes commute too: order between the two cells drops out of the lift. -/
theorem joined_slopes_commute (k fa gb : J) (hk : ∀ x : J, k * x = x * k) (hc : fa * gb = gb * fa) :
    (1 + k * fa) * (1 + k * gb) = (1 + k * gb) * (1 + k * fa) := by
  rw [← CircleOp.LawNonComm.lift k fa gb hk, ← CircleOp.LawNonComm.lift k gb fa hk, order_free_of_commute k fa gb hc]

end Noncomm

section Complex
variable {J : Type} [CommRing J]

/-- 5. Two commuting quarter turns: u = iA · iB squares to 1. -/
theorem split_square_one (iA iB : J) (hA : iA * iA = -1) (hB : iB * iB = -1) :
    (iA * iB) * (iA * iB) = 1 := by
  have e : (iA * iB) * (iA * iB) = (iA * iA) * (iB * iB) := by constructive_ring
  rw [e, hA, hB]; constructive_ring

/-- 5a. p = 1 − u is twice an idempotent: p² = p + p. -/
theorem split_idem_same (iA iB : J) (hA : iA * iA = -1) (hB : iB * iB = -1) :
    (1 - iA * iB) * (1 - iA * iB) = (1 - iA * iB) + (1 - iA * iB) := by
  have e : (1 - iA * iB) * (1 - iA * iB) = 1 - iA * iB - iA * iB + (iA * iB) * (iA * iB) := by constructive_ring
  rw [e, split_square_one iA iB hA hB]; constructive_ring

/-- 5b. q = 1 + u is twice an idempotent: q² = q + q. -/
theorem split_idem_opp (iA iB : J) (hA : iA * iA = -1) (hB : iB * iB = -1) :
    (1 + iA * iB) * (1 + iA * iB) = (1 + iA * iB) + (1 + iA * iB) := by
  have e : (1 + iA * iB) * (1 + iA * iB) = 1 + iA * iB + iA * iB + (iA * iB) * (iA * iB) := by constructive_ring
  rw [e, split_square_one iA iB hA hB]; constructive_ring

/-- 5c. The two halves don't overlap: p · q = 0. -/
theorem split_orth (iA iB : J) (hA : iA * iA = -1) (hB : iB * iB = -1) :
    (1 - iA * iB) * (1 + iA * iB) = 0 := by
  have e : (1 - iA * iB) * (1 + iA * iB) = 1 - (iA * iB) * (iA * iB) := by constructive_ring
  rw [e, split_square_one iA iB hA hB]; constructive_ring

/-- 5d. On the half p the two quarter turns are the same: iA · p = iB · p. -/
theorem split_same (iA iB : J) (hA : iA * iA = -1) (hB : iB * iB = -1) :
    iA * (1 - iA * iB) = iB * (1 - iA * iB) := by
  have l : iA * (1 - iA * iB) = iA - (iA * iA) * iB := by constructive_ring
  have r : iB * (1 - iA * iB) = iB - iA * (iB * iB) := by constructive_ring
  rw [l, r, hA, hB]; constructive_ring

/-- 5e. On the half q they are opposite: iA · q = −(iB · q). -/
theorem split_opposite (iA iB : J) (hA : iA * iA = -1) (hB : iB * iB = -1) :
    iA * (1 + iA * iB) = -(iB * (1 + iA * iB)) := by
  have l : iA * (1 + iA * iB) = iA + (iA * iA) * iB := by constructive_ring
  have r : iB * (1 + iA * iB) = iB + iA * (iB * iB) := by constructive_ring
  rw [l, r, hA, hB]; constructive_ring

end Complex

/-! ## Round 2 (Dec 3, 2026): deriving the two readings

  6. rezero_invisible_iff, commute_add, commute_neg, commute_smul, order_free_from_frames: R3 from local frames. A re-zero
     of cell A's frame is a turn at A (axiom 6: multiplication by a value u with an inverse). Axiom 2 says the frame is
     A's own, so the re-zero can't change B's value: u · gb · u⁻¹ = gb. That holds exactly when u and gb commute, and
     commuting passes to sums and real multiples, so once the re-zeros span A's values (they do when the frame is a clock
     and rulers, checked T8), every value of A commutes with every value of B: R3.
  7. additive_of_flat_dial, carries_every_dial: linearity is the same as keeping the dial. A map that carries the
     operation on the flat dial (k = 0, plain adding) adds; a map that adds and multiplies carries the operation on every
     dial. So "the joint places a cell the same way whatever the dial" is exactly linearity (given the rest of R1).
-/
section Round2
variable {J : Type} [Ring J]

/-- 6. A re-zero at cell A by a turn u (inverse ui) leaves B's value gb unchanged exactly when u and gb commute. -/
theorem rezero_invisible_iff (u ui gb : J) (h1 : u * ui = 1) (h2 : ui * u = 1) :
    u * gb * ui = gb ↔ u * gb = gb * u := by
  constructor
  · intro h
    calc u * gb = (u * gb * ui) * u := by rw [Semiring.mul_assoc (u * gb) ui u, h2, Semiring.mul_one]
      _ = gb * u := by rw [h]
  · intro h
    rw [h, Semiring.mul_assoc gb u ui, h1, Semiring.mul_one]

/-- 6a. Commuting with B's value passes to sums. -/
theorem commute_add (x y gb : J) (hx : x * gb = gb * x) (hy : y * gb = gb * y) :
    (x + y) * gb = gb * (x + y) := by
  rw [Semiring.right_distrib, Semiring.left_distrib, hx, hy]

/-- 6b. ... to negatives. -/
theorem commute_neg (x gb : J) (hx : x * gb = gb * x) : (-x) * gb = gb * (-x) := by
  rw [OrderedFieldFacts.neg_mul, OrderedFieldFacts.mul_neg, hx]

/-- 6c. ... and to multiples by a number that commutes with everything. -/
theorem commute_smul (c x gb : J) (hc : c * gb = gb * c) (hx : x * gb = gb * x) :
    (c * x) * gb = gb * (c * x) := by
  rw [Semiring.mul_assoc, hx, ← Semiring.mul_assoc, hc, Semiring.mul_assoc]

/-- 6d. R3 from local frames: if a = c·u + d·v with re-zeros u, v that B can't see, and the placement f adds and
    sends the numbers c, d to numbers, then B's value commutes with f a. (Longer sums go the same way, a term at a time.) -/
theorem order_free_from_frames {A : Type} [Ring A] (f : A → J) (hadd : ∀ x y : A, f (x + y) = f x + f y)
    (c d u v : A) (cJ dJ gb : J) (hc : f (c * u) = cJ * f u) (hd : f (d * v) = dJ * f v)
    (hcc : cJ * gb = gb * cJ) (hdc : dJ * gb = gb * dJ)
    (hu : f u * gb = gb * f u) (hv : f v * gb = gb * f v) :
    f (c * u + d * v) * gb = gb * f (c * u + d * v) := by
  rw [hadd, hc, hd]
  exact commute_add _ _ gb (commute_smul _ _ gb hcc hu) (commute_smul _ _ gb hdc hv)

/-- 7. A map that carries the operation on the flat dial (k = 0, plain adding) adds. -/
theorem additive_of_flat_dial {A : Type} [Ring A] (f : A → J)
    (h : ∀ a b : A, f (circN 0 a b) = circN 0 (f a) (f b)) (a b : A) : f (a + b) = f a + f b := by
  have e := h a b
  simp only [circN_eq_add_add_mul] at e
  rw [Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul, Semiring.add_zero,
    Semiring.add_zero] at e
  exact e

/-- 7a. A map that adds, multiplies and takes the dial to the dial carries the operation on every dial: so for a map
    that carries the operation, adding is the same as not depending on the dial. -/
theorem carries_every_dial {A : Type} [Ring A] (f : A → J) (hadd : ∀ x y : A, f (x + y) = f x + f y)
    (hmul : ∀ x y : A, f (x * y) = f x * f y) (k : A) (kJ : J) (hs : ∀ x : A, f (k * x) = kJ * f x) (a b : A) :
    f (circN k a b) = circN kJ (f a) (f b) := by
  simp only [circN_eq_add_add_mul]
  rw [hadd, hadd, hmul, hs]

end Round2

/-! ### Round 3: units make the joint blind to the dial

A dial is a choice of units (C03; 4.4.29.37 cell by cell). Unit changes alone rule nothing out: any rule written on
each dial as φ(k·a)/k treats every unit alike (the det map is one). Ask it of the values instead: one rule on every
dial, so halving a cell's values halves their place in the joint, `f (h * x) = hJ * f x` with h + h = 1. That alone does not make f add (a map can scale
correctly along every ray and still bend between rays). But together with carrying the operation on one dial it does:
`additive_of_units`. The proof walks from a to b along the operation, a ∘ c = b, and checks the halfway point
a ∘ (h c), which lands at h (a + b); the step needs 1 + k·a to be invertible so that such a c exists. -/
section Round3
variable {A J : Type} [Ring A] [Ring J]

/-- Two halves make a whole: h·x + h·x = x when h + h = 1. -/
theorem two_halves (h x : J) (hh : h + h = 1) : h * x + h * x = x := by
  rw [← Semiring.right_distrib, hh, Semiring.one_mul]

/-- (p + q) + (p + q) = (p + p) + (q + q). -/
theorem add_shuffle (p q : J) : (p + q) + (p + q) = (p + p) + (q + q) := by
  calc (p + q) + (p + q) = p + (q + (p + q)) := Semiring.add_assoc p q (p + q)
    _ = p + ((q + p) + q) := by rw [Semiring.add_assoc q p q]
    _ = p + ((p + q) + q) := by rw [Semiring.add_comm q p]
    _ = p + (p + (q + q)) := by rw [Semiring.add_assoc p q q]
    _ = (p + p) + (q + q) := (Semiring.add_assoc p p (q + q)).symm

/-- A central half moves through a triple product: (k·a)(h·c) = h·(k·a·c). -/
theorem half_through {R : Type} [Ring R] (h k a c : R) (hc : ∀ x : R, h * x = x * h) :
    k * a * (h * c) = h * (k * a * c) := by
  rw [← Semiring.mul_assoc (k * a) h c, ← hc (k * a), Semiring.mul_assoc h (k * a) c]

/-- **Units plus one dial give adding.** A placement f that carries the operation on dial k (to dial kJ) and that
halving commutes with (f (h x) = hJ f x, h and hJ central halves) adds on any pair a, b that the operation joins,
a ∘ₖ c = b for some c (always so when 1 + k·a is invertible: c = (1 + k·a)⁻¹(b − a)). -/
theorem additive_of_units (f : A → J) (k h : A) (kJ hJ : J)
    (hh : h + h = 1) (hhJ : hJ + hJ = 1)
    (hc : ∀ x : A, h * x = x * h) (hcJ : ∀ y : J, hJ * y = y * hJ)
    (hom : ∀ x : A, f (h * x) = hJ * f x)
    (dial : ∀ x y : A, f (circN k x y) = circN kJ (f x) (f y))
    (a b c : A) (hab : a + (1 + k * a) * c = b) :
    f (a + b) = f a + f b := by
  -- the step from a to b: a ∘ c = b
  have e1 : a + c + k * a * c = b := by
    rw [← hab, Semiring.right_distrib, Semiring.one_mul, Semiring.add_assoc]
  have f1 : f b = f a + f c + kJ * f a * f c := by
    have t := dial a c
    simp only [circN_eq_add_add_mul] at t
    rw [e1] at t
    exact t
  -- the halfway step lands at h (a + b)
  have e2 : a + h * c + k * a * (h * c) = h * (a + b) := by
    calc a + h * c + k * a * (h * c) = (h * a + h * a) + h * c + h * (k * a * c) := by
          rw [two_halves h a hh, half_through h k a c hc]
      _ = h * a + ((h * a + h * c) + h * (k * a * c)) := by
          rw [Semiring.add_assoc (h * a + h * a) (h * c) _, Semiring.add_assoc (h * a) (h * a) _,
            Semiring.add_assoc (h * a) (h * c) _]
      _ = h * a + h * (a + c + k * a * c) := by
          rw [Semiring.left_distrib h (a + c) (k * a * c), Semiring.left_distrib h a c]
      _ = h * a + h * b := by rw [e1]
      _ = h * (a + b) := (Semiring.left_distrib h a b).symm
  have f2 : hJ * f (a + b) = f a + hJ * (f c + kJ * f a * f c) := by
    have t := dial a (h * c)
    simp only [circN_eq_add_add_mul] at t
    rw [e2, hom, hom] at t
    rw [t, half_through hJ kJ (f a) (f c) hcJ, Semiring.left_distrib hJ (f c) _, Semiring.add_assoc]
  calc f (a + b) = hJ * f (a + b) + hJ * f (a + b) := (two_halves hJ _ hhJ).symm
    _ = (f a + hJ * (f c + kJ * f a * f c)) + (f a + hJ * (f c + kJ * f a * f c)) := by rw [f2]
    _ = (f a + f a) + (hJ * (f c + kJ * f a * f c) + hJ * (f c + kJ * f a * f c)) := add_shuffle _ _
    _ = (f a + f a) + (f c + kJ * f a * f c) := by rw [two_halves hJ _ hhJ]
    _ = f a + f b := by
        rw [f1, Semiring.add_assoc (f a) (f a) _, Semiring.add_assoc (f a) (f c) _]

end Round3

/-! ### Round 4: halving and adding are the same thing

Halving (`f (h * x) = hJ * f x`, with `h + h = 1`) gives adding on a carried map (`additive_of_units`); adding gives
halving back with no dial at all. So the reading axiom 7 rests on is exactly adding. Whether the operation and the
other axioms force it is a separate question; the page's checks find a map that carries the operation, keeps every
value and keeps numbers as numbers, yet does not halve (it jumps at the wall), so they do not, unless values pass
smoothly through the wall. -/
section Round4
variable {A J : Type} [Ring A] [Ring J]
theorem halving_of_additive (f : A → J) (h : A) (hJ : J) (hh : h + h = 1) (hhJ : hJ + hJ = 1)
    (add : ∀ x y : A, f (x + y) = f x + f y) (x : A) : f (h * x) = hJ * f x := by
  have e : f x = f (h * x) + f (h * x) := by rw [← add, two_halves h x hh]
  rw [e, Semiring.left_distrib, ← Semiring.right_distrib, hhJ, Semiring.one_mul]
end Round4

end ProductForced
