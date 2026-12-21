/-
  CongruenceMonoids: every arithmetical congruence monoid is the dial with its origin moved (tree 7.4.6)
  ======================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`); whole numbers (`Nat`) and integers (`Int`), no fractions or real
  numbers. Page: topics/7__pure-math/7_4_6__congruence-monoids/README.md. One rung above page 7.4.5.

  An arithmetical congruence monoid M(a, b) is {1} together with the whole numbers a, a + b, a + 2b, …, under
  multiplying, where a·a leaves remainder a mod b (so the set is closed). Page 7.4.5 met the regular one, a = 1:
  the slopes 1 + k·n of dial k. This file reads every one of them through the dial and asks what the dial can and
  can't be on whole numbers:

  1. **Every congruence monoid is a dial with its origin moved.** Write a·a = a + b·c. Then
     (a + b·x)(a + b·y) = a + b·(c + a·x + a·y + b·x·y) (`congruence_monoid_product_eq_origin_moved_composition`),
     and on the integers, moving the origin to e with b·e = 1 − a turns that rule into dial b exactly
     (`origin_moved_composition_eq_dial_after_shift`); e is its identity (`moved_origin_is_identity`).
     The origin sits on a whole number exactly when a = 1 (`moved_origin_is_whole_iff_residue_one`): the regular
     monoid is the only one whose identity is one of its own numbers; every other one has its origin at the fraction
     (1 − a)/b, between the whole numbers, which is why 1 has to be added to the set by hand.
  2. **Multiples raise the dial, and only one way.** The multiples of m on dial k compose like dial k·m:
     (m·x) ∘ₖ (m·y) = m·(x ∘ₖₘ y) (`composition_of_multiples_eq_multiple_on_product_dial`, the move
     `view_as_scaled_one_number` on whole numbers). So the multiples of k on dial k are dial k² (the next step of the
     tower 1 + kℤ ⊃ 1 + k²ℤ). Over fractions the move runs both ways (C03); over whole numbers it can't run back:
     no dial from 0 to 2 is the same monoid as any dial from 3 up, because unique splitting is carried by any
     relabelling, either way (`every_irreducible_is_prime_transfers`, `every_irreducible_is_prime_transfers_back`,
     `no_relabelling_between_low_and_high_dials`,
     `no_relabelling_from_high_to_low_dial`).

  Moves used: `Moves.Animate.view_as_scaled_one_number` (page 9.2.5.1), `CircleOp.circK_zero`. Page 7.4.5's words
  (DividesOnDial, IsIrreducibleOnDial, IsPrimeOnDial) and its unique-splitting theorem. No new moves or fields.

  Known mathematics throughout (arithmetical congruence monoids: Banister, Chaika, Chapman and Meyerson 2007;
  Baginski and Chapman 2014). The origin-moving reading and the relabelling invariant written on the dial are
  reframings.
-/
import FusedAlgebra.Topics.Lean_7_4_5__WholeNumberDial
import FusedAlgebra.Foundations.Lean_9_2_5_1__Animate
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace CongruenceMonoids

open CircleOp WholeNumberDial

/-! ## 1. Every congruence monoid is a dial with its origin moved -/

/-- **The congruence monoid's rule on positions**: the number a + b·x is called position x; multiplying two numbers
    of M(a, b) multiplies positions by x ⋆ y = c + a·x + a·y + b·x·y, where a·a = a + b·c.
    Plain words: the rule that tells you where the product of the x-th and y-th numbers of the list a, a + b, … lands.
    Formal: the transported product on ℕ under the bijection x ↦ a + b·x onto a + bℕ. At a = 1, c = 0 it is dial b,
    x + y + b·x·y. Standard terms: arithmetical congruence monoid M_{a,b} (factorisation theory). -/
def originMovedComposition (a b c x y : Nat) : Nat := c + a * x + a * y + b * x * y

/-- **Multiplying in a congruence monoid is the origin-moved rule on positions**: if a·a = a + b·c, then
    (a + b·x)(a + b·y) = a + b·(x ⋆ y). At a = 1 this is the slopes-multiply move of page 9.2.5. -/
theorem congruence_monoid_product_eq_origin_moved_composition {a b c : Nat} (hc : a * a = a + b * c) (x y : Nat) :
    (a + b * x) * (a + b * y) = a + b * originMovedComposition a b c x y := by
  unfold originMovedComposition
  rw [show (a + b * x) * (a + b * y) = a * a + b * (a * x + a * y + b * x * y) by constructive_ring, hc]
  constructive_ring

/-- **Moving the origin turns the rule into dial b exactly** (on the integers): with b·e = 1 − a,
    x ⋆ y − e = (x − e) ∘_b (y − e). The positions measured from e compose on dial b. -/
theorem origin_moved_composition_eq_dial_after_shift {a b c e : Int} (hb : b ≠ 0) (hc : a * a = a + b * c)
    (he : b * e = 1 - a) (x y : Int) :
    c + a * x + a * y + b * x * y - e = circK b (x - e) (y - e) := by
  apply Int.eq_of_mul_eq_mul_left hb
  rw [circK_def]; constructive_arith

/-- **The moved origin is the identity**: x ⋆ e = x on the integers. -/
theorem moved_origin_is_identity {a b c e : Int} (hb : b ≠ 0) (hc : a * a = a + b * c) (he : b * e = 1 - a)
    (x : Int) : c + a * x + a * e + b * x * e = x := by
  have h := origin_moved_composition_eq_dial_after_shift hb hc he x e
  rw [Int.sub_self, CircleOp.circK_zero] at h
  constructive_linarith

/-- **The origin sits on a whole number exactly at residue 1**: for a residue 1 ≤ a ≤ b, an integer e with
    b·e = 1 − a exists exactly when a = 1. So the regular congruence monoid 1 + bℕ (dial b of page 7.4.5) is the
    only one whose identity is one of its own numbers; for every other residue the origin is the fraction
    (1 − a)/b, strictly between −1 and 0. -/
theorem moved_origin_is_whole_iff_residue_one {a b : Int} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∃ e : Int, b * e = 1 - a) ↔ a = 1 := by
  constructor
  · rintro ⟨e, he⟩
    rcases Int.lt_or_le e 0 with h | h
    · have : b * e ≤ b * (-1) := Int.mul_le_mul_of_nonneg_left (by constructive_linarith) (by constructive_linarith)
      constructive_linarith
    · have : 0 ≤ b * e := Int.mul_nonneg (by constructive_linarith) h
      constructive_linarith
  · rintro rfl; exact ⟨0, by simp⟩

/-! ## 2. Multiples raise the dial, and only one way -/

/-- **The multiples of m on dial k compose like dial k·m**: (m·x) ∘ₖ (m·y) = m·(x ∘ₖₘ y). This is the move
    `view_as_scaled_one_number` read on whole numbers, where it carries dial k·m into dial k but not back. -/
theorem composition_of_multiples_eq_multiple_on_product_dial (k m x y : Nat) :
    circK k (m * x) (m * y) = m * circK (k * m) x y :=
  (Moves.Animate.view_as_scaled_one_number (k * m) k m x y rfl).symm

/-- **The multiples of k on dial k are dial k²**: (k·x) ∘ₖ (k·y) = k·(x ∘ₖ² y). In slopes, 1 + k·(k·x) = 1 + k²·x:
    the next step of the tower 1 + kℤ ⊃ 1 + k²ℤ. -/
theorem multiples_of_dial_compose_on_dial_squared (k x y : Nat) :
    circK k (k * x) (k * y) = k * circK (k * k) x y :=
  composition_of_multiples_eq_multiple_on_product_dial k k x y

/-- **A relabelling between two dials**: a one-to-one, onto map f with f(x ∘ₖ y) = f(x) ∘ₖ' f(y).
    Plain words: the two dials are the same rule with the whole numbers given new names.
    Formal: a monoid isomorphism (ℕ, ∘ₖ) ≅ (ℕ, ∘ₖ'). Standard terms: isomorphism (algebra). -/
structure DialRelabelling (k k' : Nat) where
  map : Nat → Nat
  map_injective : ∀ x y, map x = map y → x = y
  map_surjective : ∀ z, ∃ x, map x = z
  map_composition : ∀ x y, map (circK k x y) = circK k' (map x) (map y)

/-- A relabelling sends the identity 0 to the identity 0. -/
theorem DialRelabelling.map_zero {k k' : Nat} (f : DialRelabelling k k') : f.map 0 = 0 := by
  obtain ⟨x, hx⟩ := f.map_surjective 0
  calc f.map 0 = circK k' (f.map 0) (f.map x) := by rw [hx, CircleOp.circK_zero]
    _ = f.map (circK k 0 x) := (f.map_composition 0 x).symm
    _ = f.map x := by rw [(CircleOp.circK_comm k 0 x).trans (CircleOp.circK_zero k x)]
    _ = 0 := hx

/-- **Unique splitting is carried by any relabelling**: if every unsplittable value is prime on dial k and dial k'
    is a relabelling of it, the same holds on dial k'. -/
theorem every_irreducible_is_prime_transfers {k k' : Nat} (f : DialRelabelling k k')
    (h : ∀ v, IsIrreducibleOnDial k v → IsPrimeOnDial k v) :
    ∀ w, IsIrreducibleOnDial k' w → IsPrimeOnDial k' w := by
  intro w hw
  obtain ⟨v, rfl⟩ := f.map_surjective w
  have h0 := f.map_zero
  -- v is unsplittable on dial k
  have hv : IsIrreducibleOnDial k v := by
    refine ⟨fun hv0 => hw.1 (by rw [hv0, h0]), fun b c hbc => ?_⟩
    rcases hw.2 (f.map b) (f.map c) (by rw [← f.map_composition, hbc]) with hb | hc
    · exact Or.inl (f.map_injective _ _ (by rw [hb, h0]))
    · exact Or.inr (f.map_injective _ _ (by rw [hc, h0]))
  obtain ⟨_, hp⟩ := h v hv
  refine ⟨hw.1, fun X Y ⟨C, hC⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := f.map_surjective X
  obtain ⟨y, rfl⟩ := f.map_surjective Y
  obtain ⟨c, rfl⟩ := f.map_surjective C
  rw [← f.map_composition, ← f.map_composition] at hC
  rcases hp x y ⟨c, f.map_injective _ _ hC⟩ with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact Or.inl ⟨f.map d, by rw [← f.map_composition, hd]⟩
  · exact Or.inr ⟨f.map d, by rw [← f.map_composition, hd]⟩

/-- **Unique splitting is carried back along any relabelling**: if every unsplittable value is prime on dial k' and
    dial k' is a relabelling of dial k, the same holds on dial k. Together with
    `every_irreducible_is_prime_transfers` this reads a relabelling both ways without building its inverse map:
    each value of dial k' is the image of some value of dial k, and that is all the proof needs, so no choice
    (Dec 18, 2026; until then the reverse direction went through an inverse map picked by `Classical.choose`). -/
theorem every_irreducible_is_prime_transfers_back {k k' : Nat} (f : DialRelabelling k k')
    (h : ∀ w, IsIrreducibleOnDial k' w → IsPrimeOnDial k' w) :
    ∀ v, IsIrreducibleOnDial k v → IsPrimeOnDial k v := by
  intro v hv
  have h0 := f.map_zero
  -- the image of v is unsplittable on dial k'
  have hw : IsIrreducibleOnDial k' (f.map v) := by
    refine ⟨fun e => hv.1 (f.map_injective _ _ (by rw [e, h0])), fun B C hBC => ?_⟩
    obtain ⟨b, rfl⟩ := f.map_surjective B
    obtain ⟨c, rfl⟩ := f.map_surjective C
    rw [← f.map_composition] at hBC
    rcases hv.2 b c (f.map_injective _ _ hBC) with hb | hc
    · exact Or.inl (by rw [hb, h0])
    · exact Or.inr (by rw [hc, h0])
  obtain ⟨_, hp⟩ := h _ hw
  refine ⟨hv.1, fun x y ⟨c, hc⟩ => ?_⟩
  rcases hp (f.map x) (f.map y) ⟨f.map c, by rw [← f.map_composition, ← f.map_composition, hc]⟩ with
    ⟨D, hD⟩ | ⟨D, hD⟩
  · obtain ⟨d, rfl⟩ := f.map_surjective D
    exact Or.inl ⟨d, f.map_injective _ _ (by rw [f.map_composition, hD])⟩
  · obtain ⟨d, rfl⟩ := f.map_surjective D
    exact Or.inr ⟨d, f.map_injective _ _ (by rw [f.map_composition, hD])⟩

/-- **No dial from 0 to 2 is a relabelling of any dial from 3 up.** Over fractions every nonzero dial is dial 1 in
    other units (C03); over whole numbers, `view_as_scaled` still carries dial k·m into dial k, but the two ends are
    different monoids whenever one is at most 2 and the other at least 3. One argument, both directions: unique
    splitting (page 7.4.5) is carried by a relabelling, in both directions. -/
theorem no_relabelling_between_low_and_high_dials {k k' : Nat} (hk : k ≤ 2) (hk' : 3 ≤ k') :
    DialRelabelling k k' → False := by
  intro f
  have := every_irreducible_is_prime_transfers f ((every_irreducible_is_prime_on_dial_iff_le_two k).2 hk)
  have := (every_irreducible_is_prime_on_dial_iff_le_two k').1 this
  constructive_linarith

/-- The same, read from the high dial: no dial from 3 up is a relabelling of a dial from 0 to 2. -/
theorem no_relabelling_from_high_to_low_dial {k k' : Nat} (hk : k ≤ 2) (hk' : 3 ≤ k') :
    DialRelabelling k' k → False := by
  intro f
  have := every_irreducible_is_prime_transfers_back f ((every_irreducible_is_prime_on_dial_iff_le_two k).2 hk)
  have := (every_irreducible_is_prime_on_dial_iff_le_two k').1 this
  constructive_linarith

end CongruenceMonoids
