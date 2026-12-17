/-
  FusedAlgebra.Foundations.Lean_9_2_5_3_16__GolfDyadicDial: proof golf, no halving dial of power sets on any
  well-ordered scale of sizes (tree 9.2.5.3.16)
  ==========================================================================================================

  Dec 14, 2026: written in the cloud, built on Brennan's Mac Studio and merged (f169ed0); in the library and CI.
  Page: topics/9__reviews/9_2_5__proof-moves/9_2_5_3__proof-golf/9_2_5_3_16__dyadic-dial/.

  Brennan, Dec 14, 2026 (call), on looking at each open lead now that the language exists: "Start both."
  Lead 1.4.5, the fractional power set. With choice, sizes are well-ordered, and a dial of power sets
  P^(1/2), P^(1/4), ... is impossible: the values P^(1/2^k)(x) would fall forever. Page 1.4.5 proves this with ℕ
  standing in for the sizes (`no_dyadic_dial`). Here the same argument runs once for every well-ordered scale of
  sizes, with no case split: one move, descent, does the work.

  **The move.** `yield_property_holds_nowhere_by_descent_along_well_founded_order` (page 9.2.5.2, Missing): descent with the order as a parameter, first built here as
  descent along well-founded order and merged with descent on Brennan's review (Dec 14, 2026: "Merge all three").

  Known math: the ZFC obstruction is the standard well-ordering argument (page 1.4.5, finding 3). What is new here
  is only that it is written once, in moves, for every well-ordered scale.

  Core Lean only, no `sorry`.
-/
import FusedAlgebra.Foundations.Lean_9_2_5_2__Missing

namespace Moves.ProofGolf.DyadicDial

/-- A scale of sizes: `lt` strict and well-founded (every falling chain stops), `le` the matching weak order, any two
    sizes compared. Cardinals under choice are one; ℕ is another. -/
structure WellOrderedSizes (α : Type) where
  /-- **le**: at most, between two sizes.
      Plain words: One size is at most another.
      Formal: le : α → α → Prop, the weak order matching `lt` (`lt_or_ge`, `lt_of_lt_of_le`).
      Standard terms: ≤ (order theory); non-strict comparison (computer science). -/
  le : α → α → Prop
  /-- **lt**: strictly below, between two sizes.
      Plain words: One size is strictly smaller than another.
      Formal: lt : α → α → Prop, well-founded (`wf`); any two sizes compare: lt x y ∨ le y x.
      Standard terms: < (order theory); strict comparison (computer science). -/
  lt : α → α → Prop
  /-- **wf**: no endless strictly falling run.
      Plain words: You can't keep finding a strictly smaller size forever; every falling chain stops.
      Formal: WellFounded lt.
      Standard terms: well-founded relation (set theory); terminating descent (computer science). -/
  wf : WellFounded lt
  lt_or_ge : ∀ x y, lt x y ∨ le y x
  lt_of_lt_of_le : ∀ {x y z}, lt x y → le y z → lt x z

/-- No size is smaller than itself: descent with P x = lt x x. -/
theorem WellOrderedSizes.irrefl {α : Type} (S : WellOrderedSizes α) (x : α) : ¬ S.lt x x :=
  Moves.Missing.yield_property_holds_nowhere_by_descent_along_well_founded_order S.wf (P := fun y => S.lt y y) (fun y hy => ⟨y, hy, hy⟩) x

/-- In a halving dial (level k + 1 composed with itself is level k, every level monotone, the top level strictly
    growing, as Cantor's X < P(X)), every level strictly grows. -/
theorem dial_levels_grow {α : Type} (S : WellOrderedSizes α) (F : Nat → α → α)
    (mono : ∀ k x y, S.le x y → S.le (F k x) (F k y))
    (half : ∀ k x, F (k + 1) (F (k + 1) x) = F k x)
    (grow : ∀ x, S.lt x (F 0 x)) : ∀ k x, S.lt x (F k x) := by
  intro k
  induction k with
  | zero => exact grow
  | succ k ih =>
    intro x
    cases S.lt_or_ge x (F (k + 1) x) with
    | inl hlt => exact hlt
    | inr hge =>
      exfalso
      have h1 : S.le (F (k + 1) (F (k + 1) x)) (F (k + 1) x) := mono (k + 1) _ _ hge
      have h2 := ih x
      rw [← half k x] at h2
      exact S.irrefl x (S.lt_of_lt_of_le (S.lt_of_lt_of_le h2 h1) hge)

/-- **No halving dial of power sets on well-ordered sizes.** The values F k x₀ would fall forever, and descent says a
    well-ordered scale has no endless way down. One argument for every scale at once. -/
theorem no_dyadic_dial_on_well_ordered_sizes {α : Type} (S : WellOrderedSizes α) (start : α) (F : Nat → α → α)
    (mono : ∀ k x y, S.le x y → S.le (F k x) (F k y))
    (half : ∀ k x, F (k + 1) (F (k + 1) x) = F k x)
    (grow : ∀ x, S.lt x (F 0 x)) : False := by
  have levels := dial_levels_grow S F mono half grow
  have fall : ∀ k, S.lt (F (k + 1) start) (F k start) := by
    intro k
    have h := levels (k + 1) (F (k + 1) start)
    rw [half k start] at h
    exact h
  refine Moves.Missing.yield_property_holds_nowhere_by_descent_along_well_founded_order S.wf (P := fun x => ∃ k, F k start = x) ?_ (F 0 start) ⟨0, rfl⟩
  intro x hx
  obtain ⟨k, rfl⟩ := hx
  exact ⟨F (k + 1) start, fall k, k + 1, rfl⟩

/-- ℕ as a scale of sizes. -/
def natSizes : WellOrderedSizes Nat where
  le := fun x y => x ≤ y
  lt := fun x y => x < y
  wf := Nat.lt_wfRel.wf
  lt_or_ge := fun x y => Nat.lt_or_ge x y
  lt_of_lt_of_le := fun h₁ h₂ => Nat.lt_of_lt_of_le h₁ h₂

/-- Page 1.4.5's `no_dyadic_dial`, recovered as the ℕ setting. -/
theorem no_dyadic_dial_nat (F : Nat → Nat → Nat)
    (mono : ∀ k x y, x ≤ y → F k x ≤ F k y)
    (half : ∀ k x, F (k + 1) (F (k + 1) x) = F k x)
    (grow : ∀ x, x < F 0 x) : False :=
  no_dyadic_dial_on_well_ordered_sizes natSizes 0 F mono half grow

end Moves.ProofGolf.DyadicDial
