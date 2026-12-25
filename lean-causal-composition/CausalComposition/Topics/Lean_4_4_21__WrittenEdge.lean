/-
  4.4.21 The written edge: uneven memory, proved
  ===============================================

  Companion: topics/4__gravity/4_4__time-study/4_4_21__written-edge/README.md and its
  checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no `sorry`. Imports Base only.

  What is proved here (the page's W labels in brackets):

    1. Every write "next = last ∘ old" reads back: from the last entry's undo and the new
       entry, the old entry comes back exactly. So the Narayana log L(t+1) = L(t) ∘ L(t−2)
       and the Fibonacci log L(t+1) = L(t) ∘ L(t−1) erase nothing, on any commutative ring
       and any dial [W1].
    2. The mirror test of checks.py, made exact. A three-entry linear write rule
       c(t+1) = a·c(t) + b·c(t−1) + g·c(t−2) with g = ±1 (so the past reads back) has the
       characteristic polynomial x³ − a x² − b x − g. The test calls it its own mirror when
       its monic reciprocal equals it, or equals the monic form of p(−x) ("undo every other
       entry"). For all integers a, b (not only −4..4):
         own mirror  ⟺  (g = −1 and b = a) or (g = +1 and b = −a)      [W7]
       so the palindromic rules are exactly the symmetric ones, and the count over
       a, b ∈ −4..4 is 18 of 162 [W7]. Narayana's rule (1, 0, 1) fails the test [W3].
    3. Every invertible two-entry rule c(t+1) = a·c(t) + g·c(t−1), g = ±1, passes the same
       test: even memory of length two is always symmetric [W6, Fibonacci among them].

  What is not proved here, and why:
    - That failing the test rules out every linear relabelling. That is the standard fact
      that similar matrices share a characteristic polynomial (the reversed rule's
      polynomial is the reciprocal); it is known linear algebra, not redone here.
    - Forward one growing mode, backward two, and the record showing its direction [W4, W5]:
      these need the roots of x³ − x² − 1 (real numbers) and stay checked results.
    - The causal-set results [W10 to W13] stay checked results.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace WrittenEdge

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

/-! ## 1. Every write reads back -/

section Law
variable {R : Type} [CommSemiring R]

/-- 1. A write `next = last ∘ old` is undone by the undo of `last`: `last' ∘ next = old`. -/
theorem write_reads_back (k last last' old : R) (h : circK k last last' = 0) :
    circK k last' (circK k last old) = old := by
  rw [← circK_assoc, circK_comm k last' last, h, circK_comm, circK_zero]

/-- The uneven (Narayana) log `L(t+1) = L(t) ∘ L(t−2)`: two logs that agree on the last three
    entries agree three back as well, as long as the middle entry has an undo. So the whole
    past is fixed by the last three entries, read back one step at a time. -/
theorem narayana_reads_back (k x0 y0 x2 x2' x3 : R) (h : circK k x2 x2' = 0)
    (hx : x3 = circK k x2 x0) (hy : x3 = circK k x2 y0) : x0 = y0 := by
  rw [← write_reads_back k x2 x2' x0 h, ← write_reads_back k x2 x2' y0 h, ← hx, ← hy]

end Law

/-! ## 2. The mirror test for three-entry rules -/

/-- The three lower coefficients of the monic polynomial x³ − a x² − b x − g. -/
def poly3 (a b g : Int) : Int × Int × Int := (-a, -b, -g)

/-- Its monic reciprocal x³ p(1/x) / p(0). Reversing gives −g x³ − b x² − a x + 1; since
    g = ±1, dividing by −g is multiplying by −g, which gives x³ + bg x² + ag x − g. -/
def recip3 (a b g : Int) : Int × Int × Int := (b * g, a * g, -g)

/-- The monic form of p(−x): −x³ − a x² + b x − g, times −1, is x³ + a x² − b x + g. -/
def neg3 (a b g : Int) : Int × Int × Int := (a, -b, g)

/-- The dividing-by-−g step in `recip3` is exact: (−g)·(−g) = 1 when g = ±1. -/
theorem recip3_monic (g : Int) (hg : g = 1 ∨ g = -1) : (-g) * (-g) = 1 := by
  rcases hg with rfl | rfl <;> decide

/-- The test of checks.py: the rule is its own mirror when the reciprocal matches p or p(−x). -/
def ownMirror (a b g : Int) : Prop := recip3 a b g = poly3 a b g ∨ recip3 a b g = neg3 a b g

instance (a b g : Int) : Decidable (ownMirror a b g) := by unfold ownMirror; infer_instance

/-- 2. For every integer a, b and g = ±1: the rule is its own mirror exactly when it is
    palindromic. -/
theorem ownMirror_iff (a b g : Int) (hg : g = 1 ∨ g = -1) :
    ownMirror a b g ↔ (g = -1 ∧ b = a) ∨ (g = 1 ∧ b = -a) := by
  unfold ownMirror recip3 poly3 neg3
  rcases hg with rfl | rfl <;>
    simp only [Prod.mk.injEq, and_true, true_and, Int.mul_one, Int.mul_neg]
  · constructor
    · rintro (⟨h1, _⟩ | ⟨_, _, h3⟩)
      · exact Or.inr h1
      · exact absurd h3 (by decide)
    · rintro (⟨h1, _⟩ | h2)
      · exact absurd h1 (by decide)
      · exact Or.inl ⟨h2, by constructive_linarith⟩
  · constructor
    · rintro (⟨h1, _⟩ | ⟨_, _, h3⟩)
      · exact Or.inl (by constructive_linarith)
      · exact absurd h3 (by decide)
    · rintro (h1 | ⟨h1, _⟩)
      · exact Or.inl ⟨by constructive_linarith, by constructive_linarith⟩
      · exact absurd h1 (by decide)

/-- Narayana's rule c(t+1) = c(t) + c(t−2), polynomial x³ − x² − 1, is not its own mirror. -/
theorem narayana_not_mirror : ¬ ownMirror 1 0 1 := by decide

/-- All the rules of the page's count: a, b ∈ −4..4 and g = ±1. -/
def rules : List (Int × Int × Int) :=
  (List.range 9).flatMap fun (i : Nat) => (List.range 9).flatMap fun (j : Nat) =>
    [(Int.ofNat i - 4, Int.ofNat j - 4, 1), (Int.ofNat i - 4, Int.ofNat j - 4, -1)]

set_option maxRecDepth 20000 in
/-- 162 rules, of which 18 are their own mirror; the other 144 show their writing direction. -/
theorem count_rules : rules.length = 162 ∧
    (rules.filter fun r => decide (ownMirror r.1 r.2.1 r.2.2)).length = 18 := by
  decide

/-! ## 3. Two-entry rules are always symmetric -/

/-- 3. Every invertible two-entry rule c(t+1) = a·c(t) + g·c(t−1), polynomial x² − a x − g,
    passes the mirror test: its monic reciprocal x² + ag x − g equals p (when g = −1) or the
    monic p(−x) = x² + a x − g (when g = +1). -/
theorem two_entry_mirror (a g : Int) (hg : g = 1 ∨ g = -1) :
    ((a * g, -g) = (-a, -g)) ∨ ((a * g, -g) = (a, -g)) := by
  rcases hg with rfl | rfl
  · right; simp
  · left; simp

end WrittenEdge
