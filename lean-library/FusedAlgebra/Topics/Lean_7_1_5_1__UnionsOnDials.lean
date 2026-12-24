/-
  FusedAlgebra.Topics.Lean_7_1_5_1__UnionsOnDials: every union sits on a dial (tree 7.1.5.1, Dec 22, 2026)
  ========================================================================================================

  Core Lean 4 only (no mathlib, no `sorry`, no real numbers, no choice). Page:
  topics/7__pure-math/7_1_5__category-theory/7_1_5_1__sets-from-operation/README.md. The companion file
  `Lean_7_1_5_1__SetsFromOperation.lean` has picks, products, units and division.

  **The one assumption.** A set is a yes-or-no test on points, and a size is anything that adds over sets that share
  no point (`AdditiveContent.size_union_of_disjoint`). Counting is such a size; so are weighing, area and chance.
  Everything about unions below is proved once from that rule, for whole numbers, fractions and any other values the
  operation runs on; counting is then one case and infinite sets another.

  **The picture.** Two overlapping sheets of paper. Their areas add to more than they cover, by exactly the part they
  share: |A ∪ B| + |A ∩ B| = |A| + |B|. The operation adds a cross term k·a·b to a + b, so the union sits on the dial
  where the cross term takes the shared part away again: |A ∩ B| + k·a·b = 0.

    1. Sets as tests, and sizes that add (`AdditiveContent`).
    2. Two sets: which dial a union sits on (`size_union_on_dial_iff`), the overlap dial, disjoint and nested sets, and
       the window the overlap can sit in.
    3. Inside a universe of size N, sets that are independent: union at the dial whose wall is N, symmetric difference
       at twice that dial, the slope as the share left outside.
    4. Three sets: one dial chains three exactly when the triple overlap is k²·a·b·c.
    5. Counting finite lists, and product-shaped (cylinder) sets.
    6. Infinite sets: repeating patterns on the whole numbers, sized by one period.
    7. Two misses, kept, as counterexamples on four points.
    8. Subsets of two lists put together.

  Known mathematics throughout: inclusion–exclusion, finitely additive measures (contents), independence, Fréchet's
  bounds (1951). Reading each on the dial, with the wall as the universe, is ours. The statements were first proved with
  Mathlib (lean-library-mathlib/FusedAlgebra/Topics/SetsFromOperation.lean); the Mathlib name is given where it differs.

  **The split, not a correction.** Every result about two sets starts from their three distinct pieces: what only A
  has, what only B has, and what both share (`size_union_eq_pieces`). No point lies in two pieces, so their sizes just
  add and nothing is counted twice. On a list of points the pieces are the level sets of the key x ↦ (A x, B x), and
  the union's count is the total of the slices' counts (partition into level sets, then the total over its slices, page
  9.2.5.1); for measured sets, which can't be listed point by point, the one rule does the same job.
  The dial is then plain algebra on the pieces (`pieces_on_dial_iff`): the operation adds a and b, in which the shared
  piece sits twice, and the dial is where the cross term k·a·b takes the second one away. (Brennan, Dec 22, 2026, on
  the earlier move that started from the doubled count and corrected it: "I'd rather it be more of a more fundamental
  kind of set operation there".)

  Moves used: partition into level sets and yield aggregate equal by levelwise composition (candidates, page 9.2.5.1),
  yield composition with absorbing element equal absorbing element. New fields: `AdditiveContent.size`,
  `AdditiveContent.measured`.
-/
import FusedAlgebra.Topics.Lean_7_1_5_1__SetsFromOperation
import FusedAlgebra.Topics.Lean_7_5_1__Combinatorics
import FusedAlgebra.Foundations.Lean_9_2_5__ProofMoves
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates
import FusedAlgebra.Foundations.Lean_9_2_5_1__LevelSets
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SetsFromOperation
open CircleOp Lean.Grind Moves Moves.Borrowed

attribute [local instance] Lean.Grind.Semiring.natCast

variable {Ω : Type}

/-! ## 1. Sets as tests, and sizes that add -/

/-- The union of two tests: yes when either says yes. -/
scoped instance testUnion : Union (Ω → Bool) := ⟨fun A B x => A x || B x⟩
/-- The intersection of two tests: yes when both say yes. -/
scoped instance testInter : Inter (Ω → Bool) := ⟨fun A B x => A x && B x⟩
/-- The difference of two tests: yes when the first says yes and the second no. -/
scoped instance testDiff : SDiff (Ω → Bool) := ⟨fun A B x => A x && !B x⟩

/-- The symmetric difference: in one of the two, not both. -/
def symmDiff (A B : Ω → Bool) : Ω → Bool := (A \ B) ∪ (B \ A)

/-- **A size that adds over sets sharing no point**, carried with the sets it measures.
    Plain words: a way of saying how big a set is, with one rule: put two sets side by side with nothing in common, and
    the size of the whole is the two sizes added. Counting, weighing, area and chance all do this.
    Formal: a family of tests closed under union and difference (a ring of sets) with a finitely additive function to
    a commutative semiring R. Only `measured` sets need a size, so spaces where some sets have none are allowed.
    Standard terms: content, finitely additive measure (measure theory; Mathlib `MeasureTheory.AddContent`); additive
    aggregate, SUM over disjoint partitions (SQL); extensive quantity, such as mass or charge (physics). -/
structure AdditiveContent (Ω R : Type) [CommSemiring R] where
  /-- **size**: how big a set is.
      Plain words: the number the measuring gives a set.
      Formal: the value μ(A) in R; meaningful for sets in `measured`.
      Standard terms: measure (mathematics); cardinality (finite sets); probability; mass, area (physics, graphics). -/
  size : (Ω → Bool) → R
  /-- **measured**: which sets have a size.
      Plain words: the sets this way of measuring can handle.
      Formal: membership in the ring of sets the content is defined on.
      Standard terms: measurable sets (measure theory); events (probability). -/
  measured : (Ω → Bool) → Prop
  /-- The union of two measured sets is measured. -/
  measured_union : ∀ {A B}, measured A → measured B → measured (A ∪ B)
  /-- What is left of a measured set after taking a measured set away is measured. -/
  measured_diff : ∀ {A B}, measured A → measured B → measured (A \ B)
  /-- **The one rule**: sizes add over sets with no point in common. Shape: two pieces laid side by side. -/
  size_union_of_disjoint : ∀ {A B}, measured A → measured B → (∀ x, A x = true → B x = false) →
    size (A ∪ B) = size A + size B

namespace AdditiveContent

section Semiring
variable {R : Type} [CommSemiring R] (μ : AdditiveContent Ω R) {A B U : Ω → Bool}

/-- The shared part is what is left of A after taking away what only A has. -/
theorem inter_eq_diff_diff (A B : Ω → Bool) : A ∩ B = A \ (A \ B) := by
  funext x; show (A x && B x) = (A x && !(A x && !B x)); cases A x <;> cases B x <;> rfl

/-- The shared part of two measured sets is measured. -/
theorem measured_inter (hA : μ.measured A) (hB : μ.measured B) : μ.measured (A ∩ B) := by
  rw [inter_eq_diff_diff]; exact μ.measured_diff hA (μ.measured_diff hA hB)

/-- **Cut A along B**: |A| = |A \ B| + |A ∩ B|. Shape: the edge of B cuts A into the part outside B and the part inside. -/
theorem size_eq_diff_add_inter (hA : μ.measured A) (hB : μ.measured B) :
    μ.size A = μ.size (A \ B) + μ.size (A ∩ B) := by
  rw [← μ.size_union_of_disjoint (μ.measured_diff hA hB) (μ.measured_inter hA hB)]
  · congr 1; funext x; show A x = ((A x && !B x) || (A x && B x)); cases A x <;> cases B x <;> rfl
  · intro x; show (A x && !B x) = true → (A x && B x) = false; cases A x <;> cases B x <;> decide

/-- **Cut the union along B**: |A ∪ B| = |A \ B| + |B|. Shape: lay B down whole, then the part of A that sticks out. -/
theorem size_union_eq_diff_add (hA : μ.measured A) (hB : μ.measured B) :
    μ.size (A ∪ B) = μ.size (A \ B) + μ.size B := by
  rw [← μ.size_union_of_disjoint (μ.measured_diff hA hB) hB]
  · congr 1; funext x; show (A x || B x) = ((A x && !B x) || B x); cases A x <;> cases B x <;> rfl
  · intro x; show (A x && !B x) = true → B x = false; cases A x <;> cases B x <;> decide

/-- **Cut B along A**: |B| = |B \ A| + |A ∩ B|, the shared part written as A ∩ B, as for A.
    Shape: the edge of A cuts B into the part outside A and the part inside. -/
theorem size_eq_diff_add_inter_right (hA : μ.measured A) (hB : μ.measured B) :
    μ.size B = μ.size (B \ A) + μ.size (A ∩ B) := by
  have hc : B ∩ A = A ∩ B := by funext x; exact Bool.and_comm _ _
  rw [← hc]; exact μ.size_eq_diff_add_inter hB hA

/-- **Split the union into its three distinct pieces**: |A ∪ B| = |A \ B| + |B \ A| + |A ∩ B|.
    Plain words: what only A has, what only B has, and what both share. No point is in two pieces, so the sizes just
    add, and nothing is counted twice.
    Formal: the one rule (`size_union_of_disjoint`) on pairwise disjoint pieces; on a list of points they are the level
    sets of the key x ↦ (A x, B x), with the outside (false, false) left out.
    Standard terms: a partition into atoms, or a Venn diagram's regions (mathematics); `GROUP BY (a, b)` on two flags
    (SQL); additive OR as the sum of disjoint cases (probability).
    Shape: three regions of a Venn diagram, laid side by side. -/
theorem size_union_eq_pieces (hA : μ.measured A) (hB : μ.measured B) :
    μ.size (A ∪ B) = μ.size (A \ B) + μ.size (B \ A) + μ.size (A ∩ B) := by
  rw [μ.size_union_eq_diff_add hA hB, μ.size_eq_diff_add_inter_right hA hB]; constructive_ring

/-- **The symmetric difference is the two outer pieces**: |A △ B| = |A \ B| + |B \ A|.
    Shape: the Venn diagram with its middle region left out. -/
theorem size_symmDiff_eq_pieces (hA : μ.measured A) (hB : μ.measured B) :
    μ.size (symmDiff A B) = μ.size (A \ B) + μ.size (B \ A) :=
  μ.size_union_of_disjoint (μ.measured_diff hA hB) (μ.measured_diff hB hA) (by
    intro x; show (A x && !B x) = true → (B x && !A x) = false; cases A x <;> cases B x <;> decide)

/-- **Union plus overlap is the plain sum**: |A ∪ B| + |A ∩ B| = |A| + |B|, for any two sets.
    Plain words: add the two sizes and the shared part gets counted twice, once in the union and once more.
    Formal: inclusion–exclusion for two sets, with no subtraction, so it holds for whole numbers too.
    Shape: the two cuts above, put back together. -/
theorem size_union_add_size_inter (hA : μ.measured A) (hB : μ.measured B) :
    μ.size (A ∪ B) + μ.size (A ∩ B) = μ.size A + μ.size B := by
  rw [μ.size_union_eq_diff_add hA hB, μ.size_eq_diff_add_inter hA hB]; constructive_ring

/-- **Symmetric difference plus twice the overlap is the plain sum**: |A △ B| + 2·|A ∩ B| = |A| + |B|.
    Shape: the two parts that stick out, with the shared part missing from both. -/
theorem size_symmDiff_add_two_mul_size_inter (hA : μ.measured A) (hB : μ.measured B) :
    μ.size (symmDiff A B) + 2 * μ.size (A ∩ B) = μ.size A + μ.size B := by
  rw [μ.size_symmDiff_eq_pieces hA hB, μ.size_eq_diff_add_inter hA hB, μ.size_eq_diff_add_inter_right hA hB]
  constructive_ring

/-- **A universe splits into a set and what is outside it**: |U| = |U \ A| + |A| when A lies inside U. -/
theorem size_eq_outside_add (hU : μ.measured U) (hA : μ.measured A) (hAU : ∀ x, A x = true → U x = true) :
    μ.size U = μ.size (U \ A) + μ.size A := by
  have hi : U ∩ A = A := by
    funext x; have h := hAU x; show (U x && A x) = A x; revert h; cases U x <;> cases A x <;> decide
  have h := μ.size_eq_diff_add_inter hU hA
  rwa [hi] at h

/-- **The window the overlap can sit in** (Fréchet's bounds): inside a universe U, |A| + |B| ≤ |U| + |A ∩ B|, and the
    overlap is at most |A| and at most |B|. It asks only that no measured set has a size that takes away (`hpos`).
    Plain words: two sets too big for the room must overlap by at least what doesn't fit, and can't share more than the
    smaller one.
    Formal: |A| + |B| + |U \ (A ∪ B)| = |U| + |A ∩ B| and |A ∩ B| + |A \ B| = |A|; drop the part that is not below 0.
    Shape: slide B across A inside a frame, from as far apart as the frame allows to nested. -/
theorem overlap_window [LE R] (hpos : ∀ {S}, μ.measured S → ∀ r : R, r ≤ r + μ.size S)
    (hU : μ.measured U) (hA : μ.measured A) (hB : μ.measured B)
    (hAU : ∀ x, A x = true → U x = true) (hBU : ∀ x, B x = true → U x = true) :
    μ.size A + μ.size B ≤ μ.size U + μ.size (A ∩ B) ∧ μ.size (A ∩ B) ≤ μ.size A ∧ μ.size (A ∩ B) ≤ μ.size B := by
  have hAB := μ.measured_union hA hB
  have hsub : ∀ x, (A ∪ B) x = true → U x = true := by
    intro x h
    have ha := hAU x; have hb := hBU x
    revert h ha hb; show (A x || B x) = true → _; cases A x <;> cases B x <;> cases U x <;> decide
  have hc : B ∩ A = A ∩ B := by funext x; exact Bool.and_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · have e : μ.size U + μ.size (A ∩ B) = (μ.size A + μ.size B) + μ.size (U \ (A ∪ B)) := by
      rw [← μ.size_union_add_size_inter hA hB, μ.size_eq_outside_add hU hAB hsub]; constructive_ring
    rw [e]; exact hpos (μ.measured_diff hU hAB) _
  · have e : μ.size A = μ.size (A ∩ B) + μ.size (A \ B) := by
      rw [Semiring.add_comm]; exact μ.size_eq_diff_add_inter hA hB
    have h := hpos (μ.measured_diff hA hB) (μ.size (A ∩ B)); rwa [← e] at h
  · have e : μ.size B = μ.size (A ∩ B) + μ.size (B \ A) := by
      rw [Semiring.add_comm, ← hc]; exact μ.size_eq_diff_add_inter hB hA
    have h := hpos (μ.measured_diff hB hA) (μ.size (A ∩ B)); rwa [← e] at h

end Semiring

/-! ## 2 to 4. The dial a union sits on -/

section Ring
variable {R : Type} [CommRing R] (μ : AdditiveContent Ω R) {A B C U : Ω → Bool} {k N : R}

/-- **The dial from three pieces**: with a = x + s and b = y + s (x and y what only one side has, s what both share),
    the pieces laid side by side, x + y + s, equal a ∘ₖ b exactly when s + k·a·b = 0.
    Plain words: the operation adds a and b, and the shared piece sits in both of them; the dial is the one whose cross
    term takes the second copy away, so each piece is left once.
    Formal: a ∘ₖ b = (x + y + s) + (s + k·a·b), an identity in any commutative ring, read as an equivalence.
    Shape: three regions side by side, and the rectangle k·a·b with the area of the middle one, taken away. -/
theorem pieces_on_dial_iff {x y s : R} :
    x + y + s = circK k (x + s) (y + s) ↔ s + k * (x + s) * (y + s) = 0 := by
  have key : circK k (x + s) (y + s) = (x + y + s) + (s + k * (x + s) * (y + s)) := by
    rw [circK_def]; constructive_ring
  constructor
  · intro h
    calc s + k * (x + s) * (y + s) = circK k (x + s) (y + s) - (x + y + s) := by rw [key]; constructive_ring
      _ = 0 := by rw [← h]; constructive_ring
  · intro h; rw [key, h]; constructive_ring

/-- **The outer pieces at twice the dial**: if s + k·a·b = 0, the two outer pieces x + y equal a ∘₂ₖ b.
    Shape: the cross term, doubled, takes the middle region out of both a and b. -/
theorem outer_pieces_on_double_dial {x y s : R} (h : s + k * (x + s) * (y + s) = 0) :
    x + y = circK (2 * k) (x + s) (y + s) := by
  calc x + y = (x + y) + 2 * (s + k * (x + s) * (y + s)) := by rw [h]; constructive_ring
    _ = circK (2 * k) (x + s) (y + s) := by rw [circK_def]; constructive_ring

/-- **Which dial a union sits on**: |A ∪ B| = |A| ∘ₖ |B| exactly when |A ∩ B| + k·|A|·|B| = 0.
    Plain words: split the two sets into what only A has, what only B has and what they share; the union is those
    three pieces once each, and it is the operation on the dial whose cross term takes away exactly the shared piece
    that a + b holds twice.
    Formal: an equivalence in any commutative ring; no division, so it also covers dial 0 and empty sets. From the
    split (`size_union_eq_pieces`) and the algebra on pieces (`pieces_on_dial_iff`).
    Shape: three Venn regions side by side; the rectangle k·a·b has the area of the middle one. -/
theorem size_union_on_dial_iff (hA : μ.measured A) (hB : μ.measured B) :
    μ.size (A ∪ B) = circK k (μ.size A) (μ.size B) ↔ μ.size (A ∩ B) + k * μ.size A * μ.size B = 0 := by
  rw [μ.size_union_eq_pieces hA hB, μ.size_eq_diff_add_inter hA hB, μ.size_eq_diff_add_inter_right hA hB]
  exact pieces_on_dial_iff

/-- Independence read on the dial: if N is the wall of dial k (slope 1 + k·N = 0) and the overlap is a·b/N, stated
    i·N = a·b, then the cross term cancels the overlap. Shape: the overlap has the same share of A as B has of the whole. -/
theorem overlap_cancels_of_independent {a b i : R} (hN : (view_as_affine_map k N).slope = 0) (hind : i * N = a * b) :
    i + k * a * b = 0 := by
  calc i + k * a * b = i + k * (a * b) := by constructive_ring
    _ = i * (1 + k * N) := by rw [← hind]; constructive_ring
    _ = 0 := by rw [show 1 + k * N = 0 from hN]; constructive_ring

/-- **Independent sets unite on the dial whose wall is the universe.** Two sets that meet as often as chance would have
    them, |A ∩ B|·N = |A|·|B|, have |A ∪ B| = |A| ∘ₖ |B| on the dial k with 1 + k·N = 0, which is −1/N, and −1 for a
    chance (N = 1). The sets may be infinite: only their sizes enter.
    Plain words: measured instead of counted, infinite sets unite by the same rule as finite ones.
    Formal: any additive content with values in a commutative ring; no measure theory and no limits are used.
    Shape: a vertical strip and a horizontal strip in a rectangle of area N. -/
theorem measure_union_indep (hA : μ.measured A) (hB : μ.measured B) (hN : (view_as_affine_map k N).slope = 0)
    (hind : μ.size (A ∩ B) * N = μ.size A * μ.size B) :
    μ.size (A ∪ B) = circK k (μ.size A) (μ.size B) :=
  (μ.size_union_on_dial_iff hA hB).2 (overlap_cancels_of_independent hN hind)

/-- **Their symmetric difference sits at twice that dial**, −2/N: the overlap is cut out of both strips, so the cross
    term is taken away twice. -/
theorem measure_symmDiff_indep (hA : μ.measured A) (hB : μ.measured B) (hN : (view_as_affine_map k N).slope = 0)
    (hind : μ.size (A ∩ B) * N = μ.size A * μ.size B) :
    μ.size (symmDiff A B) = circK (2 * k) (μ.size A) (μ.size B) := by
  have h0 := overlap_cancels_of_independent (k := k) hN hind
  rw [μ.size_eq_diff_add_inter hA hB, μ.size_eq_diff_add_inter_right hA hB] at h0
  rw [μ.size_symmDiff_eq_pieces hA hB, μ.size_eq_diff_add_inter hA hB, μ.size_eq_diff_add_inter_right hA hB]
  exact outer_pieces_on_double_dial h0

/-- **The slope is the share left outside.** On the dial whose wall is the universe, the slope 1 + k·|A| is −k times
    the size of what lies outside A, with −k = 1/N. So composing two independent sets multiplies slopes because it
    multiplies the shares left outside.
    Shape: the line of A flattens as A fills the universe, and is flat (the wall) when nothing is left. -/
theorem slope_eq_neg_dial_mul_outside (hU : μ.measured U) (hA : μ.measured A) (hAU : ∀ x, A x = true → U x = true)
    (hN : (view_as_affine_map k (μ.size U)).slope = 0) :
    (view_as_affine_map k (μ.size A)).slope = -k * μ.size (U \ A) := by
  have h : 1 + k * (μ.size (U \ A) + μ.size A) = 0 := by rw [← μ.size_eq_outside_add hU hA hAU]; exact hN
  show 1 + k * μ.size A = -k * μ.size (U \ A)
  calc 1 + k * μ.size A = (1 + k * (μ.size (U \ A) + μ.size A)) + -k * μ.size (U \ A) := by constructive_ring
    _ = -k * μ.size (U \ A) := by rw [h]; constructive_ring

/-- **Nested sets: the bigger set is the wall.** If A lies inside B and |B| is the wall of dial k, then the union, which
    is B, is |A| ∘ₖ |B|: the wall swallows the smaller set. -/
theorem size_union_nested (hAB : ∀ x, A x = true → B x = true) (hw : (view_as_affine_map k (μ.size B)).slope = 0) :
    μ.size (A ∪ B) = circK k (μ.size A) (μ.size B) := by
  have hu : A ∪ B = B := by
    funext x; have h := hAB x; show (A x || B x) = B x; revert h; cases A x <;> cases B x <;> decide
  rw [hu, (yield_composition_with_absorbing_element_equal_absorbing_element hw _).2]

/-- **When one dial chains three sets**: if every pair sits on dial k, the union of all three is |A| ∘ₖ |B| ∘ₖ |C|
    exactly when the part all three share has size k²·|A|·|B|·|C|, as it does for independent sets.
    Plain words: pairs that agree on a dial are not enough; the middle where all three meet has to match too.
    Shape: three sheets, whose pairwise overlaps are right and whose central patch may still be too big or too small. -/
theorem size_union_three_on_dial_iff (hA : μ.measured A) (hB : μ.measured B) (hC : μ.measured C)
    (hab : μ.size (A ∩ B) + k * μ.size A * μ.size B = 0) (hac : μ.size (A ∩ C) + k * μ.size A * μ.size C = 0)
    (hbc : μ.size (B ∩ C) + k * μ.size B * μ.size C = 0) :
    μ.size (A ∪ B ∪ C) = circK k (circK k (μ.size A) (μ.size B)) (μ.size C) ↔
      μ.size (A ∩ B ∩ C) = k * k * (μ.size A * μ.size B * μ.size C) := by
  have hu := (μ.size_union_on_dial_iff hA hB).2 hab
  rw [← hu, μ.size_union_on_dial_iff (μ.measured_union hA hB) hC]
  -- The overlap of A ∪ B with C is two pieces, A ∩ C and B ∩ C, that share the centre.
  have h1 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by funext x; exact Bool.and_or_distrib_right _ _ _
  have h2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    funext x; show ((A x && C x) && (B x && C x)) = ((A x && B x) && C x); cases A x <;> cases B x <;> cases C x <;> rfl
  have h3 := μ.size_union_add_size_inter (μ.measured_inter hA hC) (μ.measured_inter hB hC)
  rw [← h1, h2] at h3
  have key : μ.size ((A ∪ B) ∩ C) + k * μ.size (A ∪ B) * μ.size C =
      k * k * (μ.size A * μ.size B * μ.size C) - μ.size (A ∩ B ∩ C) := by
    have e : μ.size ((A ∪ B) ∩ C) = μ.size (A ∩ C) + μ.size (B ∩ C) - μ.size (A ∩ B ∩ C) := by
      rw [← h3]; constructive_ring
    rw [e, hu, circK_def]
    calc μ.size (A ∩ C) + μ.size (B ∩ C) - μ.size (A ∩ B ∩ C)
          + k * (μ.size A + μ.size B + k * μ.size A * μ.size B) * μ.size C
        = (μ.size (A ∩ C) + k * μ.size A * μ.size C) + (μ.size (B ∩ C) + k * μ.size B * μ.size C)
          + (k * k * (μ.size A * μ.size B * μ.size C) - μ.size (A ∩ B ∩ C)) := by constructive_ring
      _ = _ := by rw [hac, hbc]; constructive_ring
  rw [key]
  constructor
  · intro h; exact (OrderedFieldFacts.eq_of_sub_eq_zero (by rw [← h]; constructive_ring)).symm
  · intro h; rw [h]; constructive_ring

end Ring

section Field
variable {K : Type} [Field K] (μ : AdditiveContent Ω K) {A B U : Ω → Bool}

/-- The overlap dial of two sets: k = −|A ∩ B| / (|A|·|B|), how much they share against how big they are. −1/k is the
    size of the universe in which they would look independent. -/
def overlapDial (A B : Ω → Bool) : K := -μ.size (A ∩ B) / (μ.size A * μ.size B)

/-- **Every union is the operation at its overlap dial**: |A ∪ B| = |A| ∘ₖ |B| with k = −|A ∩ B| / (|A|·|B|), for any two
    sets whose sizes are not zero. (Mathlib copy: `card_union_overlap`.)
    Plain words: the sizes alone don't fix a union, but one more number does, and it is the dial.
    Shape: turn the dial until the cross rectangle has the area of the overlap. -/
theorem size_union_overlap (hA : μ.measured A) (hB : μ.measured B) (ha : μ.size A ≠ 0) (hb : μ.size B ≠ 0) :
    μ.size (A ∪ B) = circK (μ.overlapDial A B) (μ.size A) (μ.size B) := by
  refine (μ.size_union_on_dial_iff hA hB).2 ?_
  rw [Semiring.mul_assoc, overlapDial, OrderedFieldFacts.div_mul_cancel (OrderedFieldFacts.mul_ne_zero ha hb)]
  constructive_ring

/-- **Sets sharing nothing sit at dial 0**: plain adding. -/
theorem overlapDial_disjoint (h : μ.size (A ∩ B) = 0) : μ.overlapDial A B = 0 := by
  rw [overlapDial, h, OrderedFieldFacts.div_def]; constructive_ring

/-- **Nested sets sit at dial −1/|B|**, whose wall is the bigger set (`size_union_nested`). -/
theorem overlapDial_nested (ha : μ.size A ≠ 0) (hb : μ.size B ≠ 0) (hAB : ∀ x, A x = true → B x = true) :
    μ.overlapDial A B = -1 / μ.size B := by
  have hi : A ∩ B = A := by
    funext x; have h := hAB x; show (A x && B x) = A x; revert h; cases A x <;> cases B x <;> decide
  rw [overlapDial, hi]
  refine OrderedFieldFacts.div_eq_of_eq_mul (OrderedFieldFacts.mul_ne_zero ha hb) ?_
  calc -μ.size A = -(μ.size A) * 1 := by constructive_ring
    _ = -(μ.size A) * (μ.size B * (μ.size B)⁻¹) := by rw [OrderedFieldFacts.mul_inv_cancel _ hb]
    _ = -1 / μ.size B * (μ.size A * μ.size B) := by rw [OrderedFieldFacts.div_def]; constructive_ring

end Field
end AdditiveContent

/-- N is the wall of the dial −1/N: the slope 1 + (−1/N)·N is 0. -/
theorem slope_at_universe {K : Type} [Field K] {N : K} (hN : N ≠ 0) : (view_as_affine_map (-1 / N) N).slope = 0 := by
  show 1 + -1 / N * N = 0; rw [OrderedFieldFacts.div_mul_cancel hN]; constructive_ring

/-! ## 5. Counting finite lists, and product-shaped sets -/

/-- **Counting is a size that adds**: the size of A is how many entries of the list pass the test. On a list with no
    repeats this is the number of elements of the set; the values may be whole numbers, fractions or any others.
    Shape: go down the list and make one mark for each yes. -/
def counting (R : Type) [CommSemiring R] (l : List Ω) : AdditiveContent Ω R where
  size A := ((l.countP A : Nat) : R)
  measured _ := True
  measured_union _ _ := trivial
  measured_diff _ _ := trivial
  size_union_of_disjoint {A B} _ _ h := by
    rw [← OrderedFieldFacts.natCast_add]
    congr 1
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx := h x
      rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
      revert hx; show _ → _ + (if (A x || B x) = true then 1 else 0) = _
      cases A x <;> cases B x <;> intro hx
      · rfl
      · exact Nat.add_assoc _ _ _
      · exact Nat.add_right_comm _ _ _
      · exact Bool.noConfusion (hx rfl)

variable {σ τ : Type}

/-- The grid of all pairs from two lists. -/
def pairs (U : List σ) (V : List τ) : List (σ × τ) := U.flatMap fun u => V.map fun v => (u, v)

/-- A × V: the columns of the grid picked out by A. -/
def columns (A : σ → Bool) : σ × τ → Bool := fun p => A p.1
/-- U × B: the rows of the grid picked out by B. -/
def rows (B : τ → Bool) : σ × τ → Bool := fun p => B p.2

/-- A test that always says no counts nothing (core's `List.countP_false` reaches choice). -/
theorem countP_no {α : Type} : ∀ l : List α, l.countP (fun _ => false) = 0
  | [] => rfl
  | _ :: l => countP_no l

/-- **A box holds width times height**: the grid points in columns A and rows B number |A|·|B|.
    Shape: the block where the columns cross the rows. (Mathlib copy: `cyl_inter`, with the size of a product.) -/
theorem card_box (U : List σ) (V : List τ) (A : σ → Bool) (B : τ → Bool) :
    (pairs U V).countP (columns A ∩ rows B) = U.countP A * V.countP B := by
  induction U with
  | nil => rw [show pairs [] V = [] from rfl, List.countP_nil, List.countP_nil, Nat.zero_mul]
  | cons u us ih =>
    rw [show pairs (u :: us) V = V.map (fun v => (u, v)) ++ pairs us V from rfl, List.countP_append, ih,
      List.countP_map, List.countP_cons, Nat.add_mul, Nat.add_comm]
    congr 1
    show List.countP (fun v => A u && B v) V = _
    cases A u with
    | true => exact (Nat.one_mul _).symm
    | false => exact (countP_no V).trans (Nat.zero_mul _).symm

theorem card_columns (U : List σ) (V : List τ) (A : σ → Bool) :
    (pairs U V).countP (columns A) = U.countP A * V.length := by
  have h := card_box U V A (fun _ => true)
  rwa [List.countP_true, show columns A ∩ rows (fun _ : τ => true) = columns A from
    funext fun p => Bool.and_true _] at h

theorem card_rows (U : List σ) (V : List τ) (B : τ → Bool) :
    (pairs U V).countP (rows B) = U.length * V.countP B := by
  have h := card_box U V (fun _ => true) B
  rwa [List.countP_true, show columns (fun _ : σ => true) ∩ rows B = rows B from
    funext fun p => Bool.true_and _] at h

/-- **Columns and rows are independent**: |A×V ∩ U×B|·N = |A×V|·|U×B|, with N = |U|·|V| the whole grid. So the overlap is
    the cross term x·y/N alone. Shape: the columns take the same share of every row. -/
theorem card_inter_cyl (U : List σ) (V : List τ) (A : σ → Bool) (B : τ → Bool) :
    (pairs U V).countP (columns A ∩ rows B) * (U.length * V.length) =
      (pairs U V).countP (columns A) * (pairs U V).countP (rows B) := by
  rw [card_box, card_columns, card_rows]; constructive_ring

/-- **What a union of columns and rows leaves out is the box of what each leaves out.**
    Shape: strike out some columns and some rows, and a smaller grid is left. -/
theorem compl_cyl (U : List σ) (V : List τ) (A : σ → Bool) (B : τ → Bool) :
    (pairs U V).countP ((fun _ => true) \ (columns A ∪ rows B)) =
      U.countP (fun x => !A x) * V.countP (fun y => !B y) := by
  rw [← card_box]; congr 1; funext p; show (true && !(A p.1 || B p.2)) = (!A p.1 && !B p.2)
  cases A p.1 <;> cases B p.2 <;> rfl

section Cylinders
variable {K : Type} [Field K] (U : List σ) (V : List τ) (A : σ → Bool) (B : τ → Bool)

/-- The independence of columns and rows, read in a field. -/
theorem counting_inter_cyl : (counting K (pairs U V)).size (columns A ∩ rows B) * ((U.length * V.length : Nat) : K) =
    (counting K (pairs U V)).size (columns A) * (counting K (pairs U V)).size (rows B) := by
  show ((_ : Nat) : K) * _ = ((_ : Nat) : K) * ((_ : Nat) : K)
  rw [← OrderedFieldFacts.natCast_mul, ← OrderedFieldFacts.natCast_mul, card_inter_cyl]

/-- **A union inside a universe is a negative dial**: in a grid of N cells, columns and rows unite at the dial −1/N,
    |A×V ∪ U×B| = x ∘ₖ y with k = −1/N, whose wall is the whole grid. -/
theorem card_union_cyl (hN : ((U.length * V.length : Nat) : K) ≠ 0) :
    (counting K (pairs U V)).size (columns A ∪ rows B) =
      circK (-1 / ((U.length * V.length : Nat) : K)) ((counting K (pairs U V)).size (columns A))
        ((counting K (pairs U V)).size (rows B)) :=
  (counting K (pairs U V)).measure_union_indep trivial trivial (slope_at_universe hN) (counting_inter_cyl U V A B)

/-- **Their symmetric difference is at the dial −2/N.** -/
theorem card_symmDiff_cyl (hN : ((U.length * V.length : Nat) : K) ≠ 0) :
    (counting K (pairs U V)).size (symmDiff (columns A) (rows B)) =
      circK (-2 / ((U.length * V.length : Nat) : K)) ((counting K (pairs U V)).size (columns A))
        ((counting K (pairs U V)).size (rows B)) := by
  rw [show (-2 : K) / ((U.length * V.length : Nat) : K) = 2 * (-1 / ((U.length * V.length : Nat) : K)) by
    rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_ring]
  exact (counting K (pairs U V)).measure_symmDiff_indep trivial trivial (slope_at_universe hN) (counting_inter_cyl U V A B)

end Cylinders

/-- **The slope is the complement's share**: 1 + (−1/N)·|A| = |outside A| / N, for any set A in a finite list of N. -/
theorem slope_is_share {K : Type} [Field K] (l : List Ω) (A : Ω → Bool) (hN : ((l.length : Nat) : K) ≠ 0) :
    1 + -1 / ((l.length : Nat) : K) * (counting K l).size A =
      (counting K l).size ((fun _ => true) \ A) / ((l.length : Nat) : K) := by
  have hU : (counting K l).size (fun _ => true) = ((l.length : Nat) : K) := congrArg Nat.cast (congrFun List.countP_true l)
  have h := (counting K l).slope_eq_neg_dial_mul_outside (U := fun _ => true) (A := A) trivial trivial (fun _ _ => rfl)
    (by rw [hU]; exact slope_at_universe hN)
  refine Eq.trans h ?_
  rw [OrderedFieldFacts.div_def, OrderedFieldFacts.div_def]; constructive_ring

/-- **The split, read as slices of a list.** On listed points the three pieces of a union are the level sets of the
    key x ↦ (A x, B x), and the union's count is the total of the slices' counts: partition into level sets, then yield
    aggregate equal by levelwise composition at dial 0, where the operation is plain adding. Here the evens and the
    multiples of three below 12: 4 only even, 2 only multiples of three, 2 both, 8 in the union. -/
example :
    (CircleOp.chain (0 : Moves.Fraction) (((List.range 12).filter (fun x => x % 2 == 0 || x % 3 == 0)).map (fun _ => 1))).aggregate =
      (CircleOp.chain 0 ((Moves.LevelSets.partition_into_level_sets (fun x => (x % 2 == 0, x % 3 == 0))
        ((List.range 12).filter (fun x => x % 2 == 0 || x % 3 == 0))).map (fun U => (CircleOp.chain 0
          ((((List.range 12).filter (fun x => x % 2 == 0 || x % 3 == 0)).filter U).map (fun _ => 1))).aggregate))).aggregate :=
  Moves.LevelSets.yield_aggregate_equal_by_levelwise_composition 0 (fun x => (x % 2 == 0, x % 3 == 0)) (fun _ => 1) _

/-- The same slices, counted: 4 only even, 2 both, 2 only multiples of three (the order the values are last seen). -/
example : (Moves.LevelSets.partition_into_level_sets (fun x => (x % 2 == 0, x % 3 == 0))
    ((List.range 12).filter (fun x => x % 2 == 0 || x % 3 == 0))).map
      (fun U => (((List.range 12).filter (fun x => x % 2 == 0 || x % 3 == 0)).filter U).length) = [2, 2, 4] := by
  decide

/-! ## 6. Infinite sets: repeating patterns on the whole numbers -/

/-- A pattern that repeats every N says the same about x and x + n·N. So one yes gives infinitely many. -/
theorem repeating_yes {A : Nat → Bool} {N : Nat} (h : ∀ x, A (x + N) = A x) (x n : Nat) : A (x + n * N) = A x := by
  induction n with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]

/-- **Every window of one period holds the same number of yeses**, wherever it starts, so the count in one period is a
    size of the infinite set itself. Shape: slide the window one step; the number that leaves on the left comes back in
    on the right. -/
theorem countP_window {A : Nat → Bool} {N : Nat} (h : ∀ x, A (x + N) = A x) (s : Nat) :
    (List.range' s N).countP A = (List.range N).countP A := by
  induction s with
  | zero => rw [List.range_eq_range']
  | succ s ih =>
    rw [← ih]
    cases N with
    | zero => rfl
    | succ M =>
      have e : A (s + 1 + 1 * M) = A s := by
        rw [← h s]; congr 1; rw [Nat.one_mul, Nat.add_assoc, Nat.add_comm 1 M]
      rw [List.range'_concat, List.countP_append, List.range'_succ, List.countP_cons, List.countP_cons, List.countP_nil,
        Nat.zero_add, e]

/-- **Infinite sets with a size**: the sets of whole numbers that repeat every N, sized by how many fall in one period.
    The whole line has size N. Known as natural density, times N. -/
def periodic (R : Type) [CommSemiring R] (N : Nat) : AdditiveContent Nat R where
  size := (counting R (List.range N)).size
  measured A := ∀ x, A (x + N) = A x
  measured_union {A B} hA hB x := by show (A (x + N) || B (x + N)) = (A x || B x); rw [hA, hB]
  measured_diff {A B} hA hB x := by show (A (x + N) && !B (x + N)) = (A x && !B x); rw [hA, hB]
  size_union_of_disjoint _ _ h := (counting R (List.range N)).size_union_of_disjoint trivial trivial h

/-- **An infinite example**: the even numbers and the multiples of three, over a period of six. They have sizes 3 and 2,
    and their union has size 4 = 3 ∘ 2 at the dial −1/6: two thirds of all whole numbers. -/
theorem evens_and_threes :
    (periodic Moves.Fraction 6).size ((fun x => x % 2 == 0) ∪ (fun x => x % 3 == 0)) = 4 ∧
      circK (-1 / 6 : Moves.Fraction) 3 2 = 4 := by
  constructor <;> decide +kernel

/-! ## 7. Two misses, kept -/

/-- The set of the listed points, as a test. -/
def among (l : List Nat) : Nat → Bool := fun x => l.contains x

/-- **A miss, kept: the size of a union is not a function of the sizes.** {0} with {0}, and {0} with {1}: the sizes are 1
    and 1 both times, the unions have sizes 1 and 2. -/
theorem union_not_of_sizes : ¬ ∃ f : Nat → Nat → Nat, ∀ A B : Nat → Bool,
    (List.range 2).countP (A ∪ B) = f ((List.range 2).countP A) ((List.range 2).countP B) := by
  rintro ⟨f, h⟩
  have h1 : 1 = f 1 1 := h (among [0]) (among [0])
  have h2 : 2 = f 1 1 := h (among [0]) (among [1])
  exact absurd (h1.trans h2.symm) (by decide)

/-- **A miss, kept: one dial cannot chain three freely overlapping sets.** On four points, {0,1}, {0,2} and {0,3} share one
    point in each pair, so every pair sits at dial −1/4; the union has 4 points, while chaining at −1/4 gives 7/2. By
    `AdditiveContent.size_union_three_on_dial_iff` the reason is the centre: the three share 1 point where the dial
    needs k²·2·2·2 = 1/2. -/
theorem three_way_miss :
    let μ := counting Moves.Fraction (List.range 4)
    let A := among [0, 1]; let B := among [0, 2]; let C := among [0, 3]
    μ.overlapDial A B = -1 / 4 ∧ μ.overlapDial A C = -1 / 4 ∧ μ.overlapDial B C = -1 / 4 ∧
      μ.size (A ∪ B ∪ C) = 4 ∧ circK (-1 / 4 : Moves.Fraction) (circK (-1 / 4) 2 2) 2 = 7 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## 8. Subsets of two lists put together -/

/-- **Subsets multiply when lists are put together**: the sub-lists of l followed by m number (those of l) × (those of m).
    Shape: a cube of dimension a + b is an a-cube of b-cubes. The set-level bijection is `powIso`. -/
theorem card_pow_sum {α : Type} (l m : List α) :
    (groups (l ++ m)).length = (groups l).length * (groups m).length := by
  rw [Combinatorics.groups_length, Combinatorics.groups_length, Combinatorics.groups_length, List.length_append,
    Nat.pow_add]

end SetsFromOperation
