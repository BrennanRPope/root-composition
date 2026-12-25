/-
  FusedAlgebra.Foundations.Lean_9_2_5_1__LevelSets: cover, restrict, act, glue: the sheaf pattern as moves (tree 9.2.5.1)
  ====================================================================================================================

  Brennan, Dec 16, 2026 (call, 11:05 to 11:12 AM CT, passed on word for word by his main channel): a way to
  "decompose into higher dimensions into lower dimensions into simpler ways of displaying things that otherwise
  wouldn't be able to be seen", a 3D graph as a series of 2D slices, 4D as a grid of 2D slices; "more broad ... part of
  the actual root composition language. As a way to decompose and view as slices"; "And then aggregated, like you can
  look at the whole thing and put it back together"; "I'm thinking you'll be able to slice it apart make some
  transformation and then put it all back together." Told that the standard version is a sheaf (cover a thing with
  pieces, work on each piece, glue them back with one rule: where two pieces overlap they agree), with the way of
  slicing as a parameter, he said "I like it", and to build it that way from the start: "I think so because it'll be
  more accessible to everyone." And: "I'm not trying to like come up with something that no one's ever thought of
  before. But I do think it's an important idea that you can view and then do simple things that you know how to do
  and then put it back into a view a bigger view."

  Plain picture. Cover the thing with pieces (patches). The pieces may overlap or not. Keep only what each piece
  sees (restrict). Do something simple on each piece (act). Then glue the pieces back into one whole: this works
  exactly when the pieces agree wherever they overlap. Slicing is the special cover with no overlaps: pick a
  measurement (a key) and take, for each value, the points that measure exactly that value (a level set). In polar
  coordinates, fixing the radius gives a circle and fixing the angle gives a ray, so a slice is "fix the value of a
  function", not "pull off an axis", and it works in any coordinates. For slices there is also an aggregate: the
  aggregate of the whole is the aggregate of the slices' own aggregates (Cavalieri, Fubini).

  Single responsibility, two fields and six candidate moves:

  | piece | what it does | kind |
  |---|---|---|
  | `Piece.patch` (field) | which points this piece covers | field |
  | `Piece.localSection` (field) | the values this piece holds on its points | field |
  | **partition into level sets** | the slicing kind: one patch per value of a key, no overlaps | candidate move (a cover) |
  | **restrict to cover** | give each patch the whole's values, kept on that patch | candidate move (shape-changing) |
  | **is agreeing on overlaps** | test: wherever two pieces both cover a point, their values match | candidate move (test) |
  | **glue pieces** | one whole from the pieces: at each point, the first covering piece's value | candidate move (shape-changing) |
  | **yield glued whole agrees with every piece** | if the pieces agree on overlaps, the glued whole matches every piece | candidate move (fact) |
  | **yield aggregate equal by levelwise composition** | for slices: aggregate of the whole = aggregate of the slices' aggregates | candidate move (fact, uses the operation) |

  The way of slicing is the cover, a parameter: level sets of any key (`partition_into_level_sets`), overlapping patches
  (any list of tests), residues mod p (the key x mod p, as with elliptic curves mod p). Fields first (Brennan, Dec 14,
  2026): what a piece covers and what it holds are its two fields, read as `piece.patch` and `piece.localSection`;
  restricting and gluing change shape, so they are moves. The act step is Lean's own `List.map` over the pieces (the
  move map was dropped as a copy, Dec 12, 2026), so it is not a new move. The whole chain cover → restrict → act →
  glue is split-apply-combine; it is not yet a shortcut, since no proof uses it (shortcuts name chains that recur). A
  grid of slices (4D as rows and columns of 2D slices) is a partition into level sets of a pair of keys, laid out in rows and
  columns; the layout is a way of drawing, not a proof step, so it is not a move. Restricting and then gluing gives
  the whole back (`yield_glued_restriction_equal_original`), so glue undoes restrict.

  Standard terms. Mathematics: a sheaf on a finite space (topology, algebraic geometry): an open cover, restriction
  maps, the locality and gluing axioms, a global section from compatible local sections; level set, fiber (fibre) or
  preimage f⁻¹(c), cross-section; for smooth keys, a foliation by level sets (differential geometry); reduction mod p
  (number theory, the local-global idea); partitions of unity (analysis, gluing by weights instead). The aggregate from
  slices: Cavalieri's principle, Fubini's theorem, the fiberwise sum (Mathlib `Finset.sum_fiberwise`). Computer
  science: SQL `WHERE key = c` (one slice), `GROUP BY key` (all slices), `UNION ALL` or a `COALESCE` join (glue), an
  aggregate of per-group aggregates; map-reduce; split-apply-combine; divide and conquer; domain decomposition with
  halo exchange (parallel computing: pieces that overlap must agree on the overlap). Graphics and visualization:
  slicing a volume, texture atlases with seams, tiled rendering, small multiples or faceting. Physics: a foliation of
  spacetime by constant-time slices; coordinate charts of an atlas agreeing on overlaps. Signal processing: the
  overlap-add method (cut a signal into overlapping windows, filter each, add back), analysis and resynthesis.
  Conjugation (transform, work, transform back) is the same pattern with one piece. Mathlib: `TopCat.Sheaf`,
  `TopCat.Sheaf.existsUnique_gluing`, `Set.preimage`, `Finset.fiberwise`, `Finset.sum_fiberwise`.

  Known math: all of it, the standard sheaf pattern (Leray, Cartan; Grothendieck for general covers), the fiberwise
  sum, Cavalieri and Fubini; credited, not new. The restatement through the operation's aggregate is ours.
  Added as candidates on the coordinator's word, passing on Brennan's call (Dec 16, 2026), with 0 uses, for his
  review; nothing is promoted. Finite lists of points, any key type with decidable equality, generic commutative
  semiring for the aggregates, so no real numbers. Core Lean 4 only (no mathlib, no `sorry`).
-/

import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5_1__GroupByCross
import FusedAlgebra.Foundations.Lean_9_2_5_1__Candidates

namespace Moves.LevelSets

open CircleOp Moves Moves.Borrowed Lean.Grind

set_option linter.unusedSectionVars false

/-- A piece of a cover: a patch and the values held on it.
    Plain words: one piece of the whole, with a rule for which points it covers and what it says at those points.
    Formal: a pair (U, s) with U : α → Bool a patch and s : α → β a section, read only on the points where U holds. -/
structure Piece (α β : Type) where
  /-- Which points this piece covers.
      Standard terms: an open set of a cover (topology); a chart's domain (geometry); a `WHERE` clause (SQL);
      a tile or window (graphics, signal processing). -/
  patch : α → Bool
  /-- The values this piece holds, read on its patch.
      Standard terms: a local section (sheaf theory); a chart's coordinates (geometry); one group's rows (SQL);
      one panel's data (faceting). -/
  localSection : α → β

variable {α β κ : Type}

/-- The distinct values of a list, each once (the last copy of each is kept, so the order is that of last sight).
    Formal: a duplicate-free list with the same members (`mem_distinctValues`, `nodup_distinctValues`). -/
def distinctValues [DecidableEq κ] : List κ → List κ
  | [] => []
  | c :: cs => if c ∈ distinctValues cs then distinctValues cs else c :: distinctValues cs

/-- The distinct values hold exactly the list's values. -/
theorem mem_distinctValues [DecidableEq κ] : ∀ (l : List κ) (c : κ), c ∈ distinctValues l ↔ c ∈ l
  | [], _ => Iff.rfl
  | d :: ds, c => by
    have ih := mem_distinctValues ds
    show c ∈ (if d ∈ distinctValues ds then distinctValues ds else d :: distinctValues ds) ↔ c ∈ d :: ds
    by_cases hd : d ∈ distinctValues ds
    · rw [ite_eq_left hd, ih c, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h
        rcases h with e | h
        · rw [e]; exact (ih d).mp hd
        · exact h
    · rw [ite_eq_right hd, List.mem_cons, List.mem_cons, ih c]

/-- The distinct values hold each value once. -/
theorem nodup_distinctValues [DecidableEq κ] : ∀ l : List κ, (distinctValues l).Nodup
  | [] => List.Pairwise.nil
  | d :: ds => by
    show (if d ∈ distinctValues ds then distinctValues ds else d :: distinctValues ds).Nodup
    by_cases hd : d ∈ distinctValues ds
    · rw [ite_eq_left hd]; exact nodup_distinctValues ds
    · rw [ite_eq_right hd]; exact List.nodup_cons.mpr ⟨hd, nodup_distinctValues ds⟩

/-- **partition into level sets**: the slicing kind of cover, one patch for each value a key takes on the points.
    Plain words: pick a measurement; each value it takes on the points gives a patch, the points that measure
    exactly that value. Fixing the radius gives circles, fixing the angle gives rays, fixing z gives flat layers,
    fixing x mod p gives the residues mod p. Every point is in one patch, and no point in two.
    Formal: `partition_into_level_sets key xs = (distinctValues (xs.map key)).map (fun c x => decide (key x = c))`,
    the level sets (fibers) key⁻¹(c) for the distinct values c that the key takes on xs. The values come from the
    points themselves, so it is always a partition of xs: the patches' members, run together, are the points, each
    once (`partition_into_level_sets_holds_every_point_once`).
    Settings it covers: the fibers of any function; the equivalence classes of "same key" (x ~ y when key x = key y);
    the residue classes mod p (key x mod p); the regions of a Venn diagram (key x ↦ (A x, B x), page 7.1.5.1).
    Standard terms: level sets, fibers or preimages, a partition by values, equivalence classes (mathematics; Mathlib
    `Set.preimage`, `Finset.fiberwise`, `Setoid.classes`); a foliation (geometry); `GROUP BY key` (SQL); the shuffle by
    key (map-reduce); slicing a volume, small multiples (graphics).
    Was: cover by level sets, which took a list of values from the caller and was a partition only when those were
    distinct and covered every point (renamed, with the values taken from the points, on review, Dec 22, 2026). -/
def partition_into_level_sets [DecidableEq κ] (key : α → κ) (xs : List α) : List (α → Bool) :=
  (distinctValues (xs.map key)).map (fun c x => decide (key x = c))

/-- What the partition holds: each patch is the level set of the value at one of the points. -/
theorem partition_into_level_sets_patch_iff [DecidableEq κ] (key : α → κ) (xs : List α) {U : α → Bool}
    (hU : U ∈ partition_into_level_sets key xs) : ∃ y ∈ xs, ∀ x, U x = true ↔ key x = key y := by
  simp only [partition_into_level_sets, List.mem_map] at hU
  obtain ⟨c, hc, rfl⟩ := hU
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((mem_distinctValues _ c).mp hc)
  exact ⟨y, hy, fun x => by simp⟩

/-- **restrict to cover**: give each patch of a cover the whole's values, kept on that patch.
    Plain words: cut the whole along the cover, so each piece knows only its own part.
    Formal: `restrict_to_cover cover f = cover.map (fun U => ⟨U, f⟩)`; a piece's values are read only where its
    patch holds.
    Standard terms: restriction maps of a sheaf, f|_U (mathematics); `WHERE` per group, split (SQL, split-apply-combine);
    domain decomposition (parallel computing); windowing (signal processing). -/
def restrict_to_cover (cover : List (α → Bool)) (f : α → β) : List (Piece α β) :=
  cover.map (fun U => ⟨U, f⟩)

/-- What restricting keeps: every piece holds the whole's values. -/
theorem restrict_to_cover_keeps_values (cover : List (α → Bool)) (f : α → β) {p : Piece α β}
    (hp : p ∈ restrict_to_cover cover f) : p.localSection = f := by
  simp only [restrict_to_cover, List.mem_map] at hp
  obtain ⟨U, _, rfl⟩ := hp
  rfl

/-- **is agreeing on overlaps**: on the listed points, wherever two pieces both cover a point, their values match.
    Plain words: check the seams: where pieces overlap, they must say the same thing.
    Formal: `∀ x ∈ xs, ∀ p ∈ ps, ∀ q ∈ ps, p.patch x → q.patch x → p.localSection x = q.localSection x`, as a Bool.
    Standard terms: compatible local sections, agreeing on overlaps U ∩ V (sheaf theory); a consistent atlas
    (geometry); halo cells in agreement (parallel computing); seamless tiles (graphics). -/
def is_agreeing_on_overlaps [DecidableEq β] (ps : List (Piece α β)) (xs : List α) : Bool :=
  xs.all (fun x => ps.all (fun p => ps.all (fun q =>
    !(p.patch x && q.patch x) || decide (p.localSection x = q.localSection x))))

/-- The test, read as a statement: wherever two pieces both cover a listed point, their values match. -/
theorem is_agreeing_on_overlaps_iff [DecidableEq β] (ps : List (Piece α β)) (xs : List α) :
    is_agreeing_on_overlaps ps xs = true ↔ ∀ x ∈ xs, ∀ p ∈ ps, ∀ q ∈ ps,
      p.patch x = true → q.patch x = true → p.localSection x = q.localSection x := by
  simp only [is_agreeing_on_overlaps, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq]
  constructor
  · intro h x hx p hp q hq hpx hqx
    rcases h x hx p hp q hq with (h1 | h1) | h1
    · simp_all
    · simp_all
    · exact h1
  · intro h x hx p hp q hq
    by_cases hpx : p.patch x = true
    · by_cases hqx : q.patch x = true
      · exact Or.inr (h x hx p hp q hq hpx hqx)
      · exact Or.inl (Or.inr (by simpa using hqx))
    · exact Or.inl (Or.inl (by simpa using hpx))

/-- **glue pieces**: one whole from the pieces: at each point, the value of the first piece that covers it.
    Plain words: put the pieces back together; outside every piece, use the fallback value.
    Formal: `glue_pieces ps d x = (ps.find? (·.patch x)).elim d (·.localSection x)`.
    When the pieces agree on overlaps, which covering piece is read does not matter
    (`yield_glued_whole_agrees_with_every_piece`).
    Standard terms: gluing compatible sections into a global section (sheaf theory); `COALESCE` over the pieces,
    `UNION ALL` (SQL); combine (split-apply-combine); reduce (map-reduce); stitching tiles (graphics); overlap-add
    (signal processing). -/
def glue_pieces (ps : List (Piece α β)) (d : β) (x : α) : β :=
  match ps.find? (fun p => p.patch x) with
  | some p => p.localSection x
  | none => d

/-- Restricting and then gluing gives back the whole on every covered point (glue undoes restrict). -/
theorem yield_glued_restriction_equal_original (cover : List (α → Bool)) (f : α → β) (d : β) (x : α)
    (hx : cover.any (fun U => U x)) : glue_pieces (restrict_to_cover cover f) d x = f x := by
  unfold glue_pieces
  cases h : (restrict_to_cover cover f).find? (fun p => p.patch x) with
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    simp only [restrict_to_cover, List.mem_map] at hp
    obtain ⟨U, _, rfl⟩ := hp
    rfl
  | none =>
    rw [List.find?_eq_none] at h
    simp only [List.any_eq_true] at hx
    obtain ⟨U, hU, hUx⟩ := hx
    have := h ⟨U, f⟩ (List.mem_map.mpr ⟨U, hU, rfl⟩)
    simp_all

/-- **yield glued whole agrees with every piece**: if the pieces agree on overlaps at the listed points, the glued
    whole matches every piece on its own patch there.
    Plain words: when the seams match, the put-back whole says what each piece said.
    Formal: `is_agreeing_on_overlaps ps xs → x ∈ xs → p ∈ ps → p.patch x → glue_pieces ps d x = p.localSection x`.
    Standard terms: the gluing axiom of a sheaf (mathematics; Mathlib `TopCat.Sheaf.existsUnique_gluing`); a join that
    returns each group's own rows (SQL). Uniqueness, the locality axiom, is `yield_glued_restriction_equal_original`'s
    partner: two wholes that match on every piece are equal on the covered points.
    Was: yield glued pieces agree with every piece (renamed on review, Dec 22, 2026: it is the whole that agrees). -/
theorem yield_glued_whole_agrees_with_every_piece [DecidableEq β] (ps : List (Piece α β)) (xs : List α) (d : β)
    (hagree : is_agreeing_on_overlaps ps xs = true) {x : α} (hx : x ∈ xs) {p : Piece α β} (hp : p ∈ ps)
    (hpx : p.patch x = true) : glue_pieces ps d x = p.localSection x := by
  unfold glue_pieces
  cases h : ps.find? (fun q => q.patch x) with
  | some q =>
    have hq := List.mem_of_find?_eq_some h
    have hqx : q.patch x = true := by simpa using List.find?_some h
    simp only [is_agreeing_on_overlaps, List.all_eq_true] at hagree
    have := hagree x hx q hq p hp
    simp only [hqx, hpx, Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd hpx (by simpa using h p hp)

/-! ## Slices: the cover with no overlaps, and the aggregate from the slices -/

section Totals
variable {R : Type} [CommSemiring R]

-- `aggregate_perm` (order), `aggregate_map_compose` (two chains in pairs) and `aggregate_map_zero` are on page 9.2.5.9's file, with the
-- core move yield aggregate equal by regrouped composition.

/-- **yield aggregate zero by undoing permutation** (candidate move, query level; a flow move).

    Plain words: compose the values, then compose them again after a reshuffle that turns each into its undo. The
    points are the same, so the aggregate composed with itself is nothing; when the aggregate composed with itself being
    nothing forces the aggregate to be zero, the aggregate is zero.

    Formal: if σ permutes the points xs and f(x) ∘ₖ f(σx) = 0 for every x in xs, then T, the aggregate of f over xs, is 0, on
    any dial k, in a commutative semiring, given that T ∘ₖ T = 0 forces T = 0. Reordering gives
    T ∘ₖ T = the aggregate of (f(x) ∘ₖ f(σx)) = 0, and T ∘ₖ T = T·(2 + k·T). The condition on T is needed: one point, σ the
    identity, value −1 on dial 2 gives (−1) ∘₂ (−1) = 0 with T = −1.

    A flow move: freedom of order (`aggregate_perm`), the pairing of two chains (`aggregate_map_compose`), the aggregate of zeros
    (`aggregate_map_zero`), then the condition on T.

    Shape: the reshuffle lays each point on a partner holding its undo, and each pair composes to nothing.

    Settings of the condition on T: dial 0, in a ring where r + r = 0 forces r = 0; any dial in an ordered field, when
    every slope 1 + k·f(x) is above zero (`aggregate_self_compose_zero_forces_zero_of_slopes_pos`: the chain's slope
    1 + k·T is their product, so 2 + k·T is above zero too).

    Familiar terms: a sign-reversing involution (combinatorics); an odd function over a symmetric range (calculus);
    cancellation by symmetry (physics); paired inverses in a group (algebra). Mathlib: `Finset.sum_involution`,
    `Finset.prod_involution`.

    Recipes (special cases kept here, not as moves of their own):
    - A sign-reversing permutation: dial 0, f(σx) = −f(x), in a commutative ring where r + r = 0 forces r = 0; the sum
      is the aggregate on dial 0 (`aggregate_zero_eq_sumL`). Used for the spin of a flow on a Klein bottle, page 6.2.6
      (`sum_comp_eq_zero_of_odd`). Was the move yield total zero by sign-reversing permutation.
    - Undo pairs on any dial with slopes above zero: the condition on T from
      `aggregate_self_compose_zero_forces_zero_of_slopes_pos`. On dial 1, 1 and −1/2 undo each other (slopes 2 and 1/2),
      so they compose to 0.
    Was: yield chain zero by undoing permutation (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the links). -/
theorem yield_aggregate_zero_by_undoing_permutation (k : R) {α : Type} (xs : List α) (σ : α → α)
    (hσ : (xs.map σ).Perm xs) (f : α → R) (h : ∀ x ∈ xs, circK k (f x) (f (σ x)) = 0)
    (undo : circK k (chain k (xs.map f)).aggregate (chain k (xs.map f)).aggregate = 0 → (chain k (xs.map f)).aggregate = 0) :
    (chain k (xs.map f)).aggregate = 0 := by
  apply undo
  have e : (chain k (xs.map f)).aggregate = (chain k (xs.map fun x => f (σ x))).aggregate := by
    rw [show (xs.map fun x => f (σ x)) = (xs.map σ).map f by rw [List.map_map]; rfl]
    exact (aggregate_perm k (hσ.map f)).symm
  conv => lhs; arg 3; rw [e]
  rw [aggregate_map_compose, List.map_congr_left h, aggregate_map_zero]

-- `aggregate_zero_eq_sumL` (a sum is the aggregate on dial 0) is `CircleOp.aggregate_zero_eq_sumL`, beside `chain` in the base file;
-- its name here still works.
export CircleOp (aggregate_zero_eq_sumL)

-- `chain_append` (The aggregate of two lists run together is the composition of their aggregates (dial k)): same statement as `Moves.Borrowed.aggregate_append`, kept there (one proof per fact, Dec 17, 2026).

variable [DecidableEq κ]

/-- The points of each slice, run together. -/
def sliceMembers (key : α → κ) (levels : List κ) (xs : List α) : List α :=
  levels.flatMap (fun c => xs.filter (fun x => decide (key x = c)))

/-- Taking out one value first leaves the other slices as they were. -/
theorem sliceMembers_drop_level {key : α → κ} {c : κ} :
    ∀ (cs : List κ), c ∉ cs → ∀ xs : List α,
      sliceMembers key cs (xs.filter (fun x => !decide (key x = c))) = sliceMembers key cs xs
  | [], _, _ => rfl
  | d :: cs, h, xs => by
    have hd : d ≠ c := fun e => h (e ▸ List.mem_cons_self ..)
    have hcs : c ∉ cs := fun m => h (List.mem_cons_of_mem _ m)
    have ih := sliceMembers_drop_level (key := key) cs hcs xs
    simp only [sliceMembers, List.flatMap_cons] at ih ⊢
    rw [ih, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x _
    by_cases hx : key x = d
    · simp [hx, hd]
    · simp [hx]

/-- The slices of a partition into level sets hold every point once, when every point's key is listed once. -/
theorem sliceMembers_perm (key : α → κ) :
    ∀ (levels : List κ) (xs : List α), levels.Nodup → (∀ x ∈ xs, key x ∈ levels) →
      (sliceMembers key levels xs).Perm xs
  | [], xs, _, hcov => by
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x _ => exact absurd (hcov x (List.mem_cons_self ..)) (List.not_mem_nil)
  | c :: cs, xs, hnd, hcov => by
    have hc : c ∉ cs := (List.nodup_cons.mp hnd).1
    have hcs : cs.Nodup := (List.nodup_cons.mp hnd).2
    have hrest : ∀ x ∈ xs.filter (fun x => !decide (key x = c)), key x ∈ cs := by
      intro x hx
      rw [List.mem_filter] at hx
      have hne : key x ≠ c := by simpa using hx.2
      rcases List.mem_cons.mp (hcov x hx.1) with e | m
      · exact absurd e hne
      · exact m
    have ih := sliceMembers_perm key cs _ hcs hrest
    rw [sliceMembers_drop_level cs hc xs] at ih
    show (xs.filter (fun x => decide (key x = c)) ++ sliceMembers key cs xs).Perm xs
    exact (List.Perm.append_left _ ih).trans (List.filter_append_perm _ xs)

/-- **The partition holds every point once**: the members of the patches of `partition_into_level_sets key xs`, run
    together, are the points of xs, each once. Shape: every point sits in exactly one slice. -/
theorem partition_into_level_sets_holds_every_point_once (key : α → κ) (xs : List α) :
    (sliceMembers key (distinctValues (xs.map key)) xs).Perm xs :=
  sliceMembers_perm key _ xs (nodup_distinctValues _)
    (fun x hx => (mem_distinctValues _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))

/-- The aggregate over the slices run together is the aggregate of the slices' aggregates: yield aggregate equal by regrouped
    composition with one block per slice. -/
theorem aggregate_sliceMembers (k : R) (key : α → κ) (val : α → R) (xs : List α) (levels : List κ) :
    (chain k ((sliceMembers key levels xs).map val)).aggregate
      = (chain k (levels.map (fun c => (chain k ((xs.filter (fun x => decide (key x = c))).map val)).aggregate))).aggregate := by
  rw [sliceMembers, List.map_flatMap, List.flatMap_def,
    yield_aggregate_equal_by_regrouped_composition k (.refl _), List.map_map]
  rfl

/-- The aggregate over slices for any listed values: if every point's key is one of the listed values, each listed once,
    the aggregate over the whole list is the aggregate of the slices' own aggregates. The move
    below is this with the values the key takes on the points. -/
theorem aggregate_of_slices_of_listed_levels (k : R) (key : α → κ) (val : α → R)
    (levels : List κ) (xs : List α) (hnd : levels.Nodup) (hcov : ∀ x ∈ xs, key x ∈ levels) :
    (chain k (xs.map val)).aggregate
      = (chain k (levels.map (fun c => (chain k ((xs.filter (fun x => decide (key x = c))).map val)).aggregate))).aggregate := by
  rw [← aggregate_sliceMembers k key val xs levels]
  exact (aggregate_perm k ((sliceMembers_perm key levels xs hnd hcov).map val)).symm

/-- **yield aggregate equal by levelwise composition**: the aggregate of a value over a list of points is the aggregate, over
    the patches of `partition_into_level_sets key xs`, of each patch's own aggregate.
    Plain words: compose each group, then compose the groups' aggregates, and you get the same answer as composing everything at
    once, on any dial of the operation. Picture: slice a solid and add the slices (Cavalieri).
    Formal: `(chain k (xs.map val)).aggregate` is the aggregate of `chain k ((partition_into_level_sets key xs).map
      fun U => (chain k ((xs.filter U).map val)).aggregate)`, for any key, values and points; no condition, since the partition
    takes its values from the points. "Levelwise" here means one level set of the key at a time; elsewhere in
    mathematics it usually means one degree at a time, which is not meant.
    Standard terms: the fiberwise sum (mathematics; Mathlib `Finset.sum_fiberwise`, `Finset.prod_fiberwise`, for + and
    ×, not the operation), next to `SUM` with `GROUP BY`, then a `SUM` over the groups (SQL); Cavalieri's principle and
    Fubini's theorem (the whole from its slices); reduce (map-reduce); combine (split-apply-combine).
    Was: yield chain of whole equal chain of level set chains (renamed on review, Dec 22, 2026; it took a list of
    values and two conditions on them, and now takes its slices from the partition).
    Was: yield chain equal by levelwise composition (renamed on review, Dec 24, 2026: the fact is about the aggregate, not the links). -/
theorem yield_aggregate_equal_by_levelwise_composition (k : R) (key : α → κ) (val : α → R) (xs : List α) :
    (chain k (xs.map val)).aggregate
      = (chain k ((partition_into_level_sets key xs).map (fun U => (chain k ((xs.filter U).map val)).aggregate))).aggregate := by
  rw [aggregate_of_slices_of_listed_levels k key val (distinctValues (xs.map key)) xs (nodup_distinctValues _)
    (fun x hx => (mem_distinctValues _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)), partition_into_level_sets, List.map_map]
  rfl

end Totals

section TotalsOrdered
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
  [Lean.Grind.OrderedRing K] [DecidableLE K]
attribute [local instance] OrderedFieldFacts.decEqOfDecLE

/-- The slope of an aggregate is the product of its links' slopes, so it is above zero when each of theirs is. -/
theorem aggregate_slope_pos (k : K) (l : List K) (h : ∀ x ∈ l, 0 < 1 + k * x) : 0 < 1 + k * (chain k l).aggregate :=
  guard_aggregate (guard_pos_slope k) l h

/-- **The condition on the aggregate, from slopes above zero**: if 1 + k·x is above zero for every x in l, then the
    aggregate T of l composed with itself is nothing only when T = 0. T ∘ₖ T = T·(2 + k·T), and 2 + k·T = 1 + (1 + k·T) is
    above zero (`aggregate_slope_pos`). The ordered setting of yield aggregate zero by undoing permutation. -/
theorem aggregate_self_compose_zero_forces_zero_of_slopes_pos (k : K) (l : List K) (h : ∀ x ∈ l, 0 < 1 + k * x) :
    circK k (chain k l).aggregate (chain k l).aggregate = 0 → (chain k l).aggregate = 0 := by
  intro hT
  have p := aggregate_slope_pos k l h
  have e : (chain k l).aggregate * (2 + k * (chain k l).aggregate) = 0 := by rw [← hT]; unfold circK; constructive_ring
  rcases OrderedFieldFacts.eq_zero_or_eq_zero_of_mul_eq_zero e with z | z
  · exact z
  · exact absurd z (OrderedFieldFacts.ne_of_gt (by constructive_linarith))

end TotalsOrdered

/-! ## Examples: a 5 × 5 grid of whole-number points, sliced into circles and rays, and glued back -/

/-- The grid points (x, y) with −2 ≤ x, y ≤ 2. -/
def grid5 : List (Int × Int) :=
  [-2, -1, 0, 1, 2].flatMap (fun x => [-2, -1, 0, 1, 2].map (fun y => (x, y)))

/-- Squared radius x² + y²: fixing it gives a circle (no square roots needed). -/
def radiusSq (p : Int × Int) : Int := p.1 * p.1 + p.2 * p.2

/-- The direction of a point, with the positive scale removed: (x, y) divided by gcd(x, y). Fixing it gives a ray
    from the centre (the centre itself is its own slice, (0, 0)). -/
def direction (p : Int × Int) : Int × Int :=
  let g : Int := Int.ofNat (Int.gcd p.1 p.2)
  (p.1 / g, p.2 / g)

/-- Polar slices, radius fixed: the six circles through the grid hold 1, 4, 4, 4, 8 and 4 points. -/
example : (partition_into_level_sets radiusSq grid5).map (fun U => (grid5.filter U).length) = [1, 4, 4, 4, 8, 4] := by
  decide

/-- Polar slices, angle fixed: the ray through (1, 1) holds (1, 1) and (2, 2). -/
example : ((partition_into_level_sets direction grid5).filter (fun U => U (1, 1))).map (fun U => grid5.filter U)
    = [[(1, 1), (2, 2)]] := by
  decide

/-- Act on each slice, then glue: double the height x + y on every circle; the glued whole is the doubled height. -/
example : (grid5.map (glue_pieces ((restrict_to_cover (partition_into_level_sets radiusSq grid5)
      (fun p : Int × Int => p.1 + p.2)).map (fun pc => ⟨pc.patch, fun p => 2 * pc.localSection p⟩)) 0))
    = grid5.map (fun p => 2 * (p.1 + p.2)) := by
  decide

/-- Two overlapping patches (the left half x ≤ 0 and the right half x ≥ 0) that agree on the seam x = 0. -/
example : is_agreeing_on_overlaps
    [(⟨fun p => decide (p.1 ≤ 0), fun p => p.1 * p.1 + p.2⟩ : Piece (Int × Int) Int),
     ⟨fun p => decide (0 ≤ p.1), fun p => p.1 * p.1 + p.2⟩] grid5 = true := by
  decide

/-- Aggregates from slices: the aggregate on dial 1 of the heights x + y over the grid, circle by circle. -/
example : (chain (1 : Int) (grid5.map (fun p => p.1 + p.2))).aggregate
    = (chain 1 ((partition_into_level_sets radiusSq grid5).map (fun U => (chain 1 ((grid5.filter U).map
        (fun p => p.1 + p.2))).aggregate))).aggregate :=
  yield_aggregate_equal_by_levelwise_composition 1 radiusSq _ grid5

end Moves.LevelSets
