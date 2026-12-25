import FusedAlgebra.Topics.Lean_7_1_4__Clifford
import FusedAlgebra.Topics.Lean_0_4_4_1__NumberJobs
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing
/-
  Fused Hyperoperation Algebra: e, i and π from one dial (topics/3__quantum/3_1__why-i/3_1_5__e-i-pi).
  Core Lean 4 only (no mathlib), no `sorry`.
  Library path: FusedAlgebra/Topics/Lean_3_1_5__EIPi.lean (compiled, standard axioms only).

  Only exact integer identities live here. The limits (e as the chain of n tiny steps,
  π as the half-turn) are numerical and are checked in ../checks.py (A1–A11).
  1. the lift: 1 + k·(a ∘ₖ b) = (1 + k·a)(1 + k·b), for two and three steps;
  2. a dial is a direction: k·(a ∘ₖ b) = (k·a) ∘₁ (k·b);
  3. a discrete Euler on the Gaussian integers: q = −1 + i lifts to i, q ∘ q = −2 lifts to −1,
     four copies give 0, which lifts to 1 (check A10);
  4. local tomography as the circle operation of parameter counts: (K_A − 1) ∘₁ (K_B − 1) = K_A·K_B − 1,
     true for complex counts (n²), false for real (n(n+1)/2) and quaternionic (n(2n−1))
     counts (checks B1–B4);
  5. the same test for every size and every kind of value at once (added Dec 17, 2026): with n the
     number of fraction parts per entry (0 plain tallies, 1 real, 2 complex, 4 quaternion), the
     joint count minus the product of local counts is x·y·(x − 1)·(y − 1)·n·(2 − n)/4. For every
     whole n at once (one argument, `local_reading_exact_iff` and its two neighbours) it is zero
     only for n = 0 and n = 2, positive only for n = 1 (real: a hidden record) and negative from
     n = 3 on (quaternion is n = 4: no room for the local reads). Known (Wootters 1990; Hardy 2001; Masanes and Müller 2011);
     the one-line identity in n is our packaging. Page: docs/PHYSICS-WITHOUT-TUNING.md.
  6. where the count comes from (added Dec 17, 2026): if a record may also carry n₃ parts for each set
     of three states, local reading at every size leaves exactly three records, counts d, d² and d³
     (`local_reading_with_triples_iff`). So local reading alone does not rule out entries for triples;
     "pairs only" is a separate reading (Sorkin 1994, no third-order interference). A value that is its
     own mirror (conjugate) has one part, for complex and quaternion values alike.
-/
namespace EIPi

/-! ## 1. The circle-operation dial and its lift -/

/-- The circle operation at dial k: a ∘ₖ b = a + b + k·a·b. -/
def circK (k a b : Int) : Int := a + b + k * a * b

/-- The lift 1 + k·x turns the dial into ordinary multiplication. -/
theorem lift_two (k a b : Int) : 1 + k * circK k a b = (1 + k * a) * (1 + k * b) := CircleOp.slope_of_circK_equal_product_of_slopes k a b

theorem lift_three (k a b c : Int) :
    1 + k * circK k (circK k a b) c = (1 + k * a) * (1 + k * b) * (1 + k * c) := by
  rw [lift_two, lift_two]

/-- Chaining is associative, so "n steps" has one meaning. -/
theorem circK_assoc (k a b c : Int) : circK k (circK k a b) c = circK k a (circK k b c) :=
  CircleOp.circK_assoc k a b c

theorem circK_zero (k a : Int) : circK k a 0 = a := CircleOp.circK_zero k a

/-! ## 2. Choosing a dial is choosing a direction for the inputs -/

theorem dial_is_direction (k a b : Int) : k * circK k a b = circK 1 (k * a) (k * b) :=
  (CircleOp.circK_scale k a b).trans (CircleOp.circK_one (k * a) (k * b)).symm

/-! ## 3. Discrete Euler on the Gaussian integers -/

/-- Gaussian integer re + im·i. -/
structure G where
  re : Int
  im : Int
deriving DecidableEq, Repr

def G.add (x y : G) : G := ⟨x.re + y.re, x.im + y.im⟩
def G.mul (x y : G) : G := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def G.one : G := ⟨1, 0⟩
def G.i : G := ⟨0, 1⟩

/-- The circle operation at dial 1 on Gaussian integers. -/
def G.circ (x y : G) : G := G.add (G.add x y) (G.mul x y)

/-- The lift at dial 1. -/
def G.lift (x : G) : G := G.add G.one x

def q : G := ⟨-1, 1⟩

theorem q_lifts_to_i : G.lift q = G.i := by decide

theorem i_squared : G.mul G.i G.i = ⟨-1, 0⟩ := by decide

/-- Two quarter turns: q ∘ q = −2, the mirror point −2/k at k = 1 ... -/
theorem two_quarter_turns : G.circ q q = ⟨-2, 0⟩ := by decide

/-- ... whose lift is −1: the discrete e^{iπ} = −1. -/
theorem half_turn_lifts_to_minus_one : G.lift (G.circ q q) = ⟨-1, 0⟩ := by decide

/-- Four quarter turns come back to the identity 0 (lift 1). -/
theorem four_quarter_turns : G.circ (G.circ q q) (G.circ q q) = ⟨0, 0⟩ := by decide

theorem full_turn_lifts_to_one : G.lift (G.circ (G.circ q q) (G.circ q q)) = G.one := by decide

/-- The lift turns The gaussian circle operation into Gaussian multiplication. -/
theorem G_lift_hom (x y : G) : G.lift (G.circ x y) = G.mul (G.lift x) (G.lift y) := by
  cases x; cases y; simp only [G.lift, G.circ, G.add, G.mul, G.one, G.mk.injEq]; constructive_arith

/-! ## 4. Local tomography is the circle operation of parameter counts -/

/-- Hardy's K_AB = K_A·K_B, read as the circle operation of the counts minus one. -/
theorem counts_circ (KA KB : Int) : KA * KB - 1 = circK 1 (KA - 1) (KB - 1) :=
  ((CircleOp.circK_one (KA - 1) (KB - 1)).trans (CircleOp.circ_sub_one KA KB)).symm

/-- Complex counts K(n) = n² always satisfy it: (a²)(b²) − 1 = (a² − 1) ∘₁ (b² − 1). -/
theorem complex_counts (a b : Int) :
    a * a * (b * b) - 1 = (a * a - 1) + (b * b - 1) + (a * a - 1) * (b * b - 1) := by
  constructive_ring

def Kc (n : Nat) : Nat := n * n
def Kr (n : Nat) : Nat := n * (n + 1) / 2
def Kq (n : Nat) : Nat := n * (2 * n - 1)

/-- Two qubits: 16 = 4·4, and 15 = 3 + 3 + 9 (the Bloch / correlation split). -/
theorem two_qubits : Kc 4 = Kc 2 * Kc 2 ∧ Kc 4 - 1 = 3 + 3 + 3 * 3 := by decide

/-- Two real bits: 10 parameters, but local data gives only 3·3 = 9 (one hidden: σy⊗σy). -/
theorem two_rebits : Kr 4 = 10 ∧ Kr 2 * Kr 2 = 9 := by decide

/-- Two quaternionic bits: 28 parameters, but local products give 6·6 = 36 cells. -/
theorem two_quaterbits : Kq 4 = 28 ∧ Kq 2 * Kq 2 = 36 := by decide

/-! ## 5. One identity for every size and every kind of value (Dec 17, 2026) -/

/-- Twice the number of fraction coordinates of a d-by-d self-adjoint value whose entries have n
fraction parts: d on the diagonal, and n parts for each of the d(d − 1)/2 entries above it.
n = 0 gives plain tallies (d), 1 real (d(d + 1)/2), 2 complex (d²), 4 quaternion (d(2d − 1)). -/
def twiceCount (n d : Int) : Int := 2 * d + n * d * (d - 1)

/-- **The local-reading gap.** Four times (joint count − product of local counts) for an x-cell
and a y-cell is x·y·(x − 1)·(y − 1)·n·(2 − n): one parabola in n, zero at n = 0 and n = 2. -/
theorem local_reading_gap (n x y : Int) :
    2 * twiceCount n (x * y) - twiceCount n x * twiceCount n y
      = x * y * (x - 1) * (y - 1) * (n * (2 - n)) := by
  unfold twiceCount; constructive_ring

/-- Complex values: local reads fix the joint record exactly, for every size. -/
theorem complex_reads_exact (x y : Int) :
    2 * twiceCount 2 (x * y) = twiceCount 2 x * twiceCount 2 y := by
  unfold twiceCount; constructive_ring

/-- Plain tallies: local reads fix the joint record too (the classical case also passes). -/
theorem tally_reads_exact (x y : Int) :
    2 * twiceCount 0 (x * y) = twiceCount 0 x * twiceCount 0 y := by
  unfold twiceCount; constructive_ring

/-- Two cells of two or more states each give a positive size factor x·y·(x − 1)·(y − 1). -/
theorem size_factor_pos (x y : Int) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    0 < x * y * (x - 1) * (y - 1) :=
  Int.mul_pos (Int.mul_pos (Int.mul_pos (by constructive_linarith) (by constructive_linarith)) (by constructive_linarith)) (by constructive_linarith)

/-- The kind factor n·(2 − n), read for every whole number n of extra parts at once: positive only at n = 1,
zero only at n = 0 and n = 2, and negative from n = 3 on. -/
theorem kind_factor_sign (n : Int) (hn : 0 ≤ n) :
    (0 < n * (2 - n) ↔ n = 1) ∧ (n * (2 - n) = 0 ↔ n = 0 ∨ n = 2) ∧ (n * (2 - n) < 0 ↔ 3 ≤ n) := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by constructive_linarith_cases) with h | h | h | h
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · have p : 0 < n * (n - 2) := Int.mul_pos (by constructive_linarith) (by constructive_linarith)
    have e : n * (2 - n) = -(n * (n - 2)) := by constructive_ring
    refine ⟨⟨fun h' => by constructive_linarith, fun h' => by constructive_linarith⟩, ⟨fun h' => by constructive_linarith, fun h' => by constructive_linarith_cases⟩,
      ⟨fun _ => h, fun _ => by constructive_linarith⟩⟩

/-- A positive factor keeps the sign of what it multiplies: positive, zero or negative. -/
theorem positive_times_sign (P q : Int) (hP : 0 < P) :
    (0 < P * q ↔ 0 < q) ∧ (P * q = 0 ↔ q = 0) ∧ (P * q < 0 ↔ q < 0) := by
  rcases Int.lt_trichotomy q 0 with h | h | h
  · have : P * q < 0 := Int.mul_neg_of_pos_of_neg hP h
    refine ⟨⟨fun h' => by constructive_linarith, fun h' => by constructive_linarith⟩, ⟨fun h' => by constructive_linarith, fun h' => by constructive_linarith⟩,
      ⟨fun _ => h, fun _ => this⟩⟩
  · subst h; simp
  · have : 0 < P * q := Int.mul_pos hP h
    refine ⟨⟨fun _ => h, fun _ => this⟩, ⟨fun h' => by constructive_linarith, fun h' => by constructive_linarith⟩,
      ⟨fun h' => by constructive_linarith, fun h' => by constructive_linarith⟩⟩

/-- **Read locally, exactly: only tallies and complex values.** For two cells of two or more states each and any
whole number n of extra parts, the pair's parameters are exactly the products of the cells' ones only at n = 0 and
n = 2. One argument for every n and every size. -/
theorem local_reading_exact_iff (n x y : Int) (hn : 0 ≤ n) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    2 * twiceCount n (x * y) = twiceCount n x * twiceCount n y ↔ n = 0 ∨ n = 2 := by
  have g := local_reading_gap n x y
  have s := (positive_times_sign _ (n * (2 - n)) (size_factor_pos x y hx hy)).2.1
  rw [← (kind_factor_sign n hn).2.1, ← s, ← g]
  constructive_arith

/-- **Hiding a record: only n = 1, real values.** The pair holds more parameters than the products of its cells'
reads fix, so something about the pair can't be read cell by cell. -/
theorem local_reading_hides_iff (n x y : Int) (hn : 0 ≤ n) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    twiceCount n x * twiceCount n y < 2 * twiceCount n (x * y) ↔ n = 1 := by
  have g := local_reading_gap n x y
  have s := (positive_times_sign _ (n * (2 - n)) (size_factor_pos x y hx hy)).1
  rw [← (kind_factor_sign n hn).1, ← s, ← g]
  constructive_arith

/-- **Lacking room: every n from 3 on (quaternions are n = 4).** The products of the cells' reads outnumber the
pair's parameters, so the pair can't keep them all. -/
theorem local_reading_lacks_room_iff (n x y : Int) (hn : 0 ≤ n) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    2 * twiceCount n (x * y) < twiceCount n x * twiceCount n y ↔ 3 ≤ n := by
  have g := local_reading_gap n x y
  have s := (positive_times_sign _ (n * (2 - n)) (size_factor_pos x y hx hy)).2.2
  rw [← (kind_factor_sign n hn).2.2, ← s, ← g]
  constructive_arith

/-- Real values: once both cells have two or more states, the joint record has directions that
no product of local reads sees (one for two rebits, `two_rebits`). -/
theorem real_hides_record (x y : Int) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    twiceCount 1 x * twiceCount 1 y < 2 * twiceCount 1 (x * y) :=
  (local_reading_hides_iff 1 x y (by decide) hx hy).2 rfl

/-- Quaternion values: the products of local reads outnumber the joint record's directions, so
the local reads can't all sit in it (36 against 28 for two cells, `two_quaterbits`). -/
theorem quaternion_lacks_room (x y : Int) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    2 * twiceCount 4 (x * y) < twiceCount 4 x * twiceCount 4 y :=
  (local_reading_lacks_room_iff 4 x y (by decide) hx hy).2 (by decide)

/-! ## 6. Where the count comes from: singles, pairs, and no triples (Dec 17, 2026) -/

/-- Six times the parameter count of a d-state cell whose record has one tally for each state, n₂ parts for each
pair of states and n₃ parts for each set of three: 6d + 3n₂·d(d − 1) + n₃·d(d − 1)(d − 2). With n₃ = 0 this is three
times `twiceCount`. -/
def sixCount (n₂ n₃ d : Int) : Int := 6 * d + 3 * n₂ * d * (d - 1) + n₃ * d * (d - 1) * (d - 2)

/-- With no entries for sets of three, the count is the pairs-only count of section 5. -/
theorem sixCount_pairs_only (n d : Int) : sixCount n 0 d = 3 * twiceCount n d := by
  unfold sixCount twiceCount; constructive_ring

/-- **Local reading allows exactly three records when sets of three may carry parts.** For whole numbers n₂ and n₃,
the pair fits its cells' reads at every size exactly when (n₂, n₃) is (0, 0) (tallies, count d), (2, 0) (complex,
count d²) or (6, 6) (count d³, with entries for every set of three). One argument: the cells of sizes 2 and 2, and 2
and 3, already force n₂·(n₂ − 2)·(n₂ − 6) = 0. -/
theorem local_reading_with_triples_iff (n₂ n₃ : Int) :
    (∀ x y : Int, 6 * sixCount n₂ n₃ (x * y) = sixCount n₂ n₃ x * sixCount n₂ n₃ y) ↔
      (n₂ = 0 ∧ n₃ = 0) ∨ (n₂ = 2 ∧ n₃ = 0) ∨ (n₂ = 6 ∧ n₃ = 6) := by
  constructor
  · intro h
    have h22 := h 2 2
    have h23 := h 2 3
    unfold sixCount at h22 h23
    have e1 : 4 * n₃ = n₂ * n₂ - 2 * n₂ := by constructive_arith
    have e2 : n₂ * ((n₂ - 2) * (n₂ - 6)) = 0 := by constructive_arith
    rcases Int.mul_eq_zero.mp e2 with z | z
    · subst z; left; constructor <;> constructive_arith
    · rcases Int.mul_eq_zero.mp z with z | z
      · right; left; constructor <;> constructive_arith
      · right; right; constructor <;> constructive_arith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x y <;> unfold sixCount <;> constructive_ring

/-- The record with entries for sets of three has the cube count: 6 + 3·6·(d² − d) + 6·(d − 1)(d − 2)·d = 6d³. -/
theorem triples_count_is_cube (d : Int) : sixCount 6 6 d = 6 * (d * d * d) := by
  unfold sixCount; constructive_ring

/-- **A value that is its own mirror has one part, in every plane.** The mirror is the math side's conjugation
`CliffordW.tconj p` of the plane whose move squares as u² = p·u + q (7.1.4; the planes themselves are the number
systems of core result 2.3, `NumberJobs.move_complex`, `move_dual`, `move_split`). Read backwards, a value is its
mirror; one that equals it has no second part, whatever the plane: complex (p = 0, q = −1), split or dual. -/
theorem plane_mirror_fixed_iff (p : Int) (z : Int × Int) : CliffordW.tconj p z = z ↔ z.2 = 0 := by
  rcases z with ⟨a, b⟩; simp only [CliffordW.tconj, Prod.mk.injEq]; constructor <;> intro h <;> constructive_arith

/-- The same for quaternions, with the math side's quaternion conjugation `NumberJobs.qc` (0.4.4.1): a quaternion
that is its own mirror has one part. -/
theorem quaternion_mirror_fixed_iff (q : NumberJobs.Q4) :
    NumberJobs.qc q = q ↔ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ q.2.2.2 = 0 := by
  rcases q with ⟨a, b, c, d⟩; simp only [NumberJobs.qc, Prod.mk.injEq]; constructor <;> intro h <;> constructive_arith

end EIPi
