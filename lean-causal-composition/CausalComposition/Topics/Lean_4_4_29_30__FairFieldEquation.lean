/-
  4.4.29.30 The ruler check, second half: the one fair, conserved field equation, and γ = 1
  ===========================================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_30__ruler-check/README.md, section "The one
  fair field equation (Dec 17, 2026)", and docs/PHYSICS-WITHOUT-TUNING.md. Core Lean only (no mathlib), no `sorry`,
  no real numbers: one wave at a time, with whole-number directions.

  Background: `SlideFairGrid` proved that loop turns are blind to sliding the points. The ledger's open half was the
  converse: that a sync cost fair to sliding points must be the loop-turn one at lowest order, the Fierz–Pauli
  uniqueness the gravity pages cited. Here it is proved for the field equation, and γ = 1 follows from it.

  The setting. A small ruler table h (the linear part of the metric) and one wave with direction k. A field equation
  with two derivatives, linear in h and symmetric, is a sum of five terms with coefficients a, b, c, d, e (`fieldEq`).
  The flat table η has −1 for time and +1 for space.

  Proved:
    1. what a slide leaves in the general equation: (a + b), (b + c) and (d + e) times three fixed terms
       (`fieldEq_slide`); so the equation is **fair to sliding points** exactly when b = −a, c = a, e = −d (`fair_iff`);
    2. a fair equation's divergence is (a + d)·k_ν·(k²·tr h − khk) (`divergence_fair`); so it also **keeps energy and
       momentum** (no divergence, for every wave and table) exactly when d = −a (`conserved_iff`). Fair and conserved
       leaves one overall scale: the linearised Einstein equation (`einstein`);
    2b. **energy kept, derived**: the equation is reciprocal (what table h does along h' equals what h' does along h)
       exactly when c = e (`reciprocal_iff`); fair and reciprocal gives the same one equation (`fair_reciprocal_iff`),
       so every source it equals has no divergence (`source_kept`), the linearised Bianchi identity. Conservation is
       no longer an input. A fair equation forgets slides (`fair_forgets_slides`), so axiom 7c can't be the route;
    3. **γ = 1**: for a still mass and any wave that doesn't change in time, every solution stretches space across the
       wave exactly as much as it slows clocks, h_nn = |n|²·h₀₀ (`gamma_one`), and solutions exist
       (`gamma_one_witness`).

  Known math: Fierz and Pauli (1939); the field-equation form of the uniqueness is textbook (Feynman, Lectures on
  Gravitation; Weinberg 1972, ch. 7; Deser 1970). That the five terms are the full list is assumed here, as is the
  still mass's source sitting in the time-time entry only. Reciprocity (the equation is the slope of one sync cost) replaces conservation as
  the input: Noether's second theorem in its linear form (known). Ours: the core-Lean, whole-number proof.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace FairFieldEquation

/-- The sign of direction μ in the flat sync table: −1 for time (μ = 0), +1 for each space direction. -/
def sgn (μ : Fin 4) : Int := if μ.val = 0 then -1 else 1

/-- The flat table η: sgn μ on the diagonal, 0 off it. -/
def eta (μ ν : Fin 4) : Int := if μ = ν then sgn μ else 0

/-- The sum of four values, one per direction. -/
def sum4 (f : Fin 4 → Int) : Int := f 0 + f 1 + f 2 + f 3

/-- The flat-table product of two direction lists: −k₀q₀ + k₁q₁ + k₂q₂ + k₃q₃. -/
def dot (k q : Fin 4 → Int) : Int := sum4 (fun a => sgn a * k a * q a)

/-- The wave's direction run through a ruler table: (k·h)_ν = Σ ηₐ kₐ h_{aν}. -/
def kh (k : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) (ν : Fin 4) : Int := sum4 (fun a => sgn a * k a * h a ν)

/-- Both sides of a ruler table read along the wave: Σ ηₐ η_b kₐ k_b h_{ba}. -/
def khk (k : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) : Int := sum4 (fun a => sgn a * k a * kh k h a)

/-- The trace of a ruler table against the flat table: Σ ηₐ h_{aa}. -/
def tr (h : Fin 4 → Fin 4 → Int) : Int := sum4 (fun a => sgn a * h a a)

/-- **The general field equation** with two derivatives, linear in a small ruler table h, for one wave with
direction k: the five terms a·k²h_{μν}, b·(k_μ(k·h)_ν + k_ν(k·h)_μ), c·k_μk_ν·tr h, d·η_{μν}k²·tr h and
e·η_{μν}·(khk). These five are the full list of symmetric terms of that kind (Fierz and Pauli 1939). -/
def fieldEq (a b c d e : Int) (k : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) (μ ν : Fin 4) : Int :=
  a * dot k k * h μ ν + b * (k μ * kh k h ν + k ν * kh k h μ) + c * k μ * k ν * tr h
    + d * eta μ ν * dot k k * tr h + e * eta μ ν * khk k h

/-- The ruler table that sliding every point by ξ along one wave makes: k_μξ_ν + k_νξ_μ. -/
def slide (k ξ : Fin 4 → Int) (μ ν : Fin 4) : Int := k μ * ξ ν + k ν * ξ μ

theorem sgn_values : sgn 0 = -1 ∧ sgn 1 = 1 ∧ sgn 2 = 1 ∧ sgn 3 = 1 := by decide

/-- **What a slide does to the general field equation:** three leftovers, with coefficients a + b, b + c and d + e.
Formally E(slide k ξ)_{μν} = (a + b)k²(k_μξ_ν + k_νξ_μ) + 2(b + c)k_μk_ν(k·ξ) + 2(d + e)η_{μν}k²(k·ξ). -/
theorem fieldEq_slide (a b c d e : Int) (k ξ : Fin 4 → Int) (μ ν : Fin 4) :
    fieldEq a b c d e k (slide k ξ) μ ν =
      (a + b) * dot k k * slide k ξ μ ν + 2 * (b + c) * k μ * k ν * dot k ξ
        + 2 * (d + e) * eta μ ν * dot k k * dot k ξ := by
  obtain ⟨h0, h1, h2, h3⟩ := sgn_values
  simp only [fieldEq, khk, kh, tr, dot, slide, sum4, h0, h1, h2, h3]; constructive_arith

/-- The unit list along direction i. -/
def unit (i : Fin 4) : Fin 4 → Int := fun j => if j = i then 1 else 0

/-- **Fair to sliding the points, exactly when three coefficients are tied.** The general field equation charges
nothing for any slide along any wave exactly when b = −a, c = a and e = −d. One argument covers every wave. -/
theorem fair_iff (a b c d e : Int) :
    (∀ k ξ μ ν, fieldEq a b c d e k (slide k ξ) μ ν = 0) ↔ b = -a ∧ c = a ∧ e = -d := by
  constructor
  · intro h
    have p := h (unit 1) (unit 2) 1 2
    have q := h (unit 1) (unit 1) 2 2
    have r := h (unit 1) (unit 1) 1 1
    rw [fieldEq_slide] at p q r
    have u1 : dot (unit 1) (unit 1) = 1 := by decide
    have u2 : dot (unit 1) (unit 2) = 0 := by decide
    have s12 : slide (unit 1) (unit 2) 1 2 = 1 := by decide
    have s22 : slide (unit 1) (unit 1) 2 2 = 0 := by decide
    have s11 : slide (unit 1) (unit 1) 1 1 = 2 := by decide
    have e22 : eta 2 2 = 1 := by decide
    have e11 : eta 1 1 = 1 := by decide
    have e12 : eta 1 2 = 0 := by decide
    have k1 : unit 1 1 = 1 := by decide
    have k2 : unit 1 2 = 0 := by decide
    rw [u1, u2, s12, e12, k1, k2] at p
    rw [u1, s22, e22, k2] at q
    rw [u1, s11, e11, k1] at r
    constructive_linarith_cases
  · rintro ⟨rfl, rfl, rfl⟩ k ξ μ ν
    rw [fieldEq_slide]; constructive_arith

/-- The divergence of a field equation: Σ_μ η_μ k_μ E_{μν}. A source that is conserved (energy and momentum kept)
has none, so a field equation with one must have none for every ruler table. -/
def divergence (E : Fin 4 → Fin 4 → Int) (k : Fin 4 → Int) (ν : Fin 4) : Int := sum4 (fun μ => sgn μ * k μ * E μ ν)

/-- **The divergence of a fair field equation** is (a + d)·k_ν·(k²·tr h − khk). -/
theorem divergence_fair (a d : Int) (k : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) (ν : Fin 4) :
    divergence (fieldEq a (-a) a d (-d) k h) k ν = (a + d) * k ν * (dot k k * tr h - khk k h) := by
  obtain ⟨h0, h1, h2, h3⟩ := sgn_values
  rcases ν with ⟨n, hn⟩
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by constructive_linarith_cases
  rcases this with rfl | rfl | rfl | rfl <;>
  · unfold divergence fieldEq eta khk kh tr dot sum4
    simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false, h0, h1, h2, h3]
    constructive_arith

/-- **Fair and conserved: one equation up to scale.** A fair field equation has no divergence for every wave and
every ruler table exactly when d = −a. With b = −a, c = a and e = −d already, that leaves only the overall scale a:
the linearised Einstein equation (times −2a). -/
theorem conserved_iff (a d : Int) :
    (∀ k h ν, divergence (fieldEq a (-a) a d (-d) k h) k ν = 0) ↔ d = -a := by
  constructor
  · intro H
    have p := H (unit 1) (fun i j => if i = 2 ∧ j = 2 then 1 else 0) 1
    rw [divergence_fair] at p
    have v : unit 1 1 * (dot (unit 1) (unit 1) * tr (fun i j => if i = 2 ∧ j = 2 then 1 else 0)
        - khk (unit 1) (fun i j => if i = 2 ∧ j = 2 then 1 else 0)) = 1 := by decide
    have : (a + d) * 1 = 0 := by rw [← v]; constructive_arith
    constructive_linarith_cases
  · rintro rfl k h ν
    rw [divergence_fair]; constructive_arith

/-- The linearised Einstein equation, the one fair and conserved field equation (scale a = 1). -/
def einstein (k : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) (μ ν : Fin 4) : Int := fieldEq 1 (-1) 1 (-1) 1 k h μ ν

/-- A plain sum of products, Σ n_μ q_μ, with no signs. -/
def plain (n q : Fin 4 → Int) : Int := sum4 (fun a => n a * q a)

/-- The ruler table read along one space direction n: h_nn = Σ n_μ n_ν h_{μν}. -/
def along (n : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) : Int := sum4 (fun μ => sum4 (fun ν => n μ * n ν * h μ ν))

theorem trace_einstein (k : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) :
    sum4 (fun μ => sgn μ * einstein k h μ μ) = 2 * khk k h - 2 * (dot k k * tr h) := by
  obtain ⟨h0, h1, h2, h3⟩ := sgn_values
  unfold einstein fieldEq eta khk kh tr dot sum4
  simp only [Fin.isValue, ite_true, h0, h1, h2, h3]
  constructive_arith

theorem time_einstein (k : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) (hk : k 0 = 0) :
    einstein k h 0 0 = dot k k * h 0 0 + (dot k k * tr h - khk k h) := by
  obtain ⟨h0, h1, h2, h3⟩ := sgn_values
  unfold einstein fieldEq eta
  simp only [Fin.isValue, ite_true, h0, hk]
  constructive_arith

/-- The ruler table's flat-table length of a direction list, Σ_{μν} n_μ n_ν η_{μν}. -/
theorem along_eta (n : Fin 4 → Int) : along n eta = dot n n := by
  obtain ⟨h0, h1, h2, h3⟩ := sgn_values
  simp only [along, dot, eta, sum4, Fin.isValue, Fin.reduceEq, ite_true, ite_false, h0, h1, h2, h3]; constructive_arith

/-- The field equation read along a direction n, as an identity with no conditions. -/
theorem along_einstein_identity (k n : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) :
    along n (einstein k h) = dot k k * along n h - 2 * plain n k * plain n (kh k h)
      + plain n k * plain n k * tr h - along n eta * (dot k k * tr h - khk k h) := by
  simp only [along, einstein, fieldEq, plain, sum4]; constructive_arith

theorem along_einstein (k n : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) (hn : n 0 = 0) (hperp : plain n k = 0) :
    along n (einstein k h) = dot k k * along n h - plain n n * (dot k k * tr h - khk k h) := by
  have hnn : dot n n = plain n n := by
    obtain ⟨h0, h1, h2, h3⟩ := sgn_values
    simp only [dot, plain, sum4, h0, h1, h2, h3, hn]; constructive_arith
  rw [along_einstein_identity, hperp, along_eta, hnn]; constructive_arith

/-- **γ = 1 from fairness and conservation.** For a still mass (a source ρ in the time-time entry only) and any wave
that doesn't change in time (k₀ = 0, k² ≠ 0), every ruler table h that solves the linearised Einstein equation
stretches space along any direction n across the wave exactly as much as it slows clocks: h_nn = |n|²·h₀₀. With
|n| = 1 that is γ = 1, the light-bending and time-delay factor, with no constant set to match. -/
theorem gamma_one (k n : Fin 4 → Int) (h : Fin 4 → Fin 4 → Int) (ρ : Int)
    (hk0 : k 0 = 0) (hk : dot k k ≠ 0) (hn : n 0 = 0) (hperp : plain n k = 0)
    (hE : ∀ μ ν, einstein k h μ ν = if μ = 0 ∧ ν = 0 then ρ else 0) :
    along n h = plain n n * h 0 0 := by
  have tr_src : sum4 (fun μ => sgn μ * einstein k h μ μ) = -ρ := by
    simp only [sum4, hE, sgn]; simp
  have t := trace_einstein k h
  have e00 := time_einstein k h hk0
  rw [hE 0 0] at e00
  have enn := along_einstein k n h hn hperp
  have zero : along n (einstein k h) = 0 := by
    simp only [along, sum4, hE, hn]; simp
  rw [zero] at enn
  have X : dot k k * tr h - khk k h = dot k k * h 0 0 := by simp at e00; constructive_linarith_cases
  rw [X] at enn
  have : dot k k * (along n h - plain n n * h 0 0) = 0 := by constructive_arith
  rcases Int.mul_eq_zero.mp this with z | z
  · exact absurd z hk
  · constructive_linarith_cases

/-- **The solutions are there.** A still mass ρ = 2 and the wave along direction 1: the ruler table that slows the
clock by 1 and stretches each ruler by 1 (the identity table) solves the linearised Einstein equation, so `gamma_one`
is not empty. -/
theorem gamma_one_witness (μ ν : Fin 4) :
    einstein (unit 1) (fun i j => if i = j then 1 else 0) μ ν = if μ = 0 ∧ ν = 0 then 2 else 0 := by
  revert μ ν; decide

/-! ## Energy kept, derived from reciprocity (Dec 17, 2026)

Conservation was an input to `conserved_iff`. Here it becomes a consequence: a field equation that is the slope of
one sync cost is reciprocal (c = e), and fair plus reciprocal already gives d = −a, so every source it can equal keeps
its energy and momentum. Axiom 7c could not do this job: a fair equation forgets slides (`fair_forgets_slides`). -/

/-- The flat-table pairing of two ruler tables, Σ_{μν} η_μ η_ν h'_{μν} E_{μν}: how much of E lies along h'. -/
def pair (h' E : Fin 4 → Fin 4 → Int) : Int := sum4 (fun μ => sum4 (fun ν => sgn μ * sgn ν * h' μ ν * E μ ν))

/-- A ruler table reads the same either way round. -/
def Symm (h : Fin 4 → Fin 4 → Int) : Prop := ∀ μ ν, h μ ν = h ν μ

/-- The table with a single 1 on the diagonal, at (i, i), reads the same either way round. -/
theorem symm_diagonal_unit (i : Fin 4) : Symm (fun μ ν => if μ = i ∧ ν = i then (1 : Int) else 0) := by
  intro μ ν
  show (if μ = i ∧ ν = i then (1 : Int) else 0) = (if ν = i ∧ μ = i then 1 else 0)
  by_cases h1 : μ = i <;> by_cases h2 : ν = i <;> simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte]

/-- The two wave-run tables paired: Σ_ν η_ν (k·h')_ν (k·h)_ν. -/
def khkh (k : Fin 4 → Int) (h' h : Fin 4 → Fin 4 → Int) : Int := sum4 (fun ν => sgn ν * kh k h' ν * kh k h ν)

theorem pair_fieldEq (a b c d e : Int) (k : Fin 4 → Int) (h h' : Fin 4 → Fin 4 → Int) (s : Symm h') :
    pair h' (fieldEq a b c d e k h) =
      a * dot k k * pair h' h + 2 * b * khkh k h' h + c * khk k h' * tr h + d * dot k k * tr h' * tr h
        + e * tr h' * khk k h := by
  obtain ⟨h0, h1, h2, h3⟩ := sgn_values
  have s01 := s 0 1; have s02 := s 0 2; have s03 := s 0 3
  have s12 := s 1 2; have s13 := s 1 3; have s23 := s 2 3
  simp only [pair, fieldEq, khkh, khk, kh, tr, dot, eta, sum4, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    h0, h1, h2, h3]
  rw [s01, s02, s03, s12, s13, s23]
  constructive_arith

theorem pair_comm (h h' : Fin 4 → Fin 4 → Int) : pair h h' = pair h' h := by
  simp only [pair, sum4]; constructive_arith

theorem khkh_comm (k : Fin 4 → Int) (h h' : Fin 4 → Fin 4 → Int) : khkh k h h' = khkh k h' h := by
  simp only [khkh, sum4]; constructive_arith

/-- **Reciprocity, exactly when two coefficients agree.** A field equation is reciprocal (what table h does along h'
equals what h' does along h, for every wave and every pair of tables that read the same either way round) exactly
when c = e. This is what it means for the equation to be the slope of one sync cost. -/
theorem reciprocal_iff (a b c d e : Int) :
    (∀ k h h', Symm h → Symm h' → pair h' (fieldEq a b c d e k h) = pair h (fieldEq a b c d e k h')) ↔ c = e := by
  constructor
  · intro H
    let t11 : Fin 4 → Fin 4 → Int := fun i j => if i = 1 ∧ j = 1 then 1 else 0
    let t22 : Fin 4 → Fin 4 → Int := fun i j => if i = 2 ∧ j = 2 then 1 else 0
    have s11 : Symm t11 := symm_diagonal_unit 1
    have s22 : Symm t22 := symm_diagonal_unit 2
    have p := H (unit 1) t22 t11 s22 s11
    rw [pair_fieldEq _ _ _ _ _ _ _ _ s11, pair_fieldEq _ _ _ _ _ _ _ _ s22] at p
    have v1 : pair t11 t22 = 0 := by decide
    have v2 : pair t22 t11 = 0 := by decide
    have v3 : khkh (unit 1) t11 t22 = 0 := by decide
    have v4 : khkh (unit 1) t22 t11 = 0 := by decide
    have v5 : khk (unit 1) t11 = 1 := by decide
    have v6 : khk (unit 1) t22 = 0 := by decide
    have v7 : tr t11 = 1 := by decide
    have v8 : tr t22 = 1 := by decide
    rw [v1, v2, v3, v4, v5, v6, v7, v8] at p
    constructive_linarith_cases
  · rintro rfl k h h' sh sh'
    rw [pair_fieldEq _ _ _ _ _ _ _ _ sh', pair_fieldEq _ _ _ _ _ _ _ _ sh, pair_comm h h', khkh_comm k h h']
    constructive_arith

/-- **Fair and reciprocal: the linearised Einstein equation, with energy kept for free.** Fairness ties three
coefficients and reciprocity one more, so b = −a, c = a, d = −a and e = a: the same one equation that fairness and
conservation gave (`conserved_iff`), now with conservation as a consequence instead of an input. -/
theorem fair_reciprocal_iff (a b c d e : Int) :
    ((∀ k ξ μ ν, fieldEq a b c d e k (slide k ξ) μ ν = 0) ∧
      (∀ k h h', Symm h → Symm h' → pair h' (fieldEq a b c d e k h) = pair h (fieldEq a b c d e k h'))) ↔
      b = -a ∧ c = a ∧ d = -a ∧ e = a := by
  rw [fair_iff, reciprocal_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, by constructive_linarith, by constructive_linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, by constructive_linarith⟩, by constructive_linarith⟩

/-- **Energy and momentum kept, derived.** For the fair and reciprocal field equation, any source T it equals has
no divergence, for every wave and every ruler table: the source keeps its energy and momentum because the equation
cannot be solved otherwise (the linearised Bianchi identity). -/
theorem source_kept (a : Int) (k : Fin 4 → Int) (h T : Fin 4 → Fin 4 → Int)
    (hE : ∀ μ ν, fieldEq a (-a) a (-a) a k h μ ν = T μ ν) (ν : Fin 4) : divergence T k ν = 0 := by
  have hT : T = fun μ ν => fieldEq a (-a) a (-a) a k h μ ν := by funext μ ν; exact (hE μ ν).symm
  subst hT
  have q := divergence_fair a (-a) k h ν
  rw [Int.neg_neg] at q
  show divergence (fieldEq a (-a) a (-a) a k h) k ν = 0
  rw [q]; constructive_arith

/-- **Why "lose nothing" can't be the route.** A fair field equation sends a slide to the same answer as no table
at all, though the slide is not the zero table: fairness means the equation forgets slides, so the equation itself
can never keep every difference, which is what axiom 7c asks of a meeting's record. -/
theorem fair_forgets_slides (a d : Int) :
    (fun μ ν => fieldEq a (-a) a d (-d) (unit 1) (slide (unit 1) (unit 2)) μ ν) =
      (fun μ ν => fieldEq a (-a) a d (-d) (unit 1) (fun _ _ => 0) μ ν) ∧
      slide (unit 1) (unit 2) ≠ (fun _ _ => 0) := by
  refine ⟨?_, ?_⟩
  · funext μ ν
    rw [((fair_iff a (-a) a d (-d)).mpr ⟨rfl, rfl, rfl⟩) (unit 1) (unit 2) μ ν]
    simp [fieldEq, khk, kh, tr, sum4]
  · intro hz
    have := congrFun (congrFun hz 1) 2
    revert this; decide

end FairFieldEquation
