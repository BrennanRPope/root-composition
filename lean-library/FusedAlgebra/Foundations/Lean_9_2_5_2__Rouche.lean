/-
  FusedAlgebra.Foundations.Lean_9_2_5_2__Rouche: Rouché's theorem (dog-on-a-leash form) in moves (tree 9.2.5.2)
  ===========================================================================================================

  Step two of the showcase (Dec 10, 2026): proofs mostly covered by the moves, chosen where they might help the
  Lee–Yang work. Rouché first.

  The chain: **read octant** (new) turns a point of the plane into one of eight directions, exactly over the
  rationals, by four sign tests; **yield octants at most one apart by closeness within eighth turn** (new; was yield near octant) says two points within 45° of each other read octants
  at most one step apart; **yield within 45** (round 3) turns the leash 2·|f − g|² < |g|² into "within 45°";
  **morph** (built on 9.2.5.1) keeps the turn count. So two fine closed sampled curves on a short leash turn the same
  number of times (`rouche`), and a long leash taken in short hops does too (`rouche_frames`).

  The reader is the missing move round 3 named (the "angle reader"): the fundamental theorem's leash needed it too.
  Turning by 45° is exact over the rationals as (x, y) ↦ (x − y, x + y) (a turn plus a stretch by √2), so the eight
  octants are one octant turned seven times (`oct_rot`), and the 45° fact needs proving only from octant 0.

  Known math: Rouché's theorem (1862) and the dog-on-a-leash lemma (Poincaré–Bohl); the discrete form with a
  quarter-turn bound on each step is the standard one behind certified winding-number computations. This is the
  45° form (|f − g| < |g|/√2) in `rouche`; Rouché's own bound, |f − g| < |g| (90°), is `rouche_through_linear_interpolation`, which builds
  the in-between frames as a straight-line interpolation (the definition **interpolate linearly** and the move
  **yield neighbouring interpolation steps within eighth turn**, split from blend in the move review, Dec 14, 2026) and proves neighbouring frames within 45°; that each
  interpolated frame is itself a fine curve stays a hypothesis (the discrete form of continuity). The step from turn
  count to zero count (the argument principle) is not built.
  Core Lean 4 only (no mathlib, no `sorry`), and no axiom of choice: the reader and every step are stated over any
  ordered field, with `<` decided from `≤`; the worked checks run over the fractions.
-/

import FusedAlgebra.Foundations.Lean_9_2_5_2__Roots
import FusedAlgebra.Foundations.Lean_9_2_5_7__Fraction
import FusedAlgebra.Foundations.Lean_9_2_5_1__Animate
import FusedAlgebra.Foundations.Lean_9_2_5_5__LeanWrappers
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace Moves.Rouche

open Lean.Grind Moves.Shortcuts Moves.Roots Moves.Animate

/-- **split_ands** (proof helper, not a move): break every hypothesis that is a conjunction into its parts. -/
elab "split_ands" : tactic => do
  let rec loop (fuel : Nat) : Lean.Elab.Tactic.TacticM Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
      let g ← Lean.Elab.Tactic.getMainGoal
      let found ← g.withContext do
        for d in (← Lean.getLCtx) do
          if d.isImplementationDetail then continue
          let ty ← Lean.instantiateMVars d.type
          if ty.isAppOfArity ``And 2 then return some d.fvarId
        return none
      match found with
      | none => pure ()
      | some fv =>
        let subs ← g.cases fv
        Lean.Elab.Tactic.replaceMainGoal (subs.map (·.mvarId)).toList
        loop fuel
  loop 64

section Reader
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] OrderedFieldFacts.decLtOfDecLE OrderedFieldFacts.decEqOfDecLE

/-! ## 1. The reader: one of eight directions, read exactly -/

/-- The wedge part of two points (the cross term of z·conj(w), up to sign): how far w turns from u. -/
def wedge (u z : K × K) : K := u.1 * z.2 - u.2 * z.1

/-- **read octant**: the octant of a point, 0 to 7 counterclockwise from the positive x-axis, each octant
    half-open (it holds its first edge). The origin reads 7; every statement below keeps away from it. -/
def oct (z : K × K) : Int :=
  if 0 < z.1 ∧ 0 ≤ z.2 ∧ z.2 < z.1 then 0
  else if 0 < z.1 ∧ z.1 ≤ z.2 then 1
  else if z.1 ≤ 0 ∧ 0 < z.2 ∧ -z.1 < z.2 then 2
  else if 0 < z.2 ∧ z.2 ≤ -z.1 then 3
  else if z.1 < 0 ∧ z.1 < z.2 ∧ z.2 ≤ 0 then 4
  else if z.2 < 0 ∧ z.2 ≤ z.1 ∧ z.1 < 0 then 5
  else if 0 ≤ z.1 ∧ z.2 < 0 ∧ z.1 < -z.2 then 6
  else 7

/-- The exact condition for each octant: the first seven are the reader's own tests, and octant 7 (for a point
    that is not the origin) is 0 < x, y < 0 and −y ≤ x. -/
def InOct (z : K × K) : Nat → Prop
  | 0 => 0 < z.1 ∧ 0 ≤ z.2 ∧ z.2 < z.1
  | 1 => 0 < z.1 ∧ z.1 ≤ z.2
  | 2 => z.1 ≤ 0 ∧ 0 < z.2 ∧ -z.1 < z.2
  | 3 => 0 < z.2 ∧ z.2 ≤ -z.1
  | 4 => z.1 < 0 ∧ z.1 < z.2 ∧ z.2 ≤ 0
  | 5 => z.2 < 0 ∧ z.2 ≤ z.1 ∧ z.1 < 0
  | 6 => 0 ≤ z.1 ∧ z.2 < 0 ∧ z.1 < -z.2
  | _ => 0 < z.1 ∧ z.2 < 0 ∧ -z.2 ≤ z.1

/-- Either a < b or b ≤ a, decided from the order. -/
private theorem lt_or_le' (a b : K) : a < b ∨ b ≤ a :=
  if h : b ≤ a then .inr h else .inl (OrderedFieldFacts.lt_of_not_le h)

/-- A point that is not the origin reads an octant whose condition it meets. -/
theorem oct_spec {z : K × K} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ∃ n : Nat, n ≤ 7 ∧ oct z = n ∧ InOct z n := by
  unfold oct
  split
  · exact ⟨0, by decide, rfl, by assumption⟩
  split
  · exact ⟨1, by decide, rfl, by assumption⟩
  split
  · exact ⟨2, by decide, rfl, by assumption⟩
  split
  · exact ⟨3, by decide, rfl, by assumption⟩
  split
  · exact ⟨4, by decide, rfl, by assumption⟩
  split
  · exact ⟨5, by decide, rfl, by assumption⟩
  split
  · exact ⟨6, by decide, rfl, by assumption⟩
  rename_i n0 n1 n2 n3 n4 n5 n6
  refine ⟨7, by decide, rfl, ?_⟩
  show 0 < z.1 ∧ z.2 < 0 ∧ -z.2 ≤ z.1
  have hx : 0 < z.1 := by
    rcases lt_or_le' 0 z.1 with hx | hx
    · exact hx
    · exfalso
      rcases lt_or_le' 0 z.2 with hy | hy
      · rcases lt_or_le' (-z.1) z.2 with h | h
        · exact n2 ⟨hx, hy, h⟩
        · exact n3 ⟨hy, h⟩
      · rcases lt_or_le' z.1 0 with hx' | hx'
        · rcases lt_or_le' z.1 z.2 with h | h
          · exact n4 ⟨hx', h, hy⟩
          · exact n5 ⟨by constructive_linarith, h, hx'⟩
        · have e1 : z.1 = 0 := Std.IsPartialOrder.le_antisymm _ _ hx hx'
          rcases lt_or_le' z.2 0 with hy' | hy'
          · exact n6 ⟨hx', hy', by constructive_linarith⟩
          · exact hz ⟨e1, Std.IsPartialOrder.le_antisymm _ _ hy hy'⟩
  have hy : z.2 < 0 := by
    rcases lt_or_le' z.2 0 with hy | hy
    · exact hy
    · exfalso
      rcases lt_or_le' z.2 z.1 with h | h
      · exact n0 ⟨hx, hy, h⟩
      · exact n1 ⟨hx, h⟩
  refine ⟨hx, hy, ?_⟩
  rcases lt_or_le' z.1 (-z.2) with h | h
  · exact absurd ⟨OrderedFieldFacts.le_of_lt hx, hy, h⟩ n6
  · exact h

/-- Reading the octant of a point that meets octant n's condition gives n. -/
theorem oct_eq_of_inOct {z : K × K} : ∀ n : Nat, n ≤ 7 → InOct z n → oct z = n
  | 0, _, h => by
    obtain ⟨a, b, c⟩ := h
    unfold oct
    rw [if_pos ⟨a, b, c⟩]
    rfl
  | 1, _, h => by
    obtain ⟨a, b⟩ := h
    unfold oct
    rw [if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_pos ⟨a, b⟩]
    rfl
  | 2, _, h => by
    obtain ⟨a, b, c⟩ := h
    unfold oct
    rw [if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q⟩ => by constructive_linarith),
      if_pos ⟨a, b, c⟩]
    rfl
  | 3, _, h => by
    obtain ⟨a, b⟩ := h
    unfold oct
    rw [if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_pos ⟨a, b⟩]
    rfl
  | 4, _, h => by
    obtain ⟨a, b, c⟩ := h
    unfold oct
    rw [if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q⟩ => by constructive_linarith),
      if_pos ⟨a, b, c⟩]
    rfl
  | 5, _, h => by
    obtain ⟨a, b, c⟩ := h
    unfold oct
    rw [if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_pos ⟨a, b, c⟩]
    rfl
  | 6, _, h => by
    obtain ⟨a, b, c⟩ := h
    unfold oct
    rw [if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_pos ⟨a, b, c⟩]
    rfl
  | 7, _, h => by
    obtain ⟨a, b, c⟩ := h
    unfold oct
    rw [if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith),
      if_neg (fun ⟨p, q, r⟩ => by constructive_linarith)]
    rfl
  | _ + 8, h, _ => absurd h (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 8 _)))

theorem oct_range (z : K × K) : 0 ≤ oct z ∧ oct z ≤ 7 := by
  unfold oct; repeat' split
  all_goals decide

/-- Turning by 45° and stretching by √2, exact over the fractions. -/
def rot (z : K × K) : K × K := (z.1 - z.2, z.1 + z.2)

theorem oct_rot (z : K × K) (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : oct (rot z) = (oct z + 1) % 8 := by
  obtain ⟨n, hn, e, h⟩ := oct_spec hz
  rw [e]
  match n, hn, h with
  | 0, _, ⟨a, b, c⟩ =>
    rw [oct_eq_of_inOct (z := rot z) 1 (by decide)
      (show 0 < z.1 - z.2 ∧ z.1 - z.2 ≤ z.1 + z.2 from ⟨by constructive_linarith, by constructive_linarith⟩)]; decide
  | 1, _, ⟨a, b⟩ =>
    rw [oct_eq_of_inOct (z := rot z) 2 (by decide)
      (show z.1 - z.2 ≤ 0 ∧ 0 < z.1 + z.2 ∧ -(z.1 - z.2) < z.1 + z.2 from
        ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith⟩)]; decide
  | 2, _, ⟨a, b, c⟩ =>
    rw [oct_eq_of_inOct (z := rot z) 3 (by decide)
      (show 0 < z.1 + z.2 ∧ z.1 + z.2 ≤ -(z.1 - z.2) from ⟨by constructive_linarith, by constructive_linarith⟩)]; decide
  | 3, _, ⟨a, b⟩ =>
    rw [oct_eq_of_inOct (z := rot z) 4 (by decide)
      (show z.1 - z.2 < 0 ∧ z.1 - z.2 < z.1 + z.2 ∧ z.1 + z.2 ≤ 0 from
        ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith⟩)]; decide
  | 4, _, ⟨a, b, c⟩ =>
    rw [oct_eq_of_inOct (z := rot z) 5 (by decide)
      (show z.1 + z.2 < 0 ∧ z.1 + z.2 ≤ z.1 - z.2 ∧ z.1 - z.2 < 0 from
        ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith⟩)]; decide
  | 5, _, ⟨a, b, c⟩ =>
    rw [oct_eq_of_inOct (z := rot z) 6 (by decide)
      (show 0 ≤ z.1 - z.2 ∧ z.1 + z.2 < 0 ∧ z.1 - z.2 < -(z.1 + z.2) from
        ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith⟩)]; decide
  | 6, _, ⟨a, b, c⟩ =>
    rw [oct_eq_of_inOct (z := rot z) 7 (by decide)
      (show 0 < z.1 - z.2 ∧ z.1 + z.2 < 0 ∧ -(z.1 + z.2) ≤ z.1 - z.2 from
        ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith⟩)]; decide
  | 7, _, ⟨a, b, c⟩ =>
    rw [oct_eq_of_inOct (z := rot z) 0 (by decide)
      (show 0 < z.1 - z.2 ∧ 0 ≤ z.1 + z.2 ∧ z.1 + z.2 < z.1 - z.2 from
        ⟨by constructive_linarith, by constructive_linarith, by constructive_linarith⟩)]; decide
  | _ + 8, h, _ => exact absurd h (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 8 _)))

/-! ## 2. Within 45° reads as at most one octant apart -/

/-- Within 45°: the dot part beats the wedge part both ways.
    Was: Near (renamed in the move review, Dec 14, 2026; the old name is kept here so readers can map it).
-/
def CloseWithinEighthTurn (P Q : K × K) : Prop := wedge P Q < dot P Q ∧ -wedge P Q < dot P Q

theorem rot_near {P Q : K × K} (h : CloseWithinEighthTurn P Q) : CloseWithinEighthTurn (rot P) (rot Q) := by
  unfold CloseWithinEighthTurn wedge dot rot at *; dsimp only at *
  obtain ⟨h1, h2⟩ := h
  exact ⟨by constructive_linarith, by constructive_linarith⟩

theorem rot_ne {z : K × K} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ¬((rot z).1 = 0 ∧ (rot z).2 = 0) := by
  unfold rot; dsimp only
  intro ⟨h1, h2⟩
  exact hz ⟨Std.IsPartialOrder.le_antisymm _ _ (by constructive_linarith) (by constructive_linarith),
    Std.IsPartialOrder.le_antisymm _ _ (by constructive_linarith) (by constructive_linarith)⟩

/-- Turning by 45°, m times. -/
def rotN : Nat → K × K → K × K
  | 0, z => z
  | m + 1, z => rot (rotN m z)

theorem rotN_ne {z : K × K} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ∀ m, ¬((rotN m z).1 = 0 ∧ (rotN m z).2 = 0)
  | 0 => hz
  | m + 1 => rot_ne (rotN_ne hz m)

theorem rotN_near {P Q : K × K} (h : CloseWithinEighthTurn P Q) : ∀ m, CloseWithinEighthTurn (rotN m P) (rotN m Q)
  | 0 => h
  | m + 1 => rot_near (rotN_near h m)

/-- One more step after reducing mod 8 is one more step. -/
private theorem emod_add_one (a : Int) : (a % 8 + 1) % 8 = (a + 1) % 8 := by
  rw [Int.add_emod a 1 8, show (1 : Int) % 8 = 1 by decide]

theorem oct_rotN {z : K × K} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ∀ m : Nat, oct (rotN m z) = (oct z + m) % 8
  | 0 => by
    have r := oct_range z
    show oct z = (oct z + 0) % 8
    rw [Int.add_zero, Int.emod_eq_of_lt r.1 (Int.lt_of_le_of_lt r.2 (by decide))]
  | m + 1 => by
    show oct (rot (rotN m z)) = (oct z + ((m : Int) + 1)) % 8
    rw [oct_rot _ (rotN_ne hz m), oct_rotN hz m, emod_add_one, Int.add_assoc]

/-- From octant 0, a point within 45° lies in octant 7, 0 or 1. -/
theorem near_from_zero {P Q : K × K} (hP : oct P = 0) (hQ : ¬(Q.1 = 0 ∧ Q.2 = 0)) (h : CloseWithinEighthTurn P Q) :
    oct Q = 7 ∨ oct Q = 0 ∨ oct Q = 1 := by
  have hab : 0 < P.1 ∧ 0 ≤ P.2 ∧ P.2 < P.1 := by
    unfold oct at hP; repeat' split at hP
    all_goals first | assumption | exact absurd hP (by decide)
  obtain ⟨n, hn, e, hq⟩ := oct_spec hQ
  obtain ⟨a, b⟩ := P; obtain ⟨x, y⟩ := Q
  dsimp only at hab hq hQ e
  obtain ⟨ha, hb, hba⟩ := hab
  unfold CloseWithinEighthTurn wedge dot at h; dsimp only at h; obtain ⟨h1, h2⟩ := h
  have hu : 0 < a + b := by constructive_linarith
  have hv : 0 < a - b := by constructive_linarith
  have e1 : (a - b) * y < (a + b) * x := by constructive_linarith
  have e2 : 0 < (a - b) * x + (a + b) * y := by constructive_linarith
  have m1 : (a + b) * ((a - b) * y) < (a + b) * ((a + b) * x) := yield_product_monotone_in_one_input .strict .second e1 hu
  have m2 : (a - b) * 0 < (a - b) * ((a - b) * x + (a + b) * y) := yield_product_monotone_in_one_input .strict .second e2 hv
  have hx : 0 < x := by
    have s : 0 < ((a + b) * (a + b) + (a - b) * (a - b)) * x := by constructive_linarith
    have hs : 0 ≤ (a + b) * (a + b) + (a - b) * (a - b) := by
      have h1 : 0 < (a + b) * (a + b) := yield_product_keeps_sign_above_zero .strict hu hu
      have h2 : 0 < (a - b) * (a - b) := yield_product_keeps_sign_above_zero .strict hv hv
      constructive_linarith
    exact OrderedFieldFacts.lt_of_le_imp_false fun hx => by
      have : ((a + b) * (a + b) + (a - b) * (a - b)) * x ≤ ((a + b) * (a + b) + (a - b) * (a - b)) * 0 :=
        yield_product_monotone_in_one_input .weak .second hx hs
      exact OrderedFieldFacts.lt_irrefl (0 : K) (by constructive_linarith)
  have hy : -x ≤ y := OrderedFieldFacts.le_of_lt_imp_false fun hy => by
    have m3 : (a + b) * y < (a + b) * -x := yield_product_monotone_in_one_input .strict .second hy hu
    have m4 : 0 ≤ b * x := yield_product_keeps_sign_above_zero .weak hb (yield_weak_bound_from_strict_bound hx)
    exact OrderedFieldFacts.lt_irrefl (0 : K) (by constructive_linarith)
  rw [e]
  match n, hn, hq with
  | 0, _, _ => decide
  | 1, _, _ => decide
  | 2, _, ⟨p, q, r⟩ => exact absurd hx (fun hx => by dsimp only at *; exact OrderedFieldFacts.lt_irrefl (0 : K) (by constructive_linarith))
  | 3, _, ⟨p, q⟩ => exact absurd hx (fun hx => by dsimp only at *; exact OrderedFieldFacts.lt_irrefl (0 : K) (by constructive_linarith))
  | 4, _, ⟨p, q, r⟩ => exact absurd hx (fun hx => by dsimp only at *; exact OrderedFieldFacts.lt_irrefl (0 : K) (by constructive_linarith))
  | 5, _, ⟨p, q, r⟩ => exact absurd hx (fun hx => by dsimp only at *; exact OrderedFieldFacts.lt_irrefl (0 : K) (by constructive_linarith))
  | 6, _, ⟨p, q, r⟩ => exact absurd hx (fun hx => by dsimp only at *; exact OrderedFieldFacts.lt_irrefl (0 : K) (by constructive_linarith))
  | 7, _, _ => decide
  | _ + 8, h, _ => exact absurd h (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 8 _)))

/-- **yield octants at most one apart by closeness within eighth turn**: two points within 45° of each other read octants at most one step apart.
    Plain words: Two points within 45 degrees of each other fall in the same or neighbouring eighths of the circle.
    Formal: for nonzero P, Q with CloseWithinEighthTurn P Q, the short step from oct P to oct Q is small: Small 8 (shortStep 8 (oct Q − oct P)).
    Was: yield near octant (renamed in the move review, Dec 14, 2026; the old name is kept here so readers can map it).
  -/
theorem yield_octants_at_most_one_apart_by_closeness_within_eighth_turn {P Q : K × K} (hP : ¬(P.1 = 0 ∧ P.2 = 0)) (hQ : ¬(Q.1 = 0 ∧ Q.2 = 0))
    (h : CloseWithinEighthTurn P Q) : Small 8 (shortStep 8 (oct Q - oct P)) := by
  have rP := oct_range P
  have hs : (((8 - oct P).toNat : Nat) : Int) = 8 - oct P := Int.toNat_of_nonneg (Int.sub_nonneg_of_le (Int.le_trans rP.2 (by decide)))
  have k := near_from_zero (P := rotN (8 - oct P).toNat P) (Q := rotN (8 - oct P).toNat Q)
    (by rw [oct_rotN hP, hs, show oct P + (8 - oct P) = 0 + 8 * 1 by constructive_ring]; decide) (rotN_ne hQ _) (rotN_near h _)
  rw [oct_rotN hQ, hs, show oct Q + (8 - oct P) = (oct Q - oct P) + 8 * 1 by constructive_ring,
    Int.add_mul_emod_self_left] at k
  generalize oct Q - oct P = d at k ⊢
  unfold Small shortStep
  rw [show (8 : Int) / 2 = 4 by decide, Int.add_emod d 4 8]
  rcases k with k | k | k <;> rw [k] <;> decide

/-! ## 3. Rouché -/

/-- Lagrange's identity for pairs: squared sizes multiply into the dot part squared plus the wedge part squared. -/
theorem lagrange (P Q : K × K) : size2 P * size2 Q = dot P Q * dot P Q + wedge P Q * wedge P Q := by
  unfold size2 dot wedge; constructive_ring

/-- The size form of "within 45°" (what `within_eighth_turn_of_squared_gap` hands back) is `CloseWithinEighthTurn`. -/
theorem near_of_within {P Q : K × K} (hd : 0 < dot P Q) (h : size2 P * size2 Q < 2 * (dot P Q * dot P Q)) :
    CloseWithinEighthTurn P Q := by
  rw [lagrange] at h
  have hw : wedge P Q * wedge P Q < dot P Q * dot P Q := by constructive_linarith
  constructor
  · exact OrderedFieldFacts.lt_of_le_imp_false fun hle => by
      have m1 : dot P Q * dot P Q ≤ dot P Q * wedge P Q :=
        yield_product_monotone_in_one_input .weak .second hle (yield_weak_bound_from_strict_bound hd)
      have m2 : wedge P Q * dot P Q ≤ wedge P Q * wedge P Q :=
        yield_product_monotone_in_one_input .weak .second hle (show 0 ≤ wedge P Q by constructive_linarith)
      constructive_linarith
  · exact OrderedFieldFacts.lt_of_le_imp_false fun hle => by
      have m1 : dot P Q * dot P Q ≤ dot P Q * -wedge P Q :=
        yield_product_monotone_in_one_input .weak .second hle (yield_weak_bound_from_strict_bound hd)
      have m2 : -wedge P Q * dot P Q ≤ -wedge P Q * -wedge P Q :=
        yield_product_monotone_in_one_input .weak .second hle (show 0 ≤ -wedge P Q by constructive_linarith)
      constructive_linarith

/-- **TurnFraction**, a setting: how close in angle, a quarter turn (90°) or an eighth turn (45°). -/
inductive TurnFraction
  | quarter
  | eighth

/-- The gap bound for each setting: |Q − P|² < |P|² for a quarter turn, 2·|Q − P|² < |P|² for an eighth. -/
@[reducible] def TurnFraction.gapBound : TurnFraction → K × K → K × K → Prop
  | .quarter, P, Q => size2 (csub Q P) < size2 P
  | .eighth, P, Q => 2 * size2 (csub Q P) < size2 P

/-- What each setting hands back: Q's reading along P is positive (within a quarter turn), or `CloseWithinEighthTurn`. -/
@[reducible] def TurnFraction.close : TurnFraction → K × K → K × K → Prop
  | .quarter, P, Q => 0 < dot P Q
  | .eighth, P, Q => CloseWithinEighthTurn P Q

/-- **yield closeness within turn fraction by squared gap bound** (merges yield within 45 and dot_pos_of_leash,
    in the move review, Dec 14, 2026).
    Plain words: If a point is close enough to a reference point, it points within a quarter turn, or with a
    tighter bound within an eighth of a turn, of it.
    Formal: for a setting t, t.gapBound P Q → t.close P Q. Settings: quarter turn, |Q − P|² < |P|² gives 0 < P·Q
    (was dot_pos_of_leash); eighth turn, 2·|Q − P|² < |P|² gives `CloseWithinEighthTurn P Q`, the size form of
    within 45° (was yield within 45; `near_of_within` is its internal step). Familiar names: the Cauchy–Schwarz
    inequality on the gap; the leash of Rouché's theorem.
    Mathlib: `inner_mul_le_norm_mul_norm`, `real_inner_self_eq_norm_sq` (on inner product spaces).
    Was: yield within 45 and dot_pos_of_leash. -/
theorem yield_closeness_within_turn_fraction_by_squared_gap_bound (t : TurnFraction) {P Q : K × K}
    (h : t.gapBound P Q) : t.close P Q := by
  cases t with
  | quarter =>
    have := size2_nonneg Q
    simp only [TurnFraction.gapBound] at h
    show 0 < dot P Q
    unfold size2 csub dot at *; dsimp only at *; constructive_linarith
  | eighth =>
    simp only [TurnFraction.gapBound] at h
    have hp : 0 < size2 P := by have := size2_nonneg (csub Q P); constructive_linarith
    have w := within_eighth_turn_of_squared_gap hp h
    exact near_of_within w.1 w.2

theorem ne_of_pos {z : K × K} (h : 0 < size2 z) : ¬(z.1 = 0 ∧ z.2 = 0) := by
  intro ⟨h1, h2⟩; unfold size2 at h; rw [h1, h2] at h; constructive_linarith

instance (P Q : K × K) : Decidable (CloseWithinEighthTurn P Q) := inferInstanceAs (Decidable (_ ∧ _))

/-- The octant reading of a sampled closed curve. -/
def reading (f : Nat → K × K) : Nat → Int := fun i => oct (f i)

/-- A closed sampled curve is fine when each sample is within 45° of the next (closing back to the first). -/
def FineCurve (n : Nat) (f : Nat → K × K) : Prop :=
  ∀ i < n, ¬((f i).1 = 0 ∧ (f i).2 = 0) ∧ CloseWithinEighthTurn (f i) (f ((i + 1) % n))

instance (n : Nat) (f : Nat → K × K) : Decidable (FineCurve n f) := by unfold FineCurve; infer_instance

theorem fine_reading {n : Nat} {f : Nat → K × K} (h : FineCurve n f) : Fine 8 n (reading f) := by
  intro i hi
  have hm : (i + 1) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  have hi' : i % n = i := Nat.mod_eq_of_lt hi
  unfold reading; rw [hi']
  exact yield_octants_at_most_one_apart_by_closeness_within_eighth_turn (h i hi).1 (h _ hm).1 (h i hi).2

/-- **Rouché, dog-on-a-leash form, in moves**: two fine closed sampled curves, each sample of f within 45° of the
    same sample of g, turn the same number of times. -/
theorem rouche_near {n : Nat} {f g : Nat → K × K} (hf : FineCurve n f) (hg : FineCurve n g)
    (hL : ∀ i < n, CloseWithinEighthTurn (g i) (f i)) : turnSum 8 n (reading f) = turnSum 8 n (reading g) :=
  yield_equal_winding_numbers_by_pointwise_closeness_within_quarter_turn (by decide) (fine_reading hg) (fine_reading hf)
    (fun i hi => yield_octants_at_most_one_apart_by_closeness_within_eighth_turn (hg i hi).1 (hf i hi).1 (hL i hi))

/-- **Rouché, size form**: the leash 2·|f − g|² < |g|² at every sample (f within 45° of g, shown by
    `yield_closeness_within_turn_fraction_by_squared_gap_bound`) keeps the turn count. -/
theorem rouche {n : Nat} {f g : Nat → K × K} (hf : FineCurve n f) (hg : FineCurve n g)
    (hL : ∀ i < n, 2 * size2 (csub (f i) (g i)) < size2 (g i)) : turnSum 8 n (reading f) = turnSum 8 n (reading g) := by
  apply rouche_near hf hg
  intro i hi
  exact yield_closeness_within_turn_fraction_by_squared_gap_bound .eighth (hL i hi)

/-- **Rouché through frames** (the leash taken in short hops): frames 0, …, N, each a fine closed curve, each
    frame within 45° of the one before at every sample, keep the turn count from the first frame to the last. -/
theorem rouche_frames {n : Nat} (F : Nat → Nat → K × K) :
    ∀ N, (∀ j ≤ N, FineCurve n (F j)) → (∀ j < N, ∀ i < n, CloseWithinEighthTurn (F j i) (F (j + 1) i)) →
      turnSum 8 n (reading (F N)) = turnSum 8 n (reading (F 0)) := by
  intro N hF hL
  exact equal_winding_numbers_across_frames (fun j => reading (F j)) (by decide) N (fun j hj => fine_reading (hF j hj))
    (fun j hj i hi => yield_octants_at_most_one_apart_by_closeness_within_eighth_turn (hF j (Nat.le_of_lt hj) i hi).1 (hF (j + 1) (Nat.succ_le_of_lt hj) i hi).1 (hL j hj i hi))

end Reader

/-! ## 4. A worked check: z + (1/2, 1/3) around a square turns once, read off z by the leash -/

/-- Sixteen points round the square of side 4 about the origin. -/
def sq16 : List (Fraction × Fraction) := [(2,0),(2,1),(2,2),(1,2),(0,2),(-1,2),(-2,2),(-2,1),(-2,0),(-2,-1),(-2,-2),(-1,-2),(0,-2),(1,-2),(2,-2),(2,-1)]
/-- The i-th entry of a list, or a default past its end (written out: core's `List.getD` reaches choice). -/
def entryOr {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, i + 1, d => entryOr l i d
def sqLoop (i : Nat) : Fraction × Fraction := entryOr sq16 i (0,0)
/-- The square turns once: eight octant steps. -/
example : turnSum 8 16 (reading sqLoop) = 8 := by decide
example : FineCurve 16 sqLoop := by decide +kernel
/-- The square shifted by (1/2, 1/3): its own samples, read through Rouché. -/
def shifted (i : Nat) : Fraction × Fraction := cadd (sqLoop i) (1/2, 1/3)
example : turnSum 8 16 (reading shifted) = 8 := by
  rw [rouche (g := sqLoop) (by decide +kernel) (by decide +kernel) (by decide +kernel)]; decide
/-! ## 5. Rouché's own bound (90°), through linear interpolation

A leash up to 90° is taken as a run of 45° hops along the straight-line interpolation from g to f (`interpolate_linearly`, the scaled lerp
(N − j)·g + j·f). With dot g f > 0 and enough frames (`Room`), neighbouring frames are within 45° (`yield_neighbouring_interpolation_steps_within_eighth_turn`),
whatever the sizes; zoom keeps the reading (`oct_smul`), so the end frames N·g and N·f read as g and f. -/

section Interpolation
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLE K]
attribute [local instance] OrderedFieldFacts.decLtOfDecLE Semiring.natCast

theorem mul_lt_iff {c x y : K} (hc : 0 < c) : c * x < c * y ↔ x < y := by
  constructor
  · intro h
    exact OrderedFieldFacts.lt_of_le_imp_false fun hle => by
      have : c * y ≤ c * x := yield_product_monotone_in_one_input .weak .second hle (yield_weak_bound_from_strict_bound hc)
      constructive_linarith
  · intro h; exact yield_product_monotone_in_one_input .strict .second h hc

theorem mul_le_iff {c x y : K} (hc : 0 < c) : c * x ≤ c * y ↔ x ≤ y := by
  constructor
  · intro h
    exact OrderedFieldFacts.le_of_lt_imp_false fun hlt => by
      have : c * y < c * x := yield_product_monotone_in_one_input .strict .second hlt hc
      constructive_linarith
  · intro h; exact yield_product_monotone_in_one_input .weak .second h (yield_weak_bound_from_strict_bound hc)

/-- **zoom keeps the reading**: scaling a point by c > 0 keeps its octant. -/
theorem oct_smul {c : K} (hc : 0 < c) (z : K × K) : oct (smul c z) = oct z := by
  have z0 : (0 : K) = c * 0 := by constructive_ring
  have l1 : ∀ x y : K, (c * x < c * y) = (x < y) := fun x y => propext (mul_lt_iff hc)
  have l2 : ∀ x y : K, (c * x ≤ c * y) = (x ≤ y) := fun x y => propext (mul_le_iff hc)
  have l3 : ∀ x : K, (0 < c * x) = (0 < x) := fun x => by
    have := l1 0 x; rw [← z0] at this; exact this
  have l4 : ∀ x : K, (0 ≤ c * x) = (0 ≤ x) := fun x => by
    have := l2 0 x; rw [← z0] at this; exact this
  have l5 : ∀ x : K, (c * x < 0) = (x < 0) := fun x => by
    have := l1 x 0; rw [← z0] at this; exact this
  have l6 : ∀ x : K, (c * x ≤ 0) = (x ≤ 0) := fun x => by
    have := l2 x 0; rw [← z0] at this; exact this
  have en : ∀ x : K, -(c * x) = c * (-x) := fun _ => by constructive_ring
  unfold oct smul; dsimp only
  simp only [en, l1, l2, l3, l4, l5, l6]

/-- **interpolate linearly** (a definition; split from the move blend in the move review, Dec 14, 2026).
    Frame j of N on the straight line from A to B: (N − j)·A + j·B (a scaled lerp, so it stays in the field).
    Plain words: Slide from one point to another in N even steps, staying in fractions.
    Formal: interpolate_linearly N j A B = (N − j)·A + j·B, the scaled straight-line interpolation; frame 0 is N·A and frame N is N·B.
  -/
def interpolate_linearly (N j : Nat) (A B : K × K) : K × K := cadd (smul ((N : K) - j) A) (smul (j : K) B)

/-- Enough frames: the interpolation's frames are fine enough when 2N·|wedge A B| < (N² − 1)·min(|A|², |B|²). -/
def Room (N : Nat) (A B : K × K) : Prop :=
  2 * (N : K) * wedge A B < ((N : K) * N - 1) * size2 A ∧ -(2 * (N : K) * wedge A B) < ((N : K) * N - 1) * size2 A ∧
  2 * (N : K) * wedge A B < ((N : K) * N - 1) * size2 B ∧ -(2 * (N : K) * wedge A B) < ((N : K) * N - 1) * size2 B

instance (N : Nat) (A B : K × K) : Decidable (Room N A B) := by unfold Room; infer_instance

theorem interpolation_steps_core {x y a b d w : K} (hx : 1 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (h1 : 2 * (x + y) * w < ((x + y) * (x + y) - 1) * a) (h2 : -(2 * (x + y) * w) < ((x + y) * (x + y) - 1) * a)
    (h3 : 2 * (x + y) * w < ((x + y) * (x + y) - 1) * b) (h4 : -(2 * (x + y) * w) < ((x + y) * (x + y) - 1) * b) :
    (x + y) * w < x * (x - 1) * a + y * (y + 1) * b + (2 * x * y + x - y) * d ∧
    -((x + y) * w) < x * (x - 1) * a + y * (y + 1) * b + (2 * x * y + x - y) * d := by
  have hc : 0 ≤ (2 * x * y + x - y) * d := by
    have : 0 ≤ y * (2 * x - 1) := yield_product_keeps_sign_above_zero .weak hy (by constructive_linarith)
    exact yield_product_keeps_sign_above_zero .weak (by constructive_linarith) (yield_weak_bound_from_strict_bound hd)
  have sq : 0 ≤ (x - y - 1) * (x - y - 1) := Moves.Missing.sq_nonneg _
  have hyy : 0 ≤ y * (y + 1) := yield_product_keeps_sign_above_zero .weak hy (by constructive_linarith)
  have hxx : 0 ≤ x * (x - 1) := yield_product_keeps_sign_above_zero .weak (by constructive_linarith) (by constructive_linarith)
  if hab : a ≤ b then
    have m1 : y * (y + 1) * a ≤ y * (y + 1) * b := yield_product_monotone_in_one_input .weak .second hab hyy
    have m2 : 0 ≤ a * ((x - y - 1) * (x - y - 1)) := yield_product_keeps_sign_above_zero .weak ha sq
    exact ⟨by constructive_linarith, by constructive_linarith⟩
  else
    have m1 : x * (x - 1) * b ≤ x * (x - 1) * a :=
      yield_product_monotone_in_one_input .weak .second (OrderedFieldFacts.le_of_lt (OrderedFieldFacts.lt_of_not_le hab)) hxx
    have m2 : 0 ≤ b * ((x - y - 1) * (x - y - 1)) := yield_product_keeps_sign_above_zero .weak hb sq
    exact ⟨by constructive_linarith, by constructive_linarith⟩

/-- **yield neighbouring interpolation steps within eighth turn** (split from blend in the move review, Dec 14,
    2026; was blend_near).
    Plain words: Walk in a straight line from A to B in N even steps; if A and B point less than a quarter turn apart
    and the steps are fine enough, each step points within an eighth of a turn of the one before.
    Formal: for j < N, dot A B > 0 and Room N A B, CloseWithinEighthTurn (interpolate_linearly N j A B)
    (interpolate_linearly N (j + 1) A B). Familiar names: linear interpolation (lerp), a straight-line homotopy.
    Mathlib: `AffineMap.lineMap`. -/
theorem yield_neighbouring_interpolation_steps_within_eighth_turn {N j : Nat} {A B : K × K} (hj : j < N) (hd : 0 < dot A B) (hR : Room N A B) :
    CloseWithinEighthTurn (interpolate_linearly N j A B) (interpolate_linearly N (j + 1) A B) := by
  have hx : (1 : K) ≤ (N : K) - j := by
    have h1 : ((j + 1 : Nat) : K) ≤ (N : K) := OrderedFieldFacts.natCast_le_natCast_of_le hj
    rw [Semiring.natCast_succ] at h1; constructive_linarith
  have hy : (0 : K) ≤ (j : K) := OrderedFieldFacts.natCast_nonneg
  have hN : (N : K) = ((N : K) - j) + j := by constructive_ring
  obtain ⟨r1, r2, r3, r4⟩ := hR
  rw [hN] at r1 r2 r3 r4
  have k := interpolation_steps_core hx hy (size2_nonneg A) (size2_nonneg B) hd r1 r2 r3 r4
  have ew : wedge (interpolate_linearly N j A B) (interpolate_linearly N (j + 1) A B) = ((N : K) - j + j) * wedge A B := by
    unfold wedge interpolate_linearly cadd smul; dsimp only; rw [Semiring.natCast_succ]; constructive_ring
  have ed : dot (interpolate_linearly N j A B) (interpolate_linearly N (j + 1) A B) = ((N : K) - j) * ((N : K) - j - 1) * size2 A +
      (j : K) * (j + 1) * size2 B + (2 * ((N : K) - j) * j + ((N : K) - j) - j) * dot A B := by
    unfold dot interpolate_linearly cadd smul size2; dsimp only; rw [Semiring.natCast_succ]; constructive_ring
  unfold CloseWithinEighthTurn; rw [ew, ed]; exact k

theorem interpolate_linearly_first_step (N : Nat) (A B : K × K) : interpolate_linearly N 0 A B = smul (N : K) A := by
  unfold interpolate_linearly cadd smul; apply Prod.ext <;> dsimp only <;> rw [Semiring.natCast_zero] <;> constructive_ring

theorem interpolate_linearly_last_step (N : Nat) (A B : K × K) : interpolate_linearly N N A B = smul (N : K) B := by
  unfold interpolate_linearly cadd smul; apply Prod.ext <;> dsimp only <;> constructive_ring

theorem reading_zoom {c : K} (hc : 0 < c) (f : Nat → K × K) : reading (fun i => smul c (f i)) = reading f := by
  funext i; unfold reading; exact oct_smul hc (f i)

/-- **Rouché, Rouché's own bound, through linear interpolation**: f within 90° of g at every sample (dot g f > 0, which
    |f − g| < |g| gives), with enough frames and every frame of the straight-line interpolation a fine curve, turns as g does. -/
theorem rouche_through_linear_interpolation {n N : Nat} {f g : Nat → K × K} (hN : 0 < N)
    (hF : ∀ j ≤ N, FineCurve n (fun i => interpolate_linearly N j (g i) (f i)))
    (hd : ∀ i < n, 0 < dot (g i) (f i)) (hR : ∀ i < n, Room N (g i) (f i)) :
    turnSum 8 n (reading f) = turnSum 8 n (reading g) := by
  have k := rouche_frames (fun j i => interpolate_linearly N j (g i) (f i)) N hF (fun j hj i hi => yield_neighbouring_interpolation_steps_within_eighth_turn hj (hd i hi) (hR i hi))
  have hc : (0 : K) < N := OrderedFieldFacts.natCast_pos.2 hN
  have e1 : reading (fun i => interpolate_linearly N N (g i) (f i)) = reading f := by
    simp only [interpolate_linearly_last_step]; exact reading_zoom hc f
  have e0 : reading (fun i => interpolate_linearly N 0 (g i) (f i)) = reading g := by
    simp only [interpolate_linearly_first_step]; exact reading_zoom hc g
  rw [e1, e0] at k; exact k

end Interpolation

/-- **yield winding number of constant loop equal zero**: a curve standing still turns zero times.
    Plain words: A curve that stands still does not turn at all.
    Formal: turnSum p n (fun _ => k) = 0 for any constant point k.
    Was: yield no turns (renamed in the move review, Dec 14, 2026; the old name is kept here so readers can map it).
    Standard terms: winding number of a null-homotopic loop is zero (topology); winding number zero means outside (graphics, point-in-polygon); topological charge (physics).
    Was: yield turn count of constant loop equal zero (naming pass, Dec 14, 2026).
-/
theorem yield_winding_number_of_constant_loop_equal_zero {p : Int} (hp : 0 < p) (n : Nat) (k : Int) : turnSum p n (fun _ => k) = 0 := by
  unfold turnSum
  have z : shortStep p 0 = 0 := by
    have e : p % 2 + 2 * (p / 2) = p := by rw [Int.add_comm]; exact Int.mul_ediv_add_emod p 2
    have r0 : 0 ≤ p % 2 := Int.emod_nonneg p (by decide)
    have r1 : p % 2 < 2 := Int.emod_lt_of_pos p (by decide)
    have hq : 0 ≤ p / 2 := by
      generalize p / 2 = q at e
      generalize p % 2 = r at e r0 r1
      have : -1 < q := by constructive_linarith
      exact this
    apply unwrap_step
    · generalize p / 2 = q at e hq ⊢; constructive_linarith
    · generalize p / 2 = q at e hq ⊢
      generalize p % 2 = r at e r0 r1
      constructive_linarith
  have : ∀ m, CircleOp.E.rsum (fun i => shortStep p ((fun _ => k) ((i + 1) % n) - (fun _ => k) (i % n))) m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [CircleOp.E.rsum, Int.sub_self, z] at *; rw [ih]; rfl
  exact this n

/-! ## 6. A worked check of Rouché's own bound -/

/-- 64 points round the square of side 4, a quarter apart. -/
def sq64 (i : Nat) : Fraction × Fraction :=
  let k : Int := (i % 64 : Nat)
  let s : Fraction := (k % 16 : Int) / 4
  if k < 16 then (2, -2 + s) else if k < 32 then (2 - s, 2) else if k < 48 then (-2, 2 - s) else (-2 + s, -2)
def far (i : Nat) : Fraction × Fraction := cadd (sq64 i) (3/2, 0)
/-! Cached values (docs/CACHED-VALUES.md): each computed once here, by the kernel, and cited by name after. -/
/-- Cached: the 64-point square turns once (eight eighth-turns). -/
theorem cached_sq64_turns_once : turnSum 8 64 (reading sq64) = 8 := by decide +kernel
/-- Cached: at every sample the square and its shift by (3/2, 0) point less than 90° apart.
Name: 90 is the angle in degrees; the statement says it as a positive dot product. -/
theorem cached_sq64_and_far_point_within_90 : ∀ i < 64, 0 < dot (sq64 i) (far i) := by decide +kernel
/-- Cached: eight frames give room enough between the square and its shift at every sample. -/
theorem cached_sq64_and_far_have_room_in_8_frames : ∀ i < 64, Room 8 (sq64 i) (far i) := by decide +kernel
/-- Cached: every one of the nine frames from the square to its shift is sampled finely enough. -/
theorem cached_sq64_to_far_frames_sampled_finely : ∀ j ≤ 8, FineCurve 64 (fun i => interpolate_linearly 8 j (sq64 i) (far i)) := by
  decide +kernel
/-- The square shifted by (3/2, 0) turns once, read off the square through Rouché's own bound. Here the 45° form
    does not apply: at (−2, 0) the leash's size², 9/4, is more than half the square's, 4. -/
example : turnSum 8 64 (reading far) = 8 := by
  rw [rouche_through_linear_interpolation (N := 8) (g := sq64) (by decide) cached_sq64_to_far_frames_sampled_finely
    cached_sq64_and_far_point_within_90 cached_sq64_and_far_have_room_in_8_frames]
  exact cached_sq64_turns_once
end Moves.Rouche
