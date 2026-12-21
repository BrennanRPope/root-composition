/-
  4.4.29.32.1.3 One joint zero, round 4: records of many cells
  ===========================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_32__why-complex/4_4_29_32_1__deriving-six-and-seven/
  4_4_29_32_1_3__one-joint-zero/README.md (round 4) and its checks.py. Core Lean 4.37.0-rc1 only (no mathlib), no
  `sorry`. Numbers: any commutative ring (so whole numbers, and fractions since Dec 8, 2026).

  Round 3 (OneJointZero, section F) proved that every reading of two two-part cells that adds and scales in each cell
  is a fixed mix of the four products, so the four-product record keeps everything such a reading can tell. Axiom 7
  stayed flagged in part because records of three or more cells were checked by numbers only (eight products of three
  cells span all eight directions). Brennan, Dec 8, 2026, 02:22 CT: "Yes", to proving them in Lean.

  - `multi_is_mix`: for any number n of two-part cells, every reading that adds and scales in each cell is a fixed
    mix (`dot`) of the 2^n products, one entry from each cell (`prods`).
  - `mix_unique`: no product is wasted: a mix that reads 0 on every row has every weight 0, so the 2^n products are
    independent and different mixes are different readings.
  - Three cells, spelled out: `prods_three` (the eight products), `three_is_mix`, `three_span` (the eight rows of unit
    cells give the eight unit records), `triple_loses` (the one-turn triple product a·b·c can't tell (i, i, −1) from
    (1, 1, 1); the eight can).
  - The correction of Dec 5 carries over: `three_flip`, `three_reading_flip`: flipping the signs of two cells leaves
    every product, and every adding reading, unchanged. So the record keeps everything an adding reading can tell,
    not the row itself.

  Known vs new: this is the universal property of the tensor product of free modules (the 2^n products are its basis);
  textbook multilinear algebra. Ours: proving it here for axiom 7's records, with no library.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing


namespace ManyCells
open Lean.Grind

variable {R : Type} [CommRing R]

/-- n two-part cells in a row; the newest cell is the outermost pair. -/
def Cells (R : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => Cells R n × (R × R)

/-- A reading of n cells that adds and scales in each cell. -/
def Multi : (n : Nat) → (Cells R n → R) → Prop
  | 0, _ => True
  | n + 1, J => (∀ (x : Cells R n) (c d : R × R), J (x, (c.1 + d.1, c.2 + d.2)) = J (x, c) + J (x, d)) ∧
      (∀ (x : Cells R n) (t : R) (c : R × R), J (x, (t * c.1, t * c.2)) = t * J (x, c)) ∧
      ∀ c : R × R, Multi n (fun x => J (x, c))

/-- The record of n cells: all 2^n products, one entry from each cell. -/
def prods : (n : Nat) → Cells R n → List R
  | 0, _ => [1]
  | n + 1, (x, c) => (prods n x).map (c.1 * ·) ++ (prods n x).map (c.2 * ·)

/-- A fixed mix: weights times entries, added up. -/
def dot : List R → List R → R
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

theorem prods_length : ∀ (n : Nat) (x : Cells R n), (prods n x).length = 2 ^ n
  | 0, _ => rfl
  | n + 1, (x, c) => by
    simp only [prods, List.length_append, List.length_map, prods_length n x]; constructive_arith

theorem dot_append : ∀ (w u w' u' : List R), w.length = u.length → dot (w ++ w') (u ++ u') = dot w u + dot w' u'
  | [], [], _, _, _ => by simp [dot]; constructive_arith
  | a :: as, b :: bs, w', u', h => by
    simp only [List.cons_append, dot]
    rw [dot_append as bs w' u' (by simpa using h)]; constructive_arith
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h

theorem dot_map (c : R) : ∀ (w u : List R), dot w (u.map (c * ·)) = c * dot w u
  | [], _ => by simp [dot]; constructive_arith
  | _ :: _, [] => by simp [dot]; constructive_arith
  | a :: as, b :: bs => by simp only [List.map_cons, dot]; rw [dot_map c as bs]; constructive_arith

/-- **Every adding reading of n cells is a fixed mix of the 2^n products.** So the record of all products keeps
    everything any such reading can tell, for any number of cells. -/
theorem multi_is_mix : ∀ (n : Nat) (J : Cells R n → R), Multi n J →
    ∃ w : List R, w.length = 2 ^ n ∧ ∀ x, J x = dot w (prods n x)
  | 0, J, _ => ⟨[J ()], rfl, fun x => by cases x; simp [prods, dot]; constructive_arith⟩
  | n + 1, J, ⟨hadd, hscl, hrest⟩ => by
    obtain ⟨w0, l0, h0⟩ := multi_is_mix n (fun x => J (x, (1, 0))) (hrest (1, 0))
    obtain ⟨w1, l1, h1⟩ := multi_is_mix n (fun x => J (x, (0, 1))) (hrest (0, 1))
    refine ⟨w0 ++ w1, by simp [l0, l1]; constructive_arith, ?_⟩
    intro ⟨x, c⟩
    have hc : J (x, c) = c.1 * J (x, (1, 0)) + c.2 * J (x, (0, 1)) := by
      have e : c = (c.1 * 1 + c.2 * 0, c.1 * 0 + c.2 * 1) := by
        rcases c with ⟨p, q⟩; simp only [Prod.mk.injEq]; constructor <;> constructive_arith
      rw [e, hadd x (c.1 * 1, c.1 * 0) (c.2 * 0, c.2 * 1), hscl x c.1 (1, 0), hscl x c.2 (0, 1)]
      simp only []
      have e1 : (c.1 * 1 + c.2 * 0) = c.1 := by constructive_arith
      have e2 : (c.1 * 0 + c.2 * 1) = c.2 := by constructive_arith
      rw [e1, e2]
    rw [hc, h0 x, h1 x]
    simp only [prods]
    rw [dot_append _ _ _ _ (by rw [l0, List.length_map, prods_length]), dot_map, dot_map]

/-- **No product is wasted.** A mix that reads 0 on every row of cells has every weight 0, so different weights give
    different readings: the 2^n products are independent. -/
theorem mix_unique : ∀ (n : Nat) (w : List R), w.length = 2 ^ n → (∀ x, dot w (prods n x) = 0) → ∀ a ∈ w, a = 0
  | 0, w, hl, h => by
    match w, hl with
    | [a], _ =>
      have := h (); simp [prods, dot] at this; intro b hb; simp at hb; rw [hb]; constructive_arith
  | n + 1, w, hl, h => by
    have hl' : (w.take (2 ^ n)).length = 2 ^ n := by
      rw [List.length_take, hl]; exact Nat.min_eq_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    have hd' : (w.drop (2 ^ n)).length = 2 ^ n := by simp [hl]; constructive_arith
    have split : ∀ x c, dot w (prods (n + 1) (x, c))
        = c.1 * dot (w.take (2 ^ n)) (prods n x) + c.2 * dot (w.drop (2 ^ n)) (prods n x) := by
      intro x c
      conv => lhs; rw [← List.take_append_drop (2 ^ n) w]
      simp only [prods]
      rw [dot_append _ _ _ _ (by rw [hl', List.length_map, prods_length]), dot_map, dot_map]
    have z0 : ∀ x, dot (w.take (2 ^ n)) (prods n x) = 0 := by
      intro x; have := split x (1, 0); have h' := h (x, (1, 0)); rw [h'] at this; simp only [] at this; constructive_arith
    have z1 : ∀ x, dot (w.drop (2 ^ n)) (prods n x) = 0 := by
      intro x; have := split x (0, 1); have h' := h (x, (0, 1)); rw [h'] at this; simp only [] at this; constructive_arith
    intro a ha
    rw [← List.take_append_drop (2 ^ n) w, List.mem_append] at ha
    rcases ha with ha | ha
    · exact mix_unique n _ hl' z0 a ha
    · exact mix_unique n _ hd' z1 a ha

/-! ## Three cells -/

/-- Three two-part cells as a row. -/
def row3 (a b c : R × R) : Cells R 3 := ((((), a), b), c)

/-- The record of three cells is the eight products, one entry from each cell. -/
theorem prods_three (a b c : R × R) : prods 3 (row3 a b c) =
    [a.1 * b.1 * c.1, a.2 * b.1 * c.1, a.1 * b.2 * c.1, a.2 * b.2 * c.1,
     a.1 * b.1 * c.2, a.2 * b.1 * c.2, a.1 * b.2 * c.2, a.2 * b.2 * c.2] := by
  simp only [row3, prods, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> constructive_arith

/-- **Every reading of three cells that adds and scales in each cell is a fixed mix of the eight products.** -/
theorem three_is_mix (J : Cells R 3 → R) (hJ : Multi 3 J) :
    ∃ w : List R, w.length = 8 ∧ ∀ a b c, J (row3 a b c) = dot w (prods 3 (row3 a b c)) := by
  obtain ⟨w, hl, h⟩ := multi_is_mix 3 J hJ
  exact ⟨w, hl, fun a b c => h _⟩

/-- Flipping the signs of any two of the three cells leaves every product unchanged. -/
theorem three_flip (a b c : R × R) :
    prods 3 (row3 (-a.1, -a.2) (-b.1, -b.2) c) = prods 3 (row3 a b c) ∧
    prods 3 (row3 a (-b.1, -b.2) (-c.1, -c.2)) = prods 3 (row3 a b c) ∧
    prods 3 (row3 (-a.1, -a.2) b (-c.1, -c.2)) = prods 3 (row3 a b c) := by
  simp only [prods_three, List.cons.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩⟩ <;> constructive_arith

/-- So no adding reading of three cells can tell a row from the row with two cells flipped. -/
theorem three_reading_flip (J : Cells R 3 → R) (hJ : Multi 3 J) (a b c : R × R) :
    J (row3 (-a.1, -a.2) (-b.1, -b.2) c) = J (row3 a b c) := by
  obtain ⟨w, _, h⟩ := three_is_mix J hJ
  rw [h, h, (three_flip a b c).1]

/-- The complex product of three cells, a·b·c (each cell x + iy). -/
def gm (x y : Int × Int) : Int × Int := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- The eight products of three cells span all eight directions: at the eight rows of unit cells they give the eight
    unit records. -/
theorem three_span :
    [prods 3 (row3 ((1 : Int), (0 : Int)) (1, 0) (1, 0)), prods 3 (row3 ((0 : Int), (1 : Int)) (1, 0) (1, 0)),
     prods 3 (row3 ((1 : Int), (0 : Int)) (0, 1) (1, 0)), prods 3 (row3 ((0 : Int), (1 : Int)) (0, 1) (1, 0)),
     prods 3 (row3 ((1 : Int), (0 : Int)) (1, 0) (0, 1)), prods 3 (row3 ((0 : Int), (1 : Int)) (1, 0) (0, 1)),
     prods 3 (row3 ((1 : Int), (0 : Int)) (0, 1) (0, 1)), prods 3 (row3 ((0 : Int), (1 : Int)) (0, 1) (0, 1))] =
    [[1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0],
     [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1]] := by
  decide

/-- The one-turn triple product a·b·c can't tell (i, i, −1) from (1, 1, 1); the eight products can. -/
theorem triple_loses :
    gm (gm (0, 1) (0, 1)) (-1, 0) = gm (gm (1, 0) (1, 0)) (1, 0) ∧
    prods 3 (row3 ((0 : Int), (1 : Int)) (0, 1) (-1, 0)) ≠ prods 3 (row3 ((1 : Int), (0 : Int)) (1, 0) (1, 0)) := by
  decide

end ManyCells
