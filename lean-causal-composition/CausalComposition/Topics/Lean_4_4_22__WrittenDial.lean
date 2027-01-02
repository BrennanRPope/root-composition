/-
  4.4.22 The written dial: a dial set by the log itself, proved
  =============================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_22__written-dial/README.md and its
  checks.py, which checked these on numbers first (D1, D3, D5, D9). Core Lean 4.37.0-rc1
  only (no mathlib), no `sorry`. Imports Base only.

  A whole map y = m x + b is the pair (m, b). The element a on dial k is the map
  (1 + k·a, a). `comp f g` is "do g, then f": its slope is f.m · g.m and its intercept
  f.m · g.b + f.b. A map's undo needs an inverse of its slope; it is passed in explicitly
  (mi with m · mi = 1), so everything holds in any commutative ring. Theorems 1, 2 and 4
  are stated on the components, so they are plain ring identities.

  What is proved here (the page's D labels in brackets):

    1. The dial of a composite is the content-weighted mean of the dials [D1]. Do f (dial
       k1, value a1), then g (dial k2, value a2): the composite (m3, b3) has
       m3 − 1 = k1·w1 + k2·w2 and b3 = w1 + w2, with w1 = m2·a1 and w2 = a2. Stated
       cross-multiplied, so no division is needed; where b3 has an inverse this is
       k3 = (k1·w1 + k2·w2)/(w1 + w2).
    2. One dial in, one dial out [D3, D6]: composing two elements of dial k gives the
       element a1 ∘ₖ a2 of dial k. A dial the log only adopts never moves.
    3. The climb runs by itself [D5]: the slope of a composite is the product of the
       slopes and the slope of an undo is the inverse slope, so the slope of every write
       of the self-writing log is fixed by the slopes alone, whatever the intercepts.
    4. The symmetric write L(t+1) = L_left ∘ undo(L(t−1)) ∘ L_right is its own mirror
       [D9]: if N = A ∘ undo(O) ∘ B, then undo(O) = undo(A) ∘ N ∘ undo(B), which is the same
       rule for the log read backward with every entry undone.

  What is not proved here, and why:
    - That the climb runs alone for *every* rule made of compositions and undos: 3 is the
      two facts that make it so (slopes multiply, undo inverts), plus the write used on
      the page; the induction over all words is not written out.
    - The one-sided rule's failure without a mirror (a single counterexample, checked on
      numbers as D9), the light cone (C28's `light_cone` covers any rule of this shape),
      and the flat/curved pictures (D8) stay checked results.
-/
import FusedAlgebra.Lean_0_1__Base
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace WrittenDial

open CircleOp Lean.Grind

set_option linter.unusedSectionVars false

section Maps
variable {R : Type} [CommRing R]

/-- Do g, then f: x ↦ f.1 · (g.1 · x + g.2) + f.2. -/
def comp (f g : R × R) : R × R := (f.1 * g.1, f.1 * g.2 + f.2)

/-- The undo of f, given an inverse mi of its slope. That it is one, from both sides, is `invertible`. -/
def undo (f : R × R) (mi : R) : R × R := (mi, -(f.2 * mi))

/-- **A straight map carried with its undo**, for doing one map after another: with mi the reciprocal of its slope, `undo f mi` brings back
    the map that changes nothing, x ↦ 1·x + 0, whichever of the two is done first. The general undo is page 0.1's. -/
def invertible (f : R × R) (mi : R) (slope_turned_over : f.1 * mi = 1) : InvertibleUnder comp (1, 0) f where
  inverse := undo f mi
  comp_inverse := by
    show (f.1 * mi, f.1 * -(f.2 * mi) + f.2) = (1, 0)
    rw [slope_turned_over, show f.1 * -(f.2 * mi) + f.2 = f.2 - f.2 * (f.1 * mi) by constructive_ring, slope_turned_over]
    exact congrArg _ (by constructive_ring)
  inverse_comp := by
    show (mi * f.1, mi * f.2 + -(f.2 * mi)) = (1, 0)
    rw [CommSemiring.mul_comm mi f.1, slope_turned_over]; exact congrArg _ (by constructive_ring)

/-- 1. The dial of a composite is the content-weighted mean of the two dials. Do the
    element a1 of dial k1 (slope m1 = 1 + k1·a1), then the element a2 of dial k2 (slope
    m2 = 1 + k2·a2). The composite has slope m2·m1 and intercept w1 + w2, with w1 = m2·a1
    and w2 = a2, and its slope minus one is k1·w1 + k2·w2. So whatever k3 puts the
    composite on its dial (k3 · intercept = slope − 1) satisfies
    k3 · (w1 + w2) = k1 · w1 + k2 · w2. -/
theorem dial_mean (k1 a1 k2 a2 k3 : R) :
    ((1 + k2 * a2) * (1 + k1 * a1) - 1 = k1 * ((1 + k2 * a2) * a1) + k2 * a2) ∧
    (k3 * ((1 + k2 * a2) * a1 + a2) = (1 + k2 * a2) * (1 + k1 * a1) - 1 →
      k3 * ((1 + k2 * a2) * a1 + a2) = k1 * ((1 + k2 * a2) * a1) + k2 * a2) := by
  constructor
  · constructive_ring
  · intro h; constructive_arith

/-- 1'. The same on the maps themselves: the composite of the element a1 of dial k1 and
    the element a2 of dial k2 is the map with slope (1 + k2·a2)(1 + k1·a1) and intercept
    w1 + w2, w1 = (1 + k2·a2)·a1, w2 = a2. -/
theorem dial_mean_maps (k1 a1 k2 a2 : R) :
    comp (1 + k2 * a2, a2) (1 + k1 * a1, a1) =
      ((1 + k2 * a2) * (1 + k1 * a1), (1 + k2 * a2) * a1 + a2) := rfl

/-- 2. One dial in, one dial out: composing the elements a1 and a2 of dial k gives a map
    on dial k again (slope − 1 = k · intercept), and its intercept is a1 ∘ₖ a2. So a log
    whose entries all come from one dial never leaves it: a dial the log only adopts
    never moves. -/
theorem same_dial (k a1 a2 : R) :
    ((1 + k * a2) * (1 + k * a1) - 1 = k * ((1 + k * a2) * a1 + a2)) ∧
    ((1 + k * a2) * a1 + a2 = circK k a1 a2) := by
  unfold circK
  constructor
  · constructive_ring
  · constructive_ring

/-- 3a. The slope of a composite is the product of the slopes, whatever the intercepts. -/
theorem slope_comp (f g : R × R) : (comp f g).1 = f.1 * g.1 := rfl

/-- 3b. The slope of one write of the self-writing log, A ∘ undo(O) ∘ B, is A's slope
    times O's inverse slope times B's slope: no intercept enters. -/
theorem slope_of_write (A O B : R × R) (oi : R) :
    (comp (comp A (undo O oi)) B).1 = A.1 * oi * B.1 := rfl

/-- 3. The climb runs by itself: two writes whose entries have the same slopes have the
    same slope, however different their intercepts (and so their dials) are. The dial
    never feeds back into the climb. -/
theorem climb_runs_alone (A A' O O' B B' : R × R) (oi : R)
    (hA : A.1 = A'.1) (hB : B.1 = B'.1) :
    (comp (comp A (undo O oi)) B).1 = (comp (comp A' (undo O' oi)) B').1 := by
  rw [slope_of_write, slope_of_write, hA, hB]

/-- 4. The symmetric write is its own mirror. Let the neighbours be A = (a1, a2) and
    B = (b1, b2) and the entry one row back O = (o1, o2), with inverses ai, bi of the slopes of A and B (oi is the slope O's undo used).
    The new entry N = A ∘ undo(O) ∘ B has slope a1·oi·b1 and intercept
    a1·oi·b2 + a1·(−o2·oi) + a2. Then undo(O) = undo(A) ∘ N ∘ undo(B), both parts: the
    log read backward with every entry undone obeys the same rule. -/
theorem sandwich_mirror (a1 a2 b1 b2 o2 ai bi oi : R)
    (ha : a1 * ai = 1) (hb : b1 * bi = 1) :
    (oi = ai * (a1 * oi * b1) * bi) ∧
    (-(o2 * oi) = ai * (a1 * oi * b1) * -(b2 * bi) +
      (ai * (a1 * oi * b2 + (a1 * -(o2 * oi) + a2)) + -(a2 * ai))) := by
  constructor
  · constructive_arith
  · constructive_arith

/-- 4'. The same on the maps themselves: undo(O) = undo(A) ∘ (A ∘ undo(O) ∘ B) ∘ undo(B). -/
theorem sandwich_mirror_maps (A B O : R × R) (ai bi oi : R)
    (ha : A.1 * ai = 1) (hb : B.1 * bi = 1) :
    undo O oi = comp (comp (undo A ai) (comp (comp A (undo O oi)) B)) (undo B bi) := by
  have h := sandwich_mirror A.1 A.2 B.1 B.2 O.2 ai bi oi ha hb
  show (oi, -(O.2 * oi)) = (ai * (A.1 * oi * B.1) * bi,
    ai * (A.1 * oi * B.1) * -(B.2 * bi) + (ai * (A.1 * oi * B.2 + (A.1 * -(O.2 * oi) + A.2)) + -(A.2 * ai)))
  exact Prod.ext h.1 h.2

end Maps

end WrittenDial
