/-
  4.4.29.30 The ruler check on a finite grid: sliding the points never changes the loop turns, at first order
  ============================================================================================================

  Companion: topics/4__gravity/4_4__time-study/4_4_29__the-hunt/4_4_29_30__ruler-check/README.md, section "On a
  finite grid (Dec 15, 2026)", and its grid_checks.py. Core Lean only (no mathlib), no `sorry`, no real numbers.

  Brennan, Dec 15, 2026, on a call: "The ones we know have an issue, let's go ahead and start working on those."
  Background: there are finitely many points (axiom 2a; a collection, axiom 1a). C80 (Einstein's equation from frame sync) leaned on a sync
  cost that charges nothing for sliding the points around, and on a finite net that fairness was the open piece C81
  names. This file proves the part of it that holds exactly on any grid.

  The grid. Points `P` (finitely many or not: nothing here needs a count) and one step per direction,
  `step i : P → P` (the neighbour one cell along direction i). The only assumption is that steps commute: one cell
  along i then one along j lands where one along j then one along i does (true on every square, cubic or periodic
  grid). A value's **forward difference** along i is how much it changes over one step.

  A small change of the frames' rulers is a table h i j of values at each point (the linear part of the metric). Sliding
  every point by a small amount ξ (a relabelling of the points, one value per direction at each point) changes that
  table by the slide's strain, Δᵢξⱼ + Δⱼξᵢ. The **second-difference curvature** of h is the lattice form of the
  linearised Riemann tensor, the first-order part of how far a frame turns when carried round a small loop of cells.

  Proved:
    1. forward differences add and commute (`forwardDifference_sum3`, `forwardDifference_comm`), and any three in a
       row can be taken in reverse order (`forwardDifference_reverse3`);
    2. **sliding the points never changes the curvature**: on any grid whose steps commute, the second-difference
       curvature of h plus a slide's strain equals the curvature of h, in every component and at every point
       (`curvature_of_slide_eq_curvature`). One argument for every grid, every size and every number of
       directions; nothing is a limit.
  So the sync cost built from loop turns is exactly fair to sliding points at first order on a finite grid, which is
  the rung Fierz–Pauli's cost (C69) and Deser's route (C80) start from. Past first order the fairness is not exact on
  a fixed curved grid (Bahr and Dittrich 2009); it returns as the cells shrink (the page gives the known theorems).

  Known math: the linearised Riemann tensor is unchanged by a gauge change (Saint-Venant 1864 for strain; linearised
  Regge calculus keeps it on a flat lattice, Roček and Williams 1981). The single-wave form is already
  `SpaceCurve.strain_flat`; this file is the grid form, which holds for every field on the grid, not one wave.
-/
import FusedAlgebra.Foundations.Lean_9_2_5__ConstructiveRing

namespace SlideFairGrid
open Lean.Grind

set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {P ι : Type}

/-- **Forward difference** along a step: how much a value changes from a point to its neighbour one step on.
    Formally (Δₛ f)(x) = f(s x) − f(x). Finite-difference calculus calls it the forward difference operator. -/
def forwardDifference (s : P → P) (f : P → R) : P → R := fun x => f (s x) - f x

/-- Three values added point by point. -/
def sum3 (a b c : P → R) : P → R := fun y => a y + b y + c y

/-- The forward difference of a sum of three values is the sum of their forward differences. -/
theorem forwardDifference_sum3 (s : P → P) (a b c : P → R) :
    forwardDifference s (sum3 a b c)
      = sum3 (forwardDifference s a) (forwardDifference s b) (forwardDifference s c) := by
  funext y
  simp only [forwardDifference, sum3]
  constructive_arith

/-- Forward differences along two steps that commute can be taken in either order. -/
theorem forwardDifference_comm (s t : P → P) (hst : ∀ x, s (t x) = t (s x)) (f : P → R) :
    forwardDifference s (forwardDifference t f) = forwardDifference t (forwardDifference s f) := by
  funext x
  simp only [forwardDifference]
  rw [hst x]
  constructive_arith

/-- Three forward differences along commuting steps can be taken in reverse order. -/
theorem forwardDifference_reverse3 (step : ι → P → P) (hc : ∀ i j x, step i (step j x) = step j (step i x))
    (a b c : ι) (f : P → R) :
    forwardDifference (step a) (forwardDifference (step b) (forwardDifference (step c) f))
      = forwardDifference (step c) (forwardDifference (step b) (forwardDifference (step a) f)) := by
  rw [forwardDifference_comm (step b) (step c) (hc b c) f,
    forwardDifference_comm (step a) (step c) (hc a c) (forwardDifference (step b) f),
    forwardDifference_comm (step a) (step b) (hc a b) f]

/-- The table of ruler changes after every point slides by ξ: h i j + Δᵢ ξⱼ + Δⱼ ξᵢ (the slide's strain added). -/
def slide (step : ι → P → P) (h : ι → ι → P → R) (ξ : ι → P → R) (i j : ι) : P → R :=
  sum3 (h i j) (forwardDifference (step i) (ξ j)) (forwardDifference (step j) (ξ i))

/-- The second-difference curvature of a table of ruler changes, the lattice form of the linearised Riemann tensor
    (up to its overall sign and the 1/2): Δⱼ Δₘ hᵢₙ + Δᵢ Δₙ hⱼₘ − Δᵢ Δₘ hⱼₙ − Δⱼ Δₙ hᵢₘ. -/
def curvature (step : ι → P → P) (h : ι → ι → P → R) (i j m n : ι) : P → R := fun x =>
  forwardDifference (step j) (forwardDifference (step m) (h i n)) x
    + forwardDifference (step i) (forwardDifference (step n) (h j m)) x
    - forwardDifference (step i) (forwardDifference (step m) (h j n)) x
    - forwardDifference (step j) (forwardDifference (step n) (h i m)) x

/-- **Sliding the points never changes the curvature**, on any grid whose steps commute: the second-difference
    curvature of h plus a slide's strain is the curvature of h, in every component, at every point. -/
theorem curvature_of_slide_eq_curvature (step : ι → P → P)
    (hc : ∀ i j x, step i (step j x) = step j (step i x)) (h : ι → ι → P → R) (ξ : ι → P → R)
    (i j m n : ι) :
    curvature step (slide step h ξ) i j m n = curvature step h i j m n := by
  funext x
  simp only [curvature]
  simp only [slide, forwardDifference_sum3]
  simp only [sum3]
  rw [forwardDifference_reverse3 step hc j m i (ξ n),
    forwardDifference_reverse3 step hc i n j (ξ m),
    forwardDifference_comm (step m) (step n) (hc m n) (ξ i),
    forwardDifference_comm (step n) (step m) (hc n m) (ξ j)]
  constructive_arith

end SlideFairGrid
