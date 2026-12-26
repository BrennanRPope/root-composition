/-
  Tests of Lean_0_1_1__Independence: the number systems that each break one axiom of the operation and keep the others.
  How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Foundations.Lean_0_1_1__Independence

open CircFound.Independence
open CircleOp (TwoByTwoMatrix)

/-! ## The conditions A1 to A4 and M1 to M4, one at a time, on a clock of 5 hours

There every number can be tried, so whether a condition holds for an operation is found by looking. -/

private instance (o : Ops (Fin 5)) : Decidable (A1 o) := by unfold A1; infer_instance
private instance (o : Ops (Fin 5)) : Decidable (A2 o) := by unfold A2; infer_instance
private instance (o : Ops (Fin 5)) : Decidable (A3 o) := by unfold A3; infer_instance
private instance (o : Ops (Fin 5)) : Decidable (A4 o) := by unfold A4; infer_instance
private instance (o : Ops (Fin 5)) : Decidable (M1 o) := by unfold M1; infer_instance
private instance (o : Ops (Fin 5)) : Decidable (M2 o) := by unfold M2; infer_instance
private instance (o : Ops (Fin 5)) : Decidable (M3 o) := by unfold M3; infer_instance
private instance (o : Ops (Fin 5)) : Decidable (M4 o) := by unfold M4; infer_instance

/-- The ordinary operation on the clock, a + b + a·b, with its wall at −1 = 4. -/
private def clock : Ops (Fin 5) := ⟨0, (· + ·), (- ·), fun a b => a + b + a * b, 4⟩

#guard A1 clock ∧ A2 clock ∧ A3 clock ∧ A4 clock ∧ M1 clock ∧ M2 clock ∧ M3 clock ∧ M4 clock

-- Adding: how it is grouped (A1), and in which order (A2). "The first of the two" and "the second" can be grouped either way
-- but see the order, and −(a + b) is the other way round.
#guard A1 { clock with add := fun a _ => a } ∧ ¬ A2 { clock with add := fun a _ => a }
#guard A1 { clock with add := fun _ b => b } ∧ ¬ A2 { clock with add := fun _ b => b }
#guard ¬ A1 { clock with add := fun a b => -(a + b) } ∧ A2 { clock with add := fun a b => -(a + b) }
-- a·a·b does neither, though with a 0 anywhere it seems to: 1 and 2 give 2 or 4, and 2, 1 and 1 give 1 or 4.
#guard ¬ A1 { clock with add := fun a b => a * a * b } ∧ ¬ A2 { clock with add := fun a b => a * a * b }
-- Adding 0 on the right changes nothing (A3). Taking away has that too, though not on the left.
#guard A3 { clock with add := fun a b => a - b }
#guard ¬ A3 { clock with add := fun a b => b - a }
#guard ¬ A3 { clock with zero := 1 }
-- The negative, then the number, gives 0 (A4): with a + 2b and 3a for the negative, 3a + 2a = 0. With
-- 2a + b it is 6a + a, which is 2a.
#guard A4 { clock with add := fun a b => a + 2 * b, neg := fun a => 3 * a }
#guard ¬ A4 { clock with add := fun a b => 2 * a + b, neg := fun a => 3 * a }
#guard ¬ A4 { clock with zero := 1 }

-- The operation: its order (M1) and its grouping (M2), with the same examples.
#guard ¬ M1 { clock with circ := fun a _ => a } ∧ M2 { clock with circ := fun a _ => a }
#guard ¬ M1 { clock with circ := fun _ b => b } ∧ M2 { clock with circ := fun _ b => b }
#guard M1 { clock with circ := fun a b => -(a + b) } ∧ ¬ M2 { clock with circ := fun a b => -(a + b) }
#guard ¬ M1 { clock with circ := fun a b => a * a * b } ∧ ¬ M2 { clock with circ := fun a b => a * a * b }
-- Whatever meets the wall on the right becomes the wall (M3). "The second of the two" does that, and "the first" doesn't.
#guard M3 { clock with circ := fun _ b => b }
#guard ¬ M3 { clock with circ := fun a _ => a }
#guard ¬ M3 { clock with wall := 3 }
-- a ∘ (b + c) = a ∘ b + a ∘ c − a (M4). "The first of the two" gives a = a + a − a. Multiplying has no a to take off.
#guard M4 { clock with circ := fun a _ => a }
-- With "the first of the two" for adding, both sides are a ∘ b.
#guard M4 { clock with add := fun a _ => a }
-- With taking away for adding, the brackets count: a = (a − a) − (−a), where a − (a − (−a)) would be −a.
#guard M4 { clock with add := fun a b => a - b, circ := fun a _ => a }
#guard ¬ M4 { clock with circ := fun _ b => b + 1 }
#guard ¬ M4 { clock with circ := (· * ·) }

/-! ## Whole numbers with a chosen operation and wall -/

-- Adding, turning the sign and 0 are the ordinary ones. The operation and the wall are the ones handed in.
#guard (intOps (fun a b => a - 2 * b) 7).zero = 0
#guard (intOps (fun a b => a - 2 * b) 7).add 3 4 = 7
#guard (intOps (fun a b => a - 2 * b) 7).neg 3 = -3
#guard (intOps (fun a b => a - 2 * b) 7).circ 3 4 = -5
#guard (intOps (fun a b => a - 2 * b) 7).wall = 7

/-! ## Two-by-two matrices, where order matters -/

#guard TwoByTwoMatrix.add (⟨1, 2, 3, 4⟩ : TwoByTwoMatrix Int) ⟨5, 6, 7, 9⟩ = ⟨6, 8, 10, 13⟩
#guard TwoByTwoMatrix.neg (⟨1, -2, 3, -4⟩ : TwoByTwoMatrix Int) = ⟨-1, 2, -3, 4⟩
-- Rows times columns: 1·5 + 2·7 = 19, 1·6 + 2·8 = 22, 3·5 + 4·7 = 43, 3·6 + 4·8 = 50. The other order gives another matrix.
#guard TwoByTwoMatrix.mul (⟨1, 2, 3, 4⟩ : TwoByTwoMatrix Int) ⟨5, 6, 7, 8⟩ = ⟨19, 22, 43, 50⟩
#guard TwoByTwoMatrix.mul (⟨5, 6, 7, 8⟩ : TwoByTwoMatrix Int) ⟨1, 2, 3, 4⟩ = ⟨23, 34, 31, 46⟩

-- The operation is A + B + A·B, so it depends on the order too. The zero matrix changes nothing, and the wall takes everything.
#guard matOps.circ ⟨1, 2, 3, 4⟩ ⟨5, 6, 7, 8⟩ = ⟨25, 30, 53, 62⟩
#guard matOps.circ ⟨5, 6, 7, 8⟩ ⟨1, 2, 3, 4⟩ = ⟨29, 42, 41, 58⟩
#guard matOps.circ ⟨1, 2, 3, 4⟩ matOps.zero = ⟨1, 2, 3, 4⟩
#guard matOps.circ ⟨1, 2, 3, 4⟩ matOps.wall = matOps.wall
#guard matOps.zero = ⟨0, 0, 0, 0⟩
#guard matOps.wall = ⟨-1, 0, 0, -1⟩
#guard matOps.add ⟨1, 2, 3, 4⟩ ⟨5, 6, 7, 9⟩ = ⟨6, 8, 10, 13⟩
#guard matOps.neg ⟨1, -2, 3, -4⟩ = ⟨-1, 2, -3, 4⟩

/-! ## Numbers p + q·x + r·y, where grouping matters -/

#guard Tri.add ⟨2, 3, 4⟩ ⟨5, 6, 8⟩ = ⟨7, 9, 12⟩
#guard Tri.neg ⟨2, -3, 4⟩ = ⟨-2, 3, -4⟩
-- What defines them: x·x = y, y·y = x and x·y = 0, in either order.
#guard Tri.mul ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ = ⟨0, 0, 1⟩
#guard Tri.mul ⟨0, 0, 1⟩ ⟨0, 0, 1⟩ = ⟨0, 1, 0⟩
#guard Tri.mul ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = ⟨0, 0, 0⟩
#guard Tri.mul ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ = ⟨0, 0, 0⟩
-- Multiplied out: 2·5 = 10; 2·6 + 3·5 + 4·7 = 55 for x; 2·7 + 4·5 + 3·6 = 52 for y.
#guard Tri.mul ⟨2, 3, 4⟩ ⟨5, 6, 7⟩ = ⟨10, 55, 52⟩
-- Why grouping matters: (x·x)·y = y·y = x, but x·(x·y) = x·0 = 0.
#guard Tri.mul (Tri.mul ⟨0, 1, 0⟩ ⟨0, 1, 0⟩) ⟨0, 0, 1⟩ = ⟨0, 1, 0⟩
#guard Tri.mul ⟨0, 1, 0⟩ (Tri.mul ⟨0, 1, 0⟩ ⟨0, 0, 1⟩) = ⟨0, 0, 0⟩

-- The operation is u + v + u·v again.
#guard triOps.circ ⟨2, 3, 4⟩ ⟨5, 6, 7⟩ = ⟨17, 64, 63⟩
#guard triOps.circ ⟨2, 3, 4⟩ triOps.zero = ⟨2, 3, 4⟩
#guard triOps.circ ⟨2, 3, 4⟩ triOps.wall = triOps.wall
#guard triOps.zero = ⟨0, 0, 0⟩
#guard triOps.wall = ⟨-1, 0, 0⟩
#guard triOps.add ⟨2, 3, 4⟩ ⟨5, 6, 8⟩ = ⟨7, 9, 12⟩
#guard triOps.neg ⟨2, -3, 4⟩ = ⟨-2, 3, -4⟩
