**Tree [4.4.29.32.1.1-O](../../../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../../README.md) › [4.4.29.32 why complex](../../README.md) › [4.4.29.32.1 deriving axioms 6 and 7](../README.md)

> **Since then:** This was an earlier route to axiom 6. Since Dec 5, 2026 axiom 6 rests on axiom 2's own zero (C119), and axiom 7 on four rules (C120). The page is kept as it was written. Current axioms: [docs/AXIOMS.md](../../../../../../../docs/AXIOMS.md).

# Turns built by the operation: does axiom 7's reading also give axiom 6?

> Brennan, Dec 3, 2026, 20:38 UTC: "Let's keep hammering away at the law from a purely mathematical approach. No
> picture". At 20:53: "if we've identified something as central and not proven, I think we can just keep working on it
> until we run into an answer." At 21:23, on axiom 7's note: "Just pick one, and I will be happy with it."

**Round 2 (Dec 3, 22:08): a clock's turn that comes home uses the value once (Lean), so axiom 6 follows from axiom 7's
reading, a clock that comes home and one dial per cell, for values that never wrap round.**

**Result (round 1). Not on its own, but nearly. Axiom 7's reading, "made only by the operation itself", applied to a cell's own
value gives axiom 6 exactly when a turn uses the value once: then, in Lean and for any ring, the turn multiplies the
value's slope by values on the left and right. The reading also rules out the one known counterexample (the split
rung's quarter swap). What it doesn't rule out is using the value several times: the cube v ∘ (v ∘ v) is built by the
operation and even carries the operation to itself, but it multiplies by no fixed value.** So axiom 6's flag stays, and
it now comes down to one plain reading: a turn uses the cell's value once.

## The question

[Axiom 6](../../../../../../../docs/AXIOMS.md) says a cell's value turns only by multiplication by values of the same
kind. [4.4.29.32.1](../README.md) showed this is "closure" (a cell changes only by the operation's own steps, C104) and
that the operation's laws alone can't give it: on the split rung, pairs multiplied place by place, the map
(x, y) ↦ (−y, x) is a quarter turn of the plane but no value multiplies like it (`split_turn_not_step`). Axiom 7 now
rests on the joint being built from entries and numbers by the operation itself ([3.3.3.3.1](../../../../../../3__quantum/3_3_3__entanglement/3_3_3_3__product-forced/3_3_3_3_1__algebraic-joint/README.md), C111).
Does the same reading, applied to the value itself, give axiom 6?

## What was found

1. **Value used once: axiom 6's form, in Lean** (`once_is_mult`). Build a change from the value v by the operation on
   one dial, putting any values c on the left or right of what you have, v entering once. Then
   1 + T(v) = L·(1 + v)·R, with L and R products of slopes 1 + c. That is "multiplication by values", on both sides,
   and it holds where order matters (any ring, quaternions and matrices included). It is the lift
   1 + (a ∘ b) = (1 + a)(1 + b) used over and over.
2. **The counterexample is gone** (`place_by_place`, `swap_not_built`). On the split rung, whatever the operation
   builds from the value, numbers and dials acts place by place: the first place depends only on the first place. The
   quarter swap moves y into the first place, so the operation can't build it. The one map that showed the bare laws
   fall short is not something the operation makes.
3. **Using the value more than once escapes** (`cube_keeps_op`, `cube_not_mult`). v ∘ (v ∘ v) cubes the slope:
   1 + T(v) = (1 + v)³. On a commuting rung it carries the operation to itself, T(a ∘ b) = T(a) ∘ T(b), and on the
   real line it is one to one (checks.py), yet no fixed values L, R give (1 + v)³ = L·(1 + v)·R. On complex values it
   triples a slope's angle instead of adding a fixed one. So the reading "built by the operation", taken as is, allows
   power maps, and these are not multiplications.
4. **Round 2: a clock that comes home uses the value once** (`one_dial_form`, `home_forces_degree_one`,
   `home_turn_is_mult`; Dec 3, 22:08, on the standing direction to keep going). On one dial, whatever the operation
   builds from the value, using it any number of times, comes out as a fixed value times a power of the slope:
   1 + T(v) = C·(1 + v)^d. A clock's tick, repeated, comes back home. If some number of ticks brings every value home,
   then C·m^(d^n) = m for every slope m, so d = 1: the tick uses the value once and multiplies the slope by a fixed
   value. The cube fails exactly here: its ticks give powers 3, 9, 27 and never come home. This needs values that never
   wrap round: on integers mod p the map m ↦ m^p is the identity, so a power can come home there.

5. **Round 3: undoing is enough, and no time direction gives it** (`undone_turn_is_mult`; Dec 3, 23:59, Brennan: "let's
   look at that and see which piece of that is harder to show"). Does axiom 2's clock give finite order? Not quite: a
   clock that ticks by a step that isn't a whole fraction of a turn never comes home exactly. But Lean shows finite
   order is more than needed: if some change built by the operation undoes the turn, the turn uses the value once
   (degrees multiply, d·d′ = 1). A turn of finite order is undone by its remaining ticks, and with no time direction
   (C35, proved) every step can be undone. So axiom 6 follows from axiom 7's reading and no time direction, the same
   source that gives axiom 5 two entries; the undoing must itself be built by the operation, which is axiom 7's reading
   again.

6. **Round 4: can the undoing itself be derived?** (Dec 4, 03:22, Brennan: "Stay on six"). Not from what's proved.
   No time direction (C35) shows one two-way rule that undoes exactly; it doesn't say every turn must be undoable. The
   nearest weaker reading, "a turn loses no information", is not enough on whole numbers: squaring loses it (v and
   −2 − v square alike, `square_loses`), but cubing keeps it (`cube_keeps`) and still no built turn undoes the cube
   (`cube_not_undone`): the undoing would be a cube root. On complex values keeping information would be enough (a
   polynomial that sends no two complex values to one has degree 1, known), but complex values come from axioms 6 and
   7, so that route is circular. What's missing is a statement about time: every step can be run backward by a step
   the operation builds.

7. **Round 5: smooth both ways, the wall included** (`steep_at_wall`, `no_smooth_undo`, `one_power_undo`; Dec 4,
   03:26, Brennan: "Yes, let's just look at that", after saying squaring and cubing are so simple there should be a way
   around them). Ask instead that a turn and its undo both be smooth at every value. A built turn is C·s^d on the slope
   s = 1 + v. For d ≥ 2 it is flat at the wall s = 0 (v = −1), so near the wall it climbs C·s^d over a run of s and its
   undo is steeper than any bound: on rationals no undo has a bounded slope there (Lean), while a smooth undo would
   (its slope at the wall). For d = 1 the undo y ↦ y / C has slope 1 / C everywhere. So smooth both ways forces d = 1
   with no wrap-round and no complex values. Two limits: it rests entirely on the wall (away from it the cube's undo
   s^(1/3) is smooth), which makes it a cousin of "no tear at the wall", already shown independent of the operation
   (C111); and the step "smooth means a bounded slope at the point" is calculus, not Lean. On built turns it says the
   same as "can be undone by the operation": it asks less of the undo (any smooth map) and more at the wall.

So "used once" is no longer a separate reading: **axiom 6 follows from axiom 7's reading, a clock that comes home and
one dial per cell**, for values that never wrap round (Lean, commuting values; the version where order matters is
round 1's, with "used once" assumed).

## What it means

Axiom 6 follows from axiom 7's reading plus one more plain reading: **a turn uses the cell's value once**. With both,
turns are exactly the operation's own steps, on either side. This is the same shape as axiom 7's story: the bare laws
leave room, and a reading of "nothing is made except by the operation" closes most of it. Whether "the value is used
once" can itself be drawn from the axioms (for instance from a turn being the same at every size of value, or from a
clock that ticks by one repeated step) is the open question. On the maintainer's approval (Dec 3, 22:05, "Yes, reword them"),
axiom 6's note on [AXIOMS.md](../../../../../../../docs/AXIOMS.md) now rests on this reading; its flag stands. On his "Swap it" (22:18) it
now rests on round 2's instead: a turn has finite order (Tⁿ = id), values don't wrap round. On Dec 4, 03:19 ("we wanna have assumptions that require less") it rests on round 3's, the weaker one: a turn can be undone by a turn built by the operation, values don't wrap round.

## Assumptions

- Section A: one dial (scaled to dial 1), values in any ring, values on either side free. A dial-0 step (adding c)
  is a shift, which moves the wall, and is not counted as a turn.
- Section B: the split rung over any commutative ring with 0 ≠ −1; numbers and dials sit as (c, c).
- Section C: integers in Lean; the one-to-one property and the angle tripling are checked numerically only.

## Known vs new

- Known: the lift 1 + k(a ∘ b) = (1 + ka)(1 + kb) (the multiplicative formal group law, C01, C02); polynomial maps act
  place by place on a product of rings (standard); power maps are endomorphisms of a commutative multiplicative group
  (standard).
- Ours (reframing): reading axiom 6 as "built by the operation, value used once", the Lean proof that this gives
  axiom 6's form on any ring, and the cube as the witness that "used once" is needed.

## Checks

`python3 tools/run_checks.py` runs [checks.py](checks.py); saved output in [checks_output.txt](checks_output.txt).
Lean: [Lean_4_4_29_32_1_1__TurnsBuilt.lean](../../../../../../../lean-library/FusedAlgebra/Topics/Lean_4_4_29_32_1_1__TurnsBuilt.lean).

## Sources

- M. Lazard, "Sur les groupes de Lie formels à un paramètre", Bull. SMF 83 (1955), for the formal group law.
- 4.4.29.32.1 (closure reading, `split_turn_not_step`) and 3.3.3.3.1 (axiom 7's reading) in this repo.
