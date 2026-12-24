# The undo: the way back carried as a field (Dec 18, 2026)

**Tree [0.1.8-W](../../../docs/TREE.md)** · working · 0 Trunk: the operation › 0.1 Statement and axioms

> **Names:** some words on this page (inverse, difference, field) also mean something else in standard math, physics or computing. [NAMING-COLLISIONS.md](../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is.** The undo of the operation a ∘ₖ b = a + b + k·ab, made one thing for every dial and every number
system, in [lean-library/FusedAlgebra/Foundations/Lean_0_1_8__Undo.lean](../../../lean-library/FusedAlgebra/Foundations/Lean_0_1_8__Undo.lean).
Status: working; built choice-free and real-free on main's library. Core result
[2.12](../../../docs/AXIOMS.md) since Dec 18, 2026; claim C145. Parent: [0.1 Statement and axioms](../0_1_1__axioms/README.md); axioms are listed only in
[docs/AXIOMS.md](../../../docs/AXIOMS.md).

![The undo as the mirror line, the wall with none, and whole-number splits](undo.png)

*Rebuild: `python3 figures.py` (writes the 256-colour undo.png).*

## Why this page exists

The undo was part of the theory from its earliest form, and it was the hard part: composing was deterministic, but
decomposing meant choosing between different ways to do it, and the choices did not fit together. This page makes the
undo one thing that works the same way on every dial and every number system.

## The picture

Each element a is a line y = (1 + k·a)x + a. Composing two elements is running one line after the other. The undo
of a is the line that runs it backwards: its mirror across y = x. Run a, then its undo, and you get y = x, the
element 0 (panel 1). The one line with no mirror is the flat one, slope 1 + k·a = 0: the wall. A flat line forgets
x, so nothing can bring x back (panel 2).

On both dials the undo has the same shape in the plane of pairs: a is the point (1, a), its undo is the point whose
turn cancels a's, and their product lies on the flat axis, slope 0. The picture is panel 2 of
[page 0.1.9's geometry figure](../0_1_9__aggregate/README.md#each-operation-beside-its-picture).

## The journey

1. **Gathered what was there.** The repo had the undo in at least eight places, each built a little differently:
   the dial-1 circle inverse `circInv` −u/(1 + u) and circle subtraction `msub` (a − b)/(1 + b) on page 0.1, both
   defined with division and Lean's 1/0 = 0 convention; `CircField.back` (a field, on page 0.1.1); the grown
   helix's `undo_comp` and `undo_unique`; motion's `cancel_right_of_undo`; the proof move `shrink_undo`; the
   quasi-inverse rows of abstract algebra; and the dial-1 whole-number undo of sets (`SetsFromOperation.undo_*`).
2. **Compared four ways to define it.**
   - *A formula with division* (−a/(1 + k·a)). Short, but at the wall it silently returns 0, which is wrong, and it
     needs fractions, so it says nothing on whole numbers. **Miss.**
   - *An answer that may be missing* (an optional value with a wall test). Honest at the wall, but the test needs
     a decision procedure for "is this zero", and every use has to unwrap it. **Miss for the core.**
   - *A function that asks for proof you are off the wall.* Works on fractions, but it still divides, so it can't
     reach whole numbers or rings where some off-wall values have no way back. **Miss.**
   - *The undo carried as a field.* An element that has a way back carries it, with the proof that it works:
     `InvertibleOnDial k a` with field `inverse`. Nothing divides, the wall has none by construction, and it works
     on every number system the operation lives in. **The pick.** It is the fields-first rule at work: before
     adding a move, ask whether it is a property the object carries.
3. **Built it in Lean, choice-free.** Everything else follows from the field:
   - the undo is unique, undoes on both sides, cancels, composes, and the undo of the undo is the element;
   - its slope is the reciprocal slope (the move `shrink`), so at the wall there is none;
   - on any ring, a reciprocal c of the slope gives the undo −a·c; on fractions it is −a/(1 + k·a);
   - removing a known part, the **difference** a ⊖ₖ b = a ∘ₖ (undo of b), is the only x with x ∘ₖ b = a, and on
     fractions it is (a − b)/(1 + k·b);
   - the old dial-1 `circInv` and `msub` are its k = 1 case (`circInv_eq_inverse_on_dial_one`,
     `msub_eq_difference_on_dial_one`).
   One first proof of the wall result went through the wall move, which leaned on `grind` and so on the axiom of
   choice. **Miss, fixed at the root:** the wall move now uses the operation's own either-order rule, and one name
   came off the choice to-do list.
4. **Whole numbers.** Only 0 has an undo there, yet removing a known part is still deterministic: x ∘ₖ b = a has a
   whole-number answer exactly when b ≤ a and 1 + k·b divides a − b, the answer is unique, and it is the same
   closed form (a − b)/(1 + k·b), with no fractions.

5. **Which elements have an undo on every dial** (Dec 22, 2026). On any commutative ring, a has an undo on dial k
   exactly when its slope 1 + k·a is a unit (`exists_undo_iff_slope_unit`). An element with an undo on every dial never
   meets a wall (`UndoableOnEveryDial`). In a field only 0 is like that: any other a lies flat on its own dial, −1/a
   (`no_undo_on_own_wall`, `undoableOnEveryDial_iff_eq_zero`). In ring theory these elements form the Jacobson radical;
   the match with Mathlib's definition is on [page 9.1.4](../../9__reviews/9_1_4__mathlib-map/README.md) and needs
   Mathlib to state.

## Composing is deterministic, decomposing needs one choice

This is the part that was hard in the theory's earliest form, and it splits cleanly in two.

- **Removing a part you know is always deterministic.** If you know b, the rest is a ⊖ₖ b, one answer, on every
  dial and every number system off the wall (items 3 and 4).
- **Splitting with no part known is where the choice lives, and it is exactly one part.** Over fractions every
  value splits once for each x you pick, as x ∘ₖ (a ⊖ₖ x); nothing in the value says which x. On whole numbers the
  split into unsplittable parts is unique on dials 0, 1 and 2 and fails from dial 3 up: 110 = 2 ∘₄ 12 = 5 ∘₄ 5
  ([page 7.4.5](../../7__pure-math/7_4_5__whole-number-dial/README.md), `WholeNumberDial.every_irreducible_is_prime_on_dial_iff_le_two`).

So a canonical rule removes the choice in one place only (whole numbers on dials 0 to 2, by unique splitting).
Everywhere else the clean fix is the one software uses: **record the parts when you compose** (keep the history),
and decomposing becomes the deterministic undo of a recorded part. That matches the append-only log reading of
time on [page 4.4.19](../../4__gravity/4_4__time-study/4_4_19__append-only-log/README.md).

## A richer product, not a cleverer undo

A dot product throws information away: knowing one factor and the result does not give the other. The operation is
more like the geometric product: off the wall it keeps everything, so a known factor can always be divided out (the
difference above). What it does not keep is *which* parts went in; a value made from two parts looks the same as
one made from two others. A product that also carries its parts is the recorded pair, which is the same fix as
above. The wall is the one place the operation loses information, like a dot product with zero.

## Assumptions

- The Lean statements assume only a commutative ring (or core `Nat` for the whole-number part, a field for the
  division forms). No real numbers and no choice: the build's `#check_real_free` and `#check_choice_free` pass.
- The whole-number splitting facts are quoted from page 7.4.5, proved there.
- The reading "record the parts" is a design choice argued here, not a theorem.

## Known vs new

- Known: the quasi-inverse of ring theory (an element with a way back under a ∘ b = a + b + ab; Mathlib's
  `IsQuasiregular`), invertible elements carried as data (Mathlib's `Invertible`, `Units`), the inverse of an
  invertible affine map, velocity subtraction in relativity, the real interest rate. Graphics libraries store a
  transform with its inverse for the same reason.
- Reframing: one undo for every dial and every number system, carried as a field, with whole-number removal in
  the same closed form as the fractional one.
- New: nothing claimed as new mathematics.

## A view where negatives are undos

[0.1.8.1](0_1_8_1__sign-symmetric-composition/README.md) reads the operation on a second ruler, where −x is the undo of x and gains and
losses mirror each other. It changes nothing here.

## Duplicates and what is left

The proof index ([docs/PROOF-INDEX.md](../../../docs/PROOF-INDEX.md)) now groups the older copies with this one and
suggests keeping this one. None is deleted: making the dial-1 copies its k = 1 case is pending review by the maintainer.
