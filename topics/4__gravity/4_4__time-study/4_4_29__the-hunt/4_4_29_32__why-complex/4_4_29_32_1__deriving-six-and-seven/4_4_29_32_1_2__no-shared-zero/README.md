**Tree [4.4.29.32.1.2-O](../../../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study › [4.4.29 the hunt](../../../README.md) › [4.4.29.32 why complex](../../README.md) › [4.4.29.32.1 deriving axioms 6 and 7](../README.md)

# No shared zero: does axiom 2 give axiom 6?

> Brennan, Dec 4, 2026, picking the next flagged axiom: "Axiom 6". Earlier, on axiom 6 (Dec 3): "we
> wanna have assumptions that require less"; (Dec 4) "I think space is grainy underneath, so we definitely don't
> wanna assume that it's smooth".

**Adopted (Dec 5): axiom 6 now rests on this.**

**Result. Yes, once axiom 2's "each point keeps its own zero" covers a value's size as well as its turn. A turn whose
rule can't tell where a cell's zero sits is multiplication by one fixed value. Nothing else is assumed: not "built by
the operation", not undoing, not smoothness. The proof works on any set, grainy or finite included (Lean). Undoing then
comes for free. If the zero may move only by a turn and not by a size, a turn that depends on a value's size gets
through (the Kerr-type turn), so the flag can come off only if axiom 2's own rulers count as setting a cell's own unit.**

![Three panels: moving the zero then turning, against turning then moving the zero](figures/no_shared_zero.png)

*Move each dot's zero, then turn it (rings), or turn it, then move its zero (dots). For a multiplication (left) they
land together. The cube (middle), which the operation builds, knows where zero is, and the lines show the gap. A turn
that depends on a value's size (right) passes when the zero moves by a pure turn (green) and fails when it moves by a
size (amber).*

## The question

[Axiom 6](../../../../../../../docs/AXIOMS.md) says a cell's value turns only by multiplication by values. Up to now
it rested on two readings ([4.4.29.32.1.1](../4_4_29_32_1_1__turns-built/README.md), C112): a turn is built from the
value by the operation itself (axiom 7's reading), and a turn can be undone by another built turn. Round 4 there showed
the undoing can't be drawn from what's proved, and round 5's way round it (smooth both ways at the wall) assumes
smoothness, which Brennan wants to avoid. Is there a reading that asks less?

## The journey

1. **Where the cube went wrong.** The cube v ∘ (v ∘ v) is the operation's own, keeps the operation, loses no
   information on whole numbers, and still isn't a multiplication (C112). Looking at the left and middle panels, what
   separates it from a multiplication is that it treats one value as special: zero, the identity. Cubing 1 gives 1,
   cubing anything else moves it. A multiplication has no favourite value.
2. **Axiom 2 already says there's no favourite.** Each point keeps its own clock, its own zero of turn, and there is no
   shared one ([AXIOMS.md](../../../../../../../docs/AXIOMS.md), axioms 2 and 3). If the zero is each point's own, a
   turn's rule can't refer to it. Moving the zero by a value c, on the operation, is composing with c. So the reading is
   T(c ∘ v) = c ∘ T(v) for every c and v.
3. **That reading alone gives axiom 6** (`rezero_is_mult`). Put v = e: T(c) = c ∘ T(e). So T is composition with
   the one value t = T(e). On dial k the slope picks up the factor 1 + k·t (`dial_rezero_slope`): a multiplication by
   a value, axiom 6's form. The proof uses only that e is an identity: no grouping, no "built by the operation", no
   undoing, no smoothness, and no rule about values wrapping round. With grouping the converse holds too
   (`rezero_iff`). This is the textbook fact that the maps of a group commuting with every shift on one side are the
   shifts on the other side.
4. **Undoing for free** (`rezero_undone`). Composing with t is undone by composing with t's undo. The piece round 4 of
   4.4.29.32.1.1 couldn't derive is now a consequence.
5. **Grainy and finite: checked by brute force.** On the units mod 5, 7 and 9 (finite groups, no smoothness anywhere),
   every one of the 4⁴, 6⁶ and 6⁶ maps was tried: exactly the multiplications pass (checks.py).
6. **Miss: if the zero can move only by some values, more gets through.** With the zero moved only by ±1, 216 of the
   6⁶ maps on the units mod 7 pass, and only 6 are multiplications. Two named ones, in Lean:
   - Conjugation commutes with moving the zero by any real value, and multiplies by nothing (`conj_real_rezero`,
     `conj_not_mult`). Conjugation is the antiunitary (Wigner) kind of map, the one that reverses time.
   - v ↦ |v|²·v commutes with moving the zero by a quarter turn, and multiplies by nothing (`normscale_phase_rezero`,
     `normscale_not_mult`). Its cousin z ↦ z·e^{i g|z|²} (right panel, checked) is the Kerr-type turn of nonlinear
     wave equations: a turn whose rate depends on a value's size. Moving the zero by a size catches it
     (`normscale_moves_zero`).

   So the reading needs the zero to move by **every** value, a size as well as a turn. A clock alone fixes a zero of
   turn. Axiom 2's frames also carry their own rulers (Dec 1, "Make it a frame"), and a frame's own rulers are a
   frame's own unit; C107 already finds that a dial chosen cell by cell is only a change of units. Reading the rulers as
   a cell's own unit of size is what closes the gap.

## What it means

Axiom 6 no longer needs axiom 7's reading or an undoing assumption. It follows from axiom 2, read as: **a frame's zero
is its own, its turn and its size both.** That asks less than before and is a reading of an axiom already in place, not
a new piece. The one choice left is whether axiom 2's own rulers set a cell's own unit of size; without that,
size-dependent turns are allowed, and they are exactly the nonlinear turns quantum mechanics rules out by fiat. With
it, a turn that depends on a value's size is out: the linearity of turns comes from no shared zero.

The folded part (a frame's tick counts as one of axiom 6's turns, Dec 4) still rests on reading a frame's last
two entries as one two-part value. Given that, the same theorem makes the tick a multiplication.

the maintainer took this reading (Dec 5, in the main chat: "1. yes"). Axiom 6's note on
[AXIOMS.md](../../../../../../../docs/AXIOMS.md) now rests on axiom 2's own zero, turn and size both, and the two old
readings drop ([change log](../../../../../../../docs/AXIOM-CHANGELOG.md)). The flag stays for the tick part only.

## Assumptions

- Section A: any set with a right identity (`op v e = v`); the converse and undoing also use grouping and an undo.
- Section C: dial k over the integers.
- Section D: integers and Gaussian integers in Lean; the Kerr turn, the brute-force counts on finite groups and the
  figure are checked numerically only.
- Modelling reading: moving a frame's zero by c is composing with c, and axiom 2 lets c be any value. Where order
  matters, the zero moves on one side and turns multiply on the other.

## Known vs new

- Known: the maps of a group that commute with every left shift are exactly the right shifts (standard; the
  centralizer of the left regular action, Cayley). Covariance under a change of frame as the source of linear laws is
  the relativity principle's pattern. Conjugation as the antiunitary escape (Wigner 1931). Nonlinear phase-equivariant
  evolutions such as z·e^{i g|z|²} (Kerr; Weinberg's nonlinear quantum mechanics, 1989) and the fact that they allow
  signalling (Gisin 1990; Polchinski 1991).
- Ours (reframing): reading axiom 2's own zero as a symmetry of turns, the Lean proof that it gives axiom 6 on any set
  with no smoothness, and the bound that it needs moves by size, not only by turn.

## Checks

`python3 tools/run_checks.py` runs [checks.py](checks.py); saved output in [checks_output.txt](checks_output.txt).
Figure: [figure.py](figure.py). Lean:
[Lean_4_4_29_32_1_2__NoSharedZero.lean](../../../../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_29_32_1_2__NoSharedZero.lean).

## Sources

- E. Wigner, *Gruppentheorie* (1931), for antiunitary symmetries.
- S. Weinberg, "Testing quantum mechanics", Ann. Phys. 194 (1989) 336.
- N. Gisin, "Weinberg's non-linear quantum mechanics and supraluminal communications", Phys. Lett. A 143 (1990) 1;
  J. Polchinski, "Weinberg's nonlinear quantum mechanics and the Einstein-Podolsky-Rosen paradox", Phys. Rev. Lett. 66
  (1991) 397.
- 4.4.29.32.1.1 (C112) and C107 in this repo.
