# Proof golf: no halving dial of power sets on any well-ordered sizes, in moves (Dec 14, 2026)

**Tree [9.2.5.3.16-W](../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.3 Proof golf · Lean: `Lean_9_2_5_3_16__GolfDyadicDial.lean`

## What this is

The choice half of the fractional power set lead, written once in moves for every well-ordered scale of sizes. With
the axiom of choice, sizes are well-ordered, and there is no dial of power sets P^(1/2), P^(1/4), …: the values
P^(1/2^k)(x) would have to fall forever. Status: working. Parent: [9.2.5.3 Proof golf](../README.md); the lead:
page [1.4.5](../../../../1__dials/1_4_5__fractional-powerset/README.md), whose `no_dyadic_dial` proved the same with ℕ
standing in for the sizes (that copy was merged into `no_dyadic_dial_nat` here, one proof per fact, Dec 17, 2026). Lean:
[`Lean_9_2_5_3_16__GolfDyadicDial.lean`](../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_3_16__GolfDyadicDial.lean),
core Lean only, no `sorry`.

*Dec 14, 2026.* Brennan, asked to look at each open lead now that the proof language exists: "I'd like to look at
each of them now that we are have added ... the language"; then, of the fractional power set and the rung heights,
"Start both." The set lead came first by his order rule (Dec 11: "work our way up fundamental to not so fundamental").

## The result

Proved, globally: for any scale of sizes whose strict order is well-founded and total, no family F₀, F₁, F₂, … with
F_{k+1} ∘ F_{k+1} = F_k, every level monotone and the top level strictly growing (Cantor's X < P(X)) exists
(`no_dyadic_dial_on_well_ordered_sizes`). One argument covers ℕ, the cardinals under choice and any other
well-ordered scale; there is no case split. Page 1.4.5's theorem comes back as the ℕ setting (`no_dyadic_dial_nat`).

```
size ↑
     │  x ──P^(1)──▶ P(x)
     │  x ─P^(1/2)─▶ P^(1/2)(x)      every level still grows
     │  x ─P^(1/4)─▶ P^(1/4)(x)
     │      ⋮
     │  but P^(1/2^(k+1))(x) < P^(1/2^k)(x): a staircase down, step after step
     │  ▇
     │  ▇ ▆
     │  ▇ ▆ ▅
     │  ▇ ▆ ▅ ▄ …   and a well-ordered scale has no endless way down (descent)
     └────────────────────▶ k
```

## The proof in moves

1. **Every level grows.** If level k + 1 didn't grow at x, applying it twice wouldn't either (monotone), but twice is
   level k, which does grow: x < F_k(x) = F_{k+1}(F_{k+1}(x)) ≤ F_{k+1}(x) ≤ x, so x < x, which descent rules out
   (`dial_levels_grow`, `WellOrderedSizes.irrefl`).
2. **The staircase falls.** Level k + 1 grows at F_{k+1}(x₀), and twice level k + 1 is level k, so
   F_{k+1}(x₀) < F_k(x₀) for every k.
3. **descent along well-founded order** (new candidate move): every value of the staircase has a smaller value of
   the staircase below it, and the scale has no endless way down, so the staircase has no values at all; but F₀(x₀)
   is one. Contradiction.

The new move is `descent` with the order left open: `descent` is its setting lt = (<) on ℕ. Being the same action on
a different object, it is a merge proposal for Brennan's review ([docs/MOVES-REVIEW.md](../../../../../docs/MOVES-REVIEW.md)),
not yet a merge. It is also the move under irreflexivity (step 1), so the proof leans on one move twice.

## The journey

- The read of the four open leads (Dec 14) found that `descent` was already the whole argument for the choice half,
  and that page 1.4.5's `no_descending` and `no_descending_wf` (Nov 25) did its job before the move existed.
- The proof was written in the cloud without a Lean build: installing Lean there was stopped by a safety check.
  Brennan chose to build on his Mac Studio, which compiled it and merged it to main (commit f169ed0, 8 theorems).
- The first draft wasn't imported by the library's index, so a plain build would have skipped it; the import was
  added before the Mac build.
- Not done here: the cardinals themselves. The core library has no cardinals; the scale is a structure
  (`WellOrderedSizes`), and filling it with Mathlib's `Cardinal` (well-founded `<`, Cantor's `cantor`) is the next
  Mathlib step.

## Assumptions

- The theorem's hypotheses: a type of sizes with a strict order `lt` that is well-founded, a weak order `le`, any two
  sizes compared (`lt x y ∨ le y x`), and `lt` then `le` gives `lt`; a starting size; each level monotone for `le`;
  F_{k+1} ∘ F_{k+1} = F_k as functions on sizes; the top level strictly growing.
- Reading it as power sets assumes choice, so that cardinals are well-ordered (in ZF without choice they need not be,
  and the obstruction goes away: Jech–Sochor, Karagila 2014).
- Only proved: nothing here is checked numerically.

## Known vs new

- **Known:** the obstruction is the standard well-ordering argument (no infinite descending chain of cardinals under
  choice); infinite descent is Fermat's; well-founded induction is core Lean's `WellFounded.induction`.
- **New here, small:** writing it once for every well-ordered scale in the proof language, with one move doing both
  the descent and the irreflexivity. Whether a dial exists without choice is still open (page 1.4.5).
