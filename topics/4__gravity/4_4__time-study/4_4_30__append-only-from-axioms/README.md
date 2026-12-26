# Does the append-only log follow from the axioms? (Keeping everything does, once axiom 5 keeps any memory; the arrow only moves into its memory dial)

**Tree [4.4.30-O](../../../../docs/TREE.md)** · **forced fit** · open · 4 Gravity, spacetime, time › 4.4 The time study · follows [4.4.19](../4_4_19__append-only-log/README.md), [4.4.20](../4_4_20__grown-helix/README.md) and [4.4.21](../4_4_21__written-edge/README.md)

> **Since then:** Axiom 5, which this page uses, was folded into axiom 6 on Dec 4, 2026 (a frame's tick is one of axiom 6's turns, C113), so read "axiom 5" below as axiom 6's tick. The page is kept as it was written. Current axioms: [docs/AXIOMS.md](../../../../docs/AXIOMS.md).

> **Names:** "log" is a record that only grows, as in computing, not a logarithm; ln is the logarithm. The "memory dial"
> μ is axiom 5's (see [AXIOMS.md](../../../../docs/AXIOMS.md)), not a measure. "The wall" is where a write can't be
> undone. See [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md).

*Dec 3, 2026.* This gap was picked to try first when ranking what keeps Reality Check's
"causes before effects" (L4) and "information is preserved" (T4) at partly. Both lean on C25, an open hypothesis:
the universe is an append-only log of steps of the operation, nothing is erased away from the wall, entropy is how hard
the scattered record is to read back, and time's arrow is that difficulty. The question here: how much of C25 follows
from the axioms as they stand, and where exactly does it stop?

![Keep two, lose nothing; the read-back cost; the film backward](figures/append_only.svg)

## The result first

**C25 splits into three parts, and they come out three different ways.**

1. **"Nothing is erased away from the wall": follows, given axiom 5 (flagged).** Axiom 5 already writes each cell's
   next entry from its last two, next = cur + μ·(cur − prev) + pull(cur). Whenever μ ≠ 0, the last two entries fix the
   one before, for every pull and on any net, so two runs that agree on two steps agree at every step, past and future
   (Lean, `AppendOnly.history_from_two`). A store that overwrites all but the last two entries keeps exactly what an
   append-only log keeps: **append-only is not an extra assumption.** The wall is μ = 0 (plain sync, x = 1), where two
   pasts write the same next (`AppendOnly.wall_forgets`).
2. **"Reading back gets harder": follows when μ < 1, and grows with time.** Each step squeezes the record by μ per
   clock: one cell's step has determinant μ whatever the pull (`AppendOnly.determinant_steps`, n steps give μⁿ), and on 32
   clocks with the sine sync pull the whole step has ln|det| = 32·ln μ (checked). So reading back n steps must undo a
   squeeze of μ^(32n): 195 bits after 40 steps at μ = 0.9, 0 bits at μ = 1. That a squeeze of phase space is the
   entropy made is known physics (see Known vs new), so here the two halves of C25's last sentence, entropy and
   read-back difficulty, are one number.
3. **"Time's arrow is that difficulty": does not follow. It moves into the memory dial.** Reading back is itself an
   axiom-5 write, with memory dial 1/μ (`AppendOnly.readBack_is_write`). Run the film backward and a squeeze (μ < 1)
   becomes a stretch (1/μ > 1) under the same rule. Which side has μ < 1 is one bit the axioms don't set, the same bit
   [4.4.20](../4_4_20__grown-helix/README.md) found. The axioms don't fix μ either (it is a dial, section 5 of AXIOMS.md).

**A miss kept:** a lossless net (μ = 1) can still be hard to read back. From scrambled turns the sync is chaotic, and a
10⁻¹² error in the present reads back to 7×10⁻⁷ after 100 steps (A8), a Loschmidt echo. But at μ = 1 the backward
film is the same write, so the past is exactly as hard as the future: difficulty with no direction, as
[4.4.19](../4_4_19__append-only-log/README.md) found with depth (L15).

**What it does to the score: nothing yet, 0 of 60.** T4 and L4 stay partly. The first two parts rest on flagged
axiom 5, and Reality Check counts a target only when it is proved without a patch. The third part is still open.

## The steps

### Step 1: axiom 5 already is a log (A1, A2, Lean 1 and 2)

Axiom 5 says each entry is written from the last x entries. With x = 2 the write is next = cur + μ·(cur − prev) +
pull(cur), where the pull is any function of the whole net at the current step (the sync of axiom 3 is one). Solve for
prev: prev = cur + (cur − next + pull(cur))/μ. That is the whole proof; Lean does it for every pull and every net
(`readBack_write`, `write_readBack`), then walks it down to any earlier step (`history_from_two`). On numbers: 32
clocks with the sine sync pull, 1000 steps there and back, worst error 6.5×10⁻¹³ (A1); exact fractions at μ = 9/10, 40
steps there and back, the start returns exactly (A2).

So the log can overwrite. It only has to keep its last two entries, which axiom 5 keeps anyway. C29 had shown that
the operation's own writes read back; this extends it to the axiom that actually writes the net.

### Step 2: where it fails, the wall (A3, Lean 3)

At μ = 0 (x = 1, plain sync) the write ignores prev, so two pasts write one next (A3; `wall_forgets`). Plain sync
can also erase through its pull (a relaxing pull merges nearby states), so x = 1 is not a log in this sense. That is
one more way the x = 2 axiom earns its keep, beside the three results it was added for.

### Step 3: the squeeze, and what it costs to read back (A5, A6, A7, Lean 5)

A step maps (prev, cur) to (cur, next). For one cell with a straight-line pull s·cur its matrix is [[0, 1], [−μ, 1 + μ
+ s]], determinant μ for every s (`determinant_stepMat`); n steps with any slopes have μⁿ (`determinant_steps`). For many cells the
block matrix [[0, I], [−μI, X]] has determinant μ^N for any X, so the sine pull changes nothing: ln|det| = 32·ln μ for
μ = 1, 0.9 and 0.5 (A5, worst miss 1.4×10⁻¹⁴). Summed over steps, the bits needed to undo the squeeze are steps ×
clocks × log₂(1/μ): 95 bits after 40 steps at μ = 0.95, 195 at μ = 0.9, none at μ = 1 (A6).

In floating point the squeeze shows as lost digits. From clocks close to agreeing, a 10⁻¹² error in the present reads
back to 10⁻¹⁰ after both 25 and 100 steps at μ = 1, but to 10⁻¹⁰ and then 4×10⁻⁷ at μ = 0.9 (A7).

### Step 4: the film backward (A4, Lean 4)

prev = cur + (1/μ)·(cur − next) + (1/μ)·pull(cur) has exactly axiom 5's form, with next and prev swapped, memory dial
1/μ and the pull scaled by 1/μ (`readBack_is_write`; A4 on numbers). So the same axiom runs either way; what changes is
the dial's side of 1. If μ < 1 is called friction, the backward film has anti-friction. An observer inside can't tell
which is "really" forward from the rule: they can only see which way the record squeezes.

## What this means

- **Keeping is cheap; reading back is what costs.** Axiom 5 makes every overwrite lossless off the wall, so C25's
  information half is no longer a separate hypothesis about the universe: it is what the net does once axiom 5 holds
  with μ ≠ 0.
- **Entropy and read-back difficulty are one number here,** the summed squeeze N·n·ln(1/μ). That is the link C25
  asserted, now a computation, but only for μ < 1.
- **The arrow is not derived.** It sits where 4.4.20 put it, one bit, now named: the side of 1 that axiom 5's memory
  dial is on. Deriving the arrow means deriving why μ < 1 in the direction we call the future. Nothing in the axioms
  does.
- **The importance hinge of C25** ("nothing yet shows the read-back difficulty grows") is now half met: it grows, by
  ln(1/μ) per clock per step, when μ < 1.

## What's open

1. **Why μ < 1, and on which side?** The single missing bit. A lead: if μ comes from the other cells (a clock losing
   its momentum to the waves it sends out, as the unproven loss of C78 does by hand), then μ < 1 forward might follow
   from waves leaving and not arriving, which is the radiation arrow; but that needs its own boundary condition.
2. **Can axiom 5 be dropped here?** Part 1 needs only that some write fixes the past from a finite window. Whether the
   operation alone (C29's writes) can drive the net without axiom 5 is the same question as deriving axiom 5.
3. **That the universe is such a log** stays a hypothesis; this page shows what follows if it is.

## Forced fit

- **Tuned:** flagged axiom 5 at x = 2. It was chosen because other results needed it (C78, 4.4.29.23, 4.4.29.25), not
  derived, so every use of it is a forced fit, this page's included. Nothing else was tuned: μ, κ and the starts are
  free, and the Lean results hold for every pull.
- **Against:** C25's three parts (nothing erased off the wall, read-back difficulty that grows, an arrow from it).
- **Where it broke:** the arrow. The first two parts come out; the third doesn't, because reading back is the same
  write with dial 1/μ (Step 4). A lossless scrambled net is hard to read back with no direction at all (A8).

## Assumptions

- **Axioms used:** axiom 1 only through C29 (background); axioms 2 and 3 for the sync pull in the checks; **axiom 5
  (flagged, unproven until derived)** for every result here, with x = 2.
- **Lean theorems** (`CausalComposition/Topics/Lean_4_4_30__AppendOnly.lean`) hold over any commutative ring, for any net
  (any index type) and any pull that reads the current step. Read-back needs ν with ν·μ = 1. The volume theorems are
  for one cell with a straight-line pull; the many-cell, nonlinear-pull volume is checked numerically only (A5, A6).
- **Modelling:** a ring of 32 clocks, sync pull κ·Σ sin(θⱼ − θᵢ) over the two neighbours, κ = 0.3; floating-point
  checks A1, A5–A8 are numerical, A2 is exact.
- "Bits to read back" means the log₂ of the volume squeeze, the information-theory reading of a phase-space
  contraction; it is a bound on precision needed, not a run time.

## Known vs new

| Claim | Status | Source |
|---|---|---|
| A two-step update next = cur + μ(cur − prev) + F(cur) is invertible iff μ ≠ 0, and with μ = 1 it is the time-reversible Verlet step | known | Verlet 1967; Hairer, Lubich and Wanner 2006 (reversible integrators) |
| A step's phase-space volume factor is μ per degree of freedom (constant damping) | known | standard; e.g. Ott, *Chaos in Dynamical Systems* (dissipative maps) |
| Phase-space contraction rate equals entropy production | known (for thermostatted dynamics) | Andrey 1985; Evans and Morriss 1990; Gallavotti and Cohen 1995 |
| Chaotic reversible dynamics loses its echo exponentially | known | Loschmidt echo; Peres 1984; Jalabert and Pastawski 2001 |
| Axiom 5 makes C25's information half follow: the last two entries hold the whole past off μ = 0, so append-only is not an extra assumption | **reframing** (the algebra is known; reading it as C25's half is ours) | this page, C102 |
| C25's arrow is the side of 1 of axiom 5's memory dial, one bit the axioms don't set | **new reading, a bound** | this page, C102; 4.4.20 for the bit |

## Sources

- L. Verlet, "Computer experiments on classical fluids", Phys. Rev. 159, 98 (1967).
- E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer (2006).
- D. Andrey, "The rate of entropy change in non-Hamiltonian systems", Phys. Lett. A 114, 183 (1985).
- D. J. Evans, G. P. Morriss, *Statistical Mechanics of Nonequilibrium Liquids*, Academic Press (1990).
- G. Gallavotti, E. G. D. Cohen, "Dynamical ensembles in nonequilibrium statistical mechanics", PRL 74, 2694 (1995).
- A. Peres, "Stability of quantum motion in chaotic and regular systems", Phys. Rev. A 30, 1610 (1984).
- R. A. Jalabert, H. M. Pastawski, "Environment-independent decoherence rate in classically chaotic systems", PRL 86,
  2490 (2001).

## Files

- `checks.py`, `checks_output.txt`: checks A1 to A8 (about 2 s; numpy).
- `figures.py`, `figures/append_only.svg`: the picture (standard library only).
- Lean: [`Lean_4_4_30__AppendOnly.lean`](../../../../lean-causal-composition/CausalComposition/Topics/Lean_4_4_30__AppendOnly.lean).
