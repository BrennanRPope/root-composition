# The count gap: no set grows like half a power set (Dec 14, 2026)

**Tree [1.4.5.1-W](../../../../docs/TREE.md)** · working · 1 Dials › 1.4 Odds t and corner weights

## What this is

A step on the choice-free half of the fractional power set lead ([1.4.5](../README.md)). Without the axiom of
choice, read a set by how many of its elements depend only on a given k atoms. This page proves, in core Lean, that
no such count grows steadily between the two kinds: if it beats every polynomial in k, it can't stay below √2^k from some
point on. A half power set would need a count in between. Status: the counting layer is proved
([Lean_1_4_5_1__SupportCountGap.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_1_4_5_1__SupportCountGap.lean)),
without the axiom of choice. It does not yet rule out a half power set: see "What is still open".

## The picture

```
count held by k atoms
  |                                   ·  power set: 2^(k+1)
  |                                ·
  |                             ·         ← any set whose elements need more and more atoms
  |                          ·  ·            touches at least √2^k at k = 2m
  |                       ·  ·
  |   no set lives here  ·  (faster than every polynomial,
  |                   ·       slower than every exponential)
  |   _______________·__________________ polynomial: elements need at most d atoms
  |  /
  | /  atoms: k
  +------------------------------------------ k
```

## The result

In a model built over atoms (the basic Fraenkel model of set theory without choice), every element depends on a
finite set of atoms, its least support. For a set X, `exactCount m` is how many of its elements have least support
exactly one given m-set of atoms; by symmetry it depends only on m. Then

- **held(k)** = Σ_m layer(k, m) · exactCount(m), because the m-sets inside k atoms are the corners of the k-cube
  with m switches on.
- **Low side.** If no element needs more than d atoms, held(k) ≤ (d + 1) · B · (k + 1)^d.
- **High side.** If some element needs exactly m atoms, held(2m) ≥ 2^m: its copies, one per m-set inside the 2m
  atoms, fill the middle layer of the 2m-cube, and that layer at least doubles each time the cube gains two axes.
- **The gap** (`support_count_gap`): each side has its consequence, the low side when supports stop and the high
  side when they keep occurring. A half-exponential count, faster than every polynomial and slower than every
  exponential, fits neither side, so it belongs to no set whose supports are known to stop or known to keep
  occurring. The theorem is proved without the axiom of choice, so it says less than an either-or: that every set
  falls on one side asks whether an endless search finds anything, which needs excluded middle, and is not claimed.
  (Until Dec 21, 2026 the theorem was stated as that either-or.)
- **Nothing in between** (`no_count_between_polynomial_and_exponential`, Dec 22, 2026): a count that beats every
  polynomial and, from some point on, stays below 2^m at 2m atoms is a contradiction. The gap said as a refusal needs no
  excluded middle: staying below 2^m past N leaves no element that needs exactly m atoms for any m ≥ N, so supports stop
  at N, and then the count is at most a polynomial.

Examples in the file: the atoms (held(k) = k, low side) and the power set of the atoms (finite and cofinite sets,
held(k) = 2^(k+1), high side).

## The journey

- The first idea (Dec 14) was to borrow a known gap: Macpherson's theorem on oligomorphic permutation groups.
  Checked against Cameron's survey: the orbits of one group on n-subsets of its own points grow polynomially or at
  least about e^√n, and for primitive groups exponentially (Macpherson, Proc. London Math. Soc. 46, 1983; Merola,
  European J. Combin. 22, 2001). My first recall had the year and the bound wrong.
- **Miss:** that theorem counts unlabeled patterns of one group on its own points, not labeled elements of a set
  built over the atoms. It doesn't carry over.
- Looking at our own count instead gave the same shape of gap with an elementary proof: one split, at a change in
  shape (supports bounded or not), and the cube's middle layer does the rest.

## Fields, not moves

the project's rule (Dec 14, 2026: "the design surface for the language now includes not only moves, but also fields"):
the set carries one field, `exactCount`; the count `held` is read from it with the cube's layers. No new move.
The cube layers are the library's `layer` (page 0.1.2), the same layers as Fermat's proof golf.

## What is still open

- **A half power set is not ruled out yet.** Without choice, sizes need not compare, and a half step H with
  H(H(X)) = P(X) only promises injections between levels. An injection with support t gives held_X(k) ≤
  held_Y(k + t), so the counts of the levels are ordered, but nothing yet says how H moves a count. The crux is a
  level on the low side (bounded supports): what can a half step do to it?
- The step from a permutation model to the field `exactCount` (least supports exist; the number with least support
  exactly T depends only on |T|) is standard for the basic Fraenkel model and is not formalized here.

## Assumptions

- The theorems carry no hypotheses beyond those stated; core Lean 4, no `sorry`.
- Modelling assumption: a set in the basic Fraenkel model is read through `exactCount`. That reading, and the
  transfer from permutation models to set theory without choice, are on this page only, not in Lean.
- Nothing here is checked only numerically.

## Known vs new

- Least supports and counting by supports in the basic Fraenkel model: known (Jech, *The Axiom of Choice*, 1973).
- Macpherson's gap for orbit counts: known (cited above); not used.
- The count gap for sets built over atoms: unsure. The proof is elementary and the statement is probably folklore
  (it is close to known facts about species and nominal sets), but I have not found it in print.
- Using it as a tool on the half power set question: ours.
