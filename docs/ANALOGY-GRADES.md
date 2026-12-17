# Analogy grades: when a likeness between two fields is real

Brennan, Dec 16, 2026 (evening): he floated "metaphorical analysis", finding patterns among unlike things to find what
is underneath, and a "property theory" where "an element of the set is only defined by its properties", "a lot like
pattern matching in C#"; "they kind of go hand in hand"; "Views and shapes". Then "Add both", for this page and the
entries in [INTUITIONS.md](INTUITIONS.md).

This page gives a test for any remark in the repo that one thing "looks like" another, including the cross-field naming
rule (a move's name should match its name in maths, physics, computing and graphics). It is known mathematics put to a
new use here, not a new result.

## The test

**An analogy is real to the extent that a map between the two sides commutes with their composition steps.** Map, then
compose, must give the same as compose, then map. In maths that map is a homomorphism (a functor between categories).
Matching outputs is not enough: two lists of numbers can line up with no map behind them.

In the language's own words: a **shape** is what no change of view can alter, a **view** is one way of looking (the
`view_as` moves change it, plain verbs change the shape), and an analogy is two things with the same shape under
different views.

## The grades

| Grade | What carries over | Example in the repo |
|---|---|---|
| **same thing** (isomorphism) | every property, both ways | On a dial k that can be divided by (any nonzero fraction), the slope view a ↦ m = 1 + k·a turns a ∘ₖ b into multiplication of slopes and back: (1 + ka)(1 + kb) = 1 + k(a + b + kab). |
| **faithful corner** (embedding) | every property of one side, into part of the other | Dial k = 2 on whole numbers: the slope view lands on the odd numbers only, so ∘₂ is multiplication of odd numbers. This is where the dial matters: k can't be divided. |
| **one way** (homomorphism, not one-to-one) | properties that survive merging points | Reading a whole number mod n: sums and products carry over, but different numbers become one. |
| **collapse** (contraction) | nothing through the map; the other side appears only as a limit | Dial k = 0: the slope view sends everything to 1. Addition is the limit of the family, not a copy of multiplication (Inönü and Wigner, 1953, for the physics name). |
| **likeness only** | nothing | Cayley–Dickson's 1, 2, 4, 8 against the composition counts: the numbers line up, but composing two levels gives the split numbers, never the next doubling ([shape-dial survey, 2.2.5](../topics/2__shapes/2_2_5__shape-dial-survey/README.md)). |

## How to use it

When a page says one thing is like another, or a move takes a name from another field, name the map and the grade. If no
map commutes with the step, write "an analogy only", as the shape-dial survey now does. A grade below "same thing" says
which way properties may be carried, and so which borrowed results may be used.

## Properties first (the other face)

His "an element ... only defined by its properties" is the other side of the same test. Put things in rows and
properties in columns; a set of things and the set of properties they share fix each other (a Galois connection). The
repo's rule that a number system can come in only if it groups is one column of such a table. A C# property pattern
(`x is { Divides: true }`) picks the rows that match, which programmers call structural typing, as opposed to nominal
typing, where the declared name decides.

**Future work, not built:** a field-completeness check for the Root Composition Language. If two objects agree on every
field but some move tells them apart, a field is missing (Leibniz's identity of indiscernibles, used as a design check).
It is a finite check with no real numbers.

## Standard names

| Idea | Maths | Computer science | Physics | Philosophy, cognitive science |
|---|---|---|---|---|
| properties first | formal concept analysis; Galois connection; Yoneda lemma | structural typing; property patterns; a natural key (identity by attributes) vs a surrogate key | indistinguishable particles | identity of indiscernibles; bundle theory; intension vs extension |
| analogy | homomorphism, functor; isomorphism both ways | transport (Mathlib's `to_additive`); adapter | correspondence, duality, analog models | analogical reasoning; structure mapping |
| shape / view | invariant / representation, chart | schema / database view, lens | invariant / frame, gauge | |

## Assumptions

None of this is proved in Lean. The slope identity is one line of algebra, spot-checked by script for k = 2 on the
whole numbers −5 to 5. The grades are a working rule for the repo's writing, not a claim.

## Known vs new

All known. Formal concept analysis: Wille (1982), Ganter and Wille (1999); graded version: Pavlovic, *Quantitative
Concept Analysis* (2012, arXiv 1204.5802). Functors and the Yoneda lemma: category theory. Analogy as method: Weil's
1940 "Rosetta stone" letter, Banach (via Ulam: analogies between analogies), Pólya (1954), Gentner's structure mapping
(1983), Lakoff and Núñez (2000). Structural typing and record subtyping: Cardelli (1984), Wand (1987). Lenses: Foster
et al. (2007). Possibly open, not tried here: a standard number for how much of one theory carries over along a partial
map.
