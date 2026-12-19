**Tree [7.1.5.1.1-W](../../../../../docs/TREE.md)** · working · 7 Pure-math branches › 7.1 Algebra › [7.1.5 category theory](../../README.md) › [7.1.5.1 sets from the operation](../README.md)

> **Names:** some words or symbols on this page (log, entry, label) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

# Properties first: Russell's paradox in the append-only log (Dec 4, 2026)

**The result.** If a property may only be tested on things already written in the log, Russell's paradox goes away: nothing contains itself, every chain of membership stops, Russell's property "not a member of itself" just collects everything written before it, and there is no set of everything. This is the known iterative picture of sets (the same fix as type theory); what is ours is reading its stages as the append-only log. The price, kept as a miss: a log counted by whole numbers only ever builds finite sets.

Brennan's words (Dec 4, 2026, by voice): "the sets with properties actually might be a really important idea", "property theory... a set of elements, but those elements have properties", "we just need to handle the slipperiness... go to the work and actually handle it", and "relational algebra might have fixed a lot of it". Round 1, the counting, is page [7.1.5.1](../README.md). The append-only log is claim C25, page [4.4.30](../../../../4__gravity/4_4__time-study/4_4_30__append-only-from-axioms/README.md).

## The picture

![Three panels. 1: the append-only log as a grid, one row per entry 0 to 5 and one column per entry; green cells mark members. Every green cell sits below the diagonal, the diagonal itself is marked with crosses, and nothing is above it: an entry can only contain entries written before it. Entry 5 is Russell's property, "not a member of itself", and its row is green all the way to the diagonal: it collects every earlier entry and is not a member of itself. 2: the same grid when a property may test any entry: Russell's row, outlined in red at the bottom, must flip every diagonal cell (yes becomes no and no becomes yes), so it differs from every row, its own included, and cannot be an entry: Cantor's diagonal argument. 3: relational division: the six pairs of A × B, with A = {a, b, c} and B = {x, y}, divided by B give back A, one row per shared property](figures/pl1_log.png)

Made by [figures.py](figures.py).

## What holds (all Lean)

The model: entry j of the log is a yes-or-no test, and i is a member of j exactly when i was written before j and j's test says yes (`mem`).

| Statement | Lean |
|---|---|
| Nothing is a member of itself; no two entries contain each other | `not_mem_self`, `no_two_cycle` |
| Every chain of membership stops (membership is well founded) | `mem_wf` |
| Russell's entry collects exactly the entries before it | `russell_members` |
| …and is not a member of itself, with no contradiction; a log with it exists | `russell_not_self`, `russellLog_is_russell` |
| Without the rule, Russell's entry cannot exist (the diagonal argument) | `naive_russell` |
| No entry contains everything | `no_universal` |
| An entry's members are fixed once it is written | `members_fixed` |
| Extensional equality (same members) is an equivalence, so sets are entries divided by it | `ext_equivalence` |
| Two entries can have the same members and still be different entries | `ext_not_place` |
| A later copy of a set never contains the original | `copy_not_contains` |
| Relational division: (A × B) ÷ B = A when B is not empty | `divide_prod` |

## The journey

**Where the slipperiness is.** Russell's paradox comes from a property that may look at everything, itself included: "the set of all sets that are not members of themselves" would have to be, and not be, a member of itself. Picture 2 is the whole argument: a row that flips the diagonal can't be any row.

**The log's rule.** The append-only log already says that what is written stays written and comes in order. Read for sets: a new entry may only test entries already there. Then the diagonal is empty by construction (picture 1), and Russell's property becomes harmless: written at step n, it collects entries 0 to n − 1, none of which contains itself, and it is not among its own members because it was not written before itself. Nothing breaks. There is also no set of everything, since an entry of everything would have to contain itself.

**Intension and extension.** In the log an entry has two faces: its place and test (its intension, the property) and its members (its extension). They come apart: two entries can have the same members and still be two entries (`ext_not_place`). Sameness of members is an equivalence, so "the set" is the entry divided by that equivalence, which is round 1's division by a shared property again. Once written, an entry's members never change (`members_fixed`), so extensional sameness, once true, stays true. And a later copy never contains the original (`copy_not_contains`).

**Relational algebra.** Codd's relational algebra avoids the paradox the same way: a relation is a set of tuples over fixed domains, so no relation can be one of its own rows; the types do the stratifying. Its division is the quotient: dividing a product by a nonempty factor gives the other factor back (`divide_prod`). So the working conjecture is right that relational algebra already handled it, and it handled it by the same rule as the log: build from what is there.

**The miss: only finite sets.** Every member of entry j is one of the j entries before it, so every entry of a log counted by whole numbers is a finite set; the log builds the hereditarily finite sets and nothing more. To reach an infinite set the log would need a step after all the whole-number steps, a transfinite stage, which is exactly how the iterative picture builds the infinite (Zermelo's stage ω). Round 1 found the matching wall from the other side: at infinite sizes the dial drops out. Kept.

**What it is not.** It is not Quine's New Foundations, which stratifies formulas instead of building in order and so allows a set of everything; the log rules that set out. It does not prove the axioms of ZF; it is a model of membership with the one rule that removes the paradox.

## Assumptions

- The log is counted by whole numbers (entries 0, 1, 2, …); tests are yes or no on earlier entries.
- Membership is defined by the rule (i before j and j says yes); the rule is the modelling choice that does the work.
- Relational division is over finite lists with decidable equality.
- No numerical checks; every statement is a Lean theorem (core Lean, [Lean_7_1_5_1_1__PropertiesLog.lean](../../../../../lean-library/FusedAlgebra/Topics/Lean_7_1_5_1_1__PropertiesLog.lean)).

## Known vs new

- Known: Russell's paradox and type theory (Russell 1908); the cumulative hierarchy and well-founded sets (Zermelo 1930); the iterative conception (Boolos 1971); New Foundations (Quine 1937); property theory, properties as intensions (Bealer 1982; Turner 1987); relational algebra and division (Codd 1970, 1972); Cantor's diagonal argument.
- Ours, a reframing: the stages of the iterative picture read as the append-only log (C25), and set division by a shared property as the same move in rounds 1 and 2. Nothing here is new mathematics.

## Sources

- B. Russell, "Mathematical logic as based on the theory of types" (1908).
- E. Zermelo, "Über Grenzzahlen und Mengenbereiche" (1930).
- W. V. Quine, "New foundations for mathematical logic" (1937).
- G. Boolos, "The iterative conception of set" (1971).
- E. F. Codd, "A relational model of data for large shared data banks" (1970); "Relational completeness of data base sublanguages" (1972).
- G. Bealer, *Quality and Concept* (1982); R. Turner, "A theory of properties" (1987).
