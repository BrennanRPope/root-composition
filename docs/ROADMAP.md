# Road to 1.0

Last updated: 2026-11-29, 04:20 UTC. Current version: 0.3.0, released Nov 28 (see VERSION and CHANGELOG.md).

## What 1.0 means

1.0 is the point where the maintainer decides the framework is settled. From then on the definitions, the notation and the
theorem names are frozen. Changing any of them means 2.0. New results, new pages, new Lean theorems and new dials that
leave the existing ones untouched can all come later as 1.x releases.

So the finish line is not "every question answered". It is: **the base is settled, and every known gap is either
closed or written down as a named extension that would not change the base.**

The long-range aim, a framework that can explain all of known physics and all of known math, sits beyond 1.0. The
"After 1.0" list below tracks it, one named gap at a time.

## Design principles (the first is a 1.0 criterion)

Build on existing published work first, follow the literature's names, notation and conventions, and label anything
beyond it as new (Nov 25, 2026). 1.0 requires that every write-up has an Assumptions section, that every claim
is marked known (with sources) or new, either in the write-up's own Known vs new section or in the running tally
docs/KNOWN-VS-NEW.md (the tally was chosen on Nov 28), and that CONTRIBUTING.md, the pull request template and
docs/FORKING.md say so.

Four more principles guide the work (Nov 26, 2026): try every not-in-print fact against quantum gravity and
the theory of everything first, then the Millennium problems; look at the dial map first for neighbouring work; search
Mathlib's Lean proofs as well as the literature, as functions to depend on or borrow; and watch for new dials in the
Root Composition vein. See the README's Design principles.

## The checklist

| # | Item | Status | Where |
|---|---|---|---|
| 1 | Repetition dial: does repetition fall out of the framework? | **Done.** Repetition inside one element is k itself, with 1/k cells per element and a smooth sweep through k = 0. 22 Lean theorems, 29 checks. Crowding *between* elements (Haldane's g) stays outside; whether that blocks 1.0 is the maintainer's call. | `topics/1__dials/1_2_3__repetition-dial/` |
| 2 | Zoom dial for the fractal dials | **Done.** A zoom r is a weight r^s, and the dimension D is an output, where the zoom sum meets the wall. 10 Lean theorems, 35 checks. | `topics/1__dials/1_5_2__zoom-dial/` |
| 3 | Mathlib port | **Built in CI; not a 1.0 blocker.** A Mathlib version of the library (`lean-library-mathlib/`) is on main and built by `mathlib-build.yml`, with a Mathlib map of 17 modules and 77 theorems. Porting the rest of the library's modules can come after 1.0. | `lean-library-mathlib/PORT-NOTES.md` |
| 4 | Names and notation before the freeze | **Done; merged in v0.2.0.** Mult-add is the circle operation ∘ₖ (Lean ◯), the plane's second dial is d, the zoom dial uses s and D, and the old Lean names still work as deprecated aliases. On Nov 26 the dials got affine-geometry names (k trace dial, d curvature, p the ℓp exponent, C the cubic form), with readings such as Δ, D and the holonomy ω kept as outputs only (`topics/0__trunk/0_1_4__affine-names/`). On Nov 29 the naming pass added docs/NAMES.md, a credit glossary ordered by geometry around those dials, put a +⁽ˢ⁾ b in place of B_s (which reads as a Bernoulli number) on six pages, and redrew 12 figures that still said mult-add or q. Still open: three figure sets (elliptic-modulus, gravity-from-theory, polar-recast) need scipy to redraw, so their scripts are relabeled but their PNGs are not; four standard-name switches (f₊, Lₖ, a′, class) await the maintainer's decision. | `topics/9__reviews/9_4_1__names-review/`, `topics/0__trunk/0_1_4__affine-names/` |
| 5 | This roadmap, kept current | **In the repo as docs/ROADMAP.md.** Updated after each item. | `docs/ROADMAP.md` |
| 6 | **Naming collisions, visible to readers (required for 1.0)** | **Done.** docs/NAMING-COLLISIONS.md is at the repo root with the old-to-new table, and the README links it twice. Every topic write-up that uses a colliding name links it near its title (added Nov 28). Two frozen folders, `topics/4__gravity/4_5_1__bridges-study/` and `topics/3__quantum/3_1__why-i/3_1_10__bridge-paper/`, carry no Names line on purpose, because their SHA256SUMS freeze the README byte for byte. | `docs/NAMING-COLLISIONS.md` |
| 7 | Design principle, contributing guide, PR template, forking guide | **Done.** CONTRIBUTING.md, docs/FORKING.md, NOTICE and ASSUMPTIONS.md are on main. Known vs new is met by the running tally docs/KNOWN-VS-NEW.md (chosen Nov 28), so the page-by-page pass is dropped; write-ups may still carry their own section. | `CONTRIBUTING.md`, `docs/FORKING.md`, `NOTICE` |
| 8 | **The theory's name, fully decided (required for 1.0)** | **Done. Root Composition Theory, built on Fused Hyperoperation Algebra as its own layer.** Affine Composition Theory was picked Nov 26 and kept Nov 27 ("Keep Affine Composition"); on Dec 1, 2026 it was renamed Root Composition, and the repo became root-composition, with CITATION.cff and .zenodo.json retitled to match. The algebra holds the operation, its laws, the rungs and the Lean library; the theory holds the shapes, dials, readings, order dial and physics (`topics/9__reviews/9_4_3__theory-name/LAYERS.md`). Earlier interim name (Nov 25): Hypercube Composition Theory, dropped because the shapes now run from round to pointy. | `topics/9__reviews/9_4_3__theory-name/`, `topics/9__reviews/9_4_1__names-review/THEORY-NAME.md` |

## Left before 1.0

1. Finish the naming pass: redraw the last three figure sets, which need scipy, and settle the four open
   standard-name switches in docs/NAMES.md (item 4).
2. Get CI green. The Lean build is the core; since Nov 28 the CI build is kept to unit-test-style scripts,
   since the full topic checks ran past the 120-minute limit. On Nov 29 it was narrowed to the framework checks
   (tools/checks_framework.txt); the research checks and slow runs are started by hand.
3. The maintainer decides whether crowding between elements (Haldane's g) must be inside the framework before 1.0, or can be
   an extension dial in 1.x.
4. The maintainer sets the version to 1.0.0 and writes the release notes.

## After 1.0 (named extensions, none changes the base)

- Crowding between elements: Haldane–Wu exclusion statistics as a second dial, unless it moves into the list above.
- Porting the remaining modules to mathlib.
- Topic coverage toward "all of known physics and math": each topic page states what the framework explains there,
  what it only restates, and what it cannot reach yet.

## How to update this file

When an item changes, edit its row and the date at the top. Keep each status short: what was found, and what it waits
on. Do not change VERSION here; that is the maintainer's call.
