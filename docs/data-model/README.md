# Root Composition data model

**What this is.** The whole of Root Composition as data, with the claim as its unit: every claim, every place a claim
is proved, the Lean theorems, the moves and fields of Root Composition Language, the axioms, the pages and the words
used to describe them, in one versioned schema ([root-composition.schema.json](root-composition.schema.json), schema
version 0.1.0). Status: in use since Dec 15, 2026. Parent: [docs](../). Built and checked by
[tools/data_model.py](../../tools/data_model.py).

Started Dec 15, 2026. The unit of the model is the claim, and the same idea carries over to the proofs: connecting
the dots into one cohesive theory matters more than the number of theorems. The design asks for a rigorous schema, so
that Root Composition has a real data model, and a JSON download of the whole schema and data; not every merge needs
to build that download.

## Single source of truth

The model adds no second copy of anything. Each table is read from the file that already owns it, and the build only
joins them:

| Table | Key | Read from | Edited by hand? |
|---|---|---|---|
| claims, role core | C id (C01) | [claims.csv](../claims.csv) | yes |
| claims, role supporting | K id (K001) | [supporting-claims.tsv](../supporting-claims.tsv) | yes |
| proofs | P id (P0001) | [proof-index.tsv](../proof-index.tsv) | yes |
| lean_theorems | full Lean name | [lean-library/theorems.tsv](../../lean-library/theorems.tsv) (mathematics) and [lean-causal-composition/theorems.tsv](../../lean-causal-composition/theorems.tsv) (physics) | no, written by the build |
| moves | move name | the move register in [Lean_9_2_5__MoveExamples.lean](../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5__MoveExamples.lean), labelled in [move-labels.tsv](../move-labels.tsv) | yes |
| fields | Structure.field | [fields.tsv](../fields.tsv) | yes |
| axioms | axiom id (1a, 7c) | [AXIOMS.md](../AXIOMS.md), the only list of axioms | yes, there |
| pages | tree code (0.1.1) | [TREE.tsv](../TREE.tsv) | yes |
| terms | the word | [terms.tsv](../terms.tsv), the data dictionary | yes |

```mermaid
erDiagram
    CLAIM ||--o{ PROOF : "is proved by"
    CLAIM }o--o{ CLAIM : "depends on / backs"
    CLAIM }o--|| PAGE : "is written up on"
    CLAIM }o--o{ LEAN_THEOREM : "names"
    PROOF }o--o{ LEAN_THEOREM : "names"
    MOVE }o--o{ LEAN_THEOREM : "is built from"
    AXIOM {
        string id
    }
    FIELD {
        string name
    }
    TERM {
        string term
    }
```

Axioms, fields and terms stand on their own in 0.1.0: no column links them to the other tables yet.

## The entities

- **Claim** (the unit). A core claim (C id) is one the theory stands on or that bounds the operation, with its
  evidence, novelty, kind, rung and importance, as [CLAIMS.md](../CLAIMS.md) has always listed them. A supporting
  claim (K id) is a known result from the literature that the repo proves somewhere; its novelty is always known,
  and `backs` names the core claims it helps prove (found where a proof's Lean names are also named by a core
  claim). Results proved in several places share one K id.
- **Proof.** One place where one claim is proved, in Lean, on a page or both. Each proof has a route (proof novelty:
  known, reframing, new or unsure) and a scope (general, special case or value); its rigor is worked out from its
  form (lean or both is proven, paper is paper). A Mathlib port is a proof of the same claim. This is where the
  question "is this only showing that we can multiply really well?" gets its answer: a known route with scope value
  or special case, for a claim of importance 1, reaches nothing outside its page.
- **Lean theorem.** A theorem of the Lean library and the axioms it rests on.
- **Move and field.** What Root Composition Language is made of. Fields belong to its expression
  language; a move's Lean names sort by what they hand back
  ([the three names](../../topics/9__reviews/9_2_5__proof-moves/README.md#the-three-names)). Each carries a novelty and an importance (0 to 3, the
  same scale as claims, [IMPORTANCE.md](../IMPORTANCE.md)), with a reason opening "Base N" for 2 and above.
- **Axiom.** The axioms in force, read from AXIOMS.md section 1, flagged or not. Core claims named in a heading of
  AXIOMS.md section 2 carry `core_result`, the section that names them.
- **Page.** The tree's pages, with their status marks.
- **Term.** The data dictionary: every word and every value the model uses, what it means, where it is used, its
  former names (borrowed is now unproven, the law is now the operation) and any look-alike it could be confused
  with. The check fails if a value in the schema has no row here.
- **Source.** In 0.1.0 a claim's sources stay a line of text on the claim. A table of sources with cite keys is
  future work.

Use counts (how often a move, a Lean theorem or a field's structure is used) are worked out when the kit is built
and never stored by hand.

## Labels: how they were set

The proof labels (route, scope) and the importance of each supporting claim were first set on Dec 15, 2026 by
reading each row's statement and Lean names, opening the Lean file where that didn't settle it. No literature search
was done, so no proof is labelled new, and a route that only a search could judge is unsure. A supporting claim
that backs a core claim takes that core claim's importance; the rest are mostly 1. Moves that are the operation's
own algebra are 0, and moves that join facts known apart are 2. The counts by label are on
[PROOF-INDEX.md](../PROOF-INDEX.md), which is generated, so they stay current. Change any label in its file, in the same push as the reason.

## Checks and the download kit

- Every push: `python3 tools/data_model.py --check` builds the model in memory, validates it against the schema and
  checks every link (each proof's claim exists, each claim's depends and backs are core claims, each core claim's
  page is in the tree, the move labels cover the register exactly, each field is a real field of its structure, and
  every schema value has a term). It writes nothing.
- A release, or a run of the **Data kit** workflow by hand (Actions tab): `python3 tools/data_model.py --kit DIR`
  writes the kit: `root-composition.json` (everything, valid against the schema), one CSV per table,
  the schema, the loaders [load_root_composition.py](load_root_composition.py) and
  [load_root_composition.R](load_root_composition.R), a short README and a zip of them all. The release attaches
  the kit to its GitHub release; the hand run keeps it as a downloadable artifact.
- Zenodo archives the source of each release, which holds the data files and the builder, not the built kit. Putting
  the kit itself on Zenodo is future work, for the maintainer to decide.

## Versions

The schema has its own version, separate from the repo's release version and the moves version.

| Schema | Date | What changed |
|---|---|---|
| 0.1.0 | Dec 15, 2026 | First version: claims (core and supporting), proofs, Lean theorems, moves, fields, axioms, pages, terms. |

## Future work

- A sources table with cite keys, so claims and proofs can point to the papers they follow.
- The look-alikes of [NAMING-COLLISIONS.md](../NAMING-COLLISIONS.md) as rows of the terms table.
- Ports matched to their source proof's K id where the names differ (most ports have a K id of their own for now).
- The kit on Zenodo beside each release.
