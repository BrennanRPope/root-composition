# Functions on the log of steps, and what they are called in Kafka

**Tree [9.2.5.9.1.8-W](../../../../../../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.2 How proofs behave › 9.2.5 Proof moves › 9.2.5.9 The core › 9.2.5.9.1 Area · Lean: `Lean_9_2_5_9_1_8__LogFunctions.lean`

> **Names:** some words on this page (log, entry, snapshot, partition, compaction, window) also mean something else in standard math,
> physics or computing. [NAMING-COLLISIONS.md](../../../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

## What this is

The [log](../9_2_5_9_1_5__full-structure/README.md) is the list of steps in the order they were taken, with an undo as one more entry.
That is also how an event log works in software, and Apache Kafka is the best-known system built on one. This page sets Kafka's
operations beside what the library already has, and adds the one that was missing: **compaction**, which shortens a log and provably
keeps every total. Status: working; proved in Lean, with no axiom of choice, and also checked with numbers by
[`checks.py`](checks.py). It changes no axiom, and every new name is provisional. Parent:
[9.2.5.9.1 Area and volume as layers of a composition](../README.md). Lean:
[`Lean_9_2_5_9_1_8__LogFunctions.lean`](../../../../../../lean-library/FusedAlgebra/Foundations/Lean_9_2_5_9_1_8__LogFunctions.lean).

## The picture

![Above, a log of ten entries, seven of which cancel, and the three that are left. Below, the same two logs as walks: one with its there-and-backs, one without. Both have the same totals](figures/compaction.png)

**Compaction leaves out the steps of nothing, and then every step that stands next to its own undo**, until no such pair is left.

| Step | On the log | On the walk |
|---|---|---|
| leave out a step of nothing | 1 + 0 = 1 | standing still |
| cancel a step against its undo | (1 + k·v)·(1 + k·v)⁻¹ = 1 | a there-and-back is drawn in |

In Lean it is `compactLog`. It does no work of its own: it filters, then calls `CircleOp.reduceWord` (page
[0.1.9](../../../../../0__trunk/0_1_9__aggregate/README.md)).

## The table

| Kafka | Event sourcing | Here | Was it there? |
|---|---|---|---|
| append (a producer's send) | append an event | `++` on the list of entries. What one step adds to the structure is `fullStructure_step` | yes |
| offset, seek, a consumer's position | event number | a place in the list: `List.take`, `List.drop` | yes, in Lean itself |
| read again from the start | replay | `fullStructure` for the structure, `layerAggregatesOfSignedSteps` for the totals | yes |
| aggregate, reduce, count | projection | the aggregate of a chain (`Chain.aggregate`) | yes |
| restore a state store, then read on | load a snapshot, then replay the rest | `layerAggregatesOfSignedSteps_append`; for the structure, `fullStructure_append` | yes for steps taken, now with undos too |
| delete the front of the log once a snapshot covers it (Kafka's own metadata log does this) | archive old events | the same two theorems: a snapshot and the later entries give everything | yes |
| windowed aggregate, with a subtractor | – | `undo_compose_layerAggregatesOfSignedSteps_append`: undo the earlier snapshot, compose with the later one. For the structure, `fullStructure_window` | for the structure and for numbers; now for layer aggregates |
| partitions by key, ordered only within a partition | one stream for each aggregate | the level sets of a key (page [9.2.5.1](../../../9_2_5_1__borrowed-operations/README.md)); their totals, `entry_layerAggregatesOfSignedSteps_filter` | the cutting was; the totals are new here |
| merge two streams, in no promised order | – | the product of two entries is the sum over every way of interleaving (page [9.2.5.9.1.4](../9_2_5_9_1_4__signature/README.md)) | yes |
| join two streams | – | `madeAcross`: each piece of one with each piece of the other. Kafka keeps only pairs with one key and close times | yes, without the matching |
| **log compaction** | – | **`compactLog`** | **no, added here** |

**What doesn't fit, and why.**

- **Keep the latest entry for each key.** That is what Kafka's compaction does. It suits a log of *states*, where a new value replaces the
  old one. A step is a *change*: 2 right and then 3 right is not 3 right. Kafka's developers say the same about their own metadata log:
  compaction by key fits a log of events or changes poorly, and they gave it snapshots instead.
- **Throw a repeated send away** (the idempotent producer). Kafka numbers every send, so it can tell a retry from a second message. Here two
  equal entries are two steps, and both count.
- **Consumer groups, acknowledgements, retention by age.** They say which machine reads what, and for how long it is kept. A list of steps
  has no machines and no clock.

## What compaction guarantees

| Kafka promises | Here | Lean |
|---|---|---|
| the final state for every key survives | every total survives, on every dial, 0 included | `layerAggregatesOfSignedSteps_compactLog` |
| messages are never re-ordered, only removed | the same | `compactLog_sublist` |
| the old part is cleaned while new messages arrive | compact the old part, keep appending, compact again: the same as compacting everything at once | `compactLog_append` |
| an offset never changes | not kept: entries move up when others go. A reader who needs offsets can store each entry with its own | – |

**What it does not keep is the structure.** The full structure gives back every entry (`links_fullStructure`), so two different logs never have
the same one. Compaction is for a reader who wants the totals.

## When nothing more can go

**A log of steps taken: once the steps of nothing are out.** Totals remember a count: steps taken less steps undone, not counting steps of
nothing. Cancelling a pair doesn't change it, and neither does a trade. So no log with the same totals is shorter, even one that undoes some
steps (`length_le_of_equal_layer_aggregates`). Two neighbours along one line can't be merged either: on dial 1, 2 and then 5 make a rectangle that
a single step doesn't have.

**A log with undos: when no three tips share a line.** Draw each step as a point, with the start as one more. If no straight line holds three
of the points, then two logs have the same totals exactly when they compact to the same log
(`yield_equal_layer_aggregates_iff_equal_compacted_logs`), and no log made of such steps with those totals is shorter.

**When three tips do share a line, there can be more to gain, at a price.** Take a = 1 right, b = 2 right and c = 3 right. In the log

  a, undo b, c, undo a

no step stands next to its own undo, so compaction leaves it alone. But a and c can be *traded* (page
[9.2.5.9.1.6](../9_2_5_9_1_6__undone-steps/README.md)), which gives c, undo b, a, undo a, and that is c, undo b. Two entries do the work of four.
A trade moves entries past each other, so a compaction that used it would no longer keep the order.

## Partitions: what each one knows

Sort the entries by the directions they move in: right in one partition, up in another. Each partition keeps its own order and knows nothing of
the other's, as in Kafka. Then **a partition's totals are already in the whole log's: they are the entries at words in its own directions**
(`entry_layerAggregatesOfSignedSteps_filter`). What the whole log knows beyond its partitions sits at the words that mix them, such as "right then
up". Those are the words that change when the partitions are merged in another order.

The same theorem says that steps of nothing can be left out: they are the entries that move in no direction at all.

## How it was found

1. **The table came first.** The plan was a set of new functions. Most rows turned out to be there under other names, down to the cancelling that
   compaction needs, which was written for words and loops. One function was left.
2. **Merging neighbours along one line** looked like a further saving. It fails on every dial but 0, because of the rectangle above.
3. **Is it the shortest?** For steps taken, the count settles it. With undos the trade is the only thing in the way, and it does nothing unless three
   tips share a line. That is where "no three on a line" comes from.

## What is checked

[`checks.py`](checks.py), saved output beside it, in exact arithmetic straight from a + b + k·(a·b) with directions kept apart: every total on five
dials for random logs; the order, twice-is-once and append rules; every log of up to four entries from three steps on one line (the count) and from three
steps in general position (equal totals, equal compacted logs); the trade above; partitions, snapshots and windows.

## Assumptions

- That compaction keeps the totals, only removes and goes with appending: any commutative ring where steps can be told apart, and any dial.
- That nothing shorter exists: a field with decidable equality, finitely many directions and a dial with an inverse. On dial 0 only the lengths are left, so
  far shorter logs have the same totals.
- With three tips on a line, that the shortest log can always be reached by trades and cancellations is *not* proved. The checks on page 9.2.5.9.1.6
  say so for short logs.

## Known vs new

| Here | Status |
|---|---|
| compaction as cancelling | **known** as free reduction, the normal form in a free group |
| the count that totals remember | **known** as the degree of a product of elements 1 + v |
| general position gives a free group | **ours to prove here**, a consequence of page 9.2.5.9.1.6, which stated it by hand; that page says how far its own theorem was looked for in print |
| a partition's totals | **known** as setting the other letters to 0 |
| Kafka's operations beside these | **a reframing**: no new mathematics, and no claim about Kafka itself |

**Is there a lead?** A small one. Compaction shows where the trade earns something, and the open question below is the same as the one left open on page
9.2.5.9.1.6, now with a use.

## Next steps

- **The shortest log when tips share lines.** Can every log be brought to its shortest by trades and cancellations alone, never growing on the way? A yes would
  give a full compaction for a reader who doesn't need the order.
- **Swapping far-apart entries.** Mark each entry with its place, and ask which totals notice when two entries that no signal connects
  (page [4.1.6](../../../../../4__gravity/4_1_6__causal-order/README.md)) change places. This is the
  partition question with a light cone for a key (see [the conjecture](../../../../../../docs/INTUITIONS.md#the-universe-as-a-distributed-system)).

## Sources

Read online in December 2026 for the points named here, not in full.

- Apache Kafka, *Design* (version 3.9), on compaction, offsets, ordering and the idempotent producer. https://kafka.apache.org/39/design/design/
- Apache Kafka, *Streams DSL* (version 4.4), on aggregating, subtractors, merging and joining.
  https://kafka.apache.org/44/streams/developer-guide/dsl-api/
- Apache Kafka, KIP-630, *Kafka Raft Snapshot*, on snapshots, deleting the front of a log, and why compaction by key fits changes poorly.
  https://cwiki.apache.org/confluence/display/KAFKA/KIP-630%3A+Kafka+Raft+Snapshot
- Reduced words in a free group: W. Magnus, A. Karrass and D. Solitar, *Combinatorial Group Theory* (1966), from memory.
