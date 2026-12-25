**Tree [3.3.3.4.1-W](../../../../../docs/TREE.md)** · working · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Can the write order come from the log itself?

> **Names:** "log" is the append-only record of [4.4.19](../../../../4__gravity/4_4__time-study/4_4_19__append-only-log/), not a logarithm.
> "Happened before" is the order of events a message could join. "Write order" is the one line in which the log writes everything, far-apart entries included.
> An event's "past count" is how many events happened before it.

**What this is.** [3.3.3.4](../README.md) left four ways out for an entangled pair in a fixed log. The project now builds on the first: the log writes one
end first, and no reading shows which. This page states that as one small reading, builds the pair on it, prices it, and asks whether the order must be added or is already there. The section
below was written and committed before anything was run.

## The reading, in one line

**No answer shows the write order.** Run the log from the same collection of starts, write two far-apart readings in either order, and every table of answers is the same. It is a reading of the log, not an axiom: the append-only
log already writes in some order, and this says only that nobody can read it off the answers.

## Set down before the run

**The candidate.** Order events by their past count. On a log with a beginning that is a whole number for every event, and every observer finds the same one.

**1. It is a legal order.** *Pass:* whatever happened before e has a smaller count than e, always, by one argument. *Miss:* one exception.

**2. It decides nearly every pair.** *Pass:* among far-apart pairs in a history of N events, the share with equal counts shrinks as N grows. *Expected:* about like 1/N. *Miss:* a share that settles.

**3. It favours nobody.** *Pass:* on the golden history of [4.4.33](../../../../4__gravity/4_4__time-study/4_4_33__strands-and-frames/README.md) the golden boost about the beginning leaves every count exactly as it was, and events
of equal count lie at equal age, within 2% once the count passes 1000. *Miss:* counts that lean toward one observer.

**4. It is the only natural one.** *Expected miss:* the longest chain of events back to the beginning is another clock made of nothing but the log. Where space is lumpy the two should order some far-apart pairs in opposite ways.

**5. The pair doesn't notice.** *Pass:* with the past count as the write order, both columns of the [two-target check](../two_targets.py) pass, for a chain of several pairs too, and the answers are the same tables if the longest chain
is used instead.

**6. What must stay unread.** *Expected:* knowing one bit of the start is enough to signal. *Surprise:* a bit that is safe to read and still tells the second value apart.
