# Why only the record counts

## Set down before the proof

[3.3.3.4.15](../3_3_3_4_15__a-coin-nobody-holds/README.md) has a growing log with no tie, no odds and no coin put in. One input is left: *only the record counts*, that is, two logs that leave the same record come equally often. That compares two different pasts, which locality doesn't do. This page asks for it from smaller parts.

**Given,** about shares of the runs, for logs of turns, readings and fresh strands on one record:
- *counting:* every run starts at rest; a reading splits a log's share among its answers; a turn sends every run on;
- *idle strands (locality, axiom 3a):* a strand standing idle elsewhere changes no share;
- *the next step reads the record (axiom 3a read on records):* if two logs have the same record, then whatever is done next splits the share of each in the same way. Nothing is said about how the shares of the two logs compare;
- *a step is what it does (core result 2.14, meetings group):* two runs of steps that would do the same to every record are the same steps, and leave the same share.

**Then:** two logs that leave the same record, up to its scale, have the same share. So "only the record counts" is a theorem, and with it the squares, the fair coin and the hidden order.

*Pass:* one Lean argument for any two logs, with "only the record counts" and the squares nowhere in the givens. *Miss:* a given that compares two different pasts; a strand at rest assumed to read as rest; positive chances or an order assumed.

**What each side supplies.** Relativity: what stands idle far away changes nothing. Quantum theory: one record that all steps act on.

**Said beforehand.** The four parts are readings of pieces the theory already has, applied to how often things happen. The axioms themselves don't speak of how often. Whether these readings belong in the theory is the maintainer's decision.
