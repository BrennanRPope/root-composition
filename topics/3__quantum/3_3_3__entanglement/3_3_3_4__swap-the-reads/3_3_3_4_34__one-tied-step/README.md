**Tree [3.3.3.4.34-W](../../../../../docs/TREE.md)** · working · 3 Quantum › 3.3 Born rule and probability › [3.3.3.4 swap the reads](../README.md)

# Does the growing log hide the order of two clocks' ticks?

**What this is.** Core result 2.11 says how neighbouring clocks pull on each other. A [proposal under review](../3_3_3_4_24__far-step-and-rest/README.md) would have it rest on a *hidden order*: the same step at two far ends of one shared table never shows which went first. This page asks whether that can be drawn from the growing log, so that nobody has to assume it. Parent: [3.3.3.4](../README.md).

## Set down before the proof

**What there is.** [4.4.38](../../../../4__gravity/4_4__time-study/4_4_38__one-hidden-order/README.md): a log whose births read their parents only is the same in every order. [3.3.3.4.3](../3_3_3_4_3__order-never-shows/README.md): a log of pairs whose table never shows its order. [3.3.3.4.21](../3_3_3_4_21__hidden-order-gives-the-pull/README.md): a clock's tick that hides its order, on **every** table T(near, far) of values, has a straight pull.

**The question.** A table of values has a number for each reading here with each reading there. Where does a log get such a table, and is the order hidden on it because of the log?

**Yes:** a table built from the log's records, by a rule that doesn't mention two orders agreeing; on it, axiom 3a and the log's one history give the hidden order; and it holds enough tables that the pull has to be straight. In Lean, for every step on the dial.

**Yes, with one thing assumed:** the same, with one plainly named assumption, and a proof of how it compares with the hidden order it replaces.

**No:** a step with its own zero and motion and a bent pull, whose order never shows on any table that the log's records give. Then the log doesn't give the straight pull, and the page says what is missing.

**Ways to go in a circle.** Any of these makes a yes worth nothing:
1. using 2.11, ensemble additivity or no signalling anywhere in the proof;
2. a table whose last entry, after both ticks, is *said* to be one number whichever way it is reached. That is the hidden order under another name;
3. a log in which one of the two orders isn't allowed, so there is nothing to hide;
4. averages over runs on which the pull is said to act directly. That is ensemble additivity again ([3.3.3.4.22](../3_3_3_4_22__hidden-order-and-averages/README.md)).

**Both sides.** One proved result about clocks and one about arrows that rest on what is found, or the page says which is missing.

**Said beforehand.** The log's one history holds for any step, bent ones too. So the worry is that the log hides the order for free, on tables so plain that they ask nothing of the pull.
