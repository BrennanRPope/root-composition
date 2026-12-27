# Lean for this page

> **Names:** some words or symbols on this page (Tsallis q) also mean something else in standard math, physics or computing, or inside this project. [NAMING-COLLISIONS.md](../../../../docs/NAMING-COLLISIONS.md) says which meaning is in play.

**What this is:** a guide to [Lean_7_5_5__InformationFull.lean](../../../../lean-library/FusedAlgebra/Topics/Lean_7_5_5__InformationFull.lean), which holds the theorems of
[the page above](../README.md). The file is in the library (namespace `InformationFull`), so the library build compiles
it: core Lean only, no `sorry`, standard axioms.

Parts: (1) q-logarithm at whole-number weights turns products into the dial (`deformed_logarithm_of_product_equal_composition_of_deformed_logarithms`), its lift, inverse (`qlog_of_root`), k = −1 case, duality q ↔ 2 − q as weight flip (`qlog_dual`, `qlogNeg_mul`), q-exponential at k = 1/n (`qexpN_mul`, `qexp_climb` = compound interest); (2) weighted outer-log lemma `outer_shan_w` and `tsallis_engine` (Tsallis' law as expectation through the dial; Shannon at k = 0); (3) `sm_compose` (Sharma–Mittal), `flip_weight`; (4) binary trees: `leaves_lift`, `graft_leaves`, `graft_inner`, `graft_circ`, `full_inner` (= circle power of 1), `full_binary_tree_code_sum_equal_one`; D-ary counts `dary_graft`, `dary_leaves`, `dary_full`; (5) any binary channel: `channel_cascade` (s = a + b chains by k = −1), `channel_det`, `bsc_from_union`, `z_cascade`.
