/-
  Tests of Lean_7_4_4__Partitions: the operation on series cut short.
  Every value is worked out by hand. How tests work here: docs/TESTS.md.
-/
import FusedAlgebra.Topics.QAcross.Lean_7_4_4__Partitions

open QPartitions

-- q with itself is 2q + q², kept whole at three places and cut after q at two.
#guard tma 3 [0, 1] [0, 1] = [0, 2, 1]
#guard tma 2 [0, 1] [0, 1] = [0, 2]
