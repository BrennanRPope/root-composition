/-
  Check: what every build of the physics library is held to. Each command is written once, in the math package's
  LibraryChecks.lean, with what it checks and why. The language's own checks (no real numbers, move docs, recipes) run in
  the math package, where the language lives.
-/
import CausalComposition
import LibraryChecks

#check_reaches_only CausalComposition FusedAlgebra
#check_library_theorems CausalComposition
#check_every_file_reached CausalComposition
#check_choice_free CausalComposition
#check_no_repeated_facts CausalComposition FusedAlgebra
#check_both_sides CausalComposition FusedAlgebra
