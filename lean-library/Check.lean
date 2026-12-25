/-
  Check: what every build of the math library is held to. Each command is written once in LibraryChecks.lean, with what
  it checks and why. The first one is the wall between the mathematics and the physics: the math library reaches nothing
  but itself and Lean's core.
-/
import FusedAlgebra
import LibraryChecks

#check_reaches_only FusedAlgebra
#check_library_theorems FusedAlgebra
#check_every_file_reached FusedAlgebra
#check_real_free
#check_choice_free FusedAlgebra
#check_identical_statements FusedAlgebra
#check_move_docs FusedAlgebra
#check_recipes FusedAlgebra
