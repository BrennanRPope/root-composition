#!/bin/bash
# Build and check one of the two Lean packages with Lake. Each package's build.sh runs this.
# Usage: bash tools/build_package.sh math|physics
#
# Only the files that changed since the last build, and the files that import them, are recompiled. Lake keeps a hash of
# every source file and of every compiled file in the package's build/, so a fresh checkout, a restored CI cache or a
# touched file never rebuilds needlessly, and a changed file always rebuilds everything downstream of it. The compiled
# files land in build/ under their module paths, where topic files, Reality Check and the Batteries lint read them
# (LEAN_PATH=lean-library/build:lean-causal-composition/build).
#
# The root file (FusedAlgebra.lean, CausalComposition.lean) is the one list of a library's files: Lake works out the order
# from their imports, and Check.lean fails if a file of the library is not reached from it.
set -e
cd "$(dirname "$0")/.."
case "$1" in
  math) dir=lean-library; root=FusedAlgebra; path="$PWD/lean-library/build";;
  physics) dir=lean-causal-composition; root=CausalComposition; path="$PWD/lean-library/build:$PWD/lean-causal-composition/build";;
  *) echo "usage: bash tools/build_package.sh math|physics" >&2; exit 2;;
esac
# Drop the build output of a file that was deleted, renamed or moved to the other package, so nothing can still import it
# from an old .olean (it would otherwise build locally, and from a restored CI cache, but fail in a clean CI).
for d in lean-library lean-causal-composition; do
  [ -d "$d/build" ] || continue
  (cd "$d" && for r in FusedAlgebra CausalComposition; do
    [ -d "build/$r" ] || continue
    find "build/$r" -name '*.olean' | while read -r o; do
      src="${o#build/}"; src="${src%.olean}.lean"
      if [ ! -f "$src" ]; then
        echo "build: $d/$src is gone, removing its old build output"
        rm -f "${o%.olean}".olean "${o%.olean}".olean.hash "${o%.olean}".ilean "${o%.olean}".ilean.hash "${o%.olean}".trace
      fi
    done
  done)
done
cd "$dir"
# Compile what changed. The extra core-Lean linters are set in lakefile.toml and print as warnings only; see docs/LINTERS.md.
lake build "$root" FusedAlgebra/LibraryChecks
# The checks run on every build, changed or not, because they also read tools/*.txt and docs/*.tsv. Check.lean lists them;
# lean-library/LibraryChecks.lean says what each one does. They write build/theorems.tsv.
echo "== Check"
LEAN_PATH="$path" lean Check.lean
echo "All modules compiled."
