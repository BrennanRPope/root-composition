#!/bin/bash
# Build and check the core library (core Lean, no mathlib) with Lake, which comes with Lean.
# Usage: bash build.sh        (expects `lake` and `lean` on PATH, version in lean-toolchain; see docs/SETUP.md)
#
# Only the files that changed since the last build, and the files that import them, are recompiled (Brennan,
# Dec 18, 2026: "And build incrementally"). Lake keeps a hash of every source file and of every compiled file in
# build/, so a fresh checkout, a restored CI cache or a touched file never rebuilds needlessly, and a changed
# file always rebuilds everything downstream of it. The compiled files land in build/ under their module paths,
# where topic files, Reality Check and the Batteries lint read them (LEAN_PATH=lean-library/build).
#
# FusedAlgebra.lean is the one list of the library's files: Lake works out the order from their imports, and
# Check.lean fails if a file under FusedAlgebra/ is not reached from it.
set -e
cd "$(dirname "$0")"
# Drop the build output of a file that was deleted or renamed, so nothing can still import it from an old .olean
# (a file gone from the source would otherwise build locally, and from a restored CI cache, but fail in a clean CI).
if [ -d build/FusedAlgebra ]; then
  find build/FusedAlgebra -name '*.olean' | while read -r o; do
    src="${o#build/}"; src="${src%.olean}.lean"
    if [ ! -f "$src" ]; then
      echo "build.sh: $src is gone, removing its old build output"
      rm -f "${o%.olean}".olean "${o%.olean}".olean.hash "${o%.olean}".ilean "${o%.olean}".ilean.hash "${o%.olean}".trace
    fi
  done
fi
# Compile what changed. The extra core-Lean linters (Brennan, Dec 17, 2026: "Turn them on") are set in
# lakefile.toml and print as warnings only; see docs/LINTERS.md.
lake build FusedAlgebra
# The checks run on every build, changed or not, because they also read tools/*.txt and docs/*.tsv: standard axioms
# and no sorry (writes build/theorems.tsv), every file reached, no real numbers in Root Composition Language, the
# no-choice rule, identical statements and move docs.
echo "== Check"
LEAN_PATH="$PWD/build" lean Check.lean
echo "All modules compiled."
