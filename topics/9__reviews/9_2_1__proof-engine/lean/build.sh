#!/bin/bash
# Build the fused proof engine against the shared library (core Lean, no lake, no mathlib).
# Usage: bash build.sh   (expects `lean` on PATH and the library built by ../../../../lean-library/build.sh)
set -e
cd "$(dirname "$0")"
mkdir -p build
export LEAN_PATH="$PWD/../../../../lean-library/build:$PWD/build"   # paths fixed Dec 8, 2026 after review
lean -o build/Lean_9_2_1__FusedPictures.olean Lean_9_2_1__FusedPictures.lean
lean Lean_9_2_1__Demo.lean > build/demo_trace.txt          # the eight proofs; their trace feeds film.py
lean Lean_9_2_1__Extract.lean                              # writes build/extract.jsonl for the gallery
echo "built; now run from proof-engine/: python3 -I film.py"
