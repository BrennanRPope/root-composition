#!/bin/bash
# Build and check the math library (core Lean, no Mathlib) on its own with Lake, which comes with Lean.
# Usage: bash build.sh        (needs `lake` and `lean` on PATH, version in lean-toolchain; see docs/SETUP.md)
# The physics library, ../lean-causal-composition, is built on this one and has its own build.sh.
set -e
bash "$(dirname "$0")/../tools/build_package.sh" math
