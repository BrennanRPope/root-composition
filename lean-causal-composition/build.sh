#!/bin/bash
# Build and check the physics library with Lake. Lake builds the math library first (../lean-library), since this one
# requires it. Usage: bash build.sh        (needs `lake` and `lean` on PATH; see docs/SETUP.md)
set -e
bash "$(dirname "$0")/../tools/build_package.sh" physics
