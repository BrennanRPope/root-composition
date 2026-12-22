#!/bin/bash
# Unused-argument check from Batteries (Brennan, Dec 17, 2026: "Turn them on"): lists theorems and definitions that
# take an input they never use. Warning only: this script always exits 0, so CI never goes red on it.
# Batteries needs only core Lean (no Mathlib, no real numbers), and the library never imports it: Batteries is
# built into build/batteries and imported only by a throwaway lint file, so the no-real-numbers check on
# Root Composition Language is unaffected. Run it after build.sh (it reads build/). See docs/LINTERS.md.
cd "$(dirname "$0")/.."
tag="$(sed 's/.*://' lean-toolchain)"            # leanprover/lean4:v4.37.0-rc1 -> v4.37.0-rc1
dir=build/batteries
warn() { echo "warning: $*"; [ -n "$GITHUB_ACTIONS" ] && echo "::warning title=Batteries lint::$*"; exit 0; }
if [ ! -d "$dir/.git" ] || [ "$(git -C "$dir" describe --tags 2>/dev/null)" != "$tag" ]; then
  rm -rf "$dir"
  git clone -q --depth 1 --branch "$tag" https://github.com/leanprover-community/batteries.git "$dir" 2>/dev/null \
    || warn "Batteries has no tag $tag yet, so the unused-argument check was skipped."
fi
(cd "$dir" && lake build -q Batteries.Tactic.Lint) || warn "Batteries did not build, so the unused-argument check was skipped."
cat > build/BatteriesLint.lean <<'LEAN'
import FusedAlgebra
import Batteries.Tactic.Lint
#lint only unusedArguments in FusedAlgebra
LEAN
out="$(LEAN_PATH="$PWD/build:$PWD/$dir/.lake/build/lib/lean" lean build/BatteriesLint.lean 2>&1)"
n="$(printf '%s\n' "$out" | grep -c '^#check')"
if [ "$n" = 0 ]; then
  echo "Batteries lint: no unused arguments."
else
  printf '%s\n' "$out" | grep '^-- \|^#check'
  warn "$n declarations take an argument they never use (list above). Report only."
fi
exit 0
