#!/usr/bin/env bash
# Times three tactics on random chains of n compositions on one dial (page 9.2.5, "Moves as programs").
# Run from the repo root after building lean-library; needs `lean` on PATH. Writes timing_output.txt.
# Each file holds 5 random equations (both sides shuffled and regrouped, seed 925); time is the whole `lean` run.
set -u
cd "$(dirname "$0")"; LIB="$(cd ../../../../lean-library && pwd)"; W="$(mktemp -d)"
run(){ s=$(date +%s.%N); timeout 300 env LEAN_PATH="$LIB/build" lean "$1" >/dev/null 2>&1; rc=$?; e=$(date +%s.%N)
  printf '%6.2f s  %s\n' "$(echo "$e - $s" | bc)" "$([ $rc = 0 ] && echo ok || echo FAILED)"; }
{
printf 'import FusedAlgebra.Foundations.Lean_9_2_5__Reflect\n' > "$W/base.lean"
printf 'baseline (import only)    '; run "$W/base.lean"
for n in 4 6 8 10 12; do for m in grind ac reflect; do python3 gen_chains.py $m $n 5 > "$W/$m$n.lean"
  printf 'n=%-3s %-8s            ' $n $m; run "$W/$m$n.lean"; done; done
for n in 20 40 80 160; do for m in ac reflect; do python3 gen_chains.py $m $n 5 > "$W/$m$n.lean"
  printf 'n=%-3s %-8s            ' $n $m; run "$W/$m$n.lean"; done; done
python3 gen_chains.py reflect 160 5 | sed 's/by constructive_ac/by sorry/' > "$W/s160.lean"
printf 'n=160 statements only     '; run "$W/s160.lean"
} | tee timing_output.txt
rm -rf "$W"
