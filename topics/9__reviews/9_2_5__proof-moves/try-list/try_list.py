"""Measure the try-list (page 9.2.5): run every move on every goal and count which close what.

Run from anywhere after building lean-library, with `lean` on PATH:  python3 try_list.py
Writes try_list_output.txt next to this file. Each (goal, move) pair is one `example` on one line of a
generated Lean file; a pair counts as closed when Lean reports no error on its line. The goals are
written in the shapes that recur across the library (regroup, reorder, slopes, lines, turns, climbs,
signs of helix points, fractions), so the counts are rough odds, not a census.
"""
import os, re, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = (HERE / "../../../../lean-library").resolve()

HEADER = """import FusedAlgebra.Foundations.Lean_9_2_5__TryMoves
open CircleOp Lean.Grind Moves Moves.Shortcuts Moves.TryMoves Moves.Borrowed
set_option maxHeartbeats 400000
"""

R = "{R : Type} [CommRing R]"
GOALS = [
    ("regroup",        f"{R} (k a b c : R)", "circK k (circK k a b) c = circK k a (circK k b c)"),
    ("reorder two",    f"{R} (k a b : R)", "circK k a b = circK k b a"),
    ("reorder three",  f"{R} (k a b c : R)", "circK k a (circK k b c) = circK k c (circK k b a)"),
    ("regroup four",   f"{R} (k a b c d : R)", "circK k (circK k a b) (circK k c d) = circK k (circK k a c) (circK k b d)"),
    ("drop zero",      f"{R} (k a : R)", "circK k a 0 = a"),
    ("slopes two",     f"{R} (k a b : R)", "1 + k * circK k a b = (1 + k * a) * (1 + k * b)"),
    ("slopes three",   f"{R} (k a b c : R)", "1 + k * circK k a (circK k b c) = (1 + k * a) * (1 + k * b) * (1 + k * c)"),
    ("lift two",       f"{R} (k a b : R)", "view_as_affine_map k (circK k a b) = view_as_affine_map k a ⊚ view_as_affine_map k b"),
    ("lift three",     f"{R} (k a b c : R)", "view_as_affine_map k (circK k a (circK k b c)) = view_as_affine_map k c ⊚ view_as_affine_map k b ⊚ view_as_affine_map k a"),
    ("stretch lines",  f"{R} (k a b : R)", "(view_as_affine_map k a ⊚ view_as_affine_map k b).slope = (1 + k * a) * (1 + k * b)"),
    ("lines only",     f"{R} (k a b c : R)", "view_as_affine_map k a ⊚ view_as_affine_map k b ⊚ view_as_affine_map k c = view_as_affine_map k c ⊚ view_as_affine_map k b ⊚ view_as_affine_map k a"),
    ("climb split",    f"{R} (k a : R) (m n : Nat)", "wpow k a (m + n) = circK k (wpow k a m) (wpow k a n)"),
    ("unfold",         f"{R} (k a b : R)", "circK k a b = a + b + k * a * b"),
    ("dial zero",      f"{R} (a b : R)", "circK 0 a b = a + b"),
    ("difference",     f"{R} (k a b : R)", "circK k a b - circK k b a = 0"),
    ("chain list",     f"{R} (k a b c : R)", "chain k [a, b, c] = circK k a (circK k b c)"),
    ("linear Rat",     "(a b c : Rat) (h : a ≤ b)", "a + c ≤ b + c"),
    ("undo Rat",       "(k a : Rat) (h : 1 + k * a ≠ 0)", "circK k a (-a / (1 + k * a)) = 0"),
    ("helix side",     "(r x y : Rat) (hr : 0 < r) (h : 0 < x)", "0 < (scale r (x, y)).1"),
    ("helix side neg", "(r x y : Rat) (hr : 0 < r) (h : y < 0)", "(scale r (x, y)).2 < 0"),
    ("helix product",  "(r : Rat) (u v : Rat × Rat)", "cmul (scale r u) (scale r v) = scale (r * r) (cmul u v)"),
    ("helix climb",    "(r : Rat) (u : Rat × Rat)", "cpow (scale r u) 2 = scale (r ^ 2) (cpow u 2)"),
    ("helix size",     "(r : Rat) (u : Rat × Rat)", "size2 (scale r u) = r * r * size2 u"),
    ("helix turn",     "(r : Rat) (u v : Rat × Rat) (hr : 0 < r) (h : 0 < (cmul u v).1)", "0 < (cmul (scale r u) (scale r v)).1"),
]

# Each move is tried as "the move, then grind on whatever is left" (`<;> grind` does nothing when the move
# already closed the goal); grind alone is measured last, as the baseline with no move.
MOVES = [
    ("constructive_ac", "constructive_ac"),
    ("yield_equal_aggregates_by_equal_affine_maps", "(yield_equal_aggregates_by_equal_affine_maps <;> grind)"),
    ("view_as_composed_affine_maps slopes", "(view_as_composed_affine_maps slopes <;> grind)"),
    ("fold lines, then constructive_ac", "(simp only [← view_as_affine_map_compose]; congr 1; constructive_ac)"),
    ("view_as_composed_affine_maps", "(view_as_composed_affine_maps <;> grind)"),
    ("view_as_composition_normal_form, then constructive_ac", "(view_as_composition_normal_form; constructive_ac)"),
    ("view_as_directions_by_removing_positive_scale_factors", "(view_as_directions_by_removing_positive_scale_factors <;> grind)"),
    ("unfold the operation", "(simp only [circK, chain] <;> grind)"),
    ("grind (no move)", "grind"),
]


def main():
    lines = HEADER.splitlines()
    where = {}
    for gi, (_, binders, stmt) in enumerate(GOALS):
        for mi, (_, tac) in enumerate(MOVES):
            lines.append(f"example {binders} : {stmt} := by {tac}")
            where[len(lines)] = (gi, mi)
    keep = os.environ.get("TRY_LIST_KEEP")
    with tempfile.TemporaryDirectory() as w:
        f = Path(w) / "TryList.lean"
        f.write_text("\n".join(lines) + "\n")
        t = time.time()
        p = subprocess.run(["lean", "-DmaxErrors=100000", str(f)], cwd=LIB, env={**os.environ, "LEAN_PATH": str(LIB / "build")},
                           capture_output=True, text=True, timeout=1800)
        secs = time.time() - t
        if keep:
            Path(keep).write_text(p.stdout + p.stderr)
    if "maximum number of errors" in p.stdout + p.stderr or "unknown" in (p.stdout + p.stderr)[:2000]:
        print("FAIL: lean stopped early or could not read the goals; nothing counted")
        print((p.stdout + p.stderr)[:2000])
        return 1
    failed = set()
    for m in re.finditer(r"TryList\.lean:(\d+):\d+: error", p.stdout + p.stderr):
        ln = int(m.group(1))
        if ln in where:
            failed.add(where[ln])
    closed = {(g, m) for g in range(len(GOALS)) for m in range(len(MOVES))} - failed
    out = [f"Try-list odds: {len(GOALS)} goals x {len(MOVES)} moves, one lean run", ""]
    out.append("Move                              closes  goals")
    order = sorted(range(len(MOVES)), key=lambda m: (-sum((g, m) in closed for g in range(len(GOALS))), m))
    for m in order:
        n = sum((g, m) in closed for g in range(len(GOALS)))
        out.append(f"{MOVES[m][0]:<33} {n:>2}/{len(GOALS)}")
    out += ["", "Goal               " + "  ".join(f"m{i+1}" for i in range(len(MOVES))) + "   first on the list"]
    first_counts = {}
    for g, (name, _, _) in enumerate(GOALS):
        marks = "  ".join(" x" if (g, m) in closed else " ." for m in range(len(MOVES)))
        first = next((MOVES[m][0] for m in range(len(MOVES)) if (g, m) in closed), "none")
        first_counts[first] = first_counts.get(first, 0) + 1
        out.append(f"{name:<18} {marks}   {first}")
    out += ["", f"m1..m{len(MOVES)} are the moves in the order tried: " + "; ".join(f"m{i+1} {n}" for i, (n, _) in enumerate(MOVES))]
    covered = sum(1 for g in range(len(GOALS)) if any((g, m) in closed for m in range(len(MOVES))))
    out.append(f"{covered} of {len(GOALS)} goals closed by some move on the list")
    text = "\n".join(out) + "\n"
    (HERE / "try_list_output.txt").write_text(text)
    print(text)


if __name__ == "__main__":
    sys.exit(main())
