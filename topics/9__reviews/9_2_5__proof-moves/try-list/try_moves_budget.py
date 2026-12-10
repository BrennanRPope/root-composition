"""Run try_moves, with its per-move time budget, on the try-list's 25 goals (page 9.2.5).

Brennan, Dec 10, 2026 (call): a time budget per move is "just the responsible thing to do", and "it should give a
warning, whenever it does that". This script runs `try_moves` at its default budget on every goal of try_list.py,
then once more at a small budget on a few goals, and reports which move closed each goal and every move that ran out
of its budget (each one logs a Lean warning naming the move and the goal).

Run from the repository root: python3 tools/run_checks.py does not pick this up (it is not a checks*.py script).
"""
import os, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIB = HERE.parents[3] / "lean-library"
sys.path.insert(0, str(HERE))
from try_list import GOALS  # noqa: E402

HEADER = """import FusedAlgebra.Foundations.Lean_9_2_5__MoveExamples
open CircleOp Lean.Grind Moves Moves.Shortcuts Moves.TryMoves Moves.Borrowed Moves.CameraQuery Moves.Veneer
"""

def run_one(tac, hyps, goal):
    src = HEADER + f"example {hyps} : {goal} := by {tac}\n"
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(src)
        path = f.name
    env = dict(os.environ, LEAN_PATH=str(LIB / "build"))
    out = subprocess.run(["lean", path], capture_output=True, text=True, env=env).stdout
    os.unlink(path)
    lines = out.replace("\n  ", " ").splitlines()
    closed = next((re.sub(r".*closed by ", "", l) for l in lines if "closed by" in l), None)
    if closed is None:
        closed = "nothing closed it" if "nothing on the list" in out else "error: " + (lines[0] if lines else "no output")
    skipped = [re.sub(r".*skipped (.*?): it ran out.*", r"\1", l) for l in lines if "ran out of its budget" in l]
    return closed, skipped

def run(budget, goals):
    tac = "try_moves" if budget is None else f"try_moves {budget}"
    return [(name, *run_one(tac, h, g)) for name, h, g in goals]

def report(title, rows):
    print(title)
    for name, closed, skipped in rows:
        print(f"  {name:18} closed by {closed}")
        for s in skipped:
            print(f"  {'':18}   skipped, out of budget: {s}")
    print(f"  moves out of budget: {sum(len(r[2]) for r in rows)}")
    print()

if __name__ == "__main__":
    report("Default budget (moveBudget):", run(None, GOALS))
    report("Small budget (try_moves 20), on every goal:", run(20, GOALS))
