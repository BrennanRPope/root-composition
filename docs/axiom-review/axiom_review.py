"""Axiom-by-axiom review, Dec 18, 2026: each axiom, most fundamental first, with its verdict.
Green: one job, passes. Amber: does more than one job, or holds a bookkeeping part another axiom already gives (a split).
Blue: now held up by smaller pieces, so it could become a core result (a derivation)."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

OK, SPLIT, DERIVE = "#3a9a5b", "#e0a02c", "#4a7bd0"
rows = [
    ("1a collections", OK, "passes"),
    ("1b side picks", OK, "passes"),
    ("1c pair picks", OK, "passes"),
    ("2a points and neighbours", OK, "passes"),
    ("2b own zero", OK, "passes (one zero: a turn and a size are one value)"),
    ("2c own motion", OK, "passes"),
    ("7a records are values", DERIVE, "could be axiom 1 read on meetings (a meeting is a combined pick)"),
    ("7b meetings group", SPLIT, "two jobs: brackets (counts give it) + a record turns as its cells do"),
    ("7c meetings lose nothing", OK, "passes; note reword still waits"),
    ("3 agreement", SPLIT, "three jobs: reads only neighbours + moves toward them + (read by C82) settles exactly"),
    ("6 a pull is a meeting", DERIVE, "proved from 2b + locality + no signalling: could be a core result"),
]
fig, ax = plt.subplots(figsize=(10, 5.2))
n = len(rows)
for i, (name, col, note) in enumerate(rows):
    y = n - i
    ax.add_patch(plt.Rectangle((0, y - 0.4), 3.2, 0.8, color=col, alpha=0.85))
    ax.text(0.12, y, name, va="center", ha="left", fontsize=10, color="white", weight="bold")
    ax.text(3.4, y, note, va="center", ha="left", fontsize=9.5)
ax.annotate("", xy=(-0.25, 1), xytext=(-0.25, n), arrowprops=dict(arrowstyle="->", color="#555"))
ax.text(-0.4, (n + 1) / 2, "more fundamental at the top", rotation=90, va="center", ha="right", fontsize=9, color="#555")
for j, (lab, col) in enumerate([("passes", OK), ("split", SPLIT), ("derive (could become a core result)", DERIVE)]):
    ax.add_patch(plt.Rectangle((3.4 + j * 2.1, n + 0.75), 0.25, 0.35, color=col))
    ax.text(3.72 + j * 2.1, n + 0.92, lab, va="center", fontsize=9)
ax.set_xlim(-0.7, 11.5); ax.set_ylim(0.3, n + 1.3); ax.axis("off")
fig.tight_layout()
save_small(fig, "axiom_review.png", dpi=110)
print("wrote axiom_review.png")
