"""Figure for page 0.1.8 (the undo): the way back as a mirror line, the wall with none, and whole-number splits.

Run: python3 figures.py  (writes undo.png, a 256-colour palette PNG, beside this script)
"""
import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from fractions import Fraction
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = pathlib.Path(__file__).resolve().parent


def circ(k, a, b):
    return a + b + k * a * b


def undo(k, a):
    """The undo off the wall, exact: -a/(1 + k a)."""
    return Fraction(-a) / (1 + k * a)


k, a = 1, 1
u = undo(k, a)                      # -1/2
assert circ(k, a, u) == 0 and circ(k, u, a) == 0

fig, axes = plt.subplots(1, 3, figsize=(13.5, 4.6))
xs = [-3, 3]

# Panel 1: the line of a and its mirror across y = x compose to y = x.
ax = axes[0]
ax.plot(xs, [(1 + k * a) * x + a for x in xs], color="#1f5fbf", lw=2.4, label="a = 1:  y = 2x + 1")
ax.plot(xs, [(1 + k * u) * x + u for x in xs], color="#d9622b", lw=2.4, label="its undo −1/2:  y = x/2 − 1/2")
ax.plot(xs, xs, color="#444444", lw=1.4, ls="--", label="together:  y = x  (element 0)")
ax.set_title("1. The undo is the mirror line", fontsize=12)
ax.legend(loc="upper left", fontsize=8.5, frameon=False)

# Panel 2: the wall line is flat, so its mirror is vertical and is not a line of this kind.
ax = axes[1]
w = -1                                  # wall of dial 1: 1 + k w = 0
ax.plot(xs, [(1 + k * w) * x + w for x in xs], color="#b3261e", lw=2.8, label="wall −1:  y = 0·x − 1 (flat)")
ax.plot([w, w], [-3, 3], color="#b3261e", lw=1.6, ls=":", label="its mirror would be upright: no line")
ax.plot(xs, xs, color="#444444", lw=1.4, ls="--", label="y = x")
ax.set_title("2. At the wall there is no undo", fontsize=12)
ax.legend(loc="upper left", fontsize=8.5, frameon=False)

for ax in axes[:2]:
    ax.set_xlim(-3, 3); ax.set_ylim(-3, 3); ax.axhline(0, color="#bbbbbb", lw=0.6); ax.axvline(0, color="#bbbbbb", lw=0.6)
    ax.set_aspect("equal"); ax.set_xlabel("x"); ax.set_ylabel("y")

# Panel 3: removing a known part is one answer; splitting with no part known can be two.
ax = axes[2]
ax.axis("off")
assert circ(4, 2, 12) == circ(4, 5, 5) == 110
assert (110 - 12) % (1 + 4 * 12) == 0 and (110 - 12) // (1 + 4 * 12) == 2
assert circ(1, 1, circ(1, 1, 2)) == 11
ax.set_title("3. Whole numbers: remove a known part vs split", fontsize=12)
lines = [
    ("Remove a known part (always one answer):", "#1f5fbf", True),
    ("x ∘₄ 12 = 110   →   x = (110 − 12)/(1 + 4·12) = 2", "#1f5fbf", False),
    ("", None, False),
    ("Split with no part known, dial 1 (one way):", "#2e7d32", True),
    ("11 = 1 ∘₁ 1 ∘₁ 2   (as 12 = 2·2·3)", "#2e7d32", False),
    ("", None, False),
    ("Split with no part known, dial 4 (two ways):", "#b3261e", True),
    ("110 = 2 ∘₄ 12 = 5 ∘₄ 5", "#b3261e", False),
    ("(as 441 = 9·49 = 21·21)", "#b3261e", False),
    ("", None, False),
    ("The one free choice is one part; record it", "#444444", True),
    ("and the rest is the undo.", "#444444", True),
]
y = 0.95
for text, colour, bold in lines:
    if text:
        ax.text(0.02, y, text, transform=ax.transAxes, fontsize=10, color=colour,
                fontweight="bold" if bold else "normal", va="top")
    y -= 0.075

fig.suptitle("The undo of a ∘ₖ b = a + b + k·ab, carried as a field", fontsize=13)
fig.tight_layout()
save_small(fig, HERE / "undo.png", dpi=110)
print("wrote", HERE / "undo.png")
