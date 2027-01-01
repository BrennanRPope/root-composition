"""Page 9.2.5.9.2: where order matters. Run: python3 figures.py (writes figures/, 256 colours). The matrices under the
loop are multiplied here, not typed in."""
import os, sys, pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Circle, FancyArrowPatch, Rectangle
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

here = os.path.dirname(os.path.abspath(__file__))
INK, GREY, BLUE, GREEN, AMBER, PURPLE = "#1f2933", "#5b6770", "#2b6cb0", "#1f8a5b", "#b7791f", "#7b3fb0"
fig, axes = plt.subplots(1, 3, figsize=(15, 6.2), gridspec_kw={"width_ratios": [0.8, 1.15, 1.15]})
for ax in axes:
    ax.set_aspect("equal"); ax.axis("off")


def arrow(ax, p, q, color, lw=2.2, **kw):
    ax.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>", mutation_scale=16, color=color, lw=lw, shrinkA=0, shrinkB=0, **kw))


def say(ax, x, y, s, size=12, color=INK, **kw):
    ax.text(x, y, s, fontsize=size, color=color, **{"ha": "center", "va": "center", **kw})


# 1. the dial sits in the corner
ax = axes[0]; ax.set_xlim(-0.4, 4.2); ax.set_ylim(-2.35, 5)
say(ax, 1.9, 4.7, "1. The dial sits in the corner", 14, weight="bold")
ax.add_patch(Rectangle((0.5, 0.6), 2.9, 2.5, fc="#fdf3e0", ec=AMBER, lw=1.6))
arrow(ax, (0.5, 0.6), (0.5, 3.1), BLUE, 3.2); arrow(ax, (0.5, 3.1), (3.4, 3.1), GREEN, 3.2)
ax.add_patch(Circle((0.5, 3.1), 0.3, fc="white", ec=AMBER, lw=2.2, zorder=5)); say(ax, 0.5, 3.1, "k", 13, AMBER, zorder=6)
say(ax, 0.15, 1.8, "a", 15, BLUE); say(ax, 2.0, 3.45, "b", 15, GREEN); say(ax, 2.05, 1.8, "a·k·b", 16, AMBER)
say(ax, 1.9, -0.35, "a + b + a·k·b", 15)
say(ax, 1.9, -1.45, "Nothing is swapped, so grouping\nand slopes hold for numbers,\nmatrices and turns alike.", 11.5, GREY, linespacing=1.4)

# 2. the ladder
ax = axes[1]; ax.set_xlim(-0.6, 6.6); ax.set_ylim(-2.6, 5.4)
say(ax, 3, 5.05, "2. One move: slide a rung along the ladder", 14, weight="bold")
for i in range(5):
    x = 1.5 * i
    end = i in (0, 4)
    arrow(ax, (x, 1.1), (x, 3.3), AMBER, 3.2 if end else 1.6, zorder=3)
    say(ax, x + 0.3, 2.2, f"g{'₀₁₂₃₄'[i]}", 12, AMBER)
    if i < 4:
        arrow(ax, (x + 0.06, 3.4), (x + 1.44, 3.4), GREEN, 2.6); arrow(ax, (x + 0.06, 1.0), (x + 1.44, 1.0), BLUE, 2.6)
        say(ax, x + 0.75, 3.75, f"t{'₀₁₂₃'[i]}", 12, GREEN); say(ax, x + 0.75, 0.62, f"s{'₀₁₂₃'[i]}", 12, BLUE)
say(ax, 3, -0.15, "up then along  =  along then up", 13.5)
say(ax, 3, -0.7, "g₀ ∘ (all the t)  =  (all the s) ∘ g₄", 13.5)
say(ax, 3, -1.8, "Each small square closes, so the big one does.\nIf the bottom rail holds nothing, this is collapse.\nRound a loop, the last rung is the first.", 11.5, GREY, linespacing=1.4)

# 3. the loop
ax = axes[2]; ax.set_xlim(-3.6, 3.6); ax.set_ylim(-4.5, 3.5)
say(ax, 0, 3.15, "3. Round a loop: what stays", 14, weight="bold")
links = [("A", np.array([[1, 1], [0, 1]]), BLUE), ("B", np.array([[1, 0], [1, 1]]), GREEN), ("C", np.array([[2, 0], [0, 1]]), PURPLE)]
at = [(1.5 * np.cos(t), 0.75 + 1.5 * np.sin(t)) for t in np.radians([90, -30, 210])]
turn = [0.0, 1.1, 2.4]
for i, (name, _, color) in enumerate(links):
    p, q = np.array(at[i]), np.array(at[(i + 1) % 3]); d = (q - p) / np.linalg.norm(q - p)
    arrow(ax, tuple(p + 0.42 * d), tuple(q - 0.42 * d), color, 2.8)
    middle = (p + q) / 2; out = middle - np.array([0, 0.75]); say(ax, *(middle + 0.36 * out / np.linalg.norm(out)), name, 14, color)
for i, (x, y) in enumerate(at):
    ax.add_patch(Circle((x, y), 0.34, fc="white", ec=AMBER, lw=2, zorder=4))
    c, s = 0.27 * np.cos(np.pi / 2 - turn[i]), 0.27 * np.sin(np.pi / 2 - turn[i])
    arrow(ax, (x - c, y - s), (x + c, y + s), AMBER, 1.6, zorder=5)
say(ax, 0, 0.72, "each place has\nits own zero", 10, GREY)
ax.plot([-3.3, 3.3], [-1.0, -1.0], color="#c9d1d8", lw=1)
say(ax, -2.35, -1.3, "start at", 11, GREY); say(ax, 0.1, -1.3, "the whole loop", 11, GREY); say(ax, 2.5, -1.3, "trace", 11, GREY)
traces = set()
for i in range(3):
    order = [links[(i + j) % 3] for j in range(3)]
    whole = order[0][1] @ order[1][1] @ order[2][1]; traces.add(int(np.trace(whole)))
    y = -1.8 - 0.55 * i
    say(ax, -2.35, y, "·".join(name for name, _, _ in order), 13)
    say(ax, 0.1, y, f"[ {whole[0, 0]} {whole[0, 1]} ;  {whole[1, 0]} {whole[1, 1]} ]", 13); say(ax, 2.5, y, str(int(np.trace(whole))), 14, AMBER, weight="bold")
assert len(traces) == 1
say(ax, 0, -3.95, "A new start or a new zero only turns the result\nabout. Its class stays, and the trace reads it.", 11.5, GREY, linespacing=1.4)
fig.subplots_adjust(left=0.01, right=0.99, top=0.99, bottom=0.01, wspace=0.03)
save_small(fig, os.path.join(here, "figures", "where-order-matters.png"), dpi=130)
