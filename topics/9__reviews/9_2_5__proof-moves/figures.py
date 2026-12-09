"""Pictures for 9.2.5, the proof moves. Run: python3 figures.py (needs matplotlib).

pencil.png: elements as lines y = (1 + k·a)·x + a. On dial k every line passes through the wall point
(−1/k, −1/k); a line's intercept reads the element, its slope is the stretch. On dial 0 the point moves off to
infinity and the lines are parallel: every slope is 1, but the intercepts still differ, so `read` still works.
chain.png: the inclusion–exclusion proof drawn as its chain of moves.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)

def circK(k, a, b):
    return a + b + k * a * b

def pencil():
    fig, axes = plt.subplots(1, 2, figsize=(11, 5.2))
    xs = [-2.2, 1.6]
    for ax, k, title in ((axes[0], 1.0, "dial k = 1: lines through the wall point (−1, −1)"),
                         (axes[1], 0.0, "dial k = 0: parallel lines (the wall point is at infinity)")):
        a, b = 0.5, -0.3
        c = circK(k, a, b)
        for v, col, lab in ((a, "#1f77b4", f"a = {a}"), (b, "#2ca02c", f"b = {b}"),
                            (c, "#d62728", f"a ∘ b = {c:g}")):
            m = 1 + k * v
            ax.plot(xs, [m * x + v for x in xs], color=col, lw=2.4 if col == "#d62728" else 1.8,
                    label=f"{lab}: y = {m:g}x {'+' if v >= 0 else '−'} {abs(v):g}")
            ax.plot([0], [v], "o", color=col, ms=7)
        for v in (-0.8, 0.9, 1.4):
            m = 1 + k * v
            ax.plot(xs, [m * x + v for x in xs], color="0.8", lw=1, zorder=0)
        if k != 0:
            ax.plot([-1 / k], [-1 / k], "ks", ms=8)
            ax.annotate("wall point: every line\non this dial fixes it", (-1 / k, -1 / k), (-2.1, 1.2),
                        arrowprops=dict(arrowstyle="->"), fontsize=9)
        ax.axhline(0, color="0.6", lw=0.8); ax.axvline(0, color="0.6", lw=0.8)
        ax.annotate("read: the intercept\nis the element", (0, c), (0.35, -1.9),
                    arrowprops=dict(arrowstyle="->"), fontsize=9)
        ax.set_xlim(*xs); ax.set_ylim(-2.4, 2.4); ax.set_title(title, fontsize=10)
        ax.legend(fontsize=8, loc="upper left"); ax.set_xlabel("x"); ax.set_ylabel("y")
    fig.suptitle("lift: each element is a line y = m·x + b, with slope m = 1 + k·a (stretch) and intercept b = a (read)",
                 fontsize=11)
    fig.tight_layout()
    fig.savefig(OUT / "pencil.png", dpi=130)

def chain():
    steps = [("p, q, r", "three chances"),
             ("lift", "three lines on dial −1"),
             ("compose", "one line:\nlift(p ∘ q ∘ r)"),
             ("stretch", "slopes multiply:\n(1−p)(1−q)(1−r)"),
             ("read", "1 − slope = p ∘ q ∘ r")]
    fig, ax = plt.subplots(figsize=(11, 2.4))
    ax.set_xlim(0, len(steps) * 2.2); ax.set_ylim(0, 2); ax.axis("off")
    for i, (name, what) in enumerate(steps):
        x = 0.2 + i * 2.2
        ax.add_patch(FancyBboxPatch((x, 0.35), 1.8, 1.3, boxstyle="round,pad=0.05",
                                    fc="#eef3fb" if i else "#f4f4f4", ec="#335"))
        ax.text(x + 0.9, 1.3, name, ha="center", fontsize=11, weight="bold")
        ax.text(x + 0.9, 0.75, what, ha="center", va="center", fontsize=8.5)
        if i:
            ax.annotate("", (x, 1.0), (x - 0.4, 1.0), arrowprops=dict(arrowstyle="->", lw=1.6))
    ax.set_title("Inclusion–exclusion for three events (BooleanLattice.incl_excl3), as a chain of moves", fontsize=10)
    fig.tight_layout()
    fig.savefig(OUT / "chain.png", dpi=130)

if __name__ == "__main__":
    pencil(); chain()
    print("wrote figures/pencil.png, figures/chain.png")
