"""Figure for 4.4.29.32.1.4 round 5: no signalling makes a pull linear (Lean: OwnZeroTick, section H).

A far reading leaves this cell in one of two collections with the same mix, {2, 0} or {1, 1} (same count, same sum).
After one tick of the pull, a straight-line pull gives the two the same total, so nothing is sent; the cubic pull gives
8 against 2, so the far reading's choice is seen here (cubic_pull_signals). Saved as a 256-colour palette PNG (the
repo's figure rule). Run: python3 figure_signal.py
"""
import io
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from PIL import Image


def save_small(fig, path, **kw):
    """Save a figure as a 256-colour palette PNG (the repo's figure rule)."""
    buf = io.BytesIO()
    fig.savefig(buf, format="png", **kw)
    Image.open(buf).convert("RGB").quantize(256).save(path, optimize=True)


here = os.path.dirname(os.path.abspath(__file__))
A, B = [2, 0], [1, 1]
pulls = [("before the tick (the values)", lambda d: d), ("after a straight-line pull, F(d) = d", lambda d: d),
         ("after the cubic pull, F(d) = d³", lambda d: d ** 3)]
fig, axes = plt.subplots(1, 3, figsize=(12.5, 4.2), sharey=True)
for ax, (title, F) in zip(axes, pulls):
    for x0, coll, col, name in ((0, A, "#7fb3d5", "{2, 0}"), (1.2, B, "#f6b26b", "{1, 1}")):
        bottom = 0
        for v in coll:
            h = F(v)
            ax.bar(x0, h, 0.8, bottom=bottom, color=col, edgecolor="black")
            if h:
                ax.text(x0, bottom + h / 2, str(h), ha="center", va="center", fontsize=11)
            bottom += h
        ax.text(x0, bottom + 0.25, f"total {bottom}", ha="center", fontsize=10)
        ax.text(x0, -0.9, name, ha="center", fontsize=11)
    same = sum(F(v) for v in A) == sum(F(v) for v in B)
    ax.set_title(title, fontsize=11)
    label = "same mix" if F is pulls[0][1] else ("same: no signal" if same else "differ: a signal")
    ax.text(0.6, 9.3, label, ha="center", fontsize=11,
            color="#1a6e2e" if same else "#a33")
    ax.set_xlim(-0.6, 1.8)
    ax.set_ylim(-1.3, 10)
    ax.axis("off")
fig.suptitle("Two collections with the same mix, as a far reading could leave them", fontsize=12)
save_small(fig, os.path.join(here, "figures", "no_signal_pull.png"), dpi=110, bbox_inches="tight")
