"""Pictures for 4.1.7.5 (the zigzags near the straight path decide the total). Run by hand: python3 figures.py (needs matplotlib)."""
import json, pathlib, sys
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
ROOT = pathlib.Path(__file__).parent; HERE = ROOT / "figures"; HERE.mkdir(exist_ok=True)
BLUE, ORANGE, GREY = "#1f5fa8", "#c8640f", "#5b6470"


def gates(half=8, stops=4):
    steps = half * half; stretch = steps // stops; rng = np.random.default_rng(11); near, stray = [], []
    fig, (left, right) = plt.subplots(1, 2, figsize=(12.4, 6.6), gridspec_kw=dict(width_ratios=[1.25, 1]))
    j = np.arange(2 * half + 1); h = (j * (2 * half - j)).astype(float); chance = h ** 2 / (h ** 2).sum()
    while len(near) < 12 or len(stray) < 5:
        x, way, line, out = 2 * (rng.choice(j, p=chance) - half), rng.integers(2) * 2 - 1, [], False; line.append((x, 0))
        for n in range(1, steps + 1):
            way = -way if rng.random() < .3 else way; x += way; line.append((x, n)); out |= n % stretch == 0 and abs(x) > stretch
        group, room = (stray, 5) if out else (near, 12)
        if len(group) < room: group.append(line)
    left.fill_betweenx([0, steps], -2 * stretch, 2 * stretch, color="#e8effa", lw=0, zorder=0)
    for line in near: left.plot(*zip(*line), color=BLUE, lw=1, alpha=.55, zorder=2)
    for line in stray: left.plot(*zip(*line), color=ORANGE, lw=1.4, zorder=3)
    left.plot([0, 0], [0, steps], color="black", lw=2.6, zorder=4)
    wide = 3.1 * stretch
    for n in range(stretch, steps + 1, stretch):
        for a, b in ((-wide, -stretch), (stretch, wide)): left.plot([a, b], [n, n], color=GREY, lw=5, solid_capstyle="butt", zorder=5)
    left.fill_between(2 * (j - half), -9 + 8 * h / h.max(), -9, color=BLUE, alpha=.8, lw=0); left.text(2 * half + 3, -6.5, "a smooth start", fontsize=12, color=BLUE, va="center")
    left.text(wide, stretch - 1.6, "a gate at each stop", fontsize=12, color=GREY, va="top", ha="right"); left.set_xlim(-wide, wide); left.set_ylim(-9.5, steps + 1.5); left.axis("off")
    left.set_title("Blue zigzags go through every gate, orange ones stray", fontsize=13.5)
    shares = json.loads((ROOT / "results.json").read_text())["shares"]; names = ["64", "256", "1,024", "4,096"]
    right.bar(names, [100 * x for x in shares], color=ORANGE, width=.6)
    for i, x in enumerate(shares): right.text(i, 100 * x + .6, f"{100 * x:.0f}%" if x > .05 else f"{100 * x:.1f}%", ha="center", fontsize=13, color=ORANGE)
    right.set_xlabel("steps", fontsize=12.5); right.set_yticks([]); right.set_ylim(0, 34); right.tick_params(labelsize=12.5, length=0)
    for side in ("top", "right", "left"): right.spines[side].set_visible(False)
    right.set_title("What all the strays add up to,\nas a share of the whole", fontsize=13.5)
    fig.tight_layout(w_pad=3); save_small(fig, HERE / "nz1_gates.png", dpi=110, bbox_inches="tight"); plt.close(fig)


def wide_or_narrow(steps=256):
    fig, axes = plt.subplots(1, 2, figsize=(12.4, 6)); shade = LinearSegmentedColormap.from_list("arrows", ["#ffffff", "#9dbce3", BLUE, "#0c2c55"])
    for ax, half, words in ((axes[0], 16, "A smooth start goes straight"), (axes[1], 1, "A start at one place goes every way")):
        j = np.arange(2 * half + 1); h = (j * (2 * half - j)).astype(float); h /= np.sqrt(2 * (h ** 2).sum()); R, L = h + 0j, h + 0j; picture = np.zeros((steps + 1, 2 * steps + 81))
        for n in range(steps + 1):
            at = 2 * (np.arange(len(R)) - half) - n + steps + 40; size = np.sqrt(abs(R) ** 2 + abs(L) ** 2)
            for shift in (0, 1): picture[n, at + shift] = size
            a = np.zeros(len(R) + 1, complex); b = a.copy(); a[1:] = .8 * R + .6j * L; b[:-1] = .8 * L + .6j * R; R, L = a, b
        picture /= picture.max(axis=1, keepdims=True); ax.imshow(picture, origin="lower", cmap=shade, aspect="auto", extent=(-steps - 40, steps + 40, 0, steps), interpolation="nearest")
        for way in (-1, 1): ax.plot([0, way * steps], [0, steps], color=GREY, lw=1.2, ls="--")
        ax.set_xlim(-steps, steps); ax.set_xticks([]); ax.set_yticks([]); ax.set_title(words, fontsize=14)
        for side in ax.spines.values(): side.set_visible(False)
    axes[0].text(150, 128, "light", fontsize=12.5, color=GREY); axes[0].set_ylabel("time", fontsize=12.5)
    fig.tight_layout(); save_small(fig, HERE / "nz2_wide_or_narrow.png", dpi=100, bbox_inches="tight"); plt.close(fig)


gates(); wide_or_narrow()
