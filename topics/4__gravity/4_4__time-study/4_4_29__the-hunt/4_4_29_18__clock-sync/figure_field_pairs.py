"""Same floor as axiom 3c: the tick's own pairs. Left: a bump on a line at rest is a kink up and a kink down in the
stretch between neighbours; each costs n (stretch squared times the pull's strength), the same for both. Middle: the
energy at rest as bumps are added, for strength 1 (climbs from a floor of 0) and strength -1 (falls with no floor),
on lines of 10 to 40 cells: the floor is the same for every size. Right (miss): at strength 1 the bump doesn't stay at
rest; it splits into two waves moving one cell per tick."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small

fig, axes = plt.subplots(1, 3, figsize=(14, 4.3))

ax = axes[0]
x = np.array([0, 0, 1, 1, 1, 0, 0])
ax.step(range(len(x)), x, where="mid", color="#4a7bd0", lw=2)
ax.plot(range(len(x)), x, "o", color="#4a7bd0")
for i in range(len(x) - 1):
    d = x[i + 1] - x[i]
    if d:
        ax.annotate("", xy=(i + 1, x[i + 1] - 0.05 * d), xytext=(i, x[i] + 0.05 * d),
                    arrowprops=dict(arrowstyle="->", color="#d07a2a", lw=2))
        ax.text(i + 0.5, 1.25, ("kink, stretch +1" if d > 0 else "antikink, stretch -1"), ha="center",
                color="#d07a2a", fontsize=8)
        ax.text(i + 0.5, -0.4, "costs n·1² = n", ha="center", fontsize=8)
ax.set_ylim(-0.7, 1.6); ax.set_xticks(range(len(x))); ax.set_xlabel("cell"); ax.set_ylabel("value at rest")
ax.set_title("A pair: one step up, one step down", fontsize=10)

ax = axes[1]
pairs = np.arange(0, 9)
for L, alpha in [(10, 0.4), (20, 0.7), (40, 1.0)]:
    ax.plot(pairs, 2 * 1 * pairs, "o-", color="#2a7a2a", alpha=alpha, ms=3)
    ax.plot(pairs, 2 * -1 * pairs, "o-", color="#c0392b", alpha=alpha, ms=3)
ax.axhline(0, color="#555555", lw=1, ls="--")
ax.text(3.5, 12, "n = 1: energy climbs", ha="right", color="#2a7a2a")
ax.text(3.5, -12, "n = -1: no floor", ha="right", va="top", color="#c0392b")
ax.text(0.2, 1.2, "floor 0, the same for lines of 10, 20, 40 cells", fontsize=8)
ax.set_xlabel("pairs added (net stretch unchanged)"); ax.set_ylabel("energy at rest, n·Σ stretch²")
ax.set_title("One floor for every size, exactly when n ≥ 0", fontsize=10)

ax = axes[2]
cells, T = 15, 7
now = np.zeros(cells, dtype=int); now[cells // 2] = 1; before = now.copy()
rows = [now.copy()]
for _ in range(T - 1):
    nxt = 2 * now - before + ((np.roll(now, 1) - now) + (np.roll(now, -1) - now))
    before, now = now, nxt
    rows.append(now.copy())
rows = np.array(rows)
ax.imshow(rows, cmap="coolwarm", vmin=-1.5, vmax=1.5, aspect="auto")
for t in range(T):
    for i in range(cells):
        if rows[t, i]:
            ax.text(i, t, str(rows[t, i]), ha="center", va="center", fontsize=7)
ax.set_xlabel("cell"); ax.set_ylabel("tick (down)")
ax.set_title("Miss: the pair doesn't stay at rest (n = 1)", fontsize=10)

fig.tight_layout()
save_small(fig, pathlib.Path(__file__).parent / "figures" / "cs_field_pairs.png")
