"""Round 16: which way a pull points (axiom 3b). Left: one raised cell at rest, ticked with a pull toward the
neighbours (strength 1) and with a push (strength -1). Middle: the kept quantity at the two test pairs, 4n at (1, 1)
and 4 - 4n at (1, -1); it has a floor only where both are at or above zero, 0 <= n <= 1. Right: the gap of a start
one apart, by tick, for strengths -1, 0, 1 and 2 (log scale): the push and the overshoot double every tick, strengths
0 and 1 grow by one a tick."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small


def gap(n, T):
    c = 2 - 4 * n
    g = [0, 1]
    for _ in range(T - 2):
        g.append(c * g[-1] - g[-2])
    return g


def ring(n, T, cells=8):
    now = np.array([0] * cells); now[cells // 2] = 1
    before = now.copy()  # start at rest: one cell raised
    rows = [now.copy()]
    for _ in range(T - 1):
        pull = n * ((np.roll(now, 1) - now) + (np.roll(now, -1) - now))
        nxt = 2 * now - before + pull
        before, now = now, nxt
        rows.append(now.copy())
    return np.array(rows)


fig, axes = plt.subplots(1, 3, figsize=(14, 4.4), gridspec_kw={"width_ratios": [1.2, 1, 1]})

ax = axes[0]
T = 6
toward, push = ring(1, T), ring(-1, T)
lim = 6
for k, (rows, title, x0) in enumerate([(toward, "pull toward (n = 1)", 0), (push, "push (n = -1)", 10)]):
    for t in range(T):
        for i in range(8):
            v = max(-lim, min(lim, rows[t, i]))
            col = plt.cm.coolwarm(0.5 + v / (2 * lim))
            ax.add_patch(plt.Rectangle((x0 + i, -t), 0.95, 0.95, color=col))
            txt = str(rows[t, i]) if abs(rows[t, i]) < 1000 else "big"
            ax.text(x0 + i + 0.47, -t + 0.45, txt, ha="center", va="center", fontsize=6.5)
    ax.text(x0 + 4, 1.3, title, ha="center", fontsize=9)
ax.text(-0.5, -T + 0.2, "time runs down; each row is one tick", fontsize=8, color="#555555")
ax.set_xlim(-1, 19); ax.set_ylim(-T, 2); ax.axis("off")
ax.set_title("The same start, pulled toward and pushed away", fontsize=10)

ax = axes[1]
n = np.linspace(-1, 2, 300)
ax.axvspan(0, 1, color="#d8ecd8")
ax.plot(n, 4 * n, color="#4a7bd0", label="kept quantity at gaps (1, 1): 4n")
ax.plot(n, 4 - 4 * n, color="#d07a2a", label="kept quantity at gaps (1, -1): 4 - 4n")
ax.axhline(0, color="#888888", lw=0.8)
for w in [-1, 0, 1, 2]:
    ax.plot([w], [0], "ko", ms=4)
ax.text(0.5, -3.3, "floor: 0 <= n <= 1", ha="center", color="#2a7a2a")
ax.set_xlabel("strength n of the pull"); ax.set_ylim(-4, 8)
ax.legend(fontsize=7, loc="upper center")
ax.set_title("A floor only for a pull toward, not past", fontsize=10)

ax = axes[2]
T = 12
for ws, col, lab in [((-1, 2), "#c0392b", "n = -1 (push) and n = 2 (overshoot): same sizes"),
                     ((0, 1), "#2a7a2a", "n = 0 and n = 1: one more each tick")]:
    g = gap(ws[0], T)
    assert [abs(x) for x in g] == [abs(x) for x in gap(ws[1], T)]
    ax.semilogy(range(1, T), [abs(x) for x in g[1:]], "o-", color=col, ms=3, label=lab)
ax.set_xlabel("tick"); ax.set_ylabel("size of the gap |X - Y|")
ax.legend(fontsize=7)
ax.set_title("A push or an overshoot doubles every tick", fontsize=10)

fig.tight_layout()
save_small(fig, pathlib.Path(__file__).parent / "figures" / "which_way.png")
