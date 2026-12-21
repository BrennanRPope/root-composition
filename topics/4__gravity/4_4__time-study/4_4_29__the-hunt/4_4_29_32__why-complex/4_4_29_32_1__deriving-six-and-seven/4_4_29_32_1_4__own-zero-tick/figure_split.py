"""Round 54: deriving the split. Left, the dial-0 turn: the hand's tip walks the arm's length across in 1, 4 or 16
steps and every walk is the same straight line to 45 degrees (the generations' cone, a state of alternatives). Middle,
the quarter-turn dial: the same walks curl, landing at 45, 56.1 and 57.2 degrees and closing in on one radian (the
tick, a process of meetings one after another). Right, the outside check: the leptons sit on the 45-degree cone, the
quarks with their quoted masses do not."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axs = plt.subplots(1, 3, figsize=(15, 5.4))
cols = {1: "#b04040", 4: "#d07a10", 16: "#2a6ab0"}
t = np.linspace(0, math.pi / 2, 100)
for ax, curved, title in ((axs[0], False, "dial 0 (ε² = 0): a state, one generation or another"),
                          (axs[1], True, "quarter-turn dial (i² = −1): a tick, one meeting and then another")):
    ax.plot(np.cos(t), np.sin(t), color="#ddd")
    ax.plot([0, 1 if curved else 1 / math.sqrt(2)], [0, 0], color="#555", lw=3)
    for n in (1, 4, 16):
        if curved:                      # each step turns the hand by arctan(1/n); drawn at unit length
            ang = np.arange(n + 1) * math.atan(1 / n)
            xs, ys = np.cos(ang), np.sin(ang)
        else:
            xs, ys = np.ones(n + 1), np.linspace(0, 1, n + 1)
            xs, ys = xs / math.sqrt(2), ys / math.sqrt(2)
        lw = {1: 6, 4: 3.5, 16: 1.5}[n] if not curved else 1.5
        ax.plot(xs, ys, "-o", color=cols[n], ms=3, lw=lw, label="%d step%s" % (n, "" if n == 1 else "s"))
        ax.plot([0, xs[-1]], [0, ys[-1]], color=cols[n], lw=1, alpha=0.6)
    ax.set_xlim(-0.1, 1.25); ax.set_ylim(-0.15, 1.1); ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(title, fontsize=10.5)
    ax.legend(loc="upper right", fontsize=9, frameon=False)
axs[0].text(0.05, -0.12, "all grains on one line: slope 1, 45°  →  Koide's 2/3", color="#2a7a2a", fontsize=10)
axs[1].text(0.05, -0.12, "45°, 56.1°, 57.2° … → 1 radian  →  phase 2/9", color="#2a7a2a", fontsize=10)

ax = axs[2]
fams = [("charged leptons", 45.00, "#2a7a2a"), ("down-type quarks", 47.53, "#b04040"), ("up-type quarks", 51.20, "#b04040")]
for i, (name, ang, c) in enumerate(fams):
    ax.barh(i, ang, color=c, height=0.55)
    ax.text(ang + 0.3, i, "%.2f°" % ang, va="center", fontsize=10)
ax.axvline(45, color="#555", ls="--"); ax.text(45.2, -0.5, "the rule: 45°", fontsize=9)
ax.set_ylim(-0.7, 2.5); ax.set_yticks(range(3)); ax.set_yticklabels([f[0] for f in fams]); ax.set_xlim(40, 54)
ax.set_xlabel("angle of the square-root masses to the diagonal")
ax.set_title("outside check (quark masses inferred through QCD)", fontsize=10.5)
for s in ("top", "right"):
    ax.spines[s].set_visible(False)
fig.suptitle("one walk as long as the arm: straight where the parts carry no order, curled where they do", fontsize=12)
fig.tight_layout()
save_small(fig, here / "figures" / "split.png")
