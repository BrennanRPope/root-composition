"""Round 51 (rests on proposed axiom 8, withdrawn): a tick that turns as much as it walks. Left: the hand's tip walks across in 8
small steps whose lengths add to one arm's length; the hand ends near one radian, and finer steps close in on it.
Middle: the turn after n steps, n arctan(1/n), closing in on one radian; the leptons' phase stays in its band from 270
steps on. Right: other walk-to-arm ratios: only a walk of one arm gives the leptons' phase."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axs = plt.subplots(1, 3, figsize=(16, 4.8))
ax = axs[0]
t = np.linspace(0, 2 * np.pi, 300)
ax.plot(np.cos(t), np.sin(t), color="#ddd")
for n, col in ((8, "#2a6ab0"), (64, "#d07a10")):
    z = [1 + 0j]
    for _ in range(n):
        z.append(z[-1] * (1 + 1j / n))
    z = np.array(z)
    ax.plot(z.real, z.imag, "-o" if n == 8 else "-", color=col, ms=4, lw=1.5, label=f"{n} steps, each 1/{n} of the arm")
ax.plot([0, 1], [0, 0], color="#888", lw=2); ax.text(0.5, -0.1, "the arm", ha="center", fontsize=9)
ax.plot([0, math.cos(1)], [0, math.sin(1)], color="#2a7a2a", ls=":"); ax.plot(math.cos(1), math.sin(1), "*", color="#2a7a2a", ms=12, label="one radian")
ax.set_xlim(-0.3, 1.4); ax.set_ylim(-0.25, 1.2); ax.set_aspect("equal"); ax.legend(fontsize=8, loc="upper left")
ax.set_title("in one tick the hand's tip walks one arm's length", fontsize=10)

ax = axs[1]
ns = np.unique(np.logspace(0, 4, 200).astype(int))
th = ns * np.arctan(1 / ns)
ax.semilogx(ns, th, color="#2a6ab0")
ax.axhline(1, color="#2a7a2a", ls=":", label="one radian")
ax.axvline(270, color="#d07a10", lw=1, label="leptons' phase in band from 270 steps")
ax.set_xlabel("small meetings per tick, n"); ax.set_ylabel("turn per tick (radians)"); ax.set_ylim(0.75, 1.02)
ax.legend(fontsize=8, loc="lower right")
ax.set_title("the turn closes in on one radian:\nit comes out, it isn't put in", fontsize=10)

ax = axs[2]
rhos = [1 / 3, 1 / 2, 2 / 3, 1, 3 / 2, 2, 3]; labs = ["1/3", "1/2", "2/3", "1", "3/2", "2", "3"]
vals = [math.degrees(2 / 9 * r) for r in rhos]
ax.bar(range(7), vals, color=["#2a7a2a" if r == 1 else "#7a4ab0" for r in rhos])
ax.axhline(12.7328, color="#2a7a2a", lw=1.2, label="leptons' phase")
ax.set_xticks(range(7)); ax.set_xticklabels(labs); ax.set_xlabel("walk per tick, in arms")
ax.set_ylabel("hop angle (degrees)"); ax.legend(fontsize=8, loc="upper left")
ax.set_title("only the walk that needs no number,\none arm, gives the leptons' phase", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "tick_walk.png")
