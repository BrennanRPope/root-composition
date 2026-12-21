"""Round 67: value against log ruler on the quarter-turn dial. The turn angle on the log ruler (across) against three
ways to read it as a value (up): slope tan, sine, and 1 - cos. The dotted line is two ninths, the dashed one radian;
no curve through the one-radian point reaches two ninths. The inset gap between a turn of two ninths and its slope is
about a fifth of a degree."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

t = np.linspace(0, 1.15, 300)
fig, ax = plt.subplots(figsize=(9, 5.5))
for f, lab, c in ((np.tan, "slope, tan (the velocity-like value)", "#2a5aa0"), (np.sin, "sine", "#999999"),
                  (lambda x: 1 - np.cos(x), "1 − cos (round 64's element)", "#d07a10")):
    ax.plot(t, f(t), color=c, label=lab)
    ax.plot(1, f(1), "o", color=c)
ax.plot(t, t, color="#2a7a2a", ls="-.", lw=1, label="value = log ruler")
ax.axhline(2 / 9, color="#555", ls=":"); ax.text(0.02, 2 / 9 + 0.03, "two ninths", fontsize=9)
ax.axvline(1, color="#555", ls="--"); ax.text(1.01, 2.5, "one radian", fontsize=9)
ax.set_xlabel("turn on the log ruler (radians)"); ax.set_ylabel("value")
ax.set_xlim(0, 1.15); ax.set_ylim(0, 2.7); ax.legend(loc="upper left", fontsize=9)
ins = ax.inset_axes([0.44, 0.6, 0.3, 0.32])
z = np.linspace(0.20, 0.245, 100)
ins.plot(z, np.tan(z), color="#2a5aa0"); ins.plot(z, z, color="#2a7a2a", ls="-.")
ins.plot([2 / 9, 2 / 9], [2 / 9, np.tan(2 / 9)], color="#b04040", lw=2)
ins.text(2 / 9 + 0.001, 0.2215, "gap 0.21°,\nnot a clean fraction", fontsize=8, color="#b04040")
ins.set_title("at two ninths", fontsize=8); ins.tick_params(labelsize=7)
for sp in ("top", "right"):
    ax.spines[sp].set_visible(False)
ax.set_title("value against log ruler: the same two readings as round 64, and no one reading gives both numbers", fontsize=11)
fig.tight_layout()
save_small(fig, here / "figures" / "log_ruler.png")
