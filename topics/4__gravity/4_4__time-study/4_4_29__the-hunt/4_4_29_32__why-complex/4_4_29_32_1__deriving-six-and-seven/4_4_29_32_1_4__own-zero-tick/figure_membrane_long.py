"""Round 81, R1 to R3 larger and longer: the swing's energy, swing by swing, over the first two, for every box width,
read from membrane_long.json (written by membrane_long.py). Dotted lines at one quarter and one half, the tests'
thresholds."""
import json, sys, pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent
res = json.load(open(here / "membrane_long.json"))
titles = {"R1": "R1: one pattern a side", "R2": "R2: every pattern a side", "R3": "R3: every pattern, small boxes"}
fig, axes = plt.subplots(1, 3, figsize=(15, 4.4))
cmap = plt.get_cmap("viridis")
for ax, test in zip(axes, ("R1", "R2", "R3")):
    rs = [r for r in res if r["test"] == test]
    for i, r in enumerate(rs):
        sw = np.array(r["swings"])
        ax.plot(np.arange(1, len(sw) + 1), sw / sw[:2].mean(), "-", lw=0.9,
                color=cmap(i / max(1, len(rs) - 1) * 0.85), label="%d cells" % r["L"])
    ax.axhline(0.25, color="#888888", ls=":", lw=0.8); ax.axhline(0.5, color="#888888", ls=":", lw=0.8)
    ax.set_xscale("log"); ax.set_xlabel("swing"); ax.set_ylabel("swing energy over the first two")
    ax.set_title(titles[test]); ax.legend(fontsize=8)
fig.tight_layout()
save_small(fig, here / "figures" / "membrane_long.png", dpi=110)
