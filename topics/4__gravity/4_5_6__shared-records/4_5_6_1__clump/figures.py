"""4.5.6.1 figure: where a clump sits, and what the two readings make of it (results.json; run checks.py first)."""
import json, os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Polygon
here = os.path.dirname(os.path.abspath(__file__)); r = json.load(open(os.path.join(here, "results.json")))
INK, GREY, BLUE, ORANGE, AQUA, RED = "#191919", "#666666", "#257de0", "#f47230", "#00b894", "#dc3c3d"
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.edgecolor": "#d9d9d9", "axes.labelcolor": GREY, "xtick.color": GREY, "ytick.color": GREY})
fig, (a, b) = plt.subplots(1, 2, figsize=(12.6, 4.8), gridspec_kw={"width_ratios": [1.1, 1]})
a.add_patch(Polygon([(0, 0), (-30, -30), (30, -30)], fc=AQUA, alpha=.18, ec="none"))
a.plot([-30, 0, 30], [30, 0, 30], color=RED, lw=2.2, ls="--")
for x, y, s, dx in ((-5, 20, "inside: neither\nreading sees it", 0), (-23, 14, "on the light path:\ncounting sees it,\nties at most barely", 0), (-6, -19, "in the shared past:\nonly counting sees it", 0)):
    a.add_patch(Rectangle((x, y), 10, 4.5, fc="#fbb315", ec=INK, lw=1))
a.text(0, 27, "inside:\nneither sees it", ha="center", va="bottom", fontsize=10)
a.text(-25, 13, "on the light path:\ncounting sees it,\nties hardly do", ha="right", va="center", fontsize=10)
a.text(6, -16.5, "in the shared past:\nonly counting sees it", ha="left", va="center", fontsize=10)
a.text(-30, 31.5, "place 1", ha="center"); a.text(30, 31.5, "place 2", ha="center"); a.text(0, -28, "the past both share", ha="center", color=GREY, fontsize=10)
a.set_xlim(-52, 40); a.set_ylim(-31, 37); a.axis("off"); a.set_title("Where the clump of extra meetings sits", fontsize=12)
f = r["flat"]
b.plot([x[0] for x in f], [x[2] for x in f], "o", color=BLUE, ms=8, mec="white", mew=1.2, label="counting")
b.plot([x[0] for x in f], [x[1] for x in f], "s", color=RED, ms=8, mec="white", mew=1.2, label="ties")
b.set_xlabel("extra meetings in the clump (flat space)"); b.set_ylabel("change in the reading"); b.set_ylim(-15, 300)
for s in ("top", "right"): b.spines[s].set_visible(False)
b.grid(axis="y", color="#eeeeee"); b.set_axisbelow(True); b.legend(frameon=False, loc="upper left"); b.set_title("Counting moves, ties don't", fontsize=12, loc="left")
fig.tight_layout(); save_small(fig, os.path.join(here, "figures/cl1_clump.png"), dpi=130)
