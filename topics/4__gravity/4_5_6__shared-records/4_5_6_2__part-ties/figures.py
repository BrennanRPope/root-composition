"""4.5.6.2 figure: the clump, its predicted size, and where proportion ends (results.json; run checks.py first)."""
import json, os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
here = os.path.dirname(os.path.abspath(__file__)); r = json.load(open(os.path.join(here, "results.json")))
INK, GREY, BLUE, ORANGE, AQUA, RED = "#191919", "#666666", "#257de0", "#f47230", "#00b894", "#dc3c3d"
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.edgecolor": "#d9d9d9", "axes.labelcolor": GREY, "xtick.color": GREY, "ytick.color": GREY})
fig, (a, b, c) = plt.subplots(1, 3, figsize=(14.6, 4.7), gridspec_kw={"width_ratios": [1, 1, 1.05]})
x = np.linspace(-1, 1, 200)
a.fill_between(x, 0, (1 - x * x), color=AQUA, alpha=.2, lw=0); a.plot(x, 1 - x * x, color=AQUA, lw=2)
a.plot([-1.5, 1.5], [0, 0], color=INK, lw=1.2); a.plot([-1, -1], [-.08, .08], color=RED, lw=3); a.plot([1, 1], [-.08, .08], color=RED, lw=3)
g = np.linspace(-.38, .38, 200)
a.plot(g + .15, .62 + .22 * np.exp(-(g / .16) ** 2) * np.cos(40 * g), color=ORANGE, lw=2)
a.text(.1, .12, "a clump: a packet\nthat turns as it goes", ha="center", va="bottom", fontsize=10)
a.text(0, 1.04, "weight of a clump at each place:\nfull in the middle, none at the edges", ha="center", va="bottom", fontsize=10)
a.text(0, -.17, "the stretch we read", ha="center", va="top", color=RED, fontsize=10)
a.set_xlim(-1.5, 1.5); a.set_ylim(-.35, 1.4); a.axis("off"); a.set_title("The clump and where it counts", fontsize=12)
flat = [p for p in r["packets"] if p["t"] == 0]
b.plot([0, 24], [0, 24], color=GREY, lw=1.2, ls="--"); b.text(15.2, 17.6, "predicted,\nnothing fitted", color=GREY, ha="right", fontsize=10)
for L, m, col in ((40, "o", BLUE), (60, "s", ORANGE)):
    b.plot([p["predicted"] for p in flat if p["L"] == L], [p["slope"] for p in flat if p["L"] == L], m, color=col, ms=8, mec="white", mew=1.2, label=f"{L} cells")
b.set_xlabel("energy times place weight times a full turn"); b.set_ylabel("change in the tie, per share"); b.set_xlim(0, 24); b.set_ylim(0, 24)
b.legend(frameon=False, loc="lower right"); b.set_title("A trace of clump: in proportion", fontsize=12, loc="left")
s = np.array(r["shares"])
for p, col in ((flat[7], AQUA), (flat[9], BLUE)):
    c.semilogx(s, np.array(p["real"]) / s / p["slope"], color=col, lw=2, label=f"clump with slope {p['slope']:.0f}")
    if p["slope"] < 15: c.plot([np.exp(-p["slope"])], [np.interp(-p["slope"], np.log(s), np.array(p["real"]) / s / p["slope"])], "o", color=col, ms=9, mec="white")
c.axhline(1, color=GREY, lw=1.2, ls="--"); c.text(3e-5, .93, "dot: share e^(−slope), slope 11", color=GREY, va="top", fontsize=10)
c.set_xlabel("how much of the clump is there (its share)"); c.set_ylabel("change, as a part of proportion"); c.set_ylim(0, 1.08); c.set_xlim(1e-9, 1)
c.legend(frameon=False, loc="lower left"); c.set_title("A real clump: proportion ends", fontsize=12, loc="left")
for q in (b, c):
    q.grid(axis="y", color="#eeeeee"); q.set_axisbelow(True)
    for e in ("top", "right"): q.spines[e].set_visible(False)
os.makedirs(os.path.join(here, "figures"), exist_ok=True)
fig.tight_layout(); save_small(fig, os.path.join(here, "figures/pt1_part_ties.png"), dpi=125)
