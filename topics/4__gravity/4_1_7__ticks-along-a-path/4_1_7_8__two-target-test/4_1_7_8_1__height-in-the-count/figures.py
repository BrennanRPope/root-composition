"""Picture for 4.1.7.8.1 (height in the count). Run by hand: python3 figures.py (needs matplotlib)."""
import pathlib, sys, numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
HERE = pathlib.Path(__file__).parent / "figures"; HERE.mkdir(exist_ok=True)
from figure_save import save_small
ink, up, down, best = "#222222", "#2a6fbb", "#c8641e", "#2e8b57"
rate, distance, whole = 1.25, 3.0, 9.0          # rate up high, drawn far too big; light crosses one unit in one unit
t = np.linspace(0.2, whole - distance - 0.02, 400)
high = rate * t
low = np.sqrt((whole - t) ** 2 - distance ** 2)
total = high + low
k = total.argmax()
fig, (a, b) = plt.subplots(2, 1, figsize=(6.2, 7.8), gridspec_kw={"height_ratios": [1, 1.25]})
a.plot([0, 3], [2, 2], color=up, lw=5); a.plot([3, 4.6], [2, 0.3], color="#888888", lw=5); a.plot([4.6, 10], [0.3, 0.3], color=down, lw=5)
a.add_patch(plt.Circle((1.4, 2.27), 0.24, color=ink)); a.add_patch(plt.Circle((8.6, 0.57), 0.24, color=ink))
for i in range(3): a.plot([7.2 - .25 * i, 8.1 - .25 * i], [0.45 + .12 * i] * 2, color=ink, lw=1.4)
a.text(0, 2.95, "On the ledge, clocks run faster.\nWaiting here wins ticks.", color=up, fontsize=13, va="center")
a.text(4.9, 1.45, "Set off late and you must hurry.\nHurrying loses ticks.", color=down, fontsize=13, va="center")
a.set_xlim(-0.2, 10.4); a.set_ylim(-0.1, 3.5); a.set_aspect("equal"); a.axis("off")
a.set_title("When should the stone set off?", fontsize=17, color=ink, pad=12)
b.plot(t, total, color=ink, lw=3); b.plot(t[k], total[k], "o", color=best, ms=13)
b.annotate("the most ticks:\nwhat waiting wins is just\nwhat hurrying loses", (t[k], total[k]), (0.45, total[k] - 1.15), fontsize=13, color=best,
           arrowprops=dict(arrowstyle="-", color=best, lw=1.5), va="center")
b.set_xlabel("when it sets off: early on the left, late on the right", fontsize=13); b.set_ylabel("ticks counted on the whole trip", fontsize=13)
b.set_xticks([]); b.set_yticks([]); b.set_ylim(total.min() - .15, total[k] + .35)
for side in ("top", "right"): b.spines[side].set_visible(False)
fig.text(0.5, 0.012, "Same start, same end, same time to get there. Effects drawn far too big.", ha="center", fontsize=11, color="#555555")
fig.tight_layout(rect=(0, 0.035, 1, 1))
save_small(fig, HERE / "hc1_most_ticks.png", dpi=150)
