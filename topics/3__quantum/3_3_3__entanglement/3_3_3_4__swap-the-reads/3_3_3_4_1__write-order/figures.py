"""3.3.3.4.1 figure: the order the log already has, how often it can't decide, and what must stay unread (run checks.py first)."""
import json, os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from write_order import golden, golden_count, light
here = os.path.dirname(os.path.abspath(__file__)); r = json.load(open(os.path.join(here, "results.json")))
INK, GREY, BLUE, ORANGE, AQUA, RED = "#191919", "#666666", "#257de0", "#f47230", "#00b894", "#dc3c3d"
plt.rcParams.update({"font.size": 11, "text.color": INK, "axes.edgecolor": "#d9d9d9", "axes.labelcolor": GREY, "xtick.color": GREY, "ytick.color": GREY})
fig, (a, b, c) = plt.subplots(1, 3, figsize=(14.6, 5), gridspec_kw={"width_ratios": [1.25, 1, .8]})
G = golden(60, 60); u, v = light(G); t, x = (u + v) / 2, (u - v) / 2; ok = t < 22; G, t, x = G[ok], t[ok], x[ok]
a.scatter(x, t, s=9, color="#9db8d6", lw=0)
X = np.linspace(-21, 21, 300)
for n in (10, 40, 90, 160):
    T = np.sqrt(X ** 2 + n * 5 ** .5); k = T < 22; a.plot(X[k], T[k], color=AQUA, lw=1.8)
    a.text(0, np.sqrt(n * 5 ** .5) + .35, f"{n} events behind", ha="center", color=INK, fontsize=9, bbox=dict(fc="white", ec="none", pad=.6, alpha=.85))
a.plot([-22, 0, 22], [22, 0, 22], color=GREY, lw=1, ls="--")
c_ = np.array([golden_count(p) for p in G])
for name, X0, T0, dx in (("A", -7, 13, -1.1), ("B", 9, 18.4, 1.1)):
    i = np.argmin((x - X0) ** 2 + (t - T0) ** 2); a.plot(x[i], t[i], "o", color=ORANGE, ms=10, mec="white")
    a.text(x[i] + dx, t[i], f"{name}: {c_[i]}", ha="right" if dx < 0 else "left", va="center", fontsize=12, bbox=dict(fc="white", ec="none", pad=.6, alpha=.85))
a.text(0, -1.1, "the beginning", ha="center", va="top", color=GREY); a.set_xlim(-22, 22); a.set_ylim(-3, 22.5); a.axis("off")
a.set_title("How much is behind each event: A is written first", fontsize=12)
for k, col, m, name in (("golden", BLUE, "o", "golden grid"), ("scatter", AQUA, "s", "scattered"), ("clump", ORANGE, "^", "scattered, with a clump")):
    q = [z for z in r["rows"] if z["kind"] == k]; b.loglog([z["N"] for z in q], [100 * z["ties"] for z in q], m + "-", color=col, ms=7, mec="white", lw=1.6, label=name)
b.set_xlabel("events in the log"); b.set_ylabel("far-apart pairs left undecided (%)"); b.legend(frameon=False, fontsize=10); b.set_title("It decides nearly every pair", fontsize=12, loc="left")
b.set_yticks([.1, .3, 1, 3], ["0.1", "0.3", "1", "3"]); b.set_xticks([300, 1000, 4000], ["300", "1000", "4000"]); b.minorticks_off()
c.bar([0, 1], r["signal"], color=[RED, BLUE], width=.5); c.set_xticks([0, 1], ["the coin:\nup or down", "the rest:\nno signal, but it\nsorts runs into\nscores of 4 and 2"]); c.set_ylim(0, .85)
for i, z in enumerate(r["signal"]): c.text(i, z + .015, f"{z:.2f}" if z else "none", ha="center", va="bottom", fontsize=12)
c.set_ylabel("signal to B if this part were read"); c.set_title("What must stay unread", fontsize=12, loc="left")
for q in (b, c):
    q.grid(axis="y", color="#eeeeee"); q.set_axisbelow(True)
    for e in ("top", "right"): q.spines[e].set_visible(False)
os.makedirs(os.path.join(here, "figures"), exist_ok=True); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/wo1_write_order.png"), dpi=125)
