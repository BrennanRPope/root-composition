"""3.3.3.4.10 figure: two nets of strands and meetings, with the pasts of two ends read off each."""
import os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from strands import past
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, LINE, BLUE, ORANGE, BOTH = "#191919", "#666666", "#c4c4c4", "#1f6fc4", "#d9620f", "#7a3fa0"
plt.rcParams.update({"font.size": 11, "text.color": INK})
fig, axes = plt.subplots(1, 2, figsize=(13, 5.3)); E, F = 1, 5
APART = [(0, 1), (5, 6), (2, 3), (1, 2), (4, 5), (3, 4), (2, 3)]; SHARED = [(3, 4), (5, 6), (2, 3), (1, 2), (4, 5), (3, 4), (2, 3)]
def colour(net, t, s):
    p, q = s in past(net[t:], E), s in past(net[t:], F); return BOTH if p and q else BLUE if p else ORANGE if q else LINE
for a, net, title, said in ((axes[0], APART, "No strand in both pasts", "so the two ends are independent"), (axes[1], SHARED, "One meeting lies in both pasts", "so the two ends can be tied")):
    n = len(net)
    for s in range(7):
        for t in range(n + 1): c = colour(net, t, s); a.plot([s, s], [t - .5, t + .5], color=c, lw=4 if c != LINE else 2, solid_capstyle="butt", zorder=1 if c == LINE else 2)
    for t, (i, j) in enumerate(net):
        cs = {colour(net, t, i), colour(net, t, j)}; c = next(iter(cs - {LINE}), LINE); a.plot([i, j], [t + .5, t + .5], color=c, lw=7, solid_capstyle="round", zorder=3)
    assert bool(past(net, E) & past(net, F)) == (net is SHARED)
    for s, c, w in ((E, BLUE, "end e"), (F, ORANGE, "end f")): a.plot([s], [n + .55], "o", ms=13, color=c, zorder=4); a.text(s, n + .95, w, ha="center", va="bottom", color=c)
    a.text(3, n + 2.0, title, ha="center", fontsize=13); a.text(3, -1.0, said, ha="center", va="top", fontsize=12); a.set_xlim(-.9, 6.6); a.set_ylim(-1.6, n + 2.5); a.axis("off")
axes[0].annotate("", (-.7, 6.5), (-.7, .2), arrowprops=dict(arrowstyle="-|>", color=GREY, lw=1.4)); axes[0].text(-.85, 3.3, "time", rotation=90, ha="right", va="center", color=GREY)
fig.tight_layout(w_pad=4); save_small(fig, os.path.join(here, "figures/ns1_pasts.png"), dpi=125)
