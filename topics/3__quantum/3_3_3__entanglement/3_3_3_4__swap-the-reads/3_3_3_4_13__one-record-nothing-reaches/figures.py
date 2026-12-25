"""3.3.3.4.13 figures: one record read at two far ends (or1); why no list of answers fixed beforehand fits it (or2)."""
import json, os, sys, pathlib
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
here = os.path.dirname(os.path.abspath(__file__)); os.makedirs(os.path.join(here, "figures"), exist_ok=True)
INK, GREY, LINE, BLUE, ORANGE, SOFT = "#191919", "#666666", "#c4c4c4", "#1f6fc4", "#d9620f", "#cfe0f5"
plt.rcParams.update({"font.size": 11.5, "text.color": INK})
arrow = json.load(open(os.path.join(here, "results.json")))["arrows"]
WORD = ("no", "yes")
def table(a, x, y, keep=None, side=1.0):
    """The record of the two ends at the plain settings. keep: the row or column a first reading has left."""
    for p in (0, 1):
        for q in (0, 1):
            live = arrow[f"00{p}{q}"] != 0; left = keep is None or (p if keep[0] == "row" else q) == keep[1]; cx, cy = x + q * side, y + (1 - p) * side
            a.add_patch(Rectangle((cx, cy), side, side, fc=(BLUE if keep else SOFT) if live and left else "white", ec=GREY, lw=1.2))
            if not live: a.text(cx + side / 2, cy + side / 2, "×", ha="center", va="center", fontsize=17, color=INK if left else LINE)
        a.text(x - .12, y + (1.5 - p) * side, WORD[p], ha="right", va="center", color=GREY); a.text(x + (p + .5) * side, y + 2 * side + .1, WORD[p], ha="center", va="bottom", color=GREY)
fig, a = plt.subplots(figsize=(13, 5.6))
a.plot([.2, 1.5], [0, 1.4], color=INK, lw=2); a.plot([2.8, 1.5], [0, 1.4], color=INK, lw=2); a.plot([1.5, 0], [1.4, 3.6], color=INK, lw=2); a.plot([1.5, 3], [1.4, 3.6], color=INK, lw=2)
a.plot(1.5, 1.4, "o", ms=20, color=INK); a.text(1.95, 1.4, "they meet once", va="center"); a.text(1.5, -.25, "two strands at rest", ha="center", va="top")
for x, w in ((0, "left end\nis read"), (3, "right end\nis read")): a.plot(x, 3.6, "s", ms=17, color=ORANGE); a.text(x, 3.95, w, ha="center", va="bottom")
a.text(1.5, 3.6, "no word goes across", ha="center", va="center", color=GREY)
a.text(7.0, 5.0, "the one record of both strands", ha="center", fontsize=12.5); table(a, 6, 1.4); a.text(5.25, 2.4, "left", rotation=90, ha="center", va="center", color=GREY); a.text(7, 3.85, "right", ha="center", color=GREY)
a.text(11.6, 5.0, "left wrote yes: this row remains", ha="center", fontsize=12.5); table(a, 10.6, 2.75, ("row", 1), .8); a.text(12.65, 3.15, "right can only\nwrite no", va="center")
a.text(11.6, 2.08, "right wrote yes: this column remains", ha="center", fontsize=12.5); table(a, 10.6, -.2, ("col", 1), .8); a.text(12.65, .6, "left can only\nwrite no", va="center")
for y in (3.5, .6): a.annotate("", (10.0, y), (8.35, 2.4), arrowprops=dict(arrowstyle="-|>", color=GREY, lw=1.6))
a.set_xlim(-.9, 14.6); a.set_ylim(-.8, 5.4); a.set_aspect("equal"); a.axis("off"); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/or1_one_record.png"), dpi=125)

fig, a = plt.subplots(figsize=(9.4, 7.6)); G = .5; pos = lambda s, p: 2 * s + p + G * s
for s in (0, 1):
    for t in (0, 1):
        for p in (0, 1):
            for q in (0, 1):
                x, y = pos(t, q), -pos(s, p); live = arrow[f"{s}{t}{p}{q}"] != 0
                a.add_patch(Rectangle((x, y), 1, 1, fc=SOFT if live else "white", ec=GREY, lw=1.2))
                if not live: a.text(x + .5, y + .5, "×", ha="center", va="center", fontsize=20)
for k in (0, 1):
    for p in (0, 1): a.text(pos(k, p) + .5, 1.12, WORD[p], ha="center", va="bottom", color=GREY); a.text(-.12, -pos(k, p) + .5, WORD[p], ha="right", va="center", color=GREY)
    w = ("as it stands", "turned")[k]; a.text(pos(k, 1), 1.55, f"right end, {w}", ha="center"); a.text(-.85, -pos(k, 0), f"left end,\n{w}", ha="center", va="center", rotation=90)
c = lambda s, p, t, q: (pos(t, q) + .5, -pos(s, p) + .5)
S, L, U, E = c(1, 1, 1, 1), c(1, 1, 0, 1), c(0, 1, 1, 1), c(0, 1, 0, 1)
for u, v in ((S, L), (S, U), (L, E), (U, E)):
    d = [(v[i] - u[i]) for i in (0, 1)]; n = (d[0] ** 2 + d[1] ** 2) ** .5; a.annotate("", (v[0] - .36 * d[0] / n, v[1] - .36 * d[1] / n), (u[0] + .33 * d[0] / n, u[1] + .33 * d[1] / n), arrowprops=dict(arrowstyle="-|>", color=ORANGE, lw=2.4))
for i, z in ((1, S), (2, L), (2, U)): a.plot(*z, "o", ms=23, color=ORANGE); a.text(*z, str(i), color="white", ha="center", va="center", fontsize=12)
a.plot(*E, "o", ms=31, mfc="none", mec=ORANGE, mew=2.4)
a.text(4.85, S[1], "1  yes and yes\n   can happen", va="center"); a.text(4.85, U[1], "2  so right's yes, turned,\n   means left's plain yes", va="center"); a.text(L[0], -3.75, "2  and left's yes, turned,\nmeans right's plain yes", ha="center", va="top"); a.text(4.85, -1.0, "but both plain yes\ncan't happen (×)", va="center", color=ORANGE)
a.set_xlim(-1.3, 7.7); a.set_ylim(-4.6, 2.0); a.set_aspect("equal"); a.axis("off"); fig.tight_layout(); save_small(fig, os.path.join(here, "figures/or2_no_list_fits.png"), dpi=120)
