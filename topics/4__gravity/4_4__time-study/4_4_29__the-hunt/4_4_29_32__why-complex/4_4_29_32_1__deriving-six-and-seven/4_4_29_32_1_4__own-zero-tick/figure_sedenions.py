"""Round 36: the sedenion level. Left: doubling makes each octonion direction e_i a plane with its partner e_i e8;
the sedenions' three-fold symmetry turns that plane by a third of a turn, so it carries three copies of e_i at 120
degrees, the hexagon's directions, and three directions in a plane span only two. Middle: the exact counts: 14 small
symmetries (the octonions' own, nothing new) and 6 whole symmetries of the planes (a three-fold turn and its mirrors).
Right: masses that can differ on colour's triplets and their partners: two independent copies allow at most 2 (from 4
mass maps with colour alone, 2 once the three-fold turn is kept), and 1 once the mirrors are kept too; three
generations need 3."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

out = open(here / "sedenions_output.txt").read().splitlines()
small = int(out[0].split("at most")[1].split()[0])
whole = int(out[1].rsplit(":", 1)[1])
mass = [int(l.split("mass maps:")[1].split()[0]) for l in out if "mass maps:" in l]

fig, axes = plt.subplots(1, 3, figsize=(14, 4.6))
ax = axes[0]
ax.set_aspect("equal")
hexa = np.array([[np.cos(t), np.sin(t)] for t in np.arange(7) * np.pi / 3])
ax.plot(hexa[:, 0], hexa[:, 1], color="#ddd")
cols = ["#4a7bd0", "#2a7a2a", "#d08a2a"]
for k in range(3):
    t = k * 2 * np.pi / 3
    ax.annotate("", xy=(np.cos(t), np.sin(t)), xytext=(0, 0), arrowprops=dict(arrowstyle="->", lw=2, color=cols[k]))
    ax.text(1.18 * np.cos(t), 1.18 * np.sin(t), "copy %d" % (k + 1), ha="center", va="center", fontsize=9, color=cols[k])
ax.text(0.05, -1.35, "axes: e_i (across), e_i e8 (up)", ha="center", fontsize=8)
ax.set_xlim(-1.6, 1.6); ax.set_ylim(-1.5, 1.5); ax.axis("off")
ax.set_title("A third of a turn in each plane: three copies,\nbut only two independent directions", fontsize=10)

ax = axes[1]
ax.bar([0, 1], [small, whole], color=["#888", "#c0392b"])
for x, v in enumerate([small, whole]):
    ax.text(x, v + 0.3, str(v), ha="center")
ax.set_xticks([0, 1]); ax.set_xticklabels(["small symmetries\n(same as octonions)", "whole symmetries\nof the planes"], fontsize=8)
ax.set_title("Nothing new to colour; a finite three-fold\nturn with mirrors (needs √3)", fontsize=10)

ax = axes[2]
distinct = [2, 2, 1]   # two independent copies give at most two masses; with the mirrors, one
ax.bar(range(3), distinct, color=["#888", "#d08a2a", "#2a7a2a"])
ax.axhline(3, color="k", ls=":", lw=0.8)
ax.text(2.4, 3.08, "three generations need 3", ha="right", fontsize=8)
for x, (v, m) in enumerate(zip(distinct, mass)):
    ax.text(x, v + 0.08, "%d (from %d mass maps)" % (v, m), ha="center", fontsize=8)
ax.set_xticks(range(3)); ax.set_xticklabels(["colour", "+ three-fold\nturn", "+ mirrors"], fontsize=8)
ax.set_ylim(0, 4.6); ax.set_ylabel("masses that can differ")
ax.set_title("Masses allowed on the triplets:\nat most two, one once the mirrors hold", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "sedenions.png")
