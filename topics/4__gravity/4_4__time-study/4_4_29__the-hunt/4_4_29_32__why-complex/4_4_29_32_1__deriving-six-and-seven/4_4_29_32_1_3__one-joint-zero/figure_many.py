"""Fourth figure for 4.4.29.32.1.3 (round 4): records of three cells.

Left: the eight products at the eight rows of unit cells (each cell 1 or i) give the eight unit records, so the eight
span all eight directions (Lean `three_span`). Right: two rows read by the eight products and by the one-turn triple
product a·b·c: (i, i, −1) and (1, 1, 1) get the same a·b·c but different records (`triple_loses`); flipping two cells,
(−i, −i, −1), gives the same record as (i, i, −1) (`three_flip`).
"""
import itertools
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def prods(*cells):
    out = np.array([1.0])
    for c in cells:
        out = np.concatenate([c.real * out, c.imag * out])  # same order as Lean `prods`
    return out


units = [(a, b, c) for c, b, a in itertools.product([1, 1j], repeat=3)]
M = np.array([prods(*u) for u in units])
name = {1: "1", 1j: "i"}
fig, ax = plt.subplots(1, 2, figsize=(13, 4.8), gridspec_kw={"width_ratios": [1, 1.4]})
ax[0].imshow(M, cmap="Blues", vmin=0, vmax=1.3)
cols = [f"{a}{b}{c}" for c in "xy" for b in "xy" for a in "xy"]
pn = [f"a{c[0]}b{c[1]}c{c[2]}".replace("x", "₁").replace("y", "₂") for c in cols]
ax[0].set_xticks(range(8), pn, fontsize=8, rotation=45)
ax[0].set_yticks(range(8), [f"({name[a]}, {name[b]}, {name[c]})" for a, b, c in units])
ax[0].set_title("Unit rows give the eight unit records")

rows = [("(i, i, −1)", (1j, 1j, -1)), ("(1, 1, 1)", (1, 1, 1)), ("(−i, −i, −1)", (-1j, -1j, -1))]
w = 0.27
for k, (lab, r) in enumerate(rows):
    v = list(prods(*r)) + [(r[0] * r[1] * r[2]).real]
    ax[1].bar(np.arange(9) + (k - 1) * w, v, w, label=lab)
ax[1].axvline(7.5, color="0.5", lw=1, ls="--")
ax[1].set_xticks(range(9), pn + ["a·b·c"], fontsize=8, rotation=45)
ax[1].axhline(0, color="0.7", lw=0.8)
ax[1].set_ylim(-1.4, 1.6)
ax[1].text(0.0, 1.25, "the eight tell (i, i, −1) from (1, 1, 1);\nflipping two cells changes nothing", fontsize=9)
ax[1].text(7.6, 1.25, "a·b·c: all\nthree equal 1", fontsize=9)
ax[1].legend(loc="lower left", fontsize=9)
ax[1].set_title("Three rows read by the eight products and by a·b·c")
fig.suptitle("Records of three cells: the eight products keep what every adding reading can tell", fontsize=13)
fig.tight_layout(rect=[0, 0, 1, 0.93])
fig.savefig("figures/many.png", dpi=110, bbox_inches="tight")
print("wrote figures/many.png")
