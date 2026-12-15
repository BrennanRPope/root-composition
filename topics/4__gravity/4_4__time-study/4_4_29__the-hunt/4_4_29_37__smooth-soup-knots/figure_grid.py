"""4.4.29.37 as a grid limit (Dec 15, 2026) -> figures/fig5_grid.png. Reads the runs_*.txt logs in this folder."""
import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

BLUE, ORANGE, AQUA, GRAY, INK = "#257de0", "#f47230", "#00b894", "#9c9c9c", "#191919"
plt.rcParams.update({"font.size": 10, "axes.edgecolor": GRAY, "axes.labelcolor": INK, "xtick.color": "#666666",
                     "ytick.color": "#666666", "axes.spines.top": False, "axes.spines.right": False, "lines.linewidth": 2})

def log(tag):
    rows = [[float(x) for x in l.split() if x != "Q"] for l in open(f"runs_{tag}.txt") if l[:1].isdigit()]
    return np.array(rows)  # step E E2 E4 core rms min_n3 Q seconds

ON = [("40_0.2_1.0_1.6", 0.2), ("50_0.16_1.0_1.6", 0.16), ("60_0.1333_1.0_1.6", 0.1333),
      ("80_0.1_1.0_1.6", 0.1), ("100_0.08_1.0_1.6", 0.08)]
OFF = [("40_0.2_0.0_1.6", 0.2, ORANGE), ("60_0.1333_0.0_1.6", 0.1333, "#c4501a"), ("80_0.1_0.0_1.6", 0.1, "#8a3510")]
fin = [(h, log(t)[-1]) for t, h in ON]
h = np.array([a for a, _ in fin]); core = np.array([r[4] for _, r in fin]); E = np.array([r[1] for _, r in fin])

fig, ax = plt.subplots(1, 3, figsize=(12, 3.6))
ax[0].plot(h, core, "o-", color=BLUE)
ax[0].set_ylim(0, 1.6); ax[0].invert_xaxis()
ax[0].set_xlabel("grid spacing h"); ax[0].set_ylabel("core radius")
ax[0].set_title("With the twist cost: one size\nat every spacing", fontsize=10)
ax[1].plot(h ** 2, E, "o-", color=AQUA)
ax[1].set_xlabel("grid spacing squared, h²"); ax[1].set_ylabel("energy")
ax[1].set_title("Its energy settles as h² → 0", fontsize=10)
for t, hh, c in OFF:
    L = log(t); ax[2].plot(L[:, 0], L[:, 4], color=c, label=f"h = {hh:g}")
ax[2].set_xlabel("relaxation step"); ax[2].set_ylabel("core radius")
ax[2].set_title("Without it: shrinks to the grain\non every grid", fontsize=10); ax[2].legend(frameon=False, fontsize=8)
fig.tight_layout(); fig.savefig("figures/fig5_grid.png", dpi=110)
print("wrote figures/fig5_grid.png")
