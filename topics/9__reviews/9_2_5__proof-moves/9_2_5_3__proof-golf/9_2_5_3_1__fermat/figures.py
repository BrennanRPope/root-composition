"""Pictures for 9.2.5.3.1, proof golf hole two: Fermat's little theorem. Run: python3 figures.py (needs matplotlib
and numpy).

fermat_helix.png
  Left: the 5-cube's layers 1, 5, 10, 10, 5, 1 (corners with k switches on). The climb of x five times on dial 1 has
  stretch (1 + x)^5, which is the sum of these corner pieces. Every middle layer is a multiple of 5, so mod 5 only the
  two end corners are left: (1 + x)^5 is 1 + x^5 there, and the climb lands on the plain power.
  Right: the helix lift with 5 steps a turn: the number n sits at turn angle n/5 of a full turn (its remainder mod 5)
  and height ln n. Fermat's little theorem says a^5 has the same remainder as a, so on this helix the 5th power is a
  pure climb (height times 5) with no turning: every a^5 sits straight above a.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)
GOLD, RED, GREEN, GREY, BLUE = "#c99a06", "#c0392b", "#1e8449", "#9aa0a6", "#2e86c1"
P = 5

fig = plt.figure(figsize=(14, 6.4))

# Left: the cube's layers
ax = fig.add_axes([0.05, 0.12, 0.30, 0.72])
layers = [comb(P, k) for k in range(P + 1)]
cols = [GREEN if k in (0, P) else GREY for k in range(P + 1)]
ax.bar(range(P + 1), layers, color=cols, edgecolor="#333", width=0.7)
for k, v in enumerate(layers):
    ax.text(k, v + 0.25, str(v), ha="center", fontsize=12, weight="bold" if k in (0, P) else None)
    if 0 < k < P:
        ax.text(k, v / 2, f"{v // P}·5", ha="center", va="center", fontsize=10, color="white")
ax.set_xticks(range(P + 1))
ax.set_xticklabels(["1", "x", "x²", "x³", "x⁴", "x⁵"])
ax.set_ylim(0, 12.5)
ax.set_yticks([])
for s in ("top", "right", "left"):
    ax.spines[s].set_visible(False)
ax.set_title("1. Climb x five times: stretch (1 + x)⁵\nthe middle layers are all multiples of 5", fontsize=11.5)
fig.text(0.20, 0.035, "mod 5 only the two ends are left:  (1 + x)⁵ ≡ 1 + x⁵", ha="center", fontsize=11.5, color=GREEN)

# Right: the helix, angle = n mod 5, height = ln n
ax3 = fig.add_axes([0.36, -0.02, 0.64, 1.0], projection="3d")
R = 1.0
ang = lambda n: 2 * np.pi * (np.asarray(n) % P) / P + np.pi / 2
t = np.linspace(1, 40, 2000)
ax3.plot(R * np.cos(2 * np.pi * t / P + np.pi / 2), R * np.sin(2 * np.pi * t / P + np.pi / 2), np.log(t),
         color=GREY, lw=0.8, alpha=0.7)
for r in range(P):
    a0 = 2 * np.pi * r / P + np.pi / 2
    ax3.plot([R * np.cos(a0)] * 2, [R * np.sin(a0)] * 2, [0, 10.6], color=GREY, lw=0.6, ls=":")
    ax3.text(1.28 * R * np.cos(a0), 1.28 * R * np.sin(a0), -0.6, f"remainder {r}", fontsize=8.5, ha="center",
             color="#555")
palette = [BLUE, GOLD, RED, GREEN]
for i, a in enumerate([2, 3, 4, 6]):
    c = palette[i]
    x0, y0 = R * np.cos(ang(a)), R * np.sin(ang(a))
    ax3.scatter([x0], [y0], [np.log(a)], color=c, s=40, depthshade=False)
    ax3.scatter([x0], [y0], [np.log(a ** P)], color=c, s=70, marker="*", depthshade=False)
    ax3.plot([x0, x0], [y0, y0], [np.log(a), np.log(a ** P)], color=c, lw=2.2)
    ax3.text(x0 + 0.08, y0, np.log(a) - 0.15, f"{a}", fontsize=10, color=c)
    ax3.text(x0 + 0.08, y0, np.log(a ** P) + 0.15, f"{a}⁵ = {a ** P}", fontsize=10, color=c)
ax3.text2D(0.5, 0.93, "2. On the 5-step helix (height ln n), the 5th power climbs straight up: no turn",
           transform=ax3.transAxes, ha="center", fontsize=11.5)
ax3.set_box_aspect((1, 1, 1.5), zoom=1.05)
ax3.set_xlim(-1.3, 1.3); ax3.set_ylim(-1.3, 1.3); ax3.set_zlim(-0.6, 10.6)
ax3.view_init(elev=16, azim=-62)
ax3.set_axis_off()
fig.savefig(OUT / "fermat_helix.png", dpi=150)
plt.close(fig)
print("wrote fermat_helix.png")
