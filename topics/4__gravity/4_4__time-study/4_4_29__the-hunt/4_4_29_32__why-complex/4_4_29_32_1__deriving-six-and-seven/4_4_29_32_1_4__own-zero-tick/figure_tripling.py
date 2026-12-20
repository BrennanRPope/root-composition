"""Round 44: the tripling ladder. Left: doubling twists by a half-turn (two slots, a sign), tripling by a third-turn
(three slots, omega). Second: rung 1, the three-part numbers land on the Eisenstein numbers: six units, the hexagon;
at the dial 1 - omega the operation keeps exactly the three values 0, -1, omega^2, a three-cycle. Third: rung 2, the
nine-part numbers' clock and shift; their 24 symmetries have the same count of orders as the 24 whole quaternion
turns (the tetrahedron's double cover). Right: rung 3, 3 x 3 tables of the doubled numbers: the symmetries that keep
the product (3, 8, 21, 52 = F4) and the determinant (8, 16, 35, 78 = E6)."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig, axs = plt.subplots(1, 4, figsize=(18, 4.8))
w = np.exp(2j * np.pi / 3)

ax = axs[0]
t = np.linspace(0, 2 * np.pi, 200)
for cx, n, col, lab in ((-1.3, 2, "#b04040", "doubling: half-turn\n(a, b), twist by -1"), (1.3, 3, "#2a6ab0", "tripling: third-turn\n(a, b, c), twist by ω")):
    ax.plot(cx + np.cos(t), np.sin(t), color="#bbb", lw=1)
    pts = [np.exp(2j * np.pi * k / n) for k in range(n)]
    for k, p in enumerate(pts):
        ax.plot(cx + p.real, p.imag, "o", color=col, ms=9)
        q = pts[(k + 1) % n]
        ax.annotate("", xy=(cx + q.real * 0.9, q.imag * 0.9), xytext=(cx + p.real * 0.9, p.imag * 0.9),
                    arrowprops=dict(arrowstyle="->", color=col, lw=1.4, connectionstyle="arc3,rad=0.35"))
    ax.text(cx, -1.45, lab, ha="center", va="top", fontsize=9, color=col)
ax.set_xlim(-2.6, 2.6); ax.set_ylim(-2.2, 1.4); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("the twist that builds the next level", fontsize=10)

ax = axs[1]
for a in range(-3, 4):
    for b in range(-3, 4):
        z = a + b * w
        if abs(z) < 2.6:
            ax.plot(z.real, z.imag, ".", color="#ccc", ms=5)
units = [np.exp(1j * np.pi * k / 3) for k in range(6)]
ax.fill([u.real for u in units], [u.imag for u in units], color="#2a6ab0", alpha=0.12)
ax.plot([u.real for u in units] + [1], [u.imag for u in units] + [0], color="#2a6ab0", lw=1.5, label="6 units: the hexagon")
cyc = [0, -1, w * w]
ax.plot([c.real for c in cyc], [c.imag for c in cyc], "o", color="#d07a10", ms=9, label="dial 1 − ω keeps 0, −1, ω²")
for p, q in ((0, -1), (-1, w * w), (w * w, 0)):
    ax.annotate("", xy=(q.real, q.imag), xytext=(p.real, p.imag), arrowprops=dict(arrowstyle="->", color="#d07a10", lw=1.4))
ax.set_aspect("equal"); ax.set_xlim(-2.4, 2.4); ax.set_ylim(-2.4, 2.4); ax.legend(fontsize=8, loc="lower right")
ax.set_title("rung 1: a + bj + cj², j³ = 1\nlands on the Eisenstein numbers", fontsize=10)

ax = axs[2]
orders = [1, 2, 3, 4, 6]; sl = [1, 1, 8, 6, 8]; hu = [1, 1, 8, 6, 8]
x = np.arange(5)
ax.bar(x - 0.2, sl, 0.4, color="#2a6ab0", label="24 symmetries of clock and shift")
ax.bar(x + 0.2, hu, 0.4, color="#2a9a5a", label="24 whole quaternion turns (tetrahedron)")
ax.set_xticks(x); ax.set_xticklabels([str(o) for o in orders]); ax.set_xlabel("steps to come back (order)")
ax.set_ylabel("how many"); ax.legend(fontsize=8, loc="upper left"); ax.set_ylim(0, 11)
ax.set_title("rung 2: clock Z and shift X, ZX = ω XZ\nsame symmetry as the tetrahedron", fontsize=10)

ax = axs[3]
rows = ["real", "complex", "quaternion", "octonion"]
der = [3, 8, 21, 52]; det = [8, 16, 35, 78]
y = np.arange(4)
ax.barh(y + 0.2, det, 0.4, color="#7a4ab0", label="keep the determinant")
ax.barh(y - 0.2, der, 0.4, color="#2a9a5a", label="keep the product")
for yy, v in zip(y, det):
    ax.text(v + 1, yy + 0.2, str(v) + (" = E6" if v == 78 else ""), va="center", fontsize=8)
for yy, v in zip(y, der):
    ax.text(v + 1, yy - 0.2, str(v) + (" = F4" if v == 52 else ""), va="center", fontsize=8)
ax.set_yticks(y); ax.set_yticklabels(["3×3 " + r for r in rows]); ax.set_xlim(0, 98)
ax.legend(fontsize=8, loc="lower right"); ax.set_xlabel("dimension of the symmetry")
ax.set_title("rung 3: 3 × 3 tables of the doubled numbers\nland on F4 and E6", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "tripling.png")
