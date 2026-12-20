"""Round 52: the generations on a sphere. Left: the arrow of the three square-root masses, scaled to length one, on
the unit sphere; Koide's 2/3 is the circle at 45 deg to the diagonal, and the leptons sit on it at phase 2/9 of a
radian; the quark triplets sit off it. Middle: the cone seen side-on: the staying part (along the diagonal) and the
moving part (across it) are equal on the 45 deg cone. Right: angle to the diagonal for the triplets and the theory's
tables; round 35's hop puts every phase on the cone, the floor stay only the 15 deg table."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

def unit(m):
    v = np.sqrt(np.asarray(m, float)); return v / np.linalg.norm(v)
def ang(v):
    v = np.asarray(v, float); return math.degrees(math.acos(v.sum() / (math.sqrt(3) * np.linalg.norm(v))))

fig = plt.figure(figsize=(17, 5))
ax = fig.add_subplot(1, 3, 1, projection="3d")
u, w = np.mgrid[0:np.pi / 2:30j, 0:np.pi / 2:30j]
ax.plot_wireframe(np.sin(u) * np.cos(w), np.sin(u) * np.sin(w), np.cos(u), color="#ddd", lw=0.4)
d = np.ones(3) / math.sqrt(3); e1 = np.array([1, -1, 0]) / math.sqrt(2); e2 = np.cross(d, e1)
t = np.linspace(0, 2 * np.pi, 300)
circ = np.array([math.cos(math.pi / 4) * d + math.sin(math.pi / 4) * (math.cos(s) * e1 + math.sin(s) * e2) for s in t])
mask = (circ >= -1e-9).all(axis=1)
ax.plot(*circ.T, color="#bde0bd", lw=1)
ax.plot(*circ[mask].T, ".", color="#2a7a2a", ms=1.5)
ax.plot([0, d[0] * 1.2], [0, d[1] * 1.2], [0, d[2] * 1.2], color="#888")
for name, m, col, mk in (("charged leptons", (0.511, 105.66, 1776.86), "#2a7a2a", "o"),
                         ("down-type quarks", (4.67, 93.4, 4180), "#7a4ab0", "s"), ("up-type quarks", (2.16, 1270, 172690), "#888", "^")):
    v = unit(m); ax.scatter(*v, color=col, s=50, marker=mk, label=name)
ax.set_xlabel("√m₁"); ax.set_ylabel("√m₂"); ax.set_zlabel("√m₃"); ax.view_init(35.26, 45); ax.legend(fontsize=7, loc="upper left")
ax.set_title("the square-root masses on the sphere:\nKoide's 2/3 is the circle 45° from the diagonal", fontsize=10)

ax = fig.add_subplot(1, 3, 2)
ax.plot([0, 1.2], [0, 0], color="#888"); ax.text(1.0, -0.08, "diagonal (staying)", fontsize=8)
for deg, col, lab in ((45, "#2a7a2a", "45°: moving = staying"), (35.26, "#bbb", "35.3°: round 34's meeting"), (54.74, "#bbb", "54.7°: one generation only")):
    a = math.radians(deg)
    ax.plot([0, math.cos(a)], [0, math.sin(a)], color=col, lw=2 if deg == 45 else 1)
    ax.text(math.cos(a) * 1.02, math.sin(a) * 1.02, lab, fontsize=8, color=col if deg == 45 else "#666")
a = math.radians(45)
ax.plot([math.cos(a), math.cos(a)], [0, math.sin(a)], color="#d07a10", ls=":"); ax.text(math.cos(a) + 0.02, 0.3, "moving part", color="#d07a10", fontsize=8)
ax.text(0.25, -0.08, "staying part", color="#2a6ab0", fontsize=8); ax.plot([0, math.cos(a)], [-0.02, -0.02], color="#2a6ab0", lw=3)
ax.set_xlim(-0.1, 1.6); ax.set_ylim(-0.2, 1.0); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("side-on: on the 45° cone the moving part\nis as large as the staying part", fontsize=10)

ax = fig.add_subplot(1, 3, 3)
items = [("charged leptons", ang(np.sqrt([0.511, 105.66, 1776.86])), "#2a7a2a"),
         ("down-type quarks (check)", ang(np.sqrt([4.67, 93.4, 4180])), "#7a4ab0"),
         ("up-type quarks (check)", ang(np.sqrt([2.16, 1270, 172690])), "#888"),
         ("round 35's hop, any phase", 45.0, "#2a6ab0"),
         ("round 45, floor stay, 15°", 45.0, "#2a6ab0"),
         ("floor stay at 2/9 rad", 46.18, "#d07a10"),
         ("round 34's meeting", 35.26, "#d07a10"),
         ("round 41's tick difference", 52.21, "#d07a10")]
y = np.arange(len(items))
ax.scatter([v for _, v, _ in items], y, c=[c for _, _, c in items], s=60)
ax.axvline(45, color="#2a7a2a", lw=1)
ax.set_yticks(y); ax.set_yticklabels([n for n, _, _ in items], fontsize=8); ax.invert_yaxis()
ax.set_xlabel("angle to the diagonal (degrees)"); ax.set_xlim(30, 56)
ax.set_title("who sits on the cone", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "sphere.png")
