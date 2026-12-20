"""Round 27: tetrahedra rederived. Left: a cube split into the regular tetrahedron on its four even corners (green) and
four corners of octahedra at its odd corners (grey): tetrahedra and octahedra fill space. Middle: the tetrahedron's
threefold turn about (1, 1, 1), the theory's sixth-turn unit, sending the x axis to y, y to z and z to x. Right: the
held modes of a tetrahedral and an octahedral cell: each level drawn as a bar, its width the number of equal modes;
triplets of equal masses appear often, three different masses do not."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from mpl_toolkits.mplot3d.art3d import Poly3DCollection

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig = plt.figure(figsize=(14, 4.8))

ax = fig.add_subplot(1, 3, 1, projection="3d")
E = np.array([(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)], float)
faces = [[E[a], E[b], E[c]] for a, b, c in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))]
ax.add_collection3d(Poly3DCollection(faces, facecolor="#2a7a2a", alpha=0.45, edgecolor="#1d5a1d"))
for v in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]:
    v = np.array(v, float)
    nb = [E[k] for k in range(4) if np.abs(E[k] - v).sum() == 1]
    ax.add_collection3d(Poly3DCollection([[v, nb[0], nb[1]], [v, nb[0], nb[2]], [v, nb[1], nb[2]]],
                                         facecolor="#999999", alpha=0.25, edgecolor="#666666"))
ax.set_xlim(0, 1); ax.set_ylim(0, 1); ax.set_zlim(0, 1); ax.set_box_aspect((1, 1, 1))
ax.set_xticks([]); ax.set_yticks([]); ax.set_zticks([])
ax.set_title("A cube: one tetrahedron, four octahedron corners", fontsize=10)

ax = fig.add_subplot(1, 3, 2, projection="3d")
cols = ["#c0392b", "#2a7a2a", "#4a7bd0"]
for k, (v, lab) in enumerate(zip(np.eye(3), "xyz")):
    ax.quiver(0, 0, 0, *v, color=cols[k], lw=2); ax.text(*(1.1 * v), lab, color=cols[k])
ax.quiver(0, 0, 0, 1, 1, 1, color="#333333", lw=1, linestyle="dashed")
t = np.linspace(0, 2 * np.pi / 3, 40)
axis = np.ones(3) / np.sqrt(3); u = np.array([1, 0, 0]) - axis / np.sqrt(3); w = np.cross(axis, u)
arc = np.array([axis / np.sqrt(3) + np.cos(a) * u + np.sin(a) * w for a in t]) * 0.8
ax.plot(*arc.T, color="#8e44ad")
ax.set_xlim(0, 1.1); ax.set_ylim(0, 1.1); ax.set_zlim(0, 1.1); ax.set_box_aspect((1, 1, 1))
ax.set_xticks([]); ax.set_yticks([]); ax.set_zticks([])
ax.set_title("The sixth turn: a third of a turn about (1, 1, 1)", fontsize=10)

ax = fig.add_subplot(1, 3, 3)
for row, line in enumerate((here / "tetra_levels_output.txt").read_text().splitlines()[1::2]):
    for item in line.split("   "):
        x, k = item.strip().split(" x")
        ax.plot([row - 0.08 * int(k), row + 0.08 * int(k)], [float(x)] * 2,
                color={"1": "#888888", "2": "#4a7bd0", "3": "#c0392b"}[k], lw=2.5)
ax.set_xticks([0, 1]); ax.set_xticklabels(["tetrahedron", "octahedron"])
ax.set_xlim(-0.6, 1.6); ax.set_ylabel("rest rate over the lowest")
ax.plot([], [], color="#c0392b", lw=2.5, label="three equal modes")
ax.plot([], [], color="#4a7bd0", lw=2.5, label="two equal modes")
ax.plot([], [], color="#888888", lw=2.5, label="one mode")
ax.legend(fontsize=8, loc="upper left")
ax.set_title("Triplets of equal masses, not three masses", fontsize=10)

fig.tight_layout()
save_small(fig, here / "figures" / "tetrahedra.png")
