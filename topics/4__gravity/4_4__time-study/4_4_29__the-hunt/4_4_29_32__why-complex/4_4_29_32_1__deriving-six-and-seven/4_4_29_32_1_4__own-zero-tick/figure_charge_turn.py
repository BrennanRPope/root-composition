"""Round 66: charge as the colour centre's turn. Left: round the circle the centre's turn takes three places, and
each holds charges a whole unit apart (0 with -1, -1/3 with +2/3). Right: up the helix, one smallest third-turn per
filled slot, the four fillings sit at 0, one, two and three thirds, and the full filling is one whole turn."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

fig = plt.figure(figsize=(12, 5))
a1 = fig.add_subplot(1, 2, 1)
t = np.linspace(0, 2 * np.pi, 200)
a1.plot(np.cos(t), np.sin(t), color="#999")
labels = ["0 and −1\n(neutrino, electron)", "−1/3 and +2/3\n(down, up)", "−2/3 and +1/3"]
for k in range(3):
    ang = np.pi / 2 - 2 * np.pi * k / 3
    a1.plot(np.cos(ang), np.sin(ang), "o", ms=11, color=["#2a7a2a", "#d07a10", "#b04040"][k])
    a1.text(1.35 * np.cos(ang), 1.35 * np.sin(ang), "%d third%s\n%s" % (k, "" if k == 1 else "s", labels[k]),
            ha="center", va="center", fontsize=9)
a1.set_xlim(-2, 2); a1.set_ylim(-1.9, 1.9); a1.set_aspect("equal"); a1.axis("off")
a1.set_title("round the circle: charge up to whole units", fontsize=11)

a2 = fig.add_subplot(1, 2, 2, projection="3d")
s = np.linspace(0, 1, 300)
a2.plot(np.cos(2 * np.pi * s + np.pi / 2), np.sin(2 * np.pi * s + np.pi / 2), s, color="#2a5aa0")
names = ["empty, 0", "one slot, −1/3", "two slots, −2/3", "full, −1"]
for j in range(4):
    z = j / 3
    a2.scatter(np.cos(2 * np.pi * z + np.pi / 2), np.sin(2 * np.pi * z + np.pi / 2), z, s=50,
               color=["#2a7a2a", "#d07a10", "#b04040", "#2a7a2a"][j])
    a2.text(np.cos(2 * np.pi * z + np.pi / 2) * 1.15, np.sin(2 * np.pi * z + np.pi / 2) * 1.15, z, names[j], fontsize=9)
a2.view_init(elev=8, azim=-75); a2.set_zlabel("turns up the helix"); a2.set_xticks([]); a2.set_yticks([]); a2.set_zticks([0, 1 / 3, 2 / 3, 1])
a2.set_zticklabels(["0", "1/3", "2/3", "1"])
a2.set_title("up the helix: one third per filled slot,\nthe full filling one whole turn", fontsize=11)
fig.suptitle("charge as the centre's turn: the circle adds up to whole units, the helix adds outright", fontsize=12)
fig.tight_layout()
save_small(fig, here / "figures" / "charge_turn.png")
