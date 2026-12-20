"""Round 45: the three generations as the three slots of the nine-part numbers. Left: the shift X moves each
generation to the next round the ring; the clock Z turns generation n by n third-turns. Second: the table built from
both and their undos, X + X^2 + Z + Z^2, whole numbers, kept by the Fourier turn that swaps clock and shift. Third:
Koide's phase against the weight on the clock: 15 deg at weight 1, the one weight the Fourier turn keeps; the leptons'
12.73 deg would need weight 0.547. Right: masses with the least stay that keeps them all >= 0 (stay 2), against the
charged leptons."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

w = np.exp(2j * np.pi / 3)
Z = np.diag([1, w, w * w]); X = np.roll(np.eye(3), 1, axis=0)
def phase(H):
    e = np.linalg.eigvalsh(H); e = e - e.mean(); b2 = (e ** 2).sum() / 6
    return math.degrees(math.acos(max(-1, min(1, np.prod(e) / (2 * b2 ** 1.5))))) / 3

fig, axs = plt.subplots(1, 4, figsize=(18, 4.6))
ax = axs[0]
names = ["generation 0", "generation 1", "generation 2"]
pos = [np.exp(1j * (np.pi / 2 + 2 * np.pi * k / 3)) for k in range(3)]
for k, p in enumerate(pos):
    ax.plot(p.real, p.imag, "o", color="#2a6ab0", ms=22)
    ax.text(p.real, p.imag - 0.32 if k else p.imag + 0.3, names[k], ha="center", fontsize=9)
    a = np.angle(w ** k)
    ax.annotate("", xy=(p.real + 0.22 * math.cos(a), p.imag + 0.22 * math.sin(a)), xytext=(p.real, p.imag),
                arrowprops=dict(arrowstyle="->", color="#d07a10", lw=2))
    q = pos[(k + 1) % 3]
    ax.annotate("", xy=(0.78 * q.real, 0.78 * q.imag), xytext=(0.78 * p.real, 0.78 * p.imag),
                arrowprops=dict(arrowstyle="->", color="#2a9a5a", lw=1.5, connectionstyle="arc3,rad=-0.25"))
ax.text(0, -1.45, "shift X moves each generation to the next (green)", ha="center", color="#2a9a5a", fontsize=9)
ax.text(0, -1.75, "clock Z turns generation n by n thirds (orange)", ha="center", color="#d07a10", fontsize=9)
ax.set_xlim(-1.7, 1.7); ax.set_ylim(-1.95, 1.6); ax.set_aspect("equal"); ax.axis("off")
ax.set_title("three generations as three slots", fontsize=10)

ax = axs[1]
T = np.array([[2, 1, 1], [1, -1, 1], [1, 1, -1]])
ax.imshow(T, cmap="RdBu_r", vmin=-3, vmax=3)
for i in range(3):
    for j in range(3):
        ax.text(j, i, str(T[i, j]), ha="center", va="center", fontsize=14)
ax.set_xticks(range(3)); ax.set_yticks(range(3))
ax.set_title("X + X² + Z + Z²: the generators and their undos\nkept by the Fourier turn (swaps clock and shift)", fontsize=10)

ax = axs[2]
ts = np.exp(np.linspace(math.log(0.05), math.log(20), 400))
ax.semilogx(ts, [phase(X + X @ X + t * (Z + Z @ Z)) for t in ts], color="#2a6ab0")
ax.axhline(15, color="#888", ls=":", lw=1); ax.axhline(12.7328, color="#2a7a2a", lw=1.2, label="leptons' phase 12.73°")
ax.plot([1], [15], "o", color="#d07a10", ms=8, label="weight 1 (Fourier-kept): 15°")
ax.plot([0.5468, 1 / 0.5468], [12.7328, 12.7328], "x", color="#2a7a2a", ms=8, label="weight 0.547 or 1.83 (tuned)")
ax.set_xlabel("weight on the clock (weight 1 on the shift)"); ax.set_ylabel("Koide's phase (degrees)")
ax.legend(fontsize=8, loc="lower center"); ax.set_ylim(0, 17)
ax.set_title("the phase depends on the weight;\nonly weight 1 is kept by the Fourier turn", fontsize=10)

ax = axs[3]
lv = np.sort(np.linalg.eigvalsh(T.astype(float))) + 2
m = lv ** 2; m = m / m[1]
lep = np.array([0.51099895, 105.6583755, 1776.86]); lep = lep / lep[1]
x = np.arange(3)
ax.bar(x - 0.2, np.maximum(m, 1e-4), 0.4, color="#2a6ab0", label="slot table, stay 2 (electron at 0)")
ax.bar(x + 0.2, lep, 0.4, color="#2a7a2a", label="charged leptons")
ax.set_yscale("log"); ax.set_xticks(x); ax.set_xticklabels(["lightest", "middle", "heaviest"])
ax.set_ylabel("mass / middle mass"); ax.legend(fontsize=8, loc="upper left"); ax.set_ylim(1e-4, 200)
ax.text(-0.2, 1.5e-4, "0", ha="center", fontsize=9)
ax.text(2 - 0.2, m[2] * 1.15, "13.9", ha="center", fontsize=8); ax.text(2 + 0.2, lep[2] * 1.15, "16.8", ha="center", fontsize=8)
ax.set_title("masses: round 35's table, now derived;\nstill 15°, not the leptons' 12.73°", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "slots.png")
