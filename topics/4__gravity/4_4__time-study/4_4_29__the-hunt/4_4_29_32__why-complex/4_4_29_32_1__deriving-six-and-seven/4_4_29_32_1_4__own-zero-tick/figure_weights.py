"""Round 46: the weights of the clock and the shift. Left: the weights as a direction (cos theta on the shift, sin theta
on the clock); Koide's phase has cos 3phi = cos^3 theta + sin^3 theta, 15 deg at theta = 45 (equal weights), and the
leptons' 12.73 deg needs theta = 28.67 deg. Middle: the phase against the ratio of the weights, with the real ratios
the theory has produced marked; the curve tops out at 15 deg. Right: near the leptons' phase, all 605 weights tried
(ratios of the theory's numbers at the turns' angles); none in the band, the nearest 0.05 deg off."""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math, itertools

import sys, pathlib; sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
here = pathlib.Path(__file__).parent

def ph(r, a=0.0):
    return math.degrees(math.acos((1 + r ** 3 * math.cos(3 * a)) / (1 + r * r) ** 1.5)) / 3
TGT, R0 = 12.7328, 0.54680

fig, axs = plt.subplots(1, 3, figsize=(16, 4.8))
ax = axs[0]
th = np.linspace(0, math.pi / 2, 200)
ax.plot(np.cos(th), np.sin(th), color="#bbb")
for ang, col, lab in ((45, "#d07a10", "equal weights: 15°"), (math.degrees(math.atan(R0)), "#2a7a2a", "leptons: θ = 28.67°, 12.73°")):
    a = math.radians(ang)
    ax.annotate("", xy=(math.cos(a), math.sin(a)), xytext=(0, 0), arrowprops=dict(arrowstyle="->", color=col, lw=2))
    ax.text(math.cos(a) + 0.03, math.sin(a), lab, color=col, fontsize=9)
ax.set_xlabel("weight on the shift (cos θ)"); ax.set_ylabel("weight on the clock (sin θ)")
ax.set_xlim(0, 1.6); ax.set_ylim(0, 1.15); ax.set_aspect("equal")
ax.set_title("the weights as a direction:\ncos 3φ = cos³θ + sin³θ", fontsize=10)

ax = axs[1]
rs = np.exp(np.linspace(math.log(0.05), math.log(20), 400))
ax.semilogx(rs, [ph(r) for r in rs], color="#2a6ab0")
ax.axhline(TGT, color="#2a7a2a", lw=1.2, label="leptons' 12.73°")
named = {"1/3": 1 / 3, "1/2": 0.5, "2/3": 2 / 3, "1/√2": 1 / math.sqrt(2), "1/√3": 1 / math.sqrt(3), "√3−1": math.sqrt(3) - 1}
offs = {"1/3": (0, 0.6), "1/2": (-0.12, 0.0), "1/√3": (-0.14, 0.4), "2/3": (-0.2, 1.4), "1/√2": (-0.25, 2.4), "√3−1": (-0.3, 3.2)}
for k, r in named.items():
    ax.plot([r], [ph(r)], "o", color="#7a4ab0", ms=5)
    dx, dy = offs[k]
    ax.annotate(k, (r, ph(r)), (r * math.exp(dx * 3), ph(r) + dy), fontsize=7, ha="right",
                arrowprops=dict(arrowstyle="-", color="#999", lw=0.5))
ax.plot([R0, 1 / R0], [TGT, TGT], "x", color="#2a7a2a", ms=8, label="needed: 0.547 or 1.83")
ax.set_xlabel("clock weight / shift weight"); ax.set_ylabel("Koide's phase (degrees)"); ax.set_ylim(0, 19)
ax.legend(fontsize=8, loc="lower center")
ax.set_title("15° is the top; the theory's ratios miss the line", fontsize=10)

ax = axs[2]
base = [1, 2, 3, math.sqrt(2), math.sqrt(3), 3 - math.sqrt(3), 3 + math.sqrt(3), math.sqrt(3) - 1, math.sqrt(3) + 1, 4, 6]
vals = [ph(a / b, math.radians(g)) for a, b in itertools.product(base, repeat=2) for g in (0, 15, 30, 45, 60)]
near = [v for v in vals if abs(v - TGT) < 1.0]
ax.hist(near, bins=np.linspace(TGT - 1, TGT + 1, 81), color="#7a4ab0")
ax.axvspan(12.7323, 12.7333, color="#2a7a2a", alpha=0.5, label="leptons' band (0.001° wide)")
ax.set_xlabel("phase (degrees)"); ax.set_ylabel("weights tried"); ax.legend(fontsize=8)
ax.set_title("605 weights from the theory's numbers:\nnone in the band, nearest 0.05° off", fontsize=10)
fig.tight_layout()
save_small(fig, here / "figures" / "weights.png")
