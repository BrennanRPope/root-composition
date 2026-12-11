"""Pictures for 9.2.5.3, proof golf. Run: python3 figures.py (needs matplotlib and numpy).

helix_path.png: the proof that there are infinitely many primes, as a path on the helix, for the small case
1 ∘ 2 ∘ 3 ∘ 4 on dial 1 (element 119, stretch 120 = 5!).
  Left: the climb. In the helix lift a step with slope m climbs ln m and turns 0 when m > 0, so composing the links
  1, 2, 3, 4 (slopes 2, 3, 4, 5) climbs straight up to ln 120. The element sits one step below its stretch (m = 1 + a).
  Right: the wind. Each helix carries the numbers with m steps per turn, so the multiples of m line up on one seam
  (drawn at the front). 120 is on the seam of every link's helix (m = 2, 3, 4, 5); 119 sits one notch behind it, never
  on it. Its prime factor 7 is not a link: on the 7-step helix, 119 is on the seam.
moves_chain.png: the chain of moves the Lean proof uses, with the lines each costs, beside the plain proof's.
"""
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE / "figures"
OUT.mkdir(exist_ok=True)

GOLD, RED, GREEN, GREY = "#c99a06", "#c0392b", "#1e8449", "#9aa0a6"

# ---------------------------------------------------------------- helix_path.png
fig = plt.figure(figsize=(15, 6.6))

# Left: the climb, height = ln(stretch)
ax = fig.add_axes([0.04, 0.10, 0.22, 0.78])
stretches = [1, 2, 6, 24, 120]
h = np.log(stretches)
t = np.linspace(0, h[-1], 400)
ax.plot(0.35 * np.cos(9 * t), t, color=GREY, lw=0.6, alpha=0.5)      # the helix, for scale
ax.plot([0.35] * len(h), h, color=GOLD, lw=3, zorder=3)              # the path climbs the seam: no turning
ax.scatter([0.35] * len(h), h, color=GOLD, s=50, zorder=4)
for i in range(1, len(h)):
    ax.annotate(f"link {i}: slope {i + 1}\nclimbs ln {i + 1}", ((0.35), (h[i - 1] + h[i]) / 2), xytext=(0.62, (h[i - 1] + h[i]) / 2),
                fontsize=8.5, va="center", arrowprops=dict(arrowstyle="-", color=GREY, lw=0.6))
for s, hh in zip(stretches, h):
    ax.text(0.05, hh, f"{s}", fontsize=9, ha="right", va="center")
ax.scatter([0.18], [np.log(119)], color=RED, s=55, zorder=5)
ax.annotate("element 119:\none step below\nits stretch 120", (0.18, np.log(119)), xytext=(-0.9, np.log(119) - 0.9),
            fontsize=9, color=RED, arrowprops=dict(arrowstyle="->", color=RED))
ax.set_xlim(-1.05, 1.6); ax.set_ylim(-0.3, 5.4); ax.axis("off")
ax.set_title("1. Climb (fold, stretch)\n1 ∘ 2 ∘ 3 ∘ 4 on dial 1: slopes multiply\nheight = ln(stretch), no turning", fontsize=10)

# Right: the wind, one helix per number of steps per turn
ax3 = fig.add_axes([0.22, -0.08, 0.80, 1.12], projection="3d")
ms = [2, 3, 4, 5, 7]
N = np.arange(100, 122)
for j, m in enumerate(ms):
    cx = 3.1 * j
    tt = np.linspace(N[0], N[-1], 1200)
    ang = 2 * np.pi * tt / m - np.pi / 2                       # seam (multiples of m) at the front
    ax3.plot(cx + np.cos(ang), np.sin(ang), tt, color=GREY, lw=0.7, alpha=0.6)
    ax3.plot([cx, cx], [-1, -1], [N[0], N[-1]], color=GREEN if m == 7 else GOLD, lw=2.2, alpha=0.9)
    a = 2 * np.pi * N / m - np.pi / 2
    on = N % m == 0
    ax3.scatter(cx + np.cos(a[~on]), np.sin(a[~on]), N[~on], color=GREY, s=7)
    ax3.scatter(cx + np.cos(a[on]), np.sin(a[on]), N[on], color="#555", s=12)
    a120, a119 = 2 * np.pi * 120 / m - np.pi / 2, 2 * np.pi * 119 / m - np.pi / 2
    if m != 7:
        ax3.scatter([cx + np.cos(a120)], [np.sin(a120)], [120], color=GOLD, s=140, marker="*", zorder=6)
    ax3.scatter([cx + np.cos(a119)], [np.sin(a119)], [119], color=GREEN if m == 7 else RED, s=70, zorder=6,
                edgecolors="k", linewidths=0.6)
    if j == 0:
        ax3.text(cx - 1.5, -1, 120, "120", fontsize=9, color=GOLD, ha="right", weight="bold")
        ax3.text(cx - 1.5, -1, 118.4, "119", fontsize=9, color=RED, ha="right", weight="bold")
    label = f"{m} steps a turn\n" + ("120 on the seam\n119 one notch back" if m != 7 else "7 is no link:\n119 = 7·17\non the seam")
    ax3.text(cx, -1.2, N[0] - 6.5, label, fontsize=9, ha="center", color=GREEN if m == 7 else "k")
ax3.text(3.1 * 1.5, -1.0, 126.5, "2. Wind (turn = remainder): 120 is a multiple of every link's slope, 119 never is",
         fontsize=10.5, ha="center")
ax3.set_box_aspect((16, 2.4, 6.2), zoom=1.2)
ax3.set_xlim(-2.2, 3.1 * 4 + 2.6); ax3.set_ylim(-1.3, 1.3); ax3.set_zlim(92, 124)
ax3.view_init(elev=14, azim=-90)
ax3.set_axis_off()
fig.savefig(OUT / "helix_path.png", dpi=150)
plt.close(fig)

# ---------------------------------------------------------------- moves_chain.png
fig, ax = plt.subplots(figsize=(12, 3.4))
ax.axis("off")
moves = [("fold", "compose the links\n1, …, n + 2 on dial 1", "1 (a def)", GOLD),
         ("yield link factor", "each link's slope\ndivides the stretch\n(new candidate)", "3 (the move: 9)", GOLD),
         ("least", "its smallest factor\nfrom 2 up is a\nprime p (new\ncandidate, on descent)", "4 (was 9 by descent)", "#1e8449"),
         ("wind", "the element is one\nnotch behind every\nseam, so p > n\n(new candidate)", "1", RED)]
for i, (name, what, cost, col) in enumerate(moves):
    x = 0.4 + 2.9 * i
    ax.add_patch(plt.Rectangle((x, 0.35), 2.3, 1.6, fc="white", ec=col, lw=2.2))
    ax.text(x + 1.15, 1.72, name, ha="center", fontsize=11, weight="bold", color=col)
    ax.text(x + 1.15, 1.1, what, ha="center", va="center", fontsize=8.8)
    ax.text(x + 1.15, 0.18, f"lines: {cost}", ha="center", fontsize=8.5, color="#555")
    if i < len(moves) - 1:
        ax.annotate("", (x + 2.85, 1.15), (x + 2.35, 1.15), arrowprops=dict(arrowstyle="->", lw=1.6))
ax.text(6.0, 2.35, "Main proof: 3 lines, 4 moves (plus one line of arithmetic, folded in).   Plain Euclid: 4 lines.",
        ha="center", fontsize=10.5)
ax.set_xlim(0, 12.2); ax.set_ylim(0, 2.6)
fig.savefig(OUT / "moves_chain.png", dpi=150, bbox_inches="tight")
plt.close(fig)
print("wrote helix_path.png, moves_chain.png")
